//! The SMT-LIB text front door (ADR-0018).
//!
//! [`solve_smtlib`] is the entry point a real SMT consumer reaches for: it takes
//! a script as *text* — a file, an editor buffer, output from another tool —
//! parses it with [`axeyum_smtlib`], and decides it with [`crate::solve`]. The
//! whole path is text in, a checked `sat`/`unsat`/`unknown` out.
//!
//! The script's declared `(set-info :status ...)` is passed through unchanged in
//! [`SmtLibOutcome::expected_status`]; it is *not* consulted when solving, so a
//! caller can cross-check the decision against the benchmark's own ground truth.
//! The trust anchor stays exactly where it is in [`crate::solve`]: a `sat` model
//! is replayed against the original term through the ground evaluator.

use axeyum_cnf::{check_alethe, write_alethe};
use std::collections::{BTreeMap, HashMap, VecDeque};

use axeyum_ir::{
    ArraySortKey, FuncValue, Op, Sort, SymbolId, TermArena, TermId, TermNode, Value, render,
    well_founded_default,
};
use axeyum_smtlib::{
    IntBound, IntBoundKind, MemberVar, MembershipProblem, Script, ScriptCommand, WordObligation,
    decode_packed_string, packed_string_max_len, parse_script,
};
use axeyum_strings::{
    MembershipOutcome, RefuteOutcome, SearchBudget, SearchOutcome, refute_word_equations,
    solve_word_equations,
};
use std::fmt::Write as _;
use std::time::Duration;
#[cfg(not(target_arch = "wasm32"))]
use std::time::Instant;
#[cfg(target_arch = "wasm32")]
use web_time::Instant;

use crate::auto::{solve, unsat_core};
use crate::backend::{
    CheckResult, ModelPreference, SolverConfig, SolverError, UnknownKind, UnknownReason,
};
use crate::model::Model;
use crate::optimize::{
    OptOutcome, maximize_bv_with_config, maximize_lia_with_config, minimize_bv_with_config,
    minimize_lia_with_config,
};
use crate::route_trace::{front_door_stage, record_front_door_result};

/// The branch-node budget the word-equation route (ADR-0053, T-B.4b) spends per
/// front-door query. The search additionally honors an absolute deadline derived
/// from [`SolverConfig::timeout`]; this node cap is the sole termination guard
/// when no timeout is set (and under `wasm32`, where the deadline is absent). It
/// is deliberately generous — the search prunes hard via T-B.3 inference and the
/// per-path Skolem cap — while bounding the pathological loop shape to a fast,
/// first-class `unknown`.
const WORD_ROUTE_MAX_NODES: u64 = 200_000;

/// Maximum number of concrete assignments tried by the bounded source-witness
/// probe. The probe is SAT-only and replay-gated; exhausting this deterministic
/// step cap leaves the existing `unknown` untouched.
const SOURCE_WITNESS_MAX_ASSIGNMENTS: usize = 20_000;

/// Maximum generated word length for the bounded source-witness probe. Explicit
/// source literals are retained even when longer; this cap applies only to the
/// small alphabet product used to discover counterexamples.
const SOURCE_WITNESS_MAX_WORD_LEN: usize = 4;

/// Maximum source-derived alphabet size used for generated words. A larger
/// alphabet would make the length-four Cartesian product dominate the bounded
/// probe; the assignment cap remains the final guard.
const SOURCE_WITNESS_MAX_ALPHABET: usize = 4;

/// Applies the parser's bound-independent source-string contradiction fact to an
/// otherwise undecided query. The parser records this only for a non-incremental
/// conjunction and only after exact SMT-LIB rewrite normalization, equality-class
/// propagation, and fixed-splice totality. Consequently this route may add `unsat`
/// to `unknown`, but never overrides a decided result or produces `sat`.
fn apply_source_string_semantic_unsat(script: &Script, result: CheckResult) -> CheckResult {
    if script.source_string_semantic_unsat && matches!(result, CheckResult::Unknown(_)) {
        CheckResult::Unsat
    } else {
        result
    }
}

/// The parser's exact source-level nonnegative RNE prefix contradiction
/// (ADR-0373). Unlike a second-chance route, this runs before BV SAT search: the
/// source proof exists specifically because eager FP lowering destroys the small
/// semantic boundary and creates the avoidable circuit mountain.
fn source_fp_prefix_monotonic_result(script: &Script) -> Option<CheckResult> {
    script
        .source_fp_prefix_monotonic_unsat
        .then_some(CheckResult::Unsat)
}

/// The word-equation second-chance route (ADR-0053, T-B.4b).
///
/// Runs **strictly after** the ADR-0029 bounded pre-check and the ADR-0052
/// `StringGate`, and only when the current verdict is `unknown` (the bounded
/// path declined or the gate downgraded) *and* the parser accumulated a
/// `WordProblem` side channel.
///
/// The route can now move the verdict in **both** directions, each behind a
/// distinct soundness anchor:
///
/// - it may add `unsat` — but **only** through an independently re-checked
///   derivation (ADR-0053, T-B.7). [`refute_word_equations`] runs first (it is
///   cheap): it certifies a T-B.3 constant-clash conflict or a directly-chained
///   disequality contradiction with the standalone
///   [`check_conflict`](axeyum_strings::check_conflict) re-checker, which shares no
///   reasoning code with the search. Loops, parity/length arguments, and
///   inference-dependent conflicts are *not* certified and stay `unknown` — a
///   branch-level `unsat` is returned only after the checker accepts a complete
///   derivation; that checker remains the explicit trust boundary;
/// - it may add `sat` — on a replay-checked [`SearchOutcome::Sat`], soundness-
///   anchored by the mandatory ground-evaluator replay inside `axeyum-strings`.
///
/// On [`SearchOutcome::Unknown`] it preserves the prior `unknown` (recording the
/// decline in the reason detail — the "unknown-ends-in-declined" telemetry
/// invariant).
fn apply_word_route(
    script: &mut Script,
    config: &SolverConfig,
    result: CheckResult,
) -> CheckResult {
    apply_word_route_at_check(script, config, result, None)
}

fn apply_word_route_at_check(
    script: &mut Script,
    config: &SolverConfig,
    result: CheckResult,
    active: Option<&[TermId]>,
) -> CheckResult {
    let CheckResult::Unknown(reason) = result else {
        return result;
    };
    // Clone the (Copy-element) problem so the immutable borrow of `word_problem`
    // ends before the `&mut arena` search call; leaves the side channel in place
    // for the incremental path's later queries.
    let Some((eqs, diseqs, syms, obligations, int_bounds, int_pins)) = active
        .map_or_else(
            || script.word_problem.as_ref(),
            |terms| script.word_problem_for_check(terms),
        )
        .map(|wp| {
            (
                wp.equalities.clone(),
                wp.disequalities.clone(),
                wp.seq_symbols.clone(),
                wp.obligations.clone(),
                wp.int_bounds.clone(),
                wp.int_pins.clone(),
            )
        })
    else {
        return CheckResult::Unknown(reason);
    };

    let budget = word_route_budget(config);

    // Refutation first (cheap, non-recursive): a checked derivation is the ONLY
    // way this route reaches `unsat` (ADR-0053, T-B.7).
    if let RefuteOutcome::Unsat { .. } =
        refute_word_equations(&mut script.arena, &eqs, &diseqs, &budget)
    {
        return CheckResult::Unsat;
    }

    // Task #78: a `str.from_int`-coupled word problem carrying linear integer bounds
    // on the `from_int` argument is decided by the LIA-coupled enumeration route — the
    // plain arrangement search cannot honor the bound (it minimizes the string, which
    // usually inverts to an integer outside the bound). The route only ever *adds*
    // `sat` (each candidate is replay-checked over the word problem and its integer is
    // verified against every bound); it never emits `unsat`.
    if !int_bounds.is_empty() {
        return couple_from_int_bounds(
            &mut script.arena,
            &eqs,
            &diseqs,
            &syms,
            &obligations,
            &int_bounds,
            &int_pins,
            &budget,
            &reason,
        );
    }

    match solve_word_equations(&mut script.arena, &eqs, &diseqs, &budget) {
        // A model that has already replayed against every equality/disequality
        // through the ground evaluator inside `axeyum-strings` (the trust anchor).
        SearchOutcome::Sat(assignment) => {
            let mut model = Model::new();
            for &sym in &syms {
                if let Some(value) = assignment.get(sym) {
                    model.set(sym, value);
                }
            }
            // Task #77: invert each `str.from_int`/`str.substr` obligation from the
            // solved fresh-variable string value back onto its integer argument. A
            // failed inversion means the arrangement search picked a string the opaque
            // function cannot produce for any integer — the witness does not lift to
            // the original assertions, so preserve the prior `unknown` (never a
            // silent/unchecked `sat`).
            if resolve_word_obligations(&assignment, &obligations, &mut model) {
                // Task #79: copy each constant `str.to_int` pin into the model. Each pin
                // is an exact, conflict-free, non-overlapping binding (gated at build
                // time), so it does not compete with the replaying string arrangement.
                apply_int_pins(&int_pins, &mut model);
                CheckResult::Sat(model)
            } else {
                CheckResult::Unknown(UnknownReason {
                    kind: reason.kind,
                    detail: if reason.detail.is_empty() {
                        "word-equation route: opaque str.from_int/str.substr obligation did not \
                         invert to an integer witness"
                            .to_owned()
                    } else {
                        format!(
                            "{}; word-equation route: opaque str.from_int/str.substr obligation \
                             did not invert",
                            reason.detail
                        )
                    },
                })
            }
        }
        // First-class `unknown`: keep the prior verdict, record the decline.
        SearchOutcome::Unknown { reason: word } => {
            let detail = if reason.detail.is_empty() {
                format!("word-equation route declined ({word})")
            } else {
                format!("{}; word-equation route declined ({word})", reason.detail)
            };
            CheckResult::Unknown(UnknownReason {
                kind: reason.kind,
                detail,
            })
        }
    }
}

/// Inverts each flat-word-route [`WordObligation`] (task #77) from its solved
/// fresh-`Seq`-variable string value back onto the integer argument, binding the
/// integer in `model`. Returns `false` (keep the verdict `unknown`) if any
/// obligation's string value is not producible by the opaque function for any
/// integer, or if two obligations force conflicting integers on one symbol.
///
/// **Soundness.** Each fresh `Seq` variable stands for *exactly* its opaque term
/// (`str.from_int(i)` / `str.substr(lit, off, i)`); an inversion succeeds only when
/// the recovered integer reproduces the solved string under the SMT-LIB semantics of
/// that function. So substituting the fresh variable back by its defining term is a
/// model-preserving rewrite, and the search's replay of the fresh-variable word
/// problem transfers to the original assertions. The flat word problem is built only
/// when every assertion is a pure string atom, so the recovered integer never
/// competes with an arithmetic constraint the word route did not see.
fn resolve_word_obligations(
    assignment: &axeyum_ir::Assignment,
    obligations: &[WordObligation],
    model: &mut Model,
) -> bool {
    // Chosen integer per symbol; a second obligation on the same symbol must agree.
    let mut chosen: BTreeMap<SymbolId, i128> = BTreeMap::new();
    for ob in obligations {
        let (int_sym, value) = match ob {
            WordObligation::FromInt { seq_sym, int_sym } => {
                let Some(cps) = seq_codepoints(assignment, *seq_sym) else {
                    return false;
                };
                let Some(v) = invert_from_int(&cps) else {
                    return false;
                };
                (*int_sym, v)
            }
            WordObligation::Substr {
                seq_sym,
                literal,
                offset,
                len_sym,
            } => {
                let Some(cps) = seq_codepoints(assignment, *seq_sym) else {
                    return false;
                };
                let Some(v) = invert_substr(literal, *offset, &cps) else {
                    return false;
                };
                (*len_sym, v)
            }
        };
        match chosen.insert(int_sym, value) {
            Some(prev) if prev != value => return false,
            _ => {}
        }
    }
    for (sym, value) in chosen {
        model.set(sym, Value::Int(value));
    }
    true
}

/// The maximum number of candidate integers the [`couple_from_int_bounds`] route
/// enumerates before giving up with `unknown`. The `str.from_int`-coupled search
/// pins the fresh `Seq` variable to each candidate's decimal and re-solves the
/// residual word problem, so this bounds the pathological "unbounded range, no
/// witness" shape to a fast, first-class `unknown` when no deadline is set. Sized to
/// decide the small-integer-witness class (the cvc5 regress shapes need a two- or
/// three-digit integer) while keeping the worst case fast under the default
/// (deadline-free) config. A witness must lie within this many integers of the range's
/// lower bound; anything further stays a sound `unknown`. This deterministic count is
/// the default guard on every target; a caller-supplied timeout remains an additional
/// wall-clock guard.
const WORD_INT_COUPLE_MAX_CANDIDATES: u64 = 128;

/// The per-candidate branch-node cap for the [`couple_from_int_bounds`] enumeration, so
/// one pathological pin cannot monopolize the wall-clock budget.
const WORD_INT_COUPLE_MAX_NODES_PER_CANDIDATE: u64 = 2_000;

/// Decides a `str.from_int`-coupled word problem carrying linear integer bounds on
/// the `from_int` argument (task #78), by Nelson-Oppen-style enumeration over the
/// bound-satisfying integer range.
///
/// The plain arrangement search minimizes the fresh `Seq` variable that stands for
/// `str.from_int(i)`, which usually inverts to an integer *outside* the bound, so it
/// cannot decide these on its own. Instead this route intersects every bound into a
/// concrete range `[lo, hi]`, then enumerates candidate integers `c` in that range:
/// each candidate pins the fresh variable to `str.from_int(c)`'s canonical decimal and
/// re-solves the residual word problem. On the first replay-checked arrangement whose
/// recovered integers satisfy every bound, the model is a genuine witness.
///
/// **Soundness.** Every emitted `sat` is anchored three ways: (1) the pinned
/// arrangement replays through the ground evaluator against the word equations
/// (`solve_word_equations`'s mandatory replay), so the string structure holds; (2) the
/// pin `w = str.from_int(c)` is exact — `str.from_int(c)` *is* the decimal we pinned —
/// so substituting the fresh variable by `str.from_int(i)` with `i = c` is
/// model-preserving; (3) `c` is enumerated inside the intersected range and every bound
/// is re-verified on the final integer, so the original arithmetic atoms hold. Together
/// the model satisfies every original assertion. A bad coupling cannot slip through:
/// an arrangement that does not replay is rejected by (1), and a `c` violating a bound
/// is rejected by (3). The route never emits `unsat`; an empty range, a too-large range,
/// or an exhausted enumeration all stay `unknown`.
///
/// Restricted to a **single** bounded `from_int` argument (the tractable slice); a
/// script with bounds on two or more distinct `from_int` integers stays `unknown`.
#[allow(clippy::too_many_arguments)]
fn couple_from_int_bounds(
    arena: &mut TermArena,
    eqs: &[(TermId, TermId)],
    diseqs: &[(TermId, TermId)],
    syms: &[SymbolId],
    obligations: &[WordObligation],
    int_bounds: &[IntBound],
    int_pins: &[(SymbolId, i128)],
    budget: &SearchBudget,
    reason: &UnknownReason,
) -> CheckResult {
    // The tractable slice: exactly one bounded `from_int` argument.
    let mut bsyms: Vec<SymbolId> = int_bounds.iter().map(|b| b.sym).collect();
    bsyms.sort_unstable();
    bsyms.dedup();
    let [bsym] = bsyms.as_slice() else {
        return word_decline(reason, "from_int LIA coupling: multiple bounded arguments");
    };
    let bsym = *bsym;

    // Intersect every bound into an inclusive integer range `[lo, hi]`.
    let Some((lo, hi)) = intersect_int_bounds(int_bounds) else {
        // Empty range (e.g. `i >= 420 ∧ i <= 5`) — no integer satisfies the bounds, so
        // no witness exists. Stay `unknown` (the route never claims `unsat`).
        return word_decline(reason, "from_int LIA coupling: empty integer bound range");
    };

    // The fresh `Seq` symbol standing for `str.from_int(bsym)`.
    let Some(seq_sym) = obligations.iter().find_map(|ob| match ob {
        WordObligation::FromInt { seq_sym, int_sym } if *int_sym == bsym => Some(*seq_sym),
        _ => None,
    }) else {
        return word_decline(
            reason,
            "from_int LIA coupling: no obligation for bounded argument",
        );
    };

    // The per-candidate budget: a small node cap plus the caller's wall-clock deadline,
    // when configured. Without a caller deadline, the deterministic candidate cap
    // bounds the whole sweep.
    let cand_budget = enum_candidate_budget(budget);
    let mut tried: u64 = 0;

    // (a) The non-positive range collapses to a single representative: `str.from_int` of
    // every negative integer is `""`, so one pin `w = ""` covers it. Bind the bounded
    // integer to a concrete negative value in range.
    if lo < 0 {
        let neg = hi.min(-1);
        if neg >= lo
            && let Some(result) = try_from_int_candidate(
                arena,
                eqs,
                diseqs,
                syms,
                obligations,
                int_bounds,
                bsym,
                seq_sym,
                neg,
                &[],
                int_pins,
                &cand_budget,
            )
        {
            return result;
        }
        tried += 1;
    }

    // (b) Non-negative candidates ascending from `max(lo, 0)`; each pins the canonical
    // decimal of `c`.
    let mut c = lo.max(0);
    while c <= hi {
        if tried >= WORD_INT_COUPLE_MAX_CANDIDATES || cand_budget.past_deadline() {
            break;
        }
        let cps = decimal_cps(c);
        if let Some(result) = try_from_int_candidate(
            arena,
            eqs,
            diseqs,
            syms,
            obligations,
            int_bounds,
            bsym,
            seq_sym,
            c,
            &cps,
            int_pins,
            &cand_budget,
        ) {
            return result;
        }
        tried += 1;
        let Some(next) = c.checked_add(1) else { break };
        c = next;
    }

    word_decline(
        reason,
        "from_int LIA coupling: no bound-satisfying witness in the enumerated range",
    )
}

/// Tries one candidate integer `c` for the LIA-coupled `from_int` route: pins the fresh
/// `Seq` variable `seq_sym` to `cps` (the code points of `str.from_int(c)`), re-solves
/// the residual word problem, and on a replay-checked arrangement builds a model with
/// the recovered strings, inverts every obligation, forces the bounded integer to
/// exactly `c`, and re-verifies every bound. Returns `Some(Sat)` on success, `None`
/// otherwise (so the enumeration continues).
#[allow(clippy::too_many_arguments)]
fn try_from_int_candidate(
    arena: &mut TermArena,
    eqs: &[(TermId, TermId)],
    diseqs: &[(TermId, TermId)],
    syms: &[SymbolId],
    obligations: &[WordObligation],
    int_bounds: &[IntBound],
    bsym: SymbolId,
    seq_sym: SymbolId,
    c: i128,
    cps: &[u32],
    int_pins: &[(SymbolId, i128)],
    budget: &SearchBudget,
) -> Option<CheckResult> {
    let lit = seq_literal_term(arena, cps)?;
    let w_term = arena.var(seq_sym);
    let mut pinned = eqs.to_vec();
    pinned.push((w_term, lit));
    // `budget` already carries the per-candidate node cap and the enumeration deadline.
    let SearchOutcome::Sat(assignment) = solve_word_equations(arena, &pinned, diseqs, budget)
    else {
        return None;
    };
    let mut model = Model::new();
    for &sym in syms {
        if let Some(value) = assignment.get(sym) {
            model.set(sym, value);
        }
    }
    // Invert every obligation (the pinned one recovers `c`; others invert their solved
    // strings). A non-invertible sibling obligation means this arrangement does not
    // lift — try the next candidate.
    if !resolve_word_obligations(&assignment, obligations, &mut model) {
        return None;
    }
    // Force the bounded integer to exactly `c` (covers the negative/empty case where the
    // inversion yields the `-1` representative rather than the chosen value).
    model.set(bsym, Value::Int(c));
    // Re-verify every bound on the final integer — the arithmetic safety net. `c` is
    // enumerated in range, so this holds by construction; the check makes the coupling
    // self-guarding against any future range-computation slip.
    if int_bounds.iter().all(|b| int_bound_holds(b, c)) {
        // Task #79: copy each constant `str.to_int` pin (gated conflict-free and
        // non-overlapping with `bsym` / the obligations at build time) into the model.
        apply_int_pins(int_pins, &mut model);
        Some(CheckResult::Sat(model))
    } else {
        None
    }
}

/// Copies each constant `str.to_int` pin `sym = v` (task #79) into `model`. Every pin is
/// the exact SMT-LIB `str.to_int` value of a constant string, and the parser's
/// `build_word_problem` has already verified the pins are mutually consistent and share
/// no variable with a `str.from_int`/`str.substr` obligation or an integer bound — so
/// this binding never competes with the replay-checked string arrangement or a recovered
/// obligation integer.
fn apply_int_pins(int_pins: &[(SymbolId, i128)], model: &mut Model) {
    for &(sym, val) in int_pins {
        model.set(sym, Value::Int(val));
    }
}

/// Builds the per-candidate [`SearchBudget`] for the coupled enumeration: the caller's
/// deadline, if any, plus a deterministic per-candidate node cap. Do not inject an
/// implicit wall-clock deadline here: default results must not depend on host load.
fn enum_candidate_budget(budget: &SearchBudget) -> SearchBudget {
    let mut b = budget.clone();
    b.max_nodes = b.max_nodes.min(WORD_INT_COUPLE_MAX_NODES_PER_CANDIDATE);
    b
}

#[cfg(test)]
mod enum_candidate_budget_tests {
    use super::{SearchBudget, WORD_INT_COUPLE_MAX_NODES_PER_CANDIDATE, enum_candidate_budget};

    #[test]
    fn configured_string_deadlines_reach_every_source_budget() {
        let config = crate::SolverConfig::new().with_timeout(std::time::Duration::ZERO);
        for budget in [
            super::word_route_budget(&config),
            super::membership_budget(&config),
        ] {
            assert!(budget.deadline.is_some());
            assert!(budget.past_deadline());
            let candidate = enum_candidate_budget(&budget);
            assert_eq!(candidate.deadline, budget.deadline);
            assert!(candidate.past_deadline());
        }
        let unlimited = crate::SolverConfig::new();
        assert!(super::word_route_budget(&unlimited).deadline.is_none());
        assert!(super::membership_budget(&unlimited).deadline.is_none());
    }

    #[test]
    fn default_budget_has_no_load_sensitive_implicit_deadline() {
        let budget = enum_candidate_budget(&SearchBudget::new(u64::MAX));
        assert_eq!(budget.max_nodes, WORD_INT_COUPLE_MAX_NODES_PER_CANDIDATE);
        assert!(budget.deadline.is_none());
    }
}

/// Intersects a set of linear integer bounds into an inclusive range `[lo, hi]`, or
/// `None` when the range is empty (no integer satisfies every bound). All bounds are
/// on one symbol; the caller enforces that.
fn intersect_int_bounds(int_bounds: &[IntBound]) -> Option<(i128, i128)> {
    let mut lo = i128::MIN;
    let mut hi = i128::MAX;
    for b in int_bounds {
        match b.kind {
            IntBoundKind::Ge => lo = lo.max(b.bound),
            IntBoundKind::Gt => lo = lo.max(b.bound.checked_add(1)?),
            IntBoundKind::Le => hi = hi.min(b.bound),
            IntBoundKind::Lt => hi = hi.min(b.bound.checked_sub(1)?),
            IntBoundKind::Eq => {
                lo = lo.max(b.bound);
                hi = hi.min(b.bound);
            }
        }
    }
    if lo > hi { None } else { Some((lo, hi)) }
}

/// Whether the integer `v` satisfies the bound.
fn int_bound_holds(b: &IntBound, v: i128) -> bool {
    match b.kind {
        IntBoundKind::Ge => v >= b.bound,
        IntBoundKind::Gt => v > b.bound,
        IntBoundKind::Le => v <= b.bound,
        IntBoundKind::Lt => v < b.bound,
        IntBoundKind::Eq => v == b.bound,
    }
}

/// The Unicode code points of `str.from_int(n)`: the canonical decimal digits of a
/// non-negative `n` (no leading zeros; `0` → `"0"`), or empty for a negative `n`.
fn decimal_cps(n: i128) -> Vec<u32> {
    if n < 0 {
        return Vec::new();
    }
    n.to_string().chars().map(|ch| ch as u32).collect()
}

/// Builds a `Seq(BitVec(18))` literal term from Unicode code points (the right-
/// associated `seq.unit` chain the word builder uses), so a pinned candidate string
/// interns identically to a written string literal.
fn seq_literal_term(arena: &mut TermArena, cps: &[u32]) -> Option<TermId> {
    let key = ArraySortKey::BitVec(Sort::STRING_ELEM_WIDTH);
    if cps.is_empty() {
        return Some(arena.seq_empty(key));
    }
    let mut acc: Option<TermId> = None;
    for &cp in cps.iter().rev() {
        let elem = arena
            .bv_const(Sort::STRING_ELEM_WIDTH, u128::from(cp))
            .ok()?;
        let unit = arena.seq_unit(elem).ok()?;
        acc = Some(match acc {
            None => unit,
            Some(rest) => arena.seq_concat(unit, rest).ok()?,
        });
    }
    acc
}

/// Preserves a prior `unknown`, appending a word-route decline note to its detail.
fn word_decline(reason: &UnknownReason, note: &str) -> CheckResult {
    let detail = if reason.detail.is_empty() {
        note.to_owned()
    } else {
        format!("{}; {note}", reason.detail)
    };
    CheckResult::Unknown(UnknownReason {
        kind: reason.kind,
        detail,
    })
}

/// The Unicode code points of an assignment's `Seq`-valued symbol, or `None` when it
/// is unbound or not a sequence of scalar bit-vector elements.
fn seq_codepoints(assignment: &axeyum_ir::Assignment, sym: SymbolId) -> Option<Vec<u32>> {
    let Value::Seq(elems) = assignment.get(sym)? else {
        return None;
    };
    elems
        .iter()
        .map(|v| u32::try_from(v.scalar_code()).ok())
        .collect()
}

/// Inverts `str.from_int`: a canonical decimal (`0`, or a leading-nonzero numeral)
/// maps to that non-negative integer; the empty string maps to `-1` (any negative
/// integer's `str.from_int` is `""`). A leading-zero numeral, a non-digit, or an
/// out-of-range numeral is not a `str.from_int` output — inversion fails.
fn invert_from_int(cps: &[u32]) -> Option<i128> {
    if cps.is_empty() {
        return Some(-1);
    }
    if !cps.iter().all(|&c| (0x30..=0x39).contains(&c)) {
        return None;
    }
    // Reject a non-canonical leading zero (`"00"`, `"01"`, …); `"0"` alone is fine.
    if cps.len() > 1 && cps[0] == 0x30 {
        return None;
    }
    let mut n: i128 = 0;
    for &c in cps {
        n = n.checked_mul(10)?.checked_add(i128::from(c - 0x30))?;
    }
    Some(n)
}

/// Inverts `str.substr(literal, offset, len)`: the shortest non-negative `len` that
/// reproduces the solved code points `w` under SMT-LIB totality, or `None` when no
/// length can.
fn invert_substr(literal: &[u32], offset: i128, w: &[u32]) -> Option<i128> {
    // `len = 0` yields the empty string for every offset.
    if w.is_empty() {
        return Some(0);
    }
    // A non-empty target needs an in-range offset and a `literal`-prefix match; the
    // recovered length is exactly `|w|`. Recompute the substring at that length and
    // require an exact match (this rejects out-of-range offsets and mismatches).
    let len = i128::try_from(w.len()).ok()?;
    if substr_at(literal, offset, len) == w {
        Some(len)
    } else {
        None
    }
}

/// `str.substr(literal, offset, len)` on concrete code points (SMT-LIB totality).
fn substr_at(literal: &[u32], offset: i128, len: i128) -> Vec<u32> {
    if offset < 0 || len <= 0 {
        return Vec::new();
    }
    let Ok(off) = usize::try_from(offset) else {
        return Vec::new();
    };
    if off >= literal.len() {
        return Vec::new();
    }
    let take = usize::try_from(len)
        .unwrap_or(usize::MAX)
        .min(literal.len() - off);
    literal[off..off + take].to_vec()
}

/// The word-route [`SearchBudget`]: an absolute deadline from `config.timeout`
/// plus the [`WORD_ROUTE_MAX_NODES`] node cap.
fn word_route_budget(config: &SolverConfig) -> SearchBudget {
    if let Some(t) = config.timeout
        && let Some(deadline) = crate::MonotonicInstant::now().checked_add(t)
    {
        return SearchBudget::with_deadline(WORD_ROUTE_MAX_NODES, deadline);
    }
    SearchBudget::new(WORD_ROUTE_MAX_NODES)
}

/// Runs the source-level string decision ladder without consulting the packed
/// assertion view. Every returned verdict is independently sound: SAT witnesses
/// replay at the `Seq` level; UNSAT comes from checked/certified refutation.
fn source_string_route_verdict(script: &mut Script, config: &SolverConfig) -> Option<CheckResult> {
    let seed = CheckResult::Unknown(UnknownReason {
        kind: UnknownKind::Incomplete,
        detail: "source-level string routes".to_owned(),
    });
    let deadline = config
        .timeout
        .and_then(|timeout| crate::MonotonicInstant::now().checked_add(timeout));
    let mut result = apply_source_string_semantic_unsat(script, seed);
    for route in [
        apply_word_route as fn(&mut Script, &SolverConfig, CheckResult) -> CheckResult,
        apply_online_string_route,
        apply_membership_route,
        apply_length_lia_route,
    ] {
        if !matches!(result, CheckResult::Unknown(_)) {
            break;
        }
        let remaining;
        let route_config = if deadline.is_some() {
            remaining = crate::auto::config_with_remaining_timeout(config, deadline)?;
            &remaining
        } else {
            config
        };
        result = route(script, route_config, result);
    }
    let result = apply_source_string_sat_problem(script, result, deadline);
    match result {
        decided @ (CheckResult::Sat(_) | CheckResult::Unsat) => Some(decided),
        CheckResult::Unknown(_) => None,
    }
}

/// Decides a **word-first-fallback** [`Script`] (T-B.4d) by source-level routes
/// alone.
///
/// The bounded ADR-0029 encoder declined this script *at parse* (a literal over
/// the length cap, a `str.++` over the width cap, …), so
/// [`Script::word_only_fallback`] is set and the flat assertion view is **empty**.
/// The empty view must never be handed to [`crate::solve`] — that would answer a
/// vacuous `sat` unrelated to the source problem. Instead only the checked
/// source-level ladder runs, seeded from a synthetic `unknown`. If every source
/// route declines, the **original** bounded parse error is reproduced as
/// [`SolverError::Parse`], so a script that was `unsupported` before this fallback
/// existed never silently becomes a bare `unknown`/`sat`.
///
/// The ladder may decide `unsat` only through independently re-checked source
/// derivations. Its bounded source evaluator may decide only `sat`, and only after
/// replaying every original source assertion under the concrete witness.
fn decide_word_only(
    script: &mut Script,
    config: &SolverConfig,
) -> Result<CheckResult, SolverError> {
    source_string_route_verdict(script, config)
        .ok_or_else(|| SolverError::Parse(script.word_only_fallback.clone().unwrap_or_default()))
}

/// Harness-parity surface (T-B.4d): decides a **word-first-fallback**
/// [`Script`] exactly as the `solve_smtlib` front door does — only independently
/// checked source routes may decide (the flat assertion view is empty and must
/// never be solved), and a decline reproduces the original bounded parse error as
/// [`SolverError::Parse`]. Exposed for `axeyum-bench`, which otherwise classifies
/// these scripts `unsupported` without ever consulting the solver.
///
/// # Errors
///
/// Returns [`SolverError::Parse`] carrying the original bounded parse error
/// whenever the word route declines — the caller sees exactly what it would
/// have seen before the fallback existed.
pub fn decide_word_only_script(
    script: &mut Script,
    config: &SolverConfig,
) -> Result<CheckResult, SolverError> {
    decide_word_only(script, config)
}

/// Consults the word-equation route on an already-`unknown` [`Script`], returning
/// `Some(Sat/Unsat)` **only** when the route decides — and `None` otherwise.
///
/// This is the normal-path mirror of the word-first fallback ([`decide_word_only_script`]):
/// the bounded ADR-0029 encoder parsed the script fine, but the current verdict is
/// `unknown` (the bounded path declined or the ADR-0052 `StringGate` downgraded a
/// bound-dependent verdict). A harness that reached `unknown` can call this to give
/// the word route the same second chance the `solve_smtlib` front door grants it,
/// without re-running the whole front door.
///
/// The soundness anchors are unchanged from `apply_word_route`: an `unsat` is only
/// ever produced through the ADR-0053 T-B.7 independently re-checked derivation, and
/// a `sat` model has already replayed against every equality/disequality through the
/// ground evaluator inside `axeyum-strings`. Callers must **not** replay a word-route
/// `sat` model against a packed bit-vector view — the model is a `Seq`-level witness,
/// already checked at that level.
///
/// Returns `None` (no decision) when the script carries no
/// `WordProblem` side channel or the route declines.
#[must_use]
pub fn word_route_verdict(script: &mut Script, config: &SolverConfig) -> Option<CheckResult> {
    script.word_problem.as_ref()?;
    let seed = CheckResult::Unknown(UnknownReason {
        kind: UnknownKind::Incomplete,
        detail: String::new(),
    });
    match apply_word_route(script, config, seed) {
        result @ (CheckResult::Sat(_) | CheckResult::Unsat) => Some(result),
        CheckResult::Unknown(_) => None,
    }
}

/// The **online CDCL(T) string route** (P1.5b) as a front-door second-chance stage,
/// run *strictly after* the flat word route (`apply_word_route`) declines.
///
/// Where the flat word route is all-or-nothing over a top-level conjunction, this
/// decides the **Boolean-structured** word problems (`or`/negated shapes) the parser
/// captured in [`Script::word_skeleton`] — the disjunctive census `str002` family —
/// by running [`check_qf_s_online_cdclt`](crate::check_qf_s_online_cdclt) over that
/// `Seq`-level skeleton (never the packed-BV assertion view). It only ever *adds* a
/// verdict to an `unknown`: `sat` is replay-checked against the original assertions
/// inside the entry point, and `unsat` is a certified theory conflict — so it can
/// never override a decided verdict or manufacture a wrong one. A `None`/empty
/// skeleton or an online decline leaves the prior `unknown` untouched.
fn apply_online_string_route(
    script: &mut Script,
    config: &SolverConfig,
    result: CheckResult,
) -> CheckResult {
    let CheckResult::Unknown(reason) = result else {
        return result;
    };
    if script.word_skeleton.is_empty() {
        return CheckResult::Unknown(reason);
    }
    // Clone the (Copy-element) skeleton and its membership atom table so the
    // `&mut arena` borrow the online route needs does not overlap the immutable
    // borrow of `script`.
    let skeleton = script.word_skeleton.clone();
    let memberships = script.word_skeleton_memberships.clone();
    match crate::string_theory::check_qf_s_online_cdclt_with_memberships(
        &mut script.arena,
        &skeleton,
        &memberships,
        config,
    ) {
        CheckResult::Sat(_) if script.word_skeleton_opaque_terms > 0 => {
            let detail = if reason.detail.is_empty() {
                "online CDCL(T) string relaxation found sat; opaque fixed-splice \
                 semantics make this skeleton UNSAT-only"
                    .to_owned()
            } else {
                format!(
                    "{}; online CDCL(T) string relaxation found sat; opaque \
                     fixed-splice semantics make this skeleton UNSAT-only",
                    reason.detail
                )
            };
            CheckResult::Unknown(UnknownReason {
                kind: reason.kind,
                detail,
            })
        }
        result @ (CheckResult::Sat(_) | CheckResult::Unsat) => result,
        // Online route declined: preserve the prior `unknown`, recording the decline.
        CheckResult::Unknown(online) => {
            let detail = if reason.detail.is_empty() {
                format!("online CDCL(T) string route declined ({})", online.detail)
            } else {
                format!(
                    "{}; online CDCL(T) string route declined ({})",
                    reason.detail, online.detail
                )
            };
            CheckResult::Unknown(UnknownReason {
                kind: reason.kind,
                detail,
            })
        }
    }
}

/// Harness-parity surface (P1.5b): consults the **online CDCL(T) string route** on
/// an already-`unknown` [`Script`], returning `Some(Sat/Unsat)` only when the online
/// route decides a Boolean-structured word problem, and `None` otherwise. The
/// online mirror of [`word_route_verdict`]: a harness that reached `unknown` (after
/// the flat word route also declined) can give the online route the same second
/// chance the `solve_smtlib` front door grants it.
///
/// Soundness anchors are those of [`check_qf_s_online_cdclt`](crate::check_qf_s_online_cdclt):
/// `unsat` only through a certified theory conflict, `sat` only through a model that
/// replays against the original assertions at the `Seq` level. Callers must **not**
/// replay a `sat` model against a packed bit-vector view — it is a `Seq`-level
/// witness, already checked at that level. Returns `None` when the script carries no
/// [`Script::word_skeleton`] or the route declines.
#[must_use]
pub fn online_string_verdict(script: &mut Script, config: &SolverConfig) -> Option<CheckResult> {
    if script.word_skeleton.is_empty() {
        return None;
    }
    let seed = CheckResult::Unknown(UnknownReason {
        kind: UnknownKind::Incomplete,
        detail: String::new(),
    });
    match apply_online_string_route(script, config, seed) {
        result @ (CheckResult::Sat(_) | CheckResult::Unsat) => Some(result),
        CheckResult::Unknown(_) => None,
    }
}

/// The state cap the regex-membership route (P2.7 T-C.5, ADR-0054) spends per
/// query on the derivative closure / witness search — the number of distinct
/// canonical residuals it will materialize before declining to `unknown`. Paired
/// with the config-derived deadline so an intractable regex is a fast `unknown`.
const MEMBERSHIP_MAX_STATES: u64 = 60_000;

/// The regex-membership [`SearchBudget`]: an absolute deadline from
/// `config.timeout` plus the [`MEMBERSHIP_MAX_STATES`] cap.
fn membership_budget(config: &SolverConfig) -> SearchBudget {
    if let Some(t) = config.timeout
        && let Some(deadline) = crate::MonotonicInstant::now().checked_add(t)
    {
        return SearchBudget::with_deadline(MEMBERSHIP_MAX_STATES, deadline);
    }
    SearchBudget::new(MEMBERSHIP_MAX_STATES)
}

/// Builds a `Seq(BitVec(18))` model value from a witness's Unicode code points.
fn seq_value(codepoints: &[u32]) -> Value {
    Value::Seq(
        codepoints
            .iter()
            .map(|&cp| {
                Value::from_scalar_code(Sort::BitVec(Sort::STRING_ELEM_WIDTH), u128::from(cp))
            })
            .collect(),
    )
}

/// Applies the parser's source-level bounded SAT probe to an otherwise undecided
/// string query. The probe evaluates every original source assertion under each
/// candidate using exact Unicode string semantics before returning a witness. It
/// is strictly SAT-only: unsupported expressions, a missed witness, an exhausted
/// deterministic assignment cap, or a witness that fails its independent replay
/// all preserve the prior `unknown`.
fn apply_source_string_sat_problem(
    script: &Script,
    result: CheckResult,
    deadline: Option<crate::MonotonicInstant>,
) -> CheckResult {
    let CheckResult::Unknown(_) = &result else {
        return result;
    };
    let Some(problem) = &script.source_string_sat_problem else {
        return result;
    };
    let Some(witness) = problem.bounded_witness_within(
        SOURCE_WITNESS_MAX_ASSIGNMENTS,
        SOURCE_WITNESS_MAX_WORD_LEN,
        SOURCE_WITNESS_MAX_ALPHABET,
        deadline,
    ) else {
        return result;
    };
    // Re-check the witness before exporting it, even though the search already
    // required every assertion to hold. The two checks are not the same check:
    // `bounded_witness` evaluates the *positional* candidate arrays it is
    // iterating, while `replays` re-resolves each declared variable's value out
    // of the emitted symbol-keyed witness and only then re-evaluates. It also
    // rejects a witness whose bindings are incomplete, duplicated, or
    // sort-crossed.
    //
    // So this closes the gap between what was searched and what is handed to the
    // caller: a fault in the array-to-witness conversion — a mis-keyed symbol, a
    // dropped binding — passes the search and fails here. `Unknown` is
    // first-class, so a failed replay declines rather than exporting a `sat`
    // whose model does not demonstrably satisfy the source.
    if !problem.replays(&witness) || deadline.is_some_and(|at| crate::MonotonicInstant::now() >= at)
    {
        return result;
    }
    let mut model = Model::new();
    for (symbol, code_points) in witness.strings {
        model.set(symbol, seq_value(&code_points));
    }
    for (symbol, value) in witness.integers {
        model.set(symbol, Value::Int(value));
    }
    CheckResult::Sat(model)
}

/// Binds every name in one exact membership-equality class to the same checked
/// witness. The per-symbol witness map also makes concatenation lifting respect
/// aliases without any secondary model completion.
fn bind_membership_witness(
    model: &mut Model,
    witnesses: &mut BTreeMap<SymbolId, Vec<u32>>,
    var: &MemberVar,
    witness: &[u32],
) {
    let value = seq_value(witness);
    for sym in var.sym.into_iter().chain(var.aliases.iter().copied()) {
        model.set(sym, value.clone());
        witnesses.insert(sym, witness.to_vec());
    }
}

/// Maximum concrete output length materialized while lifting checked membership
/// witnesses through an existential concatenation definition.
const MEMBERSHIP_MAX_LIFTED_WITNESS_LEN: usize = 4_000_000;

/// Deterministic fail-fast order for independent membership classes. Fixed
/// witnesses are replayed first, then classes carrying length bounds (the common
/// cheap contradiction is `x ∈ ε ∧ len(x) > 0`), then unconstrained classes.
/// Stable sorting preserves source declaration order within each priority.
fn prioritized_membership_vars(problem: &MembershipProblem) -> Vec<&MemberVar> {
    let mut vars: Vec<&MemberVar> = problem.vars.iter().collect();
    vars.sort_by_key(|var| {
        let has_length_bound = var.membership.len_lo > 0 || var.membership.len_hi.is_some();
        (
            var.pinned.is_none(),
            !has_length_bound,
            var.membership.positives.len() + var.membership.negatives.len(),
        )
    });
    vars
}

/// The **regex-membership second-chance route** (P2.7 T-C.5, ADR-0054).
///
/// Runs *strictly after* the bounded route, the flat word route, and the online
/// CDCL(T) route decline, and only when the current verdict is `unknown` and the
/// parser accumulated a [`MembershipProblem`](axeyum_smtlib::MembershipProblem)
/// side channel. The symbolic-derivative sub-solver decides each single-variable
/// constraint set:
///
/// - it may add `sat` only for a **complete** side channel — a checked
///   per-variable witness against every membership atom and length bound (the sole
///   gate on `sat`, so no wrong `sat` is possible); the returned model binds each
///   variable's `!weq!` `Seq` symbol to its witness, then evaluates any safe
///   existential output concatenations from those exact values;
/// - it may add `unsat` — including from an incomplete retained conjunctive
///   subset — but **only** behind a re-checked derivative-emptiness certificate
///   (a finite, nullable-free, closure-verified residual set), or a ground
///   literal-operand atom the matcher refutes. `unsat` of a subset of asserted
///   conjuncts proves the full conjunction `unsat`; subset `sat` does not.
///
/// A variable the sub-solver leaves `unknown` (over budget / outside the decided
/// fragment) preserves the prior `unknown` — the route never guesses.
fn apply_membership_route(
    script: &mut Script,
    config: &SolverConfig,
    result: CheckResult,
) -> CheckResult {
    let CheckResult::Unknown(reason) = result else {
        return result;
    };
    let Some(problem) = script.membership_problem.clone() else {
        return CheckResult::Unknown(reason);
    };
    let budget = membership_budget(config);
    let mut model = Model::new();
    let mut witnesses: BTreeMap<SymbolId, Vec<u32>> = BTreeMap::new();
    let mut undecided = false;
    for var in prioritized_membership_vars(&problem) {
        // A pinned/ground atom: validate the fixed witness through the reference
        // matcher — a violated atom is an immediate `unsat`.
        if let Some(pin) = &var.pinned {
            if !var.membership.accepts(pin) {
                return CheckResult::Unsat;
            }
            bind_membership_witness(&mut model, &mut witnesses, var, pin);
            continue;
        }
        match var.membership.solve(&budget) {
            MembershipOutcome::Unsat => return CheckResult::Unsat,
            MembershipOutcome::Sat(witness) => {
                bind_membership_witness(&mut model, &mut witnesses, var, &witness);
            }
            MembershipOutcome::Unknown => undecided = true,
        }
    }
    if undecided || !problem.complete {
        let route_detail = if problem.complete {
            "regex-membership route declined (over budget or outside the decided fragment)"
        } else {
            "regex-membership route retained an incomplete conjunctive subset"
        };
        let detail = if reason.detail.is_empty() {
            route_detail.to_owned()
        } else {
            format!("{}; {route_detail}", reason.detail)
        };
        return CheckResult::Unknown(UnknownReason {
            kind: reason.kind,
            detail,
        });
    }

    // Every definition is an existential sink proven by the parser to occur in
    // no other assertion. Its exact concatenated value extends the checked input
    // witnesses to a model of the full represented conjunction.
    for definition in &problem.definitions {
        let Some(total_len) = definition.inputs.iter().try_fold(0usize, |sum, input| {
            sum.checked_add(witnesses.get(input)?.len())
        }) else {
            return CheckResult::Unknown(UnknownReason {
                kind: reason.kind,
                detail: "regex-membership route could not lift a concatenation definition"
                    .to_owned(),
            });
        };
        if total_len > MEMBERSHIP_MAX_LIFTED_WITNESS_LEN {
            return CheckResult::Unknown(UnknownReason {
                kind: reason.kind,
                detail: format!(
                    "regex-membership concatenation witness length {total_len} exceeds the \
                     materialization cap {MEMBERSHIP_MAX_LIFTED_WITNESS_LEN}"
                ),
            });
        }
        let mut output = Vec::with_capacity(total_len);
        for input in &definition.inputs {
            output.extend_from_slice(
                witnesses
                    .get(input)
                    .expect("parser admitted only membership-witness inputs"),
            );
        }
        model.set(definition.output, seq_value(&output));
    }
    CheckResult::Sat(model)
}

/// Harness-parity surface (P2.7 T-C.5): consults the **regex-membership route** on
/// an already-`unknown` [`Script`], returning `Some(Sat/Unsat)` only when the route
/// decides, and `None` otherwise. The membership mirror of [`word_route_verdict`] /
/// [`online_string_verdict`].
///
/// Soundness anchors are those of `apply_membership_route`: `sat` only from a
/// complete problem through checked witnesses, `unsat` only through a
/// re-checked emptiness certificate or a matcher-refuted ground atom (possibly
/// over an incomplete conjunctive subset). A `sat` model binds `Seq`-level witnesses,
/// already checked at that level — callers must not replay it against a packed
/// bit-vector view. Returns `None` when the script carries no
/// [`MembershipProblem`] or the route declines.
#[must_use]
pub fn membership_verdict(script: &mut Script, config: &SolverConfig) -> Option<CheckResult> {
    script.membership_problem.as_ref()?;
    let seed = CheckResult::Unknown(UnknownReason {
        kind: UnknownKind::Incomplete,
        detail: String::new(),
    });
    match apply_membership_route(script, config, seed) {
        result @ (CheckResult::Sat(_) | CheckResult::Unsat) => Some(result),
        CheckResult::Unknown(_) => None,
    }
}

/// Reconstruct a **regex derivative-emptiness** `unsat` decided by the
/// regex-membership route (`apply_membership_route` / [`membership_verdict`]) to a
/// self-contained, **kernel-checked** Lean module (P3.7, task #52).
///
/// This is the live wiring of the landed
/// [`crate::reconstruct_regex_emptiness_to_lean_module`] reconstruction (#44) into
/// the string-`unsat` evidence path: a real `QF_S` regex-membership `unsat` behind
/// the derivative-emptiness certificate now carries an end-to-end kernel-checked
/// Lean `False`. Because regexes are **not** represented in the `axeyum-ir` term
/// arena (they live in the parser's [`MembershipProblem`]
/// side channel), this
/// cannot route through the arena-scanning `prove_unsat_to_lean_module` dispatch —
/// the reconstruction is threaded here, at the point where the deciding
/// [`Membership`](axeyum_strings::Membership) object is in hand.
///
/// It re-runs the route's own decision loop and, when the **deciding** `unsat`
/// comes from a re-checked derivative-emptiness certificate, reconstructs that same
/// certificate over the class's combined regex: the returned module's `False` proof
/// has already been `infer`-checked and `def_eq False`-compared inside the
/// reconstructor (a wrong reconstruction is declined, never a wrong `False`).
///
/// Returns `None` — never a fabricated module — when: the script carries no
/// membership side channel; the route decides `sat`/`unknown` (no emptiness
/// `unsat`); the **deciding** `unsat` is a *pinned-witness* refutation (a
/// matcher-rejected fixed witness, not the emptiness certificate); or the
/// reconstruction declines within its module-size caps. It never changes the
/// verdict — this is a pure evidence add-on over the object the route already
/// decided.
#[must_use]
pub fn membership_unsat_lean_module(script: &Script, config: &SolverConfig) -> Option<String> {
    membership_unsat_certificate(script, config).map(|(_, module)| module)
}

/// The **transferable** form of [`membership_unsat_lean_module`]: alongside the
/// kernel-checked Lean module, return the deciding
/// [`Membership`](axeyum_strings::Membership) object itself, so a downstream
/// [`Evidence`](crate::Evidence) carrier can re-derive the certificate from first
/// principles later (the stored module string is an output artifact, never trusted
/// on its own — the `Membership` is the self-contained re-check input, mirroring how
/// [`Evidence::UnsatDiophantine`](crate::Evidence::UnsatDiophantine) re-derives).
///
/// Same decision loop, same decline conditions (no side channel, `sat`/`unknown`, a
/// pinned-witness refutation, or a reconstruction-cap decline) as
/// [`membership_unsat_lean_module`]; it never changes the verdict.
#[must_use]
pub fn membership_unsat_certificate(
    script: &Script,
    config: &SolverConfig,
) -> Option<(axeyum_strings::Membership, String)> {
    let problem = script.membership_problem.as_ref()?;
    let budget = membership_budget(config);
    for var in prioritized_membership_vars(problem) {
        // A pinned / ground-literal atom decides `unsat` by a matcher-refuted fixed
        // witness, NOT the derivative-emptiness certificate — no regex-emptiness Lean
        // module for such a verdict. This mirrors `apply_membership_route`'s order:
        // the first deciding `unsat` (here a pin refutation) wins.
        if let Some(pin) = &var.pinned {
            if !var.membership.accepts(pin) {
                return None;
            }
            continue;
        }
        match var.membership.solve(&budget) {
            // This class is certified empty behind the same re-checked
            // derivative-closure certificate the route's `unsat` rests on:
            // reconstruct it to a kernel-checked Lean `False` (or decline to `None`
            // within the reconstruction caps — never a wrong module).
            MembershipOutcome::Unsat => {
                let module =
                    crate::reconstruct_regex_emptiness_to_lean_module(&var.membership).ok()?;
                return Some((var.membership.clone(), module));
            }
            // A satisfiable / undecided class does not decide `unsat`; keep scanning
            // for the deciding class, exactly as the route does.
            MembershipOutcome::Sat(_) | MembershipOutcome::Unknown => {}
        }
    }
    None
}

/// The **lexicographic-order route** (P2.7 T-C.6): the `str.<=`/`str.<` second
/// chance, run *strictly after* the bounded, word, online, and membership routes
/// decline, and only when the current verdict is `unknown` (typically because the
/// ADR-0052 [`StringGate`] downgraded a bounded `unsat` carrying a coarsely-
/// abstracted `str.<`/`str.<=` atom). The certified refuter
/// ([`refute_lex`](axeyum_strings::refute_lex)) decides the reachable fragment:
///
/// - a variable-independent **constant fold** (some lex atoms decide to a fixed
///   truth value at the first determined differing code point; folding them through
///   the Boolean skeleton can drive an assertion to `false`), or
/// - a **transitivity + first-character clash** over the forced-true `≤` atoms (a
///   chain `s ≤* t` with `lead(s) > lead(t)` fixed by word equalities).
///
/// It only ever **adds a re-checked `unsat`** to an `unknown` — never `sat` (a
/// satisfiable lex script is already decided by the bounded encoder, whose `sat` is
/// a concrete short witness), and never overrides a decided verdict. A `None`
/// side channel or an undecided problem leaves the prior `unknown` untouched.
fn apply_lex_order_route(
    script: &mut Script,
    _config: &SolverConfig,
    result: CheckResult,
) -> CheckResult {
    let CheckResult::Unknown(reason) = result else {
        return result;
    };
    let Some(problem) = script.lex_problem.as_ref() else {
        return CheckResult::Unknown(reason);
    };
    match axeyum_strings::refute_lex(problem) {
        axeyum_strings::LexOutcome::Unsat => CheckResult::Unsat,
        axeyum_strings::LexOutcome::Unknown => {
            let detail = if reason.detail.is_empty() {
                "lexicographic-order route declined (outside the decided fragment)".to_owned()
            } else {
                format!(
                    "{}; lexicographic-order route declined (outside the decided fragment)",
                    reason.detail
                )
            };
            CheckResult::Unknown(UnknownReason {
                kind: reason.kind,
                detail,
            })
        }
    }
}

/// Harness-parity surface (P2.7 T-C.6): consults the **lexicographic-order route**
/// on an already-`unknown` [`Script`], returning `Some(Unsat)` only when the route
/// certifies a lexicographic contradiction, and `None` otherwise. The lex mirror of
/// [`word_route_verdict`] / [`online_string_verdict`] / [`membership_verdict`].
///
/// Soundness anchor: `unsat` only through the re-checked
/// [`refute_lex`](axeyum_strings::refute_lex) derivation (a variable-independent
/// constant fold or a transitivity + first-character clash). The route never adds
/// `sat`. Returns `None` when the script carries no
/// [`lex_problem`](axeyum_smtlib::Script::lex_problem) or the route declines.
#[must_use]
pub fn lex_order_verdict(script: &mut Script, config: &SolverConfig) -> Option<CheckResult> {
    script.lex_problem.as_ref()?;
    let seed = CheckResult::Unknown(UnknownReason {
        kind: UnknownKind::Incomplete,
        detail: String::new(),
    });
    match apply_lex_order_route(script, config, seed) {
        result @ CheckResult::Unsat => Some(result),
        CheckResult::Sat(_) | CheckResult::Unknown(_) => None,
    }
}

/// The lex mirror of [`membership_unsat_lean_module`]: when the
/// lexicographic-order route decides `unsat`, reconstruct that same refutation
/// into a kernel-checked Lean module.
///
/// Wired 2026-09-10 for roadmap item 2.7. `lex_reconstruct` was the one module
/// in that item's list that SHOULD have had a caller and did not: the lex
/// *verdict* was wired through `apply_lex_order_route`, but the lex
/// *evidence* was not, so an `unsat` this route decided carried nothing a
/// checker could read. It cannot ride `reconstruct.rs`'s ordinary dispatch
/// because a `LexProblem` is not a term in the arena.
///
/// It cannot fabricate evidence: the reconstructor re-runs
/// [`refute_lex`](axeyum_strings::refute_lex) as its sole `unsat` gate and
/// kernel-checks the resulting `False` before returning a module. Never changes
/// the verdict — this is a pure evidence add-on over an object the route has
/// already decided.
#[must_use]
pub fn lex_unsat_lean_module(script: &Script, _config: &SolverConfig) -> Option<String> {
    let problem = script.lex_problem.as_ref()?;
    crate::reconstruct_lex_clash_to_lean_module(problem).ok()
}

/// The **length↔LIA route** (P2.7 Phase A, `LenAbs` `sat` bridge): the
/// `str.len`-coupled second chance, run *strictly after* the bounded, word, online,
/// membership, and lex routes decline, and only when the current verdict is
/// `unknown`. It decides `str.len`-coupled `QF_SLIA` rows whose `sat` witness the
/// bounded packed encoder cannot represent (its length is capped at
/// `STRING_MAX_LEN`) — e.g. `(= (str.len x) 20)` — by linking `str.len` to the LIA
/// solver over fresh per-variable length symbols
/// ([`check_qf_slia_length`](crate::check_qf_slia_length) over
/// [`Script::length_skeleton`](axeyum_smtlib::Script::length_skeleton)).
///
/// It only ever **adds a replay-checked `sat`** to an `unknown`: the candidate model
/// (each string an `'a'`-fill of its solved length, plus the LIA-model integers) is
/// replayed against the original `Seq`-level assertions through the ground evaluator
/// (the sole `sat` gate), so it can never manufacture a wrong `sat` or override a
/// decided verdict. It never adds `unsat` (the ADR-0052 `StringGate` already owns the
/// length-abstraction refutation). A `None`/empty skeleton or a non-replaying
/// candidate leaves the prior `unknown` untouched.
fn apply_length_lia_route(
    script: &mut Script,
    config: &SolverConfig,
    result: CheckResult,
) -> CheckResult {
    let CheckResult::Unknown(reason) = result else {
        return result;
    };
    if script.length_skeleton.is_empty() {
        return CheckResult::Unknown(reason);
    }
    let skeleton = script.length_skeleton.clone();
    match crate::string_theory::check_qf_slia_length(&mut script.arena, &skeleton, config) {
        result @ CheckResult::Sat(_) => result,
        // The route never emits `unsat`; a `Sat`-only surface. Preserve the prior
        // `unknown` on a decline.
        CheckResult::Unsat | CheckResult::Unknown(_) => {
            let detail = if reason.detail.is_empty() {
                "length↔LIA route declined (no replaying length model)".to_owned()
            } else {
                format!(
                    "{}; length↔LIA route declined (no replaying length model)",
                    reason.detail
                )
            };
            CheckResult::Unknown(UnknownReason {
                kind: reason.kind,
                detail,
            })
        }
    }
}

/// Harness-parity surface (P2.7 Phase A): consults the **length↔LIA route** on an
/// already-`unknown` [`Script`], returning `Some(Sat)` only when the route finds a
/// replay-checked length model, and `None` otherwise. The length mirror of
/// [`word_route_verdict`] / [`online_string_verdict`] / [`membership_verdict`] /
/// [`lex_order_verdict`].
///
/// Soundness anchor: `sat` only through a concrete `Seq`-level model that replayed
/// against the original assertions through the ground evaluator (see
/// [`check_qf_slia_length`](crate::check_qf_slia_length)). The route never adds
/// `unsat`. Returns `None` when the script carries no
/// [`length_skeleton`](axeyum_smtlib::Script::length_skeleton) or the route declines.
#[must_use]
pub fn length_lia_verdict(script: &mut Script, config: &SolverConfig) -> Option<CheckResult> {
    if script.length_skeleton.is_empty() {
        return None;
    }
    let seed = CheckResult::Unknown(UnknownReason {
        kind: UnknownKind::Incomplete,
        detail: String::new(),
    });
    match apply_length_lia_route(script, config, seed) {
        result @ CheckResult::Sat(_) => Some(result),
        CheckResult::Unsat | CheckResult::Unknown(_) => None,
    }
}

/// The result of deciding an SMT-LIB script, with the script's own declarations.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct SmtLibOutcome {
    /// The decision for the conjunction of the script's assertions.
    pub result: CheckResult,
    /// The `set-logic` value, if the script declared one.
    pub logic: Option<String>,
    /// The declared `(set-info :status ...)` (`"sat"`/`"unsat"`/`"unknown"`), if
    /// present. Ground truth for cross-checking; never consulted when solving.
    pub expected_status: Option<String>,
}

pub(crate) fn length_model_witness(
    model: &Model,
    problem: &axeyum_smtlib::SourceStringSatProblem,
    bindings: &[(SymbolId, SymbolId)],
) -> Option<axeyum_smtlib::SourceStringWitness> {
    let strings = bindings.iter().map(|&(source, model_symbol)| {
        Some((source, SmtLibSolved::checked_word(model.get_ref(model_symbol)?)?))
    }).collect::<Option<Vec<_>>>()?;
    let mut integers = Vec::new();
    for symbol in problem.integer_symbols() {
        if integers.len() >= 32 {
            return None;
        }
        let Value::Int(value) = model.get_ref(symbol)? else {
            return None;
        };
        integers.push((symbol, *value));
    }
    Some(axeyum_smtlib::SourceStringWitness { strings, integers })
}

/// A Rust-facing result for SMT-LIB `(get-model)`.
///
/// Constants and functions are reported in user declaration order. Values are
/// Axeyum IR values, not textual SMT-LIB terms; this avoids pretending the
/// front-end can already render every lowered theory value back into canonical
/// SMT-LIB syntax. Textual command-session rendering is a later P4.4 step.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct SmtLibModel {
    /// User-declared 0-ary constants and their model values.
    pub constants: Vec<(String, Value)>,
    /// User-declared n-ary uninterpreted functions and their finite
    /// interpretations.
    pub functions: Vec<(String, FuncValue)>,
}

/// One front-door decision **together with the state needed to re-check it**.
///
/// [`solve_smtlib`] answers a verdict and drops the arena the decided terms
/// lived in, so a caller that wants to replay a `sat` model against the
/// ORIGINAL assertions (the standing rule: every `sat` must be checkable by
/// evaluating the original term against the lifted model) had no choice but to
/// solve a second time. This carries the arena, the assertion stack that was
/// actually decided, and the front door's own model out of the *same* run, so
/// the replay checks exactly what was decided.
///
/// # Reading `assertions` and `model`
///
/// `model` is `Some` only when the **flat bounded encoding** decided `Sat` —
/// i.e. the verdict came from [`crate::solve`] over `assertions`, in
/// [`SmtLibSolved::script`]'s arena, so
/// `check_model(&solved.script.arena, &solved.assertions, model)` is the
/// canonical replay and is meaningful.
///
/// `model` is `None` — with `assertions` left empty — for every verdict that
/// did not come from that path: `unsat`, `unknown`, an ingest that ran out of
/// budget before a script existed, and the source-level string/FP routes, whose
/// witnesses are checked by their own replay against the raw source expressions
/// and are NOT an assignment to the flat arena's assertion stack. Handing such a
/// model to `check_model` against an empty assertion list would return `true`
/// for a query the flat view never saw, which is a claim this type refuses to
/// make.
#[derive(Debug)]
pub struct SmtLibSolved {
    /// The verdict, identical to what [`solve_smtlib`] returns for this input.
    pub outcome: SmtLibOutcome,
    /// The parsed script, kept alive because `assertions` index its arena.
    pub script: Script,
    /// The active assertion stack the flat encoding decided; empty when the
    /// verdict came from a route that never built the flat view.
    pub assertions: Vec<TermId>,
    /// The front door's own satisfying assignment over `script.arena`, present
    /// exactly when the flat path decided `Sat` (see the type docs).
    pub model: Option<Model>,
}

impl SmtLibSolved {
    /// Check the word-route assignment on the source assertions from this run.
    /// Returns `None` without a complete, supported word witness. Never uses
    /// defaults, packed values or a second solve to supply missing bindings.
    #[must_use]
    pub fn replay_source_words(&self) -> Option<bool> {
        let problem = self.script.source_string_sat_problem.as_ref()?;
        problem.check_word_bindings(&self.source_word_bindings()?)
    }

    /// Re-evaluate the original length-coupled assertions with the retained
    /// sequence and integer model. The packed view remains unavailable when
    /// the concrete words exceed its length bound.
    #[must_use]
    pub fn replay_source_length(&self) -> Option<bool> {
        let problem = self.script.source_string_sat_problem.as_ref()?;
        problem.check_length_witness(&self.source_length_witness()?)
    }

    /// Decode the packed model and re-evaluate every original string assertion.
    ///
    /// Returns `None` when the source subject or a required binding is missing,
    /// or when bounded source evaluation declines.
    #[must_use]
    pub fn replay_source_packed(&self) -> Option<bool> {
        let model = self.model.as_ref()?;
        let problem = self.script.source_string_sat_problem.as_ref()?;
        let strings = problem.string_variables().map(|(name, source)| {
            let declared = self.script.arena.find_symbol(name)?;
            let &(_, maximum) = self.script.declared_strings.iter().find(|&&(symbol, _)| symbol == declared)?;
            let value = model.get_ref(declared)?;
            let width = match value {
                Value::Bv { width, .. } => *width,
                Value::WideBv(bits) => bits.width(),
                _ => return None,
            };
            if packed_string_max_len(width) != Some(maximum) {
                return None;
            }
            let bytes = axeyum_smtlib::decode_packed_string_value(value)?;
            Some((source, bytes.into_iter().map(u32::from).collect()))
        }).collect::<Option<_>>()?;
        let integers = problem.integer_symbols().map(|symbol| {
            let Value::Int(value) = model.get_ref(symbol)? else {
                return None;
            };
            Some((symbol, *value))
        }).collect::<Option<_>>()?;
        problem.check_concrete_witness(&axeyum_smtlib::SourceStringWitness { strings, integers })
    }

    /// Recover the string and integer bindings for source-length replay.
    /// Keeping the witness and source expressions is sufficient for replay.
    #[must_use]
    pub fn source_length_witness(&self) -> Option<axeyum_smtlib::SourceStringWitness> {
        let CheckResult::Sat(model) = &self.outcome.result else {
            return None;
        };
        let problem = self.script.source_string_sat_problem.as_ref()?;
        let strings = self.source_length_bindings()?;
        length_model_witness(model, problem, &strings)
    }

    pub(crate) fn source_length_bindings(&self) -> Option<Vec<(SymbolId, SymbolId)>> {
        if self.model.is_some() || self.script.length_skeleton.is_empty() {
            return None;
        }
        let problem = self.script.source_string_sat_problem.as_ref()?;
        let mut bindings = Vec::new();
        for (name, source_symbol) in problem.string_variables() {
            if bindings.len() >= 32 {
                return None;
            }
            let symbol = self.script.arena.find_internal_symbol(&format!("!weq!{name}"))?;
            bindings.push((source_symbol, symbol));
        }
        Some(bindings)
    }

    /// Recover the exact word assignments used by [`Self::replay_source_words`].
    /// Consumers retaining only the source problem can discard the packed
    /// arena. The assignment alone does not establish that the assertions hold.
    #[must_use]
    pub fn source_word_bindings(&self) -> Option<BTreeMap<String, Vec<u32>>> {
        let CheckResult::Sat(model) = &self.outcome.result else {
            return None;
        };
        let problem = self.script.source_string_sat_problem.as_ref()?;
        let mut bindings = BTreeMap::new();
        for (name, _) in problem.string_variables() {
            if bindings.len() >= 32 {
                return None;
            }
            let sym = self
                .script
                .arena
                .find_internal_symbol(&format!("!weq!{name}"))?;
            let word = Self::checked_word(model.get_ref(sym)?)?;
            bindings.insert(name.to_owned(), word);
        }
        Some(bindings)
    }

    /// Recheck the prepared Boolean word constraints on this SAT assignment.
    /// Membership atoms are proxies, so also recompute their definitions.
    /// This shares the producer's regex semantics. It is a consistency check,
    /// not independent certification of the translation or matcher.
    pub fn replay_word_skeleton(&self) -> Option<bool> {
        let CheckResult::Sat(model) = &self.outcome.result else {
            return None;
        };
        let script = &self.script;
        if script.word_only_fallback.is_some() {
            let names = script.fallback_membership_symbols();
            if names.is_empty()
                || script.check_sats != 1
                || script.word_skeleton_memberships.is_empty()
            {
                return None;
            }
            for (_, symbol) in names {
                Self::checked_word(model.get_ref(*symbol)?)?;
            }
        }
        if script.check_sats > 1
            || script.word_skeleton.is_empty()
            || script.word_skeleton_opaque_terms != 0
        {
            return None;
        }
        let mut symbols = std::collections::BTreeSet::new();
        for &term in &script.word_skeleton {
            collect_symbols(&script.arena, term, &mut symbols);
        }
        for symbol in symbols {
            match model.get_ref(symbol)? {
                Value::Bool(_) => {}
                value => {
                    Self::checked_word(value)?;
                }
            }
        }
        let mut valid = true;
        let mut remaining = 4096_usize;
        let mut work = 1_000_000_usize;
        for (atom, operand, regex) in &script.word_skeleton_memberships {
            let TermNode::Symbol(proxy) = script.arena.node(*atom) else {
                return None;
            };
            let Value::Bool(claim) = model.get_ref(*proxy)? else {
                return None;
            };
            let points = Self::checked_word(model.get_ref(*operand)?)?;
            let mut stack = vec![(regex, 1)];
            while let Some((node, depth)) = stack.pop() {
                use axeyum_strings::regex::Regex;
                remaining = remaining.checked_sub(1)?;
                work = work.checked_sub((points.len() + 1).pow(2))?;
                if depth > 64 {
                    return None;
                }
                match node {
                    Regex::Loop { inner, lo, hi } => {
                        if *lo > 64 || hi.is_some_and(|n| n > 64) {
                            return None;
                        }
                        stack.push((inner, depth + 1));
                    }
                    Regex::Concat(a, b) | Regex::Union(a, b) | Regex::Inter(a, b) => {
                        stack.push((a, depth + 1));
                        stack.push((b, depth + 1));
                    }
                    Regex::Comp(inner) | Regex::Star(inner) => stack.push((inner, depth + 1)),
                    Regex::Empty | Regex::None | Regex::Pred(_) => {}
                }
            }
            valid &= axeyum_strings::regex::matches(regex, &points) == *claim;
        }
        Some(crate::check_model(&script.arena, &script.word_skeleton, model).ok()? && valid)
    }

    fn checked_word(value: &Value) -> Option<Vec<u32>> {
        let Value::Seq(elements) = value else {
            return None;
        };
        if elements.len() > 128 {
            return None;
        }
        elements
            .iter()
            .map(|element| match element {
                Value::Bv {
                    width: Sort::STRING_ELEM_WIDTH,
                    value,
                } if *value <= 0x2ffff => u32::try_from(*value).ok(),
                _ => None,
            })
            .collect()
    }

    /// A verdict with no replayable flat view: an empty assertion stack and no
    /// model, regardless of what the result carries.
    fn without_replay(script: Script, result: CheckResult) -> Self {
        Self {
            outcome: SmtLibOutcome {
                result,
                logic: script.logic.clone(),
                expected_status: script.status.clone(),
            },
            script,
            assertions: Vec::new(),
            model: None,
        }
    }
}

#[derive(Debug, Clone)]
struct SmtLibSingleQuery {
    assertions: Vec<TermId>,
    assertion_names: Vec<Option<String>>,
}

/// The bounded-string `unsat` gate (P2.7 A.2), extracted from a parsed
/// [`Script`] so it can be applied per `check-sat` alongside a disjoint
/// `&mut script.arena` borrow.
///
/// ADR-0029's contract is "strings up to `max_len` decide soundly; longer ones
/// are `Unsupported`, never wrong" — but an `unsat` of the *lowered* query is a
/// priori only `unsat` **within the encoding bound**: the packed representation
/// asserts `len(s) ≤ max_len` as an encoding artifact, while in the real
/// (unbounded) string theory a longer witness may exist (e.g. `(= (str.len s)
/// 9)` with `STRING_MAX_LEN = 8` is `sat`). [`StringGate::confirm`] keeps an
/// `unsat` only when it is provably bound-independent.
struct StringGate {
    /// The script used the bounded string/sequence encoding at all.
    active: bool,
    /// `original → abstraction` rewrite pairs ([`Script::len_abstraction_map`]).
    map: HashMap<TermId, TermId>,
    /// Universally-true abstraction side facts ([`Script::len_abstraction_facts`]).
    facts: Vec<TermId>,
    /// Encoding-bound facts ([`Script::len_abstraction_bounds`]) — bite-detector
    /// input only, never part of the sound abstraction.
    bounds: Vec<TermId>,
    /// A coarsely-abstracted atom (`str.<`/`str.<=`/`str.in_re`) is present:
    /// the length abstraction may miss a bound bite, so only a step-1-confirmed
    /// `unsat` may pass ([`Script::len_abstraction_coarse`]).
    coarse: bool,
}

impl StringGate {
    fn from_script(script: &Script) -> Self {
        StringGate {
            active: script.uses_bounded_strings,
            map: script.len_abstraction_map.iter().copied().collect(),
            facts: script.len_abstraction_facts.clone(),
            bounds: script.len_abstraction_bounds.clone(),
            coarse: script.len_abstraction_coarse,
        }
    }

    /// Decides `assertions`, downgrading a bound-suspect `unsat` to `unknown`:
    ///
    /// 1. **Unbounded length abstraction**: rewrite the active assertions
    ///    through the abstraction map (string atoms → `fresh_bool ∧ implied
    ///    length fact`; `str.len`-bridges → shared unbounded length variables)
    ///    plus the side facts, and re-decide. The rewritten query carries *no*
    ///    encoding bound and is a relaxation of the real string semantics, so
    ///    its `unsat` transfers — the bounded `unsat` is confirmed.
    /// 2. Otherwise the bounded refutation is unconfirmed — report an honest
    ///    `unknown`. Pure-BV content constraints can themselves force a witness
    ///    past the packed bound (`prefixof("a"*M, s) ∧ contains(s, "b")`), so
    ///    removing only the BV→Int bridge is not sufficient confirmation.
    ///
    /// It also **upgrades** an `unknown` verdict to `unsat` when the same
    /// unbounded length/code abstraction (steps 1/1a only) is itself `unsat`:
    /// because the abstraction is a sound relaxation, its `unsat` proves the
    /// original `unsat` regardless of why the bounded path was undecided (e.g. a
    /// code-point range/arithmetic conflict the bounded integer bit-blast could
    /// not close — `str-code-unsat*`). The bite detector and coarse guard stay
    /// `unsat`-input-only because they only downgrade a bounded `unsat`.
    fn confirm(
        &self,
        arena: &mut TermArena,
        assertions: &[TermId],
        config: &SolverConfig,
        result: CheckResult,
    ) -> Result<CheckResult, SolverError> {
        if !self.active {
            return Ok(result);
        }
        // Neither an `unsat` (to confirm/downgrade) nor an `unknown` (a candidate
        // for a sound-relaxation refutation upgrade) — pass through.
        if !matches!(result, CheckResult::Unsat | CheckResult::Unknown(_)) {
            return Ok(result);
        }
        // An `unsat` input runs the full confirm/downgrade machinery (steps
        // 1/1a/1.5/coarse). An `unknown` input runs *only* the sound-relaxation
        // refutation (steps 1/1a): the unbounded length/code abstraction being
        // itself `unsat` proves the original `unsat` no matter why the bounded
        // path was undecided (e.g. a code-arithmetic conflict the bounded integer
        // bit-blast could not close). The bite detector and coarse guard are
        // `unsat`-input-only because they only downgrade a bounded `unsat`.
        let is_unsat_input = matches!(result, CheckResult::Unsat);
        // Quantifier guard: the abstraction map replaces *atoms*, and an atom
        // inside a quantifier body may depend on the bound variable — a single
        // fresh Boolean cannot represent it for every instantiation, so the
        // rewritten query would not be a relaxation. Skip the abstraction-based
        // steps and conservatively downgrade an unconfirmed bounded `unsat`.
        let has_quantifier = {
            let mut seen: std::collections::HashSet<TermId> = std::collections::HashSet::new();
            let mut stack: Vec<TermId> = assertions.to_vec();
            let mut found = false;
            while let Some(t) = stack.pop() {
                if !seen.insert(t) {
                    continue;
                }
                if let TermNode::App { op, args } = arena.node(t) {
                    if matches!(op, Op::Forall(_) | Op::Exists(_)) {
                        found = true;
                        break;
                    }
                    stack.extend(args.iter().copied());
                }
            }
            found
        };
        // Step 1 — the unbounded length abstraction refutes?
        if !has_quantifier && !self.map.is_empty() {
            let mut memo: HashMap<TermId, TermId> = HashMap::new();
            let mut abstracted_assertions = Vec::with_capacity(assertions.len());
            for &a in assertions {
                abstracted_assertions.push(
                    axeyum_rewrite::replace_subterms(arena, a, &self.map, &mut memo)
                        .map_err(|e| SolverError::Backend(e.to_string()))?,
                );
            }
            let mut abstracted = Vec::with_capacity(abstracted_assertions.len() + self.facts.len());
            abstracted.extend(abstracted_assertions.iter().copied());
            abstracted.extend(self.facts.iter().copied());
            // Step 1a — the LIA length **projection**, tried FIRST. The bounded
            // encoding emits per-string-variable well-formedness constraints
            // (padding above the length field is zero) that pass through the
            // abstraction as pure bit-vectors; mixed with the length facts' `Int`
            // atoms they defeat the exact refuters (a free `BitVec` forces the
            // sat-only bounded-integer path, which returns `unknown` rather than
            // the true `unsat` — e.g. `xx = xx ++ yy ∧ len(yy) > len(xx)`).
            // Dropping every abstracted assertion that carries no `Int` subterm
            // is a **sound weakening**: removing constraints only *adds* models,
            // so an `unsat` of the subset still implies the full abstraction
            // (hence the real theory) is `unsat`. The kept subset is pure
            // Bool+LIA, which the length refuters decide — cheaply, which is why
            // it runs before the full abstraction: the full solve can burn the
            // whole budget in the bounded-integer path on large scripts
            // (full_str_int) whose refutation lives entirely in the projection.
            let mut projected: Vec<TermId> = abstracted_assertions
                .iter()
                .copied()
                .filter(|&a| mentions_int_sort(arena, a))
                .collect();
            if projected.len() < abstracted_assertions.len() {
                projected.extend(self.facts.iter().copied());
                if matches!(solve(arena, &projected, config)?, CheckResult::Unsat) {
                    return Ok(CheckResult::Unsat);
                }
            }
            // Step 1b — the **bit-vector-free** projection: keep every abstracted
            // assertion with no `BitVec`-sorted subterm. Same sound-weakening
            // argument (dropping assertions only adds models), but a different
            // subset from step 1a: generated Boolean-glue scripts (kaluza
            // `(= T_5 (not T_4)) ∧ T_5 ∧ T_4'`) tie string atoms together
            // through *pure-Bool* assertions that carry no `Int` subterm, so the
            // Int-mentions projection drops exactly the glue the refutation
            // needs. The BV-free subset keeps the glue and stays pure Bool+LIA
            // — decidable by the exact refuters.
            let bv_free: Vec<TermId> = abstracted_assertions
                .iter()
                .copied()
                .filter(|&a| !mentions_bv_sort(arena, a))
                .collect();
            if bv_free.len() < abstracted_assertions.len() {
                let mut bv_free = bv_free;
                bv_free.extend(self.facts.iter().copied());
                if matches!(solve(arena, &bv_free, config)?, CheckResult::Unsat) {
                    return Ok(CheckResult::Unsat);
                }
            }
            let full = solve(arena, &abstracted, config)?;
            if matches!(full, CheckResult::Unsat) {
                return Ok(CheckResult::Unsat);
            }
            // Step 1.5 — bound-bite detector: the same length system WITH the
            // encoding bounds (`len(v) ≤ max_len`) being unsatisfiable — while
            // step 1 could not refute it unbounded — proves the recorded length
            // facts force some length past the encoding bound. The bounded
            // `unsat` is then an artifact of the encoding (a real model may use
            // longer strings), so downgrade. A downgrade is always sound.
            if is_unsat_input && !self.bounds.is_empty() {
                let mut with_bounds = abstracted;
                with_bounds.extend(self.bounds.iter().copied());
                if matches!(solve(arena, &with_bounds, config)?, CheckResult::Unsat) {
                    return Ok(CheckResult::Unknown(UnknownReason {
                        kind: UnknownKind::Incomplete,
                        detail: "bounded-string unsat is an encoding-bound artifact: the                                  recorded length facts force a length past the bound                                  (P2.7 A.2 bite detector)"
                            .to_owned(),
                    }));
                }
            }
        }
        // An `unknown` input reaches here only when the sound abstraction did not
        // refute it — leave the honest `unknown` verdict as-is.
        if !is_unsat_input {
            return Ok(result);
        }
        // A coarsely-abstracted atom (`str.<`, `str.in_re`) means the length
        // abstraction can miss a bound bite (a real model may exist only past
        // the bound while every recorded fact fits within it — e.g.
        // `"aaaaaaaa" < s < "aaaaaaab"` needs `len(s) ≥ 9` with no length fact
        // saying so). Only the step-1 confirmation is sound then.
        if self.coarse {
            return Ok(CheckResult::Unknown(UnknownReason {
                kind: UnknownKind::Incomplete,
                detail: "bounded-string unsat with a coarsely-abstracted atom \
                         (str.</str.<=/str.in_re); not confirmed bound-independent \
                         (P2.7 A.2)"
                    .to_owned(),
            }));
        }
        Ok(CheckResult::Unknown(UnknownReason {
            kind: UnknownKind::Incomplete,
            detail: "no model within the bounded integer width; bounded-string unsat was not \
                     confirmed by the unbounded length abstraction (P2.7 A.2)"
                .to_owned(),
        }))
    }
}

/// Applies the bounded-string `unsat` gate (P2.7 A.2 / ADR-0052) to a verdict
/// obtained by solving a parsed [`Script`]'s (possibly rewritten) assertions
/// directly — for harnesses (e.g. `axeyum-bench`) that bypass [`solve_smtlib`]
/// and call [`crate::solve`] on `script.arena` themselves. A non-`unsat`
/// verdict and a string-free script pass through unchanged; a bounded-string
/// `unsat` is confirmed bound-independent or downgraded to an honest
/// `unknown`, exactly as at the [`solve_smtlib`] front door.
///
/// # Errors
///
/// Any [`SolverError`] from the confirmation solves.
pub fn confirm_bounded_string_verdict(
    script: &mut Script,
    assertions: &[TermId],
    config: &SolverConfig,
    result: CheckResult,
) -> Result<CheckResult, SolverError> {
    let gate = StringGate::from_script(script);
    let confirmed = gate.confirm(&mut script.arena, assertions, config, result)?;
    let confirmed = apply_source_string_semantic_unsat(script, confirmed);
    // Word-equation second-chance route (ADR-0053, T-B.4b), same as the
    // `solve_smtlib` front door: adds `sat` only where the verdict is `unknown`.
    Ok(apply_word_route(script, config, confirmed))
}

/// Attempts the bounded-string **`unknown` ⇒ `unsat` upgrade** (P2.7 A.2
/// code/len↔LIA): runs the unbounded length/code abstraction (a sound
/// relaxation) on a script whose bounded solve was left `unknown`, returning
/// [`CheckResult::Unsat`] when the abstraction itself refutes (proving the
/// original `unsat` bound-independent — e.g. a `str.to_code` range/arithmetic
/// conflict the bounded integer bit-blast could not close). Otherwise returns
/// [`CheckResult::Unknown`] unchanged. For harnesses (e.g. `axeyum-bench`) that
/// hold only the stringified verdict and cannot build a [`CheckResult::Unknown`]
/// themselves ([`UnknownReason`] is `#[non_exhaustive]`).
///
/// This is the upgrade-only companion to [`confirm_bounded_string_verdict`]
/// (which confirms/downgrades an `unsat`); it never manufactures a `sat` and
/// only ever returns `unsat` through the sound abstraction.
///
/// # Errors
///
/// Any [`SolverError`] from the abstraction solves.
pub fn upgrade_bounded_string_unknown(
    script: &mut Script,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<CheckResult, SolverError> {
    let gate = StringGate::from_script(script);
    let unknown = CheckResult::Unknown(UnknownReason {
        kind: UnknownKind::Incomplete,
        detail: String::new(),
    });
    let confirmed = gate.confirm(&mut script.arena, assertions, config, unknown)?;
    Ok(apply_source_string_semantic_unsat(script, confirmed))
}

/// Whether `t` has any `BitVec`-sorted subterm — used by the step-1b BV-free
/// projection to keep only pure Bool+LIA abstracted assertions (packed-string
/// well-formedness constraints carry `BitVec` content and are dropped; see the
/// projection comment for the soundness argument).
fn mentions_bv_sort(arena: &TermArena, t: TermId) -> bool {
    fn go(arena: &TermArena, t: TermId, memo: &mut HashMap<TermId, bool>) -> bool {
        if let Some(&b) = memo.get(&t) {
            return b;
        }
        let b = matches!(arena.sort_of(t), Sort::BitVec(_))
            || match arena.node(t) {
                TermNode::App { args, .. } => {
                    let args = args.clone();
                    args.iter().any(|&a| go(arena, a, memo))
                }
                _ => false,
            };
        memo.insert(t, b);
        b
    }
    go(arena, t, &mut HashMap::new())
}

/// Whether `t` has any `Int`-sorted subterm — used by the step-1a LIA
/// projection to keep only length-relevant abstracted assertions (the pure
/// bit-vector well-formedness constraints, which carry no `Int`, are dropped;
/// see the projection comment for the soundness argument).
fn mentions_int_sort(arena: &TermArena, t: TermId) -> bool {
    fn go(arena: &TermArena, t: TermId, memo: &mut HashMap<TermId, bool>) -> bool {
        if let Some(&b) = memo.get(&t) {
            return b;
        }
        let b = arena.sort_of(t) == Sort::Int
            || match arena.node(t) {
                TermNode::App { args, .. } => {
                    let args = args.clone();
                    args.iter().any(|&a| go(arena, a, memo))
                }
                _ => false,
            };
        memo.insert(t, b);
        b
    }
    go(arena, t, &mut HashMap::new())
}

/// Each push command opens a run of identical assertion depths. Keeping
/// one entry per command bounds space by script size even for `u32::MAX`.
/// A script has at most `usize::MAX` commands, so their u32 counts fit u128.
#[derive(Default)]
struct AssertionScopes {
    runs: Vec<(u32, usize)>,
    levels: u128,
}

impl AssertionScopes {
    fn push(&mut self, count: u32, depth: usize) {
        if count != 0 {
            self.levels += u128::from(count);
            self.runs.push((count, depth));
        }
    }

    /// Validate the entire operation before changing any state. Return the
    /// final depth only, since popping can only decrease assertion depth.
    fn pop(&mut self, mut count: u32) -> Result<Option<usize>, String> {
        if u128::from(count) > self.levels {
            return Err(format!(
                "cannot pop {count} levels with {} open",
                self.levels
            ));
        }
        self.levels -= u128::from(count);
        let mut depth = None;
        while count != 0 {
            let (remaining, start) = self.runs.last_mut().expect("validated level count");
            depth = Some(*start);
            let take = count.min(*remaining);
            *remaining -= take;
            count -= take;
            if *remaining == 0 {
                self.runs.pop();
            }
        }
        Ok(depth)
    }

    fn clear(&mut self) {
        self.runs.clear();
        self.levels = 0;
    }
}

/// The flat assertions of the single checked query, including one-shot
/// assumptions. Without a check, return the final active assertions.
/// IDs belong to the supplied script's arena.
///
/// # Errors
///
/// Rejects source-only views, multiple checks and invalid scope pops.
pub fn smtlib_query_assertions(script: &Script) -> Result<Vec<TermId>, SolverError> {
    Ok(smtlib_single_query(script)?.assertions)
}

/// Selects the same single active query as [`smtlib_query_assertions`],
/// preserving the corresponding assertion names. One-shot assumptions
/// are unnamed.
///
/// # Errors
///
/// Rejects source-only views, multiple checks and invalid scope pops.
pub fn smtlib_query_assertions_with_names(
    script: &Script,
) -> Result<(Vec<TermId>, Vec<Option<String>>), SolverError> {
    let query = smtlib_single_query(script)?;
    Ok((query.assertions, query.assertion_names))
}

fn smtlib_single_query(script: &Script) -> Result<SmtLibSingleQuery, SolverError> {
    if script.word_only_fallback.is_some() {
        return Err(SolverError::Unsupported(
            "source-only string query has no packed assertion view".to_owned(),
        ));
    }
    if script.check_sats > 1 {
        return Err(SolverError::Unsupported(
            "single-result SMT-LIB helper received multiple check-sat commands; use \
             solve_smtlib_incremental to get one result per query"
                .to_owned(),
        ));
    }

    let mut names_by_term = BTreeMap::<TermId, VecDeque<Option<String>>>::new();
    for (&assertion, name) in script.assertions.iter().zip(&script.assertion_names) {
        names_by_term
            .entry(assertion)
            .or_default()
            .push_back(name.clone());
    }

    let mut stack = Vec::<(TermId, Option<String>)>::new();
    let mut scopes = AssertionScopes::default();
    let mut queried_stack = None;
    for command in &script.commands {
        match command {
            ScriptCommand::Assert(term) => {
                let name = names_by_term
                    .get_mut(term)
                    .and_then(VecDeque::pop_front)
                    .unwrap_or(None);
                stack.push((*term, name));
            }
            ScriptCommand::Push(n) => {
                scopes.push(*n, stack.len());
            }
            ScriptCommand::Pop(n) => {
                if let Some(depth) = scopes.pop(*n).map_err(SolverError::Parse)? {
                    stack.truncate(depth);
                }
            }
            ScriptCommand::CheckSat => {
                queried_stack = Some(stack.clone());
            }
            ScriptCommand::CheckSatAssuming(assumptions) => {
                let mut with_assumptions = stack.clone();
                with_assumptions.extend(assumptions.iter().copied().map(|term| (term, None)));
                queried_stack = Some(with_assumptions);
            }
            ScriptCommand::ResetAssertions => {
                stack.clear();
                scopes.clear();
            }
            // Output/metadata commands do not move the assertion stack, which is
            // all this walk reconstructs. Listed rather than wildcarded so a new
            // command that DOES move it cannot be added silently.
            ScriptCommand::GetAssertions
            | ScriptCommand::SetLogic(_)
            | ScriptCommand::SetOption { .. }
            | ScriptCommand::GetModel
            | ScriptCommand::GetValue(_)
            | ScriptCommand::GetUnsatCore
            | ScriptCommand::GetProof
            | ScriptCommand::Echo(_)
            | ScriptCommand::Accepted
            | ScriptCommand::GetOption(_)
            | ScriptCommand::UnansweredOutput(_) => {}
        }
    }

    let active = queried_stack.unwrap_or(stack);
    let (assertions, assertion_names) = active.into_iter().unzip();
    Ok(SmtLibSingleQuery {
        assertions,
        assertion_names,
    })
}

std::thread_local! {
    /// Whether front-door stage timing (currently: parse) is being collected
    /// on this thread. See [`FrontDoorStatsGuard`].
    static COLLECT_FRONT_DOOR_STATS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Cumulative parse wall time for the current front-door call, across
    /// every [`solve_smtlib_at_string_bound`] invocation on this thread since
    /// the active [`FrontDoorStatsGuard`] was created (the string-bound
    /// ladder can call it more than once per `solve_smtlib`/
    /// `solve_smtlib_with_model` call).
    static PARSE_TIME_ACCUM: std::cell::Cell<Duration> =
        const { std::cell::Cell::new(Duration::ZERO) };
}

/// Whether front-door stage timing is currently enabled on this thread.
fn front_door_stats_collecting() -> bool {
    COLLECT_FRONT_DOOR_STATS.with(std::cell::Cell::get)
}

/// Adds `elapsed` to this thread's cumulative parse-time accumulator. Only
/// called from a site already gated on [`front_door_stats_collecting`]
/// returning `true` (see the call site in [`solve_smtlib_at_string_bound`]),
/// so this itself does not re-check the flag.
fn record_parse_time(elapsed: Duration) {
    let total = PARSE_TIME_ACCUM.with(|c| {
        let total = c.get() + elapsed;
        c.set(total);
        total
    });
    // Mirror onto the cross-thread board (`crate::live_instruments`) so a
    // watchdog that fires later in the query can still say how much of the
    // budget went to ingest. `Complete` because the parse it accounts for
    // returned; the accumulator may still grow if a further ladder rung parses
    // again.
    crate::live_instruments::publish_live(
        crate::live_instruments::instrument::FRONT_DOOR,
        FrontDoorStats { parse: total },
        crate::live_instruments::Sampled::Complete,
    );
}

/// Enables front-door stage timing (currently just cumulative parse time; see
/// [`FrontDoorStats`]) for every [`solve_smtlib`]/[`solve_smtlib_with_model`]
/// call on this thread for the lifetime of the returned guard, restoring the
/// previous setting on drop. Resets the accumulator to zero on `enable()`, so
/// each guard's lifetime reports only what happened while it was live — same
/// convention as `cdclt::TheoryLayerStatsGuard` /
/// `layers::BvLayerStatsGuard`, the two other opt-in, off-by-default,
/// thread-local diagnostics `--trace` composes.
pub struct FrontDoorStatsGuard(bool);

impl FrontDoorStatsGuard {
    /// Enables collection for the lifetime of the returned guard.
    #[must_use]
    pub fn enable() -> Self {
        let previous = COLLECT_FRONT_DOOR_STATS.with(|c| c.replace(true));
        PARSE_TIME_ACCUM.with(|c| c.set(Duration::ZERO));
        FrontDoorStatsGuard(previous)
    }
}

impl Drop for FrontDoorStatsGuard {
    fn drop(&mut self) {
        COLLECT_FRONT_DOOR_STATS.with(|c| c.set(self.0));
    }
}

/// Front-door stage timing collected while a [`FrontDoorStatsGuard`] was
/// active. Currently one field; the type exists (rather than a bare
/// `Duration`) so a later stage (e.g. a distinct rewrite/preprocess timer)
/// can be added without changing every caller's shape.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub struct FrontDoorStats {
    /// Cumulative wall time inside `axeyum_smtlib::parse_session_with_string_bound_within`
    /// for the most recent front-door call on this thread, summed across
    /// every string-bound-ladder rung that ran.
    pub parse: Duration,
}

/// The [`FrontDoorStats`] accumulated on this thread since the active
/// [`FrontDoorStatsGuard`] (or the most recently dropped one) was created.
/// Reading is independent of whether the guard is still live — the intended
/// use is to read this right after a guarded `solve_smtlib` call returns and
/// the guard has already dropped, exactly like
/// `cdclt::last_theory_layer_stats`.
///
/// This has no `None` case: unlike `last_theory_layer_stats` (which reports
/// `None` when no `CdclT` search ran at all — a real, common outcome, e.g.
/// `sat-bv` decided the query), parse runs on literally every front-door
/// call, so `Duration::ZERO` here always means "collection was never enabled
/// on this thread" rather than "the stage did not run". Callers gate on
/// whether they enabled a [`FrontDoorStatsGuard`] in the first place, the
/// same way `smtcomp_cli`'s `trace_mode` gates every other opt-in lever.
#[must_use]
pub fn last_front_door_stats() -> FrontDoorStats {
    FrontDoorStats {
        parse: PARSE_TIME_ACCUM.with(std::cell::Cell::get),
    }
}

/// Parses an SMT-LIB 2 script and decides it — the text front door.
///
/// For a script with zero or one `check-sat`/`check-sat-assuming`, the active
/// assertion stack at that query is decided by [`crate::solve`], honoring
/// `push`/`pop`, `check-sat-assuming`, and `reset-assertions` semantics. Scripts
/// with multiple queries should use [`solve_smtlib_incremental`], because this
/// helper has a single-result return type. The returned
/// [`SmtLibOutcome::expected_status`] reflects the script's own declared
/// `:status` and is left for the caller to compare against
/// [`SmtLibOutcome::result`].
///
/// # Errors
///
/// - [`SolverError::Parse`] when the text is malformed or uses an SMT-LIB
///   construct outside the supported fragment.
/// - any [`SolverError`] from [`crate::solve`] (e.g. a non-Boolean assertion or
///   an internal backend failure).
pub fn solve_smtlib(input: &str, config: &SolverConfig) -> Result<SmtLibOutcome, SolverError> {
    Ok(solve_smtlib_with_model(input, config)?.outcome)
}

/// [`solve_smtlib`] that also hands back what is needed to re-check the answer.
///
/// This is the front door itself — [`solve_smtlib`] is a projection of it, so
/// the two cannot report different verdicts for the same input. It returns the
/// arena the decided terms live in, the assertion stack that was decided, and
/// the run's own model, so a caller can replay a `sat` with
/// [`crate::check_model`] **without solving again**. See [`SmtLibSolved`] for
/// when `model`/`assertions` are populated.
///
/// # Errors
///
/// - [`SolverError::Parse`] when the text is malformed or uses an SMT-LIB
///   construct outside the supported fragment.
/// - any [`SolverError`] from [`crate::solve`].
pub fn solve_smtlib_with_model(
    input: &str,
    config: &SolverConfig,
) -> Result<SmtLibSolved, SolverError> {
    // One deadline for the WHOLE front door, taken before the first attempt: the
    // ladder below must share `config.timeout` with the default rung, never start a
    // fresh full budget of its own.
    let started = crate::MonotonicInstant::now();
    let deadline = config
        .timeout
        .and_then(|t| crate::MonotonicInstant::now().checked_add(t));
    let solved = solve_smtlib_at_string_bound(input, config, DEFAULT_STRING_BOUND)?;
    let mut solved = apply_string_bound_ladder(input, config, deadline, solved);
    // ADR-2140: a preference other than `Any` finishes the model here -- the
    // magnitude ladder under `LeastUnsigned`, the replay-checked shrink under
    // both. Over every declared constant, because the config has no way to
    // name a subset; `solve_smtlib_least_witness` is the entry that takes one.
    apply_model_preference(&mut solved, config, deadline, started);
    restrict_single_query_model(&mut solved);
    Ok(solved)
}

/// The budgets of the replay-checked model shrink (ADR-2140); the same
/// constants and the same deadline rule for the warm engine and this front
/// door.
pub use crate::incremental::{MODEL_SHRINK_EVALUATIONS, MODEL_SHRINK_MIN_BUDGET, shrink_deadline};

/// Finishes a decided query's model according to `config.model_preference`
/// (ADR-2140): nothing under `Any`; the replay-checked shrink under
/// `PreferZero`; the magnitude ladder over every declared bit-vector constant
/// and then the shrink within the winning rung under `LeastUnsigned`.
///
/// Only the MODEL can change. A verdict other than `sat`, or a `sat` from a
/// route that never built the flat view, passes through untouched.
///
/// `started` is when the query began: the shrink's own time budget is what
/// the solve spent ([`shrink_deadline`]), with a 100 ms floor capped by the query
/// deadline. Each replay already underway can finish after that deadline.
fn apply_model_preference(
    solved: &mut SmtLibSolved,
    config: &SolverConfig,
    deadline: Option<crate::MonotonicInstant>,
    started: crate::MonotonicInstant,
) {
    if axeyum_ir::stop::past_deadline(deadline) {
        return;
    }
    match config.model_preference {
        ModelPreference::Any => {}
        ModelPreference::PreferZero => {
            if !matches!(solved.outcome.result, CheckResult::Sat(_)) || solved.assertions.is_empty()
            {
                return;
            }
            let symbols = preference_symbols(&solved.script, 0);
            let Some(mut model) = solved.model.clone() else {
                return;
            };
            shrink_model_toward_zero(
                &solved.script.arena,
                &solved.assertions,
                &symbols,
                &mut model,
                shrink_deadline(deadline, started.elapsed()),
            );
            solved.outcome.result = CheckResult::Sat(model.clone());
            solved.model = Some(model);
        }
        ModelPreference::LeastUnsigned => {
            let symbols = default_least_witness_symbols(&solved.script, 0);
            apply_least_witness(solved, &symbols, config, deadline, started);
        }
    }
}

// A backend may complete every symbol in the arena. Keep internal replay
// bindings and all nonsymbol components. Remove only later user constants.
fn restrict_query_model(
    script: &Script,
    index: usize,
    result: &mut CheckResult,
    flat: Option<&mut Model>,
) {
    let CheckResult::Sat(model) = result else {
        return;
    };
    if script.model_declarations_at(index).0.len() == script.model_symbols.len() {
        return;
    }
    let visible = script.model_symbol_filter_at(index);
    model.retain_symbols(&visible);
    if let Some(flat) = flat {
        flat.retain_symbols(visible);
    }
}

fn restrict_single_query_model(solved: &mut SmtLibSolved) {
    restrict_query_model(
        &solved.script,
        0,
        &mut solved.outcome.result,
        solved.model.as_mut(),
    );
}

/// The symbols a preference may rewrite: every declared `Bool` or bit-vector
/// constant of width `<= 128` that is not a packed `String`.
fn preference_symbols(script: &Script, index: usize) -> Vec<SymbolId> {
    script
        .model_declarations_at(index)
        .0
        .iter()
        .copied()
        .filter(|&s| matches!(script.arena.symbol(s).1, Sort::Bool | Sort::BitVec(1..=128)))
        .filter(|&s| !script.declared_strings.iter().any(|&(t, _)| t == s))
        .collect()
}

/// Greedily clears bits of `model` while the assertions still replay
/// (ADR-2140's `PreferZero` finishing pass), returning how many were cleared.
///
/// # Why this pass exists, and why the forced SAT phase alone was not enough
///
/// The SAT-core half of `PreferZero` decides every variable `false`. Measured
/// 2026-09-16 over the 15 `sat` fixtures of the committed `QF_BV` corpora,
/// that moved **0** models: the variables the search decides are Tseitin
/// GATE variables far more often than symbol input bits, and a gate decided
/// `false` propagates a `1` into an input through any negated AIG edge
/// (`v <-> (!a & b)` false, with `b` known true, forces `a = 1`). The
/// polarity a bit-blasted model shows on its INPUTS is therefore not the
/// polarity the core decided, and "prefer zero" has to be finished where the
/// inputs are visible: on the lifted model, against the original assertions.
///
/// Deterministic: symbols in declaration order, bits from the most
/// significant down, a `Bool` tried `false`; a candidate is kept iff
/// [`crate::check_model`] accepts it (an evaluator error counts as a
/// rejection). Bounded by [`MODEL_SHRINK_EVALUATIONS`] and by `deadline`.
/// Greedy from the top bit, this reaches the least UNSIGNED value obtainable
/// by clearing bits of the found witness -- a local minimum, never claimed as
/// the global one (`crate::optimize::minimize_bv` is the exact answer for one
/// objective).
fn shrink_model_toward_zero(
    arena: &TermArena,
    assertions: &[TermId],
    symbols: &[SymbolId],
    model: &mut Model,
    deadline: Option<crate::MonotonicInstant>,
) -> usize {
    let mut evaluations = 0usize;
    let mut cleared = 0usize;
    let out_of_budget = |evaluations: usize| {
        evaluations >= MODEL_SHRINK_EVALUATIONS || axeyum_ir::stop::past_deadline(deadline)
    };
    for &symbol in symbols {
        match model.get(symbol) {
            Some(Value::Bool(true)) => {
                if out_of_budget(evaluations) {
                    return cleared;
                }
                evaluations += 1;
                model.set(symbol, Value::Bool(false));
                if crate::check_model(arena, assertions, model).unwrap_or(false) {
                    cleared += 1;
                } else {
                    model.set(symbol, Value::Bool(true));
                }
            }
            Some(Value::Bv { width, value }) if value != 0 => {
                let mut current = value;
                for bit in (0..width).rev() {
                    if current & (1u128 << bit) == 0 {
                        continue;
                    }
                    if out_of_budget(evaluations) {
                        return cleared;
                    }
                    evaluations += 1;
                    let candidate = current & !(1u128 << bit);
                    model.set(
                        symbol,
                        Value::Bv {
                            width,
                            value: candidate,
                        },
                    );
                    if crate::check_model(arena, assertions, model).unwrap_or(false) {
                        current = candidate;
                        cleared += 1;
                    } else {
                        model.set(
                            symbol,
                            Value::Bv {
                                width,
                                value: current,
                            },
                        );
                    }
                }
            }
            _ => {}
        }
    }
    cleared
}

/// The magnitude bounds [`solve_smtlib_least_witness`] tries, smallest first
/// (ADR-2140).
///
/// The same ladder `python/examples/cindergraph_defects/check.py` re-solved
/// with by hand before this existed. Sparse and short on purpose: a rung is a
/// full re-solve, and the point of the ladder is a witness a reader can check
/// by hand -- a witness of magnitude 5,000 is not usefully smaller than one of
/// magnitude 50,000, so the ladder stops at 4,096 and returns the unbounded
/// model above it.
pub const LEAST_WITNESS_BOUNDS: [u128; 4] = [1, 16, 256, 4096];

/// A front-door verdict with the smallest-magnitude witness the bounded
/// re-solve ladder found (ADR-2140).
#[derive(Debug)]
pub struct LeastWitness {
    /// The verdict and model. On a `sat` where a rung succeeded, `outcome.result`
    /// and `model` are the RUNG's model -- one that satisfies the script's
    /// assertions AND the magnitude bound -- and `bound` says which rung. On a
    /// `sat` where no rung succeeded (or none applied), this is exactly what
    /// [`solve_smtlib_with_model`] returned.
    pub solved: SmtLibSolved,
    /// The magnitude bound the returned model satisfies: every bounded symbol
    /// `x` has `-bound <= x <= bound` as a two's-complement integer. `None`
    /// when the model is the unbounded one, or the verdict is not `sat`.
    pub bound: Option<u128>,
}

/// Decides `input` and, on a `sat`, re-solves under growing magnitude bounds
/// on `symbols` to return the smallest witness within
/// [`LEAST_WITNESS_BOUNDS`] (ADR-2140).
///
/// `symbols` names declared bit-vector constants; empty means every declared
/// bit-vector constant that is not a packed `String`. A name that is not a
/// declared bit-vector constant is ignored, not an error: the bound is a
/// preference over the witness, and a preference that cannot be expressed is
/// simply not applied. Each rung asserts `x ∈ [-b, b]` in two's complement for
/// every bounded symbol whose width admits it (a rung at or above `2^(w-1)`
/// bounds nothing on a `w`-bit symbol and is not asserted), and the first
/// rung whose extended query is `sat` wins; a rung's `unsat` or `unknown`
/// moves to the next. The rungs share `config.timeout` with the unbounded
/// solve, so the whole call is one budget.
///
/// **The verdict is the unbounded one.** A rung can only replace the MODEL of
/// a query already decided `sat`, and a rung's model satisfies the original
/// assertions by construction (it satisfies a superset), which is re-checked
/// with [`crate::check_model`] before it is accepted; a rung that fails that
/// check is skipped as if it had been `unsat`. An `unsat` or `unknown` is
/// returned untouched with `bound: None`.
///
/// Why two's-complement magnitude and not unsigned order: the witnesses a
/// defect reader wants are the wrap cases -- `a = 0xFFFFFFFF, b = 1` for
/// `a + b < a`, `len = -1` for a `len > 256` check that passes signed and
/// fails unsigned -- and those are magnitude 1, unreachable under an
/// unsigned bound of any size below the width.
///
/// # Errors
///
/// As [`solve_smtlib_with_model`]: the parse and the unbounded solve. A rung's
/// error is treated as that rung declining.
pub fn solve_smtlib_least_witness(
    input: &str,
    symbols: &[&str],
    config: &SolverConfig,
) -> Result<LeastWitness, SolverError> {
    let deadline = config
        .timeout
        .and_then(|t| crate::MonotonicInstant::now().checked_add(t));
    // The unbounded solve runs under `Any`/`PreferZero` as configured, but
    // never under `LeastUnsigned` -- that would run the ladder inside
    // `solve_smtlib_with_model` over ALL symbols and then again here over the
    // caller's subset, paying two ladders for one witness.
    let inner = if config.model_preference == ModelPreference::LeastUnsigned {
        config
            .clone()
            .with_model_preference(ModelPreference::PreferZero)
    } else {
        config.clone()
    };
    let started = crate::MonotonicInstant::now();
    let mut solved = solve_smtlib_with_model(input, &inner)?;
    let chosen: Vec<SymbolId> = if symbols.is_empty() {
        default_least_witness_symbols(&solved.script, 0)
    } else {
        default_least_witness_symbols(&solved.script, 0)
            .into_iter()
            .filter(|&s| symbols.contains(&solved.script.arena.symbol(s).0))
            .collect()
    };
    let bound = apply_least_witness(&mut solved, &chosen, config, deadline, started);
    restrict_single_query_model(&mut solved);
    Ok(LeastWitness { solved, bound })
}

/// The symbols the ladder bounds when the caller names none: every declared
/// constant of a bit-vector sort of width `<= 128` that is not a packed
/// `String` (ADR-0029 stores those as bit-vectors, and a string's "magnitude"
/// is not a thing a reader checks by hand).
fn default_least_witness_symbols(script: &Script, index: usize) -> Vec<SymbolId> {
    script
        .model_declarations_at(index)
        .0
        .iter()
        .copied()
        .filter(|&s| matches!(script.arena.symbol(s).1, Sort::BitVec(w) if w <= 128))
        .filter(|&s| !script.declared_strings.iter().any(|&(t, _)| t == s))
        .collect()
}

/// Runs the ladder over a decided [`SmtLibSolved`], replacing its model in
/// place when a rung succeeds; returns the rung's bound.
fn apply_least_witness(
    solved: &mut SmtLibSolved,
    symbols: &[SymbolId],
    config: &SolverConfig,
    deadline: Option<crate::MonotonicInstant>,
    started: crate::MonotonicInstant,
) -> Option<u128> {
    if axeyum_ir::stop::past_deadline(deadline)
        || !matches!(solved.outcome.result, CheckResult::Sat(_))
        || solved.assertions.is_empty()
    {
        // Not `sat`, or decided by a route that never built the flat view
        // (see `SmtLibSolved`): there is no assertion stack to extend.
        return None;
    }
    let assertions = solved.assertions.clone();
    if let Some((model, bound)) = least_witness_ladder(
        &mut solved.script,
        0,
        &assertions,
        symbols,
        config,
        deadline,
        started,
    ) {
        solved.outcome.result = CheckResult::Sat(model.clone());
        solved.model = Some(model);
        return Some(bound);
    }
    // No rung applied or succeeded: the unbounded model, finished the way
    // `PreferZero` finishes it, so `LeastUnsigned` is never WORSE than
    // `PreferZero` on a witness the ladder cannot bound.
    if axeyum_ir::stop::past_deadline(deadline) {
        return None;
    }
    if let Some(mut model) = solved.model.clone() {
        let shrinkable = preference_symbols(&solved.script, 0);
        shrink_model_toward_zero(
            &solved.script.arena,
            &assertions,
            &shrinkable,
            &mut model,
            shrink_deadline(deadline, started.elapsed()),
        );
        solved.outcome.result = CheckResult::Sat(model.clone());
        solved.model = Some(model);
    }
    None
}

/// The bounded re-solve ladder itself, over an arena and an assertion stack.
///
/// Returns the first rung's model and bound, or `None` when no rung applied
/// or succeeded. Shared by [`solve_smtlib_least_witness`] and the session's
/// `(set-option :model-preference least-unsigned)`.
fn least_witness_ladder(
    script: &mut Script,
    index: usize,
    assertions: &[TermId],
    symbols: &[SymbolId],
    config: &SolverConfig,
    deadline: Option<crate::MonotonicInstant>,
    started: crate::MonotonicInstant,
) -> Option<(Model, u128)> {
    // The rungs themselves solve under `PreferZero`: a rung is a search for a
    // small witness, and `LeastUnsigned` here would recurse into nothing (the
    // dispatcher does not read it) but is the wrong name for what a rung does.
    let base = config
        .clone()
        .with_model_preference(ModelPreference::PreferZero);
    for &bound in &LEAST_WITNESS_BOUNDS {
        if axeyum_ir::stop::past_deadline(deadline)
            || deadline.is_some_and(|at| {
                at.saturating_duration_since(crate::MonotonicInstant::now()) < MIN_RUNG_BUDGET
            })
        {
            return None;
        }
        let mut extended = assertions.to_vec();
        let mut bounded_any = false;
        for &symbol in symbols {
            if axeyum_ir::stop::past_deadline(deadline) {
                return None;
            }
            let Sort::BitVec(width) = script.arena.symbol(symbol).1 else {
                continue;
            };
            if width > 128 || width == 1 || bound >= (1u128 << (width - 1)) {
                // A rung at or above `2^(w-1)` admits every value: asserting it
                // would be a re-solve that bounds nothing.
                continue;
            }
            let x = script.arena.var(symbol);
            let mask = if width == 128 {
                u128::MAX
            } else {
                (1u128 << width) - 1
            };
            let (Ok(hi), Ok(neg)) = (
                script.arena.bv_const(width, bound),
                script.arena.bv_const(width, bound.wrapping_neg() & mask),
            ) else {
                continue;
            };
            let (Ok(le), Ok(ge)) = (script.arena.bv_sle(x, hi), script.arena.bv_sge(x, neg)) else {
                continue;
            };
            extended.push(le);
            extended.push(ge);
            bounded_any = true;
        }
        if !bounded_any {
            // Every wider rung bounds the same nothing.
            return None;
        }
        // Charge construction of the extended query to this same check.
        if axeyum_ir::stop::stop_requested() {
            return None;
        }
        let rung = match deadline {
            Some(at) => {
                let remaining = at.saturating_duration_since(crate::MonotonicInstant::now());
                if remaining < MIN_RUNG_BUDGET {
                    return None;
                }
                base.clone().with_timeout(remaining)
            }
            None => base.clone(),
        };
        if let Ok(CheckResult::Sat(mut model)) = solve(&mut script.arena, &extended, &rung) {
            // Defence in depth: the rung's model satisfies a SUPERSET of the
            // original assertions, so it satisfies them -- and the check is
            // cheap next to the solve, so it is made rather than argued.
            if !axeyum_ir::stop::past_deadline(deadline)
                && crate::check_model(&script.arena, &extended, &model).unwrap_or(false)
            {
                // Finish INSIDE the rung: the shrink replays against the
                // extended stack, so a bit it clears cannot push a symbol
                // past the magnitude the rung promised (`-1` stays `-1`
                // rather than becoming the unsigned-smaller `INT_MIN`).
                let shrinkable = preference_symbols(script, index);
                shrink_model_toward_zero(
                    &script.arena,
                    &extended,
                    &shrinkable,
                    &mut model,
                    shrink_deadline(deadline, started.elapsed()),
                );
                if !axeyum_ir::stop::past_deadline(deadline)
                    && crate::check_model(&script.arena, assertions, &model).unwrap_or(false)
                {
                    return Some((model, bound));
                }
            }
        }
    }
    None
}

/// The declared-string window the ordinary front door parses at — `axeyum_smtlib`'s
/// `STRING_MAX_LEN`. Named here (rather than re-exported) because the solver only
/// needs it as the ladder's *first rung*: passing it to
/// [`parse_script_with_string_bound`] reproduces [`parse_script`] exactly, and the
/// clamp inside that function keeps a drifted value sound (it can only widen).
const DEFAULT_STRING_BOUND: u32 = 12;

/// Wider declared-string windows tried by [`apply_string_bound_ladder`], in order.
///
/// Chosen by measurement over the `QF_SLIA` parity residual, not by taste: on the
/// committed 200-file stride, rung 24 first decides two `pyex` files, rung 32 adds
/// a `kaluza` file, and rung 48 adds a `stringfuzz` file. Rungs are sparse because
/// the packed encoding is `len_width(m) + 8m` bits wide per string symbol, so the
/// CNF grows linearly in the rung and the solve super-linearly — the same
/// "dense-then-sparse, hard cap" discipline as the integer width ladder.
const STRING_BOUND_LADDER: [u32; 3] = [24, 32, 48];

/// Least remaining budget worth entering a ladder rung with. A rung starting on a
/// sliver of budget cannot decide anything but still pays a full re-parse and
/// re-encode, and the interior routes only sample their deadline at coarse points,
/// so a near-zero start is the shape most likely to overshoot `config.timeout`.
const MIN_RUNG_BUDGET: std::time::Duration = std::time::Duration::from_millis(250);

/// **String-bound ladder** — the last second chance in the text front door.
///
/// The packed ADR-0029 encoding models each declared `String` as a fixed
/// `DEFAULT_STRING_BOUND`-byte window. A query that is genuinely `sat`, but whose
/// every witness needs a longer string, therefore encodes as a bounded `unsat`
/// and surfaces as the `Unknown` "no model within the bounded integer width …"
/// (or, when the P2.7 A.2 gate declined to certify that bounded `unsat`, one of
/// its sibling reasons). This re-parses at successively wider windows and returns
/// the first **`Sat`**.
///
/// # Why this is strictly additive
///
/// * It fires **only** on an `Unknown` whose reason is the bounded-window one —
///   a `sat`, an `unsat`, or any other `unknown` is returned untouched, so no
///   decided verdict can change.
/// * It accepts **only `Sat`**. Every model of a wider bounded encoding is a model
///   of the original query (a string of length ≤ 48 is a string), which is exactly
///   the argument that makes the default window's `sat` sound — and the accepted
///   model has already been replayed against that rung's assertions by
///   [`crate::solve`] / the string gate. A wider-window `unsat` is still a bound
///   artifact, so it is discarded and the original `Unknown` is preserved. In
///   particular [`apply_bounded_completeness_unsat`]'s upgrade — whose
///   `is_bounded_complete` premise is stated against the *default* window — can
///   never escape a wider rung.
/// * Every rung is guarded by the remaining wall-clock budget, so a file that
///   already spends its budget declining never enters the ladder, and the rungs
///   cannot run past `config.timeout`.
///
/// Cost is therefore paid only on queries that are currently *undecided*.
fn apply_string_bound_ladder(
    input: &str,
    config: &SolverConfig,
    deadline: Option<crate::MonotonicInstant>,
    solved: SmtLibSolved,
) -> SmtLibSolved {
    if !is_string_window_decline(&solved.outcome.result) {
        return solved;
    }
    for rung in STRING_BOUND_LADDER {
        // Budget REMAINING to the front door's shared deadline, so the ladder can
        // never run past `config.timeout`. An exhausted budget ends the ladder.
        let remaining = match deadline {
            None => None,
            Some(at) => match at.checked_duration_since(crate::MonotonicInstant::now()) {
                Some(left) if left >= MIN_RUNG_BUDGET => Some(left),
                _ => return solved,
            },
        };
        let mut rung_config = config.clone();
        rung_config.timeout = remaining;
        // A rung that errors (a wider window can exceed a packed-width cap and
        // become a clean `Unsupported`) is not a failure of the query: keep the
        // original `Unknown` and try the next rung.
        if let Ok(wider) = solve_smtlib_at_string_bound(input, &rung_config, rung)
            && matches!(wider.outcome.result, CheckResult::Sat(_))
        {
            return wider;
        }
    }
    solved
}

/// Whether `result` is the bounded-string-window `Unknown` the ladder exists to
/// retry: the bounded encoding found no model inside the default window, either
/// reported directly or after the P2.7 A.2 gate declined to certify it as a real
/// `unsat`. Any other `unknown` (a resource limit, an unsupported operator, an
/// out-of-range integer constant) is left alone — widening the string window
/// cannot help it.
fn is_string_window_decline(result: &CheckResult) -> bool {
    let CheckResult::Unknown(reason) = result else {
        return false;
    };
    if reason.kind != UnknownKind::Incomplete {
        return false;
    }
    let detail = &reason.detail;
    detail.contains("no model within the bounded integer width")
        || detail.contains("bounded-string unsat with a coarsely-abstracted atom")
        || detail.contains("bounded-string unsat is an encoding-bound artifact")
}

/// Only record a second chance when it had both an undecided input and
/// the source representation it checks. An unsuccessful retry keeps the
/// incoming reason, which says nothing about this stage's resource usage.
fn record_front_door_stage(
    stage: &'static str,
    admitted: bool,
    result: CheckResult,
) -> CheckResult {
    if admitted && crate::route_trace::attribution_collecting() {
        if matches!(result, CheckResult::Unknown(_)) {
            record_source_miss(stage);
        } else {
            record_front_door_result(stage, &result);
        }
    }
    result
}

fn record_source_miss(stage: &'static str) {
    if crate::route_trace::attribution_collecting() {
        crate::route_trace::record_front_door(
            stage,
            crate::route_trace::RouteOutcome::Probe("no source verdict".into()),
        );
    }
}

// 142 lines, ~20 of them the ADR-1760 route attribution added on 2026-09-07;
// the function was over the limit's spirit before that and is now over its
// letter. This is the front door's decision ladder, and its ORDER is the logic:
// each second chance may only act on an `unknown` the previous rung left, so
// splitting it to satisfy a line count would move the ordering out of the one
// place a reader can see it whole — which is exactly the reasoning `auto.rs`
// records at its own six allow sites for the dispatch ladder. Same lint,
// allowed for the same reason, at the one place in this file that has the same
// shape.
#[allow(clippy::too_many_lines)]
fn solve_smtlib_at_string_bound(
    input: &str,
    config: &SolverConfig,
    string_bound: u32,
) -> Result<SmtLibSolved, SolverError> {
    // Ingest shares the caller's budget. Without this a 24s budget produced
    // measured 39.9s / 49.4s / 66s runs, and the harness KILLED the process
    // mid-parse -- strictly worse than a decline, because `unknown` is a
    // first-class result and an abort is not.
    let parse_deadline = config
        .timeout
        .and_then(|t| crate::MonotonicInstant::now().checked_add(t));
    // Front-door stage timing (`--trace`'s `; front-door …` line, opt-in —
    // see `FrontDoorStatsGuard`): parse is a stage every division pays and no
    // instrument in this tree measured before 2026-09-07
    // (docs/research/12-performance/instrument-coverage-2026-09-07.md). Off
    // by default: `front_door_stats_collecting()` is a single thread-local
    // `Cell<bool>` read, and the clock itself is read only when it returns
    // `true` (the `.then(Instant::now)` below), so the default (uncollected)
    // path adds no clock read at all — same convention as
    // `cdclt::TheoryLayerStatsGuard`.
    //
    // Timed around the whole match (not just the `Ok` arm) because a
    // `DeadlineExceeded`/`ResourceLimit` decline still spent this wall time
    // parsing before giving up — excluding it would understate parse cost on
    // exactly the files where it dominates. Accumulated (not overwritten)
    // because this function may run more than once per front-door call (the
    // string-bound ladder re-parses at wider rungs;
    // `apply_string_bound_ladder`), and every rung's parse cost is real cost
    // paid on this thread for this one `solve_smtlib` call.
    let parse_start = front_door_stats_collecting().then(crate::MonotonicInstant::now);
    let parse_result =
        axeyum_smtlib::parse_session_with_string_bound_within(input, string_bound, parse_deadline);
    if let Some(start) = parse_start {
        record_parse_time(start.elapsed());
    }
    // Route attribution (ADR-1760): parse is a front-door stage that can consume
    // the entire budget on a large script, and before this it was invisible to
    // any "which route" question — a file lost inside ingest was attributed to
    // whichever route printed last. Recorded on every file (not only the error
    // arms) so the segment always exists. The `format!` is INSIDE the
    // `attribution_collecting()` test on purpose: `record_front_door` would
    // discard the string, but building it would still allocate on the shipping
    // path.
    if crate::route_trace::attribution_collecting() {
        crate::route_trace::record_front_door(
            crate::route_trace::front_door_stage::PARSE,
            crate::route_trace::RouteOutcome::Probe(format!("string_bound={string_bound}")),
        );
    }
    let mut script = match parse_result {
        Ok(script) => script,
        // A resource limit is NOT an error: report the first-class `unknown` the
        // hard rule requires, carrying the phase that ran out so a profile can
        // find it.
        Err(axeyum_smtlib::SmtError::DeadlineExceeded(phase)) => {
            let result = CheckResult::Unknown(UnknownReason::new(
                UnknownKind::Timeout,
                format!("ingest exceeded the configured timeout during {phase}"),
            ));
            record_front_door_result(front_door_stage::PARSE, &result);
            return Ok(SmtLibSolved::without_replay(Script::default(), result));
        }
        Err(axeyum_smtlib::SmtError::ResourceLimit(detail)) => {
            let result = CheckResult::Unknown(UnknownReason::new(
                UnknownKind::ResourceLimit,
                format!("ingest resource limit: {detail}"),
            ));
            record_front_door_result(front_door_stage::PARSE, &result);
            return Ok(SmtLibSolved::without_replay(Script::default(), result));
        }
        // An ingest refusal is where the whole `QF_DT` addressable gap actually
        // sits: measured 2026-09-11 over the 81 files `QF_DT.tsv` shows as
        // unsolved-by-us and decided-by-the-reference, **70 end here**, in 0-2 ms,
        // and the trail's only `fd:parse` entry was the unconditional `Probe`
        // above -- an entry that says the stage RAN, never that it refused. The
        // parser's own sentence is the reason, and it was reaching the caller as
        // a `SolverError` that both the trail and the harness discarded.
        // Recorded before the `return` so the segment exists on the error path
        // too; telemetry only, and the `return` is unchanged.
        Err(error) => {
            let detail = error.to_string();
            if crate::route_trace::attribution_collecting() {
                crate::route_trace::record_front_door(
                    crate::route_trace::front_door_stage::PARSE,
                    crate::route_trace::RouteOutcome::Declined(
                        crate::route_trace::DeclineReason::UnsupportedDetail(
                            crate::route_trace::UnsupportedDetail::IngestRefusal(detail.clone()),
                        ),
                    ),
                );
            }
            return Err(SolverError::Parse(detail));
        }
    };
    // Source-first parse fallback (T-B.4d): the bounded encoder declined this
    // script at parse, so use only the checked source-level ladder — never solve
    // its empty flat assertion view.
    if script.word_only_fallback.is_some() {
        let result = decide_word_only(&mut script, config)?;
        record_front_door_result(front_door_stage::WORD_ONLY_FALLBACK, &result);
        return Ok(SmtLibSolved::without_replay(script, result));
    }
    if let Some(result) = source_fp_prefix_monotonic_result(&script) {
        record_front_door_result(front_door_stage::SOURCE_FP_PREFIX, &result);
        return Ok(SmtLibSolved::without_replay(script, result));
    }
    // A complete word skeleton is an exact source-level view, and the dense PyEx
    // membership families are materially faster there than after the large packed
    // encoding. Give that view first refusal; it may return only replay-checked SAT
    // or checked/certified UNSAT. If every source route declines, the bounded
    // encoding remains a second chance below. Record that the source ladder ran so
    // a decline is not charged the identical route budgets a second time afterward.
    let source_string_routes_tried =
        script.prefer_source_string_routes || !script.word_skeleton.is_empty();
    if source_string_routes_tried {
        if crate::route_trace::attribution_collecting() {
            crate::route_trace::record_front_door(
                front_door_stage::SOURCE_STRING_ENTRY,
                crate::route_trace::RouteOutcome::Probe("first source attempt".into()),
            );
        }
        if let Some(result) = source_string_route_verdict(&mut script, config) {
            record_front_door_result(front_door_stage::SOURCE_STRING, &result);
            return Ok(SmtLibSolved::without_replay(script, result));
        }
        record_source_miss(front_door_stage::SOURCE_STRING);
    }
    let query = smtlib_single_query(&script)?;
    let gate = StringGate::from_script(&script);
    // `solve` -> `check_auto` records its own per-route entries (ADR-1760), so
    // the dispatch is attributed at route granularity, not as one opaque stage.
    let result = solve(&mut script.arena, &query.assertions, config)?;
    // Unlike a second chance, the gate can withdraw a bounded refutation.
    let validate = gate.active && !matches!(result, CheckResult::Sat(_));
    let was_refutation = matches!(result, CheckResult::Unsat);
    let result = gate.confirm(&mut script.arena, &query.assertions, config, result)?;
    if validate {
        if !was_refutation && matches!(result, CheckResult::Unknown(_)) {
            crate::route_trace::record_gate_miss();
        } else {
            record_front_door_result(front_door_stage::STRING_GATE, &result);
        }
    }
    let undecided =
        matches!(result, CheckResult::Unknown(_)) && script.source_string_semantic_unsat;
    let result = record_front_door_stage(
        front_door_stage::SOURCE_STRING_SEMANTIC_UNSAT,
        undecided,
        apply_source_string_semantic_unsat(&script, result),
    );
    // Word-equation second-chance route (ADR-0053, T-B.4b): may only add `sat`
    // where the bounded path + gate left an `unknown`.
    let undecided = matches!(result, CheckResult::Unknown(_)) && script.word_problem.is_some();
    let result = if source_string_routes_tried {
        result
    } else {
        record_front_door_stage(
            front_door_stage::WORD_ROUTE,
            undecided,
            apply_word_route(&mut script, config, result),
        )
    };
    // Online CDCL(T) string route (P1.5b): the disjunction-aware second chance, run
    // strictly after the flat word route declines — decides the `or`/negated word
    // problems the conjunction side channel cannot represent. Only ever adds `sat`
    // (replay-checked) or a certified `unsat` to an `unknown`.
    let undecided = matches!(result, CheckResult::Unknown(_)) && !script.word_skeleton.is_empty();
    let result = if source_string_routes_tried {
        result
    } else {
        record_front_door_stage(
            front_door_stage::ONLINE_STRING,
            undecided,
            apply_online_string_route(&mut script, config, result),
        )
    };
    // Regex-membership route (P2.7 T-C.5): the `str.in_re` second chance, run
    // strictly after the word routes decline — decides unbounded membership by
    // symbolic derivatives (witness + matcher replay for `sat`, a re-checked
    // emptiness certificate for `unsat`). Only ever adds a verdict to an `unknown`.
    let undecided =
        matches!(result, CheckResult::Unknown(_)) && script.membership_problem.is_some();
    let result = if source_string_routes_tried {
        result
    } else {
        record_front_door_stage(
            front_door_stage::MEMBERSHIP,
            undecided,
            apply_membership_route(&mut script, config, result),
        )
    };
    // Lexicographic-order route (P2.7 T-C.6): the `str.<`/`str.<=` second chance, run
    // strictly after the word/online/membership routes decline — decides the reachable
    // lex fragment (a variable-independent constant fold or a transitivity +
    // first-character clash). Only ever adds a re-checked `unsat` to an `unknown`.
    let undecided = matches!(result, CheckResult::Unknown(_)) && script.lex_problem.is_some();
    let result = record_front_door_stage(
        front_door_stage::LEX_ORDER,
        undecided,
        apply_lex_order_route(&mut script, config, result),
    );
    // Length↔LIA route (P2.7 Phase A): the `str.len`-coupled second chance, run
    // strictly after every string route above declines — decides `str.len`-coupled
    // rows whose `sat` witness exceeds the bounded length cap (e.g. `str.len x = 20`)
    // by linking `str.len` to LIA. Only ever adds a replay-checked `sat` to an
    // `unknown`.
    let undecided = matches!(result, CheckResult::Unknown(_)) && !script.length_skeleton.is_empty();
    let result = if source_string_routes_tried {
        result
    } else {
        record_front_door_stage(
            front_door_stage::LENGTH_LIA,
            undecided,
            apply_length_lia_route(&mut script, config, result),
        )
    };
    // Bounded concrete source-witness probe: the residual small-variable string
    // formulas may be satisfiable even when every symbolic route above declines.
    // Enumerate a deterministic source-derived candidate set, retain its
    // source-variable bindings, and accept SAT only after the source evaluator
    // confirms every original assertion. The finite probe never emits UNSAT; a
    // miss or a budget excess preserves the prior Unknown.
    let undecided =
        matches!(result, CheckResult::Unknown(_)) && script.source_string_sat_problem.is_some();
    let result = if source_string_routes_tried {
        result
    } else {
        record_front_door_stage(
            front_door_stage::SOURCE_STRING_SAT_PROBE,
            undecided,
            apply_source_string_sat_problem(&script, result, parse_deadline),
        )
    };
    // `bind_readable_string_values` rewrites a model's presentation; it never
    // changes the verdict, so it is not a route and gets no attribution entry.
    let result = bind_readable_string_values(&script, result);
    // Bounded-completeness UNSAT route (P2.7, task #75): the FINAL string second
    // chance. When every prior route declined and the residual `unknown` is the
    // bounded encoder's "no model within the bounded integer width …" (which is
    // exactly a bounded-encoding `unsat`), a conservative syntactic check confirms
    // the query is bounded-complete (C1∧C2∧C3 — no free Int, every free String
    // length-capped ≤ MAX_LEN, every Int provably < 2^31) and upgrades it to a
    // real `unsat`. Only ever turns that specific `unknown` into `unsat`.
    let result = apply_bounded_completeness_unsat(input, result);
    // The model is taken from THIS run, not re-derived: `assertions` index
    // `script.arena`, so `check_model(&script.arena, &assertions, &model)` replays
    // exactly what was just decided. Cloned rather than moved because the verdict
    // itself keeps carrying it (`CheckResult::Sat`) for every existing caller.
    let model = match &result {
        CheckResult::Sat(model) => Some(model.clone()),
        CheckResult::Unsat | CheckResult::Unknown(_) => None,
    };
    // ADR-2070: a source-level string route's witness binds the parser's
    // `!weq!<name>` sequence mirrors, NOT the packed bit-vector the declared
    // `String` lowered to, so shipping it beside the packed vector pairs two
    // different symbol sets. Lift what the packed encoding can express and
    // withhold honestly for what it cannot.
    let (assertions, model) = pair_replay_state(&script, query.assertions, model);
    Ok(SmtLibSolved {
        outcome: SmtLibOutcome {
            result,
            logic: script.logic.clone(),
            expected_status: script.status.clone(),
        },
        script,
        assertions,
        model,
    })
}

/// Makes `assertions` and `model` an actual pair, or withholds both (ADR-2070).
///
/// # The defect this repairs
///
/// The four string second chances (`fd:word-route`, `fd:online-string`,
/// `fd:membership`, `fd:length-lia`, plus the source-witness probe) decide
/// against the SOURCE expressions and bind the parser's `!weq!<name>` sequence
/// mirrors. `assertions` is the PACKED flat vector, whose free symbols are the
/// declared names at `(_ BitVec string_total(m))`. Those are different
/// `SymbolId`s with different names and different sorts, so
/// `check_model(&arena, &assertions, &model)` could not evaluate at all —
/// measured at **5 of 109 `sat` results over the 217 string-division files**,
/// every one failing as `no value bound for symbol #0`.
///
/// The damage was never a wrong verdict; all five are genuinely `sat`. It is a
/// **false alarm**: `axeyum-py`'s `Outcome.replay()` binds the unbound packed
/// symbol with `complete_with_defaults` and then answers `False`, which its own
/// documentation calls "a soundness signal". Measured through the built
/// extension on those five rows: **four answer `False`** and the fifth answers
/// `True` on a substituted all-empty model — a vacuous pass, which is worse. A
/// checker that cries wolf gets ignored, and then the real one is missed.
///
/// # Why this lifts rather than clearing
///
/// Clearing `assertions` would match the sibling routes and make the pairing
/// honest, but it removes the evidence instead of fixing it, and the standing
/// rule is that every `sat` is checkable against the original term. Measured
/// before choosing: of the five rows, **four lift and replay `Ok(true)`**, so
/// clearing would have thrown away four real replays to silence one.
///
/// # Why the fifth cannot be lifted, and is not a limitation of this code
///
/// `r1_QF_SLIA_re-inter-stack-ovf` asserts `(<= 15 (str.len var0))` while the
/// packed layout caps a declared `String` at `STRING_MAX_LEN = 12` bytes. Its
/// witness is 15 bytes. That is not "hard to lift" — running `check_auto` on
/// that packed vector **alone** returns `unsat`, so **no** lift exists, and
/// pairing any model with it would replay `false` on a correct `sat`. Deciding
/// a query whose witness exceeds the bound is precisely what the source routes
/// are for, so this class is permanent and the honest answer is to withhold.
///
/// # What keeps the checker able to fail
///
/// The guard is **completeness of the binding**, not satisfaction: this
/// withholds when a free symbol of `assertions` is still unbound after the
/// lift, and otherwise ships the pair **without** consulting `check_model`. So
/// a downstream replay retains its power to answer `Ok(false)` — if a packing
/// were wrong, or a route's witness did not actually satisfy the query, the
/// replay would say so rather than being suppressed here. Verifying
/// satisfaction here instead would make every downstream `check_model` a
/// tautology, and a checker that cannot fail is worse than no checker.
fn pair_replay_state(
    script: &Script,
    assertions: Vec<TermId>,
    model: Option<Model>,
) -> (Vec<TermId>, Option<Model>) {
    let Some(model) = model else {
        return (assertions, None);
    };
    // The lift has ALREADY run, in `bind_readable_string_values` upstream of
    // this call. It used to run here too, and the mutation table reported that
    // second copy as a SURVIVOR -- deleting it killed nothing, because the
    // rendering helper lifts first on every path that reaches here. A redundant
    // copy of the same arithmetic is the mirror-drift hazard this whole ADR is
    // about, so there is exactly one, and the guard that catches a reordering
    // is `the_word_route_lifts_a_short_witness_into_a_replayable_pair`: if the
    // lift stopped running before this point, every string `sat` would withhold
    // and that test would fail. The failure direction is withholding, which is
    // safe, but it is still a failure and it is still tested.
    let mut free = std::collections::BTreeSet::new();
    for &assertion in &assertions {
        if model
            .quantified_uf_model_sat_certificate(assertion)
            .is_some()
        {
            // A certified binder has no assignment. Check its scope within
            // this assertion only. The same ID can be free on another path.
            let mut symbols = std::collections::BTreeSet::new();
            collect_symbols(&script.arena, assertion, &mut symbols);
            free.extend(symbols.into_iter().filter(|&symbol| {
                model.get(symbol).is_none() && occurs_free(&script.arena, assertion, symbol)
            }));
        } else {
            collect_symbols(&script.arena, assertion, &mut free);
        }
    }
    if free.iter().any(|&symbol| model.get(symbol).is_none()) {
        // Nothing here is replayable against the flat view. Say so the way the
        // sibling routes already do rather than shipping a pair that cannot be
        // evaluated — `SmtLibSolved`'s own contract is that an empty
        // `assertions` with no model means "no replay available".
        return (Vec::new(), None);
    }
    (assertions, Some(model))
}

/// Binds each declared `String` the model left unbound to the packing of its
/// `!weq!<name>` source witness.
///
/// Keyed on [`Script::declared_strings`] and on the parser's own `!weq!`
/// naming, never on sort or width: a `Seq` bound to some other internal symbol
/// is not this variable's value, and packing it would be a **wrong** model
/// rather than a missing one. The same keying `axeyum-py`'s `source_route_model`
/// uses, for the same reason.
///
/// Every step declines rather than truncating — a code point wider than a byte,
/// a witness longer than the packed cap, a width that is not a packed layout,
/// and a packing the public [`decode_packed_string`] does not return unchanged.
/// An encoder that disagreed with the decoder would replay the wrong string,
/// and the declined symbol makes [`pair_replay_state`] withhold instead.
fn lift_source_strings_onto_packed(script: &Script, model: &mut Model) {
    for &(symbol, _) in &script.declared_strings {
        // A binding the flat path already made is not a source route's to
        // replace. SURVIVOR in the `replay-pairing-state` mutation table:
        // deleting this kills nothing, because reaching it needs a model that
        // binds BOTH the packed symbol and its `!weq!` mirror, and no fixture
        // found here produces one. Kept rather than deleted because the
        // alternative behaviour is to silently overwrite an assignment the
        // solver actually made, and "unkilled" is not the same as "harmless".
        if model.get(symbol).is_some() {
            continue;
        }
        let (name, sort) = script.arena.symbol(symbol);
        let Sort::BitVec(width) = sort else {
            continue;
        };
        let Some(word) = script.arena.find_internal_symbol(&format!("!weq!{name}")) else {
            continue;
        };
        let Some(Value::Seq(elements)) = model.get(word) else {
            continue;
        };
        let Some(bits) = pack_source_string(width, &elements) else {
            continue;
        };
        model.set(symbol, Value::Bv { width, value: bits });
    }
}

/// Packs a source-level `Seq` of code points into the parser's bounded-string
/// bit-vector layout, or `None` when the packed encoding cannot express it.
///
/// The layout is ADR-0029's, LSB-first: a `len_width(m)`-bit length field, then
/// `m` content bytes. `m` is recovered from `width` through the public
/// [`packed_string_max_len`] rather than recomputed, so this cannot drift from
/// the parser's own arithmetic, and the result is round-tripped through
/// [`decode_packed_string`] before it is returned.
fn pack_source_string(width: u32, elements: &[Value]) -> Option<u128> {
    let max_len = packed_string_max_len(width)?;
    if elements.len() > max_len as usize {
        // The witness is longer than anything this width can hold. Deliberately
        // NOT truncated to `max_len`: a shorter string is a different string,
        // and it would replay as a model of a query that demanded the long one.
        return None;
    }
    let mut bytes = Vec::with_capacity(elements.len());
    for element in elements {
        let Value::Bv { value, .. } = element else {
            return None;
        };
        // The packed encoding is BYTES; SMT-LIB code points run to U+2FFFF, so a
        // witness above `0xff` has no packing. Declining is the whole point —
        // masking would silently replay a different string.
        bytes.push(u8::try_from(*value).ok()?);
    }
    let lw = len_width(max_len);
    let mut content: u128 = 0;
    for (i, &byte) in bytes.iter().enumerate() {
        content |= u128::from(byte) << (8 * i);
    }
    let bits = (content << lw) | u128::try_from(bytes.len()).ok()?;
    // SURVIVOR in the `replay-pairing-packing` mutation table, and deliberately
    // so. Given the three guards above (valid layout, length within the cap,
    // every element a byte) the encode is exactly this decoder's inverse, so no
    // single-mutation test can isolate it — it is the backstop that ABSORBS the
    // layout-validity mutant, and the layout guard is in turn unreachable from
    // the only caller, which packs widths taken from `declared_strings`. What it
    // really guards is the `len_width` MIRROR below: the parser's copy is
    // `pub(crate)` in another crate, so this is the runtime check that a drift
    // declines instead of shipping a different string. Reported as unkilled
    // rather than counted as covered.
    (decode_packed_string(width, bits).as_deref() == Some(bytes.as_slice())).then_some(bits)
}

/// The width of the packed layout's length field for maximum length `m`.
///
/// Mirrors `parse.rs::len_width`, which is `pub(crate)` there. Pinned against
/// the public decoder by `pack_source_string`'s round-trip, so a divergence
/// declines the lift rather than producing a wrong string.
const fn len_width(max_len: u32) -> u32 {
    32 - max_len.leading_zeros()
}

/// Search only paths on which this symbol is free. Skipping the whole
/// binding subtree lets the visited set remain keyed by term alone.
fn occurs_free(arena: &TermArena, root: TermId, symbol: SymbolId) -> bool {
    let mut stack = vec![root];
    let mut seen = std::collections::HashSet::new();
    while let Some(term) = stack.pop() {
        if !seen.insert(term) {
            continue;
        }
        match arena.node(term) {
            TermNode::Symbol(id) if *id == symbol => return true,
            TermNode::App {
                op: Op::Forall(id) | Op::Exists(id),
                ..
            } if *id == symbol => {}
            TermNode::App { args, .. } => stack.extend(args.iter().copied()),
            _ => {}
        }
    }
    false
}

/// Collects all symbols of `term`'s DAG into `out`, including bound occurrences.
///
/// Iterative with a visited set, and both halves are load-bearing. An assertion
/// vector here is a **DAG**, not a tree — the parser interns aggressively and a
/// bounded-string query shares subterms heavily — so the obvious recursive walk
/// re-expands every shared node once per path to it and is exponential in the
/// sharing depth. That is not a hypothetical: the first version of this
/// function was the plain recursive one, and it did not finish ONE benchmark in
/// 13 minutes (killed, 100% CPU, RSS flat) where the iterative walk below does
/// the whole 217-file census in 52 s.
/// This runs on **every** front-door `sat`, so it is on the shipped hot path
/// and not a test helper.
fn collect_symbols(
    arena: &TermArena,
    term: TermId,
    out: &mut std::collections::BTreeSet<SymbolId>,
) {
    let mut stack = vec![term];
    let mut seen = std::collections::HashSet::new();
    while let Some(current) = stack.pop() {
        if !seen.insert(current) {
            continue;
        }
        match arena.node(current) {
            TermNode::Symbol(symbol) => {
                out.insert(*symbol);
            }
            TermNode::App { args, .. } => stack.extend(args.iter().copied()),
            _ => {}
        }
    }
}

/// Upgrades the bounded string encoder's "no model within the bounded integer
/// width" `unknown` to `unsat` when the raw query is provably bounded-complete
/// (task #75; see `docs/research/01-foundations/bounded-string-completeness-unsat.md`
/// and [`axeyum_smtlib::is_bounded_complete`]). A no-op for any other result —
/// so it can never turn a `sat`/`unsat`/other-`unknown` into a wrong verdict.
fn apply_bounded_completeness_unsat(input: &str, result: CheckResult) -> CheckResult {
    if let CheckResult::Unknown(reason) = &result
        && reason.kind == UnknownKind::Incomplete
        && reason
            .detail
            .contains("no model within the bounded integer width")
    {
        let verdict = if axeyum_smtlib::is_bounded_complete(input) {
            CheckResult::Unsat
        } else {
            result
        };
        return record_front_door_stage(
            front_door_stage::BOUNDED_COMPLETENESS_UNSAT,
            true,
            verdict,
        );
    }
    result
}

/// Solves an **optimization** (OMT) SMT-LIB script: each `(maximize t)` /
/// `(minimize t)` objective is optimized subject to the script's assertions,
/// returning one [`OptOutcome`] per objective in script order (the boxed /
/// independent interpretation). The objective sort selects the engine — `Int`
/// uses the simplex-bounded integer optimizer, `BitVec` the unsigned bit-vector
/// optimizer — and each `Optimal` value is anchored by the underlying optimizer's
/// model checks (ADR-0020 / the optimize module). Each objective receives the
/// caller's configuration, including its cooperative timeout. Parsing is outside
/// that per-objective search budget. For scripts using the bounded string or
/// sequence encoding, supported objectives return incomplete unknown. A finite
/// window alone cannot justify a source optimum or prove infeasibility.
///
/// # Errors
///
/// [`SolverError::Parse`] for malformed/unsupported text, [`SolverError::Unsupported`]
/// for an objective outside the supported (`Int`/`BitVec`) optimization
/// fragment, or any [`SolverError`] from the optimizer.
pub fn optimize_smtlib(input: &str, config: &SolverConfig) -> Result<Vec<OptOutcome>, SolverError> {
    let mut script = parse_script(input).map_err(|error| SolverError::Parse(error.to_string()))?;
    let query = smtlib_single_query(&script)?;
    let objectives = std::mem::take(&mut script.objectives);
    let mut outcomes = Vec::with_capacity(objectives.len());
    for (objective, is_max) in objectives {
        outcomes.push(optimize_one(
            &mut script.arena,
            &query.assertions,
            objective,
            is_max,
            script.uses_bounded_strings,
            config,
        )?);
    }
    Ok(outcomes)
}

/// Lexicographic (priority-order) multi-objective optimization: each objective is
/// optimized subject to the previous ones being **fixed at their optima**. The
/// first objective is optimized over the assertions; if it has an exact optimum,
/// the constraint `objective = optimum` is added before optimizing the next, and
/// so on. Stops at the first non-optimal outcome, returning the finite optimum
/// prefix and that stopping outcome. Each objective receives the caller's
/// configuration and cooperative timeout, with parsing outside that budget.
/// Returns the optima in priority (declaration) order. (Z3's `lex` mode;
/// [`optimize_smtlib`] gives the independent/`box` interpretation.)
///
/// # Errors
///
/// As [`optimize_smtlib`]; additionally [`SolverError::Backend`] if a fixing
/// constraint cannot be built.
pub fn optimize_smtlib_lexicographic(
    input: &str,
    config: &SolverConfig,
) -> Result<Vec<OptOutcome>, SolverError> {
    let mut script = parse_script(input).map_err(|error| SolverError::Parse(error.to_string()))?;
    let query = smtlib_single_query(&script)?;
    let objectives = std::mem::take(&mut script.objectives);
    let mut assertions = query.assertions;
    let mut outcomes = Vec::with_capacity(objectives.len());
    for (objective, is_max) in objectives {
        let outcome = optimize_one(
            &mut script.arena,
            &assertions,
            objective,
            is_max,
            script.uses_bounded_strings,
            config,
        )?;
        // Pin this objective at its optimum for the lower-priority ones.
        if let OptOutcome::Optimal(value) = outcome {
            let pin = match script.arena.sort_of(objective) {
                Sort::Int => script.arena.int_const(value),
                Sort::BitVec(width) => {
                    let mask = if width >= 128 {
                        u128::MAX
                    } else {
                        (1u128 << width) - 1
                    };
                    #[allow(clippy::cast_sign_loss)] // two's-complement reinterpret into the BV
                    let bits = (value as u128) & mask;
                    script
                        .arena
                        .bv_const(width, bits)
                        .map_err(|e| SolverError::Backend(e.to_string()))?
                }
                _ => unreachable!("optimize_one rejects non-Int/BitVec objectives"),
            };
            let eq = script
                .arena
                .eq(objective, pin)
                .map_err(|e| SolverError::Backend(e.to_string()))?;
            assertions.push(eq);
        }
        let stopped = !matches!(outcome, OptOutcome::Optimal(_));
        outcomes.push(outcome);
        if stopped {
            // A lower-priority optimum is undefined until every predecessor
            // has a finite optimum. Return the completed prefix and its stop.
            break;
        }
    }
    Ok(outcomes)
}

/// Optimizes one objective subject to `assertions`, dispatching by sort (`Int` /
/// `BitVec`, unsigned) and direction.
fn optimize_one(
    arena: &mut TermArena,
    assertions: &[axeyum_ir::TermId],
    objective: axeyum_ir::TermId,
    is_max: bool,
    bounded_strings: bool,
    config: &SolverConfig,
) -> Result<OptOutcome, SolverError> {
    match (arena.sort_of(objective), is_max) {
        // Neither infeasibility nor optimality within a finite encoding
        // certifies the same claim over all source lengths.
        (Sort::Int | Sort::BitVec(_), _) if bounded_strings => {
            Ok(OptOutcome::Unknown(UnknownReason {
                kind: UnknownKind::Incomplete,
                detail: "bounded string encoding cannot certify a source optimum".into(),
            }))
        }
        (Sort::Int, true) => maximize_lia_with_config(arena, assertions, objective, config),
        (Sort::Int, false) => minimize_lia_with_config(arena, assertions, objective, config),
        (Sort::BitVec(_), true) => maximize_bv_with_config(arena, assertions, objective, config),
        (Sort::BitVec(_), false) => minimize_bv_with_config(arena, assertions, objective, config),
        (other, _) => Err(SolverError::Unsupported(format!(
            "optimization objective of sort {other:?} (only Int and BitVec are supported)"
        ))),
    }
}

// The typed helpers return a single answer, so reject a batch containing
// any stale request of the requested kind. The session reports each one.
fn validate_query_requests(script: &Script, requested: &str) -> Result<(), SolverError> {
    if script.check_sats != 1 {
        return Ok(());
    }
    let mut dirty = true;
    for (index, command) in script.commands.iter().enumerate() {
        dirty |= script.declaration_change_at(index);
        match command {
            ScriptCommand::CheckSat | ScriptCommand::CheckSatAssuming(_) => dirty = false,
            ScriptCommand::Assert(_)
            | ScriptCommand::ResetAssertions
            | ScriptCommand::Push(_)
            | ScriptCommand::Pop(_) => dirty = true,
            _ if dirty => {
                let keyword = match command {
                    ScriptCommand::GetValue(_) => "get-value",
                    ScriptCommand::GetModel => "get-model",
                    ScriptCommand::GetUnsatCore => "get-unsat-core",
                    ScriptCommand::GetProof => "get-proof",
                    _ => continue,
                };
                if keyword == requested {
                    return Err(SolverError::Unsupported(format!(
                        "{keyword} without a current check"
                    )));
                }
            }
            _ => {}
        }
    }
    Ok(())
}

/// Evaluates the `(get-value (t …))` terms of an SMT-LIB script against a `sat`
/// model. The conjunction of all assertions is decided; on `sat` each requested
/// term is evaluated through the ground evaluator under the model, returning the
/// values in script order. Returns `Ok(None)` when the script is `unsat`/
/// `unknown` (no model) or requested no values.
///
/// This is the model-query companion to [`solve_smtlib`]: the same trusted `sat`
/// model that is replay-checked is what the values are read from.
///
/// # Errors
///
/// [`SolverError::Parse`] for malformed/unsupported text, any [`SolverError`]
/// from [`crate::solve`], or [`SolverError::Backend`] if a requested term fails
/// to evaluate under the model.
pub fn solve_smtlib_get_value(
    input: &str,
    config: &SolverConfig,
) -> Result<Option<Vec<axeyum_ir::Value>>, SolverError> {
    let mut script = parse_script(input).map_err(|error| SolverError::Parse(error.to_string()))?;
    let query = smtlib_single_query(&script)?;
    validate_query_requests(&script, "get-value")?;
    if script.get_value_terms.is_empty() {
        return Ok(None);
    }
    let CheckResult::Sat(model) = solve(&mut script.arena, &query.assertions, config)? else {
        return Ok(None);
    };
    let assignment = assignment_for_value_query(
        &script,
        script.model_declarations_at(0).1.as_ref(),
        &query.assertions,
        &model,
        script.get_value_terms.iter().copied(),
    )
    .map_err(SolverError::Backend)?;
    let mut values = Vec::with_capacity(script.get_value_terms.len());
    for &term in &script.get_value_terms {
        let value = axeyum_ir::eval(&script.arena, term, &assignment)
            .map_err(|e| SolverError::Backend(format!("get-value evaluation failed: {e}")))?;
        values.push(render_string_value(&script, term, value));
    }
    Ok(Some(values))
}

/// Makes a `sat` model readable **in both directions**, so every string route
/// hands a consumer the same thing.
///
/// Measured 2026-08-02: the bounded-source fallback binds the source problem's
/// own symbols (`SymbolId(8)`/`SymbolId(9)`) with user-facing `Seq` values,
/// while the packed route binds the declared symbols (`SymbolId(0)`/`(1)`) with
/// packed `Bv` values. Since the fallback only runs when the primary route
/// returned `Unknown`, a FASTER solve produced a model a consumer could not
/// read — the string half of the budget non-monotonicity this codebase has now
/// hit three times.
///
/// This ADDS bindings and never replaces one. The declared symbol keeps its
/// bit-vector value on purpose: a `sat` is checked by replaying it against the
/// ORIGINAL term through the ground evaluator, and that term genuinely is packed
/// (`(_ BitVec 100)` under ADR-0029), so rebinding it to a `Seq` would leave
/// replay unable to evaluate — trading a readability defect for a broken
/// soundness check.
///
/// Declared and source symbols are paired BY NAME, which is the only thing they
/// share. A packing the decoder rejects as malformed is skipped rather than
/// guessed at.
///
/// # The other direction, and why it lives here (ADR-2070)
///
/// The paragraphs above describe PACKED -> `Seq`: the packed route bound the
/// declared symbol and the source symbol needed filling in. The reverse case
/// was unhandled and is the one that produced a **wrong** model rather than an
/// unreadable one. A source route (`fd:word-route`, `fd:membership`,
/// `fd:length-lia`) binds only `!weq!<name>`, so `model.get(declared)` is
/// `None`; every consumer here then falls back to
/// [`well_founded_default`], which for `(_ BitVec 100)` is zero — and zero
/// decodes to the EMPTY STRING. So `(get-model)` printed
/// `(define-fun y () String "")` for a query asserting `(not (= y ""))`.
///
/// That is why the lift runs at the top of this function rather than at any of
/// the three call sites: the front door, `answer_get_model` and
/// `answer_get_value` all reach a consumer through here, and fixing one of them
/// would have left the other two printing the wrong model. Measured before the
/// fix: `axeyum_cli` on `r1_QF_SLIA_type002` printed `x=""  y=""  z=""  i=500`
/// where the witness is `x="500" y="5" z="0"`, and `the_rendered_get_model_
/// satisfies_the_original_source_assertions` reproduces exactly that.
fn bind_readable_string_values(script: &Script, result: CheckResult) -> CheckResult {
    let CheckResult::Sat(mut model) = result else {
        return result;
    };
    // The OTHER direction, and it must run before the early return below
    // (ADR-2070). `source_string_sat_problem` is the bounded sat PROBE's table;
    // the word/membership/length routes do not build one, so everything past
    // this point is unreachable for them -- which is exactly why the declared
    // symbol stayed unbound on those rows and every consumer printed `""`.
    lift_source_strings_onto_packed(script, &mut model);
    let Some(problem) = &script.source_string_sat_problem else {
        return CheckResult::Sat(model);
    };
    for (name, source_symbol) in problem.string_variables() {
        if model.get(source_symbol).is_some() {
            continue; // the fallback already bound it
        }
        let Some(declared) = script.arena.find_symbol(name) else {
            continue;
        };
        let Some(Value::Bv { width, value }) = model.get(declared) else {
            continue;
        };
        if let Some(bytes) = axeyum_smtlib::decode_packed_string(width, value) {
            let code_points: Vec<u32> = bytes.iter().map(|&b| u32::from(b)).collect();
            model.set(source_symbol, seq_value(&code_points));
        }
    }
    CheckResult::Sat(model)
}

/// [`render_string_value`] keyed by SYMBOL rather than by term.
///
/// `(get-value)` evaluates arbitrary terms and so dispatches on the term; the
/// `(get-model)` path already holds the symbol, and going through a term would
/// mean fabricating one. Both share the same rule: rewrite only what
/// [`Script::declared_strings`] lists, and leave a malformed packing as its raw
/// bit-vector rather than guessing at it.
fn render_string_value_for(script: &Script, symbol: SymbolId, value: Value) -> Value {
    if !script.declared_strings.iter().any(|&(s, _)| s == symbol) {
        return value;
    }
    match axeyum_smtlib::decode_packed_string_value(&value) {
        Some(bytes) => seq_value(&bytes.into_iter().map(u32::from).collect::<Vec<_>>()),
        None => value,
    }
}

/// Renders a declared `String`'s packed bit-vector value as a user-facing
/// string, leaving every other value untouched.
///
/// ADR-0029 gives a declared `String` the IR sort `(_ BitVec string_total(m))`,
/// so evaluation legitimately yields a `Bv` — and until this existed nothing
/// turned it back, so `(get-value (x))` on `(declare-fun x () String)` handed a
/// consumer `Bv { width: 100, value: 271378 }` instead of `"AB"`. That is not a
/// lifted model, and the standing rule is that every `sat` must be checkable by
/// evaluating the ORIGINAL term against the LIFTED model.
///
/// Only a term that IS one of the script's declared `String` symbols is
/// rewritten — never any bit-vector that merely happens to share the width.
/// `Script::declared_strings` exists precisely because the sort alone cannot
/// distinguish them, and decoding on width would render a genuine
/// `(_ BitVec 100)` as a bogus string: a wrong model, which is strictly worse
/// than an unreadable one. A packing the decoder rejects as malformed is left
/// as the raw `Bv` for the same reason.
///
/// The rendered shape matches [`seq_value`], so the packed route and the
/// bounded-source witness route hand a consumer the same thing.
fn render_string_value(script: &Script, term: TermId, value: Value) -> Value {
    let TermNode::Symbol(symbol) = script.arena.node(term) else {
        return value;
    };
    render_string_value_for(script, *symbol, value)
}

/// Evaluates active top-level `:named` assertions for an SMT-LIB
/// `(get-assignment)` query.
///
/// For a `sat` single-query script, this returns `(name, value)` pairs for the
/// active top-level assertions annotated as `(! t :named name)`, in active
/// assertion order after honoring `push`/`pop`, `check-sat-assuming`, and
/// `reset-assertions`. Popped names are not reported. Returns `Ok(None)` when
/// the script is `unsat`/`unknown` or has no active named assertions. Nested
/// named subterms are currently aliases for parsing; this helper reports the
/// top-level assertion assignments used by common SMT-LIB drivers.
///
/// # Errors
///
/// [`SolverError::Parse`] for malformed/unsupported text, any [`SolverError`]
/// from [`crate::solve`], or [`SolverError::Backend`] if a named assertion fails
/// to evaluate under a returned model.
pub fn solve_smtlib_get_assignment(
    input: &str,
    config: &SolverConfig,
) -> Result<Option<Vec<(String, bool)>>, SolverError> {
    let mut script = parse_script(input).map_err(|error| SolverError::Parse(error.to_string()))?;
    let query = smtlib_single_query(&script)?;
    let CheckResult::Sat(model) = solve(&mut script.arena, &query.assertions, config)? else {
        return Ok(None);
    };
    let assignment = model.to_assignment();
    let mut values = Vec::new();
    for (&term, name) in query.assertions.iter().zip(&query.assertion_names) {
        let Some(name) = name else {
            continue;
        };
        let value = axeyum_ir::eval(&script.arena, term, &assignment)
            .map_err(|e| SolverError::Backend(format!("get-assignment evaluation failed: {e}")))?;
        match value {
            Value::Bool(value) => values.push((name.clone(), value)),
            other => {
                return Err(SolverError::Backend(format!(
                    "get-assignment named assertion `{name}` evaluated to non-Bool value {other:?}"
                )));
            }
        }
    }
    if values.is_empty() {
        Ok(None)
    } else {
        Ok(Some(values))
    }
}

/// Returns scoped assertion-stack snapshots requested by SMT-LIB
/// `(get-assertions)` commands.
///
/// Each snapshot is rendered in SMT-LIB-style text at the exact command point,
/// after honoring prior `assert`, `push`, `pop`, and `reset-assertions`
/// commands. One-shot `check-sat-assuming` assumptions are intentionally not
/// retained in the assertion stack. Returns `Ok(None)` when the script requested
/// no assertion snapshots.
///
/// # Errors
///
/// [`SolverError::Parse`] for malformed/unsupported text.
pub fn solve_smtlib_get_assertions(
    input: &str,
    _config: &SolverConfig,
) -> Result<Option<Vec<Vec<String>>>, SolverError> {
    let script = parse_script(input).map_err(|error| SolverError::Parse(error.to_string()))?;
    let mut stack = Vec::<TermId>::new();
    let mut scopes = AssertionScopes::default();
    let mut snapshots = Vec::new();
    for command in &script.commands {
        match command {
            ScriptCommand::Assert(term) => stack.push(*term),
            ScriptCommand::Push(n) => {
                scopes.push(*n, stack.len());
            }
            ScriptCommand::Pop(n) => {
                if let Some(depth) = scopes.pop(*n).map_err(SolverError::Parse)? {
                    stack.truncate(depth);
                }
            }
            ScriptCommand::ResetAssertions => {
                stack.clear();
                scopes.clear();
            }
            ScriptCommand::GetAssertions => {
                snapshots.push(
                    stack
                        .iter()
                        .map(|&term| render(&script.arena, term))
                        .collect(),
                );
            }
            // Listed, not wildcarded: a new command that moves the assertion
            // stack must fail to compile here rather than be skipped.
            ScriptCommand::CheckSat
            | ScriptCommand::CheckSatAssuming(_)
            | ScriptCommand::SetLogic(_)
            | ScriptCommand::SetOption { .. }
            | ScriptCommand::GetModel
            | ScriptCommand::GetValue(_)
            | ScriptCommand::GetUnsatCore
            | ScriptCommand::GetProof
            | ScriptCommand::Echo(_)
            | ScriptCommand::Accepted
            | ScriptCommand::GetOption(_)
            | ScriptCommand::UnansweredOutput(_) => {}
        }
    }
    if snapshots.is_empty() {
        Ok(None)
    } else {
        Ok(Some(snapshots))
    }
}

/// Answers recorded SMT-LIB `(get-info :key)` queries.
///
/// The parser preserves `(set-info :key value)` metadata and requested
/// `(get-info :key)` commands. This helper returns one `(key, value)` row per
/// request, in script order. Recorded `set-info` values are returned verbatim;
/// `:name` and `:version` have axeyum defaults when the script did not set them.
/// `:reason-unknown` is computed only when requested: the single active query is
/// solved, and the backend's unknown reason is returned if the result is
/// `unknown`; otherwise it returns the empty SMT-LIB string literal. Unknown
/// info keys return `unsupported` rather than being silently dropped.
///
/// # Errors
///
/// [`SolverError::Parse`] for malformed/unsupported text, or any [`SolverError`]
/// from solving the active query for `:reason-unknown`.
pub fn solve_smtlib_get_info(
    input: &str,
    config: &SolverConfig,
) -> Result<Option<Vec<(String, String)>>, SolverError> {
    let mut script = parse_script(input).map_err(|error| SolverError::Parse(error.to_string()))?;
    if script.get_info_keys.is_empty() {
        return Ok(None);
    }

    let mut reason_unknown = None;
    if script
        .get_info_keys
        .iter()
        .any(|key| key == ":reason-unknown")
    {
        let query = smtlib_single_query(&script)?;
        let gate = StringGate::from_script(&script);
        let solved = solve(&mut script.arena, &query.assertions, config)?;
        let solved = gate.confirm(&mut script.arena, &query.assertions, config, solved)?;
        let solved = apply_word_route(&mut script, config, solved);
        reason_unknown = Some(match solved {
            CheckResult::Unknown(reason) if reason.detail.is_empty() => {
                format!("{:?}", reason.kind)
            }
            CheckResult::Unknown(reason) => reason.detail,
            CheckResult::Sat(_) | CheckResult::Unsat => "\"\"".to_owned(),
        });
    }

    let values = script
        .get_info_keys
        .iter()
        .map(|key| {
            let value = match key.as_str() {
                ":name" => script
                    .infos
                    .get(key)
                    .cloned()
                    .unwrap_or_else(|| "\"axeyum\"".to_owned()),
                ":version" => script
                    .infos
                    .get(key)
                    .cloned()
                    .unwrap_or_else(|| format!("\"{}\"", env!("CARGO_PKG_VERSION"))),
                ":reason-unknown" => reason_unknown.clone().unwrap_or_else(|| "\"\"".to_owned()),
                _ => script
                    .infos
                    .get(key)
                    .cloned()
                    .unwrap_or_else(|| "unsupported".to_owned()),
            };
            (key.clone(), value)
        })
        .collect();
    Ok(Some(values))
}

/// Answers recorded SMT-LIB `(get-option :key)` queries.
///
/// The parser preserves `(set-option :key value)` updates and requested
/// `(get-option :key)` commands. This helper returns one `(key, value)` row per
/// request, in script order. Explicitly set options are returned verbatim; common
/// SMT-LIB options have conservative defaults when the script did not set them.
/// Unknown options return `unsupported` rather than being silently dropped.
///
/// This is a command-surface helper only: not every standard option has full
/// semantic impact on the solver yet. For example, proof/model-producing helpers
/// are still explicit Rust APIs, while this function exposes the option state a
/// driver would observe.
///
/// # Errors
///
/// [`SolverError::Parse`] for malformed/unsupported text.
pub fn solve_smtlib_get_option(
    input: &str,
    _config: &SolverConfig,
) -> Result<Option<Vec<(String, String)>>, SolverError> {
    let script = parse_script(input).map_err(|error| SolverError::Parse(error.to_string()))?;
    if script.get_option_keys.is_empty() {
        return Ok(None);
    }

    let values = script
        .get_option_keys
        .iter()
        .map(|key| {
            let value = script
                .options
                .get(key)
                .cloned()
                .or_else(|| smtlib_option_default(key).map(str::to_owned))
                .unwrap_or_else(|| "unsupported".to_owned());
            (key.clone(), value)
        })
        .collect();
    Ok(Some(values))
}

fn smtlib_option_default(key: &str) -> Option<&'static str> {
    match key {
        ":diagnostic-output-channel" => Some("\"stderr\""),
        ":global-declarations"
        | ":print-success"
        | ":produce-assignments"
        | ":produce-models"
        | ":produce-proofs"
        | ":produce-unsat-assumptions"
        | ":produce-unsat-cores" => Some("false"),
        ":random-seed" | ":reproducible-resource-limit" | ":verbosity" => Some("0"),
        ":regular-output-channel" => Some("\"stdout\""),
        _ => None,
    }
}

/// Returns the model requested by an SMT-LIB `(get-model)` command.
///
/// For a `sat` single-query script that requested `(get-model)`, this returns
/// user-declared constants and interpreted functions in declaration order.
/// Quantifier locals, definitions/macros, and parser-internal lowering details
/// are not reported. Returns `Ok(None)` when no model was requested or the query
/// is `unsat`/`unknown`.
///
/// The helper returns [`Value`]s and [`FuncValue`]s rather than SMT-LIB text; a
/// full interactive command renderer is tracked separately under P4.4.
///
/// # Errors
///
/// [`SolverError::Parse`] for malformed/unsupported text, any [`SolverError`]
/// from [`crate::solve`], or [`SolverError::Backend`] if a sat model omits a
/// declared constant whose sort has no well-founded default.
pub fn solve_smtlib_get_model(
    input: &str,
    config: &SolverConfig,
) -> Result<Option<SmtLibModel>, SolverError> {
    let mut script = parse_script(input).map_err(|error| SolverError::Parse(error.to_string()))?;
    validate_query_requests(&script, "get-model")?;
    if !script.get_model {
        return Ok(None);
    }
    solve_parsed_smtlib_model(&mut script, config)
}

/// Solves an SMT-LIB script and returns its declaration-ordered model on `sat`.
///
/// Unlike [`solve_smtlib_get_model`], this Rust convenience accessor does not
/// require the input text to contain `(get-model)`. It is the appropriate API for
/// embedders that want the model of a complete script regardless of whether the
/// producer emitted `(get-model)`, `(get-value ...)`, or no model-query command.
/// The script must still contain exactly one effective check query; `unsat` and
/// `unknown` return `Ok(None)`.
///
/// # Errors
///
/// [`SolverError::Parse`] for malformed/unsupported text, any [`SolverError`]
/// from [`crate::solve`], or [`SolverError::Backend`] if a sat model omits a
/// declared constant whose sort has no well-founded default.
pub fn solve_smtlib_model(
    input: &str,
    config: &SolverConfig,
) -> Result<Option<SmtLibModel>, SolverError> {
    let mut script = parse_script(input).map_err(|error| SolverError::Parse(error.to_string()))?;
    solve_parsed_smtlib_model(&mut script, config)
}

fn solve_parsed_smtlib_model(
    script: &mut Script,
    config: &SolverConfig,
) -> Result<Option<SmtLibModel>, SolverError> {
    let query = smtlib_single_query(script)?;
    let CheckResult::Sat(model) = solve(&mut script.arena, &query.assertions, config)? else {
        return Ok(None);
    };

    let constants = script
        .model_declarations_at(0)
        .0
        .iter()
        .map(|&symbol| {
            let (name, sort) = script.arena.symbol(symbol);
            let value = model
                .get(symbol)
                .or_else(|| well_founded_default(&script.arena, sort));
            let Some(value) = value else {
                return Err(SolverError::Backend(format!(
                    "get-model could not complete symbol `{name}` of sort {sort:?}"
                )));
            };
            // Same lift `(get-value)` applies: a declared `String` is packed into
            // a bit-vector by ADR-0029, so without this `(get-model)` reports
            // `Bv { width: 100, .. }` for a variable the user declared `String`.
            // Keyed on `Script::declared_strings`, never on the width — a genuine
            // `(_ BitVec 100)` must come back untouched, since decoding one would
            // be a WRONG model rather than merely an unreadable one.
            let value = render_string_value_for(script, symbol, value);
            Ok((name.to_owned(), value))
        })
        .collect::<Result<Vec<_>, SolverError>>()?;
    let mut used_functions = None;
    let functions = script
        .model_declarations_at(0)
        .1
        .iter()
        .map(|&func| {
            let (name, _, _) = script.arena.function(func);
            model_function_for_query(
                &script.arena,
                &query.assertions,
                &model,
                func,
                &mut used_functions,
            )
            .map(|value| (name.to_owned(), value.into_owned()))
            .map_err(SolverError::Backend)
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Some(SmtLibModel {
        constants,
        functions,
    }))
}

// An unbounded refutation of the complete conjunction does not transfer to
// a subset selected by the packed solver. Admit each deletion only if the
// unbounded relaxation refutes the remaining assertions on its own.
fn smtlib_core(
    arena: &mut TermArena,
    assertions: &[TermId],
    gate: &StringGate,
    config: &SolverConfig,
) -> Result<Option<Vec<usize>>, SolverError> {
    if !gate.active {
        return unsat_core(arena, assertions, config);
    }
    let deadline = config
        .timeout
        .and_then(|t| crate::MonotonicInstant::now().checked_add(t));
    let expired = || axeyum_ir::stop::stop_requested() || axeyum_ir::stop::past_deadline(deadline);
    let mut refuted = |trial: &[TermId]| -> Result<bool, SolverError> {
        if trial.is_empty() || expired() {
            return Ok(false);
        }
        let mut remaining = config.clone();
        if let Some(at) = deadline {
            remaining.timeout = Some(at.saturating_duration_since(crate::MonotonicInstant::now()));
        }
        // An unknown seed asks only for a proof from the unbounded
        // abstraction, without asserting a packed verdict or running the
        // bound-bite detector. Never treat a decline as a refutation.
        let seed = CheckResult::Unknown(UnknownReason::new(
            UnknownKind::Incomplete,
            "unconfirmed string core",
        ));
        let result = gate.confirm(arena, trial, &remaining, seed)?;
        Ok(matches!(result, CheckResult::Unsat) && !expired())
    };
    if !refuted(assertions)? {
        return Ok(None);
    }
    let mut core: Vec<usize> = (0..assertions.len()).collect();
    let mut trial = Vec::with_capacity(core.len());
    let mut index = 0;
    while index < core.len() && core.len() > 1 {
        if expired() {
            return Ok(None);
        }
        trial.clear();
        trial.extend(
            core.iter()
                .filter(|&&i| i != core[index])
                .map(|&i| assertions[i]),
        );
        if refuted(&trial)? {
            core.remove(index);
        } else {
            index += 1;
        }
    }
    trial.clear();
    trial.extend(core.iter().map(|&i| assertions[i]));
    Ok(refuted(&trial)?.then_some(core))
}

/// Extracts an **unsat core** from an SMT-LIB script (`get-unsat-core`): the
/// conjunction of all its assertions is decided, and if it is `unsat`, a deletion-reduced
/// unsatisfiable subset is returned, reported as the assertions' `:named` labels
/// where present (and `assertion #i` otherwise, in script order). Returns
/// `Ok(None)` when the script is `sat`/`unknown` (no core exists).
///
/// A deletion requires confirmed unsatisfiability of the subset. Incomplete
/// checks can leave extra names. For bounded strings, an unconfirmed core
/// returns `Ok(None)` even if the packed formula alone is unsatisfiable.
///
/// # Errors
///
/// [`SolverError::Parse`] for malformed/unsupported text, or any [`SolverError`]
/// from the underlying [`crate::unsat_core`] solving. Returns
/// [`SolverError::Unsupported`] if a generated label for an unnamed
/// assertion collides with an active source label.
pub fn solve_smtlib_unsat_core(
    input: &str,
    config: &SolverConfig,
) -> Result<Option<Vec<String>>, SolverError> {
    let mut script = parse_script(input).map_err(|error| SolverError::Parse(error.to_string()))?;
    validate_query_requests(&script, "get-unsat-core")?;
    let query = smtlib_single_query(&script)?;
    let gate = StringGate::from_script(&script);
    let Some(core) = smtlib_core(&mut script.arena, &query.assertions, &gate, config)? else {
        return Ok(None);
    };
    // The convenience API synthesizes labels for unnamed assertions.
    // A quoted user symbol can collide with one even if deletion retained
    // only one member of the pair. Check against the entire active query.
    for name in query.assertion_names.iter().flatten() {
        if let Some(index) = name
            .strip_prefix("assertion #")
            .and_then(|n| n.parse::<usize>().ok())
            && query.assertion_names.get(index) == Some(&None)
            && *name == format!("assertion #{index}")
        {
            return Err(SolverError::Unsupported(format!(
                "ambiguous unsat core label `{name}` also identifies an unnamed assertion"
            )));
        }
    }
    let names = core
        .into_iter()
        .map(|i| {
            query
                .assertion_names
                .get(i)
                .and_then(Clone::clone)
                .unwrap_or_else(|| format!("assertion #{i}"))
        })
        .collect();
    Ok(Some(names))
}

/// Produces a checkable **Alethe proof** for an SMT-LIB script (`get-proof`):
/// when the conjunction of its assertions is `unsat` and falls within a supported
/// proof fragment, returns the textual Alethe proof, re-validated by the in-tree
/// checker before it is returned. Four fragments are tried, in order:
///
/// - **`QF_BV`**: a complete `bitblast_*` → CNF-introduction → resolution
///   refutation deriving `(cl)` (re-checked by [`check_alethe`]).
/// - **`QF_UF`** (EUF) / **`QF_ABV`**: a congruence/transitivity refutation
///   (re-checked by [`check_alethe`]) — also proves array extensionality
///   (`select`/`store` as UF) and the array read-over-write-same disequality (the
///   latter via the internal-only `read_over_write_same` rule).
/// - **`QF_LRA`**: a Farkas `la_generic` + resolution refutation (re-checked by
///   [`crate::check_alethe_lra`], which decides the `la_generic` coefficients).
/// - **`QF_LIA`**: an integer `lia_generic` refutation (re-checked by
///   [`crate::check_alethe_lra`], which honors integrality).
///
/// Each emitter is self-validating (it returns a proof only when it checks), and
/// this re-validates again as defense in depth. The first three fragments' proofs
/// are also accepted by the external Carcara checker (see
/// `crates/axeyum-solver/tests/carcara_crosscheck.rs`); the **`QF_LIA`** proof is
/// checkable only *internally* — Carcara has no `lia_generic` rule and treats it as
/// a hole — so it is tried LAST, after the Carcara-valid routes.
///
/// Returns `Ok(None)` when no Alethe proof is available — the script is
/// `sat`/`unknown`, the check used nonempty assumptions, or the refutation
/// is outside all supported fragments (e.g. `QF_BV`
/// with shifts/division/remainder, or a theory with no Alethe emitter yet).
///
/// An exhausted timeout returns `Ok(None)` before starting another stage.
///
/// # Errors
///
/// [`SolverError::Parse`] for malformed/unsupported text.
pub fn solve_smtlib_get_proof(
    input: &str,
    config: &SolverConfig,
) -> Result<Option<String>, SolverError> {
    let deadline = config
        .timeout
        .and_then(|budget| Instant::now().checked_add(budget));
    let mut script = match axeyum_smtlib::parse_script_within(input, deadline) {
        Ok(script) => script,
        Err(axeyum_smtlib::SmtError::DeadlineExceeded(_)) => return Ok(None),
        Err(error) => return Err(SolverError::Parse(error.to_string())),
    };
    validate_query_requests(&script, "get-proof")?;
    // An exact source refutation has no packed assertion stack. Its proof
    // belongs to the evidence API, so the textual Alethe emitter has no output.
    if script.word_only_fallback.is_some() {
        return Ok(None);
    }
    let query = smtlib_single_query(&script)?;
    if script.commands.iter().any(nonempty_assumptions) {
        return Ok(None);
    }
    // Bounded-string gate (P2.7 A.2): a proof of the *lowered* (bounded) query
    // is not a proof for the script unless the `unsat` is bound-independent —
    // confirm before emitting (e.g. a bit-blast refutation of `len(s) = 9`
    // against the encoding bound proves nothing about the real string theory).
    let gate = StringGate::from_script(&script);
    if gate.active {
        let Some(remaining) = crate::auto::config_with_remaining_timeout(config, deadline) else {
            return Ok(None);
        };
        let result = solve(&mut script.arena, &query.assertions, &remaining)?;
        let Some(remaining) = crate::auto::config_with_remaining_timeout(config, deadline) else {
            return Ok(None);
        };
        if !matches!(
            gate.confirm(&mut script.arena, &query.assertions, &remaining, result)?,
            CheckResult::Unsat
        ) {
            return Ok(None);
        }
    }
    Ok(alethe_proof_for(&script.arena, &query.assertions, deadline))
}

/// Decides an **incremental** SMT-LIB script, returning one result per
/// `check-sat` in order (ADR-0009 lifecycle, ADR-0018 front door).
///
/// `push`/`pop` scope the assertion stack: `(push n)` opens `n` nested scopes,
/// `(pop n)` drops the assertions made within the `n` innermost ones, and each
/// `check-sat` decides the conjunction of the currently-active assertions.
/// `(check-sat-assuming (l …))` decides the active assertions together with the
/// assumption literals `l`, *without* retaining them past that query. The
/// decision at each `check-sat` is by [`crate::solve`] over that assertion set —
/// re-solved from scratch, which is *semantically equivalent* to incremental
/// solving (the warm-restart backends, ADR-0009, are a performance path, not a
/// soundness one). Declarations are global (the shared arena keeps them), which
/// is sound for deciding the assertion sets even across `pop`.
///
/// Every other output command in the script — `get-model`, `get-value`,
/// `get-unsat-core`, `get-proof` — is **dropped**, and `set-option` has no
/// effect. That is deliberate here: this is the verdict-only contract, and
/// honoring `(set-option :timeout …)` would change what an existing corpus file
/// decides. [`solve_smtlib_session`] is the same walk with those commands
/// answered; this function delegates to it, so the two cannot report different
/// verdicts.
///
/// # Errors
///
/// [`SolverError::Parse`] for malformed/unsupported text, or any
/// [`SolverError`] from a per-`check-sat` [`crate::solve`].
pub fn solve_smtlib_incremental(
    input: &str,
    config: &SolverConfig,
) -> Result<Vec<CheckResult>, SolverError> {
    Ok(
        run_session_input(input, config, SessionPolicy::VerdictsOnly)?
            .into_iter()
            .map(|response| match response {
                SmtLibResponse::CheckSat(result) => result,
                other => unreachable!("VerdictsOnly emits only CheckSat, got {other:?}"),
            })
            .collect(),
    )
}

// ---------------------------------------------------------------------------
// The SMT-LIB **session**: one response per output command, in script order.
// ---------------------------------------------------------------------------

/// One SMT-LIB response, in command order (ADR-0541).
///
/// [`solve_smtlib_incremental`] answers `check-sat` and nothing else, and every
/// other output command in the script is silently dropped. That is the shape a
/// consumer notices first: `(get-model)` after a `sat` produces no output and no
/// complaint, which is indistinguishable from a solver that has no model.
///
/// A session answers each output command where it *stands*, against the scoped
/// assertion stack at that point, and says `unsupported` — never nothing — where
/// it cannot.
///
/// Deliberately **not** `#[non_exhaustive]`: a downstream `match` would then need
/// a wildcard, and the wildcard is exactly how a new response variant gets
/// silently dropped by the driver that is supposed to print it. `axeyum_cli`
/// matches this exhaustively, so adding a variant here fails to compile there.
#[derive(Debug, Clone)]
pub enum SmtLibResponse {
    /// `(check-sat)` / `(check-sat-assuming …)`. The verdict is produced by
    /// exactly the same walk as [`solve_smtlib_incremental`], which delegates
    /// here; a session cannot decide a query differently from the verdict-only
    /// front door because it is not a second implementation of it.
    CheckSat(CheckResult),
    /// `(get-model)` after a `sat`: the rendered `( (define-fun …) … )` block.
    ///
    /// Text rather than an [`SmtLibModel`] because rendering a value needs the
    /// [`TermArena`] the response would otherwise have to borrow, and because
    /// the *decision to decline* is part of rendering: a value with no
    /// re-parseable SMT-LIB spelling here makes the command `unsupported`
    /// instead. Callers wanting the typed model still have
    /// [`solve_smtlib_model`].
    Model(String),
    /// `(get-value (t …))` after a `sat`: one `(term as written, value as
    /// rendered)` pair per requested term, in request order. Text for the same
    /// reason as [`SmtLibResponse::Model`]; the typed form is
    /// [`solve_smtlib_get_value`].
    Values(Vec<(String, String)>),
    /// `(get-unsat-core)` after an `unsat`: the `:named` labels of a core.
    /// Unnamed assertions and assumptions remain implicit in the context.
    UnsatCore(Vec<String>),
    /// `(get-proof)` after an `unsat`: a textual Alethe proof, re-checked by the
    /// in-tree checker before it is returned (same emitters and same
    /// re-validation as [`solve_smtlib_get_proof`]).
    Proof(String),
    /// The value of a supported option at its request point.
    OptionValue {
        /// The requested SMT-LIB option keyword.
        key: String,
        /// The active value rendered in SMT-LIB syntax.
        value: String,
    },
    /// `(echo "…")`.
    Echo(String),
    /// `(get-assertions)`: the currently-active assertion stack at that command
    /// point, one rendered term per entry.
    Assertions(Vec<String>),
    /// The SMT-LIB `unsupported` response, with the command that drew it and a
    /// human-readable reason. A reason is always present: "unsupported" with no
    /// cause is the silent no-op wearing a different hat.
    Unsupported {
        /// The command keyword, e.g. `set-option` or `get-model`.
        command: String,
        /// Why it could not be answered.
        detail: String,
    },
    /// The SMT-LIB `(error "…")` response — the command is well-formed but
    /// illegal in this state (e.g. `(get-unsat-core)` without
    /// `:produce-unsat-cores`, which both Z3 4.13.3 and cvc5 1.3.4 report as an
    /// error rather than as `unsupported`).
    Error {
        /// The command keyword.
        command: String,
        /// The message.
        message: String,
    },
    /// `success`, emitted only under `(set-option :print-success true)`.
    Success,
}

/// How much of the script a session walk answers.
#[derive(Clone, Copy, PartialEq, Eq)]
enum SessionPolicy {
    /// `check-sat` only, and no option has any effect — the historical
    /// [`solve_smtlib_incremental`] contract, preserved verbatim so that adding
    /// a session could not move a verdict on any existing corpus file.
    VerdictsOnly,
    /// Every command, with `set-option` honored.
    Full,
}

/// The options a session honors. Anything not listed here draws `unsupported`,
/// which is the whole point: an option that is accepted and ignored is a lie the
/// consumer cannot see.
#[derive(Debug, Clone)]
// Independent options rather than one state machine: `:produce-models` does not
// constrain `:produce-proofs`, and folding any pair into an enum would invent a
// relationship the standard does not have.
#[allow(clippy::struct_excessive_bools)]
struct SessionOptions {
    /// `:produce-models`. Defaults to **true**: Z3 4.13.3 and cvc5 1.3.4 both
    /// answer `(get-model)` in a script that never set it, and only refuse when
    /// it is explicitly `false` [measured 2026-08-21].
    produce_models: bool,
    /// `:produce-unsat-cores`. Defaults to **false**, matching both references,
    /// which error on `(get-unsat-core)` unless it was set.
    produce_unsat_cores: bool,
    /// `:produce-proofs`. Defaults to **false**, by analogy with cores; no
    /// reference agrees on this one, so the strict reading is used.
    produce_proofs: bool,
    /// `:print-success`. Defaults to **false** (both references).
    print_success: bool,
    /// The parser has already applied this scope policy.
    global_declarations: bool,
    /// `:timeout`, in milliseconds.
    timeout_ms: Option<u64>,
    /// `:model-preference` (ADR-2140): `any`, `zero` or `least-unsigned`.
    /// `None` until the script sets it, and then the caller's
    /// [`SolverConfig::model_preference`] stands -- a script that says nothing
    /// gets exactly the configured search.
    model_preference: Option<ModelPreference>,
}

impl Default for SessionOptions {
    fn default() -> Self {
        SessionOptions {
            produce_models: true,
            produce_unsat_cores: false,
            produce_proofs: false,
            print_success: false,
            global_declarations: false,
            timeout_ms: None,
            model_preference: None,
        }
    }
}

impl SessionOptions {
    /// The configuration a `check-sat` runs under: the caller's, with the
    /// script's `:timeout` folded in under the caller's ceiling and its
    /// `:model-preference` (if set) replacing the caller's.
    fn effective(&self, config: &SolverConfig, ceiling: Option<Duration>) -> SolverConfig {
        let mut effective = match self.timeout_ms {
            Some(ms) => {
                let asked = Duration::from_millis(ms);
                config
                    .clone()
                    .with_timeout(ceiling.map_or(asked, |cap| cap.min(asked)))
            }
            None => config.clone(),
        };
        if let Some(preference) = self.model_preference {
            effective = effective.with_model_preference(preference);
        }
        effective
    }
}

/// SMT-LIB `b_value`: exactly `true` or `false` (§3.9). Anything else is a
/// malformed option value, not a false.
fn parse_smtlib_bool(value: &str) -> Option<bool> {
    match value {
        "true" => Some(true),
        "false" => Some(false),
        _ => None,
    }
}

/// Decides an SMT-LIB script as a **session**, returning one response per output
/// command in script order (ADR-0541).
///
/// This is the driver behind `axeyum_cli`. Relative to
/// [`solve_smtlib_incremental`] it adds `get-model`, `get-value`,
/// `get-unsat-core`, `get-proof`, `echo`, and a `set-option` that reports
/// `unsupported` for every option it does not honor.
///
/// The verdicts are not a second opinion: [`solve_smtlib_incremental`] is
/// implemented as this walk with `SessionPolicy::VerdictsOnly`, so the two
/// cannot disagree about a `check-sat`.
///
/// # Divergences from `z3 file.smt2`, stated rather than discovered
///
/// - **`(exit)` does not stop the walk.** This parser reads the whole script
///   before anything is decided, so honoring `exit` would mean dropping trailing
///   commands — a verdict-stream change to every corpus file that ends in one.
/// - **Declarations are global.** A `declare-fun` inside a `push` survives the
///   matching `pop` (documented on [`solve_smtlib_incremental`]), so a
///   `(get-model)` may name a symbol Z3 would consider out of scope, and names
///   symbols declared *later* in the file.
/// - **`(get-model)` and `(get-value …)` decline rather than guess.** A value
///   whose sort has no re-parseable SMT-LIB spelling here — an uninterpreted
///   carrier token, a datatype, an array, an algebraic real — makes the whole
///   command `unsupported`. Printing a placeholder would hand a consumer
///   something that looks like a model and is not one.
///
/// # Errors
///
/// [`SolverError::Parse`] for malformed/unsupported text, or any
/// [`SolverError`] from a per-`check-sat` [`crate::solve`]. A command that is
/// merely illegal in its state is an [`SmtLibResponse::Error`] in the stream,
/// not a `Result::Err` — the script keeps running, as it does under both
/// reference solvers.
pub fn solve_smtlib_session(
    input: &str,
    config: &SolverConfig,
) -> Result<Vec<SmtLibResponse>, SolverError> {
    run_session_input(input, config, SessionPolicy::Full)
}

fn run_session_input(
    input: &str,
    config: &SolverConfig,
    policy: SessionPolicy,
) -> Result<Vec<SmtLibResponse>, SolverError> {
    match axeyum_smtlib::parse_session_with_string_bound_within(input, DEFAULT_STRING_BOUND, None) {
        Ok(mut script) => run_session(&mut script, config, policy),
        Err(error) => {
            let queries = axeyum_smtlib::flat_string_queries_on_decline(input, &error)
                .ok_or_else(|| SolverError::Parse(error.to_string()))?;
            let mut responses = Vec::new();
            for query in queries {
                let mut script = query.map_err(|error| SolverError::Parse(error.to_string()))?;
                responses.extend(run_session(&mut script, config, policy)?);
            }
            Ok(responses)
        }
    }
}

/// Whether `name` is shaped like an SMT-LIB logic name.
///
/// Used **only** to answer `(set-logic …)` with `unsupported` for a name that is
/// not a logic at all, which is what Z3 4.13.3 does — it prints `unsupported`,
/// then carries on and decides the script [measured 2026-08-21].
///
/// # Why a shape rule and not a list
///
/// This started as a hand-written list of logic names and the list was wrong on
/// its first contact with the corpus: it omitted **`BV`**, which 59 tracked
/// benchmark files declare. SMT-LIB logic names are *generated* — an optional
/// `QF_` prefix followed by theory tokens in canonical order — so a list is a
/// snapshot of someone's memory and a shape rule is the actual grammar. A shape
/// rule can over-accept (`QF_AFFS` passes and is not a division), and that costs
/// nothing here because nothing is enforced; a list that under-accepts prints
/// `unsupported` at a file that is perfectly well-formed, which is noise a
/// consumer cannot distinguish from a real refusal.
///
/// # This is not conformance checking, and that is a decision
///
/// Rejecting `Int` under `QF_BV` is standards-correct and both references do it.
/// Measured 2026-08-21 over the 1,430 tracked `.smt2` files: every one declares
/// a logic, and a minimal five-rule conformance check flags **5** of them (all
/// `QF_SLIA` scripts using `(_ BitVec n)` sequence elements, which `QF_SLIA` does
/// not have). Z3 4.13.3 rejects all five at the parser — `unknown sort
/// 'BitVec'` — and axeyum decides one of them (`sat`).
///
/// So the cost of enforcing is one decided file, which is not the reason to
/// decline. The reason is that enforcement needs a complete logic → theory
/// table, and a table with a hole rejects a *correct* file: a false refusal is
/// worse than deciding a nonconforming script, because the second is a superset
/// of what was asked and the first is a wrong answer. The table is the work, and
/// it is not started here rather than half-started.
/// `logic_conformance_would_reject_five_corpus_files` in
/// `tests/smtlib_session.rs` pins the measurement so the claim above cannot
/// quietly stop being true.
fn is_smtlib_logic_name(name: &str) -> bool {
    // Theory tokens in canonical name order; longest alternative first within a
    // group so `LIRA` is not read as `LIA` + junk and `SEQ` not as `S` + junk.
    const GROUPS: &[&[&str]] = &[
        &["AX", "A"],
        &["UF"],
        &["BV"],
        &["FP"],
        &["DT"],
        &["SEQ", "S"],
        &["FF"],
        &["C"],
        &["LIRA", "LIA", "LRA", "NIRA", "NIA", "NRA", "IDL", "RDL"],
        &["T"],
        &["FS"],
    ];
    if matches!(name, "ALL" | "HORN" | "QF_EIA") {
        return true;
    }
    let rest = name.strip_prefix("QF_").unwrap_or(name);
    if rest.is_empty() {
        return false;
    }
    let mut rest = rest;
    for group in GROUPS {
        for token in *group {
            if let Some(tail) = rest.strip_prefix(token) {
                rest = tail;
                break;
            }
        }
    }
    rest.is_empty()
}

#[allow(clippy::too_many_lines)]
fn run_session(
    script: &mut Script,
    config: &SolverConfig,
    policy: SessionPolicy,
) -> Result<Vec<SmtLibResponse>, SolverError> {
    let gate = StringGate::from_script(script);
    let mut options = SessionOptions::default();
    // The caller's timeout is a CEILING on the script's `:timeout`, never the
    // other way round: a script that asks for a longer budget than the operator
    // granted does not get it.
    let ceiling = config.timeout;
    let mut effective = config.clone();

    // `:named` labels, keyed by term, in the parser's assertion order — the same
    // reconstruction `smtlib_single_query` performs, because `ScriptCommand::Assert`
    // carries the term and not its label.
    let mut names_by_term = BTreeMap::<TermId, VecDeque<Option<String>>>::new();
    for (&assertion, name) in script.assertions.iter().zip(&script.assertion_names) {
        names_by_term
            .entry(assertion)
            .or_default()
            .push_back(name.clone());
    }

    let mut stack: Vec<TermId> = Vec::new();
    let mut names: Vec<Option<String>> = Vec::new();
    let mut scopes = AssertionScopes::default();
    let mut responses = Vec::new();
    // The last `check-sat` and the exact assertion set it decided. `get-model`,
    // `get-value`, `get-unsat-core` and `get-proof` all answer about THAT query,
    // not about the stack as it stands now — which is the same thing unless the
    // script asserted more in between, in which case SMT-LIB says the model
    // command is illegal and both references error.
    let mut last: Option<DecidedQuery> = None;
    let mut stack_dirty_since_check = true;

    let full = policy == SessionPolicy::Full;
    // Clone the command stream so the per-`check-sat` word route can take
    // `&mut script` (arena + word-problem side channel) without holding a borrow
    // of `script.commands` across the loop body.
    let commands = script.commands.clone();
    for (index, command) in commands.iter().enumerate() {
        stack_dirty_since_check |= script.declaration_change_at(index);
        match command {
            ScriptCommand::Assert(t) => {
                stack.push(*t);
                names.push(
                    names_by_term
                        .get_mut(t)
                        .and_then(VecDeque::pop_front)
                        .unwrap_or(None),
                );
                stack_dirty_since_check = true;
            }
            ScriptCommand::Push(n) => {
                scopes.push(*n, stack.len());
                stack_dirty_since_check = true;
                if full {
                    responses.extend(session_ack(&options));
                }
            }
            ScriptCommand::Pop(n) => {
                match scopes.pop(*n) {
                    Ok(Some(depth)) => {
                        stack.truncate(depth);
                        names.truncate(depth);
                    }
                    Ok(None) => {}
                    Err(message) if full => {
                        responses.push(SmtLibResponse::Error {
                            command: "pop".into(),
                            message,
                        });
                        continue;
                    }
                    Err(message) => return Err(SolverError::Parse(message)),
                }
                stack_dirty_since_check = true;
                if full {
                    responses.extend(session_ack(&options));
                }
            }
            ScriptCommand::CheckSat if script.word_only_fallback.is_some() => {
                let result = decide_word_only(script, &effective)?;
                responses.push(SmtLibResponse::CheckSat(result));
            }
            ScriptCommand::CheckSat => {
                let started = crate::MonotonicInstant::now();
                // The parser derives this fact only for the active prefix of
                // a single unscoped check. A packed proof would certify a
                // different subject, even when search could also refute it.
                let deadline = effective.timeout.and_then(|budget| started.checked_add(budget));
                let (result, proof_eligible) = if script.source_string_semantic_unsat
                    && !axeyum_ir::stop::stop_requested()
                    && !axeyum_ir::stop::past_deadline(deadline)
                {
                    let result = CheckResult::Unsat;
                    record_front_door_result(front_door_stage::SOURCE_STRING_SEMANTIC_UNSAT, &result);
                    (result, false)
                } else {
                    let result = solve(&mut script.arena, &stack, &effective)?;
                    let result = gate.confirm(&mut script.arena, &stack, &effective, result)?;
                    let proof_eligible = !gate.active || matches!(result, CheckResult::Unsat);
                    let result = apply_word_route_at_check(script, &effective, result, Some(&stack));
                    (result, proof_eligible)
                };
                let mut result =
                    session_model_preference(script, index, &stack, &effective, result, started);
                restrict_query_model(script, index, &mut result, None);
                last = Some(DecidedQuery {
                    index,
                    result: result.clone(),
                    assertions: stack.clone(),
                    assertion_names: names.clone(),
                    proof_eligible,
                });
                stack_dirty_since_check = false;
                responses.push(SmtLibResponse::CheckSat(result));
            }
            ScriptCommand::CheckSatAssuming(assumptions) => {
                // Decide the active assertions together with the assumptions, but
                // do not retain them: solve a temporary stack, then discard.
                let mut with = stack.clone();
                with.extend_from_slice(assumptions);
                let started = crate::MonotonicInstant::now();
                let result = solve(&mut script.arena, &with, &effective)?;
                let result = gate.confirm(&mut script.arena, &with, &effective, result)?;
                let proof_eligible = !gate.active || matches!(result, CheckResult::Unsat);
                // The word-problem side channel is `None` whenever the script
                // uses `check-sat-assuming` (see `build_word_problem`), so this is
                // a plain pass-through here; kept uniform with the other queries.
                let result = apply_word_route(script, &effective, result);
                let mut result =
                    session_model_preference(script, index, &with, &effective, result, started);
                restrict_query_model(script, index, &mut result, None);
                let mut with_names = names.clone();
                with_names.resize(with.len(), None);
                last = Some(DecidedQuery {
                    index,
                    result: result.clone(),
                    assertions: with,
                    assertion_names: with_names,
                    proof_eligible,
                });
                stack_dirty_since_check = false;
                responses.push(SmtLibResponse::CheckSat(result));
            }
            ScriptCommand::ResetAssertions => {
                // Remove all assertions and open scopes (declarations stay interned
                // in the arena). Subsequent `check-sat`s see only assertions made
                // after the reset — the SMT-LIB `reset-assertions` semantics.
                stack.clear();
                names.clear();
                scopes.clear();
                stack_dirty_since_check = true;
                if full {
                    responses.extend(session_ack(&options));
                }
            }
            ScriptCommand::GetAssertions => {
                if full {
                    responses.push(SmtLibResponse::Assertions(
                        stack
                            .iter()
                            .map(|&term| render(&script.arena, term))
                            .collect(),
                    ));
                }
            }
            ScriptCommand::SetLogic(logic) => {
                if !full {
                    continue;
                }
                if is_smtlib_logic_name(logic) {
                    responses.extend(session_ack(&options));
                } else {
                    responses.push(SmtLibResponse::Unsupported {
                        command: "set-logic".to_owned(),
                        detail: format!("`{logic}` is not an SMT-LIB logic name"),
                    });
                }
            }
            ScriptCommand::SetOption { key, value } => {
                if !full {
                    continue;
                }
                responses.extend(apply_set_option(&mut options, key, value));
                effective = options.effective(config, ceiling);
            }
            ScriptCommand::Echo(text) => {
                if full {
                    responses.push(SmtLibResponse::Echo(text.clone()));
                }
            }
            ScriptCommand::Accepted => {
                if full {
                    responses.extend(session_ack(&options));
                }
            }
            ScriptCommand::GetOption(key) => {
                if full {
                    responses.push(answer_get_option(&options, &effective, key));
                }
            }
            ScriptCommand::UnansweredOutput(keyword) => {
                if full {
                    responses.push(SmtLibResponse::Unsupported {
                        command: keyword.clone(),
                        detail: "not answered by this front door".to_owned(),
                    });
                }
            }
            ScriptCommand::GetModel => {
                if full {
                    responses.push(answer_get_model(
                        script,
                        &options,
                        last.as_ref(),
                        stack_dirty_since_check,
                    ));
                }
            }
            ScriptCommand::GetValue(requested) => {
                if full {
                    responses.push(answer_get_value(
                        script,
                        &options,
                        last.as_ref(),
                        stack_dirty_since_check,
                        requested,
                    ));
                }
            }
            ScriptCommand::GetUnsatCore => {
                if full {
                    responses.push(answer_get_unsat_core(
                        script,
                        &gate,
                        &options,
                        &effective,
                        last.as_ref(),
                        stack_dirty_since_check,
                    )?);
                }
            }
            ScriptCommand::GetProof => {
                if full {
                    responses.push(answer_get_proof(
                        script,
                        &options,
                        last.as_ref(),
                        stack_dirty_since_check,
                        effective.timeout,
                    ));
                }
            }
        }
    }
    Ok(responses)
}

/// The acknowledgement of a command that succeeded and has no other answer:
/// `success` under `:print-success`, and nothing at all otherwise (both
/// references default to silence here).
fn session_ack(options: &SessionOptions) -> Option<SmtLibResponse> {
    options.print_success.then_some(SmtLibResponse::Success)
}

fn answer_get_option(
    options: &SessionOptions,
    effective: &SolverConfig,
    key: &str,
) -> SmtLibResponse {
    let value = match key {
        ":global-declarations" => options.global_declarations.to_string(),
        ":produce-models" => options.produce_models.to_string(),
        ":produce-unsat-cores" => options.produce_unsat_cores.to_string(),
        ":produce-proofs" => options.produce_proofs.to_string(),
        ":print-success" => options.print_success.to_string(),
        ":timeout" => effective.timeout.map_or(0, |timeout| timeout.as_millis()).to_string(),
        ":model-preference" => effective.model_preference.as_str().to_owned(),
        other => return SmtLibResponse::Unsupported {
            command: "get-option".to_owned(),
            detail: format!("`{other}` is not honored by this solver"),
        },
    };
    SmtLibResponse::OptionValue { key: key.to_owned(), value }
}

/// Applies one `(set-option :key value)`.
///
/// The honored set is closed on purpose. An option outside it draws
/// `unsupported`, which is what cvc5 1.3.4 does and what SMT-LIB §4.1.7
/// prescribes; Z3 4.13.3 raises an error instead, and the standard response is
/// the one chosen here.
fn apply_set_option(
    options: &mut SessionOptions,
    key: &str,
    value: &str,
) -> Option<SmtLibResponse> {
    fn flag(slot: &mut bool, key: &str, value: &str) -> Result<(), SmtLibResponse> {
        match parse_smtlib_bool(value) {
            Some(v) => {
                *slot = v;
                Ok(())
            }
            None => Err(SmtLibResponse::Error {
                command: "set-option".to_owned(),
                message: format!("{key} expects true or false, got `{value}`"),
            }),
        }
    }
    let set = match key {
        // Parsing applies the declaration scope policy before execution.
        ":global-declarations" => flag(&mut options.global_declarations, key, value),
        ":produce-models" => flag(&mut options.produce_models, key, value),
        ":produce-unsat-cores" => flag(&mut options.produce_unsat_cores, key, value),
        ":produce-proofs" => flag(&mut options.produce_proofs, key, value),
        ":print-success" => flag(&mut options.print_success, key, value),
        ":timeout" => match value.parse::<u64>() {
            Ok(ms) => {
                options.timeout_ms = Some(ms);
                Ok(())
            }
            Err(_) => Err(SmtLibResponse::Error {
                command: "set-option".to_owned(),
                message: format!(":timeout expects milliseconds, got `{value}`"),
            }),
        },
        // ADR-2140. Not an SMT-LIB standard option; a solver-specific one in
        // the way `:timeout` is, honored because a consumer that sets it and
        // reads `success` must get the policy it asked for. A value outside
        // the three is an ERROR, not `unsupported`: the option is honored and
        // the value is wrong, which is the `:timeout expects milliseconds`
        // case, not the `:foo is not honored` one.
        ":model-preference" => match ModelPreference::parse(value) {
            Some(preference) => {
                options.model_preference = Some(preference);
                Ok(())
            }
            None => Err(SmtLibResponse::Error {
                command: "set-option".to_owned(),
                message: format!(
                    ":model-preference expects `any`, `zero` or `least-unsigned`, got `{value}`"
                ),
            }),
        },
        other => {
            return Some(SmtLibResponse::Unsupported {
                command: "set-option".to_owned(),
                detail: format!("`{other}` is not honored by this solver"),
            });
        }
    };
    match set {
        Ok(()) => session_ack(options),
        Err(error) => Some(error),
    }
}

/// The session's half of `(set-option :model-preference …)` (ADR-2140): on a
/// `sat`, finish the model the way the configured preference says --
/// `apply_model_preference` for the single-query front door, applied to the
/// assertion stack this `check-sat` decided.
///
/// Every other verdict passes through untouched. A rung's model satisfies the
/// query's assertions by construction and is re-checked before it replaces the
/// search's (`least_witness_ladder`); the shrink keeps only candidates that
/// replay. So a `get-model` after this answers with a model of exactly the
/// assertions the `check-sat` decided.
fn session_model_preference(
    script: &mut Script,
    index: usize,
    assertions: &[TermId],
    config: &SolverConfig,
    result: CheckResult,
    started: crate::MonotonicInstant,
) -> CheckResult {
    let CheckResult::Sat(mut model) = result else {
        return result;
    };
    // `started` is when THIS query's solve began, so the shrink's budget is
    // what that solve spent.
    let deadline = config.timeout.and_then(|t| started.checked_add(t));
    if axeyum_ir::stop::past_deadline(deadline) {
        return CheckResult::Sat(model);
    }
    match config.model_preference {
        ModelPreference::Any => CheckResult::Sat(model),
        ModelPreference::PreferZero => {
            let symbols = preference_symbols(script, index);
            shrink_model_toward_zero(
                &script.arena,
                assertions,
                &symbols,
                &mut model,
                shrink_deadline(deadline, started.elapsed()),
            );
            CheckResult::Sat(model)
        }
        ModelPreference::LeastUnsigned => {
            let symbols = default_least_witness_symbols(script, index);
            if let Some((bounded, _bound)) = least_witness_ladder(
                script, index, assertions, &symbols, config, deadline, started,
            ) {
                return CheckResult::Sat(bounded);
            }
            let shrinkable = preference_symbols(script, index);
            shrink_model_toward_zero(
                &script.arena,
                assertions,
                &shrinkable,
                &mut model,
                shrink_deadline(deadline, started.elapsed()),
            );
            CheckResult::Sat(model)
        }
    }
}

/// The `check-sat` a model/core/proof query answers about: its verdict, the
/// exact assertion set it decided, and those assertions' `:named` labels.
struct DecidedQuery {
    index: usize,
    result: CheckResult,
    assertions: Vec<TermId>,
    assertion_names: Vec<Option<String>>,
    /// Whether an Alethe proof of `assertions` would be a proof of the *query*.
    ///
    /// It is not, in one narrow shape. ADR-0029 packs strings into bit-vectors
    /// with an encoding bound, so a bit-blast refutation of the packed
    /// assertions can be bound-DEPENDENT — true of the encoding, false of the
    /// string theory. [`StringGate::confirm`] catches that and downgrades such
    /// an `unsat` to `unknown`; the word route may then restore `unsat` on
    /// *source* grounds, which is a correct verdict reached by a different
    /// argument. The final verdict is `Unsat` either way, so the verdict alone
    /// cannot tell the two apart — and emitting the packed refutation in the
    /// second case would hand a consumer a proof of the encoding labelled as a
    /// proof of the query.
    ///
    /// So this records the verdict **as `StringGate::confirm` left it**, before
    /// the word route ran. `solve_smtlib_get_proof` gets the same guarantee by
    /// running the gate itself.
    ///
    /// **Defence in depth, not a measured leak.** Scanned 2026-08-21 over 184
    /// tracked `QF_S`/`QF_SLIA` benchmarks: the flag is `false` on real files
    /// (`cli__regress0__strings__replace-find-base.smt2` is one), and with the
    /// check deleted those same files still answer `unsupported` — the `QF_BV`
    /// Alethe emitter declines the packed shapes, which carry shifts and
    /// division. No instance was found where removing this leaks a proof. It
    /// stays because the emitter's coverage is a moving target and the failure
    /// it would cause is a bound-dependent refutation published as a proof of
    /// the query, which is exactly the class of defect this repository has paid
    /// for before.
    proof_eligible: bool,
}

/// The shared precondition of every model/core/proof query: a `check-sat` must
/// have run, and the assertion stack must not have moved since.
fn last_query<'a>(
    command: &str,
    last: Option<&'a DecidedQuery>,
    dirty: bool,
) -> Result<&'a DecidedQuery, SmtLibResponse> {
    match last {
        None => Err(SmtLibResponse::Error {
            command: command.to_owned(),
            message: format!("`{command}` before any check-sat"),
        }),
        Some(_) if dirty => Err(SmtLibResponse::Error {
            command: command.to_owned(),
            message: format!(
                "the assertion stack or declarations changed since the last check-sat; `{command}` would answer \
                 about a query that was never decided"
            ),
        }),
        Some(query) => Ok(query),
    }
}

fn answer_get_model(
    script: &Script,
    options: &SessionOptions,
    last: Option<&DecidedQuery>,
    dirty: bool,
) -> SmtLibResponse {
    if !options.produce_models {
        return SmtLibResponse::Error {
            command: "get-model".to_owned(),
            message: "model generation is disabled (:produce-models false)".to_owned(),
        };
    }
    let query = match last_query("get-model", last, dirty) {
        Ok(query) => query,
        Err(response) => return response,
    };
    let CheckResult::Sat(model) = &query.result else {
        return SmtLibResponse::Error {
            command: "get-model".to_owned(),
            message: "no model is available (the last check-sat was not sat)".to_owned(),
        };
    };
    // `bind_readable_string_values` only ADDS bindings (it never replaces one),
    // so applying it here cannot change what the model says about a symbol the
    // solver already bound.
    let CheckResult::Sat(model) =
        bind_readable_string_values(script, CheckResult::Sat(model.clone()))
    else {
        unreachable!("bind_readable_string_values preserves Sat");
    };

    let decline = |detail: String| SmtLibResponse::Unsupported {
        command: "get-model".to_owned(),
        detail,
    };
    let mut out = String::from("(\n");
    let (symbols, functions) = script.model_declarations_at(query.index);
    for &symbol in symbols.iter() {
        let (name, sort) = script.arena.symbol(symbol);
        let Some(value) = model
            .get(symbol)
            .or_else(|| well_founded_default(&script.arena, sort))
        else {
            return decline(format!("no value for `{name}` of sort {sort:?}"));
        };
        let value = render_string_value_for(script, symbol, value);
        let is_string = script.declared_strings.iter().any(|&(s, _)| s == symbol);
        let text = match smtlib_value_text(&script.arena, &value, is_string) {
            Ok(text) => text,
            Err(detail) => return decline(format!("`{name}`: {detail}")),
        };
        // A declared `String` is `(_ BitVec …)` in the IR by ADR-0029, so the
        // arena's sort is not the sort the user wrote.
        let sort_text = if is_string {
            "String".to_owned()
        } else {
            match smtlib_sort_text(&script.arena, sort) {
                Ok(text) => text,
                Err(detail) => return decline(format!("`{name}`: {detail}")),
            }
        };
        let _ = writeln!(out, "  (define-fun {name} () {sort_text} {text})");
    }
    let mut used_functions = None;
    for &func in functions.iter() {
        let (name, _, _) = script.arena.function(func);
        let value = match model_function_for_query(
            &script.arena,
            &query.assertions,
            &model,
            func,
            &mut used_functions,
        ) {
            Ok(value) => value,
            Err(detail) => return decline(detail),
        };
        match smtlib_function_text(&script.arena, name, &value) {
            Ok(text) => out.push_str(&text),
            Err(detail) => return decline(format!("`{name}`: {detail}")),
        }
    }
    out.push(')');
    SmtLibResponse::Model(out)
}

// An unused function may have any total interpretation of the right sort.
// A referenced function needs its replayed interpretation.
fn model_function_for_query<'a>(
    arena: &TermArena,
    assertions: &[TermId],
    model: &'a Model,
    func: axeyum_ir::FuncId,
    used_functions: &mut Option<std::collections::BTreeSet<axeyum_ir::FuncId>>,
) -> Result<std::borrow::Cow<'a, FuncValue>, String> {
    if let Some(value) = model.function(func) {
        return Ok(std::borrow::Cow::Borrowed(value));
    }
    let used =
        used_functions.get_or_insert_with(|| functions_in_terms(arena, assertions.iter().copied()));
    let (name, params, result) = arena.function(func);
    if used.contains(&func) {
        return Err(format!(
            "missing interpretation for referenced function `{name}`"
        ));
    }
    crate::abv::default_func_value(arena, params, result)
        .map(std::borrow::Cow::Owned)
        .ok_or_else(|| format!("no default interpretation for function `{name}`"))
}

fn functions_in_terms(
    arena: &TermArena,
    terms: impl IntoIterator<Item = TermId>,
) -> std::collections::BTreeSet<axeyum_ir::FuncId> {
    let mut functions = std::collections::BTreeSet::new();
    let mut seen = std::collections::HashSet::new();
    let mut stack: Vec<_> = terms.into_iter().collect();
    while let Some(term) = stack.pop() {
        if seen.insert(term)
            && let TermNode::App { op, args } = arena.node(term)
        {
            if let Op::Apply(id) = op {
                functions.insert(*id);
            }
            stack.extend(args.iter().copied());
        }
    }
    functions
}

fn assignment_for_value_query(
    script: &Script,
    visible_functions: &[axeyum_ir::FuncId],
    assertions: &[TermId],
    model: &Model,
    terms: impl IntoIterator<Item = TermId>,
) -> Result<axeyum_ir::Assignment, String> {
    let mut assignment = model.to_assignment();
    if visible_functions.is_empty() {
        return Ok(assignment);
    }
    let arena = &script.arena;
    let mut used_functions = None;
    let requested_functions = functions_in_terms(arena, terms);
    if requested_functions.is_empty() {
        return Ok(assignment);
    }
    for &func in visible_functions {
        if requested_functions.contains(&func) && model.function(func).is_none() {
            let value =
                model_function_for_query(arena, assertions, model, func, &mut used_functions)?;
            assignment.set_function(func, value.into_owned());
        }
    }
    Ok(assignment)
}

fn answer_get_value(
    script: &Script,
    options: &SessionOptions,
    last: Option<&DecidedQuery>,
    dirty: bool,
    requested: &[(String, TermId)],
) -> SmtLibResponse {
    if !options.produce_models {
        return SmtLibResponse::Error {
            command: "get-value".to_owned(),
            message: "model generation is disabled (:produce-models false)".to_owned(),
        };
    }
    let query = match last_query("get-value", last, dirty) {
        Ok(query) => query,
        Err(response) => return response,
    };
    let CheckResult::Sat(model) = &query.result else {
        return SmtLibResponse::Error {
            command: "get-value".to_owned(),
            message: "no model is available (the last check-sat was not sat)".to_owned(),
        };
    };
    let CheckResult::Sat(model) =
        bind_readable_string_values(script, CheckResult::Sat(model.clone()))
    else {
        unreachable!("bind_readable_string_values preserves Sat");
    };
    let decline = |detail: String| SmtLibResponse::Unsupported {
        command: "get-value".to_owned(),
        detail,
    };
    let assignment = match assignment_for_value_query(
        script,
        script.model_declarations_at(query.index).1.as_ref(),
        &query.assertions,
        &model,
        requested.iter().map(|(_, term)| *term),
    ) {
        Ok(assignment) => assignment,
        Err(detail) => return decline(detail),
    };
    let mut values = Vec::with_capacity(requested.len());
    for (text, term) in requested {
        let Ok(value) = axeyum_ir::eval(&script.arena, *term, &assignment) else {
            return decline(format!("`{text}` does not evaluate under the model"));
        };
        let is_string = is_declared_string_term(script, *term);
        let value = render_string_value(script, *term, value);
        // ADR-0029 packs a declared `String` into a bit-vector, and
        // `render_string_value` unpacks only a term that IS a declared `String`
        // symbol. So in a string script any OTHER bit-vector-valued term may be
        // a packed string, which we would print as `#b…`: a value that looks
        // like a bit-vector and is not one. Decline instead of guessing — a
        // wrong-looking model is worse than a refused one.
        if !is_string
            && script.uses_bounded_strings
            && matches!(value, Value::Bv { .. } | Value::WideBv(_))
        {
            return decline(format!(
                "`{text}` evaluates to a bit-vector in a script using the bounded string \
                 encoding, where it cannot be told apart from a packed string"
            ));
        }
        match smtlib_value_text(&script.arena, &value, is_string) {
            Ok(rendered) => values.push((text.clone(), rendered)),
            Err(detail) => return decline(format!("`{text}`: {detail}")),
        }
    }
    SmtLibResponse::Values(values)
}

/// Whether `term` is one of the script's declared `String` symbols — the only
/// terms [`render_string_value`] unpacks, and therefore the only ones whose
/// `Value::Seq` is known to be a string rather than a generic sequence.
fn is_declared_string_term(script: &Script, term: TermId) -> bool {
    let TermNode::Symbol(symbol) = script.arena.node(term) else {
        return false;
    };
    script.declared_strings.iter().any(|&(s, _)| s == *symbol)
}

/// Renders `value` in SMT-LIB syntax, or says why it has no spelling here.
///
/// `as_string` marks a value the caller knows to be a declared `String`
/// (ADR-0029): its runtime form is a `Value::Seq` of code points, which is
/// **indistinguishable** from a genuine `(Seq …)` value, and rendering the
/// wrong one of those two as `"…"` would be a wrong model rather than an
/// unreadable one. So the decision is the caller's and never inferred here.
///
/// Every `Err` is a refusal the caller turns into `unsupported`. That is the
/// contract: this function never invents a placeholder.
fn smtlib_value_text(arena: &TermArena, value: &Value, as_string: bool) -> Result<String, String> {
    match value {
        Value::Seq(elements) if as_string => smtlib_string_literal(elements),
        other if as_string => Err(format!(
            "a declared `String` whose model value did not decode as a string: {other:?}"
        )),
        Value::Bool(b) => Ok(b.to_string()),
        Value::Int(n) => Ok(smtlib_int_text(*n)),
        Value::WideInt(n) => Ok(if n.is_negative() {
            format!("(- {})", n.neg())
        } else {
            n.to_string()
        }),
        Value::Real(r) => {
            let (num, den) = (r.numerator(), r.denominator());
            if den == 1 {
                Ok(smtlib_decimal_text(num))
            } else {
                Ok(format!(
                    "(/ {} {})",
                    smtlib_decimal_text(num),
                    smtlib_decimal_text(den)
                ))
            }
        }
        Value::Seq(_) => Err("a sequence value has no SMT-LIB spelling here".to_owned()),
        Value::Bv { width, value } => {
            let mut text = String::from("#b");
            for i in (0..*width).rev() {
                text.push(if (value >> i) & 1 == 1 { '1' } else { '0' });
            }
            Ok(text)
        }
        Value::WideBv(w) => {
            let mut text = String::from("#b");
            for i in (0..w.width()).rev() {
                text.push(if w.bit(i) { '1' } else { '0' });
            }
            Ok(text)
        }
        // `(store … ((as const (Array I E)) default) …)`, the spelling Z3 4.13.3
        // prints. Refusing arrays cost more than every other refusal combined —
        // 58 of 66 declined `(get-model)`s in a 400-file census, 2026-08-21.
        Value::Array(array) => {
            let sort = smtlib_sort_text(
                arena,
                Sort::Array {
                    index: ArraySortKey::BitVec(array.index_width()),
                    element: ArraySortKey::BitVec(array.element_width()),
                },
            )?;
            let bv = |width, value| Value::Bv { width, value };
            let default = smtlib_value_text(
                arena,
                &bv(array.element_width(), array.default_element()),
                false,
            )?;
            let mut text = format!("((as const {sort}) {default})");
            // `ArrayValue::entries` walks a `BTreeMap`, so the store order is
            // index order and the text is deterministic — an API promise.
            for (index_value, element_value) in array.entries() {
                let i = smtlib_value_text(arena, &bv(array.index_width(), index_value), false)?;
                let e = smtlib_value_text(arena, &bv(array.element_width(), element_value), false)?;
                text = format!("(store {text} {i} {e})");
            }
            Ok(text)
        }
        Value::GenericArray(array) => {
            let sort = smtlib_sort_text(
                arena,
                Sort::Array {
                    index: array.index_sort(),
                    element: array.element_sort(),
                },
            )?;
            let default = smtlib_value_text(arena, array.default_value(), false)?;
            let mut text = format!("((as const {sort}) {default})");
            // Insertion order here (`Value` is not `Ord`), which the array value
            // itself keeps deterministic.
            for (index_value, element_value) in array.entries() {
                let i = smtlib_value_text(arena, index_value, false)?;
                let e = smtlib_value_text(arena, element_value, false)?;
                text = format!("(store {text} {i} {e})");
            }
            Ok(text)
        }
        Value::Datatype { .. } => Err("a datatype value has no SMT-LIB spelling here \
                                       (constructor names are not reachable from the id)"
            .to_owned()),
        Value::Uninterpreted { .. } => Err("an uninterpreted-sort value has no portable \
                                            SMT-LIB spelling (the carrier token is a model \
                                            artifact, not a term)"
            .to_owned()),
        // `(root-obj p k)` -- "the k-th smallest real root of p" -- which is the
        // only EXACT way to name an irrational value in an SMT-LIB model
        // (ADR-2134). It is z3's spelling, produced by `display_root_smt2` at
        // `references/z3/src/math/polynomial/algebraic_numbers.cpp:3216-3224`
        // over the polynomial printer at
        // `references/z3/src/math/polynomial/upolynomial.cpp:1195-1236`; the
        // rendering below follows that printer term for term, including the
        // `(- n)` spelling of a negative coefficient (SMT-LIB has no negative
        // numeral) and the descending-degree `(+ ...)` order.
        //
        // The alternative is a rounded rational, and that is not a weaker
        // answer but a WRONG one: the rounded point does not satisfy the query
        // it is offered as a model of. So when the root object cannot be formed
        // exactly this REFUSES, exactly as it did before this arm existed.
        Value::RealAlgebraic(a) => match a.root_object() {
            Some((poly, index)) => Ok(format!(
                "(root-obj {} {index})",
                smtlib_root_poly_text(&poly)
            )),
            None => Err("an algebraic real whose root object could not be formed \
                         exactly (degree guard, or a Sturm chain that did not close); \
                         refusing rather than rounding it to a rational"
                .to_owned()),
        },
    }
}

/// Render a root object's defining polynomial as an SMT-LIB s-expression over
/// the variable `x`, following z3's `display_smt2`
/// (`references/z3/src/math/polynomial/upolynomial.cpp:1195-1236`) term for
/// term so the text is the one an SMT-LIB reader already accepts:
///
/// * a negative coefficient is `(- n)` (there is no negative numeral);
/// * `x^1` is bare `x`, higher powers are `(^ x k)`;
/// * a unit coefficient drops the `(* 1 ...)`;
/// * a single nonzero term is printed alone, otherwise `(+ ...)` in DESCENDING
///   degree.
///
/// The coefficients arrive LSB-first from
/// [`axeyum_ir::RealAlgebraic::root_object`], already squarefree, primitive and
/// positive-leading, so two equal values render identically -- determinism is a
/// public API promise and a model line is output.
fn smtlib_root_poly_text(coeffs: &[axeyum_arith::big::BigInt]) -> String {
    use axeyum_arith::big::{BigInt, Zero};

    let numeral = |n: &BigInt| -> String {
        if *n < BigInt::from(0) {
            format!("(- {})", -n.clone())
        } else {
            n.to_string()
        }
    };
    let power = |k: usize| -> String {
        if k == 1 {
            "x".to_owned()
        } else {
            format!("(^ x {k})")
        }
    };
    let monomial = |n: &BigInt, k: usize| -> String {
        if k == 0 {
            numeral(n)
        } else if *n == BigInt::from(1) {
            power(k)
        } else {
            format!("(* {} {})", numeral(n), power(k))
        }
    };

    let nonzero: Vec<usize> = (0..coeffs.len())
        .filter(|&i| !coeffs[i].is_zero())
        .collect();
    match nonzero.len() {
        0 => "0".to_owned(),
        1 => monomial(&coeffs[nonzero[0]], nonzero[0]),
        _ => {
            let mut text = String::from("(+");
            for &i in nonzero.iter().rev() {
                text.push(' ');
                text.push_str(&monomial(&coeffs[i], i));
            }
            text.push(')');
            text
        }
    }
}

/// SMT-LIB renders a negative integer as `(- n)`; there is no negative numeral.
fn smtlib_int_text(n: i128) -> String {
    if n < 0 {
        format!("(- {})", n.unsigned_abs())
    } else {
        n.to_string()
    }
}

/// SMT-LIB `Real` literals are decimals: `1.0`, `(- 3.0)`.
fn smtlib_decimal_text(n: i128) -> String {
    if n < 0 {
        format!("(- {}.0)", n.unsigned_abs())
    } else {
        format!("{n}.0")
    }
}

/// An SMT-LIB 2.6 string literal from a sequence of code-point values.
///
/// §3.1: the literal body holds printable ASCII directly, `""` escapes a double
/// quote, and everything else is `\u{...}`. A non-`Bv` element or a code point
/// outside the SMT-LIB Unicode range is a refusal, not a substitution.
fn smtlib_string_literal(elements: &[Value]) -> Result<String, String> {
    let mut text = String::from("\"");
    for element in elements {
        let Value::Bv { value, .. } = element else {
            return Err("a string value with a non-scalar element".to_owned());
        };
        let code = u32::try_from(*value)
            .map_err(|_| "a string element outside the Unicode range".to_owned())?;
        if code > 0x0002_FFFF {
            return Err(format!(
                "a string element outside the SMT-LIB range: {code}"
            ));
        }
        match code {
            0x22 => text.push_str("\"\""),
            0x20..=0x7E => text.push(char::from_u32(code).unwrap_or('?')),
            _ => {
                let _ = write!(text, "\\u{{{code:x}}}");
            }
        }
    }
    text.push('"');
    Ok(text)
}

/// A sort's SMT-LIB spelling, refusing the two that [`axeyum_smtlib::sort_text`]
/// renders as non-re-parseable placeholders.
fn smtlib_sort_text(arena: &TermArena, sort: Sort) -> Result<String, String> {
    match sort {
        Sort::Datatype(_) => Err("a datatype sort renders as an internal id here".to_owned()),
        Sort::Seq(_) => Err("a sequence sort has no SMT-LIB spelling here".to_owned()),
        other => Ok(axeyum_smtlib::sort_text(arena, other)),
    }
}

/// One `(define-fun f ((x!0 S) …) R body)` line for an uninterpreted function's
/// finite interpretation, as a nested `ite` over its explicit entries with the
/// default in the tail.
fn smtlib_function_text(
    arena: &TermArena,
    name: &str,
    value: &FuncValue,
) -> Result<String, String> {
    let params = value.params();
    let result = value.result();
    let mut header = format!("  (define-fun {name} (");
    for (i, &sort) in params.iter().enumerate() {
        if i > 0 {
            header.push(' ');
        }
        let _ = write!(header, "(x!{i} {})", smtlib_sort_text(arena, sort)?);
    }
    let _ = write!(header, ") {} ", smtlib_sort_text(arena, result)?);

    // Entries come out in the storage's deterministic order (a `BTreeMap` key
    // order for scalars, insertion order for full values), which is what the
    // determinism promise requires of any model text.
    let mut arms: Vec<(Vec<String>, String)> = Vec::new();
    let default = if value.uses_value_storage() {
        for (args, out) in value.value_entries() {
            let mut rendered = Vec::with_capacity(args.len());
            for arg in args {
                rendered.push(smtlib_value_text(arena, arg, false)?);
            }
            arms.push((rendered, smtlib_value_text(arena, out, false)?));
        }
        smtlib_value_text(arena, &value.default_value(), false)?
    } else {
        for (args, _coded_out) in value.entries() {
            let mut rendered = Vec::with_capacity(args.len());
            for (&code, &sort) in args.iter().zip(params) {
                rendered.push(smtlib_value_text(
                    arena,
                    &Value::from_scalar_code(sort, code),
                    false,
                )?);
            }
            arms.push((
                rendered,
                smtlib_value_text(
                    arena,
                    &Value::from_scalar_code(result, value.apply(args)),
                    false,
                )?,
            ));
        }
        smtlib_value_text(
            arena,
            &Value::from_scalar_code(result, value.default_result()),
            false,
        )?
    };

    let mut body = default;
    for (args, out) in arms.into_iter().rev() {
        let guard = if args.len() == 1 {
            format!("(= x!0 {})", args[0])
        } else {
            let conjuncts: Vec<String> = args
                .iter()
                .enumerate()
                .map(|(i, a)| format!("(= x!{i} {a})"))
                .collect();
            format!("(and {})", conjuncts.join(" "))
        };
        body = format!("(ite {guard} {out} {body})");
    }
    Ok(format!("{header}{body})\n"))
}

fn answer_get_unsat_core(
    script: &mut Script,
    gate: &StringGate,
    options: &SessionOptions,
    config: &SolverConfig,
    last: Option<&DecidedQuery>,
    dirty: bool,
) -> Result<SmtLibResponse, SolverError> {
    if !options.produce_unsat_cores {
        return Ok(SmtLibResponse::Error {
            command: "get-unsat-core".to_owned(),
            message: "unsat core construction is not enabled (:produce-unsat-cores true)"
                .to_owned(),
        });
    }
    let query = match last_query("get-unsat-core", last, dirty) {
        Ok(query) => query,
        Err(response) => return Ok(response),
    };
    if !matches!(query.result, CheckResult::Unsat) {
        return Ok(SmtLibResponse::Error {
            command: "get-unsat-core".to_owned(),
            message: "no unsat core is available (the last check-sat was not unsat)".to_owned(),
        });
    }
    let (assertions, assertion_names) = (&query.assertions, &query.assertion_names);
    let Some(core) = smtlib_core(&mut script.arena, assertions, gate, config)? else {
        return Ok(SmtLibResponse::Unsupported {
            command: "get-unsat-core".to_owned(),
            detail: "the refutation route does not expose a core for this query".to_owned(),
        });
    };
    // Unnamed assertions and one-shot assumptions remain part of the
    // context. Only source labels belong in a session's core response.
    let labels = core
        .into_iter()
        .filter_map(|i| assertion_names[i].clone())
        .collect();
    Ok(SmtLibResponse::UnsatCore(labels))
}

fn nonempty_assumptions(command: &ScriptCommand) -> bool {
    matches!(command, ScriptCommand::CheckSatAssuming(terms) if !terms.is_empty())
}

fn answer_get_proof(
    script: &Script,
    options: &SessionOptions,
    last: Option<&DecidedQuery>,
    dirty: bool,
    timeout: Option<Duration>,
) -> SmtLibResponse {
    if !options.produce_proofs {
        return SmtLibResponse::Error {
            command: "get-proof".to_owned(),
            message: "proof production is not enabled (:produce-proofs true)".to_owned(),
        };
    }
    let query = match last_query("get-proof", last, dirty) {
        Ok(query) => query,
        Err(response) => return response,
    };
    if !matches!(query.result, CheckResult::Unsat) {
        return SmtLibResponse::Error {
            command: "get-proof".to_owned(),
            message: "no proof is available (the last check-sat was not unsat)".to_owned(),
        };
    }
    if nonempty_assumptions(&script.commands[query.index]) {
        return SmtLibResponse::Error {
            command: "get-proof".to_owned(),
            message: "get-proof requires a check without assumptions".to_owned(),
        };
    }
    if !query.proof_eligible {
        return SmtLibResponse::Unsupported {
            command: "get-proof".to_owned(),
            detail: "this `unsat` was reached by a source-level string route; a refutation of \
                     the bounded encoding would not be a proof of the query"
                .to_owned(),
        };
    }
    let arena = &script.arena;
    let assertions = &query.assertions;
    let deadline = timeout.and_then(|budget| Instant::now().checked_add(budget));
    match alethe_proof_for(arena, assertions, deadline) {
        Some(proof) => SmtLibResponse::Proof(proof),
        None => SmtLibResponse::Unsupported {
            command: "get-proof".to_owned(),
            detail: if deadline.is_some_and(|end| Instant::now() >= end) {
                "proof export exhausted its timeout".to_owned()
            } else {
                "this `unsat` is outside every Alethe fragment with an emitter".to_owned()
            },
        },
    }
}

/// Tries the same checked Alethe fragments for standalone and session export.
fn alethe_proof_for(
    arena: &TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
) -> Option<String> {
    let budget_expired = || deadline.is_some_and(|end| Instant::now() >= end);
    if budget_expired() {
        return None;
    }
    // QF_BV: the bitblast→CNF→resolution driver (re-checked by check_alethe).
    if let Some(proof) = crate::qfbv_alethe::prove_within(arena, assertions, deadline)
        && !budget_expired()
        && matches!(check_alethe(&proof), Ok(true))
    {
        return Some(write_alethe(&proof));
    }
    if budget_expired() {
        return None;
    }
    // QF_UF (EUF) and QF_ABV: the array emitter handles a read-over-write-same
    // disequality and otherwise falls back to the EUF congruence/transitivity
    // emitter (which also proves array extensionality, `select`/`store` as UF). All
    // re-checked by check_alethe. NOTE: a pure-EUF proof is Carcara-valid, but the
    // `read_over_write_same` step (array path) is checkable only *internally*
    // (Carcara has no array rules — see the array-proof design note).
    if let Some(proof) = crate::prove_qf_abv_unsat_alethe(arena, assertions)
        && !budget_expired()
        && matches!(check_alethe(&proof), Ok(true))
    {
        return Some(write_alethe(&proof));
    }
    if budget_expired() {
        return None;
    }
    // QF_LRA: a Farkas la_generic refutation (re-checked by check_alethe_lra, which
    // owns the arithmetic la_generic decision the plain check_alethe lacks).
    if let Some(proof) = crate::prove_lra_unsat_alethe(arena, assertions)
        && !budget_expired()
        && matches!(crate::check_alethe_lra(&proof), Ok(true))
    {
        return Some(write_alethe(&proof));
    }
    if budget_expired() {
        return None;
    }
    // QF_LIA: an integer `lia_generic` refutation, re-checked by check_alethe_lra
    // (which honors integrality). NOTE: unlike the other three fragments, this proof
    // is checkable only *internally* — Carcara has no `lia_generic` rule, so it
    // treats the step as a hole. Tried last so a problem also expressible over the
    // reals takes the Carcara-valid LRA route first.
    if let Some(proof) = crate::prove_lia_unsat_alethe(arena, assertions)
        && !budget_expired()
        && matches!(crate::check_alethe_lra(&proof), Ok(true))
    {
        return Some(write_alethe(&proof));
    }
    None
}

#[cfg(test)]
mod solve_smtlib_with_model_tests {
    use super::{SmtLibSolved, solve_smtlib_with_model};
    use crate::backend::{CheckResult, SolverConfig};
    use crate::check_model;
    use std::path::PathBuf;
    use std::time::Duration;

    #[test]
    fn model_completion_rejects_missing_referenced_function() {
        use super::{Model, Sort, TermArena, model_function_for_query};
        let mut arena = TermArena::new();
        let func = arena.declare_fun("f", &[Sort::Bool], Sort::Bool).unwrap();
        let arg = arena.bool_const(true);
        let call = arena.apply(func, &[arg]).unwrap();
        let model = Model::new();
        assert!(model_function_for_query(&arena, &[call], &model, func, &mut None).is_err());
    }

    #[test]
    fn session_finishing_keeps_the_witness_after_timeout_or_stop() {
        use crate::ModelPreference;
        use axeyum_ir::stop::{StopScope, StopToken};
        let mut solved = solve_smtlib_with_model(
            "(set-logic QF_BV)(declare-const x (_ BitVec 8))(assert (bvule x #xff))(check-sat)",
            &SolverConfig::new(),
        )
        .unwrap();
        let x = solved.script.arena.find_symbol("x").unwrap();
        let mut model = solved.model.take().unwrap();
        let original = axeyum_ir::Value::Bv {
            width: 8,
            value: 127,
        };
        model.set(x, original.clone());
        for preference in [ModelPreference::PreferZero, ModelPreference::LeastUnsigned] {
            let config = SolverConfig::new()
                .with_timeout(Duration::from_secs(1))
                .with_model_preference(preference);
            for cancelled in [false, true] {
                let token = StopToken::new();
                let _scope = StopScope::install(&token);
                let mut started = crate::MonotonicInstant::now();
                if cancelled {
                    token.request();
                } else {
                    started -= Duration::from_secs(2);
                }
                let before = solved.script.arena.len();
                let CheckResult::Sat(after) = super::session_model_preference(
                    &mut solved.script,
                    0,
                    &solved.assertions,
                    &config,
                    CheckResult::Sat(model.clone()),
                    started,
                ) else {
                    panic!("lost SAT")
                };
                assert_eq!(after.get(x), Some(original.clone()));
                assert_eq!(solved.script.arena.len(), before);
            }
        }
    }

    #[test]
    fn macro_global_is_independent_of_call_site_on_both_doors() {
        use super::{SmtLibResponse, solve_smtlib_session};
        let config = SolverConfig::new();
        for (constraint, shadow, expected_sat) in [("a", false, true), ("(not a)", true, false)] {
            // f(true) is the global a. A replay over a captured term can
            // succeed even when the original conjunction is contradictory.
            let input = format!(
                "(set-logic QF_UF)(declare-const a Bool)
                 (define-fun f ((z Bool)) Bool (and z a))
                 (assert {constraint})(assert (let ((a {shadow})) (f true)))(check-sat)"
            );
            let solved = solve_smtlib_with_model(&input, &config).unwrap();
            let session = solve_smtlib_session(&input, &config).unwrap();
            let [SmtLibResponse::CheckSat(answer)] = session.as_slice() else {
                panic!("expected a single check");
            };
            for result in [&solved.outcome.result, answer] {
                assert!(matches!(
                    (result, expected_sat),
                    (CheckResult::Sat(_), true) | (CheckResult::Unsat, false)
                ));
            }
            if expected_sat {
                let model = solved.model.unwrap();
                let global = solved.script.arena.find_symbol("a").unwrap();
                assert_eq!(model.get(global), Some(axeyum_ir::Value::Bool(true)));
                assert!(check_model(&solved.script.arena, &solved.assertions, &model).unwrap());
            }
        }
    }

    /// Whether `term`'s DAG contains a `forall`/`exists` node.
    fn contains_quantifier(arena: &axeyum_ir::TermArena, term: axeyum_ir::TermId) -> bool {
        let mut stack = vec![term];
        let mut seen = std::collections::HashSet::new();
        while let Some(current) = stack.pop() {
            if !seen.insert(current) {
                continue;
            }
            if let axeyum_ir::TermNode::App { op, args } = arena.node(current) {
                if matches!(op, axeyum_ir::Op::Forall(_) | axeyum_ir::Op::Exists(_)) {
                    return true;
                }
                stack.extend(args.iter().copied());
            }
        }
        false
    }

    #[test]
    fn packed_model_replays_deep_original_string_assertions() {
        let source = format!(
            "(set-logic QF_SLIA)(declare-const x String)(assert {}(= (str.len x) 1){})(check-sat)",
            "(not ".repeat(320),
            ")".repeat(320)
        );
        let script = axeyum_smtlib::parse_session_with_string_bound_within(&source, 12, None).unwrap();
        let (symbol, maximum) = script.declared_strings[0];
        let width = 8 * maximum + super::len_width(maximum);
        let word = super::seq_value(&[u32::from(b'a')]);
        let axeyum_ir::Value::Seq(elements) = word else {
            unreachable!("source string uses a sequence value");
        };
        let packed = super::pack_source_string(width, &elements).unwrap();
        let mut model = crate::Model::new();
        model.set(symbol, axeyum_ir::Value::Bv { width, value: packed });
        let mut solved = super::SmtLibSolved {
            outcome: super::SmtLibOutcome {
                result: crate::CheckResult::Sat(model.clone()),
                logic: None,
                expected_status: None,
            },
            script,
            assertions: Vec::new(),
            model: Some(model),
        };
        assert_eq!(solved.replay_source_packed(), Some(true));
        let model = solved.model.as_mut().unwrap();
        model.set(symbol, axeyum_ir::Value::Bv { width, value: 0 });
        assert_eq!(solved.replay_source_packed(), Some(false));
        solved.model.as_mut().unwrap().set(symbol, axeyum_ir::Value::Bv {
            width: 8 * (maximum - 1) + super::len_width(maximum - 1),
            value: 0,
        });
        assert_eq!(solved.replay_source_packed(), None);
        solved.model = Some(crate::Model::new());
        assert_eq!(solved.replay_source_packed(), None);
    }

    #[test]
    fn integer_witness_replays_only_at_the_original_polarity() {
        use axeyum_ir::Value;
        for lazy in [false, true] {
            for formula in [
                "(not (forall ((n Int)) (>= n 0)))",
                "(exists ((n Int)) (< n 0))",
            ] {
                let text = format!("(set-logic LIA)(assert {formula})(check-sat)");
                let cfg = SolverConfig::new().with_lazy_bv(lazy);
                let solved = solve_smtlib_with_model(&text, &cfg).unwrap();
                let arena = &solved.script.arena;
                let assertions = &solved.assertions;
                let (binder, _, _) =
                    crate::quant_sat_cert::int_witness_body(arena, assertions[0]).unwrap();
                let mut model = solved.model.unwrap();
                assert!(matches!(model.get(binder), Some(Value::Int(n)) if n < 0));
                assert!(check_model(arena, assertions, &model).unwrap());
                assert!(!check_model(arena, assertions, &crate::Model::new()).unwrap());
                for wrong in [Value::Int(0), Value::Bool(false)] {
                    model.set(binder, wrong);
                    assert!(!check_model(arena, assertions, &model).unwrap());
                }
            }
        }
    }

    #[test]
    fn certified_existential_retains_its_replay_state() {
        let text = "(set-logic UF)
            (declare-sort S 0)
            (declare-const c S)
            (declare-fun f (S) S)
            (declare-fun p (S) Bool)
            (assert (exists ((x S)) (p (f x))))
            (assert (p c))
            (check-sat)";
        let solved = solve_smtlib_with_model(text, &SolverConfig::new()).unwrap();
        assert_eq!(solved.assertions.len(), 2);
        let model = solved.model.unwrap();
        assert!(check_model(&solved.script.arena, &solved.assertions, &model).unwrap());
    }

    #[test]
    fn shared_symbol_can_be_both_bound_and_free() {
        let mut arena = axeyum_ir::TermArena::new();
        let id = arena.declare("b", axeyum_ir::Sort::Bool).unwrap();
        let b = arena.var(id);
        let quantified = arena.exists(id, b).unwrap();
        assert!(!super::occurs_free(&arena, quantified, id));
        let both = arena.and(b, quantified).unwrap();
        assert!(super::occurs_free(&arena, both, id));
    }

    /// Every committed `corpus/regression/**.smt2`, in a deterministic order.
    fn regression_files() -> Vec<PathBuf> {
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../corpus/regression")
            .canonicalize()
            .expect("corpus/regression must exist");
        let mut files = Vec::new();
        let mut stack = vec![root];
        while let Some(dir) = stack.pop() {
            let mut entries: Vec<_> = std::fs::read_dir(&dir)
                .expect("readable corpus directory")
                .map(|entry| entry.expect("readable corpus entry").path())
                .collect();
            entries.sort();
            for path in entries {
                if path.is_dir() {
                    stack.push(path);
                } else if path.extension().is_some_and(|ext| ext == "smt2") {
                    files.push(path);
                }
            }
        }
        files.sort();
        files
    }

    /// The replay state from `solve_smtlib_with_model` genuinely re-checks its
    /// deciding run's `sat` over the regression corpus.
    ///
    /// `solve_smtlib` is a direct source-level projection of this entry point;
    /// calling both sequentially under independent wall-clock deadlines does
    /// not test that fact. It instead creates a load race in which one run may
    /// decide just before its deadline and the other may correctly return
    /// `unknown`. A `sat` whose retained model does not satisfy the assertions
    /// from the *same* deciding run is the soundness signal tested here.
    #[test]
    fn solve_smtlib_with_model_replays_over_the_regression_corpus() {
        let config = SolverConfig::new().with_timeout(Duration::from_secs(1));
        let files = regression_files();
        assert!(
            files.len() >= 100,
            "expected the committed regression corpus, found {} files",
            files.len()
        );
        let mut compared = 0usize;
        let mut replayed = 0usize;
        for path in &files {
            let Ok(input) = std::fs::read_to_string(path) else {
                continue;
            };
            let solved = solve_smtlib_with_model(&input, &config);
            match solved {
                Ok(solved) => {
                    compared += 1;
                    replayed += usize::from(assert_replays(&solved, path));
                }
                Err(_) => compared += 1,
            }
        }
        // Printed, not just asserted: this is the evidence that the entry point
        // removed the binding's second solve, and the share matters -- the
        // binding still re-lifts for the `sat` files with no flat model.
        eprintln!(
            "solve_smtlib_with_model: compared={compared} files, {replayed} `sat` verdicts \
             replayed from the deciding run"
        );
        assert!(compared >= 100, "compared only {compared} files");
        assert!(
            replayed > 0,
            "no `sat` in the corpus carried a replayable model; the entry point's \
             whole purpose is unexercised"
        );
    }

    /// Asserts that a carried model satisfies the assertions it was decided
    /// over; returns whether there was one to check.
    fn assert_replays(solved: &SmtLibSolved, path: &std::path::Path) -> bool {
        let Some(model) = solved.model.as_ref() else {
            // The discriminator the binding relies on: a `sat` with no model is
            // exactly a verdict from a route that built no flat view, and such a
            // run must not hand back an assertion stack it did not decide over.
            assert!(
                !matches!(solved.outcome.result, CheckResult::Sat(_))
                    || solved.assertions.is_empty(),
                "{} is `sat` with assertions but no model",
                path.display()
            );
            return false;
        };
        assert!(
            matches!(solved.outcome.result, CheckResult::Sat(_)),
            "{} carries a model for a non-`sat` verdict",
            path.display()
        );
        // Include certified UF and single integer witnesses. Keep other routes
        // outside this sweep until their replay contracts are established.
        if solved.assertions.iter().any(|&term| {
            contains_quantifier(&solved.script.arena, term)
                && model.quantified_uf_model_sat_certificate(term).is_none()
                && !(solved.assertions.len() == 1
                    && crate::quant_sat_cert::int_witness_body(&solved.script.arena, term)
                        .is_some())
        }) {
            return false;
        }
        match check_model(&solved.script.arena, &solved.assertions, model) {
            Ok(true) => true,
            Ok(false) => panic!(
                "the front door's own model does NOT satisfy the assertions it \
                 decided for {}",
                path.display()
            ),
            Err(error) => panic!("{} failed model replay: {error}", path.display()),
        }
    }
}

#[cfg(test)]
mod pack_source_string_tests {
    use super::{len_width, pack_source_string};
    use axeyum_ir::{Sort, Value};
    use axeyum_smtlib::{decode_packed_string, packed_string_max_len};

    /// The packed width of a declared `String` (`STRING_MAX_LEN = 12`). Its
    /// identity as a layout is asserted below rather than assumed, so a change
    /// to the parser's arithmetic fails this module loudly instead of silently
    /// retargeting every test at a width that no longer exists.
    const DECLARED_WIDTH: u32 = 100;

    fn seq(code_points: &[u32]) -> Vec<Value> {
        code_points
            .iter()
            .map(|&c| Value::Bv {
                width: Sort::STRING_ELEM_WIDTH,
                value: u128::from(c),
            })
            .collect()
    }

    /// **The positive control for every decline below.** Without it, a
    /// `pack_source_string` that returned `None` unconditionally would pass the
    /// whole module — the vacuous-negative failure mode.
    #[test]
    fn an_ordinary_ascii_witness_packs_and_round_trips() {
        let bits = pack_source_string(DECLARED_WIDTH, &seq(&[u32::from(b'a'), u32::from(b'b')]))
            .expect("two ASCII bytes fit a declared String");
        assert_eq!(
            decode_packed_string(DECLARED_WIDTH, bits).as_deref(),
            Some(b"ab".as_slice()),
            "the packing must decode back to the same bytes through the PUBLIC decoder"
        );
    }

    /// The width really is the declared-`String` layout, so the constant above
    /// is not quietly naming something else.
    #[test]
    fn the_declared_width_is_a_packed_string_layout_with_a_cap_of_twelve() {
        assert_eq!(packed_string_max_len(DECLARED_WIDTH), Some(12));
    }

    /// A witness longer than the cap DECLINES. Truncating to `max_len` would be
    /// the tempting bug: a shorter string is a different string, and it would
    /// replay as a model of a query that demanded the long one.
    #[test]
    fn a_witness_past_the_cap_declines_and_is_not_truncated() {
        let thirteen = seq(&[u32::from(b'x'); 13]);
        assert_eq!(pack_source_string(DECLARED_WIDTH, &thirteen), None);
    }

    /// The cap guard is load-bearing in a SECOND way the test above cannot
    /// show, and the mutation table is what surfaced it: at 13 bytes the
    /// round-trip guard would decline anyway (the decoder rejects a length
    /// field above `max_len`), so deleting the cap check survives that test.
    /// Far past the cap it is the only thing between here and a shift of 8·39
    /// bits on a `u128` — a panic in debug. This pins it.
    #[test]
    fn a_witness_far_past_the_cap_declines_without_overflowing_the_shift() {
        let forty = seq(&[u32::from(b'x'); 40]);
        assert_eq!(pack_source_string(DECLARED_WIDTH, &forty), None);
    }

    /// **The boundary control.** Exactly at the cap must still pack, so the
    /// decline above is the cap and not an off-by-one that rejects everything
    /// long-ish.
    #[test]
    fn a_witness_exactly_at_the_cap_packs() {
        let twelve = seq(&[u32::from(b'x'); 12]);
        let bits = pack_source_string(DECLARED_WIDTH, &twelve).expect("twelve bytes is the cap");
        assert_eq!(
            decode_packed_string(DECLARED_WIDTH, bits).as_deref(),
            Some([b'x'; 12].as_slice())
        );
    }

    /// A code point wider than a byte has NO packing — the layout stores bytes.
    /// Masking it to `0xff` would silently replay a different string, which is
    /// the same class of defect as truncating a long witness.
    #[test]
    fn a_code_point_above_a_byte_declines_rather_than_masking() {
        assert_eq!(pack_source_string(DECLARED_WIDTH, &seq(&[0x100])), None);
        // A code point inside the SMT-LIB range but far outside a byte.
        assert_eq!(pack_source_string(DECLARED_WIDTH, &seq(&[0x2_FFFF])), None);
    }

    /// **The boundary control for the test above**: `0xff` is the largest byte
    /// and must pack, so the decline is about the byte boundary and not about
    /// "large-ish values".
    #[test]
    fn the_largest_byte_still_packs() {
        let bits = pack_source_string(DECLARED_WIDTH, &seq(&[0xff])).expect("0xff is a byte");
        assert_eq!(
            decode_packed_string(DECLARED_WIDTH, bits).as_deref(),
            Some([0xffu8].as_slice())
        );
    }

    /// A width that is not a packed-string layout declines rather than guessing
    /// a length field. `(_ BitVec 8)` is an ordinary bit-vector, not a string.
    #[test]
    fn a_width_that_is_not_a_packed_layout_declines() {
        assert_eq!(packed_string_max_len(8), None, "control: 8 is not a layout");
        assert_eq!(pack_source_string(8, &seq(&[u32::from(b'a')])), None);
    }

    /// A non-`Bv` element is not a code point and must not be packed.
    #[test]
    fn a_non_bitvector_element_declines() {
        assert_eq!(
            pack_source_string(DECLARED_WIDTH, &[Value::Bool(true)]),
            None
        );
    }

    /// The empty witness packs to a pure length field of zero — the one case
    /// where the content half is absent, so an off-by-one in `len_width` would
    /// not show up in the bytes.
    #[test]
    fn the_empty_witness_packs_to_a_zero_length_field() {
        let bits = pack_source_string(DECLARED_WIDTH, &[]).expect("the empty string packs");
        assert_eq!(bits, 0);
        assert_eq!(
            decode_packed_string(DECLARED_WIDTH, bits).as_deref(),
            Some(b"".as_slice())
        );
    }

    /// `len_width` mirrors a `pub(crate)` helper in the parser, so it is pinned
    /// here directly as well as through the round-trip: a mirror that drifts
    /// silently is how two of ADR-2010's three defects shipped.
    #[test]
    fn len_width_matches_the_layout_it_mirrors() {
        assert_eq!(len_width(12), 4, "12 needs four bits");
        assert_eq!(len_width(8), 4);
        assert_eq!(len_width(7), 3);
        assert_eq!(len_width(1), 1);
        assert_eq!(len_width(0), 0);
    }
}

#[cfg(test)]
mod root_object_printing_tests {
    use super::{smtlib_root_poly_text, smtlib_value_text};
    use axeyum_arith::big::BigInt;
    use axeyum_ir::{Rational, RealAlgebraic, TermArena, Value};

    fn big(coeffs: &[i128]) -> Vec<BigInt> {
        coeffs.iter().map(|c| BigInt::from(*c)).collect()
    }

    /// The spelling follows z3's `display_smt2`
    /// (`references/z3/src/math/polynomial/upolynomial.cpp:1195-1236`) term for
    /// term. Each case below is one rule of that printer, asserted separately so
    /// a regression names the rule it broke instead of just "the text changed".
    #[test]
    fn the_polynomial_spelling_follows_the_reference_printer() {
        // Descending degree, `(^ x k)` for k > 1, `(- n)` for a negative
        // coefficient, `(* 1 …)` dropped for a unit coefficient.
        assert_eq!(
            smtlib_root_poly_text(&big(&[-2, 0, 1])),
            "(+ (^ x 2) (- 2))"
        );
        // A non-unit coefficient keeps its `(* c …)`.
        assert_eq!(
            smtlib_root_poly_text(&big(&[-4, 0, 3])),
            "(+ (* 3 (^ x 2)) (- 4))"
        );
        // Degree 1 is bare `x`, not `(^ x 1)`.
        assert_eq!(smtlib_root_poly_text(&big(&[-5, 1])), "(+ x (- 5))");
        // A single nonzero term is printed alone, with no `(+ …)` wrapper.
        assert_eq!(smtlib_root_poly_text(&big(&[0, 0, 1])), "(^ x 2)");
        assert_eq!(smtlib_root_poly_text(&big(&[7])), "7");
        assert_eq!(smtlib_root_poly_text(&big(&[-7])), "(- 7)");
        // Interior zero coefficients are skipped, not printed as `(* 0 …)`.
        assert_eq!(smtlib_root_poly_text(&big(&[1, 0, 0, 1])), "(+ (^ x 3) 1)");
        // The zero polynomial is `0` -- it never reaches a model value, but the
        // printer is total.
        assert_eq!(smtlib_root_poly_text(&[]), "0");
    }

    /// An algebraic model value prints as `(root-obj p k)` and carries NO
    /// decimal approximation. Rounding it would name a point that does not
    /// satisfy the query the model answers.
    #[test]
    fn an_algebraic_model_value_prints_as_a_root_object() {
        let arena = TermArena::new();
        // +√2: the second real root of x² − 2.
        let alpha = RealAlgebraic::new(vec![-2, 0, 1], Rational::integer(1), Rational::integer(2))
            .expect("√2 brackets");
        let text = smtlib_value_text(&arena, &Value::RealAlgebraic(alpha), false)
            .expect("an algebraic value must render as a root object");
        assert_eq!(text, "(root-obj (+ (^ x 2) (- 2)) 2)");
        assert!(
            !text.contains('.'),
            "a root object must carry no decimal approximation: {text}"
        );

        // −√2 is the FIRST root of the same polynomial, so the index -- not the
        // polynomial -- is what distinguishes the two values.
        let neg = RealAlgebraic::new(vec![-2, 0, 1], Rational::integer(-2), Rational::integer(-1))
            .expect("−√2 brackets");
        assert_eq!(
            smtlib_value_text(&arena, &Value::RealAlgebraic(neg), false).expect("renders"),
            "(root-obj (+ (^ x 2) (- 2)) 1)"
        );
    }

    /// Two stored forms of the SAME number print identically. Determinism is a
    /// public API promise and a model line is output.
    #[test]
    fn equal_values_print_the_same_text() {
        let arena = TermArena::new();
        let plain = RealAlgebraic::new(vec![-2, 0, 1], Rational::integer(1), Rational::integer(2))
            .expect("brackets");
        // 2x² − 4 has the same roots as x² − 2.
        let scaled = RealAlgebraic::new(vec![-4, 0, 2], Rational::integer(1), Rational::integer(2))
            .expect("brackets");
        assert_eq!(
            smtlib_value_text(&arena, &Value::RealAlgebraic(plain), false).expect("renders"),
            smtlib_value_text(&arena, &Value::RealAlgebraic(scaled), false).expect("renders"),
        );
    }
}

#[cfg(test)]
mod assertion_scope_tests {
    use super::AssertionScopes;

    #[test]
    fn compressed_depths_match_an_expanded_stack() {
        let mut compressed = AssertionScopes::default();
        let mut expanded = Vec::new();
        let mut seed = 13_u32;
        let mut underflows = 0;
        let mut successes = 0;
        for depth in 0..10_000 {
            seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            let count = (seed >> 8) % 17;
            match seed >> 27 {
                0 => {
                    expanded.clear();
                    compressed.clear();
                }
                1..=15 => {
                    compressed.push(count, depth);
                    expanded.extend(std::iter::repeat_n(depth, count as usize));
                }
                _ if count as usize > expanded.len() => {
                    assert!(compressed.pop(count).is_err());
                    underflows += 1;
                }
                _ => {
                    let mut expected = None;
                    for _ in 0..count {
                        expected = expanded.pop();
                    }
                    assert_eq!(compressed.pop(count), Ok(expected));
                    successes += 1;
                }
            }
            assert_eq!(compressed.levels, expanded.len() as u128);
            assert_eq!(compressed.runs.last().map(|r| &r.1), expanded.last());
        }
        assert!(underflows > 100 && successes > 100);
    }

    #[test]
    fn two_maximum_pushes_do_not_wrap_or_expand() {
        let mut scopes = AssertionScopes::default();
        scopes.push(u32::MAX, 0);
        scopes.push(u32::MAX, 1);
        assert_eq!(scopes.runs.len(), 2);
        assert_eq!(scopes.pop(u32::MAX), Ok(Some(1)));
        assert_eq!(scopes.pop(u32::MAX), Ok(Some(0)));
        assert!(scopes.pop(1).is_err());
    }
}
