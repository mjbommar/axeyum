//! Full theory composition: arrays + uninterpreted functions + bounded linear
//! integer arithmetic, all reduced to `QF_BV` (ADR-0010 + ADR-0013 + ADR-0014).
//!
//! [`check_with_all_theories`] is the most general entry point. It runs the
//! three eager reductions in dependency order —
//!
//! 1. **arrays** (`QF_AUFLIA` → `QF_UFLIA`): read-over-write + Ackermann;
//! 2. **functions** (`QF_UFLIA` → `QF_LIA`): Ackermann congruence;
//! 3. **integers** (`QF_LIA` → `QF_BV`): bounded signed bit-blasting —
//!
//! solves the pure-`QF_BV` result with any [`SolverBackend`], then projects the
//! model back in reverse (integer read-back → function interpretations → array
//! values) and replays it against the *original* assertions with the ground
//! evaluator. Each reduction is the same one used by the single-theory entry
//! points, so this subsumes them; a query using a subset of the theories simply
//! has the unused reductions act as the identity.
//!
//! **Soundness contract.** Array and function elimination are exact
//! (equisatisfiable), but integer bit-blasting is bounded. So when the query
//! contains integers, the result is reported conservatively: a bit-vector
//! `unsat` becomes `unknown` (a model may exist outside the width), and a
//! `sat` whose integer read-back fails to replay (width-`B` wraparound) becomes
//! `unknown`. Without integers, `unsat` is exact; a `sat` whose projected model
//! does not replay against the original assertions is declined to a sound
//! `unknown` (the replay check is the soundness anchor — a wrong projection can
//! only fail replay, never be emitted as a wrong `sat`).

// Native uses the std clock; wasm uses the `web_time` drop-in (ADR-0017).
#[cfg(not(target_arch = "wasm32"))]
use std::time::Instant;
#[cfg(target_arch = "wasm32")]
use web_time::Instant;

use axeyum_ir::{FastMap, TermArena, TermId, Value, eval_with_memo};
use axeyum_rewrite::{
    ArrayElimError, FuncElimError, IntBlastError, blast_integers, eliminate_arrays,
    eliminate_functions,
};

use crate::backend::{
    CheckResult, SolverBackend, SolverConfig, SolverError, UnknownKind, UnknownReason,
};
use crate::model::Model;

/// Checks an arbitrary `QF_AUFLIA` conjunction with `backend`, composing array
/// elimination, function elimination, and bounded integer bit-blasting at
/// `int_width` bits.
///
/// The returned [`Model`] is over the original query (symbol values, array
/// values, function interpretations, and integer values). See the module docs
/// for the `sat`/`unsat`/`unknown` contract.
///
/// # Errors
///
/// Returns [`SolverError::Unsupported`] for constructs outside the supported
/// fragment (e.g. array equality), or [`SolverError`] from the backend. Bounded
/// incompleteness, out-of-range constants, a `sat` projection that cannot be
/// reconstructed, and a `sat` model that fails to replay are all the sound,
/// first-class [`CheckResult::Unknown`] (never an error).
#[allow(clippy::too_many_lines)]
pub fn check_with_all_theories<B: SolverBackend>(
    backend: &mut B,
    arena: &mut TermArena,
    assertions: &[TermId],
    int_width: u32,
    config: &SolverConfig,
) -> Result<CheckResult, SolverError> {
    let deadline = config
        .timeout
        .and_then(|timeout| Instant::now().checked_add(timeout));

    // Reduction 1: arrays -> QF_UFLIA.
    let array_elim = eliminate_arrays(arena, assertions).map_err(map_array_error)?;
    if past_deadline(deadline) {
        return Ok(timeout("combined-theory timeout after array elimination"));
    }
    let after_arrays = array_elim.assertions().to_vec();

    // Reduction 2: functions -> QF_LIA.
    // Deterministic admission bound (graceful `unknown`, never an unbounded
    // hang/OOM): refuse before the eager Ackermann elimination when it would emit
    // too many congruence constraints — the O(k²) construction and the bit-blast of
    // the result both run unbounded past `config.timeout`. Mirrors the gate on the
    // direct `check_with_uf_arithmetic` route; a decided verdict never changes.
    if crate::euf::ackermann_probe_enabled() {
        let pairs = crate::euf::ackermann_congruence_pairs(arena, &after_arrays);
        let entry = crate::euf::ackermann_congruence_pairs(arena, assertions);
        crate::euf::ackermann_probe(
            "combined.rs:86",
            pairs,
            pairs <= crate::euf::MAX_ACKERMANN_CONGRUENCE_PAIRS,
            &format!("pairs_at_entry={entry} arrays_changed={}", pairs != entry),
        );
    }
    if let Some(refusal) =
        crate::euf::refuse_oversized_ackermann(arena, &after_arrays, "combined theories")
    {
        return Ok(refusal);
    }
    let func_elim = eliminate_functions(arena, &after_arrays).map_err(map_func_error)?;
    if past_deadline(deadline) {
        return Ok(timeout(
            "combined-theory timeout after function elimination",
        ));
    }
    let after_funcs = func_elim.assertions().to_vec();

    // Reduction 3: integers -> QF_BV.
    let int_blast = match blast_integers(arena, &after_funcs, int_width) {
        Ok(blasting) => blasting,
        Err(IntBlastError::ConstantOutOfRange { value, width }) => {
            return Ok(unknown(format!(
                "integer constant {value} does not fit the bounded width {width}; widen the bound"
            )));
        }
        // ADR-1702 slice 2: a literal outside `i128` cannot fit ANY width this
        // route accepts (`MAX_INT_BLAST_WIDTH` is 64), so widening the bound is
        // not the advice; this is a route decline, reported as `unknown`.
        Err(IntBlastError::WideConstantOutOfRange { bits, width }) => {
            return Ok(unknown(format!(
                "integer constant of {bits} bits is outside the i128 range and does not fit \
                 the bounded width {width}; the bit-blasting route cannot decide this query"
            )));
        }
        Err(IntBlastError::InvalidWidth(width)) => {
            return Err(SolverError::Backend(format!(
                "invalid integer bit-blast width {width}"
            )));
        }
        Err(IntBlastError::UnsupportedOp(op)) => {
            return Ok(unknown(format!(
                "integer bit-blast does not support operator {op:?}; deferring to a \
                 specialized decider"
            )));
        }
        Err(IntBlastError::Ir(error)) => return Err(SolverError::Backend(error.to_string())),
    };
    if past_deadline(deadline) {
        return Ok(timeout("combined-theory timeout after integer bit-blast"));
    }
    let has_integers = int_blast.had_integers();

    let backend_config = config_with_remaining_deadline(config, deadline);
    let result = backend.check(arena, int_blast.assertions(), &backend_config)?;
    // A DEFINITE verdict is kept regardless of the wall clock: the deadline is a
    // resource budget, not a correctness gate (ADR-1906). Only an UNDECIDED
    // result degrades to the timeout reason.
    //
    // This gate used to be unconditional, and it did not even look at `result`
    // before discarding it -- which made it the SECOND late-result discard in
    // series on every QF_BV front-door route, since this function is the funnel
    // `auto.rs`'s `qf-bv` arms go through. Fixing only the backend's own gate
    // (`sat_bv_backend.rs`) would have been inert here while a green suite said
    // otherwise. See
    // `docs/research/03-measurements/late-result-keep-safety-2026-09-10.md`.
    if matches!(result, CheckResult::Unknown(_)) && past_deadline(deadline) {
        return Ok(timeout("combined-theory timeout after scalar backend"));
    }
    let model = match result {
        CheckResult::Sat(model) => model,
        CheckResult::Unsat => {
            // Bounded integer search is incomplete for `unsat`; arrays and
            // functions are exact, so without integers the `unsat` stands.
            if has_integers {
                return Ok(unknown(format!(
                    "no model within the bounded integer width {}; widen the bound",
                    int_blast.width()
                )));
            }
            return Ok(CheckResult::Unsat);
        }
        CheckResult::Unknown(reason) => return Ok(CheckResult::Unknown(reason)),
    };

    // Project the model back in reverse reduction order: integers (read-back),
    // then functions (their args are post-array, pre-integer scalars), then
    // arrays (a `select` index may mention a function application).
    //
    // An **arithmetic-sorted** (`Int`/`Real`) uninterpreted function now projects to
    // a full-`Value`-keyed interpretation (`project_model`, crash-safe), so the early
    // arith-UF bail is gone: we ATTEMPT the projection and let the replay check below
    // be the soundness anchor. A projection that cannot be reconstructed (e.g. a
    // nested arith-sorted application whose fresh symbol is unassigned in the base
    // model) returns `Err` → a sound `Unknown`, NOT a backend error ("`unknown` is
    // first-class, never an error"). A wrong projection can only make the replay fail
    // (→ decline), never accept a wrong `sat`.
    //
    // FROM HERE THE VERDICT IS DECIDED AND THE DEADLINE IS NOT CONSULTED AGAIN.
    // Four `past_deadline` gates used to sit in the projection chain and the
    // replay loop below (ADR-1906 removed them). Each discarded a `Sat` that had
    // already been decided, so leaving any one of them would have neutered the
    // gate fix above: a kept `sat` would reach the replay loop, fail its very
    // first clock read, and return `timeout` anyway. They are DELETED rather
    // than made unreachable, because a guard that cannot fire is not a safety
    // mechanism, it is unexecuted code claiming to be one.
    //
    // What remains below is bounded, size-proportional work with no search in
    // it: three model projections and one evaluation pass over the original
    // assertions -- the soundness anchor itself. Discarding its input does not
    // refund the time already spent; it only converts an answer into a
    // non-answer.
    let with_integers = int_blast.integer_model(&model.to_assignment());
    let with_functions = match func_elim.project_model(arena, &with_integers) {
        Ok(projected) => projected,
        Err(error) => {
            return Ok(unknown(format!(
                "function model projection failed (combined path): {error}"
            )));
        }
    };
    let projected = match array_elim.project_model(arena, &with_functions) {
        Ok(projected) => projected,
        Err(error) => {
            return Ok(unknown(format!(
                "array model projection failed (combined path): {error}"
            )));
        }
    };

    // REPLAY CHECK (the soundness anchor): every original assertion must evaluate to
    // `Bool(true)` under the projected model through the ground evaluator (which
    // consults the projected UF interpretation for `Op::Apply`). Without integers,
    // array and function elimination are exact, so a non-`true` replay is a soundness
    // alarm; with bounded integers a `false`/indeterminate replay is bounded
    // wraparound. Either way the *sound* outcome is a decline to `Unknown` — never an
    // emitted (possibly wrong) `Sat`, and matching euf's strictness.
    // The projected assignment stays fixed for every original assertion.
    let mut replay_memo = FastMap::default();
    for &assertion in assertions {
        match eval_with_memo(arena, assertion, &projected, &mut replay_memo) {
            Ok(Value::Bool(true)) => {}
            Ok(Value::Bool(false)) => {
                if has_integers {
                    return Ok(unknown(format!(
                        "bounded integer model overflowed at width {} (assertion #{} is false \
                         over exact semantics); widen the bound",
                        int_blast.width(),
                        assertion.index()
                    )));
                }
                return Ok(unknown(format!(
                    "combined sat model replay did not confirm assertion #{} (evaluated false)",
                    assertion.index()
                )));
            }
            Ok(_) | Err(_) => {
                return Ok(unknown(format!(
                    "combined sat model replay did not confirm assertion #{}",
                    assertion.index()
                )));
            }
        }
    }

    drop(replay_memo);

    // Build a model over the original query, dropping every internal fresh
    // variable and carrying symbol values, array values, and integer values.
    let mut out = Model::new();
    for (symbol, name, _sort) in arena.symbols() {
        if name.starts_with("!arr_sel_")
            || name.starts_with("!fn_app_")
            || name.starts_with("!int_bv_")
        {
            continue;
        }
        if let Some(value) = projected.get(symbol) {
            out.set(symbol, value);
        }
    }
    // Roadmap 2.11: carry every non-symbol component of the assertion the replay
    // above actually checked, not just the function interpretations.
    out.carry_assignment_components(&projected);
    Ok(CheckResult::Sat(out))
}

fn past_deadline(deadline: Option<Instant>) -> bool {
    crate::portfolio::stop_or_past_deadline(deadline)
}

fn config_with_remaining_deadline(
    config: &SolverConfig,
    deadline: Option<Instant>,
) -> SolverConfig {
    let Some(deadline) = deadline else {
        return config.clone();
    };
    let mut out = config.clone();
    out.timeout = Some(deadline.saturating_duration_since(Instant::now()));
    out
}

fn timeout(detail: impl Into<String>) -> CheckResult {
    CheckResult::Unknown(UnknownReason {
        kind: UnknownKind::Timeout,
        detail: detail.into(),
    })
}

fn unknown(detail: String) -> CheckResult {
    CheckResult::Unknown(UnknownReason {
        kind: UnknownKind::Incomplete,
        detail,
    })
}

fn map_array_error(error: ArrayElimError) -> SolverError {
    match error {
        ArrayElimError::Unsupported(what) => SolverError::Unsupported(what),
        ArrayElimError::Ir(inner) => SolverError::Backend(inner.to_string()),
    }
}

fn map_func_error(error: FuncElimError) -> SolverError {
    match error {
        FuncElimError::Unsupported(what) => SolverError::Unsupported(what),
        FuncElimError::Ir(inner) => SolverError::Backend(inner.to_string()),
    }
}
