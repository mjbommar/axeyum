//! First-class `QF_UFBV` solving by eager Ackermann elimination (ADR-0013).
//!
//! [`check_with_function_elimination`] is the consumer-facing entry point for
//! queries that use uninterpreted-function applications: it eagerly eliminates
//! functions to `QF_BV` by Ackermann congruence reduction, solves the result
//! with any [`SolverBackend`], and on `sat` projects the model back to function
//! interpretations and replays it against the original assertions with the
//! ground evaluator. Pure `QF_BV` queries pass straight through unchanged.

use crate::MonotonicInstant as Instant;
use std::collections::{BTreeMap, BTreeSet, HashSet};

use axeyum_ir::{
    Assignment, FuncId, Op, Sort, SymbolId, TermArena, TermId, TermNode, TermStats, Value, eval,
};
use axeyum_rewrite::{
    FUNCTION_ABSTRACTION_WITNESS_SAMPLES, FuncElimError, FunctionAbstraction, FunctionElimination,
    abstract_functions, eliminate_functions, witness_function_abstraction,
};

use crate::backend::{
    CheckResult, SolverBackend, SolverConfig, SolverError, UnknownKind, UnknownReason,
};
use crate::dpll_lia::{
    IncrementalArithDpll, ReusableArithLemmas, check_with_arith_dpll_reusing_lemmas,
};
use crate::model::Model;

/// Deterministic admission bound on the number of **Ackermann congruence
/// constraints** the eager UF-elimination would generate — graceful `Unknown`,
/// never an unbounded hang/OOM (the standing hard rule).
///
/// Eager elimination ([`eliminate_functions`]) adds, for every *pair* of distinct
/// applications of the same uninterpreted function `f`, one congruence constraint
/// `(⋀ argsᵢ = argsⱼ) ⇒ f(argsᵢ) = f(argsⱼ)`. A function with `k` distinct
/// applications therefore contributes `k·(k−1)/2` constraints — **quadratic** in
/// the application count. This blowup happens entirely *inside a single
/// `eliminate_functions` construction call* (building the O(k²) constraint terms),
/// and the resulting eliminated formula then drives a downstream arithmetic solve
/// whose per-round deadline check cannot intercept a single oversized solve.
/// Neither the wall-clock nor `config.timeout` can bound either step once it has
/// started, so the only sound guard is to refuse *before* construction.
///
/// Measured on a synthetic integer instance with `k` distinct applications of one
/// function (one congruence pair = `k·(k−1)/2`): `k = 60` already generates 1 770
/// constraints whose downstream integer solve runs unbounded past a 2 s
/// `config.timeout` (killed at 200 s); `k = 700` generates 244 650 constraints,
/// taking ~1 s just to *build* and then overflowing the stack in the solve.
///
/// The real cvc5-regression `QF_UFLIA` / `QF_UFIDL` instances that hang under the
/// eager UF+arithmetic path carry hundreds of congruence pairs and hang **in the
/// downstream LIA/IDL solve** (which does not honor `config.timeout`) even when the
/// O(k²) construction itself is cheap — so the bound must sit *below* the smallest
/// hanging instance, not merely below the construction blowup. Measured pair counts:
/// `ooo.rf6` = 117 (truly unbounded, killed at 45 s), `hash_sat_06_19` = 328
/// (unbounded), `simple_cyclic2` = 805 (was unbounded). The committed *bounded*
/// `QF_UFLIA` / `QF_UF` slices (decided within budget) top out at **40** congruence
/// pairs. The value `64` is the documented boundary: above the 40-pair decidable
/// frontier (a 1.6x margin) yet below the 117-pair smallest hang, so every
/// genuinely-decidable in-tree instance is still admitted while the unbounded ones
/// degrade to a sound `Unknown` immediately. Closing the gap above it needs a
/// *lazy* (CEGAR) congruence route and a deadline-honoring LIA/IDL solve, not an
/// eager O(k²) expansion into an unbounded downstream solve.
pub(crate) const MAX_ACKERMANN_CONGRUENCE_PAIRS: usize = 64;

/// Counts the Ackermann congruence constraints the eager UF-elimination would
/// generate for `assertions`: the sum over each uninterpreted function `f` of
/// `k·(k−1)/2`, where `k` is the number of **distinct** (arena-interned)
/// applications of `f` reachable from the assertions.
///
/// This is a sound **over-approximation** of the real pair count: the arena
/// interns syntactically-identical applications to one `TermId`, so counting
/// distinct application `TermId`s never *under*-counts the pairs the eliminator
/// emits (post-rewrite argument canonicalization can only merge applications,
/// reducing the count). Over-approximating keeps the admission guard
/// conservative — it never lets a larger blowup slip through.
///
/// Saturates at [`usize::MAX`] on overflow (an astronomically large instance is
/// refused all the same), so the count itself never panics.
pub(crate) fn ackermann_congruence_pairs(arena: &TermArena, assertions: &[TermId]) -> usize {
    // Distinct application TermIds per function, collected by a deterministic
    // worklist DFS over the (interned) term DAG. `visited` dedups shared
    // subterms so each application is counted once.
    let mut visited: HashSet<TermId> = HashSet::new();
    let mut per_func: Vec<(FuncId, usize)> = Vec::new();
    let mut stack: Vec<TermId> = assertions.to_vec();
    while let Some(term) = stack.pop() {
        if !visited.insert(term) {
            continue;
        }
        if let TermNode::App { op, args } = arena.node(term) {
            if let Op::Apply(func) = op {
                let func = *func;
                if let Some((_, count)) = per_func.iter_mut().find(|(f, _)| *f == func) {
                    *count += 1;
                } else {
                    per_func.push((func, 1));
                }
            }
            for &arg in args {
                stack.push(arg);
            }
        }
    }

    per_func.into_iter().fold(0usize, |acc, (_func, k)| {
        let pairs = k.saturating_mul(k.saturating_sub(1)) / 2;
        acc.saturating_add(pairs)
    })
}

/// The deterministic Ackermann admission check shared by every eager
/// UF-elimination entry point: returns `Some(Unknown)` — a graceful, sound refusal
/// — when `assertions` would generate more than [`MAX_ACKERMANN_CONGRUENCE_PAIRS`]
/// congruence constraints (see [`ackermann_congruence_pairs`] for the conservative
/// over-approximation), and `None` (admit) otherwise. `context` names the calling
/// route in the [`UnknownReason`] detail. A refusal only ever turns a would-be
/// unbounded hang/OOM into `Unknown`; it never changes a decided verdict.
/// Diagnostic (`AXEYUM_ACKPROBE=1`): report every consultation of the eager
/// Ackermann admission bound, with the pair count, the deciding site, and the
/// verdict. This exists because [ADR-2020] found the SAME constant acting as a
/// route selector at one site and a hard decline at the other, and could not say
/// from the census WHICH site a given file reached or why the other did not fire
/// — the give-up string carries the context name but nothing about the gates
/// upstream of it. Printed, never acted on.
/// Resolved ONCE: this predicate is consulted inside the integer bit-blast width
/// ladder, which reaches `combined.rs:86` once per width rung — 645 consultations
/// on one measured 24 s file — so a per-call `env::var` would put an allocating
/// lookup in the shipped hot path to serve a diagnostic that is off.
pub(crate) fn ackermann_probe_enabled() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var("AXEYUM_ACKPROBE").is_ok_and(|value| value.trim() == "1"))
}

/// Emits one `ACKPROBE` line. `gates` is the site-specific gate state.
pub(crate) fn ackermann_probe(site: &str, pairs: usize, admitted: bool, gates: &str) {
    if !ackermann_probe_enabled() {
        return;
    }
    eprintln!(
        "ACKPROBE site={site} pairs={pairs} bound={MAX_ACKERMANN_CONGRUENCE_PAIRS} \
         verdict={} {gates}",
        if admitted { "admit" } else { "refuse" }
    );
}

pub(crate) fn refuse_oversized_ackermann(
    arena: &TermArena,
    assertions: &[TermId],
    context: &str,
) -> Option<CheckResult> {
    let pairs = ackermann_congruence_pairs(arena, assertions);
    if pairs <= MAX_ACKERMANN_CONGRUENCE_PAIRS {
        return None;
    }
    Some(CheckResult::Unknown(UnknownReason {
        kind: UnknownKind::ResourceLimit,
        detail: format!(
            "{context}: eager Ackermann elimination would emit {pairs} congruence constraints, \
             exceeding the deterministic admission bound of {MAX_ACKERMANN_CONGRUENCE_PAIRS} (the \
             O(k²) expansion and its downstream solve run unbounded; this needs a lazy/CEGAR route)"
        ),
    }))
}

/// Secondary (pathological-input) admission bound on the **congruence-pair
/// count** for the *lazy* (CEGAR) UF+arithmetic route. This sits far above the
/// eager [`MAX_ACKERMANN_CONGRUENCE_PAIRS`] (which the lazy route deliberately
/// exceeds): the lazy loop never asserts all `O(pairs)` constraints up front —
/// it refines only on observed violations — so the *downstream solve* stays
/// bounded by the deadline regardless of pair count. [`abstract_functions`]
/// now builds only the DAG-linear relaxation, but each candidate-model check can
/// still inspect the finite same-function pair set. Refuse an astronomically
/// large set before that repeated scan and metadata growth — a graceful
/// `Unknown`, never an OOM. The value is high enough that every realistically
/// decidable in-tree instance is admitted (the over-bound cvc5 regressions top
/// out in the low thousands of pairs).
pub(crate) const MAX_LAZY_ACKERMANN_CONGRUENCE_PAIRS: usize = 2_000_000;

/// Secondary (pathological-input) admission bound on the **DAG node count** for
/// the lazy UF+arithmetic route. The lazy abstraction build
/// ([`abstract_functions`]) recurses over the assertion DAG; a huge graph
/// makes the (memoized, so DAG-linear) rewrite expensive and — together with
/// [`MAX_LAZY_DEPTH`] — bounds the work before any unbounded solve. Refusing an
/// over-large graph here keeps the route bounded; it is a graceful `Unknown`.
pub(crate) const MAX_LAZY_DAG_NODES: u64 = 2_000_000;

/// Secondary (pathological-input) admission bound on the **maximum term depth**
/// for the lazy UF+arithmetic route. The shared abstraction's `rewrite`
/// ([`abstract_functions`]) and the upstream e-graph passes recurse on the
/// term structure, so a deeply-nested assertion can **stack-overflow before any
/// deadline check fires** (the exact failure mode `6233a7c` documented for the
/// eager path). Refusing beyond this depth keeps the route bounded and
/// crash-free. `64 Ki` is far above any realistic decidable nesting (the
/// over-bound cvc5-regression files are < 100 deep) yet well below a depth that
/// would overflow the default stack during the recursive rewrite.
pub(crate) const MAX_LAZY_DEPTH: u64 = 65_536;

/// Per-query cap on congruence lemmas the lazy UF route may add before the first
/// abstract solve from cheap syntactic / fixed-bound evidence.
///
/// These are ordinary Ackermann lemmas, hence valid for any same-function pair;
/// the heuristic only chooses a small relevant subset up front so the arithmetic
/// skeleton does not first have to discover the obvious equal-argument pairs by
/// producing a candidate model.
const MAX_PRESEEDED_FUNCTION_CONSISTENCY_LEMMAS: usize = 256;
const MAX_POST_CANDIDATE_SIBLING_LEMMAS: usize = 1;

/// Deterministic admission bound on the congruence-pair count for the
/// **encoded declared-sort** lazy CEGAR case of [`check_qf_ufbv_lazy`] (the
/// uninterpreted-sort → bit-vector route; scalar `QF_UFBV` is not affected).
/// Rationale and the measured evidence live at the check site in
/// [`check_qf_ufbv_lazy`].
const MAX_ENCODED_DECLARED_SORT_CEGAR_PAIRS: usize = 64;

/// The same admission bound for a caller that reaches the encoded declared-sort
/// CEGAR route as the **terminal rung of the quantifier-free ladder**, where no
/// enclosing instantiation search exists to starve and the whole wall-clock
/// budget is otherwise discarded.
///
/// The default's `64` is a 1.6x margin over a then-measured deciding frontier of
/// 40 pairs. Measured 2026-09-06 (S11a) on the three `QF_UF` parity losses that
/// this route declines, the deciding frontier for the terminal rung is `8425`
/// pairs (0.4 s / 8.4 s / 8.7 s of a 24 s budget at 68 / 1 009 / 8 425 pairs,
/// all three `sat` and replay-confirmed). `16384` is the same margin style
/// (1.94x) over that frontier, and stays well below the 44 537 – 1 549 516 pair
/// range in which the original measurement found the refinement not converging.
///
/// Time is bounded by the loop's shared deadline, not by this number; the number
/// is the MEMORY bound on the `O(pairs)` preseed scan and lemma pool. Raise it
/// only with a measured instance that decides — the same rule as the default.
pub const DECLARED_SORT_CEGAR_PAIRS_TERMINAL_RUNG: usize = 16_384;

/// Whether any term reachable from `assertions` has a declared (uninterpreted)
/// sort — the trigger for the encoded declared-sort CEGAR admission bound.
/// Iterative walk with a visited set; never recurses.
fn has_uninterpreted_sort_term(arena: &TermArena, assertions: &[TermId]) -> bool {
    let mut visited: HashSet<TermId> = HashSet::new();
    let mut stack: Vec<TermId> = assertions.to_vec();
    while let Some(term) = stack.pop() {
        if !visited.insert(term) {
            continue;
        }
        if matches!(arena.sort_of(term), Sort::Uninterpreted(_)) {
            return true;
        }
        if let TermNode::App { args, .. } = arena.node(term) {
            stack.extend(args.iter().copied());
        }
    }
    false
}

/// Whether an over-eager-bound instance is *also* beyond the secondary
/// (pathological-input) bounds for the lazy route — in which case even the lazy
/// CEGAR path cannot help (its one eager abstraction build / recursive rewrite
/// would blow up or stack-overflow) and the instance must still be refused fast.
///
/// Returns `Some(Unknown)` (refuse) when the pair count exceeds
/// [`MAX_LAZY_ACKERMANN_CONGRUENCE_PAIRS`], the DAG exceeds [`MAX_LAZY_DAG_NODES`],
/// or the term depth exceeds [`MAX_LAZY_DEPTH`]; `None` (admit to the lazy route)
/// otherwise. All three checks run on iterative (non-recursive) passes
/// ([`ackermann_congruence_pairs`], [`TermStats::compute`]) so the guard itself
/// never recurses or hangs. A refusal only ever replaces a would-be hang/OOM/
/// stack-overflow with a sound `Unknown`; it never changes a decided verdict.
pub(crate) fn refuse_pathological_for_lazy(
    arena: &TermArena,
    assertions: &[TermId],
    context: &str,
) -> Option<CheckResult> {
    let pairs = ackermann_congruence_pairs(arena, assertions);
    if pairs > MAX_LAZY_ACKERMANN_CONGRUENCE_PAIRS {
        return Some(CheckResult::Unknown(UnknownReason {
            kind: UnknownKind::ResourceLimit,
            detail: format!(
                "{context}: lazy Ackermann abstraction build would still construct {pairs} \
                 congruence terms, exceeding the secondary bound of \
                 {MAX_LAZY_ACKERMANN_CONGRUENCE_PAIRS}"
            ),
        }));
    }
    let stats = TermStats::compute(arena, assertions);
    if stats.dag_nodes > MAX_LAZY_DAG_NODES {
        return Some(CheckResult::Unknown(UnknownReason {
            kind: UnknownKind::ResourceLimit,
            detail: format!(
                "{context}: query has {} DAG nodes, exceeding the lazy-route bound of \
                 {MAX_LAZY_DAG_NODES}",
                stats.dag_nodes
            ),
        }));
    }
    if stats.max_depth > MAX_LAZY_DEPTH {
        return Some(CheckResult::Unknown(UnknownReason {
            kind: UnknownKind::ResourceLimit,
            detail: format!(
                "{context}: query term depth {} exceeds the lazy-route bound of {MAX_LAZY_DEPTH} \
                 (recursive rewrite would risk stack overflow)",
                stats.max_depth
            ),
        }));
    }
    None
}

/// The bounded **lazy-Ackermann fallback** for UF+arithmetic instances that the
/// eager admission bound ([`MAX_ACKERMANN_CONGRUENCE_PAIRS`]) would refuse.
///
/// Many such over-bound instances decide fine via the *lazy* (CEGAR) congruence
/// route ([`check_with_uf_arithmetic_lazy`]): it abstracts each application and
/// adds congruence constraints **on demand**, so it never pays the eager
/// `O(pairs)` downstream-solve blowup. This helper is the additive bridge: when
/// `refuse_oversized_ackermann` *would* fire (pairs > eager bound) **and** the
/// instance is not pathological ([`refuse_pathological_for_lazy`] admits it),
/// it tries the abstraction-only lazy route under the real `config`; a
/// `Sat`/`Unsat` within
/// budget is returned, an `Unknown`/deadline degrades gracefully. Pathological
/// inputs (huge / deeply-nested) still refuse fast — never a hang or
/// stack-overflow.
///
/// Returns `Some(result)` when this over-bound instance was routed (decided or a
/// graceful `Unknown`), and `None` when the eager bound did **not** fire — the
/// caller then proceeds on the unchanged eager path, so small / in-bound
/// instances are byte-identical to before.
///
/// # Errors
///
/// Propagates [`SolverError`] from the lazy route's IR builders / dispatcher.
pub(crate) fn try_lazy_arith_for_overbound(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    context: &str,
) -> Result<Option<CheckResult>, SolverError> {
    let _phase = crate::phase_breadcrumb::enter("euf:lazy-arith-overbound");
    // Only engage when the EAGER bound would have refused; otherwise signal the
    // caller to keep its byte-identical in-bound behaviour.
    if refuse_oversized_ackermann(arena, assertions, context).is_none() {
        return Ok(None);
    }
    // Genuinely-pathological inputs (even the lazy route's single eager
    // abstraction build / recursive rewrite would blow up): refuse fast.
    if let Some(refusal) = refuse_pathological_for_lazy(arena, assertions, context) {
        return Ok(Some(refusal));
    }
    // Admitted: try the lazy CEGAR route under the real config (deadline-bounded).
    Ok(Some(check_with_uf_arithmetic_lazy(
        arena, assertions, config,
    )?))
}

/// Checks a (possibly function-using) `QF_UFBV` conjunction with `backend`.
///
/// Uninterpreted functions are eliminated to `QF_BV` by Ackermann congruence
/// reduction; a `sat` model is projected back to function interpretations and
/// replayed against the original assertions, so the returned [`Model`] is over
/// the original query (carrying both symbol values and function
/// interpretations).
///
/// # Errors
///
/// Returns [`SolverError::Unsupported`] for constructs outside the supported
/// fragment, or [`SolverError`] from the backend. A `sat` model that fails to
/// replay is a [`SolverError::Backend`].
pub fn check_with_function_elimination<B: SolverBackend>(
    backend: &mut B,
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<CheckResult, SolverError> {
    let elimination = eliminate_functions(arena, assertions).map_err(map_elim_error)?;
    let eliminated = elimination.assertions().to_vec();
    let result = backend.check(arena, &eliminated, config)?;

    let CheckResult::Sat(model) = result else {
        return Ok(result);
    };

    let assignment = model.to_assignment();
    Ok(project_replay_build(
        arena,
        &elimination,
        assertions,
        &assignment,
    ))
}

/// Projects a candidate model back to function interpretations, replays it
/// against the original `assertions`, and builds the output [`Model`] over the
/// original query — the shared `sat` tail of both the eager and lazy entry
/// points.
///
/// SOUNDNESS: the returned [`CheckResult::Sat`] is reached *only* after every
/// original assertion replays to `Bool(true)` through the ground evaluator
/// (which consults the projected UF interpretation for `Op::Apply`). A failed
/// projection, a non-`true` replay, or any indeterminate evaluation declines to a
/// sound [`CheckResult::Unknown`] — never an emitted (possibly wrong) `Sat`, and
/// never an error (`unknown` is a first-class result, not a failure).
pub(crate) fn project_replay_build<P: FunctionModelProjection>(
    arena: &TermArena,
    elimination: &P,
    assertions: &[TermId],
    assignment: &Assignment,
) -> CheckResult {
    // Project the candidate model back to function interpretations. Arithmetic
    // (`Int`/`Real`) functions now project to a full-`Value`-keyed interpretation
    // (`project_model`); scalar functions to the original `u128`-coded tables.
    // SOUNDNESS rests entirely on the replay check below — a wrong projection can
    // only make replay fail (→ decline), never accept a wrong sat. Any projection
    // error (e.g. a value that cannot be reconstructed) is a sound decline to
    // `Unknown`, not a wrong answer.
    let projected = match elimination.project_function_model(arena, assignment) {
        Ok(projected) => projected,
        Err(error) => {
            return CheckResult::Unknown(crate::backend::UnknownReason {
                kind: crate::backend::UnknownKind::Incomplete,
                detail: format!("function model projection failed: {error}"),
            });
        }
    };

    // REPLAY CHECK (the soundness anchor): every original assertion must evaluate
    // to `Bool(true)` under the projected model through the ground evaluator
    // (which consults the projected UF interpretation for `Op::Apply`). Any
    // failure, non-Boolean, or indeterminate evaluation is a sound decline to
    // `Unknown` — never an emitted `Sat`.
    for &assertion in assertions {
        match eval(arena, assertion, &projected) {
            Ok(Value::Bool(true)) => {}
            outcome @ (Ok(_) | Err(_)) => {
                if std::env::var_os("AXEYUM_FLOODPROBE").is_some() {
                    let rendered = axeyum_ir::render(arena, assertion);
                    let clipped: String = rendered.chars().take(400).collect();
                    eprintln!(
                        "FLOODPROBE euf-replay-fail term=#{} outcome={:?} shape={clipped}",
                        assertion.index(),
                        outcome.map(|_| ()),
                    );
                }
                return CheckResult::Unknown(crate::backend::UnknownReason {
                    kind: crate::backend::UnknownKind::Incomplete,
                    detail: format!(
                        "function sat model replay did not confirm assertion #{}",
                        assertion.index()
                    ),
                });
            }
        }
    }

    // Build a model over the original query (drop the internal fresh
    // application variables) carrying both symbol values and reconstructed
    // function interpretations.
    let mut out = Model::new();
    for (symbol, name, _sort) in arena.symbols() {
        if name.starts_with("!fn_app_") {
            continue;
        }
        if let Some(value) = projected.get(symbol) {
            out.set(symbol, value);
        }
    }
    for (func, _name, _params, _result) in arena.functions() {
        if let Some(interp) = projected.function(func) {
            out.set_function(func, interp.clone());
        }
    }
    // The chosen interpretation of real division-at-zero is part of the model,
    // not scratch state of the replay above. Dropping it emitted a `sat` whose
    // model did NOT replay for the caller while the internal replay passed:
    // `(= y 0) ∧ (= x 5) ∧ (= (/ x y) 100) ∧ (= (f x) 7)` returned `Sat` with an
    // empty `real_div_zero`, so the caller's `(/ 5 0)` fell back to the total
    // `x/0 = 0` convention and `assertion[2]` evaluated `false` (SOUND-1).
    for (numerator, quotient) in projected.real_div_zeros() {
        out.set_real_div_zero(numerator, quotient);
    }

    // SECOND REPLAY, against the artifact the CALLER actually receives.
    //
    // The loop above checks `projected`, an `Assignment` strictly richer than
    // the `Model` built from it: it keeps the fresh `!fn_app_` symbols and, until
    // the block above existed, the division-at-zero witnesses. A distinction the
    // producer makes but the emitted model cannot express is invisible to a
    // replay run against the producer's own state — that is exactly how SOUND-1
    // shipped. Re-running the replay through `Model::to_assignment` closes the
    // class rather than the instance: any FUTURE model component that the build
    // above forgets to carry turns into a sound `Unknown` here instead of a
    // non-replaying `sat`.
    let emitted = out.to_assignment();
    for &assertion in assertions {
        if !matches!(eval(arena, assertion, &emitted), Ok(Value::Bool(true))) {
            return CheckResult::Unknown(crate::backend::UnknownReason {
                kind: crate::backend::UnknownKind::Incomplete,
                detail: format!(
                    "projected sat model does not replay as emitted at assertion #{}",
                    assertion.index()
                ),
            });
        }
    }
    CheckResult::Sat(out)
}

/// Shared model-projection contract implemented by eager function elimination
/// and the congruence-free relaxation used by lazy/online procedures.
pub(crate) trait FunctionModelProjection {
    /// Reconstructs original function interpretations from the fresh application
    /// symbols in `assignment`.
    fn project_function_model(
        &self,
        arena: &TermArena,
        assignment: &Assignment,
    ) -> Result<Assignment, axeyum_ir::IrError>;
}

impl FunctionModelProjection for FunctionElimination {
    fn project_function_model(
        &self,
        arena: &TermArena,
        assignment: &Assignment,
    ) -> Result<Assignment, axeyum_ir::IrError> {
        self.project_model(arena, assignment)
    }
}

impl FunctionModelProjection for FunctionAbstraction {
    fn project_function_model(
        &self,
        arena: &TermArena,
        assignment: &Assignment,
    ) -> Result<Assignment, axeyum_ir::IrError> {
        self.project_model(arena, assignment)
    }
}

/// Lazy/on-demand Ackermann for `QF_UFBV` (P1.6): abstracts each uninterpreted
/// application as a fresh variable, solves the abstraction, and adds a
/// functional-consistency lemma `(⋀ args_i = args_j) => fresh_i = fresh_j` ONLY
/// for an application pair a candidate model actually violates (equal argument
/// tuples, unequal results), re-solving until the model is functionally
/// consistent or the abstraction is UNSAT.
///
/// This is a CEGAR refinement of the eager [`check_with_function_elimination`]:
/// instead of asserting a congruence lemma for every pair of same-function
/// applications up front, it starts from the abstraction (the relaxation with no
/// lemmas) and refines only on observed violations. The abstraction is a
/// relaxation (strictly fewer constraints), so an UNSAT abstraction soundly
/// witnesses UNSAT of the original; a functionally-consistent `sat` model
/// projects, replays, and is returned over the original query exactly as in the
/// eager path.
///
/// Termination: there are finitely many application pairs and each lemma is
/// added at most once (tracked by index pair), so the loop adds at most
/// `O(applications²)` lemmas before either deciding UNSAT or returning a
/// consistent model.
///
/// # Errors
///
/// Returns [`SolverError::Unsupported`] for constructs outside the supported
/// `QF_UFBV` fragment, or [`SolverError`] from the backend. A consistent `sat`
/// model that fails to replay against the original assertions is a
/// [`SolverError::Backend`].
pub fn check_qf_ufbv_lazy<B: SolverBackend>(
    backend: &mut B,
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<CheckResult, SolverError> {
    check_qf_ufbv_lazy_with_pair_bound(
        backend,
        arena,
        assertions,
        config,
        MAX_ENCODED_DECLARED_SORT_CEGAR_PAIRS,
    )
}

/// [`check_qf_ufbv_lazy`] with a caller-chosen congruence-pair admission bound
/// for the **encoded declared-sort** case.
///
/// The bound exists to stop this route stealing an *enclosing* search's budget,
/// not because the refinement is unsound above it — so the ladder that owns the
/// budget is the right place to choose it. `check_qf_ufbv_lazy` keeps the
/// conservative default (`MAX_ENCODED_DECLARED_SORT_CEGAR_PAIRS`); the
/// quantifier-free dispatcher, which reaches this route as its terminal rung
/// with the whole wall-clock budget still unspent, passes
/// [`DECLARED_SORT_CEGAR_PAIRS_TERMINAL_RUNG`]. Scalar `QF_UFBV` queries (no
/// uninterpreted-sort term) never consult either value.
///
/// # Errors
///
/// As [`check_qf_ufbv_lazy`].
pub fn check_qf_ufbv_lazy_with_pair_bound<B: SolverBackend>(
    backend: &mut B,
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    max_encoded_declared_sort_pairs: usize,
) -> Result<CheckResult, SolverError> {
    // Deterministic admission bound for the ENCODED (declared-sort) CEGAR case
    // only — scalar `QF_UFBV` queries are untouched. Measured on the scored UF
    // 200 (24 s): the ground queries the quantifier-instantiation driver hands
    // this route carry 401 – 1 549 516 congruence pairs, and **zero of the 28**
    // such instances converged to a decision within budget — a 153 810-pair
    // instance converged only at 61 s, and then to a functionally-consistent
    // model whose satisfiability cannot transfer back through the encoding
    // (degraded `Unknown` by contract below). Meanwhile the unbounded
    // refinement consumed the enclosing e-matching driver's budget and SIX
    // previously-decided `unsat` files regressed to `unknown`. Above the bound
    // the route therefore declines in milliseconds (the same budget profile
    // under which those six decided), and below it the loop keeps the real new
    // capability: small declared-sort congruence refutations now decide `Unsat`
    // (see `lazy_declared_sort_refutes_congruence_violation`). `64` mirrors
    // [`MAX_ACKERMANN_CONGRUENCE_PAIRS`], whose documented measured frontier of
    // decidable in-tree instances tops out at 40 pairs; raise it only with a
    // measured instance that decides. A refusal only ever replaces budget-
    // starvation with a fast, sound `Unknown`; it never changes a decided
    // verdict.
    //
    // CONSIDERED AND MEASURED ALTERNATIVE — admit oversized instances for the
    // ABSTRACTION-ONLY round (its `unsat` transfers soundly, no refinement):
    // scored UF 200 at 24 s, this pre-loop refusal = 80 solved (58 unsat);
    // round-cap 1 for every encoded query = 78; round-cap 1 above the bound
    // with unbounded refinement below = 77. The abstraction-only call is NOT
    // free: on an oversized instance it still pays the abstraction build, the
    // preseed's O(pairs) fixed-argument scan, the uninterpreted-sort → BV
    // encoding walk, one full bit-blast + SAT solve of the huge encoded
    // abstraction, and the post-candidate O(pairs) model scan — seconds per
    // call, repeated at EVERY round of the enclosing e-matching driver, and on
    // the measured corpus it never once returned `Unsat` while its budget theft
    // flipped two decided sledgehammer unsats to unknown. The fast refusal
    // dominates; re-measure before changing this shape.
    //
    // 2026-09-06 (S11a) — the bound is now a PARAMETER, and the paragraph above
    // is the rationale for its *default*, not for every caller. Every measured
    // failure it records is budget theft from an ENCLOSING search: the
    // e-matching driver's rounds, the sledgehammer unsats it flipped. When this
    // route is the terminal rung of the quantifier-free ladder there is no
    // enclosing search to starve and the whole wall-clock budget is otherwise
    // thrown away — measured on the three QF_UF parity losses that decline here,
    // the route gave up after 214 ms / 1.6 s / 2.6 s of a 24 s budget. Admitted,
    // the same three converge and decide (`sat`, replay-confirmed) in 0.4 s /
    // 8.4 s / 8.7 s at 68 / 1 009 / 8 425 pairs, which is the "measured instance
    // that decides" the paragraph above asks for. The loop itself is already
    // deadline-bounded (the shared `deadline` below), so time is bounded by the
    // caller's budget, not by this count; the count remains as a MEMORY bound on
    // the O(pairs) preseed scan and lemma pool.
    // `DECLARED_SORT_CEGAR_PAIRS_TERMINAL_RUNG` is where the deciding frontier
    // now sits plus the same margin style the default uses.
    if has_uninterpreted_sort_term(arena, assertions) {
        let pairs = ackermann_congruence_pairs(arena, assertions);
        if pairs > max_encoded_declared_sort_pairs {
            return Ok(CheckResult::Unknown(UnknownReason {
                kind: UnknownKind::ResourceLimit,
                detail: format!(
                    "declared-sort lazy CEGAR refuses {pairs} congruence pairs (bound \
                     {max_encoded_declared_sort_pairs}): measured refinement over the \
                     bit-vector encoding does not converge within realistic budgets at this \
                     size and starves the enclosing instantiation search"
                ),
            }));
        }
    }
    // After `abstract_functions` the only terms left at an uninterpreted sort are
    // free symbols, so they can be encoded as bit-vectors by the finite model
    // property and handed to the backend, which otherwise refuses the query
    // outright. `unsat` transfers because the encoded domain is wide enough to
    // keep every symbol distinct; `sat` does not, because the model assigns
    // bit-vector values to symbols the original query holds at an uninterpreted
    // sort and so could not replay against the original term.
    //
    // VOCABULARY CONTRACT: the CEGAR loop around this closure reasons entirely
    // over ORIGINAL terms (`args_tuples_equal` / `results_differ` / the final
    // replay), while the backend's assignment is keyed by the fresh encoded
    // `!us*` symbols. The candidate model must therefore be translated BACK onto
    // the original symbols (`lift_encoded_model`) before the loop sees it.
    // Without that lift, every original uninterpreted symbol keeps the backend's
    // distinct-by-construction completion default, no argument tuples ever
    // compare equal, zero congruence lemmas are produced, and the loop declines
    // in milliseconds with `equal_arg_pairs=0` — the measured completeness gap
    // on the ground-instantiated UF corpus. The lift is equality-preserving
    // (equal bit-vector values ⇔ equal tokens), so the lifted candidate violates
    // a congruence pair exactly when the encoded candidate does, and each lemma
    // the loop then adds is an ordinary Ackermann lemma over original terms —
    // re-encoded wholesale on the next round, so no mixed-vocabulary assertion
    // set ever reaches the backend.
    // A single shared deadline for the WHOLE CEGAR loop (the same contract as
    // `check_with_uf_arithmetic_lazy`): without it, each refinement round's
    // `backend.check` would honor the full `config.timeout` independently, so N
    // rounds could run N×budget — unbounded in aggregate. This was masked while
    // the vocabulary gap kept the loop at one round; with real refinement it
    // surfaced as multi-minute runs past a 24 s budget. With the shared deadline
    // every round gets only the *remaining* budget and an exhausted deadline
    // ends the loop with a graceful `Unknown` — never a hang (the standing hard
    // rule). `timeout == None` keeps the loop bounded only by its finite
    // refinement count, as before.
    let deadline = config.timeout.and_then(|t| Instant::now().checked_add(t));
    let mut encoded_uninterpreted_sorts = false;
    let result = check_with_function_consistency(arena, assertions, deadline, |a, asserts| {
        let round_config = match deadline {
            Some(d) => {
                let now = Instant::now();
                if now >= d {
                    return Ok(CheckResult::Unknown(UnknownReason {
                        kind: UnknownKind::Timeout,
                        detail: "lazy UF function-consistency exhausted the configured timeout \
                                 before converging"
                            .to_string(),
                    }));
                }
                config.clone().with_timeout(d - now)
            }
            None => config.clone(),
        };
        match crate::uninterpreted_bv::encode_uninterpreted_symbols(a, asserts)? {
            None => backend.check(a, asserts, &round_config),
            Some(encoding) => {
                encoded_uninterpreted_sorts = true;
                match backend.check(a, &encoding.assertions, &round_config)? {
                    CheckResult::Sat(model) => Ok(CheckResult::Sat(
                        crate::uninterpreted_bv::lift_encoded_model(&model, &encoding),
                    )),
                    other => Ok(other),
                }
            }
        }
    })?;
    if !encoded_uninterpreted_sorts {
        return Ok(result);
    }
    // A `Sat` reaching here has ALREADY passed the replay gate: the loop returns
    // `Sat` only from `project_replay_build`, which evaluates every ORIGINAL
    // assertion under the projected model through the ground evaluator and
    // declines to `Unknown` on any non-`true` or indeterminate outcome. The
    // model it replayed is the LIFTED one (`lift_encoded_model` above), so it is
    // keyed by the original symbols, not the `!us*` encoding.
    //
    // This block used to discard that `Sat` unconditionally, on the stated
    // ground that "satisfiability does not transfer back because the model
    // interprets the encoding, not the original sort". Measured 2026-09-06
    // (S11a), that premise does not hold for the queries that reach it: the
    // three QF_UF parity losses that converge here all replay clean and their
    // declared verdict is `sat`, so the discard was throwing away three correct,
    // witness-checked answers.
    //
    // It is also sound to keep them. An uninterpreted sort carries no semantics
    // beyond equality and non-emptiness, so ANY assignment of distinct tokens to
    // its symbols is a legitimate interpretation — including the bit-vector
    // values the encoding chose. Replay is what certifies it: if two symbols the
    // query needs distinct were given the same value, the `distinct`/`=` atom
    // would evaluate `false` and `project_replay_build` would have declined. The
    // repository's standing rule ("every `sat` result must be checkable by
    // evaluating the original term against the lifted model") is therefore
    // satisfied here in exactly the same way as on the scalar path, and a `sat`
    // that does NOT replay still degrades to a sound `Unknown` inside the loop.
    //
    // `unsat` is unaffected in both directions: it transfers because the encoded
    // domain is wide enough to keep every symbol distinct, exactly as before.
    Ok(result)
}

/// EUF + arithmetic (`QF_UFLIA` / `QF_UFLRA`): eliminate uninterpreted functions by
/// **eager Ackermann** congruence reduction (so the consistency constraints
/// `(⋀ argsᵢ = argsⱼ) ⇒ resultᵢ = resultⱼ` are asserted up front for *all*
/// same-function application pairs), then solve the function-free arithmetic result
/// with the general dispatcher [`crate::check_auto`] — never bit-blasting.
///
/// Eager (vs the lazy CEGAR of [`check_qf_ufbv_lazy`]) because the lazy refinement
/// needs the abstracted model to assign every application's result, but an
/// arithmetic solver leaves variables that do not appear in the (post-abstraction)
/// assertions unconstrained — e.g. the *intermediate* result of `g` in `f(g(a))`.
/// Asserting all congruence constraints up front sidesteps that, giving a **complete**
/// decision for the combined conjunction (the classic `f(a)≠f(b) ∧ a≤b ∧ b≤a`,
/// `f(x+0)≠f(x)`, and nested `f(g(a))≠f(g(b)) ∧ a=b` all decide UNSAT).
///
/// `sat` projects the model back and replays it; for an arithmetic-sorted function
/// the witnessing model is not yet built (scalar-keyed function tables) so `sat`
/// degrades to a sound [`CheckResult::Unknown`] — never a wrong answer.
///
/// # Errors
///
/// Propagates [`SolverError`] from the dispatcher / IR builders.
pub fn check_with_uf_arithmetic(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<CheckResult, SolverError> {
    let _phase = crate::phase_breadcrumb::enter("euf:uf-arith-eager");
    // Deterministic admission bound (graceful `unknown`, never an unbounded
    // hang/OOM): the O(k²) eager Ackermann construction and its downstream
    // arithmetic solve both run unbounded past `config.timeout`, so when the bound
    // would fire we DO NOT build them. Instead we first try the **lazy/CEGAR**
    // route (`try_lazy_arith_for_overbound`), which abstracts each application and
    // refines congruence on demand under the real `config` deadline — deciding many
    // such over-bound instances without the eager blowup — and only degrades to a
    // graceful `Unknown` if that route also declines / hits its deadline (or the
    // input is pathological, refused fast). This only ever turns a would-be hang
    // into a decided verdict or a sound `Unknown`; a decided verdict never changes.
    if let Some(result) = try_lazy_arith_for_overbound(arena, assertions, config, "UF+arithmetic")?
    {
        return Ok(result);
    }

    let elimination = eliminate_functions(arena, assertions).map_err(map_elim_error)?;
    let eliminated = elimination.assertions().to_vec();
    let result = crate::check_auto(arena, &eliminated, config)?;
    let CheckResult::Sat(model) = result else {
        return Ok(result);
    };
    let assignment = model.to_assignment();
    Ok(project_replay_build(
        arena,
        &elimination,
        assertions,
        &assignment,
    ))
}

/// **Lazy/CEGAR** EUF + arithmetic (`QF_UFLIA` / `QF_UFLRA`): the on-demand
/// counterpart of the eager [`check_with_uf_arithmetic`]. Instead of asserting
/// every same-function congruence constraint up front (the eager `O(k²)` blowup),
/// it abstracts each application to a fresh result variable, solves the abstraction
/// with the general dispatcher [`crate::check_auto`], and adds a congruence lemma
/// `(⋀ argsᵢ = argsⱼ) ⇒ resultᵢ = resultⱼ` ONLY for an application pair a candidate
/// model actually violates — re-solving until the model is functionally consistent
/// or the abstraction is UNSAT. This decides over-eager-bound instances the eager
/// route refuses, without ever feeding the downstream arithmetic solve the full
/// `O(k²)` constraint set.
///
/// SOUNDNESS is identical to the shared functional-consistency loop: the
/// abstraction is a relaxation (strictly fewer constraints), so an UNSAT
/// abstraction soundly witnesses UNSAT of the original; a functionally-consistent
/// `sat` model projects, replays against the originals, and is returned — a replay
/// failure / arith-sorted-function model that cannot be reconstructed degrades to a
/// sound `Unknown`, never a wrong `Sat`.
///
/// BOUNDEDNESS (the standing hard rule — graceful `Unknown`, never a hang/OOM):
/// every abstraction solve runs under a **shared wall-clock deadline** derived from
/// `config.timeout`; once it passes, the CEGAR loop returns `Unknown(ResourceLimit)`
/// rather than entering another (full-budget) solve. The loop itself terminates in
/// at most `O(applications²)` refinements (each lemma added once). Pathological
/// inputs (huge / deeply-nested) are rejected *before* this runs by the over-bound
/// caller's secondary admission guard, so the one eager abstraction build inside
/// cannot blow up or stack-overflow. When
/// `config.timeout` is `None` the loop is bounded only by its finite refinement
/// count (no wall-clock budget to honor — the same contract as the rest of the
/// dispatcher).
///
/// # Errors
///
/// Propagates [`SolverError`] from the dispatcher / IR builders.
pub fn check_with_uf_arithmetic_lazy(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<CheckResult, SolverError> {
    let _phase = crate::phase_breadcrumb::enter("euf:uf-arith-lazy");
    // A single shared deadline for the WHOLE CEGAR loop: without it, each round's
    // `check_auto` would honor the full `config.timeout` independently, so N rounds
    // could run N×budget (unbounded in aggregate). With it, every per-round solve
    // gets only the *remaining* budget and an exhausted deadline ends the loop with
    // a graceful `Unknown` — the loop is bounded by `config.timeout`, not a multiple.
    let deadline = config.timeout.and_then(|t| Instant::now().checked_add(t));
    let mut incremental_arith: Option<IncrementalArithDpll> = None;
    let mut incremental_assertions = 0usize;
    let mut reusable_arith_lemmas = ReusableArithLemmas::default();
    check_with_function_consistency(arena, assertions, deadline, |a, asserts| {
        if deadline.is_some() {
            let timeout = || {
                Ok(CheckResult::Unknown(UnknownReason {
                    kind: UnknownKind::Timeout,
                    detail: "lazy UF+arithmetic exhausted the configured timeout before \
                             converging"
                        .to_string(),
                }))
            };
            let Some(round_config) = crate::auto::config_with_remaining_timeout(config, deadline)
            else {
                return timeout();
            };
            let incremental = {
                let _phase = crate::phase_breadcrumb::enter("euf:round-incremental-arith");
                check_with_incremental_arith(
                    a,
                    asserts,
                    &round_config,
                    &mut incremental_arith,
                    &mut incremental_assertions,
                )
            };
            match incremental {
                Ok(result) => Ok(result),
                Err(SolverError::Unsupported(_)) => {
                    let Some(round_config) =
                        crate::auto::config_with_remaining_timeout(config, deadline)
                    else {
                        return timeout();
                    };
                    let reusing = {
                        let _phase = crate::phase_breadcrumb::enter("euf:round-arith-dpll");
                        check_with_arith_dpll_reusing_lemmas(
                            a,
                            asserts,
                            &round_config,
                            &mut reusable_arith_lemmas,
                        )
                    };
                    match reusing {
                        Ok(result) => Ok(result),
                        Err(SolverError::Unsupported(_)) => {
                            let Some(round_config) =
                                crate::auto::config_with_remaining_timeout(config, deadline)
                            else {
                                return timeout();
                            };
                            let _phase = crate::phase_breadcrumb::enter("euf:round-check-auto");
                            crate::check_auto(a, asserts, &round_config)
                        }
                        Err(error) => Err(error),
                    }
                }
                Err(error) => Err(error),
            }
        } else {
            match check_with_incremental_arith(
                a,
                asserts,
                config,
                &mut incremental_arith,
                &mut incremental_assertions,
            ) {
                Ok(result) => Ok(result),
                Err(SolverError::Unsupported(_)) => match check_with_arith_dpll_reusing_lemmas(
                    a,
                    asserts,
                    config,
                    &mut reusable_arith_lemmas,
                ) {
                    Ok(result) => Ok(result),
                    Err(SolverError::Unsupported(_)) => crate::check_auto(a, asserts, config),
                    Err(error) => Err(error),
                },
                Err(error) => Err(error),
            }
        }
    })
}

fn check_with_incremental_arith(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    solver: &mut Option<IncrementalArithDpll>,
    asserted: &mut usize,
) -> Result<CheckResult, SolverError> {
    if solver.is_none() || assertions.len() < *asserted {
        // ADR-1906's shape once more, and this one is the argument rather than
        // the counter: `IncrementalArithDpll::new` hands the abstraction
        // `None`, so the whole Boolean-skeleton build ran with no clock while
        // its caller had a real deadline three frames up. The build is the
        // phase this route is killed inside (measured 2026-09-12, `QF_UFLRA`
        // `cpachecker-induction.minepump_spec1_product56…`), so "the round
        // checks its budget before it starts" bounded nothing.
        //
        // `config.timeout` here is the round's REMAINING budget, computed by
        // `check_with_uf_arithmetic_lazy` against the loop-wide deadline, so
        // this is the same clock the rest of the round honours. `None` in,
        // `None` out — a `resource_limit`-only run reads no clock, and
        // `portfolio::stop_or_past_deadline(None)` is what the walk already
        // called.
        let deadline = config.timeout.and_then(|t| Instant::now().checked_add(t));
        *solver = Some(IncrementalArithDpll::new_within(
            arena, assertions, deadline,
        )?);
        *asserted = assertions.len();
    } else if let Some(solver) = solver.as_mut() {
        for &assertion in &assertions[*asserted..] {
            solver.assert_incremental(arena, assertion)?;
        }
        *asserted = assertions.len();
    }

    let solver = solver
        .as_mut()
        .expect("incremental arithmetic solver is initialized");
    solver.solve(arena, assertions, config)
}

/// The shared functional-consistency CEGAR loop: abstract each uninterpreted
/// application to a fresh result variable, solve the abstraction with `solve`, and
/// add a congruence lemma `(⋀ argsᵢ = argsⱼ) ⇒ freshᵢ = freshⱼ` for each
/// model-relevant equal-argument pair, to a fixpoint. Sound (the abstraction is a
/// relaxation, so its UNSAT transfers; a `sat` model is projected and replayed
/// against the originals) and terminating (finitely many application pairs; each
/// lemma added once). `solve` decides the abstracted, function-free query — a
/// bit-vector backend ([`check_qf_ufbv_lazy`]) or the arithmetic dispatcher
/// ([`check_with_uf_arithmetic`]).
// The CEGAR loop: abstract, solve, scan every application pair against the
// candidate model, add the violated congruence lemmas, repeat. Splitting it
// would put the `working` assertion vector and the `added` pair set behind an
// interface for no reader's benefit -- the same reason `check_with_nra_impl`
// carries this allow.
#[allow(clippy::too_many_lines)]
fn check_with_function_consistency<F>(
    arena: &mut TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
    mut solve: F,
) -> Result<CheckResult, SolverError>
where
    F: FnMut(&mut TermArena, &[TermId]) -> Result<CheckResult, SolverError>,
{
    let _phase = crate::phase_breadcrumb::enter("euf:fc-loop");
    let expired = || deadline.is_some_and(|deadline| Instant::now() >= deadline);
    if expired() {
        return Ok(CheckResult::Unknown(UnknownReason::interrupted(
            "lazy UF deadline expired before function abstraction",
        )));
    }
    let elim = {
        let _phase = crate::phase_breadcrumb::enter("euf:fc-abstract");
        abstract_functions(arena, assertions).map_err(map_elim_error)?
    };
    if !elim.had_functions() {
        // No uninterpreted functions: nothing to abstract, solve directly.
        return solve(arena, assertions);
    }

    // The application metadata is borrowed from `arena` (the arg slices), so
    // snapshot it into owned data before we start mutating `arena` with lemmas.
    let applications: Vec<(FuncId, Vec<TermId>, axeyum_ir::SymbolId)> = elim
        .applications()
        .into_iter()
        .map(|(func, args, fresh)| (func, args.to_vec(), fresh))
        .collect();

    // Group application indices by function, preserving discovery order.
    let mut groups: Vec<(FuncId, Vec<usize>)> = Vec::new();
    for (idx, (func, _args, _fresh)) in applications.iter().enumerate() {
        if let Some((_, members)) = groups.iter_mut().find(|(g, _)| g == func) {
            members.push(idx);
        } else {
            groups.push((*func, vec![idx]));
        }
    }

    let mut stats = FunctionConsistencyStats::new(applications.len(), &groups);
    let mut working = elim.assertions().to_vec();
    // Index pairs whose congruence lemma has already been asserted; bounds the
    // loop and prevents re-adding the same lemma.
    let mut added: HashSet<(usize, usize)> = HashSet::new();
    if expired() {
        note_fc_exit("unknown", &stats);
        return Ok(CheckResult::Unknown(stats.wrap_unknown(
            &UnknownReason::interrupted("lazy UF deadline expired before congruence pre-seeding"),
        )));
    }
    let preseeded = {
        let _phase = crate::phase_breadcrumb::enter("euf:fc-preseed");
        preseed_function_consistency_lemmas(
            arena,
            assertions,
            &applications,
            &groups,
            &mut working,
            &mut added,
        )?
    };
    stats.preseeded_lemmas = preseeded;
    stats.lemmas_added += preseeded;

    loop {
        if expired() {
            note_fc_exit("unknown", &stats);
            return Ok(CheckResult::Unknown(stats.wrap_unknown(
                &UnknownReason::interrupted("lazy UF deadline expired before a refinement round"),
            )));
        }
        stats.solve_rounds += 1;
        let round = {
            let _phase = crate::phase_breadcrumb::enter("euf:fc-round-solve");
            solve(arena, &working)?
        };
        let assignment = match round {
            // The abstraction is a relaxation; its UNSAT implies the original's.
            CheckResult::Unsat => {
                note_fc_exit("unsat", &stats);
                return Ok(CheckResult::Unsat);
            }
            CheckResult::Unknown(reason) => {
                note_fc_exit("unknown", &stats);
                return Ok(CheckResult::Unknown(stats.wrap_unknown(&reason)));
            }
            CheckResult::Sat(model) => {
                stats.record_candidate();
                model.to_assignment()
            }
        };

        // Collect every newly-relevant pair before mutating the arena, so the
        // `assignment` borrow does not collide with the IR builders.
        let mut equal_arg_lemmas: Vec<(usize, usize)> = Vec::new();
        let mut violated_lemmas: Vec<(usize, usize)> = Vec::new();
        let pair_scan = crate::phase_breadcrumb::enter("euf:fc-pair-scan");
        let mut pairs_visited = 0usize;
        for (_func, members) in &groups {
            for a in 0..members.len() {
                for b in (a + 1)..members.len() {
                    if deadline.is_some() {
                        pairs_visited += 1;
                        if pairs_visited.is_multiple_of(1024) && expired() {
                            note_fc_exit("unknown", &stats);
                            return Ok(CheckResult::Unknown(stats.wrap_unknown(
                                &UnknownReason::interrupted(
                                    "lazy UF deadline expired during pair scanning",
                                ),
                            )));
                        }
                    }
                    let i = members[a];
                    let j = members[b];
                    let (_fi, args_i, fresh_i) = &applications[i];
                    let (_fj, args_j, fresh_j) = &applications[j];
                    if args_i.len() != args_j.len() {
                        continue;
                    }
                    if added.contains(&(i, j)) {
                        continue;
                    }
                    stats.pair_checks += 1;
                    if args_tuples_equal(arena, args_i, args_j, &assignment) {
                        stats.equal_arg_pairs += 1;
                        equal_arg_lemmas.push((i, j));
                        if results_differ(&assignment, *fresh_i, *fresh_j) {
                            stats.violated_pairs += 1;
                            violated_lemmas.push((i, j));
                        }
                    }
                }
            }
        }

        drop(pair_scan);
        if expired() {
            note_fc_exit("unknown", &stats);
            return Ok(CheckResult::Unknown(stats.wrap_unknown(
                &UnknownReason::interrupted(
                    "lazy UF deadline expired before congruence refinement",
                ),
            )));
        }
        let new_lemmas = {
            let _phase = crate::phase_breadcrumb::enter("euf:fc-candidates");
            candidate_function_consistency_lemmas(
                arena,
                &applications,
                &groups,
                &added,
                equal_arg_lemmas,
                &violated_lemmas,
                &mut stats,
            )
        };

        if new_lemmas.is_empty() {
            // Model is functionally consistent: project, replay, and return.
            note_fc_exit("replay", &stats);
            let _phase = crate::phase_breadcrumb::enter("euf:fc-replay");
            let result = project_replay_build(arena, &elim, assertions, &assignment);
            return Ok(match result {
                CheckResult::Unknown(reason) => CheckResult::Unknown(stats.wrap_unknown(&reason)),
                other => other,
            });
        }

        let new_count = new_lemmas.len();
        stats.last_new_lemmas = new_count;
        stats.lemmas_added += new_count;
        let _lemma_build = crate::phase_breadcrumb::enter("euf:fc-lemma-build");
        for (i, j) in new_lemmas {
            let lemma = congruence_lemma(
                arena,
                &applications[i].1,
                &applications[j].1,
                applications[i].2,
                applications[j].2,
            )?;
            working.push(lemma);
            added.insert((i, j));
        }
    }
}

/// ADR-2035 round-distribution probe (`AXEYUM_PRESATPROBE=1`, off by default,
/// **printed and never acted on**).
///
/// [`FunctionConsistencyStats`] reaches the outside world only through
/// `wrap_unknown`, so a query the CEGAR **decides** leaves no round count behind
/// at all. That makes the committed census structurally unable to answer the
/// question a round cap has to answer — *what does truncating the loop cost on
/// files that currently decide?* — because its denominator is the unknown half
/// of the population. This emits one line at each of the loop's three exits, so
/// the denominator is the whole of it.
fn note_fc_exit(exit: &str, stats: &FunctionConsistencyStats) {
    if crate::dpll_lia::pre_sat_probe_enabled() {
        eprintln!(
            "FCPROBE exit={exit} solve_rounds={} lemmas_added={} violated_pairs={}",
            stats.solve_rounds, stats.lemmas_added, stats.violated_pairs
        );
    }
}

/// Per-round ceiling on the lazy function-consistency lemma batch, or `None`
/// (uncapped — the shipped behaviour) when the lever is not set.
///
/// ONE BINARY, TWO ENV VALUES. `AXEYUM_FC_LEMMA_BATCH_CAP=<n>`; **unset is the
/// shipped arm**. Fails CLOSED: unset, empty, non-numeric, or `0` all return
/// `None` and leave the batch uncapped, so a silently ignored or mistyped value
/// measures the shipped arm rather than a half-applied one.
///
/// [ADR-2020] recorded that no cap exists and that neither
/// [`MAX_PRESEEDED_FUNCTION_CONSISTENCY_LEMMAS`] nor
/// [`MAX_POST_CANDIDATE_SIBLING_LEMMAS`] bounds this path. The narrow
/// "violated-pairs-only" policy is already closed (`42fc03e6e` measured and
/// rejected it); a CAP is a different lever, and this is it.
pub(crate) fn function_consistency_lemma_batch_cap() -> Option<usize> {
    static CAP: std::sync::OnceLock<Option<usize>> = std::sync::OnceLock::new();
    *CAP.get_or_init(|| {
        parse_function_consistency_lemma_batch_cap(
            std::env::var("AXEYUM_FC_LEMMA_BATCH_CAP").ok().as_deref(),
        )
    })
}

/// The cap's PARSE, split from the env lookup so the fail-closed guard is a pure
/// unit test. A `OnceLock`-backed reader resolves once per process, so a test
/// that sets the variable after any other test has already read it measures the
/// wrong arm and still passes — which is a guard that cannot fail.
pub(crate) fn parse_function_consistency_lemma_batch_cap(raw: Option<&str>) -> Option<usize> {
    raw?.trim().parse::<usize>().ok().filter(|cap| *cap > 0)
}

/// Chooses this round's congruence-lemma batch from the equal-argument pairs.
///
/// # ADR-2030, defect 2
///
/// Uncapped (`cap == None`, the shipped behaviour) this emits **every**
/// equal-argument pair the moment **any** pair is violated — which is why
/// `lemmas_added == equal_arg_pairs` on all 31 CEGAR stat lines in the committed
/// census, with the ratio to the pairs actually violated reaching **1,555x**
/// (8 violated -> 12,440 lemmas on `javafe.ast.StandardPrettyPrint.322`).
///
/// With a cap, the **violated** pairs are queued FIRST — they are the ones the
/// candidate model demonstrably breaks — and the remaining equal-argument pairs
/// fill the batch up to the cap. The rest are simply not emitted this round;
/// they are **not** marked `added` by the caller, so they remain available to
/// the next one.
///
/// # Soundness
///
/// A congruence lemma is a VALID implication of the input under every
/// interpretation, so emitting fewer per round can never make a refutation
/// unsound — only slower. Termination is unaffected: every round that emits a
/// lemma marks its pair `added`, and the pair set is finite.
///
/// `queued` is threaded through so the sibling pass below sees the same
/// dedup set it always did.
fn select_function_consistency_batch(
    equal_arg_lemmas: Vec<(usize, usize)>,
    violated_lemmas: &[(usize, usize)],
    cap: Option<usize>,
    queued: &mut HashSet<(usize, usize)>,
) -> Vec<(usize, usize)> {
    let mut lemmas = Vec::new();
    if cap.is_some() {
        for &pair in violated_lemmas {
            if cap.is_some_and(|cap| lemmas.len() >= cap) {
                break;
            }
            if queued.insert(pair) {
                lemmas.push(pair);
            }
        }
    }
    for pair in equal_arg_lemmas {
        if cap.is_some_and(|cap| lemmas.len() >= cap) {
            break;
        }
        if queued.insert(pair) {
            lemmas.push(pair);
        }
    }
    lemmas
}

fn candidate_function_consistency_lemmas(
    arena: &TermArena,
    applications: &[(FuncId, Vec<TermId>, SymbolId)],
    groups: &[(FuncId, Vec<usize>)],
    added: &HashSet<(usize, usize)>,
    equal_arg_lemmas: Vec<(usize, usize)>,
    violated_lemmas: &[(usize, usize)],
    stats: &mut FunctionConsistencyStats,
) -> Vec<(usize, usize)> {
    if violated_lemmas.is_empty() {
        return Vec::new();
    }

    let mut queued = HashSet::new();
    let mut lemmas = select_function_consistency_batch(
        equal_arg_lemmas,
        violated_lemmas,
        function_consistency_lemma_batch_cap(),
        &mut queued,
    );
    let sibling_lemmas = post_candidate_unary_int_sibling_lemmas(
        arena,
        applications,
        groups,
        violated_lemmas,
        added,
        &mut queued,
    );
    stats.sibling_lemmas += sibling_lemmas.len();
    lemmas.extend(sibling_lemmas);
    lemmas
}

#[derive(Debug, Clone)]
struct FunctionConsistencyStats {
    started: Instant,
    applications: usize,
    function_groups: usize,
    potential_pairs: usize,
    solve_rounds: usize,
    sat_candidates: usize,
    first_candidate_ms: Option<u128>,
    last_candidate_ms: Option<u128>,
    pair_checks: usize,
    equal_arg_pairs: usize,
    violated_pairs: usize,
    preseeded_lemmas: usize,
    sibling_lemmas: usize,
    lemmas_added: usize,
    last_new_lemmas: usize,
}

impl FunctionConsistencyStats {
    fn new(applications: usize, groups: &[(FuncId, Vec<usize>)]) -> Self {
        let potential_pairs = groups.iter().fold(0usize, |acc, (_func, members)| {
            let pairs = members
                .len()
                .saturating_mul(members.len().saturating_sub(1))
                / 2;
            acc.saturating_add(pairs)
        });
        Self {
            started: Instant::now(),
            applications,
            function_groups: groups.len(),
            potential_pairs,
            solve_rounds: 0,
            sat_candidates: 0,
            first_candidate_ms: None,
            last_candidate_ms: None,
            pair_checks: 0,
            equal_arg_pairs: 0,
            violated_pairs: 0,
            preseeded_lemmas: 0,
            sibling_lemmas: 0,
            lemmas_added: 0,
            last_new_lemmas: 0,
        }
    }

    fn record_candidate(&mut self) {
        let elapsed_ms = self.started.elapsed().as_millis();
        self.sat_candidates += 1;
        self.first_candidate_ms.get_or_insert(elapsed_ms);
        self.last_candidate_ms = Some(elapsed_ms);
    }

    fn summary(&self) -> String {
        format!(
            "applications={}, function_groups={}, potential_pairs={}, solve_rounds={}, \
             elapsed_ms={}, sat_candidates={}, first_candidate_ms={}, \
             last_candidate_ms={}, pair_checks={}, equal_arg_pairs={}, violated_pairs={}, \
             preseeded_lemmas={}, sibling_lemmas={}, lemmas_added={}, last_new_lemmas={}, \
             lemma_batch_cap={}",
            self.applications,
            self.function_groups,
            self.potential_pairs,
            self.solve_rounds,
            self.started.elapsed().as_millis(),
            self.sat_candidates,
            optional_ms(self.first_candidate_ms),
            optional_ms(self.last_candidate_ms),
            self.pair_checks,
            self.equal_arg_pairs,
            self.violated_pairs,
            self.preseeded_lemmas,
            self.sibling_lemmas,
            self.lemmas_added,
            self.last_new_lemmas,
            // The EFFECTIVE cap, so the arm is visible by mechanism: a variable
            // that was ignored, mistyped, or zero prints `off`, which is the
            // shipped value, rather than the value the runner believed it set.
            function_consistency_lemma_batch_cap()
                .map_or_else(|| "off".to_owned(), |cap| cap.to_string())
        )
    }

    fn wrap_unknown(&self, reason: &UnknownReason) -> UnknownReason {
        UnknownReason {
            kind: reason.kind,
            detail: format!(
                "lazy function-consistency CEGAR inconclusive ({}): {}",
                self.summary(),
                reason.detail
            ),
        }
    }
}

fn optional_ms(value: Option<u128>) -> String {
    value.map_or_else(|| "none".to_string(), |ms| ms.to_string())
}

#[derive(Debug, Clone, Copy, Default)]
struct IntBounds {
    lower: Option<i128>,
    upper: Option<i128>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct AffineIntExpr {
    coeffs: BTreeMap<SymbolId, i128>,
    constant: i128,
}

impl AffineIntExpr {
    fn zero() -> Self {
        Self {
            coeffs: BTreeMap::new(),
            constant: 0,
        }
    }

    fn constant(value: i128) -> Self {
        Self {
            coeffs: BTreeMap::new(),
            constant: value,
        }
    }

    fn symbol(symbol: SymbolId) -> Self {
        let mut coeffs = BTreeMap::new();
        coeffs.insert(symbol, 1);
        Self {
            coeffs,
            constant: 0,
        }
    }

    fn add(mut self, rhs: &Self) -> Option<Self> {
        self.constant = self.constant.checked_add(rhs.constant)?;
        for (&symbol, &coeff) in &rhs.coeffs {
            let next = self
                .coeffs
                .get(&symbol)
                .copied()
                .unwrap_or(0)
                .checked_add(coeff)?;
            if next == 0 {
                self.coeffs.remove(&symbol);
            } else {
                self.coeffs.insert(symbol, next);
            }
        }
        Some(self)
    }

    fn sub(self, rhs: &Self) -> Option<Self> {
        self.add(&rhs.clone().scale(-1)?)
    }

    fn scale(mut self, scalar: i128) -> Option<Self> {
        if scalar == 0 {
            return Some(Self::zero());
        }
        self.constant = self.constant.checked_mul(scalar)?;
        let mut scaled = BTreeMap::new();
        for (symbol, coeff) in self.coeffs {
            let next = coeff.checked_mul(scalar)?;
            if next != 0 {
                scaled.insert(symbol, next);
            }
        }
        self.coeffs = scaled;
        Some(self)
    }

    fn negated(&self) -> Option<Self> {
        self.clone().scale(-1)
    }

    fn solve_one_unassigned(&self, assignment: &Assignment) -> Option<(SymbolId, i128)> {
        let mut residual = self.constant;
        let mut unassigned: Option<(SymbolId, i128)> = None;
        for (&symbol, &coeff) in &self.coeffs {
            match assignment.get(symbol) {
                Some(Value::Int(value)) => {
                    residual = residual.checked_add(coeff.checked_mul(value)?)?;
                }
                Some(_) => return None,
                None => {
                    if unassigned.replace((symbol, coeff)).is_some() {
                        return None;
                    }
                }
            }
        }

        let (symbol, coeff) = unassigned?;
        let numerator = residual.checked_neg()?;
        if numerator.checked_rem(coeff)? != 0 {
            return None;
        }
        Some((symbol, numerator.checked_div(coeff)?))
    }
}

fn preseed_function_consistency_lemmas(
    arena: &mut TermArena,
    assertions: &[TermId],
    applications: &[(FuncId, Vec<TermId>, SymbolId)],
    groups: &[(FuncId, Vec<usize>)],
    working: &mut Vec<TermId>,
    added: &mut HashSet<(usize, usize)>,
) -> Result<usize, SolverError> {
    let fixed = fixed_int_assignment_from_top_level_assertions(arena, assertions);
    let mut count = 0usize;
    for (_func, members) in groups {
        for a in 0..members.len() {
            for b in (a + 1)..members.len() {
                if count >= MAX_PRESEEDED_FUNCTION_CONSISTENCY_LEMMAS {
                    return Ok(count);
                }
                let i = members[a];
                let j = members[b];
                if added.contains(&(i, j)) {
                    continue;
                }
                let (_fi, args_i, fresh_i) = &applications[i];
                let (_fj, args_j, fresh_j) = &applications[j];
                if args_i.len() != args_j.len() {
                    continue;
                }
                if !args_tuples_equal_under_fixed_assignment(arena, args_i, args_j, &fixed) {
                    continue;
                }
                let lemma = congruence_lemma(arena, args_i, args_j, *fresh_i, *fresh_j)?;
                working.push(lemma);
                added.insert((i, j));
                count += 1;
            }
        }
    }
    Ok(count)
}

fn post_candidate_unary_int_sibling_lemmas(
    arena: &TermArena,
    applications: &[(FuncId, Vec<TermId>, SymbolId)],
    groups: &[(FuncId, Vec<usize>)],
    violated: &[(usize, usize)],
    added: &HashSet<(usize, usize)>,
    queued: &mut HashSet<(usize, usize)>,
) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    for &(i, j) in violated {
        let Some(dynamic_idx) = unary_int_dynamic_app_for_pair(arena, applications, i, j) else {
            continue;
        };
        let Some((_, members)) = groups
            .iter()
            .find(|(_func, members)| members.contains(&dynamic_idx))
        else {
            continue;
        };
        for &sibling_idx in members {
            if sibling_idx == dynamic_idx
                || !is_unary_int_const_app(arena, &applications[sibling_idx])
            {
                continue;
            }
            let pair = normalized_pair(dynamic_idx, sibling_idx);
            if added.contains(&pair) || !queued.insert(pair) {
                continue;
            }
            out.push(pair);
            if out.len() >= MAX_POST_CANDIDATE_SIBLING_LEMMAS {
                return out;
            }
        }
    }
    out
}

fn unary_int_dynamic_app_for_pair(
    arena: &TermArena,
    applications: &[(FuncId, Vec<TermId>, SymbolId)],
    lhs_idx: usize,
    rhs_idx: usize,
) -> Option<usize> {
    let lhs = applications.get(lhs_idx)?;
    let rhs = applications.get(rhs_idx)?;
    if lhs.1.len() != 1 || rhs.1.len() != 1 {
        return None;
    }
    let lhs_arg = lhs.1[0];
    let rhs_arg = rhs.1[0];
    if arena.sort_of(lhs_arg) != Sort::Int || arena.sort_of(rhs_arg) != Sort::Int {
        return None;
    }
    match (
        int_const(arena, lhs_arg).is_some(),
        int_const(arena, rhs_arg).is_some(),
    ) {
        (false, true) => Some(lhs_idx),
        (true, false) => Some(rhs_idx),
        _ => None,
    }
}

fn is_unary_int_const_app(
    arena: &TermArena,
    application: &(FuncId, Vec<TermId>, SymbolId),
) -> bool {
    application.1.len() == 1
        && arena.sort_of(application.1[0]) == Sort::Int
        && int_const(arena, application.1[0]).is_some()
}

fn normalized_pair(lhs: usize, rhs: usize) -> (usize, usize) {
    if lhs <= rhs { (lhs, rhs) } else { (rhs, lhs) }
}

fn fixed_int_assignment_from_top_level_assertions(
    arena: &TermArena,
    assertions: &[TermId],
) -> Assignment {
    let mut bounds = BTreeMap::<SymbolId, IntBounds>::new();
    let mut affine_le = BTreeSet::<AffineIntExpr>::new();
    let mut affine_equalities = BTreeSet::<AffineIntExpr>::new();
    for &assertion in assertions {
        collect_top_level_int_bound(arena, assertion, &mut bounds);
        collect_top_level_affine_constraint(
            arena,
            assertion,
            &mut affine_le,
            &mut affine_equalities,
        );
    }

    for expr in &affine_le {
        if let Some(negated) = expr.negated()
            && affine_le.contains(&negated)
        {
            affine_equalities.insert(expr.clone());
        }
    }

    let mut assignment = Assignment::new();
    for (symbol, bound) in bounds {
        if let (Some(lower), Some(upper)) = (bound.lower, bound.upper)
            && lower == upper
        {
            assignment.set(symbol, Value::Int(lower));
        }
    }
    close_fixed_assignment_with_affine_equalities(&mut assignment, &affine_equalities);
    assignment
}

fn collect_top_level_affine_constraint(
    arena: &TermArena,
    assertion: TermId,
    le_constraints: &mut BTreeSet<AffineIntExpr>,
    equalities: &mut BTreeSet<AffineIntExpr>,
) {
    let TermNode::App { op, args } = arena.node(assertion) else {
        return;
    };
    if args.len() != 2 {
        return;
    }

    let left = args[0];
    let right = args[1];
    match op {
        Op::Eq => {
            if let Some(expr) = affine_int_difference(arena, left, right) {
                equalities.insert(expr);
            }
        }
        Op::IntLe => {
            if let Some(expr) = affine_int_difference(arena, left, right) {
                le_constraints.insert(expr);
            }
        }
        Op::IntGe => {
            if let Some(expr) = affine_int_difference(arena, right, left) {
                le_constraints.insert(expr);
            }
        }
        _ => {}
    }
}

fn close_fixed_assignment_with_affine_equalities(
    assignment: &mut Assignment,
    equalities: &BTreeSet<AffineIntExpr>,
) {
    loop {
        let mut changed = false;
        for equality in equalities {
            let Some((symbol, value)) = equality.solve_one_unassigned(assignment) else {
                continue;
            };
            match assignment.get(symbol) {
                Some(Value::Int(existing)) if existing == value => {}
                Some(_) => {}
                None => {
                    assignment.set(symbol, Value::Int(value));
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
}

fn affine_int_difference(arena: &TermArena, left: TermId, right: TermId) -> Option<AffineIntExpr> {
    linear_int_expr(arena, left)?.sub(&linear_int_expr(arena, right)?)
}

fn linear_int_expr(arena: &TermArena, term: TermId) -> Option<AffineIntExpr> {
    if arena.sort_of(term) != Sort::Int {
        return None;
    }
    match arena.node(term) {
        TermNode::IntConst(value) => Some(AffineIntExpr::constant(*value)),
        TermNode::Symbol(symbol) if arena.symbol(*symbol).1 == Sort::Int => {
            Some(AffineIntExpr::symbol(*symbol))
        }
        TermNode::App {
            op: Op::IntNeg | Op::IntSub,
            args,
        } if args.len() == 1 => linear_int_expr(arena, args[0])?.scale(-1),
        TermNode::App {
            op: Op::IntAdd,
            args,
        } if !args.is_empty() => {
            let mut acc = AffineIntExpr::zero();
            for &arg in args {
                acc = acc.add(&linear_int_expr(arena, arg)?)?;
            }
            Some(acc)
        }
        TermNode::App {
            op: Op::IntSub,
            args,
        } if !args.is_empty() => {
            let mut acc = linear_int_expr(arena, args[0])?;
            for &arg in &args[1..] {
                acc = acc.sub(&linear_int_expr(arena, arg)?)?;
            }
            Some(acc)
        }
        TermNode::App {
            op: Op::IntMul,
            args,
        } if !args.is_empty() => linear_int_product(arena, args),
        _ => None,
    }
}

fn linear_int_product(arena: &TermArena, args: &[TermId]) -> Option<AffineIntExpr> {
    let mut scalar = 1i128;
    let mut nonconstant = None;
    for &arg in args {
        if let Some(value) = constant_int_expr(arena, arg) {
            scalar = scalar.checked_mul(value)?;
            continue;
        }
        if nonconstant.replace(linear_int_expr(arena, arg)?).is_some() {
            return None;
        }
    }
    nonconstant
        .unwrap_or_else(|| AffineIntExpr::constant(1))
        .scale(scalar)
}

fn constant_int_expr(arena: &TermArena, term: TermId) -> Option<i128> {
    if arena.sort_of(term) != Sort::Int {
        return None;
    }
    match arena.node(term) {
        TermNode::IntConst(value) => Some(*value),
        TermNode::App {
            op: Op::IntNeg | Op::IntSub,
            args,
        } if args.len() == 1 => constant_int_expr(arena, args[0])?.checked_neg(),
        TermNode::App {
            op: Op::IntAdd,
            args,
        } if !args.is_empty() => {
            let mut acc = 0i128;
            for &arg in args {
                acc = acc.checked_add(constant_int_expr(arena, arg)?)?;
            }
            Some(acc)
        }
        TermNode::App {
            op: Op::IntSub,
            args,
        } if !args.is_empty() => {
            let mut acc = constant_int_expr(arena, args[0])?;
            for &arg in &args[1..] {
                acc = acc.checked_sub(constant_int_expr(arena, arg)?)?;
            }
            Some(acc)
        }
        TermNode::App {
            op: Op::IntMul,
            args,
        } if !args.is_empty() => {
            let mut acc = 1i128;
            for &arg in args {
                acc = acc.checked_mul(constant_int_expr(arena, arg)?)?;
            }
            Some(acc)
        }
        _ => None,
    }
}

fn collect_top_level_int_bound(
    arena: &TermArena,
    assertion: TermId,
    bounds: &mut BTreeMap<SymbolId, IntBounds>,
) {
    let TermNode::App { op, args } = arena.node(assertion) else {
        return;
    };
    if args.len() != 2 {
        return;
    }

    let left = args[0];
    let right = args[1];
    match op {
        Op::Eq => {
            if let Some((symbol, value)) = int_symbol_const_pair(arena, left, right) {
                tighten_lower(bounds, symbol, value);
                tighten_upper(bounds, symbol, value);
            }
        }
        Op::IntLe => {
            record_int_le_bound(arena, left, right, bounds);
        }
        Op::IntGe => {
            record_int_le_bound(arena, right, left, bounds);
        }
        Op::IntLt => {
            if let Some((symbol, value)) = ordered_int_symbol_const_pair(arena, left, right) {
                if let Some(upper) = value.checked_sub(1) {
                    tighten_upper(bounds, symbol, upper);
                }
            } else if let Some((symbol, value)) = ordered_int_symbol_const_pair(arena, right, left)
                && let Some(lower) = value.checked_add(1)
            {
                tighten_lower(bounds, symbol, lower);
            }
        }
        Op::IntGt => {
            if let Some((symbol, value)) = ordered_int_symbol_const_pair(arena, left, right) {
                if let Some(lower) = value.checked_add(1) {
                    tighten_lower(bounds, symbol, lower);
                }
            } else if let Some((symbol, value)) = ordered_int_symbol_const_pair(arena, right, left)
                && let Some(upper) = value.checked_sub(1)
            {
                tighten_upper(bounds, symbol, upper);
            }
        }
        _ => {}
    }
}

fn record_int_le_bound(
    arena: &TermArena,
    left: TermId,
    right: TermId,
    bounds: &mut BTreeMap<SymbolId, IntBounds>,
) {
    if let Some((symbol, value)) = ordered_int_symbol_const_pair(arena, left, right) {
        tighten_upper(bounds, symbol, value);
    } else if let Some((symbol, value)) = ordered_int_symbol_const_pair(arena, right, left) {
        tighten_lower(bounds, symbol, value);
    }
}

fn int_symbol_const_pair(
    arena: &TermArena,
    left: TermId,
    right: TermId,
) -> Option<(SymbolId, i128)> {
    if let (Some(symbol), Some(value)) = (int_symbol(arena, left), int_const(arena, right)) {
        Some((symbol, value))
    } else if let (Some(symbol), Some(value)) = (int_symbol(arena, right), int_const(arena, left)) {
        Some((symbol, value))
    } else {
        None
    }
}

fn ordered_int_symbol_const_pair(
    arena: &TermArena,
    symbol_term: TermId,
    const_term: TermId,
) -> Option<(SymbolId, i128)> {
    Some((
        int_symbol(arena, symbol_term)?,
        int_const(arena, const_term)?,
    ))
}

fn int_symbol(arena: &TermArena, term: TermId) -> Option<SymbolId> {
    let TermNode::Symbol(symbol) = arena.node(term) else {
        return None;
    };
    if arena.symbol(*symbol).1 == Sort::Int {
        Some(*symbol)
    } else {
        None
    }
}

fn int_const(arena: &TermArena, term: TermId) -> Option<i128> {
    let TermNode::IntConst(value) = arena.node(term) else {
        return None;
    };
    Some(*value)
}

fn tighten_lower(bounds: &mut BTreeMap<SymbolId, IntBounds>, symbol: SymbolId, value: i128) {
    let entry = bounds.entry(symbol).or_default();
    entry.lower = Some(entry.lower.map_or(value, |old| old.max(value)));
}

fn tighten_upper(bounds: &mut BTreeMap<SymbolId, IntBounds>, symbol: SymbolId, value: i128) {
    let entry = bounds.entry(symbol).or_default();
    entry.upper = Some(entry.upper.map_or(value, |old| old.min(value)));
}

fn args_tuples_equal_under_fixed_assignment(
    arena: &TermArena,
    args_i: &[TermId],
    args_j: &[TermId],
    fixed: &Assignment,
) -> bool {
    for (&a, &b) in args_i.iter().zip(args_j) {
        if a == b {
            continue;
        }
        match (eval(arena, a, fixed), eval(arena, b, fixed)) {
            (Ok(va), Ok(vb)) if va == vb => {}
            _ => return false,
        }
    }
    true
}

/// Whether every argument of two applications evaluates to the **same value** under
/// `assignment`. Compares whole [`Value`]s (works for `Int`/`Real` too, unlike
/// `scalar_code`, which only encodes finite scalars).
///
/// If an argument cannot be evaluated — e.g. it references a symbol the abstracted
/// model left unconstrained (the arg appears only inside abstracted applications, so
/// nothing pins it) — the pair is treated as **not provably equal**, so no
/// functional-consistency lemma is added. This is sound (a lemma is only ever added
/// for genuinely equal argument tuples) and graceful (never an error); it can leave
/// a `sat`/`unknown` where a value-dependent congruence would refute, which the
/// `sat`-model replay / arithmetic-`Unknown` guard then handles.
fn args_tuples_equal(
    arena: &TermArena,
    args_i: &[TermId],
    args_j: &[TermId],
    assignment: &Assignment,
) -> bool {
    for (&a, &b) in args_i.iter().zip(args_j) {
        match (eval(arena, a, assignment), eval(arena, b, assignment)) {
            (Ok(va), Ok(vb)) if va == vb => {}
            _ => return false,
        }
    }
    true
}

/// Whether the two fresh result symbols hold different values under `assignment`
/// (an unassigned symbol is treated as a non-match, conservatively no
/// violation).
fn results_differ(
    assignment: &Assignment,
    fresh_i: axeyum_ir::SymbolId,
    fresh_j: axeyum_ir::SymbolId,
) -> bool {
    match (assignment.get(fresh_i), assignment.get(fresh_j)) {
        (Some(vi), Some(vj)) => vi != vj,
        _ => false,
    }
}

/// Builds the functional-consistency lemma
/// `(⋀_k args_i[k] = args_j[k]) => (fresh_i = fresh_j)` over the fresh result
/// symbols of two same-function applications.
///
/// # Errors
///
/// Returns [`SolverError::Backend`] if an IR builder fails.
fn congruence_lemma(
    arena: &mut TermArena,
    args_i: &[TermId],
    args_j: &[TermId],
    fresh_i: axeyum_ir::SymbolId,
    fresh_j: axeyum_ir::SymbolId,
) -> Result<TermId, SolverError> {
    let mut same_args: Option<TermId> = None;
    for (&a, &b) in args_i.iter().zip(args_j) {
        let eq = arena.eq(a, b).map_err(|error| {
            SolverError::Backend(format!("lazy congruence build failed: {error}"))
        })?;
        same_args = Some(match same_args {
            Some(acc) => arena
                .and(acc, eq)
                .map_err(|e| SolverError::Backend(format!("lazy congruence build failed: {e}")))?,
            None => eq,
        });
    }
    let var_i = arena.var(fresh_i);
    let var_j = arena.var(fresh_j);
    let same_result = arena
        .eq(var_i, var_j)
        .map_err(|error| SolverError::Backend(format!("lazy congruence build failed: {error}")))?;
    match same_args {
        Some(guard) => arena.implies(guard, same_result).map_err(|error| {
            SolverError::Backend(format!("lazy congruence build failed: {error}"))
        }),
        // A zero-arity application has a single tuple, so distinct applications
        // of it cannot both exist; defensively, assert equality unguarded.
        None => Ok(same_result),
    }
}

fn map_elim_error(error: FuncElimError) -> SolverError {
    match error {
        FuncElimError::Unsupported(what) => SolverError::Unsupported(what),
        FuncElimError::Ir(inner) => SolverError::Backend(inner.to_string()),
    }
}

// ===========================================================================
// Eager Ackermann UF-elimination UNSAT CERTIFICATE (narrows the
// `TrustId::Ackermann` hole for the eager-elimination UNSAT sub-case).
// ===========================================================================
//
// [`check_with_function_elimination`] reaches a TRUSTED `Unsat` for a `QF_UFBV`
// query: it eagerly Ackermann-eliminates the uninterpreted functions
// ([`eliminate_functions`]) to a pure `QF_BV` formula and refutes that. The
// `QF_BV` layer already carries DRAT (`export_qf_bv_unsat_proof` → `check_drat`),
// but the Int/UF→BV *reduction* — that the eliminated formula is a SOUND
// relaxation of the original UF formula — is the `Ackermann` trust hole.
//
// SOUNDNESS DIRECTION (why `QF_BV`-UNSAT ⇒ UF-UNSAT). `eliminate_functions`
// replaces every distinct application `f(a⃗)` by a fresh variable `v_{f(a⃗)}`
// (consistently: identical applications intern to one var) and, for every pair
// of same-`f` applications, appends the **congruence constraint**
// `(⋀ᵢ aᵢ = bᵢ) ⇒ (v_{f(a⃗)} = v_{f(b⃗)})`. Each such constraint is a VALID
// consequence of the semantics of an uninterpreted function (`f` is a function:
// equal arguments force equal results). Therefore EVERY model `M` of the
// original UF formula extends to a model of the eliminated `QF_BV` formula
// (interpret each `v_{f(a⃗)}` as `f^M(a⃗^M)`; the rewritten originals hold because
// the substitution is faithful, and every congruence constraint holds because
// `f^M` is a genuine function). So the eliminated formula is a sound
// over-approximation (relaxation): if it is UNSAT, the original has no model
// either. The congruence set being the FULL pairwise set is what we re-derive;
// note that for the UNSAT direction even a *subset* would remain sound (fewer
// constraints only enlarge the model set), so we never risk an unsound UNSAT by
// the congruence accounting — the witness simply confirms each appended
// constraint is a real, valid congruence (no spurious extra assertion that could
// make a satisfiable formula look UNSAT).
//
// The certificate makes this reduction INDEPENDENTLY RE-CHECKABLE. `recheck`
// re-runs the deterministic elimination on the ORIGINAL assertions, structurally
// re-derives the congruence set from the discovered application pairs and
// confirms the eliminated formula is exactly `rewritten-originals ++
// pairwise-congruence` (so it IS a sound relaxation, witnessed — not asserted),
// re-bit-blasts that eliminated formula to CNF and confirms the stored DIMACS is
// byte-identical (the DRAT refutes precisely the CNF of the re-derived eliminated
// formula), and re-runs `check_drat` over the stored DIMACS/DRAT. Trusting
// nothing the emitter computed.

/// A re-checkable certificate that a `QF_UFBV` query is `Unsat` via **eager
/// Ackermann UF-elimination**: the bit-blasted-CNF DRAT refutation of the
/// (deterministically) function-eliminated formula, plus the witnessed shape of
/// the elimination (the per-function congruence-pair counts) so the reduction
/// can be re-derived and confirmed. See [`AckermannUnsatCertificate::recheck`].
#[derive(Debug, Clone)]
pub struct AckermannUnsatCertificate {
    /// Per-function congruence-pair counts `(func, pairs)` in discovery order:
    /// `pairs = k·(k−1)/2` for a function with `k` distinct applications. Purely
    /// descriptive (re-derived and confirmed by `recheck`); records the witnessed
    /// shape of the Ackermann expansion this certificate stands for.
    congruence_pairs_per_func: Vec<(FuncId, usize)>,
    /// Total appended congruence constraints (`Σ pairs`): the size of the
    /// valid-consequence set the eliminated formula adds over the rewritten
    /// originals. Re-derived and confirmed by `recheck`.
    congruence_constraint_count: usize,
    /// DRAT (+ DIMACS) refutation of the bit-blasted, function-eliminated `QF_BV`
    /// CNF, independently re-checkable by `check_drat`.
    bv_proof: crate::proof::UnsatProof,
}

impl AckermannUnsatCertificate {
    /// The per-function congruence-pair counts `(func, pairs)`, in discovery order.
    #[must_use]
    pub fn congruence_pairs_per_func(&self) -> &[(FuncId, usize)] {
        &self.congruence_pairs_per_func
    }

    /// The total number of appended congruence constraints.
    #[must_use]
    pub fn congruence_constraint_count(&self) -> usize {
        self.congruence_constraint_count
    }

    /// The bit-blasted-CNF DRAT certificate of the function-eliminated formula.
    #[must_use]
    pub fn bv_proof(&self) -> &crate::proof::UnsatProof {
        &self.bv_proof
    }

    /// **Independently re-validates** the whole eager-Ackermann reduction plus the
    /// BV refutation, from the ORIGINAL `assertions` and this certificate's stored
    /// data, trusting nothing the emitter computed:
    ///
    ///  1. re-runs the deterministic [`eliminate_functions`] on `assertions`;
    ///  2. **witnesses that the function abstraction is faithful** by
    ///     interpreting the originals and their abstraction under sampled
    ///     concrete assignments
    ///     ([`witness_function_abstraction`], ADR-1721 §7) — an INDEPENDENT
    ///     reference, unlike steps 3-5, which re-derive;
    ///  3. structurally re-derives the pairwise congruence set from the discovered
    ///     application pairs and confirms the eliminated formula is *exactly*
    ///     `rewritten-originals ++ that-congruence-set` (so each appended assertion
    ///     is a VALID UF congruence consequence — the eliminated formula is a sound
    ///     relaxation, witnessed) and that the recorded pair counts match;
    ///  4. re-bit-blasts the re-derived eliminated formula and confirms the stored
    ///     DIMACS is byte-identical (the DRAT refutes precisely *this* CNF);
    ///  5. re-runs `check_drat` (RUP/RAT) over the stored DIMACS/DRAT.
    ///
    /// Returns `Ok(true)` only when all five hold. With the abstraction witnessed
    /// (2), the reduction re-derived (3,4) and the refutation re-checked (5),
    /// `QF_BV`-UNSAT ⇒ UF-UNSAT, so this
    /// `Unsat` carries no residual `Ackermann` trust. A `false`/`Err` means the
    /// certificate does not establish the `Unsat` and must not be trusted.
    ///
    /// # Errors
    ///
    /// Returns [`SolverError`] if the elimination/bit-blast fails or the stored
    /// DRAT/DIMACS is unparseable.
    pub fn recheck(&self, arena: &TermArena, assertions: &[TermId]) -> Result<bool, SolverError> {
        // (1) Re-run the deterministic elimination on a scratch copy of the
        //     ORIGINAL assertions. We trust nothing the emitter stored: the
        //     eliminated formula and its blast are recomputed here.
        let mut scratch = arena.clone();
        let Ok(elim) = eliminate_functions(&mut scratch, assertions) else {
            return Ok(false);
        };
        if !elim.had_functions() {
            // No applications: nothing was Ackermann-eliminated, so there is no
            // eager-Ackermann reduction for this certificate to stand for.
            return Ok(false);
        }

        // (2) Witness that the ABSTRACTION is faithful (ADR-1721 §7). Steps 3-5
        //     re-derive: they re-run the same producer and compare the results,
        //     which proves determinism and not faithfulness, so a stably-wrong
        //     abstraction survives all three -- `trust.rs` names this in its own
        //     words against a real shipped wrong-`unsat`. This step does not
        //     re-run the transform. It interprets the ORIGINAL, function-applying
        //     assertions with the ground evaluator's `Op::Apply` semantics over a
        //     genuine `FuncValue`, and the abstraction with each fresh symbol
        //     bound to what that same interpretation returns at the application's
        //     evaluated arguments, and compares the values.
        //
        //     A DISAGREEMENT is a hard reject, and so is an UNNAMED
        //     APPLICATION. The second is not decoration: measured here on
        //     2026-09-07, with `eliminate_functions` mutated so every
        //     application of one function shares one fresh symbol, the
        //     SATISFIABLE `f(a) = 1 ∧ f(b) = 2` becomes a wrong `unsat` and this
        //     `recheck` returned `Ok(true)` over it with the value comparison
        //     ALREADY in place -- the two sides are compared as Booleans, and
        //     `f(b) = 2` and `f(a) = 2` are both simply `false` at almost every
        //     sample. Agreement on `false` is not agreement. The structural
        //     count does not depend on luck: a merged or dropped application
        //     leaves an original `Op::Apply` with no entry at its arguments.
        //
        //     An *unavailable* sample (a sort the sampler cannot build -- this
        //     witness covers `Bool` and `BitVec` up to 128 bits, which is what
        //     `QF_UFBV` produces) is NOT a reject: it is a coverage hole, and
        //     failing on it would decline certificates this step simply cannot
        //     speak about. So the condition names the two findings rather than
        //     using `!is_faithful()`, which also fires on `compared == 0`.
        //
        //     Sampled, so `TrustId::Ackermann` stays uncertified: evidence, not
        //     proof.
        let witness = witness_function_abstraction(
            &scratch,
            assertions,
            &elim,
            FUNCTION_ABSTRACTION_WITNESS_SAMPLES,
        );
        if witness.disagreement.is_some() || witness.unnamed_applications > 0 {
            return Ok(false);
        }

        // (3) Structurally re-derive the pairwise congruence set and confirm the
        //     eliminated formula is exactly `abstraction ++ congruence`.
        let Some((rederived, per_func)) = rederive_congruence(&mut scratch, &elim) else {
            return Ok(false);
        };
        // The eliminated assertions must be `abstraction` followed by exactly our
        // re-derived congruence constraints — same terms, same order, same count.
        let abstraction = elim.abstraction();
        let eliminated = elim.assertions();
        if eliminated.len() != abstraction.len() + rederived.len() {
            return Ok(false);
        }
        if eliminated[..abstraction.len()] != *abstraction {
            return Ok(false);
        }
        if eliminated[abstraction.len()..] != rederived[..] {
            return Ok(false);
        }
        // The recorded shape must match the witnessed one.
        if per_func != self.congruence_pairs_per_func
            || rederived.len() != self.congruence_constraint_count
        {
            return Ok(false);
        }

        // (4) Re-bit-blast the re-derived eliminated formula and confirm the stored
        //     DIMACS is byte-identical: the DRAT refutes precisely the CNF of the
        //     formula we just re-derived, not some unrelated CNF the emitter chose.
        let eliminated = eliminated.to_vec();
        match crate::proof::export_qf_bv_unsat_proof(&scratch, &eliminated)? {
            crate::proof::UnsatProofOutcome::Proved(fresh) => {
                if fresh.dimacs != self.bv_proof.dimacs {
                    return Ok(false);
                }
            }
            // The re-derived eliminated formula is SAT or undecided: the stored
            // UNSAT certificate cannot stand.
            crate::proof::UnsatProofOutcome::Satisfiable
            | crate::proof::UnsatProofOutcome::Inconclusive => return Ok(false),
        }

        // (5) Independently re-check the stored BV refutation (RUP/RAT) over the
        //     stored DIMACS/DRAT.
        self.bv_proof.recheck()
    }
}

/// The re-derived congruence set: the constraint terms (in eliminator-append
/// order) paired with the per-function congruence-pair counts `(func, pairs)`.
type RederivedCongruence = (Vec<TermId>, Vec<(FuncId, usize)>);

/// Structurally re-derives the eager-Ackermann congruence constraints from an
/// elimination's discovered applications, replicating exactly what
/// [`eliminate_functions`] appends: per function (discovery order), for every
/// `i < j` application pair, `(⋀ₖ argsᵢ[k] = argsⱼ[k]) ⇒ (freshᵢ = freshⱼ)`,
/// with the guard left-folded by `and` in argument order. Returns the constraint
/// terms (in the same order the eliminator appends them) and the per-function
/// pair counts. `None` on an IR builder failure or arity mismatch.
///
/// Because these terms are rebuilt on the SAME (post-elimination) `arena` whose
/// interning gives identity, the returned `TermId`s are directly comparable to
/// the eliminated formula's appended constraints — so a match *witnesses* that
/// every appended assertion is a genuine, valid congruence consequence.
fn rederive_congruence(
    arena: &mut TermArena,
    elim: &axeyum_rewrite::FunctionElimination,
) -> Option<RederivedCongruence> {
    // Snapshot the borrowed application metadata before mutating the arena.
    let applications: Vec<(FuncId, Vec<TermId>, axeyum_ir::SymbolId)> = elim
        .applications()
        .into_iter()
        .map(|(func, args, fresh)| (func, args.to_vec(), fresh))
        .collect();

    // Group application indices by function, preserving discovery order (the
    // same grouping order `eliminate_functions` uses).
    let mut groups: Vec<(FuncId, Vec<usize>)> = Vec::new();
    for (idx, (func, _args, _fresh)) in applications.iter().enumerate() {
        if let Some((_, members)) = groups.iter_mut().find(|(g, _)| g == func) {
            members.push(idx);
        } else {
            groups.push((*func, vec![idx]));
        }
    }

    let mut constraints = Vec::new();
    let mut per_func = Vec::new();
    for (func, members) in &groups {
        let mut pairs = 0usize;
        for a in 0..members.len() {
            for b in (a + 1)..members.len() {
                let (_fi, args_i, fresh_i) = &applications[members[a]];
                let (_fj, args_j, fresh_j) = &applications[members[b]];
                if args_i.len() != args_j.len() {
                    return None;
                }
                let mut same_args: Option<TermId> = None;
                for (&ai, &bj) in args_i.iter().zip(args_j) {
                    let eq = arena.eq(ai, bj).ok()?;
                    same_args = Some(match same_args {
                        Some(acc) => arena.and(acc, eq).ok()?,
                        None => eq,
                    });
                }
                let var_i = arena.var(*fresh_i);
                let var_j = arena.var(*fresh_j);
                let same_result = arena.eq(var_i, var_j).ok()?;
                let constraint = match same_args {
                    Some(guard) => arena.implies(guard, same_result).ok()?,
                    None => same_result,
                };
                constraints.push(constraint);
                pairs += 1;
            }
        }
        per_func.push((*func, pairs));
    }
    Some((constraints, per_func))
}

/// Attempts to produce a fully re-checkable [`AckermannUnsatCertificate`] for a
/// `QF_UFBV` `assertions`: eagerly Ackermann-eliminates the uninterpreted
/// functions ([`eliminate_functions`]), bit-blasts the eliminated `QF_BV` formula,
/// and — if that CNF is `Unsat` — emits the DRAT bundled with the witnessed shape
/// of the elimination.
///
/// Returns `Ok(None)` when there are no functions to eliminate (not the
/// eager-Ackermann fragment), the instance is over the deterministic admission
/// bound (`MAX_ACKERMANN_CONGRUENCE_PAIRS` — graceful, no O(k²) blowup), the
/// eliminated formula is `Sat`, or the proof core stays inconclusive. The verdict
/// path is unchanged; this only adds a certificate when one cleanly exists.
///
/// This is the **certifying** entry point for eager-Ackermann `QF_UFBV` `Unsat`:
/// a returned certificate, re-checked by [`AckermannUnsatCertificate::recheck`]
/// against the same `assertions`, establishes the `Unsat` with no residual
/// `Ackermann` trust for this eager-elimination sub-case.
///
/// # Errors
///
/// Returns [`SolverError`] on an internal elimination/encoding/blast failure.
pub fn certify_ackermann_unsat(
    arena: &TermArena,
    assertions: &[TermId],
) -> Result<Option<AckermannUnsatCertificate>, SolverError> {
    // Deterministic admission bound: refuse the O(k²) eager expansion above the
    // cap rather than build it (graceful — no certificate, never a hang).
    if refuse_oversized_ackermann(arena, assertions, "certify_ackermann_unsat").is_some() {
        return Ok(None);
    }

    // Eliminate on a scratch arena (additive; the caller's arena is untouched).
    let mut scratch = arena.clone();
    let elim = eliminate_functions(&mut scratch, assertions).map_err(map_elim_error)?;
    if !elim.had_functions() {
        // No uninterpreted functions: there is no eager-Ackermann reduction to
        // certify here (pure QF_BV has its own exporter).
        return Ok(None);
    }

    // Witness the elimination's shape by structurally re-deriving the congruence
    // set; it must equal what `eliminate_functions` appended.
    let Some((rederived, per_func)) = rederive_congruence(&mut scratch, &elim) else {
        return Ok(None);
    };
    let abstraction = elim.abstraction();
    let eliminated = elim.assertions();
    if eliminated.len() != abstraction.len() + rederived.len()
        || eliminated[..abstraction.len()] != *abstraction
        || eliminated[abstraction.len()..] != rederived[..]
    {
        return Ok(None);
    }
    let congruence_constraint_count = rederived.len();

    let eliminated = eliminated.to_vec();
    match crate::proof::export_qf_bv_unsat_proof(&scratch, &eliminated)? {
        crate::proof::UnsatProofOutcome::Proved(bv_proof) => Ok(Some(AckermannUnsatCertificate {
            congruence_pairs_per_func: per_func,
            congruence_constraint_count,
            bv_proof,
        })),
        crate::proof::UnsatProofOutcome::Satisfiable
        | crate::proof::UnsatProofOutcome::Inconclusive => Ok(None),
    }
}

#[cfg(test)]
#[allow(clippy::many_single_char_names, clippy::similar_names)]
mod tests {
    use super::{
        DECLARED_SORT_CEGAR_PAIRS_TERMINAL_RUNG, MAX_ENCODED_DECLARED_SORT_CEGAR_PAIRS,
        ackermann_congruence_pairs, check_qf_ufbv_lazy, check_qf_ufbv_lazy_with_pair_bound,
        parse_function_consistency_lemma_batch_cap, select_function_consistency_batch,
    };
    use crate::backend::{CheckResult, SolverConfig, UnknownKind, UnknownReason};
    use crate::combined::check_with_all_theories;
    use crate::lia::DEFAULT_INT_WIDTH;
    use crate::model::Model;
    use crate::sat_bv_backend::SatBvBackend;
    use axeyum_ir::{Sort, TermArena, Value, eval};
    use std::collections::HashSet;

    /// ADR-2030's cap must **fail closed**: every spelling it does not
    /// understand leaves the batch uncapped, which is the shipped arm. A lever
    /// that failed open would measure the shipped arm against itself and report
    /// a confident zero. The OFF case is asserted first and by name.
    #[test]
    fn the_lemma_batch_cap_is_off_unless_spelled_exactly() {
        assert_eq!(
            parse_function_consistency_lemma_batch_cap(None),
            None,
            "unset must leave the batch UNCAPPED (the shipped arm)",
        );
        for raw in [
            "", "  ", "0", "00", " 0 ", "abc", "-1", "256,", "2 5 6", "256.0", "0x100", "+", "1e3",
        ] {
            assert_eq!(
                parse_function_consistency_lemma_batch_cap(Some(raw)),
                None,
                "malformed spelling {raw:?} must leave the batch UNCAPPED",
            );
        }
        // ON: the spellings it does understand, including surrounding space.
        assert_eq!(
            parse_function_consistency_lemma_batch_cap(Some("256")),
            Some(256),
        );
        assert_eq!(
            parse_function_consistency_lemma_batch_cap(Some("  256  ")),
            Some(256),
        );
        assert_eq!(
            parse_function_consistency_lemma_batch_cap(Some("1")),
            Some(1),
        );
    }

    /// The cap must actually CAP, and it must spend its budget on the pairs the
    /// candidate model violates before the merely equal-argument ones.
    ///
    /// The exemplar is the measured shape, not an invented one: ADR-2020 quotes
    /// `violated_pairs=448` against `lemmas_added=17,750`, and the census's most
    /// extreme row is 8 violated against 12,440 emitted. So the violated set is
    /// a small minority and sits LATE in the equal-argument order as often as
    /// early — which is exactly the case a cap without prioritisation would
    /// truncate away.
    #[test]
    fn the_lemma_batch_cap_truncates_and_keeps_the_violated_pairs() {
        // 100 equal-argument pairs; the three violated ones sit at the END of
        // the equal-argument order, so an unprioritised cap of 4 would drop all
        // three and this test would fail.
        let equal: Vec<(usize, usize)> = (0..100).map(|i| (i, i + 1)).collect();
        let violated = [(97, 98), (98, 99), (99, 100)];

        // UNCAPPED is the shipped arm: every equal-argument pair, in order.
        let mut queued = HashSet::new();
        let uncapped =
            select_function_consistency_batch(equal.clone(), &violated, None, &mut queued);
        assert_eq!(
            uncapped.len(),
            100,
            "uncapped must emit the ENTIRE equal-argument set -- that is the defect being measured",
        );
        assert_eq!(uncapped[0], (0, 1), "uncapped order must be unchanged");

        // CAPPED at 4: the three violated pairs first, then one filler.
        let mut queued = HashSet::new();
        let capped =
            select_function_consistency_batch(equal.clone(), &violated, Some(4), &mut queued);
        assert_eq!(capped.len(), 4, "the cap must bind");
        for pair in violated {
            assert!(
                capped.contains(&pair),
                "the cap must keep the violated pair {pair:?}; it is the one the candidate \
                 model demonstrably breaks",
            );
        }
        assert_eq!(
            capped[3],
            (0, 1),
            "the filler must come from the equal-arg order"
        );

        // A cap at or above the batch size is a no-op: same result as uncapped.
        let mut queued = HashSet::new();
        let wide =
            select_function_consistency_batch(equal.clone(), &violated, Some(1000), &mut queued);
        assert_eq!(
            wide.len(),
            100,
            "a cap above the batch size must not change WHICH lemmas are emitted, only bound them",
        );

        // And the pairs the cap dropped must NOT have been queued -- the caller
        // marks only what it emits as `added`, so a dropped pair stays available
        // to the next round. A cap that also consumed them would starve the loop.
        let mut queued = HashSet::new();
        let _ = select_function_consistency_batch(equal.clone(), &violated, Some(4), &mut queued);
        assert_eq!(
            queued.len(),
            4,
            "only the EMITTED pairs may be queued; a dropped pair must remain available",
        );
    }

    #[test]
    fn lazy_ufbv_refutes_congruence_violation() {
        // f(a) != f(b) AND a = b  over BV8  =>  UNSAT (a lemma is required to
        // refute: the abstraction alone is SAT).
        let mut arena = TermArena::new();
        let f = arena
            .declare_fun("f", &[Sort::BitVec(8)], Sort::BitVec(8))
            .unwrap();
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let fb = arena.apply(f, &[b]).unwrap();
        let fa_ne_fb = {
            let eq = arena.eq(fa, fb).unwrap();
            arena.not(eq).unwrap()
        };
        let a_eq_b = arena.eq(a, b).unwrap();

        let mut backend = SatBvBackend::new();
        let config = SolverConfig::default();
        let result =
            check_qf_ufbv_lazy(&mut backend, &mut arena, &[fa_ne_fb, a_eq_b], &config).unwrap();
        assert_eq!(result, CheckResult::Unsat);
    }

    #[test]
    fn lazy_declared_sort_refutes_congruence_violation() {
        // The same congruence refutation over a DECLARED (uninterpreted) sort:
        // f(a) != f(b) AND a = b  =>  UNSAT. The closure encodes the working set
        // as bit-vectors each round; without lifting the backend's model back to
        // the original symbols, `args_tuples_equal` can never observe a = b, no
        // lemma is ever added, and this declines with `equal_arg_pairs=0` — the
        // ground-instantiated UF completeness gap this test pins closed.
        let mut arena = TermArena::new();
        let sort = Sort::Uninterpreted(arena.declare_uninterpreted_sort("S"));
        let f = arena.declare_fun("f", &[sort], sort).unwrap();
        let a = arena.declare("a", sort).unwrap();
        let b = arena.declare("b", sort).unwrap();
        let (av, bv) = (arena.var(a), arena.var(b));
        let fa = arena.apply(f, &[av]).unwrap();
        let fb = arena.apply(f, &[bv]).unwrap();
        let fa_ne_fb = {
            let eq = arena.eq(fa, fb).unwrap();
            arena.not(eq).unwrap()
        };
        let a_eq_b = arena.eq(av, bv).unwrap();

        let mut backend = SatBvBackend::new();
        let config = SolverConfig::default();
        let result =
            check_qf_ufbv_lazy(&mut backend, &mut arena, &[fa_ne_fb, a_eq_b], &config).unwrap();
        assert_eq!(result, CheckResult::Unsat);
    }

    #[test]
    fn lazy_declared_sort_refutes_nested_congruence_violation() {
        // Nested applications over a declared sort: f(f(a)) != a AND f(a) = a
        // => UNSAT (needs a lemma relating the inner and outer applications
        // through the candidate model, i.e. genuine CEGAR refinement, not just
        // the preseed).
        let mut arena = TermArena::new();
        let sort = Sort::Uninterpreted(arena.declare_uninterpreted_sort("S"));
        let f = arena.declare_fun("f", &[sort], sort).unwrap();
        let a = arena.declare("a", sort).unwrap();
        let av = arena.var(a);
        let fa = arena.apply(f, &[av]).unwrap();
        let ffa = arena.apply(f, &[fa]).unwrap();
        let ffa_ne_a = {
            let eq = arena.eq(ffa, av).unwrap();
            arena.not(eq).unwrap()
        };
        let fa_eq_a = arena.eq(fa, av).unwrap();

        let mut backend = SatBvBackend::new();
        let config = SolverConfig::default();
        let result =
            check_qf_ufbv_lazy(&mut backend, &mut arena, &[ffa_ne_a, fa_eq_a], &config).unwrap();
        assert_eq!(result, CheckResult::Unsat);
    }

    #[test]
    fn lazy_declared_sort_encoded_sat_only_escapes_when_it_replays() {
        // SOUNDNESS-POSITIVE (the anchor near `project_replay_build`). Until
        // 2026-09-06 this route discarded EVERY `Sat` once the uninterpreted-sort
        // encoding fired, on the stated ground that the candidate "interprets the
        // encoding, not the original sort". Measured (S11a), that discard was
        // throwing away replay-confirmed models on real QF_UF parity files, so
        // the contract is now the same one every other `sat` in this repository
        // carries: a `Sat` may escape, and if it does its model MUST satisfy the
        // ORIGINAL assertions under the ground evaluator.
        //
        // `f(a) = b` is satisfiable; the loop converges with no violated pairs.
        // The two failures this guards are (i) a wrong `Unsat` on a satisfiable
        // query and (ii) a `Sat` whose model does not replay. Mutating
        // `project_replay_build` to skip its replay check, or the lift to leave
        // the `!us*` vocabulary in place, kills this test.
        let mut arena = TermArena::new();
        let sort = Sort::Uninterpreted(arena.declare_uninterpreted_sort("S"));
        let f = arena.declare_fun("f", &[sort], sort).unwrap();
        let a = arena.declare("a", sort).unwrap();
        let b = arena.declare("b", sort).unwrap();
        let (av, bv) = (arena.var(a), arena.var(b));
        let fa = arena.apply(f, &[av]).unwrap();
        let fa_eq_b = arena.eq(fa, bv).unwrap();

        let mut backend = SatBvBackend::new();
        let config = SolverConfig::default();
        let result = check_qf_ufbv_lazy(&mut backend, &mut arena, &[fa_eq_b], &config).unwrap();
        match result {
            CheckResult::Sat(model) => {
                assert!(
                    crate::check_model(&arena, &[fa_eq_b], &model).unwrap(),
                    "an escaped Sat must replay against the ORIGINAL assertions"
                );
            }
            CheckResult::Unknown(_) => {}
            CheckResult::Unsat => panic!("satisfiable declared-sort query refuted"),
        }
    }

    #[test]
    fn lazy_declared_sort_terminal_rung_bound_admits_above_the_default() {
        // The terminal-rung bound is the S11a lever: an instance ABOVE the
        // conservative default must still decline through `check_qf_ufbv_lazy`
        // (the public default contract is unchanged) and must be ADMITTED — i.e.
        // reach the refinement loop and produce a different message or a verdict
        // — through `check_qf_ufbv_lazy_with_pair_bound` at the terminal-rung
        // bound.
        //
        // SCOPE, stated so nobody mistakes this for more than it is: this pins
        // the PARAMETER, not the dispatcher's choice of it. Rewiring
        // `dispatch_declared_sort_ufbv_lazy` back to the default does NOT kill
        // this test, and no unit fixture can gate that wiring, because any
        // synthetic declared-sort query small enough to build here is decided by
        // `euf-online` several rungs earlier and never reaches this route. The
        // wiring's gate is the corpus mutation recorded in
        // `docs/research/11-design-review/2026-09-06-s11a-uf-ackermann-measured.md`:
        // restore the default and the three QF_UF parity files decline again
        // with the bound message.
        const {
            assert!(
                DECLARED_SORT_CEGAR_PAIRS_TERMINAL_RUNG > MAX_ENCODED_DECLARED_SORT_CEGAR_PAIRS,
                "the terminal-rung bound must be strictly above the default"
            );
        }
        let mut arena = TermArena::new();
        let sort = Sort::Uninterpreted(arena.declare_uninterpreted_sort("S"));
        let f = arena.declare_fun("f", &[sort], sort).unwrap();
        // 20 distinct applications = 190 pairs: over the default 64, under the
        // terminal-rung 16384.
        let mut assertions = Vec::new();
        let mut previous = None;
        for i in 0..20 {
            let x = arena.declare(&format!("x{i}"), sort).unwrap();
            let xv = arena.var(x);
            let fx = arena.apply(f, &[xv]).unwrap();
            if let Some(prev) = previous {
                let eq = arena.eq(prev, fx).unwrap();
                assertions.push(arena.not(eq).unwrap());
            }
            previous = Some(fx);
        }
        let pairs = ackermann_congruence_pairs(&arena, &assertions);
        assert!(
            pairs > MAX_ENCODED_DECLARED_SORT_CEGAR_PAIRS
                && pairs <= DECLARED_SORT_CEGAR_PAIRS_TERMINAL_RUNG,
            "fixture must sit between the two bounds, got {pairs} pairs"
        );

        let config = SolverConfig::default();
        let mut default_backend = SatBvBackend::new();
        let defaulted =
            check_qf_ufbv_lazy(&mut default_backend, &mut arena, &assertions, &config).unwrap();
        match defaulted {
            CheckResult::Unknown(reason) => assert!(
                reason.detail.contains("declared-sort lazy CEGAR refuses"),
                "the public default must still refuse above 64, got: {}",
                reason.detail
            ),
            other => panic!("the public default must refuse above 64, got {other:?}"),
        }

        let mut rung_backend = SatBvBackend::new();
        let admitted = check_qf_ufbv_lazy_with_pair_bound(
            &mut rung_backend,
            &mut arena,
            &assertions,
            &config,
            DECLARED_SORT_CEGAR_PAIRS_TERMINAL_RUNG,
        )
        .unwrap();
        match admitted {
            CheckResult::Unknown(reason) => assert!(
                !reason.detail.contains("declared-sort lazy CEGAR refuses"),
                "the terminal-rung bound must ADMIT this instance, not refuse it: {}",
                reason.detail
            ),
            CheckResult::Sat(model) => assert!(
                crate::check_model(&arena, &assertions, &model).unwrap(),
                "an escaped Sat must replay against the ORIGINAL assertions"
            ),
            CheckResult::Unsat => panic!("satisfiable chain refuted"),
        }
    }

    #[test]
    fn lazy_declared_sort_oversized_pairs_refuse_fast() {
        // The encoded declared-sort CEGAR admission bound: an instance whose
        // congruence-pair count exceeds the bound must decline immediately with
        // a ResourceLimit `Unknown` (measured: such instances never converge
        // within realistic budgets and starve the enclosing instantiation
        // search), never enter the refinement loop, and never a wrong verdict.
        let mut arena = TermArena::new();
        let sort = Sort::Uninterpreted(arena.declare_uninterpreted_sort("S"));
        let f = arena.declare_fun("f", &[sort], sort).unwrap();
        // 100 distinct applications = 4950 pairs, far over the bound of 64.
        let mut assertions = Vec::new();
        let mut previous = None;
        for i in 0..100 {
            let x = arena.declare(&format!("x{i}"), sort).unwrap();
            let xv = arena.var(x);
            let fx = arena.apply(f, &[xv]).unwrap();
            if let Some(prev) = previous {
                let eq = arena.eq(prev, fx).unwrap();
                assertions.push(arena.not(eq).unwrap());
            }
            previous = Some(fx);
        }

        let mut backend = SatBvBackend::new();
        let config = SolverConfig::default();
        let started = crate::MonotonicInstant::now();
        let result = check_qf_ufbv_lazy(&mut backend, &mut arena, &assertions, &config).unwrap();
        match result {
            CheckResult::Unknown(reason) => {
                assert_eq!(reason.kind, UnknownKind::ResourceLimit);
                assert!(
                    reason.detail.contains("declared-sort lazy CEGAR refuses"),
                    "unexpected detail: {}",
                    reason.detail
                );
            }
            other => panic!("expected a fast ResourceLimit refusal, got {other:?}"),
        }
        assert!(
            started.elapsed() < std::time::Duration::from_secs(2),
            "the refusal must be immediate, took {:?}",
            started.elapsed()
        );
    }

    #[test]
    fn lazy_declared_sort_distinct_chain_stays_non_sat_and_sound() {
        // A satisfiable declared-sort query whose encoding pressure is real
        // (three symbols forced pairwise distinct, domain width must be >= 2):
        // must not produce a wrong `unsat` (the domain-width soundness rule),
        // and any `Sat` it does return must replay against the ORIGINAL
        // assertions. The second half is what remains of the old "must not leak
        // an encoded Sat" guard now that a replay-confirmed model is allowed to
        // escape (S11a); it is strictly stronger on the case that matters,
        // because it fails on a model that satisfies the ENCODING but not the
        // original distinctness constraints.
        let mut arena = TermArena::new();
        let sort = Sort::Uninterpreted(arena.declare_uninterpreted_sort("S"));
        let f = arena.declare_fun("f", &[sort], sort).unwrap();
        let a = arena.declare("a", sort).unwrap();
        let b = arena.declare("b", sort).unwrap();
        let c = arena.declare("c", sort).unwrap();
        let (av, bv, cv) = (arena.var(a), arena.var(b), arena.var(c));
        let fa = arena.apply(f, &[av]).unwrap();
        let mut assertions = vec![arena.eq(fa, cv).unwrap()];
        for (x, y) in [(av, bv), (bv, cv), (av, cv)] {
            let eq = arena.eq(x, y).unwrap();
            assertions.push(arena.not(eq).unwrap());
        }

        let mut backend = SatBvBackend::new();
        let config = SolverConfig::default();
        let result = check_qf_ufbv_lazy(&mut backend, &mut arena, &assertions, &config).unwrap();
        match result {
            CheckResult::Sat(model) => assert!(
                crate::check_model(&arena, &assertions, &model).unwrap(),
                "an escaped Sat must replay against the ORIGINAL assertions, \
                 including every original distinctness constraint"
            ),
            CheckResult::Unknown(_) => {}
            CheckResult::Unsat => {
                panic!("satisfiable declared-sort query must not be wrongly refuted")
            }
        }
    }

    #[test]
    fn lazy_function_consistency_unknown_reports_cegar_stats() {
        let mut arena = TermArena::new();
        let f = arena
            .declare_fun("f", &[Sort::BitVec(8)], Sort::BitVec(8))
            .unwrap();
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let fb = arena.apply(f, &[b]).unwrap();
        let assertion = arena.eq(fa, fb).unwrap();

        let result =
            super::check_with_function_consistency(&mut arena, &[assertion], None, |_a, _q| {
                Ok(CheckResult::Unknown(UnknownReason {
                    kind: UnknownKind::ResourceLimit,
                    detail: "inner timeout".to_string(),
                }))
            })
            .unwrap();

        let CheckResult::Unknown(reason) = result else {
            panic!("expected wrapped unknown, got {result:?}");
        };
        assert_eq!(reason.kind, UnknownKind::ResourceLimit);
        assert!(reason.detail.contains("lazy function-consistency CEGAR"));
        assert!(reason.detail.contains("applications=2"));
        assert!(reason.detail.contains("function_groups=1"));
        assert!(reason.detail.contains("potential_pairs=1"));
        assert!(reason.detail.contains("solve_rounds=1"));
        assert!(reason.detail.contains("elapsed_ms="));
        assert!(reason.detail.contains("sat_candidates=0"));
        assert!(reason.detail.contains("first_candidate_ms=none"));
        assert!(reason.detail.contains("last_candidate_ms=none"));
        assert!(reason.detail.contains("inner timeout"));
    }

    #[test]
    fn lazy_function_consistency_preseeds_fixed_integer_argument_lemmas() {
        let mut arena = TermArena::new();
        let f = arena.declare_fun("f", &[Sort::Int], Sort::Int).unwrap();
        let x = arena.int_var("x").unwrap();
        let zero = arena.int_const(0);
        let fx = arena.apply(f, &[x]).unwrap();
        let f0 = arena.apply(f, &[zero]).unwrap();
        let same_result = arena.eq(fx, f0).unwrap();
        let x_le_zero = arena.int_le(x, zero).unwrap();
        let x_ge_zero = arena.int_ge(x, zero).unwrap();
        let assertions = [same_result, x_le_zero, x_ge_zero];

        let result =
            super::check_with_function_consistency(&mut arena, &assertions, None, |_a, _q| {
                Ok(CheckResult::Unknown(UnknownReason {
                    kind: UnknownKind::ResourceLimit,
                    detail: "inner timeout".to_string(),
                }))
            })
            .unwrap();

        let CheckResult::Unknown(reason) = result else {
            panic!("expected wrapped unknown, got {result:?}");
        };
        assert!(reason.detail.contains("applications=2"));
        assert!(reason.detail.contains("potential_pairs=1"));
        assert!(reason.detail.contains("preseeded_lemmas=1"));
        assert!(reason.detail.contains("lemmas_added=1"));
    }

    #[test]
    fn lazy_function_consistency_preseeds_affine_fixed_integer_argument_lemmas() {
        let mut arena = TermArena::new();
        let f = arena.declare_fun("f", &[Sort::Int], Sort::Int).unwrap();
        let x = arena.int_var("x").unwrap();
        let y = arena.int_var("y").unwrap();
        let two = arena.int_const(2);
        let five = arena.int_const(5);
        let minus_one = arena.int_const(-1);
        let minus_three = arena.int_const(-3);
        let neg_y = arena.int_mul(minus_one, y).unwrap();
        let x_minus_y = arena.int_add(x, neg_y).unwrap();
        let fx = arena.apply(f, &[x]).unwrap();
        let f2 = arena.apply(f, &[two]).unwrap();
        let same_result = arena.eq(fx, f2).unwrap();
        let y_le_five = arena.int_le(y, five).unwrap();
        let y_ge_five = arena.int_ge(y, five).unwrap();
        let affine_le = arena.int_le(x_minus_y, minus_three).unwrap();
        let affine_ge = arena.int_ge(x_minus_y, minus_three).unwrap();
        let assertions = [same_result, y_le_five, y_ge_five, affine_le, affine_ge];

        let result =
            super::check_with_function_consistency(&mut arena, &assertions, None, |_a, _q| {
                Ok(CheckResult::Unknown(UnknownReason {
                    kind: UnknownKind::ResourceLimit,
                    detail: "inner timeout".to_string(),
                }))
            })
            .unwrap();

        let CheckResult::Unknown(reason) = result else {
            panic!("expected wrapped unknown, got {result:?}");
        };
        assert!(reason.detail.contains("applications=2"));
        assert!(reason.detail.contains("potential_pairs=1"));
        assert!(reason.detail.contains("preseeded_lemmas=1"));
        assert!(reason.detail.contains("lemmas_added=1"));
    }

    #[test]
    fn lazy_function_consistency_does_not_preseed_one_sided_affine_bounds() {
        let mut arena = TermArena::new();
        let f = arena.declare_fun("f", &[Sort::Int], Sort::Int).unwrap();
        let x = arena.int_var("x").unwrap();
        let y = arena.int_var("y").unwrap();
        let two = arena.int_const(2);
        let five = arena.int_const(5);
        let minus_one = arena.int_const(-1);
        let minus_three = arena.int_const(-3);
        let neg_y = arena.int_mul(minus_one, y).unwrap();
        let x_minus_y = arena.int_add(x, neg_y).unwrap();
        let fx = arena.apply(f, &[x]).unwrap();
        let f2 = arena.apply(f, &[two]).unwrap();
        let same_result = arena.eq(fx, f2).unwrap();
        let y_le_five = arena.int_le(y, five).unwrap();
        let y_ge_five = arena.int_ge(y, five).unwrap();
        let affine_le = arena.int_le(x_minus_y, minus_three).unwrap();
        let assertions = [same_result, y_le_five, y_ge_five, affine_le];

        let result =
            super::check_with_function_consistency(&mut arena, &assertions, None, |_a, _q| {
                Ok(CheckResult::Unknown(UnknownReason {
                    kind: UnknownKind::ResourceLimit,
                    detail: "inner timeout".to_string(),
                }))
            })
            .unwrap();

        let CheckResult::Unknown(reason) = result else {
            panic!("expected wrapped unknown, got {result:?}");
        };
        assert!(reason.detail.contains("applications=2"));
        assert!(reason.detail.contains("potential_pairs=1"));
        assert!(reason.detail.contains("preseeded_lemmas=0"));
        assert!(reason.detail.contains("lemmas_added=0"));
    }

    #[test]
    fn lazy_function_consistency_batches_all_equal_arg_pairs_after_violation() {
        let mut arena = TermArena::new();
        let f = arena
            .declare_fun("f", &[Sort::BitVec(2)], Sort::BitVec(2))
            .unwrap();
        let a_sym = arena.declare("a", Sort::BitVec(2)).unwrap();
        let b_sym = arena.declare("b", Sort::BitVec(2)).unwrap();
        let c_sym = arena.declare("c", Sort::BitVec(2)).unwrap();
        let d_sym = arena.declare("d", Sort::BitVec(2)).unwrap();
        let a = arena.var(a_sym);
        let b = arena.var(b_sym);
        let c = arena.var(c_sym);
        let d = arena.var(d_sym);
        let fa = arena.apply(f, &[a]).unwrap();
        let fb = arena.apply(f, &[b]).unwrap();
        let fc = arena.apply(f, &[c]).unwrap();
        let fd = arena.apply(f, &[d]).unwrap();
        let first_pair = arena.eq(fa, fb).unwrap();
        let second_pair = arena.eq(fc, fd).unwrap();
        let assertion = arena.and(first_pair, second_pair).unwrap();

        let mut calls = 0usize;
        let result =
            super::check_with_function_consistency(&mut arena, &[assertion], None, |a, _q| {
                calls += 1;
                if calls == 1 {
                    let mut model = Model::new();
                    model.set(a_sym, Value::Bv { width: 2, value: 0 });
                    model.set(b_sym, Value::Bv { width: 2, value: 0 });
                    model.set(c_sym, Value::Bv { width: 2, value: 1 });
                    model.set(d_sym, Value::Bv { width: 2, value: 1 });

                    let mut fresh = a
                        .symbols()
                        .filter_map(|(symbol, name, sort)| {
                            (name.starts_with("!fn_app_") && sort == Sort::BitVec(2))
                                .then_some((name.to_owned(), symbol))
                        })
                        .collect::<Vec<_>>();
                    fresh.sort_by(|lhs, rhs| lhs.0.cmp(&rhs.0));
                    assert_eq!(fresh.len(), 4);
                    for ((_, symbol), value) in fresh.into_iter().zip([0, 1, 1, 1]) {
                        model.set(symbol, Value::Bv { width: 2, value });
                    }
                    Ok(CheckResult::Sat(model))
                } else {
                    Ok(CheckResult::Unknown(UnknownReason {
                        kind: UnknownKind::ResourceLimit,
                        detail: "stop after first refinement".to_string(),
                    }))
                }
            })
            .unwrap();

        let CheckResult::Unknown(reason) = result else {
            panic!("expected wrapped unknown, got {result:?}");
        };
        assert!(reason.detail.contains("sat_candidates=1"));
        assert!(reason.detail.contains("equal_arg_pairs=2"));
        assert!(reason.detail.contains("violated_pairs=1"));
        assert!(reason.detail.contains("lemmas_added=2"));
        assert!(reason.detail.contains("last_new_lemmas=2"));
    }

    #[test]
    fn lazy_function_consistency_schedules_unary_int_siblings_after_violation() {
        let mut arena = TermArena::new();
        let f = arena.declare_fun("f", &[Sort::Int], Sort::Int).unwrap();
        let x_sym = arena.declare("x", Sort::Int).unwrap();
        let x = arena.var(x_sym);
        let zero = arena.int_const(0);
        let one = arena.int_const(1);
        let two = arena.int_const(2);
        let fx = arena.apply(f, &[x]).unwrap();
        let f0 = arena.apply(f, &[zero]).unwrap();
        let f1 = arena.apply(f, &[one]).unwrap();
        let f2 = arena.apply(f, &[two]).unwrap();
        let dynamic_pair = arena.eq(fx, f1).unwrap();
        let const_pair = arena.eq(f0, f2).unwrap();
        let assertion = arena.and(dynamic_pair, const_pair).unwrap();

        let mut calls = 0usize;
        let result =
            super::check_with_function_consistency(&mut arena, &[assertion], None, |a, _q| {
                calls += 1;
                if calls == 1 {
                    let mut model = Model::new();
                    model.set(x_sym, Value::Int(1));

                    let mut fresh = a
                        .symbols()
                        .filter_map(|(symbol, name, sort)| {
                            (name.starts_with("!fn_app_") && sort == Sort::Int)
                                .then_some((name.to_owned(), symbol))
                        })
                        .collect::<Vec<_>>();
                    fresh.sort_by(|lhs, rhs| lhs.0.cmp(&rhs.0));
                    assert_eq!(fresh.len(), 4);
                    for ((_, symbol), value) in fresh.into_iter().zip([0, 7, 1, 7]) {
                        model.set(symbol, Value::Int(value));
                    }
                    Ok(CheckResult::Sat(model))
                } else {
                    Ok(CheckResult::Unknown(UnknownReason {
                        kind: UnknownKind::ResourceLimit,
                        detail: "stop after sibling scheduling".to_string(),
                    }))
                }
            })
            .unwrap();

        let CheckResult::Unknown(reason) = result else {
            panic!("expected wrapped unknown, got {result:?}");
        };
        assert!(reason.detail.contains("sat_candidates=1"));
        assert!(reason.detail.contains("first_candidate_ms="));
        assert!(reason.detail.contains("last_candidate_ms="));
        assert!(!reason.detail.contains("first_candidate_ms=none"));
        assert!(!reason.detail.contains("last_candidate_ms=none"));
        assert!(reason.detail.contains("equal_arg_pairs=1"));
        assert!(reason.detail.contains("violated_pairs=1"));
        assert!(reason.detail.contains("sibling_lemmas=1"));
        assert!(reason.detail.contains("lemmas_added=2"));
        assert!(reason.detail.contains("last_new_lemmas=2"));
    }

    #[test]
    fn lazy_ufbv_sat_model_replays() {
        // f(a) = c AND a = b  over BV8  =>  SAT, and the returned model replays.
        let mut arena = TermArena::new();
        let f = arena
            .declare_fun("f", &[Sort::BitVec(8)], Sort::BitVec(8))
            .unwrap();
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let c = arena.bv_const(8, 0x2a).unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let fa_eq_c = arena.eq(fa, c).unwrap();
        let a_eq_b = arena.eq(a, b).unwrap();
        let originals = [fa_eq_c, a_eq_b];

        let mut backend = SatBvBackend::new();
        let config = SolverConfig::default();
        let result = check_qf_ufbv_lazy(&mut backend, &mut arena, &originals, &config).unwrap();
        let CheckResult::Sat(model) = result else {
            panic!("expected SAT, got {result:?}");
        };
        let assignment = model.to_assignment();
        for &t in &originals {
            assert_eq!(
                eval(&arena, t, &assignment).unwrap(),
                Value::Bool(true),
                "original assertion must replay to true"
            );
        }
    }

    #[test]
    fn lazy_ufbv_refutes_nested_application_congruence() {
        // f(f(a)) != a  AND  f(a) = a  over BV8. Here one application's argument is
        // itself an abstracted application: f(a) -> v1, f(f(a)) -> v2, with v1 = a
        // forced. The on-demand lemma (a = v1) => (v1 = v2) then forces v2 = a,
        // contradicting f(f(a)) != a. Exercises lazy Ackermann over nested apps.
        let mut arena = TermArena::new();
        let f = arena
            .declare_fun("f", &[Sort::BitVec(8)], Sort::BitVec(8))
            .unwrap();
        let a = arena.bv_var("a", 8).unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let ffa = arena.apply(f, &[fa]).unwrap();
        let ffa_ne_a = {
            let eq = arena.eq(ffa, a).unwrap();
            arena.not(eq).unwrap()
        };
        let fa_eq_a = arena.eq(fa, a).unwrap();

        let mut backend = SatBvBackend::new();
        let config = SolverConfig::default();
        let result =
            check_qf_ufbv_lazy(&mut backend, &mut arena, &[ffa_ne_a, fa_eq_a], &config).unwrap();
        assert_eq!(result, CheckResult::Unsat);
    }

    #[test]
    fn lazy_ufbv_nested_application_sat_replays() {
        // f(f(a)) = a  AND  f(a) = b: satisfiable (an involution f with f(a)=b,
        // f(b)=a, a != b). The nested application must project to a coherent
        // function interpretation that replays.
        let mut arena = TermArena::new();
        let f = arena
            .declare_fun("f", &[Sort::BitVec(8)], Sort::BitVec(8))
            .unwrap();
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let ffa = arena.apply(f, &[fa]).unwrap();
        let ffa_eq_a = arena.eq(ffa, a).unwrap();
        let fa_eq_b = arena.eq(fa, b).unwrap();
        let originals = [ffa_eq_a, fa_eq_b];

        let mut backend = SatBvBackend::new();
        let config = SolverConfig::default();
        let CheckResult::Sat(model) =
            check_qf_ufbv_lazy(&mut backend, &mut arena, &originals, &config).unwrap()
        else {
            panic!("expected SAT for the involution");
        };
        let assignment = model.to_assignment();
        for &t in &originals {
            assert_eq!(
                eval(&arena, t, &assignment).unwrap(),
                Value::Bool(true),
                "nested-application sat model must replay"
            );
        }
    }

    #[test]
    fn lazy_ufbv_matches_eager_differential() {
        // ~300 deterministic-random small QF_UFBV formulas; the lazy verdict must
        // agree with the eager full-theory verdict whenever both decide.
        let config = SolverConfig::default();
        let mut jointly_decided = 0usize;
        let mut unsat_count = 0usize;

        // Simple LCG (no `rand` crate); seeded by a constant, varied per case.
        let mut state: u64 = 0x9e37_79b9_7f4a_7c15;

        for _case in 0..300usize {
            let mut arena = TermArena::new();
            let assertions = [build_case(&mut arena, &mut state)];

            let mut lazy_backend = SatBvBackend::new();
            let mut eager_backend = SatBvBackend::new();
            let lazy = check_qf_ufbv_lazy(&mut lazy_backend, &mut arena, &assertions, &config)
                .expect("lazy check");
            let eager = check_with_all_theories(
                &mut eager_backend,
                &mut arena,
                &assertions,
                DEFAULT_INT_WIDTH,
                &config,
            )
            .expect("eager check");

            if let (Some(l), Some(e)) = (verdict(&lazy), verdict(&eager)) {
                assert_eq!(
                    l, e,
                    "lazy/eager disagree on a jointly-decided case (lazy={lazy:?}, eager={eager:?})"
                );
                jointly_decided += 1;
                if !l {
                    unsat_count += 1;
                }
            }
        }

        assert!(
            jointly_decided > 0,
            "expected some jointly-decided cases, got none"
        );
        assert!(
            unsat_count > 0,
            "expected at least one UNSAT case, got none"
        );
    }

    /// Advances a 64-bit LCG and returns a 32-bit draw (no `rand` crate).
    fn next_rand(state: &mut u64) -> u32 {
        *state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (*state >> 33) as u32
    }

    /// Builds one deterministic-random small `QF_UFBV` formula over `BitVec(4)`
    /// vars and two unary functions, returning its single top-level assertion.
    fn build_case(arena: &mut TermArena, state: &mut u64) -> axeyum_ir::TermId {
        let w = 4u32;
        let f = arena
            .declare_fun("f", &[Sort::BitVec(w)], Sort::BitVec(w))
            .unwrap();
        let g = arena
            .declare_fun("g", &[Sort::BitVec(w)], Sort::BitVec(w))
            .unwrap();
        let x = arena.bv_var("x", w).unwrap();
        let y = arena.bv_var("y", w).unwrap();
        let z = arena.bv_var("z", w).unwrap();

        // Term pool: vars, a constant, f/g applications, and a couple of bv ops.
        let mut pool: Vec<axeyum_ir::TermId> = vec![x, y, z];
        pool.push(
            arena
                .bv_const(w, u128::from(next_rand(state) & 0xf))
                .unwrap(),
        );
        for _ in 0..3 {
            let pick = pool[(next_rand(state) as usize) % pool.len()];
            let app = match next_rand(state) % 2 {
                0 => arena.apply(f, &[pick]).unwrap(),
                _ => arena.apply(g, &[pick]).unwrap(),
            };
            pool.push(app);
        }
        for _ in 0..2 {
            let lhs = pool[(next_rand(state) as usize) % pool.len()];
            let rhs = pool[(next_rand(state) as usize) % pool.len()];
            let op = match next_rand(state) % 3 {
                0 => arena.bv_add(lhs, rhs).unwrap(),
                1 => arena.bv_and(lhs, rhs).unwrap(),
                _ => arena.bv_xor(lhs, rhs).unwrap(),
            };
            pool.push(op);
        }

        // A few eq/diseq atoms.
        let atom_count = 2 + (next_rand(state) % 3) as usize;
        let mut atoms: Vec<axeyum_ir::TermId> = Vec::with_capacity(atom_count);
        for _ in 0..atom_count {
            let lhs = pool[(next_rand(state) as usize) % pool.len()];
            let rhs = pool[(next_rand(state) as usize) % pool.len()];
            let eq = arena.eq(lhs, rhs).unwrap();
            let atom = if next_rand(state).is_multiple_of(2) {
                eq
            } else {
                arena.not(eq).unwrap()
            };
            atoms.push(atom);
        }

        // Combine atoms into one formula with and/or, then maybe negate.
        let mut formula = atoms[0];
        for &atom in &atoms[1..] {
            formula = if next_rand(state).is_multiple_of(2) {
                arena.and(formula, atom).unwrap()
            } else {
                arena.or(formula, atom).unwrap()
            };
        }
        if next_rand(state).is_multiple_of(4) {
            formula = arena.not(formula).unwrap();
        }
        formula
    }

    /// `Some(true)` for SAT, `Some(false)` for UNSAT, `None` for Unknown — the
    /// shared verdict for differential comparison.
    fn verdict(result: &CheckResult) -> Option<bool> {
        match result {
            CheckResult::Sat(_) => Some(true),
            CheckResult::Unsat => Some(false),
            CheckResult::Unknown(_) => None,
        }
    }

    /// Builds an integer UF instance with `n` distinct applications of one unary
    /// function, returned as a **flat** list of equality assertions (one per
    /// adjacent application pair) so the term DAG stays shallow. The instance
    /// forces `n·(n−1)/2` congruence pairs — the quadratic Ackermann blowup —
    /// without a deeply-nested conjunction (which would stack-overflow unrelated
    /// recursive passes, an artifact rather than the bug under test).
    fn build_uf_blowup(arena: &mut TermArena, n: usize) -> Vec<axeyum_ir::TermId> {
        let f = arena.declare_fun("f", &[Sort::Int], Sort::Int).unwrap();
        let mut apps = Vec::with_capacity(n);
        for i in 0..n {
            let v = arena.int_var(&format!("v{i}")).unwrap();
            apps.push(arena.apply(f, &[v]).unwrap());
        }
        apps.windows(2)
            .map(|w| arena.eq(w[0], w[1]).unwrap())
            .collect()
    }

    /// Builds an over-eager-bound **UNSAT** integer UF instance that the *lazy*
    /// route decides: `pad` distinct congruence pairs (to push past the eager
    /// `MAX_ACKERMANN_CONGRUENCE_PAIRS`) plus the classic congruence refutation
    /// `f(a) ≠ f(b) ∧ a = b`. The padding applies `f` to `n` fresh, mutually
    /// unconstrained variables — so it adds pairs without making the instance hard —
    /// and the refutation is the only thing forcing UNSAT. A handful of CEGAR
    /// refinements decide it.
    fn build_overbound_unsat(arena: &mut TermArena, n: usize) -> Vec<axeyum_ir::TermId> {
        let f = arena.declare_fun("f", &[Sort::Int], Sort::Int).unwrap();
        let mut assertions = Vec::new();
        // Padding: `n` distinct applications => C(n,2) congruence pairs, but all over
        // fresh unconstrained vars (no model violation forces a lemma).
        for i in 0..n {
            let v = arena.int_var(&format!("pad{i}")).unwrap();
            let app = arena.apply(f, &[v]).unwrap();
            // Touch each application and pin its abstract result so the first
            // function-free abstraction has a complete candidate model; the
            // padding arguments remain unconstrained, so they do not force
            // congruence refinements.
            let value = arena.int_const(i as i128);
            let eq = arena.eq(app, value).unwrap();
            assertions.push(eq);
        }
        // The refutation: f(a) != f(b) AND a = b.
        let a = arena.int_var("a").unwrap();
        let b = arena.int_var("b").unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let fb = arena.apply(f, &[b]).unwrap();
        let ne = {
            let eq = arena.eq(fa, fb).unwrap();
            arena.not(eq).unwrap()
        };
        let a_eq_b = arena.eq(a, b).unwrap();
        assertions.push(ne);
        assertions.push(a_eq_b);
        assertions
    }

    #[test]
    fn exhausted_lazy_uf_budget_stops_before_the_solver() {
        let mut arena = TermArena::new();
        let assertion = arena.bool_const(true);
        let result = super::check_with_function_consistency(
            &mut arena,
            &[assertion],
            Some(super::Instant::now()),
            |_, _| panic!("an expired deadline must not start the solver"),
        )
        .unwrap();
        assert!(matches!(
            result,
            CheckResult::Unknown(reason)
                if reason.kind == UnknownKind::Timeout
                    && reason.detail.contains("before function abstraction")
        ));
    }

    #[test]
    fn uf_arith_overbound_unsat_decided_by_lazy() {
        // An UNSAT instance ABOVE the eager admission bound is now DECIDED via the
        // lazy/CEGAR fallback (it was a refused `Unknown` under the eager-only cap).
        // The verdict matches the known-good oracle (congruence: a = b ⇒ f(a) = f(b)
        // contradicts f(a) ≠ f(b)).
        use super::{MAX_ACKERMANN_CONGRUENCE_PAIRS, ackermann_congruence_pairs};
        use crate::MonotonicInstant as Instant;
        use std::time::Duration;

        // 20 padding applications => C(20,2) = 190 congruence pairs, comfortably above
        // the 64 eager bound, plus the 2-app refutation => well over-bound.
        let mut arena = TermArena::new();
        let assertions = build_overbound_unsat(&mut arena, 20);
        let pairs = ackermann_congruence_pairs(&arena, &assertions);
        assert!(
            pairs > MAX_ACKERMANN_CONGRUENCE_PAIRS,
            "fixture must be over the eager bound, got {pairs} pairs"
        );

        let config = SolverConfig::default().with_timeout(Duration::from_secs(10));

        // Direct lazy entry decides UNSAT.
        let mut a1 = arena.clone();
        let direct = super::check_with_uf_arithmetic_lazy(&mut a1, &assertions, &config).unwrap();
        assert_eq!(
            direct,
            CheckResult::Unsat,
            "lazy UF+arithmetic must refute the over-bound congruence violation"
        );

        // The full `check_auto` dispatch also reaches the same verdict via the
        // over-bound lazy fallback, bounded.
        let mut a2 = arena.clone();
        let start = Instant::now();
        let auto = crate::check_auto(&mut a2, &assertions, &config).unwrap();
        let elapsed = start.elapsed();
        assert_eq!(
            auto,
            CheckResult::Unsat,
            "check_auto must decide the over-bound instance UNSAT via lazy"
        );
        assert!(
            elapsed < Duration::from_secs(10),
            "over-bound lazy decision must stay within budget, took {elapsed:?}"
        );
    }

    #[test]
    fn uf_arith_pathological_blowup_refused_quickly_as_unknown() {
        use super::{
            MAX_LAZY_ACKERMANN_CONGRUENCE_PAIRS, ackermann_congruence_pairs,
            check_with_uf_arithmetic,
        };
        use crate::MonotonicInstant as Instant;
        use crate::backend::{UnknownKind, UnknownReason};
        use std::time::Duration;

        // A pathologically large pair count — above the SECONDARY (lazy) bound — must
        // be refused *before* even the lazy route's single eager abstraction build.
        // `k` apps => C(k,2) pairs; pick the smallest `k` with C(k,2) strictly above
        // MAX_LAZY_ACKERMANN_CONGRUENCE_PAIRS by an integer search (no float casts).
        let mut k = 2usize;
        while k * (k - 1) / 2 <= MAX_LAZY_ACKERMANN_CONGRUENCE_PAIRS {
            k += 1;
        }
        let mut arena = TermArena::new();
        let assertions = build_uf_blowup(&mut arena, k);
        let pairs = ackermann_congruence_pairs(&arena, &assertions);
        assert!(
            pairs > MAX_LAZY_ACKERMANN_CONGRUENCE_PAIRS,
            "fixture must exceed the secondary lazy bound, got {pairs} pairs"
        );

        // Even with a generous 5 s timeout the secondary bound returns *immediately*
        // (the iterative pair count, not the clock, is what stops it).
        let config = SolverConfig::default().with_timeout(Duration::from_secs(5));
        let start = Instant::now();
        let result = check_with_uf_arithmetic(&mut arena, &assertions, &config).unwrap();
        let elapsed = start.elapsed();

        assert!(
            matches!(
                result,
                CheckResult::Unknown(UnknownReason {
                    kind: UnknownKind::ResourceLimit,
                    ..
                })
            ),
            "expected a ResourceLimit Unknown, got {result:?}"
        );
        assert!(
            elapsed < Duration::from_secs(1),
            "pathological refusal must be effectively instant, took {elapsed:?}"
        );
    }

    #[test]
    fn uf_arith_blowup_via_check_auto_stays_bounded() {
        use crate::MonotonicInstant as Instant;
        use std::time::Duration;
        // The full `check_auto` dispatch must stay bounded on a large over-bound
        // instance: a 600-app flat instance (179_700 pairs — under the secondary
        // lazy bound, so it is routed to lazy) must return a verdict or a graceful
        // `Unknown` within a small multiple of the budget, never hang.
        let mut arena = TermArena::new();
        let assertions = build_uf_blowup(&mut arena, 600);

        let config = SolverConfig::default().with_timeout(Duration::from_secs(3));
        let start = Instant::now();
        let result = crate::check_auto(&mut arena, &assertions, &config).unwrap();
        let elapsed = start.elapsed();

        // The flat instance is SAT (all results may be equal; args unconstrained), so
        // lazy converges quickly with no violated pair — but a verdict OR a bounded
        // `Unknown` are both acceptable; boundedness is the invariant under test.
        assert!(
            matches!(result, CheckResult::Sat(_) | CheckResult::Unknown(_)),
            "blowup must decide or degrade to Unknown, got {result:?}"
        );
        assert!(
            elapsed < Duration::from_secs(15),
            "check_auto on the blowup must stay bounded, took {elapsed:?}"
        );
    }

    #[test]
    fn committed_bounded_corpora_stay_under_admission_bound() {
        // Calibration guard: every file in the committed *bounded* QF_UFLIA / QF_UF
        // slices (which `check_auto` decides within budget) must stay below the
        // admission bound, so the gate never refuses a decidable instance. Measured
        // max is 40 pairs vs the 512 bound (a 12x margin); the 15 excluded hang
        // files carry tens of thousands of pairs. Skips cleanly if the corpus dir
        // is absent (it is committed in-tree, so normally present).
        use super::{MAX_ACKERMANN_CONGRUENCE_PAIRS, ackermann_congruence_pairs};
        use std::path::Path;
        let roots = [
            "../../corpus/public-curated/non-incremental/QF_UFLIA/cvc5-regress-clean-bounded",
            "../../corpus/public-curated/non-incremental/QF_UF/cvc5-regress-clean-bounded",
        ];
        let mut checked = 0usize;
        let mut max_seen = 0usize;
        for root in roots {
            let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join(root);
            let Ok(entries) = std::fs::read_dir(&dir) else {
                continue;
            };
            for entry in entries.flatten() {
                let path = entry.path();
                if path.extension().and_then(|e| e.to_str()) != Some("smt2") {
                    continue;
                }
                let Ok(text) = std::fs::read_to_string(&path) else {
                    continue;
                };
                let Ok(script) = axeyum_smtlib::parse_script(&text) else {
                    continue;
                };
                let pairs = ackermann_congruence_pairs(&script.arena, &script.assertions);
                max_seen = max_seen.max(pairs);
                assert!(
                    pairs <= MAX_ACKERMANN_CONGRUENCE_PAIRS,
                    "{} would be newly refused ({pairs} pairs > bound)",
                    path.display()
                );
                checked += 1;
            }
        }
        if checked > 0 {
            assert!(max_seen <= MAX_ACKERMANN_CONGRUENCE_PAIRS);
        }
    }

    #[test]
    fn uf_arith_small_instances_decide_identically() {
        // Verdict invariance: small UF+arithmetic instances (below the bound) still
        // decide exactly as before — the admission gate only touches the blowup.
        use super::check_with_uf_arithmetic;
        let config = SolverConfig::default();

        // UNSAT: f(a) != f(b) AND a = b over Int.
        let mut arena = TermArena::new();
        let f = arena.declare_fun("f", &[Sort::Int], Sort::Int).unwrap();
        let a = arena.int_var("a").unwrap();
        let b = arena.int_var("b").unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let fb = arena.apply(f, &[b]).unwrap();
        let ne = {
            let eq = arena.eq(fa, fb).unwrap();
            arena.not(eq).unwrap()
        };
        let a_eq_b = arena.eq(a, b).unwrap();
        let unsat = check_with_uf_arithmetic(&mut arena, &[ne, a_eq_b], &config).unwrap();
        assert_eq!(unsat, CheckResult::Unsat, "congruence refutation must hold");

        // The estimator is well below the bound for this small instance.
        let pairs = super::ackermann_congruence_pairs(&arena, &[ne, a_eq_b]);
        assert!(pairs <= super::MAX_ACKERMANN_CONGRUENCE_PAIRS);
    }
}
