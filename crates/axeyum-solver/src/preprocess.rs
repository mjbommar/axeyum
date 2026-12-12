//! Word-level preprocessing before solving (Track 1, P1.2).
//!
//! [`check_with_preprocessing`] shrinks a conjunction *before* it reaches a
//! backend by running the model-sound term-level passes — `propagate_values`
//! (pin `x = c`), `solve_eqs` (substitute `x = t`), then `elim_unconstrained`
//! (drop invertible-op layers off single-use variables) — composing their
//! [`ModelReconstructionTrail`]s. The backend then solves the smaller,
//! variable-reduced problem; on `sat` the trail reconstructs the eliminated
//! variables and the result is replayed against the **original** assertions, so
//! the returned [`Model`] is over the original query.
//!
//! This must run where the arena is mutable (the passes build substituted terms),
//! so it wraps the backend at the façade layer rather than living inside a
//! [`SolverBackend`], whose `check` takes an immutable arena. It mirrors
//! [`crate::check_with_array_elimination`].
//!
//! **This module is the ONE home for word-level preprocessing (ADR-1811.)**
//! [`reduce_to_fixpoint`] is the reduction and [`replay_preprocessed_model`] is
//! the replay + model build; the front door (`auto::check_auto_preprocessed`)
//! calls both rather than keeping a second copy. What stays at each call site is
//! the policy around them, not the pipeline: `auto` keeps
//! `reduction_shrinks_encoding`, the fall-back-to-unreduced arm and the
//! definite-verdict-survives-the-deadline rule; this module keeps the
//! local-search probe. The round cap is a parameter — this entry point runs to
//! [`MAX_PREPROCESS_ROUNDS`], the front door passes `1`.
//!
//! The two copies existed for months and drifted: `auto` gained the
//! uninterpreted-function carry on 2026-07-02 and this module did not, so a
//! model handed back from here silently dropped every function interpretation.
//! One home means the witness set has one answer and one test.

use crate::MonotonicInstant as Instant;
use std::time::Duration;

use axeyum_ir::{Assignment, TermArena, TermId, Value, eval};
use axeyum_rewrite::{
    DEFAULT_SOLVE_EQS_FUEL, ModelReconstructionTrail, canonicalize_terms, elim_unconstrained,
    propagate_values, solve_eqs_bounded,
};

use crate::backend::{CheckResult, SolverBackend, SolverConfig, SolverError};
use crate::model::Model;

/// Maximum word-level reduction rounds before bit-blasting. Each round runs the
/// model-sound passes once; the loop stops early at a fixpoint (a round that
/// eliminates nothing). A small deterministic cap bounds the cost — fixpoints on
/// real corpora converge in 2–3 rounds; this only guards a pathological oscillation.
const MAX_PREPROCESS_ROUNDS: usize = 8;

/// Checks `assertions` with `backend` after model-sound word-level preprocessing.
///
/// # Errors
///
/// Returns [`SolverError`] from the backend, or [`SolverError::Backend`] if model
/// reconstruction or the original-assertion replay fails (a soundness alarm).
pub fn check_with_preprocessing<B: SolverBackend>(
    backend: &mut B,
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<CheckResult, SolverError> {
    check_with_preprocessing_impl(backend, arena, assertions, config, None)
}

pub(crate) fn check_with_preprocessing_and_local_search<B: SolverBackend>(
    backend: &mut B,
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    local_search_timeout: Duration,
) -> Result<CheckResult, SolverError> {
    check_with_preprocessing_impl(
        backend,
        arena,
        assertions,
        config,
        Some(local_search_timeout),
    )
}

fn check_with_preprocessing_impl<B: SolverBackend>(
    backend: &mut B,
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    local_search_timeout: Option<Duration>,
) -> Result<CheckResult, SolverError> {
    // Reduction, local probing and the backend spend one wall-clock budget.
    let deadline = config.timeout.and_then(|t| Instant::now().checked_add(t));
    let expired = |stage: &str| {
        CheckResult::Unknown(crate::UnknownReason {
            kind: crate::UnknownKind::Timeout,
            detail: format!("preprocessing deadline {stage}"),
        })
    };
    let Some((reduced, trail)) =
        reduce_to_fixpoint(arena, assertions, deadline, MAX_PREPROCESS_ROUNDS)?
    else {
        return Ok(expired("during reduction"));
    };

    let mut local_search_detail = None;
    if let Some(timeout) = local_search_timeout {
        let Some(mut probe_config) = crate::auto::config_with_remaining_timeout(config, deadline)
        else {
            return Ok(expired("before local search"));
        };
        probe_config.timeout = Some(match probe_config.timeout {
            Some(config_timeout) => config_timeout.min(timeout),
            None => timeout,
        });
        match crate::pbls::solve_local_search(arena, &reduced, &probe_config)?.result {
            CheckResult::Sat(model) => {
                // Local search binds only variables still reachable after
                // reduction. A free parameter of an eliminated definition
                // (e.g. y in x = y) can disappear from every reduced root.
                // Supply scalar defaults before reverse definitions overwrite
                // eliminated symbols. Original replay remains mandatory.
                let mut assignment = model.to_assignment();
                for (symbol, _, sort) in arena.symbols() {
                    if matches!(
                        sort,
                        axeyum_ir::Sort::Bool
                            | axeyum_ir::Sort::Int
                            | axeyum_ir::Sort::BitVec(1..=128)
                    ) && assignment.get(symbol).is_none()
                        && let Some(value) = axeyum_ir::well_founded_default(arena, sort)
                    {
                        assignment.set(symbol, value);
                    }
                }
                return replay_preprocessed_model(arena, assertions, &trail, &assignment);
            }
            CheckResult::Unknown(reason) => {
                local_search_detail = Some(reason.detail);
            }
            CheckResult::Unsat => {}
        }
    }

    let Some(remaining) = crate::auto::config_with_remaining_timeout(config, deadline) else {
        return Ok(expired("before backend"));
    };
    let result = backend.check(arena, &reduced, &remaining)?;
    let CheckResult::Sat(model) = result else {
        return Ok(match (result, local_search_detail) {
            (CheckResult::Unknown(mut reason), Some(detail)) => {
                reason.detail = format!(
                    "preprocessed local search declined ({detail}); {}",
                    reason.detail
                );
                CheckResult::Unknown(reason)
            }
            (other, _) => other,
        });
    };
    replay_preprocessed_model(arena, assertions, &trail, &model.to_assignment())
}

/// Runs the model-sound word-level reduction pipeline to a fixpoint, at most
/// `max_rounds` rounds: `canonicalize` → (`propagate_values` → fuel-bounded
/// `solve_eqs` → `elim_unconstrained` → re-`canonicalize`)*.
///
/// This is the ONE home for the reduction (ADR-1811). Both callers share it: this
/// module's [`check_with_preprocessing`], which passes [`MAX_PREPROCESS_ROUNDS`],
/// and the front door (`auto::check_auto_preprocessed`), which passes `1` — the
/// cap the front door's `reduction_shrinks_encoding` guard was calibrated against.
///
/// Returns `Ok(None)` when `deadline` expires mid-reduction; the poll sits before
/// each pass **and inside the round loop**, so a multi-round run cannot outrun the
/// caller's budget between rounds. A partial reduction is discarded rather than
/// returned, because the trail composition is only meaningful as a whole.
///
/// # Errors
///
/// Returns [`SolverError::Backend`] if any reduction pass fails.
pub(crate) fn reduce_to_fixpoint(
    arena: &mut TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
    max_rounds: usize,
) -> Result<Option<(Vec<TermId>, ModelReconstructionTrail)>, SolverError> {
    // Iterate the model-sound reductions to a FIXPOINT (Track 1 perf lever — deeper
    // reduction removes more variables before bit-blasting, which is what relieves
    // the encode budget on real corpora). One pass is not enough: `elim_unconstrained`
    // can expose a fresh constant that `propagate_values`/`solve_eqs` then eliminate,
    // and the re-canonicalization AC-normalizes substituted product trees that reveal
    // further folds. Each pass is model-sound and contributes a reconstruction trail;
    // they compose in pass/round order (reconstructed in reverse). The final replay
    // against the ORIGINAL assertions (in `replay_preprocessed_model`) is the trust
    // anchor — any trail/round composition bug surfaces there as an `Err`, never a
    // wrong `sat`.
    //
    // Canonicalize first: a denotation- and symbol-preserving normalization (e.g.
    // commutative-operand ordering, so `(= (bvmul a b) (bvmul b a))` folds to `true`
    // with no bit-blasting). It eliminates no variables, so it needs no trail.
    if past_deadline(deadline) {
        return Ok(None);
    }
    let mut reduced = canonicalize_terms(arena, assertions)
        .map_err(|error| SolverError::Backend(format!("canonicalize failed: {error}")))?
        .terms;
    let mut trail = ModelReconstructionTrail::new();
    for _round in 0..max_rounds {
        if past_deadline(deadline) {
            return Ok(None);
        }
        // `propagate_values` (pin `x = c`).
        let values = propagate_values(arena, &reduced)
            .map_err(|error| SolverError::Backend(format!("propagate_values failed: {error}")))?;
        let eliminated_values = values.eliminated();
        let (after_values, values_trail) = values.into_parts();
        trail.append(values_trail);
        if past_deadline(deadline) {
            return Ok(None);
        }

        // `solve_eqs_bounded` (substitute `x = t`): the substitution loop is
        // `O(eliminations × nodes)` and runs effectively unbounded on the large public
        // ite-DAGs; the deterministic node-fuel bail keeps it usable at that scale,
        // returning a sound *partial* reduction (un-eliminated equalities stay as
        // ordinary assertions; the trail still reconstructs).
        let eqs = solve_eqs_bounded(arena, &after_values, DEFAULT_SOLVE_EQS_FUEL)
            .map_err(|error| SolverError::Backend(format!("solve_eqs failed: {error}")))?;
        let eliminated_eqs = eqs.eliminated();
        let (after_eqs, eq_trail) = eqs.into_parts();
        trail.append(eq_trail);
        if past_deadline(deadline) {
            return Ok(None);
        }

        // `elim_unconstrained` (T1.2.4): a variable occurring once under
        // `bvadd`/`bvsub`/`bvxor`/`bvnot`/`bvneg` makes that subterm unconstrained, so
        // it is replaced by a fresh variable and the operator dropped (recovered on
        // `sat` via the appended trail). Runs after `solve_eqs` so it sees the reduced
        // form; its inverses reference only surviving + freshly-minted symbols, so
        // appending its trail last (reconstructed first on reverse replay) resolves.
        let unconstrained = elim_unconstrained(arena, &after_eqs)
            .map_err(|error| SolverError::Backend(format!("elim_unconstrained failed: {error}")))?;
        let eliminated_unconstrained = unconstrained.eliminated();
        let (after_unconstrained, unconstrained_trail) = unconstrained.into_parts();
        trail.append(unconstrained_trail);
        if past_deadline(deadline) {
            return Ok(None);
        }

        // Re-canonicalize after substitution. `solve_eqs` inlines `x := t` by raw
        // structural rebuild (`replace_subterms`), so a definition like `s1 = a*(b*c)`
        // substituted into `(not (= s1 s2))` reintroduces un-normalized operator trees
        // that AC-normalize here so the equality folds. Denotation- and
        // symbol-preserving ⇒ no trail.
        reduced = canonicalize_terms(arena, &after_unconstrained)
            .map_err(|error| {
                SolverError::Backend(format!("post-solve canonicalize failed: {error}"))
            })?
            .terms;
        if past_deadline(deadline) {
            return Ok(None);
        }

        // Fixpoint: a round that eliminates no variable means no further reduction is
        // available (the next round would reproduce this one) — stop.
        if eliminated_values + eliminated_eqs + eliminated_unconstrained == 0 {
            break;
        }
    }
    Ok(Some((reduced, trail)))
}

/// Whether `deadline` (if set) has passed.
fn past_deadline(deadline: Option<Instant>) -> bool {
    crate::portfolio::stop_or_past_deadline(deadline)
}

pub(crate) fn replay_preprocessed_model(
    arena: &TermArena,
    assertions: &[TermId],
    trail: &ModelReconstructionTrail,
    assignment: &Assignment,
) -> Result<CheckResult, SolverError> {
    // Reconstruct the eliminated variables, then replay against the ORIGINAL
    // assertions — the same checkable-`sat` discipline as the array path.
    let reconstructed = trail.reconstruct(arena, assignment).map_err(|error| {
        SolverError::Backend(format!(
            "preprocessing model reconstruction failed: {error}"
        ))
    })?;

    for &assertion in assertions {
        match eval(arena, assertion, &reconstructed) {
            Ok(Value::Bool(true)) => {}
            Ok(Value::Bool(false)) => {
                return Err(SolverError::Backend(format!(
                    "preprocessed sat model replay failed: assertion #{} evaluated to false",
                    assertion.index()
                )));
            }
            Ok(value) => {
                return Err(SolverError::Backend(format!(
                    "preprocessed sat model replay failed: assertion #{} evaluated to non-Boolean {value}",
                    assertion.index()
                )));
            }
            Err(error) => {
                return Err(SolverError::Backend(format!(
                    "preprocessed sat model replay failed: assertion #{} failed evaluation: {error}",
                    assertion.index()
                )));
            }
        }
    }

    let mut out = Model::new();
    for (symbol, _name, _sort) in arena.symbols() {
        if let Some(value) = reconstructed.get(symbol) {
            out.set(symbol, value);
        }
    }
    // Carry uninterpreted-function interpretations through too: an inner
    // QF_UFLIA/QF_UFLRA `sat` reconstructs an `Op::Apply` interpretation, and
    // dropping it would leave the returned model unable to replay a UF query
    // (the original assertions reference `f` — `eval` would raise
    // `UnboundFunction`).
    //
    // Two lanes arrived here independently on 2026-09-09 and the merged comment
    // keeps both readings. ADR-1811: this loop existed only in
    // `auto::dispatch_reduced`, so a model handed back through THIS module
    // silently lost every function interpretation. SOUND-1b: that divergence
    // was a LIVE wrong `sat` on the public `check_with_preprocessing` — a
    // backend model carrying `f(5) = 7` replayed fine against `reconstructed`,
    // and the emitted model came back with `functions: []`, so the CALLER's
    // `eval` raised `Err(UnboundFunction(FuncId(0)))` on `(= (f x) 7)`.
    // Same defect class as SOUND-1: the certificate did not carry a
    // distinction its producer made.
    for (func, _name, _params, _result) in arena.functions() {
        if let Some(interp) = reconstructed.function(func) {
            out.set_function(func, interp.clone());
        }
    }
    // Carry the free-division `/0` witness (P2.5): the replay above succeeded
    // *under* this interpretation (the evaluator consults it for a zero
    // divisor), so dropping it here would hand the caller a model that no
    // longer replays — a wrong `sat` through the preprocessed path.
    for (numerator, quotient) in reconstructed.real_div_zeros() {
        out.set_real_div_zero(numerator, quotient);
    }

    // SECOND REPLAY, against the artifact the CALLER actually receives. The loop
    // above checks `reconstructed`, an `Assignment` strictly richer than the
    // `Model` rebuilt from it — which is precisely why the missing function loop
    // stayed invisible here for as long as it did. Re-running the replay through
    // `Model::to_assignment` closes the class rather than the instance: any
    // future component the rebuild forgets becomes a loud failure instead of a
    // silent non-replaying `sat`. Mirrors `euf::project_replay_build`.
    let emitted = out.to_assignment();
    for &assertion in assertions {
        if !matches!(eval(arena, assertion, &emitted), Ok(Value::Bool(true))) {
            return Err(SolverError::Backend(format!(
                "preprocessed sat model does not replay as emitted: assertion #{}",
                assertion.index()
            )));
        }
    }
    Ok(CheckResult::Sat(out))
}
