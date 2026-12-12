//! Swappable solving strategies (ADR-0019).
//!
//! A [`Strategy`] is a named solving policy. Every strategy consumes the same
//! IR and [`SolverConfig`] and returns the same [`CheckResult`], and every
//! `sat` is replayed through the ground evaluator against the original
//! assertions — so strategies are interchangeable *and* cross-validatable
//! (running two and diffing verdicts is a first-class operation, the project's
//! "untrusted fast search, trusted small checking" identity applied across
//! engines).
//!
//! Strategies differ only in the memory/completeness/speed tradeoff of *how*
//! they decide:
//!
//! - [`Strategy::EagerPureRust`] — the pure-Rust eager bit-blast + theory
//!   elimination pipeline ([`crate::solve`]). High-memory, complete for `QF_BV`
//!   and the eager-reducible theories, fully checkable. The default, and the
//!   only strategy in the no-C build.
//! - [`Strategy::Oracle`] *(feature `z3`)* — Z3 as a low-memory reference
//!   strategy, selectable for comparison and cross-validation. Not pure-Rust;
//!   its `sat` is still replayed for parity. Its role stays bootstrap/oracle
//!   per ADR-0002 — the default build never requires it.
//!
//! Future low-memory pure-Rust strategies (abstraction-refinement bit-blasting,
//! a native BV theory solver) land behind this same entry point and discipline.
//! See the
//! [solving-strategies note](../../docs/research/03-architecture/solving-strategies-and-memory-model.md).

use axeyum_ir::{TermArena, TermId};
#[cfg(feature = "z3")]
use axeyum_ir::{Value, eval};

use crate::backend::{CheckResult, SolverConfig, SolverError, UnknownKind, UnknownReason};
use crate::{MonotonicInstant as Instant, auto::config_with_remaining_timeout};

/// A named solving policy; see the module-level documentation.
///
/// `#[non_exhaustive]`: more strategies (a low-memory pure-Rust engine, an
/// `Auto` selector) will be added without a breaking change.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
#[non_exhaustive]
pub enum Strategy {
    /// High-memory, pure-Rust eager bit-blast + theory elimination. Default.
    #[default]
    EagerPureRust,
    /// Low-memory, pure-Rust lazy abstraction-refinement: abstracts the heavy
    /// gadgets (`bvmul` and the `bvudiv`/`bvurem`/`bvsdiv`/`bvsrem`/`bvsmod`
    /// family) to fresh variables and refines on demand, so multipliers and
    /// dividers are bit-blasted only when they affect the verdict (ADR-0019).
    /// Sound and complete; `sat` replayed, `unsat` sound by over-approximation.
    LazyBvAbstraction,
    /// Feature-routed selector composing both measured destination-2 levers
    /// (ADR-0037): when the query contains heavy arithmetic gadgets
    /// (`bvmul`/`bvudiv`/…) use [`Strategy::LazyBvAbstraction`] (CEGAR over the
    /// multipliers); otherwise the query is *structural* bit-logic, where the
    /// eager-CNF-size wall is the bottleneck — so run eager **with word-level
    /// preprocessing on** (the full model-sound reduction pipeline), which on the
    /// public p4dfa slice decided 4/113 @3s and 7/113 @20s vs eager's 2/3.
    /// Both branches are sound (`sat` replayed, `unsat` sound); this routes by the
    /// measured shape of the bottleneck, not a cost model.
    Auto,
    /// Low-memory reference oracle (Z3); `sat` is replayed for parity.
    #[cfg(feature = "z3")]
    Oracle,
}

impl Strategy {
    /// A stable, human-readable name for the strategy.
    pub fn name(self) -> &'static str {
        match self {
            Strategy::EagerPureRust => "eager-pure-rust",
            Strategy::LazyBvAbstraction => "lazy-bv-abstraction",
            Strategy::Auto => "auto",
            #[cfg(feature = "z3")]
            Strategy::Oracle => "oracle-z3",
        }
    }

    /// Whether the strategy is part of the pure-Rust (no C/C++) stack.
    pub fn is_pure_rust(self) -> bool {
        match self {
            Strategy::EagerPureRust | Strategy::LazyBvAbstraction | Strategy::Auto => true,
            #[cfg(feature = "z3")]
            Strategy::Oracle => false,
        }
    }
}

/// Decides `assertions` with the chosen [`Strategy`].
///
/// The returned [`CheckResult`] has the same meaning for every strategy; any
/// `sat` model has been replayed through the ground evaluator against the
/// original assertions before it is returned, so no strategy can yield an
/// unsound `sat`.
///
/// # Errors
///
/// Returns [`SolverError`] from the chosen engine (e.g.
/// [`SolverError::Unsupported`] for constructs outside a strategy's fragment,
/// or [`SolverError::Backend`] on a replay/soundness alarm).
pub fn solve_with_strategy(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    strategy: Strategy,
) -> Result<CheckResult, SolverError> {
    match strategy {
        Strategy::EagerPureRust => crate::auto::solve(arena, assertions, config),
        Strategy::LazyBvAbstraction => {
            crate::lazy_bv::check_lazy_bv_abstraction(arena, assertions, config)
        }
        Strategy::Auto => {
            let deadline = config.timeout.and_then(|t| Instant::now().checked_add(t));
            crate::lazy_bv::validate_roots(arena, assertions)?;
            let Some(heavy) = crate::lazy_bv::has_heavy_ops(arena, assertions, deadline) else {
                return Ok(strategy_timeout("strategy selection"));
            };
            let Some(remaining) = config_with_remaining_timeout(config, deadline) else {
                return Ok(strategy_timeout("strategy selection"));
            };
            if heavy {
                crate::lazy_bv::check_lazy_bv_abstraction(arena, assertions, &remaining)
            } else {
                // Structural bit-logic: the eager-CNF-size wall is the bottleneck,
                // and word-level reduction is the measured lever (ADR-0037). Turn
                // preprocessing on for this branch (idempotent if already set);
                // it is model-sound and replay-checked, so `sat`/`unsat` are
                // unaffected — only the encoding shrinks.
                let preprocessed = remaining.with_preprocess(true);
                crate::auto::solve(arena, assertions, &preprocessed)
            }
        }
        #[cfg(feature = "z3")]
        Strategy::Oracle => solve_with_oracle(arena, assertions, config),
    }
}

fn strategy_timeout(stage: &str) -> CheckResult {
    CheckResult::Unknown(UnknownReason {
        kind: UnknownKind::Timeout,
        detail: format!("{stage} deadline expired"),
    })
}

/// Try strategies in order under one shared wall-clock budget. Only
/// `Unknown` and unsupported fragments allow a retry. Resource counters
/// remain local to each backend. Returns the first decision, otherwise the
/// last unknown or, if all strategies declined, the last unsupported error.
/// An empty list returns an incomplete result.
///
/// # Errors
///
/// Invalid inputs and internal failures (including replay alarms) are
/// returned immediately. See [`recommended_portfolio`] for order selection.
pub fn solve_with_portfolio(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    strategies: &[Strategy],
) -> Result<CheckResult, SolverError> {
    if !strategies.is_empty() && config.timeout.is_some_and(|t| t.is_zero()) {
        crate::lazy_bv::validate_roots(arena, assertions)?;
    }
    run_portfolio(config, strategies, |strategy, remaining| {
        solve_with_strategy(arena, assertions, remaining, strategy)
    })
}

fn run_portfolio(
    config: &SolverConfig,
    strategies: &[Strategy],
    mut run: impl FnMut(Strategy, &SolverConfig) -> Result<CheckResult, SolverError>,
) -> Result<CheckResult, SolverError> {
    let deadline = config.timeout.and_then(|t| Instant::now().checked_add(t));
    let mut last_unknown: Option<CheckResult> = None;
    let mut last_error: Option<SolverError> = None;
    for &strategy in strategies {
        let Some(remaining) = config_with_remaining_timeout(config, deadline) else {
            return Ok(last_unknown.filter(|result| matches!(result, CheckResult::Unknown(reason) if reason.kind == UnknownKind::Timeout)).unwrap_or_else(|| strategy_timeout("strategy portfolio")));
        };
        match run(strategy, &remaining) {
            Ok(decided @ (CheckResult::Sat(_) | CheckResult::Unsat)) => return Ok(decided),
            Ok(unknown) => last_unknown = Some(unknown),
            Err(error @ SolverError::Unsupported(_)) => last_error = Some(error),
            Err(error) => return Err(error),
        }
    }
    last_unknown.map_or_else(
        || {
            last_error.map_or_else(
                || {
                    Ok(CheckResult::Unknown(UnknownReason {
                        kind: UnknownKind::Incomplete,
                        detail: "empty strategy portfolio".to_owned(),
                    }))
                },
                Err,
            )
        },
        Ok,
    )
}

/// Order strategies by the query's shape for [`solve_with_portfolio`]: a query with
/// heavy arithmetic gadgets tries the low-memory [`Strategy::LazyBvAbstraction`]
/// first (it sidesteps multiplier bit-blasting) and falls back to the complete
/// [`Strategy::EagerPureRust`]; an arithmetic-free *structural* query uses
/// [`Strategy::Auto`] (eager with word-level preprocessing). Both are pure-Rust and
/// sound; the portfolio's fallback adds power over a single [`Strategy::Auto`] pick
/// when the first choice declines with time left.
#[must_use]
pub fn recommended_portfolio(arena: &TermArena, assertions: &[TermId]) -> Vec<Strategy> {
    if crate::lazy_bv::has_heavy_ops(arena, assertions, None) == Some(true) {
        vec![Strategy::LazyBvAbstraction, Strategy::EagerPureRust]
    } else {
        vec![Strategy::Auto]
    }
}

/// Runs the Z3 oracle strategy and replays any `sat` model for parity with the
/// pure-Rust strategies' trust discipline.
#[cfg(feature = "z3")]
fn solve_with_oracle(
    arena: &TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<CheckResult, SolverError> {
    use crate::backend::SolverBackend;
    let mut backend = crate::z3_backend::Z3Backend::new();
    let result = backend.check(arena, assertions, config)?;
    if let CheckResult::Sat(model) = &result {
        replay_sat(arena, assertions, model)?;
    }
    Ok(result)
}

/// Replays a `sat` model through the ground evaluator; a non-`true` assertion is
/// a soundness alarm, reported as [`SolverError::Backend`].
#[cfg(feature = "z3")]
fn replay_sat(
    arena: &TermArena,
    assertions: &[TermId],
    model: &crate::model::Model,
) -> Result<(), SolverError> {
    let assignment = model.to_assignment();
    for &assertion in assertions {
        match eval(arena, assertion, &assignment) {
            Ok(Value::Bool(true)) => {}
            Ok(_) => {
                return Err(SolverError::Backend(format!(
                    "oracle strategy sat model replay failed: assertion #{} not satisfied",
                    assertion.index()
                )));
            }
            Err(error) => {
                return Err(SolverError::Backend(format!(
                    "oracle strategy sat model replay error on assertion #{}: {error}",
                    assertion.index()
                )));
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod portfolio_tests {
    use super::*;
    use std::time::Duration;

    const PAIR: &[Strategy] = &[Strategy::LazyBvAbstraction, Strategy::EagerPureRust];

    #[test]
    fn replay_alarm_cannot_be_replaced_by_another_decision() {
        let result = run_portfolio(&SolverConfig::default(), PAIR, |strategy, _| {
            assert_eq!(strategy, PAIR[0]);
            Err(SolverError::Backend("failed replay".into()))
        });
        assert!(matches!(result, Err(SolverError::Backend(_))));
    }

    #[test]
    fn unsupported_can_fall_through_and_a_decision_stops_search() {
        let result = run_portfolio(&SolverConfig::default(), PAIR, |strategy, config| {
            assert_eq!(config.timeout, None);
            if strategy == PAIR[0] {
                Err(SolverError::Unsupported("outside fragment".into()))
            } else {
                Ok(CheckResult::Unsat)
            }
        });
        assert!(matches!(result, Ok(CheckResult::Unsat)));
    }

    #[test]
    fn exhausted_budget_never_launches_a_retry() {
        let config = SolverConfig::default().with_timeout(Duration::from_millis(10));
        let result = run_portfolio(&config, PAIR, |strategy, remaining| {
            assert_eq!(strategy, PAIR[0]);
            std::thread::sleep(remaining.timeout.unwrap());
            Ok(strategy_timeout("first arm"))
        })
        .unwrap();
        assert!(matches!(result, CheckResult::Unknown(reason)
            if reason.kind == UnknownKind::Timeout && reason.detail.starts_with("first arm")));
    }
}
