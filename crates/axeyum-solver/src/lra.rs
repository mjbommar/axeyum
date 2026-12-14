//! Conjunctive linear real arithmetic (`QF_LRA`) by exact-rational
//! Fourier–Motzkin elimination (ADR-0015).
//!
//! [`check_with_lra`] decides a **conjunction** of linear real constraints. Each
//! assertion is parsed into linear atoms (`<`, `<=`, `>`, `>=`, `=` over linear
//! real expressions; `and`/`not` are pushed in, equality splits into two
//! inequalities); arbitrary Boolean structure (`or`, disequality) is out of
//! scope for this first slice and reported `Unsupported` (that needs a
//! `DPLL(T)` layer). The collected constraints are decided by Fourier–Motzkin
//! variable elimination over exact [`Rational`]s. The algorithm is complete for
//! the admitted conjunctive `QF_LRA` shape when its explicit resource guards and
//! current `i128`-backed rational range are not exceeded, and it yields a
//! rational model.
//!
//! **Representation boundary.** Rational operations are exact within that
//! range and use checked arithmetic. Overflow during collection, elimination,
//! comparison, or model replay degrades to [`CheckResult::Unknown`]; overflow
//! while checking a proposed certificate rejects the certificate. No overflow
//! wraps into a `sat` or `unsat` verdict.
//!
//! **Trust.** Fourier–Motzkin is the untrusted search; every `sat` model is
//! replayed through the ground evaluator against the original assertions before
//! it is returned, so a bug in the elimination cannot produce an unsound `sat`.
//! Every `unsat` is backed by a [`FarkasCertificate`] — a nonnegative
//! combination of the original linear constraints that collapses to a constant
//! contradiction (`0 < 0` / `0 <= -c`, `c > 0`). The certificate is rebuilt
//! independently of the elimination (it depends only on the collected atoms and
//! the multipliers) and **self-checked before `unsat` is returned**: a failed
//! check is a [`SolverError::Backend`] soundness alarm, so a bug in
//! Fourier–Motzkin can no more produce an unsound `unsat` than it can an unsound
//! `sat` (ADR-0015). This is the exact-arithmetic dual of DRAT for `QF_BV`:
//! untrusted search, trusted small checking.

use std::collections::{BTreeMap, HashMap};

/// The warm front end for the offline conjunctive `QF_LIA` decider: a per-literal
/// collection cache plus a trail-delta-updated constraint system, driving the
/// same engines this module already exposes.
pub(crate) mod warm;

// Native uses the std clock; wasm uses the `web_time` drop-in (ADR-0017).
#[cfg(not(target_arch = "wasm32"))]
use std::time::{Duration, Instant};
#[cfg(target_arch = "wasm32")]
use web_time::{Duration, Instant};

use axeyum_ir::{Op, Rational, Sort, SymbolId, TermArena, TermId, TermNode, Value, eval};

use crate::backend::{CheckResult, SolverError, UnknownKind, UnknownReason};
use crate::lia_counters;
use crate::model::Model;

/// Whether `deadline` (if set) has passed.
fn past_deadline(deadline: Option<Instant>) -> bool {
    crate::portfolio::stop_or_past_deadline(deadline)
}

/// Non-negative gcd of two `i128`s (`gcd(0, x) = |x|`), for integer-tightening.
/// Callers guard `|a|, |b| < TIGHTEN_COEFF_LIMIT`, so `abs()` cannot overflow.
fn gcd_i128(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        let t = b;
        b = a % b;
        a = t;
    }
    a
}

/// Coefficient/constant magnitude bound for applying integer tightening. Real LIA
/// coefficients are tiny; above this the constraint is left strict (sound, no
/// tightening) so the gcd/`⌊⌋` arithmetic below cannot overflow `i128`.
const TIGHTEN_COEFF_LIMIT: i128 = 1 << 62;

/// Deletion-minimize only small LP-relaxation cores. The lazy UFLIA hard rows
/// currently produce LP cores below this bound; larger supports keep the cheap
/// Farkas-support path instead of paying many extra simplex calls.
const LP_RELAXATION_CORE_MINIMIZE_LIMIT: usize = 24;

/// Checks a conjunctive `QF_LRA` query by exact-rational Fourier–Motzkin
/// elimination. The returned [`Model`] assigns each real variable a
/// [`Value::Real`] and replays against the original assertions.
///
/// # Errors
///
/// Returns [`SolverError::Unsupported`] if an assertion is outside conjunctive
/// linear real arithmetic (disjunction, disequality, nonlinear product, or a
/// non-real term), or [`SolverError::Backend`] if a found model fails to replay
/// (a procedure bug — the soundness alarm).
pub fn check_with_lra(
    arena: &TermArena,
    assertions: &[TermId],
) -> Result<CheckResult, SolverError> {
    check_with_lra_within(arena, assertions, None)
}

/// Like [`check_with_lra`], but bailing to a timely `unknown` once `deadline`
/// (an absolute [`Instant`]) has passed during the Fourier–Motzkin elimination.
///
/// Fourier–Motzkin can blow up combinatorially — each variable elimination
/// replaces `m` lower + `n` upper bounds with `m·n` derived constraints, which
/// compounds across eliminations — so a single `decide` call can run for many
/// seconds with no interruption point, overrunning the caller's deterministic
/// budget. This variant threads the deadline into the elimination loop (checked
/// before each variable is eliminated) and a deterministic constraint-count
/// admission guard, so the call degrades to `unknown` rather than overrunning.
///
/// Bailing to `unknown` is sound — the deadline never converts a `sat`/`unsat`
/// into a wrong verdict — and `deadline == None` is exactly [`check_with_lra`].
///
/// # Errors
///
/// Same as [`check_with_lra`].
pub fn check_with_lra_within(
    arena: &TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
) -> Result<CheckResult, SolverError> {
    Ok(check_with_lra_within_certified(arena, assertions, deadline)?.0)
}

/// [`check_with_lra_within`] that also hands back the Farkas certificate the
/// decision **already built**, instead of dropping it.
///
/// `Some(certificate)` accompanies exactly the `unsat` verdicts that came from a
/// linear refutation; a trivially-`false` assertion yields `unsat` with `None`,
/// because no linear refutation of it exists. The certificate is the one
/// [`decide_within`] self-checked before returning, so it is already verified —
/// but see [`crate::dpll_t`], whose reuse path re-verifies it against the
/// literal set it is applied to, because "this certificate verifies" and "this
/// certificate refutes *that* system" are different statements.
///
/// # Why this exists
///
/// Measured 2026-09-08 on the 22 `QF_LRA` files bound by the lazy-SMT route
/// (`bench-results/watchdog-blind-files-20260908/qf_lra_blind22/`): the
/// refinement loop decided each refuted cube here and then had
/// `lra_farkas_certificate` **decide the identical literal set a second time**
/// to recover the multipliers, at 48.6% of the whole population's wall clock.
/// A `CheckResult` cannot carry the evidence, so the loop could not do anything
/// else; this signature can.
///
/// # Errors
///
/// Same as [`check_with_lra`].
pub(crate) fn check_with_lra_within_certified(
    arena: &TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
) -> Result<(CheckResult, Option<FarkasCertificate>), SolverError> {
    let _phase = crate::phase_breadcrumb::enter("lra:certified");
    Ok(match decide_within(arena, assertions, deadline)? {
        Decision::Sat(model) => (CheckResult::Sat(model), None),
        Decision::UnsatFarkas { certificate, .. } => (CheckResult::Unsat, Some(certificate)),
        Decision::UnsatTrivial(_) => (CheckResult::Unsat, None),
        // Every one of these five is a resource gate, so they share
        // `ResourceLimit` exactly as the single string they replace did. What
        // changes is the DETAIL: it names the gate that fired instead of naming
        // one engine for all of them. The sixth producer -- an `i128` overflow
        // while linearizing -- is not a resource gate and is no longer routed
        // here at all; it is `Decision::Incomplete` below (ADR-2060).
        Decision::GaveUp(gave_up) => (
            CheckResult::Unknown(UnknownReason {
                kind: UnknownKind::ResourceLimit,
                detail: gave_up.detail(),
            }),
            None,
        ),
        Decision::Incomplete(detail) => (
            CheckResult::Unknown(UnknownReason {
                kind: UnknownKind::Incomplete,
                detail,
            }),
            None,
        ),
        Decision::OutOfMemory(detail) => (
            CheckResult::Unknown(UnknownReason {
                kind: UnknownKind::MemoryLimit,
                detail,
            }),
            None,
        ),
    })
}

/// Decides a conjunctive `QF_LRA` query and, on `unsat`, returns the Farkas
/// certificate refuting it.
///
/// Returns `Ok(Some(cert))` when the query is unsatisfiable through
/// Fourier–Motzkin (the certificate is self-checked before it is returned, so a
/// returned certificate always verifies); `Ok(None)` when the query is
/// satisfiable or unsatisfiable only because a literally-`false` assertion was
/// present (a degenerate case that needs no linear refutation). The error cases
/// match [`check_with_lra`].
///
/// # Errors
///
/// Returns [`SolverError::Unsupported`] for non-conjunctive-`QF_LRA` input and
/// [`SolverError::Backend`] if a `sat` model fails to replay or a derived
/// certificate fails its own check (either is a procedure-bug soundness alarm).
pub fn lra_farkas_certificate(
    arena: &TermArena,
    assertions: &[TermId],
) -> Result<Option<FarkasCertificate>, SolverError> {
    lra_farkas_certificate_within(arena, assertions, None)
}

/// [`lra_farkas_certificate`] bounded by an absolute `deadline`.
///
/// The unbounded form is a whole `QF_LRA` decision with no interruption point,
/// so calling it from inside a budgeted search means the budget is not a
/// budget: the lazy-SMT refinement loop checked its deadline once per round and
/// then entered an unbounded Fourier–Motzkin elimination to recover the
/// multipliers. `deadline == None` is exactly [`lra_farkas_certificate`], and a
/// deadline that fires yields `Ok(None)` — the caller's documented "no
/// certificate available" case, which is sound because it only widens the
/// blocking clause.
///
/// # Errors
///
/// Same as [`lra_farkas_certificate`].
pub(crate) fn lra_farkas_certificate_within(
    arena: &TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
) -> Result<Option<FarkasCertificate>, SolverError> {
    match decide_within(arena, assertions, deadline)? {
        Decision::UnsatFarkas { certificate, .. } => Ok(Some(certificate)),
        Decision::Sat(_)
        | Decision::UnsatTrivial(_)
        | Decision::GaveUp(_)
        | Decision::Incomplete(_)
        | Decision::OutOfMemory(_) => Ok(None),
    }
}

/// Returns a **minimal** unsatisfiable core of a conjunctive `QF_LRA` query: the
/// indices (into `assertions`) of a jointly-unsatisfiable subset in which every
/// member is necessary (dropping any one makes the rest satisfiable).
///
/// The Farkas refutation seeds the core — exactly the assertions whose
/// constraints carry a nonzero multiplier participate — and a deterministic
/// deletion pass then removes any still-redundant assertion (re-deciding the
/// shrunk subset with the conjunctive solver, itself Farkas-self-checked). The
/// final core is re-decided as a defensive self-check before return. Returns
/// `Ok(None)` when the query is satisfiable.
///
/// # Errors
///
/// Returns [`SolverError::Unsupported`] for non-conjunctive-`QF_LRA` input, or
/// [`SolverError::Backend`] on a `sat` replay failure, a Farkas self-check
/// failure, or a core that fails to re-decide as `unsat` (all soundness alarms).
pub fn lra_unsat_core(
    arena: &TermArena,
    assertions: &[TermId],
) -> Result<Option<Vec<usize>>, SolverError> {
    match decide(arena, assertions)? {
        Decision::UnsatFarkas {
            certificate,
            origins,
        } => {
            // Seed with the Farkas support: the assertions that actually appear
            // in the refutation.
            let mut core: Vec<usize> = origins
                .iter()
                .zip(&certificate.multipliers)
                .filter(|(_, multiplier)| !multiplier.is_zero())
                .map(|(&origin, _)| origin)
                .collect();
            core.sort_unstable();
            core.dedup();

            // Deletion-based minimization: try removing each member (in a fixed
            // order, so the result is deterministic); keep the removal only if
            // the remainder stays unsatisfiable. The outcome is minimal — every
            // surviving member is necessary.
            let candidates = core.clone();
            for &candidate in &candidates {
                let trial: Vec<TermId> = core
                    .iter()
                    .filter(|&&i| i != candidate)
                    .map(|&i| assertions[i])
                    .collect();
                if !trial.is_empty() && matches!(check_with_lra(arena, &trial)?, CheckResult::Unsat)
                {
                    core.retain(|&i| i != candidate);
                }
            }

            // Defensive self-check: the minimized subset must still be unsat.
            let subset: Vec<TermId> = core.iter().map(|&i| assertions[i]).collect();
            if !matches!(check_with_lra(arena, &subset)?, CheckResult::Unsat) {
                return Err(SolverError::Backend(
                    "lra unsat-core self-check failed: extracted core is satisfiable".to_string(),
                ));
            }
            Ok(Some(core))
        }
        // A literally-`false` assertion is its own (singleton) core.
        Decision::UnsatTrivial(origin) => Ok(Some(vec![origin])),
        Decision::Sat(_)
        | Decision::GaveUp(_)
        | Decision::Incomplete(_)
        | Decision::OutOfMemory(_) => Ok(None),
    }
}

/// Whether the linear-real collector may abstract a real subterm it cannot
/// linearize into an opaque column (ADR-2065).
///
/// An enum rather than a fourth `bool` on [`Collector`], for the same reason
/// [`IntCollector::record_touches`] is one: it is a MODE fixed for the
/// collector's whole life, while `trivially_unsat`, `overflow` and `timed_out`
/// are per-collection state. It also makes every call site say which it means
/// instead of passing a bare `true`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub(crate) enum OpaqueReals {
    /// Refuse the whole query on a subterm outside linear real arithmetic —
    /// the pre-ADR-2065 behaviour, and what every non-opaque entry point uses.
    #[default]
    Refuse,
    /// Admit an uninterpreted real application or real array read as a fresh
    /// opaque column. Sound for `unsat` transfer only; see
    /// [`check_with_lra_opaque_apps_within`].
    Abstract,
}

/// The outcome of deciding a conjunctive `QF_LRA` query, carrying the evidence
/// for each branch.
enum Decision {
    /// Satisfiable; the model has already replayed against the original query.
    Sat(Model),
    /// Unsatisfiable with a self-checked Farkas refutation. `origins[i]` is the
    /// assertion index that atom `i` of the certificate came from, so the
    /// nonzero-multiplier atoms name the participating assertions.
    UnsatFarkas {
        certificate: FarkasCertificate,
        origins: Vec<usize>,
    },
    /// Unsatisfiable because a literally-`false` assertion was present (no
    /// linear refutation is meaningful); carries that assertion's index.
    UnsatTrivial(usize),
    /// A resource gate ended the decision without a verdict; the query is left
    /// undecided (a timely, sound `unknown`). Carries **which** gate fired.
    ///
    /// This variant was the unit `TimedOut`, and the doc comment here said
    /// *"the Fourier–Motzkin elimination did not finish within the wall-clock /
    /// size budget"*. [`check_with_lra_within_certified`] rendered that sentence
    /// faithfully for every producer, and ADR-2045 measured that **34 of 34**
    /// `QF_LRA` rows wearing it had `cube_matrices=0` and
    /// `cube_simplex_calls>0` — the elimination had not built one matrix on any
    /// of them. The wrong claim was here, in the doc, and the string was only
    /// its echo; ADR-2060 split the variant so it cannot be made again.
    GaveUp(GaveUp),
    /// The simplex found a candidate model, but *verifying* it against the
    /// original assertions could not be completed — e.g. an `i128` overflow while
    /// evaluating the model. We cannot certify `sat`, so we decline to a graceful
    /// `unknown` rather than raise a backend error. This is distinct from a model
    /// that definitely *violates* an assertion, which stays a loud soundness alarm
    /// (a procedure bug). Carries a human-readable detail.
    Incomplete(String),
    /// The query was declined because deciding it would not fit, or did not fit,
    /// in `SolverConfig::memory_limit_mb`. Carries the numbers.
    ///
    /// Separate from [`Decision::GaveUp`] because the two demand opposite
    /// fixes and a consumer must not have to guess: `GaveUp` says the search
    /// was too slow or too wide, this says the machine ran out of room. Before
    /// this variant existed the second case was not reported at all — the
    /// process was killed by the kernel OOM killer and there was no verdict to
    /// classify (`docs/research/12-performance/span-log-sweep-2026-09-08.md`).
    OutOfMemory(String),
}

/// Which gate ended a conjunctive `QF_LRA` decision without a verdict.
///
/// **One value per program point that can end a decision this way.** The
/// rendered `unknown` names the gate that actually fired, so a census over the
/// detail string measures the binding cause instead of measuring whichever
/// engine a doc comment happened to mention.
///
/// # Why an enum and not a `String`
///
/// [`Decision::Incomplete`] and [`Decision::OutOfMemory`] carry a `String`, and
/// that is right for them: their details interpolate measured numbers. These do
/// not. The set is closed and known at compile time, and a closed set is what
/// lets [`give_up_reason_tests`] assert that **every** producer has a reason of
/// its own without the test carrying a literal list to go stale against — the
/// list comes from [`GaveUp::ALL`], and a new variant that no test drives fails
/// that test rather than silently inheriting a neighbour's sentence.
///
/// # Why two of the five carry a nested pair
///
/// Reaching the simplex means the elimination already declined, so the honest
/// answer to *"why is this undecided"* is two facts, not one: which gate
/// stopped Fourier–Motzkin, and which one then stopped the simplex. The old
/// string asserted the first and was silent about the second, which is how a
/// simplex cost came to be attributed to an elimination that built zero
/// matrices.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum GaveUp {
    /// [`decide_within`]'s entry poll: the caller's deadline had already passed
    /// (or a portfolio stop was requested) before anything ran. No constraint
    /// was collected and neither engine was entered.
    DeadlineOnEntry,
    /// The deadline passed while linearizing the assertions, so the constraint
    /// system was never finished and neither engine was entered.
    DeadlineCollectingConstraints,
    /// The deadline passed inside the `n`-wide Farkas unit-multiplier loop —
    /// the `32*n^2`-byte allocation [`fm_admission`] prices. This is the one
    /// gate that is genuinely *about* Fourier–Motzkin and it is still not the
    /// elimination: the elimination had not started.
    DeadlineBuildingFarkasMatrix,
    /// Both engines declined, the exact-rational simplex first (it ran ahead of
    /// the elimination under [`crate::lra_route`]) and Fourier–Motzkin after
    /// it. [`simplex_after_elimination`] did not re-run the simplex, because a
    /// second run on the identical system cannot decide what the first did not.
    SimplexThenEliminationDeclined {
        simplex: SimplexDecline,
        fm: FmDecline,
    },
    /// Both engines declined, Fourier–Motzkin first and the exact-rational
    /// simplex fallback after it.
    EliminationThenSimplexDeclined {
        fm: FmDecline,
        simplex: SimplexDecline,
    },
}

impl GaveUp {
    /// The `unknown` detail a caller reads.
    ///
    /// Every sentence names the gate and, where two engines ran, both of them.
    /// A sentence says "not a budget" wherever the gate is not one, because the
    /// defect this type exists to prevent was precisely a clock-shaped sentence
    /// over a size guard and an `i128` overflow.
    ///
    /// Written with `concat!` and not with `\`-continued string literals.
    /// `rustfmt` rejoins a continued literal onto one line and keeps the
    /// continuation's leading indentation INSIDE the string, so the shipped
    /// detail grows runs of spaces that no assertion about substrings would
    /// notice — measured on this very change, and now pinned by
    /// `no_detail_blames_an_engine_that_did_not_run`.
    fn detail(self) -> String {
        match self {
            Self::DeadlineOnEntry => concat!(
                "lra: the deadline had already passed when the conjunctive decider was ",
                "entered (an expired budget or a portfolio stop); no constraint was ",
                "collected and neither engine ran",
            )
            .to_owned(),
            Self::DeadlineCollectingConstraints => concat!(
                "lra: the deadline passed while linearizing the assertions; the ",
                "constraint system was never finished and neither engine ran",
            )
            .to_owned(),
            Self::DeadlineBuildingFarkasMatrix => concat!(
                "lra: the deadline passed building the Fourier–Motzkin unit-multiplier ",
                "matrix; the elimination itself never started",
            )
            .to_owned(),
            Self::SimplexThenEliminationDeclined { simplex, fm } => format!(
                concat!(
                    "lra: both engines declined — the exact-rational simplex ran first ",
                    "and {}, then Fourier–Motzkin {}; the simplex was not re-run on the ",
                    "identical system",
                ),
                simplex.describe(),
                fm.describe(),
            ),
            Self::EliminationThenSimplexDeclined { fm, simplex } => format!(
                concat!(
                    "lra: both engines declined — Fourier–Motzkin {}, then the ",
                    "exact-rational simplex fallback {}",
                ),
                fm.describe(),
                simplex.describe(),
            ),
        }
    }
}

/// Why Fourier–Motzkin elimination stopped without a verdict.
///
/// Three of these five are not the wall clock, and the two overflows are not a
/// resource bound of any kind — they are the fixed `i128` width of the exact
/// rationals being too narrow for this system. All five used to render as
/// *"exceeded the wall-clock / size budget"*.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FmDecline {
    /// The deadline was observed between two variable eliminations.
    DeadlineBetweenVariables,
    /// The deadline was observed inside one variable's `|pos|·|neg|` cross
    /// product, which is uninterruptible between derived rows.
    DeadlineInCrossProduct,
    /// [`MAX_FM_CONSTRAINTS`]: the next cross product would exceed the
    /// deterministic size guard. **Clock-independent** — the same query
    /// declines here on any machine at any budget.
    SizeGuard,
    /// An `i128` overflow in the elimination's exact-rational arithmetic (a
    /// coefficient product, a negation, or a multiplier combination). **Not a
    /// budget of any kind.**
    OverflowEliminating,
    /// An `i128` overflow reconstructing the satisfying model by back
    /// substitution, after the projection was already found feasible. **Not a
    /// budget of any kind**, and the query is in fact satisfiable — we simply
    /// cannot name the point.
    OverflowBackSubstituting,
}

impl FmDecline {
    /// A verb phrase completing "Fourier–Motzkin …".
    fn describe(self) -> &'static str {
        match self {
            Self::DeadlineBetweenVariables => {
                "stopped on the deadline between two variable eliminations"
            }
            Self::DeadlineInCrossProduct => {
                "stopped on the deadline inside a variable's cross product"
            }
            Self::SizeGuard => {
                "hit its deterministic MAX_FM_CONSTRAINTS size guard (a size bound, not the clock)"
            }
            Self::OverflowEliminating => {
                "hit an i128 overflow in its exact-rational arithmetic (not a budget at all)"
            }
            Self::OverflowBackSubstituting => concat!(
                "found the projection feasible but hit an i128 overflow reconstructing ",
                "the model by back substitution (not a budget at all)",
            ),
        }
    }
}

/// Why the exact-rational simplex returned no decision.
///
/// [`simplex_fallback`] returns a [`Decision`] only for a replay-checked `sat`
/// or a re-verified Farkas `unsat`, so it has six ways to hand back nothing and
/// only one of them is a clock. Before ADR-2060 all six arrived at the caller as
/// a single `Ok(None)` and were rendered as a Fourier–Motzkin timeout — the
/// wrong engine and, five times out of six, the wrong kind of event.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SimplexDecline {
    /// The deadline passed while building the dense `n x nvars` tableau rows.
    DeadlineBuildingRows,
    /// An `i128` overflow negating a constraint's constant to form a row's
    /// right-hand side. **Not a budget.**
    OverflowBuildingRows,
    /// A feasible point was found but it did not replay against the original
    /// assertions, so `sat` could not be certified. **Not a budget**, and a
    /// standing signal worth its own count: the model replay is the trust
    /// anchor for every `sat` this route produces.
    ModelDidNotReplay,
    /// The system was infeasible but the transcribed Farkas certificate failed
    /// its own self-check, so `unsat` could not be certified. **Not a budget**,
    /// and the loudest of the six.
    CertificateFailedSelfCheck,
    /// The system was infeasible with no rational Farkas certificate (a
    /// strict-delta refutation), so there was nothing to certify `unsat` with.
    /// **Not a budget.**
    InfeasibleWithoutCertificate,
    /// [`crate::simplex::feasible_within`] itself declined — its own deadline,
    /// its pivot budget, or an exact-arithmetic decline.
    EngineDeclined,
    /// The system was FEASIBLE, but it carried an opaque real column
    /// ([`OpaqueReals::Abstract`]), so the point found is a solution of a
    /// **relaxation** and not a model of the query (ADR-2065). **Not a budget**,
    /// and not a failure of anything: the engine did exactly what it was asked
    /// and the answer does not transfer.
    ///
    /// The seventh cause on a function ADR-2060 had just finished splitting into
    /// six. It is a named decline rather than a silent one for that ADR's own
    /// reason — and for ADR-2065's: measured, a guard here that declined without
    /// naming itself killed ZERO tests when deleted, because the elimination
    /// then declined for its own reason and the verdict was identical.
    OpaqueAbstractionSatisfiable,
}

impl SimplexDecline {
    /// A verb phrase completing "the exact-rational simplex …".
    fn describe(self) -> &'static str {
        match self {
            Self::DeadlineBuildingRows => "stopped on the deadline building its dense tableau rows",
            Self::OverflowBuildingRows => concat!(
                "hit an i128 overflow negating a constraint constant while building its ",
                "rows (not a budget at all)",
            ),
            Self::ModelDidNotReplay => concat!(
                "found a point that did not replay against the original assertions, so ",
                "sat could not be certified (not a budget at all)",
            ),
            Self::CertificateFailedSelfCheck => concat!(
                "found the system infeasible but its Farkas certificate failed the ",
                "self-check, so unsat could not be certified (not a budget at all)",
            ),
            Self::InfeasibleWithoutCertificate => concat!(
                "found the system infeasible with no rational Farkas certificate, a ",
                "strict-delta refutation nothing could certify (not a budget at all)",
            ),
            Self::EngineDeclined => concat!(
                "declined in exact arithmetic (its own deadline, its pivot budget, or a ",
                "zero-divisor decline)",
            ),
            Self::OpaqueAbstractionSatisfiable => concat!(
                "found the opaque-real abstraction feasible, which is a relaxation's ",
                "solution and not a model of the query (not a budget at all)",
            ),
        }
    }
}

/// Why [`eliminate`] bailed out of one variable's elimination.
///
/// It used to return a bare `None` for all four, and [`solve`] recovered
/// *memory* from the sticky watchdog flag and assumed *clock* for everything
/// else — so the size guard and the overflow both left as timeouts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ElimBail {
    /// The wall-clock deadline (or a portfolio stop) fired inside the cross
    /// product.
    Deadline,
    /// The memory watchdog was observed tripped inside the cross product.
    MemoryWatchdog,
    /// The derived system would exceed [`MAX_FM_CONSTRAINTS`].
    SizeGuard,
    /// An `i128` overflow in the exact-rational arithmetic.
    Overflow,
}

/// Why [`collect_constraints`] stopped before it had linearized everything.
///
/// The caller used to re-read the clock to tell these apart, which is a guess
/// made after the fact; this is the observation made where it happens. The
/// precedence is deliberately unchanged: an expired deadline outranks a tripped
/// watchdog, exactly as the re-read did, because the re-read ran after
/// collection returned and would have seen the same expired clock.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CollectDecline {
    /// The deadline had passed (or a portfolio stop was requested).
    Deadline,
    /// The memory watchdog was tripped and the deadline had **not** passed.
    MemoryWatchdog,
}

/// [`collect_constraints`]'s outcome: the collected system, or why there is
/// none.
///
/// An alias and not an enum: one side is a [`Collector`] and the other is a
/// one-byte cause, which is `clippy::large_enum_variant`'s subject, and boxing
/// the big side to quiet it would add an allocation per conjunctive decision on
/// a route that makes thousands of them per solve.
type Collected = Result<Collector, CollectDecline>;

/// [`simplex_fallback`]'s outcome: a certified decision, or why there is none.
/// An alias for the same reason as [`Collected`] — a [`Decision`] carries a
/// [`Model`] and a certificate.
type Attempted = Result<Decision, SimplexDecline>;

/// One conjunctive decision's stage timings, so every exit records the same
/// shape.
///
/// A struct rather than four locals because the decider has five exits and an
/// exit that forgets to record is invisible: the counters would still add up
/// against each other and simply describe fewer decisions than happened. With
/// this, `cube_decisions` is the count of decisions that got past collection
/// and the three timings are that population's.
#[derive(Debug, Clone, Copy, Default)]
struct CubeStages {
    collect: Duration,
    fm: Duration,
    fm_declined: bool,
    simplex: Option<Duration>,
    /// Whether the dense `n x n` Farkas multiplier matrix was allocated. Set at
    /// the tagging loop itself, never inferred from which engine ran, so a
    /// refactor that moves the simplex-first arm below the tagging is visible
    /// in a counter instead of only in the peak RSS of a benchmark nobody is
    /// running that day.
    matrix_built: bool,
}

impl CubeStages {
    fn record(self, staged: bool) {
        if staged {
            crate::lazy_smt_counters::record_cube_stages(
                self.collect,
                self.fm,
                self.fm_declined,
                self.simplex,
                self.matrix_built,
            );
        }
    }
}

fn decide(arena: &TermArena, assertions: &[TermId]) -> Result<Decision, SolverError> {
    decide_within(arena, assertions, None)
}

/// Resident bytes one Farkas multiplier costs.
///
/// **Structural, not sampled.** `Constraint::mult` is a `Vec<Rational>` and a
/// [`Rational`] is two `i128`s, so one entry is exactly 32 bytes of payload; the
/// `Vec` header is 24 bytes per ROW, which at any `n` worth guarding is under
/// 0.1 % of the matrix and is charged anyway by [`fm_multiplier_bytes`].
///
/// It is a count of what the program allocates, so it does not go stale the way
/// a divided peak-RSS figure does — the only thing that could invalidate it is
/// changing `Rational`'s representation, which is what the registry `Basis`
/// naming `Rational` is for.
const BYTES_PER_FARKAS_MULTIPLIER: usize = 32;

/// What the `n` unit multiplier vectors cost, in bytes, before Fourier–Motzkin
/// derives a single row.
///
/// `n` rows of `n` [`Rational`]s plus one `Vec` header each. Quadratic, which
/// is the whole finding: at `n = 28 800` this is **26.5 GB**, and on
/// 2026-09-08 three `QF_LRA` files allocated it under `--memory-limit-mb 8192`
/// and were killed by the kernel at 26.6 GB.
fn fm_multiplier_bytes(n: usize) -> u64 {
    let n = n as u64;
    n.saturating_mul(n)
        .saturating_mul(BYTES_PER_FARKAS_MULTIPLIER as u64)
        .saturating_add(n.saturating_mul(24))
}

/// Prices the multiplier matrix before it is allocated, returning the decline
/// when it does not fit `SolverConfig::memory_limit_mb`.
///
/// # Why an entry guard, when [`MAX_FM_CONSTRAINTS`] already exists
///
/// [`MAX_FM_CONSTRAINTS`] bounds the DERIVED system, inside [`eliminate`].
/// `decide_within` allocated the `n x n` multiplier matrix before calling it,
/// so the one number that could stop a runaway was checked after the runaway
/// allocation had already happened. Measured 2026-09-08: 26.6 GB resident under
/// an 8 GiB limit, killed by the kernel with no verdict and no span-log row
/// (`docs/research/12-performance/span-log-sweep-2026-09-08.md`). This is the
/// same shape as `lra_online`'s ADR-1752 screen — price the allocation in the
/// currency it is made in, before making it — applied to the OFFLINE route,
/// which that ADR did not cover and which is the route those three files
/// actually took.
///
/// # The guard that is deliberately NOT here
///
/// The obvious extra guard is "`n > MAX_FM_CONSTRAINTS` means the first
/// elimination step will refuse anyway, so skip the matrix unconditionally".
/// It was written, and then checked, and it is **wrong**: [`eliminate`] refuses
/// on `out.len() + pos.len() * neg.len()`, and a variable with no NEGATIVE
/// coefficient has `neg` empty, so the product is zero and the step proceeds —
/// dropping the `pos` constraints entirely. A system of 25 000 constraints can
/// therefore enter Fourier–Motzkin legitimately and be decided by it. Skipping
/// the matrix for every large `n` would lose those decisions on the DEFAULT
/// build, where nobody asked for a memory bound.
///
/// So the only gate is the caller's own budget, and it is redundant with the
/// size guard where they overlap: above 20 000 constraints the matrix is
/// already 12.8 GB, so any budget small enough to make the skip worth having
/// refuses here first. The default build's admission behaviour is byte-identical
/// to what it was.
fn fm_admission(n: usize, nvars: usize) -> Option<Decision> {
    let budget = crate::memory_budget::current_limit_bytes()?;
    let projected = fm_multiplier_bytes(n);
    if projected <= budget {
        return None;
    }
    Some(Decision::OutOfMemory(format!(
        "lra: Fourier–Motzkin's Farkas multiplier matrix for {n} constraints over \
         {nvars} variables needs {} MiB at {BYTES_PER_FARKAS_MULTIPLIER} B/multiplier, \
         over memory_limit_mb {} (raise SolverConfig::memory_limit_mb)",
        projected / (1024 * 1024),
        budget / (1024 * 1024),
    )))
}

fn simplex_tableau_bytes(n: usize, nvars: usize) -> u64 {
    let rows = n as u64;
    rows.saturating_mul(rows.saturating_add(nvars as u64))
        .saturating_mul(BYTES_PER_FARKAS_MULTIPLIER as u64)
}

/// Prices the exact-rational simplex retry's dense tableau before
/// [`simplex_fallback`] allocates it, returning the decline when it does not fit.
///
/// It matters more now than it did: a system above [`MAX_FM_CONSTRAINTS`] no
/// longer builds the quadratic multiplier matrix first, so it arrives here
/// directly, and this is then the only remaining unpriced allocation on the
/// route. Same currency and same constant as [`fm_multiplier_bytes`] — a
/// [`Rational`] costs the same whichever matrix holds it, and two gates metering
/// one resource in different units is a defect the config registry exists to
/// make visible.
///
/// # The bound that exists and does not reach here
///
/// `simplex::MAX_TABLEAU_CELLS` is 4 000 000 and is checked in
/// `simplex::Incremental::new` — the INCREMENTAL constructor. `feasible`, which
/// is what this route calls, builds a `Tableau` directly and consults no cell
/// bound at all, so the file above reached 360 million cells against a
/// 4-million ceiling living in the same file. This gate does not change that:
/// it binds only when a caller set `memory_limit_mb`, so the default build's
/// behaviour is unchanged and the gap is reported rather than quietly closed
/// with an untested admission change.
fn simplex_admission(n: usize, nvars: usize) -> Option<Decision> {
    let budget = crate::memory_budget::current_limit_bytes()?;
    let projected = simplex_tableau_bytes(n, nvars);
    if projected <= budget {
        return None;
    }
    Some(Decision::OutOfMemory(format!(
        "lra: the exact-rational simplex retry needs a dense {n} x {} tableau \
         ({n} rows over {nvars} variables plus one slack each), {} MiB at \
         {BYTES_PER_FARKAS_MULTIPLIER} B/cell, over memory_limit_mb {} \
         (raise SolverConfig::memory_limit_mb)",
        n.saturating_add(nvars),
        projected / (1024 * 1024),
        budget / (1024 * 1024),
    )))
}

/// Linearizes every assertion into the collected constraint system, or a
/// [`CollectDecline`] naming why it stopped part-way through.
///
/// Collection is itself a growth site — one `LinExpr` (a `BTreeMap`) per atom,
/// tens of thousands of them on these benchmarks — and it runs before any of
/// the admission gates can price anything, because the constraint count they
/// price is what this loop is producing. One relaxed atomic load per assertion.
///
/// Returns a [`CollectDecline`] rather than the [`Decision`] so the phase name
/// in the refusal stays at the call site, next to the other phases that can
/// produce one — but the *cause* is decided here, where it is observed, rather
/// than guessed by the caller re-reading the clock afterwards.
///
/// # Errors
///
/// Propagates [`Collector::collect`]'s error.
fn collect_constraints(
    arena: &TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
) -> Result<Collected, SolverError> {
    collect_constraints_with_options(arena, assertions, deadline, OpaqueReals::Refuse)
}

/// [`collect_constraints`] with the opaque-real-subterm abstraction selectable.
///
/// **This is the only function in the workspace that can set
/// [`Collector::opaque_reals`]**, which is what makes the `sat`-exit
/// enumeration in ADR-2065 §1 finite and mechanical: the other two `Collector`
/// construction sites ([`collect_constraints`], via this function with
/// [`OpaqueReals::Refuse`], and [`check_with_lra_simplex`]) build a
/// `Collector::default`, whose mode is `Refuse`.
///
/// It carries ADR-2060's [`Collected`] return unchanged. The two changes
/// compose in one direction only and it is worth saying which: ADR-2060 made
/// the DECLINE side say why, and ADR-2065 made the SUCCESS side able to hold an
/// abstracted system. Neither touches the other's half, and the merged function
/// is still the single place the mode can be set — re-derived on the merged
/// tree by `bench-results/real-opaque-20260914/sat-exits.sh`, not assumed.
///
/// # Errors
///
/// Propagates [`Collector::collect`]'s error.
fn collect_constraints_with_options(
    arena: &TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
    opaque_reals: OpaqueReals,
) -> Result<Collected, SolverError> {
    let _phase = crate::phase_breadcrumb::enter("lra:collect");
    let mut ctx = Collector {
        opaque_reals,
        deadline,
        ..Collector::default()
    };
    for (index, &assertion) in assertions.iter().enumerate() {
        if crate::memory_budget::watchdog_tripped() {
            // An expired deadline outranks the tripped watchdog, which is
            // exactly what the caller's after-the-fact `past_deadline` re-read
            // did before ADR-2060 — it ran after collection returned and would
            // have seen this same expired clock. The precedence is preserved on
            // purpose: only the place the cause is DECIDED has moved.
            return Ok(Err(if past_deadline(deadline) {
                CollectDecline::Deadline
            } else {
                CollectDecline::MemoryWatchdog
            }));
        }
        // The wall clock beside the memory watchdog. Linearizing a cube builds
        // a `BTreeMap` per atom, and the refinement loop hands this a cube that
        // GROWS every round, so the per-call cost rises with the round number —
        // the same shape the lazy-SMT loop documents for its own rounds. Until
        // this poll existed the stretch was invisible to the budget.
        //
        // Polled EVERY iteration, not every 64th. A cube can hold fewer than 64
        // assertions and still spend seconds here, so a stride would be a
        // deadline test the workload never reaches — ADR-1906's defect exactly.
        // One `Instant::now()` against a `collect` that linearizes a whole
        // assertion is not a cost worth rationing.
        if past_deadline(deadline) {
            return Ok(Err(CollectDecline::Deadline));
        }
        ctx.current_origin = index;
        ctx.collect(arena, assertion, false)?;
        if ctx.timed_out {
            // `Collector::timed_out` is set at exactly one place, immediately
            // after its own `past_deadline`, so this is a clock observation and
            // not an inference from one.
            return Ok(Err(CollectDecline::Deadline));
        }
    }
    Ok(Ok(ctx))
}

// Linear driver: entry poll, collection, two admission gates, the multiplier
// matrix, the elimination and its four outcome arms. Splitting it would move the
// deadline boundaries away from the stretches they bound, which is the defect
// this function was just repaired for.
#[allow(clippy::too_many_lines)]
fn decide_within(
    arena: &TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
) -> Result<Decision, SolverError> {
    decide_within_with_options(arena, assertions, deadline, OpaqueReals::Refuse)
}

/// [`decide_within`] with the opaque-real abstraction selectable.
///
/// The **only** decision function the abstraction can reach (ADR-2065 §1), and
/// therefore the only one whose `sat` exits have to be closed. There are two of
/// them and both are closed by [`Collector::has_opaque_vars`]: [`replayed_sat`]
/// and [`simplex_fallback`].
///
/// # Errors
///
/// Same as [`decide_within`].
#[allow(clippy::too_many_lines)]
fn decide_within_with_options(
    arena: &TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
    opaque_reals: OpaqueReals,
) -> Result<Decision, SolverError> {
    // Stage clocks, armed only when the lazy-SMT instrument is on: the
    // refinement loop's `theory_ms` is 97.9% of that route's budget after the
    // Farkas fix, and one number for a decider with three stages cannot say
    // which of them to attack. Off, this is one thread-local `bool` read per
    // decision — a decision that collects and eliminates over the whole cube.
    //
    // Polled on ENTRY. The lazy-SMT refinement loops above call this once per
    // theory-conflict scan, so "the caller checks its deadline once per round"
    // leaves a whole round's worth of decisions running past it. Measured
    // 2026-09-12: `dpll_lia::theory_conflicts_for_indices` was on the stack for
    // 1,065 of 1,082 samples of a `QF_UFLRA` run that the harness watchdog then
    // had to kill.
    if past_deadline(deadline) {
        return Ok(Decision::GaveUp(GaveUp::DeadlineOnEntry));
    }
    // A breadcrumb frame, not a counter: on a watchdog kill this is the phase
    // the worker is inside, and every other instrument in this tree records
    // only phases that already returned. One entry per conjunctive decision —
    // coarse enough to be free, fine enough that `enters=` separates "one
    // 24 s decision" from "a refinement loop that made 11,236 of them".
    let _phase = crate::phase_breadcrumb::enter("lra:decide");
    let counting = crate::lazy_smt_counters::enabled();
    let collect_started = counting.then(Instant::now);
    let mut ctx = match collect_constraints_with_options(arena, assertions, deadline, opaque_reals)?
    {
        Ok(ctx) => ctx,
        // Collection declined. It has two reasons and they demand opposite
        // fixes, so it now reports WHICH rather than leaving the caller to
        // re-read the clock and infer one.
        Err(CollectDecline::Deadline) => {
            return Ok(Decision::GaveUp(GaveUp::DeadlineCollectingConstraints));
        }
        Err(CollectDecline::MemoryWatchdog) => {
            return Ok(Decision::OutOfMemory(
                crate::memory_budget::watchdog_decline("lra constraint collection").map_or_else(
                    || "lra: memory budget exceeded while collecting constraints".to_owned(),
                    |reason| reason.detail,
                ),
            ));
        }
    };
    let collect_elapsed = collect_started.map_or(Duration::ZERO, |s| s.elapsed());
    // An `i128` overflow while linearizing poisons the collection: the
    // placeholder constraints are garbage and must not be interpreted. Degrade to
    // a graceful `unknown` BEFORE any constraint is solved (overflow never becomes
    // a wrong sat/unsat).
    //
    // This returned `Decision::TimedOut` until ADR-2060, and was rendered as
    // "Fourier–Motzkin elimination exceeded the wall-clock / size budget" — the
    // wrong engine (neither engine has run at this line) and the wrong kind of
    // event (nothing timed out; the exact rationals are too narrow for this
    // system). `Decision::Incomplete` is where this already belonged: its own
    // doc names "an `i128` overflow" as its example, and it carries
    // `UnknownKind::Incomplete`, which is what "the procedure is incomplete for
    // this query" means. This is the ONE `UnknownKind` this change moves.
    if ctx.overflow {
        CubeStages {
            collect: collect_elapsed,
            ..CubeStages::default()
        }
        .record(counting);
        return Ok(Decision::Incomplete(
            concat!(
                "lra: an i128 overflow while linearizing the assertions left the ",
                "constraint system unusable, so neither engine was run (an ",
                "exact-arithmetic width limit, not a clock and not a memory budget)",
            )
            .to_owned(),
        ));
    }
    if ctx.trivially_unsat {
        CubeStages {
            collect: collect_elapsed,
            ..CubeStages::default()
        }
        .record(counting);
        return Ok(Decision::UnsatTrivial(ctx.trivial_origin.unwrap_or(0)));
    }

    let n = ctx.constraints.len();
    // `variable_count`, not `vars.len()`: with the opaque abstraction on, the
    // opaque columns are real columns of the system and `vars` holds only the
    // symbol ones. Sizing from `vars.len()` would silently truncate every
    // tableau and multiplier vector.
    let nvars = ctx.variable_count();
    let mut stages = CubeStages {
        collect: collect_elapsed,
        ..CubeStages::default()
    };

    // Which engine gets the system first — and this sits ahead of BOTH the
    // Fourier–Motzkin admission gate and the multiplier matrix on purpose,
    // which is a composition neither of the two lanes that met here wrote.
    //
    // The memory lane priced the `32*n^2`-byte unit-multiplier matrix
    // (`fm_admission`, `BYTES_PER_FARKAS_MULTIPLIER`) after finding three
    // `QF_LRA` files reaching 26.6 GB under an 8 GiB flag. This lane found that
    // the elimination that matrix exists for decided **0 of 2,745** cubes on
    // the offline lazy-SMT population. Put together: when the simplex goes
    // first and decides, the matrix is never allocated at all, so the largest
    // allocation on this route is not merely priced, it is not made. The gate
    // still protects the path that does run.
    //
    // `simplex_admission` is checked first for exactly the reason that lane
    // exists: the simplex's own dense `n x (nvars + n)` tableau was the second
    // unpriced matrix. When it refuses, the elimination gets the query and
    // reports its own refusal.
    // Why the simplex declined, when it ran first and declined. Held here
    // rather than in `CubeStages` because it is not a timing and because
    // `simplex_after_elimination` is the only reader: the guard it replaces
    // (`stages.simplex.is_some()`) and `Some(_)` here are set on exactly the
    // same control path, and the `debug_assert!` there ties them together.
    let mut simplex_declined: Option<SimplexDecline> = None;
    if crate::lra_route::configured().simplex_first(n) && simplex_admission(n, nvars).is_none() {
        match simplex_first(arena, assertions, &ctx, counting, &mut stages, deadline)? {
            Ok(decision) => return Ok(decision),
            // ADR-2065, and the ONE decline that does not travel on to the
            // elimination. Every other `SimplexDecline` is a budget or a
            // precision failure that the other engine might still beat, which
            // is why ADR-2060 forwards them as half of a two-engine `GaveUp`.
            // This one is a property of the SYSTEM, not of the engine: the
            // system carries an opaque column, so Fourier-Motzkin would find the
            // same point feasible and decline at `replayed_sat` for the same
            // reason, after a doubly-exponential elimination whose answer is
            // already known.
            //
            // Reported as `Incomplete` and not as a `GaveUp`: nothing here is a
            // resource gate, and `GaveUp`'s own contract is that all five of its
            // variants are. `UnknownKind::Incomplete` is what "the procedure is
            // incomplete for this query" means, which is exactly the situation.
            Err(SimplexDecline::OpaqueAbstractionSatisfiable) => {
                stages.record(counting);
                return Ok(Decision::Incomplete(
                    concat!(
                        "lra simplex: the opaque-real abstraction is feasible, so a ",
                        "relaxation has a solution and the original query has no model ",
                        "this route can produce (not a clock and not a memory budget)",
                    )
                    .to_owned(),
                ));
            }
            Err(why) => simplex_declined = Some(why),
        }
    }

    if let Some(fm_refusal) = fm_admission(n, nvars) {
        // Fourier–Motzkin is not entered at all, so the multiplier matrix is
        // never built. The exact-rational simplex decides the same query
        // without one, and returns a decision only for a replay-checked `sat`
        // or a Farkas-verified `unsat` — so trying it here cannot produce a
        // wrong verdict. Its own dense tableau is priced first, for exactly the
        // reason this branch exists.
        //
        // `stages.simplex.is_none()` guards the composition: when the
        // simplex-first arm above already ran and declined, this would be a
        // SECOND solve of the identical constraint system, which is the shape
        // of the 48.6%-of-budget double-solve removed from `dpll_t` earlier the
        // same day.
        if stages.simplex.is_none()
            && simplex_admission(n, nvars).is_none()
            && let Ok(decision) = simplex_fallback(arena, assertions, &ctx, deadline)?
        {
            return Ok(decision);
        }
        // FM's refusal is the one reported: it is the gate that fired first,
        // and its number is the one the caller would have to raise.
        stages.record(counting);
        return Ok(fm_refusal);
    }

    // Snapshot the original atoms for the (independent) certificate, and the
    // assertion each came from (aligned by index) for unsat-core extraction.
    // Neither reads `Constraint::mult`, so both are taken BEFORE the multiplier
    // matrix exists — which is what lets the matrix be conditional.
    let atoms: Vec<FarkasAtom> = ctx.constraints.iter().map(FarkasAtom::from).collect();
    let origins: Vec<usize> = ctx.constraints.iter().map(|c| c.origin).collect();

    // Tag each collected constraint with a unit multiplier vector so
    // Fourier–Motzkin can accumulate the nonnegative combination behind any
    // contradiction it derives. This is the `32*n^2`-byte allocation
    // `fm_admission` exists to price; see [`BYTES_PER_FARKAS_MULTIPLIER`].
    for (i, constraint) in ctx.constraints.iter_mut().enumerate() {
        // `n` allocations of an `n`-wide exact-rational vector: this loop alone
        // is the `32*n^2` bytes `fm_admission` prices, and `memmove` was 36% of
        // a killed run's profile. It is a place a query spends seconds with the
        // budget unable to see it, so the clock is polled here — every
        // iteration, because `n` itself can be small while each `unit_vec` is
        // large, and a stride would be a check the workload never reaches.
        // `None` reads no clock.
        if past_deadline(deadline) {
            stages.record(counting);
            return Ok(Decision::GaveUp(GaveUp::DeadlineBuildingFarkasMatrix));
        }
        constraint.mult = unit_vec(n, i);
    }
    stages.matrix_built = true;
    let fm_started = counting.then(Instant::now);
    let feasibility = solve(&ctx.constraints, nvars, deadline);
    stages.fm = fm_started.map_or(Duration::ZERO, |s| s.elapsed());
    // Only `Declined` hands the cube to the simplex, so only `Declined` is a
    // decline in the counter's sense; a memory decline hands it to nobody.
    // Every other outcome is recorded here, which is why the `OutOfMemory` arm
    // below records nothing of its own.
    stages.fm_declined = matches!(feasibility, Feasibility::Declined(_));
    if !stages.fm_declined {
        stages.record(counting);
    }
    match feasibility {
        Feasibility::OutOfMemory => {
            // The watchdog observed the process over `memory_limit_mb` while the
            // elimination ran. The simplex retry is deliberately NOT attempted:
            // the process is already over its budget, and the retry allocates a
            // dense `n x nvars` tableau of its own.
            Ok(Decision::OutOfMemory(
                crate::memory_budget::watchdog_decline("lra Fourier–Motzkin elimination")
                    .map_or_else(
                        || "lra: memory budget exceeded during Fourier–Motzkin".to_owned(),
                        |reason| reason.detail,
                    ),
            ))
        }
        Feasibility::Declined(fm) => simplex_after_elimination(
            arena,
            assertions,
            &ctx,
            n,
            nvars,
            counting,
            &mut stages,
            simplex_declined,
            fm,
            deadline,
        ),
        Feasibility::Unsat(multipliers) => {
            let certificate = FarkasCertificate {
                atoms,
                multipliers,
                origins: origins.clone(),
                vars: ctx.vars.clone(),
            };
            if !certificate.verify() {
                return Err(SolverError::Backend(
                    "lra: Farkas unsat certificate failed self-check (Fourier–Motzkin bug)"
                        .to_string(),
                ));
            }
            Ok(Decision::UnsatFarkas {
                certificate,
                origins,
            })
        }
        Feasibility::Bug(message) => Err(SolverError::Backend(message)),
        Feasibility::Sat(values) => replayed_sat(arena, assertions, &ctx, &values),
    }
}

/// Builds a model over the original real symbols from a Fourier–Motzkin
/// feasible point and **replays it against every assertion** — the trust anchor
/// for `sat` on this route.
///
/// # Errors
///
/// A model that definitely violates an assertion is a procedure bug and stays a
/// loud [`SolverError::Backend`] alarm. A model that cannot be *evaluated* (an
/// `i128` overflow in an exact rational comparison) is not a wrong model, only
/// an uncertifiable one, and degrades to [`Decision::Incomplete`].
fn replayed_sat(
    arena: &TermArena,
    assertions: &[TermId],
    ctx: &Collector,
    values: &[Rational],
) -> Result<Decision, SolverError> {
    // SAT EXIT 1 of 2 on this route (ADR-2065 §1), closed.
    //
    // A feasible point of an ABSTRACTED system is a solution of a relaxation,
    // not a model of the query: the opaque columns stand for terms whose value
    // the original query constrains and the abstraction does not. So the
    // abstraction's `sat` carries no information about the original and is
    // reported as `unknown` — the `unsat` direction is the only one that
    // transfers. Mirrors the integer side's `has_opaque_vars` downgrade in
    // `lia_simplex_capped`.
    //
    // Before the model is built, not after: the model would be over
    // `ctx.var_index` only, so it would not even bind the opaque terms, and a
    // replay that "passes" by not mentioning them is exactly the shape of
    // check this repository has shipped wrong verdicts behind.
    if ctx.has_opaque_vars() {
        return Ok(Decision::Incomplete(
            "lra: opaque real-subterm abstraction is satisfiable; a relaxation's model is not a \
             model of the original query"
                .to_owned(),
        ));
    }
    let mut model = Model::new();
    let mut assignment = axeyum_ir::Assignment::new();
    for (&symbol, &index) in &ctx.var_index {
        model.set(symbol, Value::Real(values[index]));
        assignment.set(symbol, Value::Real(values[index]));
    }
    for &assertion in assertions {
        match eval(arena, assertion, &assignment) {
            Ok(Value::Bool(true)) => {}
            Ok(_) => {
                return Err(SolverError::Backend(format!(
                    "lra sat model replay failed: assertion #{} not satisfied",
                    assertion.index()
                )));
            }
            Err(error) => {
                return Ok(Decision::Incomplete(format!(
                    "lra: sat model replay could not be verified (assertion #{}): {error}",
                    assertion.index()
                )));
            }
        }
    }
    Ok(Decision::Sat(model))
}

/// The elimination gave up; decide the same system on the exact-rational
/// simplex if it has not already run and its own tableau is affordable.
///
/// Fourier–Motzkin exhausted its size budget (it is doubly-exponential in the
/// variable count). The simplex (P1.9 · T1.9.2) scales polynomially and is
/// sound here for the same reason it is sound anywhere: it returns a decision
/// only for a replay-checked `sat` or a Farkas-verified `unsat`, and otherwise
/// the elimination's `unknown` stands.
///
/// Two guards, one from each of the lanes that met in this function:
///
/// - `simplex_declined.is_some()` — the simplex-first arm already ran and
///   declined, on the identical constraint system, so a second call cannot
///   decide what the first did not. It carries WHY it declined, because in that
///   case the honest `unknown` names two gates: the one that stopped the
///   simplex and the one that then stopped the elimination.
/// - `simplex_admission` — the simplex's own dense `n x (nvars + n)` tableau
///   was the *second* unpriced matrix behind the 26.6 GB measurement.
///
/// # Errors
///
/// Propagates [`simplex_fallback`]'s error, after recording the stages so a
/// failed decision is still counted.
// The eighth argument is the deadline, and it is the point of the function's
// existence here: without it this arm reached the exact-rational simplex with no
// wall-clock bound at all.
#[allow(clippy::too_many_arguments)]
fn simplex_after_elimination(
    arena: &TermArena,
    assertions: &[TermId],
    ctx: &Collector,
    n: usize,
    nvars: usize,
    counting: bool,
    stages: &mut CubeStages,
    simplex_declined: Option<SimplexDecline>,
    fm: FmDecline,
    deadline: Option<Instant>,
) -> Result<Decision, SolverError> {
    let _phase = crate::phase_breadcrumb::enter("lra:simplex-after-elim");
    if let Some(simplex) = simplex_declined {
        debug_assert!(
            stages.simplex.is_some(),
            "a recorded simplex decline implies the simplex-first arm ran and was timed"
        );
        stages.record(counting);
        return Ok(Decision::GaveUp(GaveUp::SimplexThenEliminationDeclined {
            simplex,
            fm,
        }));
    }
    if let Some(refusal) = simplex_admission(n, nvars) {
        stages.record(counting);
        return Ok(refusal);
    }
    let started = counting.then(Instant::now);
    let fallback = simplex_fallback(arena, assertions, ctx, deadline);
    stages.simplex = Some(started.map_or(Duration::ZERO, |s| s.elapsed()));
    stages.record(counting);
    match fallback? {
        Ok(decision) => Ok(decision),
        Err(simplex) => Ok(Decision::GaveUp(GaveUp::EliminationThenSimplexDeclined {
            fm,
            simplex,
        })),
    }
}

/// Runs the exact-rational simplex on the collected system **before**
/// Fourier–Motzkin, timing it into `stages` and recording the stage split on
/// every exit it owns.
///
/// Both engines are sound and each declines on cases the other decides, so the
/// order is a pure cost choice and the union of what the pair decides does not
/// depend on it. What the order decides is how much of a budget is spent before
/// the cube is decided at all: measured 2026-09-08 over the 22 `QF_LRA` files
/// bound by the offline lazy-SMT loop, Fourier–Motzkin declined on **all 2,745
/// cubes** — a 0% success rate — having spent 96-99.9% of `theory_ms`, 21.5 to
/// 23.7 s of a 24 s budget, reaching its size guard; the simplex then decided
/// every one of those same cubes in 43-696 ms in total. Elimination is doubly
/// exponential in the variable count and the simplex is polynomial, so above
/// `lra_route::SIMPLEX_FIRST_AT_CONSTRAINTS` the elimination goes second.
///
/// `Ok(None)` means the simplex declined and the caller should continue into
/// the elimination; the stage record is then left to the caller, which knows
/// what the elimination went on to do.
///
/// # Errors
///
/// Propagates [`simplex_fallback`]'s error, recording the stages first so a
/// failed decision is still counted.
fn simplex_first(
    arena: &TermArena,
    assertions: &[TermId],
    ctx: &Collector,
    counting: bool,
    stages: &mut CubeStages,
    deadline: Option<Instant>,
) -> Result<Attempted, SolverError> {
    let _phase = crate::phase_breadcrumb::enter("lra:simplex-first");
    let started = counting.then(Instant::now);
    let fallback = simplex_fallback(arena, assertions, ctx, deadline);
    stages.simplex = Some(started.map_or(Duration::ZERO, |s| s.elapsed()));
    match fallback {
        Ok(Ok(decision)) => {
            stages.record(counting);
            Ok(Ok(decision))
        }
        // The decline reason travels to `simplex_after_elimination`, which is
        // where it becomes half of the reported `unknown`. Recording is left to
        // the elimination's own exit, as before.
        Ok(Err(why)) => Ok(Err(why)),
        Err(error) => {
            stages.record(counting);
            Err(error)
        }
    }
}

/// P1.9 · T1.9.2 — feasibility fallback for when Fourier–Motzkin exhausts its size
/// budget: retry on the exact-rational simplex over the **same** collected
/// constraints. Returns `Ok(Decision)` only for a *certified* outcome — a
/// replay-checked `Sat` model, or an `Unsat` whose Farkas certificate re-verifies —
/// and a [`SimplexDecline`] (keep the FM `unknown`) otherwise, so it can never
/// produce a wrong verdict.
///
/// **There are six ways to decline and only one of them is a clock.** Until
/// ADR-2060 all six were one `Ok(None)` and every one of them was rendered to
/// the caller as a Fourier–Motzkin timeout. Two of the six — a model that did
/// not replay and a certificate that failed its self-check — are standing
/// signals about the trust anchors of `sat` and `unsat` on this route, and they
/// had no way to be counted at all.
///
/// Each collected constraint is `Σ cᵢ·xᵢ + k {<,≤} 0`; translated to the simplex
/// row `Σ cᵢ·xᵢ {<,≤} −k`. Because every collected constraint is a `≤`/`<` row, the
/// simplex Farkas multipliers are all `≥ 0` — exactly the nonnegative multipliers a
/// [`FarkasCertificate`] expects, in the same atom order — so the certificate maps
/// across directly and its self-check (`Σ λ·k > 0`, or `= 0` with a strict atom)
/// coincides with the simplex verifier.
///
/// Rows are handed over in the SPARSE form the tableau stores.
/// [ADR-2045] found this function materialising a dense `m × nvars` matrix of
/// [`Rational`] whose only consumer was `densify_to_sparse`, called by the
/// tableau as its first act, and could not price it. [ADR-2055] priced it: over
/// the 74 rows of this route it is **14.0 % of the two allocations** (12.2 %
/// measured as resident-set growth), and on the 40 that abort it is **30.2 % of
/// the bytes the process actually held when it died**. Removing it is a real
/// reduction and it decides **nothing** — measured at net +0 with 0 losses and
/// 0 new aborts over the whole division — because the structure that holds the
/// memory is the TABLEAU, which is `m × (nvars+m)` and **0.0288 % dense**.
// Returns `Result` to match `decide_within`'s style and the `?` call site; the body
// is currently infallible (declines to `Ok(None)` on every non-decision).
#[allow(clippy::unnecessary_wraps)]
fn simplex_fallback(
    arena: &TermArena,
    assertions: &[TermId],
    ctx: &Collector,
    deadline: Option<Instant>,
) -> Result<Attempted, SolverError> {
    let _phase = crate::phase_breadcrumb::enter("lra:simplex-fallback");
    // `variable_count`, not `vars.len()`: with the ADR-2065 abstraction on, the
    // opaque columns are real columns of the system and `vars` holds only the
    // symbol ones. ADR-2055's sparse row build is indifferent to the COUNT --
    // it stores `(index, coeff)` pairs -- but the tableau it feeds is
    // `m x (nvars+m)`, so a truncated `nvars` would size that wrongly.
    let nvars = ctx.variable_count();
    crate::simplex::dense_probe(
        "simplex-fallback-entry",
        &format!("nvars={nvars} constraints={}", ctx.constraints.len()),
    );
    let mut rows: Vec<crate::simplex::SparseConstraint> = Vec::with_capacity(ctx.constraints.len());
    for constraint in &ctx.constraints {
        // The watchdog is still polled per row. The row build is no longer the
        // growth site it was — it is O(nnz) now, not the dense `m × nvars`
        // matrix — but the loop still runs once per constraint on systems
        // reaching 244,460 of them, and `feasible_within_sparse` is about to
        // allocate the tableau, which IS the growth site. One relaxed atomic
        // load.
        if let Some(reason) = crate::memory_budget::watchdog_decline("lra simplex tableau build") {
            return Ok(Ok(Decision::OutOfMemory(reason.detail)));
        }
        // The wall clock at the same boundary. `None` reads no clock.
        if past_deadline(deadline) {
            return Ok(Err(SimplexDecline::DeadlineBuildingRows));
        }
        // `Σ cᵢxᵢ + k {<,≤} 0`  ⇒  `Σ cᵢxᵢ {<,≤} −k`.
        let Some(rhs) = constraint.expr.constant.checked_neg() else {
            return Ok(Err(SimplexDecline::OverflowBuildingRows));
        };
        let rel = if constraint.strict {
            crate::simplex::Rel::Lt
        } else {
            crate::simplex::Rel::Le
        };
        // Ascending by column with no explicit zeros — `BTreeMap` iteration is
        // ascending by key, and this filter reproduces `densify_to_sparse`'s
        // own, so this is the IDENTICAL row the retired dense path produced.
        // That equality is the whole soundness argument for dropping the round
        // trip, and it is tested rather than asserted:
        // `sparse_rows_and_the_dense_round_trip_build_the_same_row` covers it on
        // the shapes that make it interesting (an explicit zero, an all-zero
        // row, a last-column-only row), and
        // `the_sparse_entry_point_decides_exactly_what_the_dense_one_decides`
        // compares the two entry points' VERDICTS over 200 generated systems.
        //
        // The filter is load-bearing and not defensive: `LinExpr::add` retains
        // only nonzeros but `LinExpr::scale` and `bound_constraint` do not, and
        // `lra_online` already filters at its own reader for the same reason.
        //
        // An index `>= nvars` panics either way: out of bounds in the dense
        // vector, and on `feasible_within_sparse`'s assertion here.
        let coeffs: Vec<(usize, Rational)> = constraint
            .expr
            .coeffs
            .iter()
            .filter(|(_, value)| !value.is_zero())
            .map(|(&index, &value)| (index, value))
            .collect();
        rows.push(crate::simplex::SparseConstraint { coeffs, rel, rhs });
    }
    // The row build is complete and still live across the call below, so the
    // resident set here minus the entry reading is what the build itself cost.
    // `dense_cells` is the COUNTERFACTUAL -- what the retired round trip would
    // have allocated -- kept because it is the figure ADR-2055 priced and the
    // one a future reader will want to compare against.
    crate::simplex::dense_probe(
        "dense-rows-built",
        &format!(
            "nvars={nvars} m={} nnz={} dense_cells={}",
            ctx.constraints.len(),
            ctx.constraints
                .iter()
                .map(|c| c.expr.coeffs.len())
                .sum::<usize>(),
            ctx.constraints.len().saturating_mul(nvars),
        ),
    );

    match crate::simplex::feasible_within_sparse(nvars, &rows, deadline) {
        crate::simplex::SimplexOutcome::Feasible(point) => {
            // SAT EXIT 2 of 2 on this route (ADR-2065 §1), closed. Same argument
            // as `replayed_sat`: a relaxation's feasible point is not a model.
            //
            // A NAMED decline, not a bare one -- which is ADR-2060's rule for
            // this function and ADR-2065's finding about this guard arriving at
            // the same place from opposite directions. ADR-2060 split six
            // causes out of one `Ok(None)` because the caller could not tell
            // them apart; ADR-2065 measured that deleting this `if` while it
            // returned a bare decline killed ZERO tests, because the model
            // replay below then declined for its own reason and the verdict was
            // identical. A guard that does not name itself is a guard the next
            // change removes.
            if ctx.has_opaque_vars() {
                return Ok(Err(SimplexDecline::OpaqueAbstractionSatisfiable));
            }
            // Build a model over the original symbols and replay-check it (the trust
            // anchor for `sat`); decline to `unknown` if it does not verify.
            //
            // Keyed through `var_index`, not by `vars` position: the two agree
            // exactly when no opaque column exists, and `var_index` stays right
            // when one does. (The guard above means this loop never runs in that
            // case; it is written correctly anyway, because a guard and an
            // indexing convention that only agree by luck is how the next
            // change here goes wrong.)
            let mut model = Model::new();
            let mut assignment = axeyum_ir::Assignment::new();
            for (&symbol, &index) in &ctx.var_index {
                model.set(symbol, Value::Real(point[index]));
                assignment.set(symbol, Value::Real(point[index]));
            }
            for &assertion in assertions {
                if !matches!(eval(arena, assertion, &assignment), Ok(Value::Bool(true))) {
                    return Ok(Err(SimplexDecline::ModelDidNotReplay));
                }
            }
            Ok(Ok(Decision::Sat(model)))
        }
        crate::simplex::SimplexOutcome::Infeasible(multipliers) if !multipliers.is_empty() => {
            // `multipliers` line up 1:1 with `ctx.constraints` (same build order).
            let atoms: Vec<FarkasAtom> = ctx.constraints.iter().map(FarkasAtom::from).collect();
            let origins: Vec<usize> = ctx.constraints.iter().map(|c| c.origin).collect();
            let certificate = FarkasCertificate {
                atoms,
                multipliers,
                origins: origins.clone(),
                vars: ctx.vars.clone(),
            };
            if certificate.verify() {
                Ok(Ok(Decision::UnsatFarkas {
                    certificate,
                    origins,
                }))
            } else {
                Ok(Err(SimplexDecline::CertificateFailedSelfCheck))
            }
        }
        // Infeasible with no rational certificate (a strict-δ refutation): keep
        // the Fourier–Motzkin `unknown` rather than an uncertified verdict. The
        // guard on the arm above is `!multipliers.is_empty()`, so this arm is
        // reached exactly when the certificate is empty.
        crate::simplex::SimplexOutcome::Infeasible(_) => {
            Ok(Err(SimplexDecline::InfeasibleWithoutCertificate))
        }
        // The engine itself declined: its own deadline, its pivot budget, or an
        // exact-arithmetic decline.
        crate::simplex::SimplexOutcome::Unknown => Ok(Err(SimplexDecline::EngineDeclined)),
    }
}

/// One original linear constraint `sum coeff_i * x_i + constant {<,<=} 0`, in
/// the dense variable indexing used by the elimination. The building block of a
/// [`FarkasCertificate`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FarkasAtom {
    /// Nonzero variable coefficients as `(dense index, coefficient)` pairs,
    /// ascending by index.
    pub coeffs: Vec<(usize, Rational)>,
    /// The constant term.
    pub constant: Rational,
    /// `true` if the relation is strict (`< 0`), `false` for `<= 0`.
    pub strict: bool,
}

impl From<&Constraint> for FarkasAtom {
    fn from(constraint: &Constraint) -> Self {
        FarkasAtom {
            coeffs: constraint
                .expr
                .coeffs
                .iter()
                .filter(|(_, c)| !c.is_zero())
                .map(|(&i, &c)| (i, c))
                .collect(),
            constant: constraint.expr.constant,
            strict: constraint.strict,
        }
    }
}

/// A Farkas refutation of a conjunctive linear real system: a vector of
/// nonnegative multipliers `λ` over the original [`FarkasAtom`]s such that
/// `Σ λ_i · atom_i` collapses to a constant relation that is itself false
/// (`0 < 0`, or `0 <= -c` with `c > 0`). By Farkas' lemma this witnesses
/// infeasibility, and it is checkable with nothing but exact-rational
/// arithmetic over the atoms — independent of how the elimination found it.
#[derive(Debug, Clone)]
pub struct FarkasCertificate {
    /// The original linear constraints, in collection order.
    pub atoms: Vec<FarkasAtom>,
    /// Nonnegative multipliers, one per atom, in the same order.
    pub multipliers: Vec<Rational>,
    /// `origins[i]` is the index, into the original `assertions` slice, of the
    /// atom `atoms[i]`. An inequality assertion contributes exactly one atom; an
    /// equality `a = b` contributes two (the `a − b ≤ 0` and `b − a ≤ 0` bounds),
    /// so several atoms can share one origin. Indices are in atom order (the
    /// deterministic collection order), so this stays a public determinism
    /// promise.
    pub origins: Vec<usize>,
    /// Maps the dense variable index used in [`FarkasAtom::coeffs`] back to its
    /// [`SymbolId`]: a coefficient pair `(idx, c)` refers to symbol `vars[idx]`.
    /// In dense-index (first-seen) order; lets a consumer (e.g. the Craig
    /// interpolant extractor) turn a Farkas combination back into a typed term.
    pub vars: Vec<SymbolId>,
}

impl FarkasCertificate {
    /// Recollect the premises without elimination. Difference logic can
    /// instead cite only the edges of a negative cycle.
    pub(crate) fn verify_for(&self, arena: &TermArena, assertions: &[TermId]) -> bool {
        if !self.verify() || assertions.is_empty() {
            return false;
        }
        if let Ok(Ok(ctx)) = collect_constraints(arena, assertions, None)
            && !ctx.overflow
            && ctx.vars == self.vars
            && ctx
                .constraints
                .iter()
                .map(|c| c.origin)
                .eq(self.origins.iter().copied())
            && ctx
                .constraints
                .iter()
                .map(FarkasAtom::from)
                .eq(self.atoms.iter().cloned())
        {
            return true;
        }
        crate::dl_online::matches_farkas_cycle(arena, assertions, self)
    }

    /// Verifies the refutation from scratch: every multiplier is nonnegative,
    /// at least one is positive, the combined variable coefficients all cancel,
    /// and the combined constant relation is unsatisfiable. Returns `true` iff
    /// the multipliers genuinely refute the atom system.
    #[must_use]
    pub fn verify(&self) -> bool {
        use core::cmp::Ordering;
        if self.atoms.is_empty() || self.atoms.len() != self.multipliers.len() {
            return false;
        }
        let zero = Rational::zero();
        // Overflow-safe sign checks: a multiplier that is not provably `>= 0`
        // (negative, or uncomparable because of an `i128` overflow) refutes the
        // certificate — a failed self-check never licenses a wrong `unsat`.
        if self
            .multipliers
            .iter()
            .any(|m| matches!(m.checked_cmp(&zero), Some(Ordering::Less) | None))
        {
            return false;
        }
        // At least one multiplier must be strictly positive.
        if !self
            .multipliers
            .iter()
            .any(|m| m.checked_cmp(&zero) == Some(Ordering::Greater))
        {
            return false;
        }

        // Combined = Σ λ_i · atom_i. Strictness turns on if any *used* atom is
        // strict (multipliers are nonnegative, so a used atom has λ_i > 0).
        // Any overflow here means the refutation cannot be reconstructed exactly,
        // so we conservatively report it does not verify (overflow never proves an
        // `unsat`).
        let mut coeffs: BTreeMap<usize, Rational> = BTreeMap::new();
        let mut constant = Rational::zero();
        let mut strict = false;
        for (atom, &m) in self.atoms.iter().zip(&self.multipliers) {
            if m.is_zero() {
                continue;
            }
            for &(index, coeff) in &atom.coeffs {
                let entry = coeffs.entry(index).or_insert_with(Rational::zero);
                let Some(term) = coeff.checked_mul(m) else {
                    return false;
                };
                let Some(sum) = (*entry).checked_add(term) else {
                    return false;
                };
                *entry = sum;
            }
            let Some(term) = atom.constant.checked_mul(m) else {
                return false;
            };
            let Some(sum) = constant.checked_add(term) else {
                return false;
            };
            constant = sum;
            if atom.strict {
                strict = true;
            }
        }

        // Every variable must cancel: the derived relation is purely about
        // constants.
        if coeffs.values().any(|c| !c.is_zero()) {
            return false;
        }

        // The derived (true) relation is `constant {<,<=} 0`; it refutes the
        // system iff that relation is in fact false for the constant.
        match constant.checked_cmp(&zero) {
            Some(Ordering::Greater) => true,
            // `0` refutes only a strict `< 0` relation (`0 < 0` is false).
            Some(Ordering::Equal) => strict,
            Some(Ordering::Less) | None => false,
        }
    }
}

/// A unit multiplier vector of length `n` with `1` at position `i`.
fn unit_vec(n: usize, i: usize) -> Vec<Rational> {
    let mut v = vec![Rational::zero(); n];
    v[i] = Rational::integer(1);
    v
}

/// `factor · v`, elementwise; `None` on `i128` overflow (→ `unknown` upstream).
fn scale_vec(v: &[Rational], factor: Rational) -> Option<Vec<Rational>> {
    v.iter().map(|&x| x.checked_mul(factor)).collect()
}

/// `a + b`, elementwise (equal lengths); `None` on overflow (→ `unknown`).
fn add_vec(a: &[Rational], b: &[Rational]) -> Option<Vec<Rational>> {
    a.iter().zip(b).map(|(&x, &y)| x.checked_add(y)).collect()
}

/// A linear expression `sum coeff_i * x_i + constant` over real variables
/// (indexed densely).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct LinExpr {
    coeffs: BTreeMap<usize, Rational>,
    constant: Rational,
}

impl LinExpr {
    fn constant(value: Rational) -> Self {
        Self {
            coeffs: BTreeMap::new(),
            constant: value,
        }
    }

    fn var(index: usize) -> Self {
        let mut coeffs = BTreeMap::new();
        coeffs.insert(index, Rational::integer(1));
        Self {
            coeffs,
            constant: Rational::zero(),
        }
    }

    fn coeff(&self, index: usize) -> Rational {
        self.coeffs
            .get(&index)
            .copied()
            .unwrap_or_else(Rational::zero)
    }

    fn is_constant(&self) -> bool {
        self.coeffs.values().all(|c| c.is_zero())
    }

    /// Exact negation, `None` on `i128` overflow (degrades to `unknown` upstream).
    fn neg(&self) -> Option<Self> {
        self.scale(Rational::integer(-1))
    }

    /// Exact scaling, `None` on `i128` overflow (degrades to `unknown` upstream).
    fn scale(&self, factor: Rational) -> Option<Self> {
        if factor.is_zero() {
            return Some(Self::constant(Rational::zero()));
        }
        let mut coeffs = BTreeMap::new();
        for (&i, &c) in &self.coeffs {
            coeffs.insert(i, c.checked_mul(factor)?);
        }
        Some(Self {
            coeffs,
            constant: self.constant.checked_mul(factor)?,
        })
    }

    /// Exact addition, `None` on `i128` overflow (degrades to `unknown` upstream).
    fn add(&self, other: &Self) -> Option<Self> {
        let mut coeffs = self.coeffs.clone();
        for (&i, &c) in &other.coeffs {
            let entry = coeffs.entry(i).or_insert_with(Rational::zero);
            *entry = (*entry).checked_add(c)?;
        }
        coeffs.retain(|_, c| !c.is_zero());
        Some(Self {
            coeffs,
            constant: self.constant.checked_add(other.constant)?,
        })
    }

    /// Exact subtraction, `None` on `i128` overflow (degrades to `unknown`).
    fn sub(&self, other: &Self) -> Option<Self> {
        self.add(&other.neg()?)
    }
}

/// A constraint `expr <= 0` (or `expr < 0` when `strict`), tagged with the
/// nonnegative combination of original constraints it was derived from (`mult`,
/// indexed by original-constraint position) and the index of the original
/// assertion it came from (`origin`, for unsat-core extraction). Original
/// constraints carry a unit vector; Fourier–Motzkin accumulates `mult` so any
/// derived contradiction names its Farkas multipliers. The collector leaves
/// `mult` empty; [`decide`] fills it in once the constraint count is known.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Constraint {
    expr: LinExpr,
    strict: bool,
    mult: Vec<Rational>,
    origin: usize,
}

#[derive(Default)]
struct Collector {
    var_index: BTreeMap<SymbolId, usize>,
    vars: Vec<SymbolId>,
    /// Column index assigned to each **opaque** real subterm, keyed by
    /// [`TermId`] rather than by [`SymbolId`] — which is the whole structural
    /// difference from the symbol-only map beside it, and the reason this mode
    /// could not simply be switched on (ADR-2065 §2).
    ///
    /// Populated only when [`Collector::allow_opaque_apps`] is set. Keying by
    /// `TermId` is what makes the sharing **sound**: the arena is hash-consed,
    /// so one `TermId` is one term, and two occurrences of it denote the same
    /// real in every model — so giving them one column is a fact about the
    /// original query, not an assumption added by the abstraction.
    opaque_var_index: BTreeMap<TermId, usize>,
    /// Next free column. Symbol columns and opaque columns share ONE index
    /// space, so this replaces `vars.len()` as the column allocator: with
    /// opaque columns present `vars[k]` is no longer column `k`.
    next_var: usize,
    /// When set, a real-sorted subterm the linearizer cannot handle —
    /// specifically an uninterpreted application or an array `select` — becomes
    /// a fresh opaque real column instead of refusing the whole query.
    ///
    /// [`OpaqueReals::Refuse`] on every [`Collector::default`], and settable
    /// only through [`collect_constraints_with_options`], which is reachable
    /// only from [`decide_within_with_options`]. See
    /// [`check_with_lra_opaque_apps_within`] for the soundness statement and for
    /// why the resulting outcome type has no `Sat` variant.
    opaque_reals: OpaqueReals,
    constraints: Vec<Constraint>,
    trivially_unsat: bool,
    /// Set when an `i128` overflow was hit while building a linear expression.
    /// Mirrors `trivially_unsat`: a poisoned collection must NOT be interpreted —
    /// `decide_within` bails to a graceful `unknown` before any constraint is
    /// solved, so the harmless placeholder we substitute for an overflowed
    /// expression can never change a verdict (overflow → `unknown`, full stop).
    overflow: bool,
    /// Index (into the caller's `assertions`) of the assertion currently being
    /// collected; stamped onto every constraint it produces.
    current_origin: usize,
    /// The assertion index of a literally-`false` assertion, if one was seen.
    trivial_origin: Option<usize>,
    /// The wall-clock bound for the collection, or `None` for "no bound".
    ///
    /// It lives on the collector rather than being threaded as an argument
    /// because the recursion below descends through `and`/`not` structure, and
    /// a caller's per-ASSERTION poll is worthless here: a refinement loop hands
    /// this ONE assertion that is a conjunction of thousands of atoms, so a
    /// loop over `assertions` fires its check exactly once. Measured
    /// 2026-09-12 on the `QF_UFLRA` `cpachecker-induction.32_1_cilled…` family:
    /// polling every iteration of `collect_constraints` changed the wall time
    /// by 0.006 s, because the whole cost is inside a single `collect` call.
    deadline: Option<Instant>,
    /// Set once the deadline is observed to have passed; the recursion then
    /// unwinds without doing further work, [`collect_constraints`] reports
    /// [`CollectDecline::Deadline`], and `decide_within` turns that into
    /// [`GaveUp::DeadlineCollectingConstraints`].
    ///
    /// It is set at exactly one place, immediately after that place's own
    /// `past_deadline` call, so it is a clock OBSERVATION and not an inference
    /// from one. That matters: before ADR-2060 the caller re-read the clock
    /// after collection returned in order to guess which of two causes it had
    /// been.
    timed_out: bool,
}

impl Collector {
    /// Unwraps an overflow-checked `LinExpr`; on overflow (`None`) sets the
    /// `overflow` poison flag and returns a harmless zero placeholder so the
    /// collector stays total. The placeholder is never acted on: `decide_within`
    /// checks `overflow` after collection and bails to `unknown` first.
    fn guard(&mut self, expr: Option<LinExpr>) -> LinExpr {
        if let Some(e) = expr {
            e
        } else {
            self.overflow = true;
            LinExpr::constant(Rational::zero())
        }
    }

    fn index_of(&mut self, symbol: SymbolId) -> usize {
        if let Some(&index) = self.var_index.get(&symbol) {
            return index;
        }
        let index = self.next_var;
        self.next_var += 1;
        self.vars.push(symbol);
        self.var_index.insert(symbol, index);
        index
    }

    /// The column for an opaque real subterm, minted on first sight.
    ///
    /// Shares the column space with [`Collector::index_of`]; see
    /// [`Collector::opaque_var_index`] for why keying by [`TermId`] is what
    /// makes the sharing sound.
    fn index_of_opaque(&mut self, term: TermId) -> usize {
        if let Some(&index) = self.opaque_var_index.get(&term) {
            return index;
        }
        let index = self.next_var;
        self.next_var += 1;
        self.opaque_var_index.insert(term, index);
        index
    }

    /// Total column count — symbol columns plus opaque ones.
    ///
    /// Every engine below sizes its vectors from this. `vars.len()` was the old
    /// spelling and is now WRONG whenever an opaque column exists, which is why
    /// no call site keeps it.
    fn variable_count(&self) -> usize {
        self.next_var
    }

    /// Whether this collection abstracted anything. The single predicate every
    /// `sat` exit on this route is gated on; see
    /// [`check_with_lra_opaque_apps_within`].
    fn has_opaque_vars(&self) -> bool {
        !self.opaque_var_index.is_empty()
    }

    /// Collects the linear constraints implied by `term` (a Boolean assertion),
    /// pushing `not` inward via `negated`.
    fn collect(
        &mut self,
        arena: &TermArena,
        term: TermId,
        negated: bool,
    ) -> Result<(), SolverError> {
        if self.timed_out {
            return Ok(());
        }
        // Polled per NODE of the Boolean structure, which is the only boundary
        // that sees this cost: see the `deadline` field for why the caller's
        // per-assertion poll does not. `None` reads no clock.
        if self.deadline.is_some() && past_deadline(self.deadline) {
            self.timed_out = true;
            return Ok(());
        }
        match arena.node(term) {
            TermNode::BoolConst(value) => {
                if *value == negated {
                    // `false` asserted (or `not true`): unsatisfiable.
                    self.trivially_unsat = true;
                    self.trivial_origin.get_or_insert(self.current_origin);
                }
                Ok(())
            }
            TermNode::App {
                op: Op::BoolNot,
                args,
            } => self.collect(arena, args[0], !negated),
            TermNode::App {
                op: Op::BoolAnd,
                args,
            } if !negated => {
                self.collect(arena, args[0], false)?;
                self.collect(arena, args[1], false)
            }
            TermNode::App {
                op: Op::BoolOr,
                args,
            } if negated => {
                // not(a or b) = (not a) and (not b)
                self.collect(arena, args[0], true)?;
                self.collect(arena, args[1], true)
            }
            TermNode::App { op, args }
                if matches!(op, Op::RealLt | Op::RealLe | Op::RealGt | Op::RealGe) =>
            {
                let left = self.linearize(arena, args[0])?;
                let right = self.linearize(arena, args[1])?;
                self.push_comparison(*op, &left, &right, negated);
                Ok(())
            }
            TermNode::App { op: Op::Eq, args } if is_real(arena, args[0]) => {
                if negated {
                    // a != b is a disjunction (a<b or a>b): out of scope.
                    return Err(unsupported("real disequality (needs DPLL(T))"));
                }
                let left = self.linearize(arena, args[0])?;
                let right = self.linearize(arena, args[1])?;
                let diff = self.guard(left.sub(&right));
                let diff_neg = self.guard(diff.neg());
                // a == b  <=>  a - b <= 0  AND  b - a <= 0
                self.constraints.push(Constraint {
                    expr: diff,
                    strict: false,
                    mult: Vec::new(),
                    origin: self.current_origin,
                });
                self.constraints.push(Constraint {
                    expr: diff_neg,
                    strict: false,
                    mult: Vec::new(),
                    origin: self.current_origin,
                });
                Ok(())
            }
            _ => Err(unsupported(
                "assertion is not a conjunctive linear real constraint",
            )),
        }
    }

    /// Pushes the constraint for `left <op> right` (negated if requested),
    /// normalized to `expr <= 0` / `expr < 0`.
    fn push_comparison(&mut self, op: Op, left: &LinExpr, right: &LinExpr, negated: bool) {
        // Resolve the effective relation after negation.
        let effective = if negated { negate_op(op) } else { op };
        // Normalize `lhs REL rhs` to `expr {<=,<} 0`.
        let (expr, strict) = match effective {
            // left < right  =>  left - right < 0
            Op::RealLt => (left.sub(right), true),
            // left <= right =>  left - right <= 0
            Op::RealLe => (left.sub(right), false),
            // left > right  =>  right - left < 0
            Op::RealGt => (right.sub(left), true),
            // left >= right =>  right - left <= 0
            Op::RealGe => (right.sub(left), false),
            _ => unreachable!("push_comparison only handles real order relations"),
        };
        let expr = self.guard(expr);
        self.constraints.push(Constraint {
            expr,
            strict,
            mult: Vec::new(),
            origin: self.current_origin,
        });
    }

    /// Converts a real-sorted term into a linear expression.
    ///
    /// Memoised on `TermId` for the duration of ONE call (ADR-1940): the
    /// `RealAdd`/`RealSub`/`RealMul` arms each recurse into BOTH operands, so on
    /// a `let`-shared DAG the unmemoised call count is the number of
    /// root-to-leaf PATHS -- `2^depth`, with every call at depth <= depth.
    ///
    /// Denotation-identical: the linear expression of a term depends only on
    /// that term and on `self.var_index`, which `index_of` keys by symbol, so a
    /// repeat call already had to return the same expression. `guard` sets a
    /// STICKY `self.overflow`, so a skipped repeat cannot unset it.
    fn linearize(&mut self, arena: &TermArena, term: TermId) -> Result<LinExpr, SolverError> {
        let mut memo: HashMap<TermId, LinExpr> = HashMap::new();
        self.linearize_memo(arena, term, &mut memo)
    }

    fn linearize_memo(
        &mut self,
        arena: &TermArena,
        term: TermId,
        memo: &mut HashMap<TermId, LinExpr>,
    ) -> Result<LinExpr, SolverError> {
        if let Some(hit) = memo.get(&term) {
            return Ok(hit.clone());
        }
        let computed = self.linearize_uncached(arena, term, memo)?;
        memo.insert(term, computed.clone());
        Ok(computed)
    }

    fn linearize_uncached(
        &mut self,
        arena: &TermArena,
        term: TermId,
        memo: &mut HashMap<TermId, LinExpr>,
    ) -> Result<LinExpr, SolverError> {
        match arena.node(term) {
            TermNode::RealConst(value) => Ok(LinExpr::constant(*value)),
            TermNode::Symbol(symbol) if is_real(arena, term) => {
                Ok(LinExpr::var(self.index_of(*symbol)))
            }
            TermNode::App {
                op: Op::RealNeg,
                args,
            } => {
                let a = self.linearize_memo(arena, args[0], memo)?;
                Ok(self.guard(a.neg()))
            }
            TermNode::App {
                op: Op::RealAdd,
                args,
            } => {
                let a = self.linearize_memo(arena, args[0], memo)?;
                let b = self.linearize_memo(arena, args[1], memo)?;
                Ok(self.guard(a.add(&b)))
            }
            TermNode::App {
                op: Op::RealSub,
                args,
            } => {
                let a = self.linearize_memo(arena, args[0], memo)?;
                let b = self.linearize_memo(arena, args[1], memo)?;
                Ok(self.guard(a.sub(&b)))
            }
            TermNode::App {
                op: Op::RealMul,
                args,
            } => {
                let a = self.linearize_memo(arena, args[0], memo)?;
                let b = self.linearize_memo(arena, args[1], memo)?;
                // Linear: at least one factor must be a constant.
                if a.is_constant() {
                    Ok(self.guard(b.scale(a.constant)))
                } else if b.is_constant() {
                    Ok(self.guard(a.scale(b.constant)))
                } else {
                    Err(unsupported("nonlinear real multiplication"))
                }
            }
            // The opaque arm, and the ONE place the abstraction is introduced.
            //
            // A real-sorted uninterpreted application (`(log x)`, `(divide x
            // y)` — in `AUFLIRA` these are *declared* functions, so plain
            // opaque reals) or array read (`(select a i)`) denotes SOME real in
            // any model of the original query. Replacing it by a fresh column
            // constrained by nothing is therefore a **relaxation**: every model
            // of the original extends to a solution of the abstraction, so
            //
            //     abstraction unsat  ⟹  original unsat
            //
            // and that is the only direction anything below is allowed to use.
            // The converse is false — a solution of the abstraction need not
            // respect functional congruence, the array axioms, or what `log`
            // actually is — which is why the entry point's outcome type has no
            // `Sat` variant at all.
            //
            // Deliberately NOT a blanket "any real subterm": nonlinear products
            // and real division keep refusing, because turning their refusal
            // into a weak `unknown` would take the query away from routes that
            // can still decide it. The arms here are exactly the two shapes
            // ADR-2050 measured refusing (`Op::Apply`, `Op::Select`).
            TermNode::App {
                op: Op::Apply(_) | Op::Select,
                ..
            } if self.opaque_reals == OpaqueReals::Abstract && is_real(arena, term) => {
                Ok(LinExpr::var(self.index_of_opaque(term)))
            }
            _ => Err(unsupported(
                "non-linear or non-real subterm in a constraint",
            )),
        }
    }
}

/// The result of Fourier–Motzkin solving: a satisfying assignment, a refuting
/// nonnegative multiplier vector over the original constraints, or a procedure
/// bug (a feasible projection whose model could not be reconstructed — which
/// cannot happen for correct elimination, so it is reported, never silently
/// turned into `unsat`).
enum Feasibility {
    Sat(Vec<Rational>),
    Unsat(Vec<Rational>),
    Bug(String),
    /// Elimination stopped before a verdict; left undecided (a sound `unknown`
    /// upstream). Carries **why**.
    ///
    /// This was the unit `TimedOut` and its doc said "the wall-clock deadline or
    /// the size guard", which already understated it: two of its producers are
    /// `i128` overflows and are neither. See [`FmDecline`].
    Declined(FmDecline),
    /// The memory watchdog observed the process over `memory_limit_mb` while the
    /// elimination ran; left undecided.
    ///
    /// Distinct from [`Feasibility::Declined`] because the caller must not
    /// answer a memory decline by starting the simplex retry, which allocates a
    /// dense `n x nvars` tableau on a process that is already over budget.
    OutOfMemory,
}

/// Hard ceiling on the number of constraints any single Fourier–Motzkin
/// elimination step may produce. Each step replaces the `pos`/`neg` bound sets
/// with their `|pos|·|neg|` cross product, so a deeply coupled system can blow
/// up double-exponentially in *one* `decide` call — uninterruptibly, since the
/// elimination is a tight loop with no theory callbacks. Above this bound the
/// step declines to `unknown` deterministically (independent of the clock), so
/// the result is reproducible regardless of machine speed.
const MAX_FM_CONSTRAINTS: usize = 20_000;

/// Fourier–Motzkin over `nvars` variables. Each input constraint must already
/// carry a multiplier vector (a unit vector for originals); elimination
/// accumulates these so an infeasible residual constant constraint reports the
/// Farkas multipliers that produced it.
fn solve(constraints: &[Constraint], nvars: usize, deadline: Option<Instant>) -> Feasibility {
    let _phase = crate::phase_breadcrumb::enter("lra:fm-solve");
    // Eliminate variables n-1, n-2, ..., 0, saving the system before each
    // elimination so the model can be reconstructed by forward substitution.
    let mut saved: Vec<(usize, Vec<Constraint>)> = Vec::with_capacity(nvars);
    let mut current = constraints.to_vec();
    for v in (0..nvars).rev() {
        // Wall-clock bound: this loop is uninterruptible (a tight exact-rational
        // cross product per step), so a long elimination would overrun the
        // caller's deterministic budget. Bail to a timely `unknown` instead.
        if past_deadline(deadline) {
            return Feasibility::Declined(FmDecline::DeadlineBetweenVariables);
        }
        // Memory bound, at the same boundary as the wall-clock one. `saved`
        // keeps a full CLONE of the system per variable, so this loop's
        // footprint grows monotonically with no ceiling of its own; the check
        // is one relaxed atomic load (`memory_budget::watchdog_tripped`), which
        // is why it can sit here where a `/proc` read at 9.4 us could not.
        if crate::memory_budget::watchdog_tripped() {
            return Feasibility::OutOfMemory;
        }
        saved.push((v, current.clone()));
        match eliminate(&current, v, deadline) {
            Ok(next) => current = next,
            Err(ElimBail::MemoryWatchdog) => return Feasibility::OutOfMemory,
            // The sticky watchdog flag keeps its PRECEDENCE over a clock, size
            // or overflow bail, exactly as before ADR-2060: a process already
            // over budget must not be handed to the simplex retry, whatever
            // else also went wrong. What changed is that the other three no
            // longer collapse into one another once the watchdog is quiet.
            Err(_) if crate::memory_budget::watchdog_tripped() => {
                return Feasibility::OutOfMemory;
            }
            Err(ElimBail::Deadline) => {
                return Feasibility::Declined(FmDecline::DeadlineInCrossProduct);
            }
            Err(ElimBail::SizeGuard) => return Feasibility::Declined(FmDecline::SizeGuard),
            Err(ElimBail::Overflow) => {
                return Feasibility::Declined(FmDecline::OverflowEliminating);
            }
        }
    }
    // After eliminating every variable, only constant constraints remain. The
    // first infeasible one carries the Farkas multipliers of its derivation.
    for c in &current {
        if !constant_feasible(c) {
            return Feasibility::Unsat(c.mult.clone());
        }
    }

    let mut model = vec![Rational::zero(); nvars];
    // Assign v = 0, 1, ..., n-1 (reverse of elimination order).
    for (v, system) in saved.iter().rev() {
        match pick_value(system, &model, *v) {
            PickValue::Value(value) => model[*v] = value,
            // Overflow during back-substitution: degrade to a graceful `unknown`
            // (never a wrong verdict, never a spurious `Bug` soundness alarm).
            // The projection is already known FEASIBLE here — the query is
            // satisfiable and we merely cannot name the point — so reporting it
            // as an exhausted budget was the least informative label available.
            PickValue::Overflow => {
                return Feasibility::Declined(FmDecline::OverflowBackSubstituting);
            }
            PickValue::NoValue => {
                return Feasibility::Bug(format!(
                    "lra: feasible projection but no value for variable {v} (Fourier–Motzkin bug)"
                ));
            }
        }
    }
    Feasibility::Sat(model)
}

/// Fourier–Motzkin elimination of variable `v` from a constraint system,
/// carrying each derived constraint's nonnegative multiplier combination.
///
/// Returns an [`ElimBail`] (a sound `unknown` upstream) naming which of the
/// four bails fired: the wall-clock `deadline`, the memory watchdog, the
/// deterministic [`MAX_FM_CONSTRAINTS`] size guard against the `|pos|·|neg|`
/// cross-product blowup, or an `i128` overflow in the exact-rational arithmetic.
///
/// It returned a bare `None` for all four until ADR-2060, and [`solve`] then
/// recovered *memory* from the sticky watchdog flag and assumed *clock* for
/// everything else — so the size guard and the overflow both reached the caller
/// as timeouts.
fn eliminate(
    system: &[Constraint],
    v: usize,
    deadline: Option<Instant>,
) -> Result<Vec<Constraint>, ElimBail> {
    let mut out = Vec::new();
    let mut pos = Vec::new();
    let mut neg = Vec::new();
    let zero = Rational::zero();
    for c in system {
        let a = c.expr.coeff(v);
        if a.is_zero() {
            out.push(c.clone());
        } else {
            // Overflow here (uncomparable sign) degrades to `unknown`, never a
            // wrong verdict.
            match a.checked_cmp(&zero).ok_or(ElimBail::Overflow)? {
                core::cmp::Ordering::Greater => pos.push(c),
                core::cmp::Ordering::Less => neg.push(c),
                core::cmp::Ordering::Equal => out.push(c.clone()),
            }
        }
    }
    // Deterministic size guard: refuse a cross product that would blow past the
    // admission bound before doing the (potentially huge, uninterruptible) work.
    if out
        .len()
        .saturating_add(pos.len().saturating_mul(neg.len()))
        > MAX_FM_CONSTRAINTS
    {
        return Err(ElimBail::SizeGuard);
    }
    for p in &pos {
        for n in &neg {
            // One side of the cross product can contain nearly the full row cap,
            // so an outer-loop-only check can still overrun by seconds. Poll per
            // derived row when timed; untimed calls retain the original hot path.
            if deadline.is_some() && past_deadline(deadline) {
                return Err(ElimBail::Deadline);
            }
            // The cross product is where the derived rows (and their multiplier
            // vectors, each `n` `Rational`s wide) are allocated, so it is the
            // one place inside FM where memory grows per iteration. One relaxed
            // atomic load. The caller used to have to ask the watchdog why the
            // `None` came; the bail now says so itself.
            if crate::memory_budget::watchdog_tripped() {
                return Err(ElimBail::MemoryWatchdog);
            }
            let a = p.expr.coeff(v); // > 0
            let b = n.expr.coeff(v); // < 0
            // Positive combination (-b)*p + a*n cancels v; both scalars are
            // positive, so the multiplier combination stays nonnegative.
            // Coefficient blowup mid-elimination overflows `i128`; degrade to a
            // graceful `unknown` (`None`) rather than panic or wrong-answer.
            let neg_b = b.checked_neg().ok_or(ElimBail::Overflow)?;
            let combined = p
                .expr
                .scale(neg_b)
                .ok_or(ElimBail::Overflow)?
                .add(&n.expr.scale(a).ok_or(ElimBail::Overflow)?)
                .ok_or(ElimBail::Overflow)?;
            let mult = add_vec(
                &scale_vec(&p.mult, neg_b).ok_or(ElimBail::Overflow)?,
                &scale_vec(&n.mult, a).ok_or(ElimBail::Overflow)?,
            )
            .ok_or(ElimBail::Overflow)?;
            out.push(Constraint {
                expr: combined,
                strict: p.strict || n.strict,
                mult,
                // `origin` is meaningful only on the original constraints (the
                // unsat core reads it there, indexed by the multiplier vector);
                // a derived constraint carries a placeholder.
                origin: p.origin,
            });
        }
    }
    Ok(out)
}

/// Whether a constant constraint `c <op> 0` holds.
fn constant_feasible(c: &Constraint) -> bool {
    let value = c.expr.constant;
    if c.strict {
        value < Rational::zero()
    } else {
        value <= Rational::zero()
    }
}

/// Outcome of [`pick_value`]: a feasible value, a genuine no-value (a
/// Fourier–Motzkin bug — reported, never silently turned into `unsat`), or an
/// `i128` overflow during back-substitution (degrades to a graceful `unknown`).
enum PickValue {
    Value(Rational),
    NoValue,
    Overflow,
}

/// Picks a feasible value for variable `v`, given that variables before it in
/// `model` are already assigned, using `system` (which contains only variables
/// `0..=v`). Any `i128` overflow yields [`PickValue::Overflow`] (→ `unknown`).
fn pick_value(system: &[Constraint], model: &[Rational], v: usize) -> PickValue {
    use core::cmp::Ordering;
    let zero = Rational::zero();
    // (bound value, strict) for lower and upper bounds on x_v.
    let mut lower: Option<(Rational, bool)> = None;
    let mut upper: Option<(Rational, bool)> = None;
    for c in system {
        let a = c.expr.coeff(v);
        // Substitute already-assigned variables (< v) and v's own coefficient is
        // handled separately; everything else must be 0 in this system.
        let mut rest = c.expr.constant;
        for (&i, &coeff) in &c.expr.coeffs {
            if i != v {
                let Some(term) = coeff.checked_mul(model[i]) else {
                    return PickValue::Overflow;
                };
                let Some(sum) = rest.checked_add(term) else {
                    return PickValue::Overflow;
                };
                rest = sum;
            }
        }
        if a.is_zero() {
            // Constant (in x_v) constraint: rest <op> 0 must hold (compared to
            // zero, so the cross-multiplication never overflows).
            let ok = if c.strict { rest < zero } else { rest <= zero };
            if !ok {
                return PickValue::NoValue;
            }
            continue;
        }
        // a*x_v + rest <op> 0  =>  x_v <op'> -rest/a.
        let Some(bound) = rest.checked_neg().and_then(|nr| nr.checked_div(a)) else {
            return PickValue::Overflow;
        };
        // Sign of `a` decides upper vs lower; compared to zero, never overflows.
        match a.cmp(&zero) {
            Ordering::Greater => {
                if update_bound(&mut upper, bound, c.strict, false).is_none() {
                    return PickValue::Overflow;
                }
            }
            Ordering::Less => {
                if update_bound(&mut lower, bound, c.strict, true).is_none() {
                    return PickValue::Overflow;
                }
            }
            Ordering::Equal => unreachable!("a is non-zero here"),
        }
    }

    match choose(lower, upper) {
        Some(value) => PickValue::Value(value),
        None => PickValue::Overflow,
    }
}

/// Tightens a lower (`is_lower`) or upper bound with a new candidate. Returns
/// `None` on an `i128` overflow during the bound comparison (→ `unknown`).
fn update_bound(
    slot: &mut Option<(Rational, bool)>,
    value: Rational,
    strict: bool,
    is_lower: bool,
) -> Option<()> {
    use core::cmp::Ordering;
    match slot {
        None => *slot = Some((value, strict)),
        Some((current, current_strict)) => {
            let order = value.checked_cmp(current)?;
            let tighter = if is_lower {
                order == Ordering::Greater
            } else {
                order == Ordering::Less
            };
            if tighter {
                *slot = Some((value, strict));
            } else if order == Ordering::Equal {
                *current_strict = *current_strict || strict;
            }
        }
    }
    Some(())
}

/// Chooses a value satisfying the lower/upper bounds. The caller (a feasible
/// system) guarantees a value exists; the returned value is replayed anyway.
/// `None` on an `i128` overflow building the midpoint (→ `unknown`).
fn choose(lower: Option<(Rational, bool)>, upper: Option<(Rational, bool)>) -> Option<Rational> {
    use core::cmp::Ordering;
    let half = Rational::new(1, 2);
    let value = match (lower, upper) {
        (Some((lo, _)), Some((hi, _))) => {
            match lo.checked_cmp(&hi)? {
                Ordering::Less => lo.checked_add(hi)?.checked_mul(half)?,
                // lo >= hi (equality pin); strict conflicts are caught by replay.
                _ => lo,
            }
        }
        (Some((lo, strict)), None) => {
            if strict {
                lo.checked_add(Rational::integer(1))?
            } else {
                lo
            }
        }
        (None, Some((hi, strict))) => {
            if strict {
                hi.checked_sub(Rational::integer(1))?
            } else {
                hi
            }
        }
        (None, None) => Rational::zero(),
    };
    Some(value)
}

fn negate_op(op: Op) -> Op {
    match op {
        Op::RealLt => Op::RealGe,
        Op::RealLe => Op::RealGt,
        Op::RealGt => Op::RealLe,
        Op::RealGe => Op::RealLt,
        _ => unreachable!("negate_op only handles real order relations"),
    }
}

fn is_real(arena: &TermArena, term: TermId) -> bool {
    arena.sort_of(term) == Sort::Real
}

fn unsupported(what: &str) -> SolverError {
    SolverError::Unsupported(format!("QF_LRA: {what}"))
}

// ---------------------------------------------------------------------------
// Unbounded QF_LIA by branch-and-bound over the exact-rational simplex.
//
// The same simplex that decides QF_LRA decides the *relaxation* of an integer
// problem; branch-and-bound on fractional integer variables closes the gap.
// Unlike bounded bit-blasting (sat-only), this is sound for BOTH `sat` and
// `unsat`:
//   - `sat`: an all-integer simplex point, replayed through the evaluator;
//   - `unsat`: a fully-closed branch tree — every leaf's LP relaxation is
//     infeasible, and `x <= floor(v)` OR `x >= floor(v)+1` is exhaustive over
//     the integers, so no integer solution exists.
// A node budget bounds the search; exhaustion yields `unknown`, never a wrong
// verdict.
// ---------------------------------------------------------------------------

/// Node budget for LIA branch-and-bound when the caller set **no** wall clock;
/// on exhaustion the result is `unknown`.
///
/// This is the deterministic backstop for deadline-free callers (the proof and
/// interpolant routes, unit tests): with no clock to bound the search, the node
/// count is the only reproducible stop.
const MAX_LIA_BNB_NODES: u64 = 50_000;

/// Node budget for LIA branch-and-bound when the caller **did** set a wall clock.
///
/// A fixed 50 000-node cap is a deadline in a node-count costume: on the `QF_LIA`
/// `CAV_2009_benchmarks` family it fired after 0.11–0.31 s of a 24 s budget —
/// about 1% used — and the `Unknown` it produces short-circuits the rest of
/// `dispatch_int_linear_refuters`, so the remaining 99% of the budget bought
/// nothing at all. When a deadline exists it is the meaningful resource bound
/// (`lia_branch_and_bound` polls it at every node), so the node cap steps back
/// to a pure runaway-memory backstop.
const MAX_LIA_BNB_NODES_DEADLINED: u64 = 20_000_000;

const LIA_BNB_DEADLINE: &str = "wall-clock deadline passed";

/// The `unknown` a branch-and-bound run owes its caller, naming the stop that
/// actually fired (see [`LiaBnb::Unknown`]).
fn lia_bnb_undecided(cause: &'static str, node_cap: u64) -> CheckResult {
    CheckResult::Unknown(UnknownReason {
        kind: if cause == LIA_BNB_DEADLINE {
            UnknownKind::Timeout
        } else {
            UnknownKind::Incomplete
        },
        detail: format!("QF_LIA branch-and-bound undecided: {cause} (node cap {node_cap})"),
    })
}

fn lia_collection_timeout() -> CheckResult {
    CheckResult::Unknown(UnknownReason {
        kind: UnknownKind::Timeout,
        detail: "lia simplex: wall-clock deadline passed while collecting integer constraints"
            .to_owned(),
    })
}

/// The branch-and-bound node budget for a caller with (or without) a wall clock.
pub(crate) fn lia_bnb_node_cap(deadline: Option<Instant>) -> u64 {
    if deadline.is_some() {
        MAX_LIA_BNB_NODES_DEADLINED
    } else {
        MAX_LIA_BNB_NODES
    }
}

/// Decides a conjunctive `QF_LIA` query by branch-and-bound over the
/// exact-rational simplex.
///
/// The returned [`Model`] assigns each integer variable a [`Value::Int`] and is
/// replayed against the original assertions (the `sat` trust anchor). `unsat` is
/// sound by exhaustive integer branching over (LP-)infeasible leaves. Unlike the
/// bounded bit-blasting path, this decides `unsat` soundly and is unbounded in
/// the integer magnitudes it can reason about.
///
/// # Errors
///
/// Returns [`SolverError::Unsupported`] for input outside conjunctive linear
/// integer arithmetic (disjunction, disequality, nonlinear product, or a
/// non-integer term), or [`SolverError::Backend`] on a `sat` replay failure.
pub fn check_with_lia_simplex(
    arena: &TermArena,
    assertions: &[TermId],
) -> Result<CheckResult, SolverError> {
    lia_simplex_within(arena, assertions, None)
}

/// Like [`check_with_lia_simplex`], but bailing to `unknown` once `deadline` (a
/// wall-clock budget, typically derived from `SolverConfig::timeout`) passes — so a
/// branch-and-bound grinding on an unbounded integer difference constraint
/// (`c > y ∧ c < y+1`) honors the caller's timeout instead of running to the node
/// budget. `deadline == None` is exactly [`check_with_lia_simplex`].
pub fn check_with_lia_simplex_within(
    arena: &TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
) -> Result<CheckResult, SolverError> {
    lia_simplex_with_options(arena, assertions, deadline, false)
}

/// Whether one atom is inside the conjunctive `QF_LRA` fragment, **without
/// deciding it**.
///
/// # Why this is not `check_with_lra(arena, &[atom])`
///
/// A membership question was being answered by running a whole conjunctive
/// decision — collection, then Fourier–Motzkin or the exact-rational simplex —
/// and then discarding the verdict. The caller
/// ([`crate::dpll_lia::ArithAbstractor::ensure_supported_atom`]) reads exactly
/// one bit of that answer: did it come back `Unsupported`?
///
/// Every `Unsupported` this route can produce is raised inside
/// [`Collector::collect`] / [`Collector::linearize`] — the four sites are the
/// real disequality, the non-conjunctive fall-through, the nonlinear
/// multiplication and the non-linear-term fall-through, and all four are in the
/// collector. Nothing after collection can return `Unsupported`: every arm of
/// [`decide_within`] past that point returns `Ok(Decision::…)`, and its only
/// `Err` is a [`SolverError::Backend`] replay alarm. So collection alone answers
/// the question the caller asks, and the search after it is pure waste.
///
/// Measured 2026-09-12 on `QF_UFLRA`'s `cpachecker-induction.minepump_spec1_
/// product56…` at a 12 s budget: **540** such whole decisions inside ONE
/// abstraction build, 539 of them reaching Fourier–Motzkin, and the build had
/// not finished when the watchdog fired.
///
/// A `SolverError::Backend` alarm that the discarded search could have raised on
/// a ONE-ATOM system is not lost work: the same system is solved for real
/// moments later with every other atom beside it, and that solve raises it
/// there.
///
/// # Errors
///
/// Returns [`SolverError::Unsupported`] exactly when `atom` is outside the
/// conjunctive linear-real fragment.
pub(crate) fn atom_in_lra_fragment(arena: &TermArena, atom: TermId) -> Result<(), SolverError> {
    // `Ok(None)` is a memory-budget or deadline decline inside collection, not a
    // fragment refusal — and `decide_within` turns it into `Ok(Decision::…)`,
    // i.e. "supported" as far as this caller is concerned. Preserved exactly.
    collect_constraints(arena, &[atom], None).map(|_| ())
}

/// [`atom_in_lra_fragment`] with the opaque-real abstraction on: whether one
/// atom is inside the conjunctive linear-real fragment **once uninterpreted
/// real applications and real array reads are treated as opaque columns**,
/// without deciding it.
///
/// Same argument as the integer [`atom_in_lia_opaque_fragment`]: every
/// `Unsupported` this route can raise comes from the collector, so collecting
/// the single atom answers the membership question and the search after it
/// could not change the answer. `Ok(None)` is a deadline/memory decline inside
/// collection, not a fragment refusal, and with no deadline it cannot fire.
///
/// # Errors
///
/// Returns [`SolverError::Unsupported`] exactly when `atom` is outside that
/// fragment.
pub(crate) fn atom_in_lra_opaque_fragment(
    arena: &TermArena,
    atom: TermId,
) -> Result<(), SolverError> {
    collect_constraints_with_options(arena, &[atom], None, OpaqueReals::Abstract).map(|_| ())
}

/// What the opaque-real conjunctive oracle can return.
///
/// **There is no `Sat` variant, and that is the point.** The abstraction behind
/// [`check_with_lra_opaque_apps_within`] is a relaxation of the query it is
/// given, so `unsat` transfers to the original and `sat` does not. Every other
/// way of saying that — a `CheckResult` with a comment, a runtime guard, a
/// reviewer's argument — leaves a `Sat` value that some later caller can
/// construct or forward. This type means the compiler enumerates the `sat`
/// exits instead of a `grep` doing it: there are none.
#[derive(Debug, Clone)]
pub(crate) enum LraOpaqueOutcome {
    /// The abstraction is unsatisfiable, hence so is the original query.
    Unsat,
    /// No verdict transfers: the abstraction was satisfiable, or the decision
    /// declined (deadline, memory, admission gate, overflow).
    Undecided(UnknownReason),
}

impl LraOpaqueOutcome {
    /// Widens to the shared result type. `Unsat` transfers verbatim; everything
    /// else becomes a first-class `unknown`. Total, and with no `Sat` arm to
    /// write, so widening cannot introduce one.
    pub(crate) fn into_check_result(self) -> CheckResult {
        match self {
            Self::Unsat => CheckResult::Unsat,
            Self::Undecided(reason) => CheckResult::Unknown(reason),
        }
    }
}

/// Conjunctive `QF_LRA` oracle that treats real-valued uninterpreted-function
/// applications and real array reads as opaque real variables — the real mirror
/// of [`check_with_lia_opaque_apps`] (ADR-2065).
///
/// # Why this is sound, and in which direction
///
/// Under any model of the original assertions each such subterm denotes some
/// real. Replacing it by a fresh, otherwise-unconstrained column therefore only
/// adds solutions: the abstracted system is a **relaxation**. Hence
///
/// > abstraction unsat implies original unsat,
///
/// which is the only direction any caller may use, and is why the return type
/// has no `Sat` variant. A solution of the abstraction need not respect
/// functional congruence (`f(x)` and `f(y)` get different columns even when
/// `x = y` is entailed), the array axioms, or the intended meaning of the
/// symbol, so it is not a model of the original.
///
/// Sharing is by [`TermId`] and the arena is hash-consed, so two occurrences of
/// the *same* term take one column. That is a fact about the query, not an
/// assumption: one `TermId` is one term and denotes one real. A text-level
/// version of this abstraction would not have that property.
///
/// # Errors
///
/// Returns [`SolverError::Unsupported`] when an assertion is outside the
/// fragment even with the abstraction on (a real disequality, a nonlinear
/// product, a disjunction), or [`SolverError::Backend`] on a procedure-bug
/// alarm from the underlying decision.
pub(crate) fn check_with_lra_opaque_apps_within(
    arena: &TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
) -> Result<LraOpaqueOutcome, SolverError> {
    let _phase = crate::phase_breadcrumb::enter("lra:opaque-apps");
    Ok(
        match decide_within_with_options(arena, assertions, deadline, OpaqueReals::Abstract)? {
            Decision::UnsatFarkas { .. } | Decision::UnsatTrivial(_) => LraOpaqueOutcome::Unsat,
            // The Farkas certificate is deliberately NOT forwarded. Its public
            // `vars` field maps a dense column index to a `SymbolId`, and an
            // opaque column has no symbol — so a certificate built over an
            // abstracted system would hand a consumer (the Craig interpolant
            // extractor, say) a column it would mis-read as a variable.
            // `verify` itself does not read `vars`, so the self-check inside
            // the decision is unaffected; what is refused here is re-export.
            Decision::Sat(_) => LraOpaqueOutcome::Undecided(UnknownReason {
                kind: UnknownKind::Incomplete,
                detail: "lra: opaque real-subterm abstraction is satisfiable; a relaxation's \
                         model is not a model of the original query"
                    .to_owned(),
            }),
            // ADR-2060: the give-up reason now names the gate that fired, and
            // forwarding `detail()` is what keeps that true through this entry
            // point. The old arm here rendered one fixed sentence about
            // Fourier-Motzkin for every producer -- the exact defect ADR-2060
            // exists to remove, reintroduced at a second site if this arm had
            // been merged as written.
            Decision::GaveUp(gave_up) => LraOpaqueOutcome::Undecided(UnknownReason {
                kind: UnknownKind::ResourceLimit,
                detail: gave_up.detail(),
            }),
            Decision::Incomplete(detail) => LraOpaqueOutcome::Undecided(UnknownReason {
                kind: UnknownKind::Incomplete,
                detail,
            }),
            Decision::OutOfMemory(detail) => LraOpaqueOutcome::Undecided(UnknownReason {
                kind: UnknownKind::MemoryLimit,
                detail,
            }),
        },
    )
}

/// Whether the opaque-real abstraction is armed for this process.
///
/// **Kill switch, not an opt-in**: the rung runs unless
/// `AXEYUM_LRA_OPAQUE_APPS=0`. The polarity is INVERTED relative to a normal
/// feature flag, exactly as ADR-2025's `AXEYUM_ZERO_INST_SKELETON` is, and for
/// the same reason it is stated here and in the A/B runner's header: anyone
/// re-running `bench-results/real-opaque-20260914/ab-run.sh` against a later
/// binary without noticing would measure the shipped arm in BOTH halves and
/// report the resulting zero as a null.
///
/// Read through a `OnceLock` so an A/B cannot be perturbed mid-run.
pub(crate) fn opaque_real_apps_enabled() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| {
        parse_opaque_real_apps_lever(std::env::var("AXEYUM_LRA_OPAQUE_APPS").ok().as_deref())
    })
}

/// Parses [`opaque_real_apps_enabled`]'s spelling. Split out so the ON/OFF
/// polarity is testable **without touching process environment**.
///
/// Exactly `0` disables. Every other spelling — unset, empty, `1`, a typo —
/// leaves the rung ON, so a malformed kill switch fails to the measured
/// behaviour rather than silently reverting to the pre-ADR-2065 ladder.
fn parse_opaque_real_apps_lever(raw: Option<&str>) -> bool {
    raw != Some("0")
}

/// [`atom_in_lra_fragment`] for the integer side: whether one atom is inside the
/// conjunctive linear-integer fragment, **without deciding it**.
///
/// Same argument, same shape. All four `unsupported_lia` sites are inside
/// [`IntCollector::collect_within`] / [`IntCollector::linearize`]; every arm of
/// [`lia_simplex_capped`] past collection returns `Ok(CheckResult::…)`.
/// `allow_opaque_apps` is `true` to match
/// [`check_with_lia_opaque_apps`], which is what the caller used.
///
/// # Errors
///
/// Returns [`SolverError::Unsupported`] exactly when `atom` is outside the
/// conjunctive linear-integer fragment.
pub(crate) fn atom_in_lia_opaque_fragment(
    arena: &TermArena,
    atom: TermId,
) -> Result<(), SolverError> {
    let mut ctx = IntCollector::new(true);
    ctx.current_origin = 0;
    // A fragment probe must inspect the whole atom, even if the racing
    // solver has already been asked to stop.
    ctx.collect(arena, atom, false)
}

/// Conjunctive LIA oracle that treats integer-valued uninterpreted-function
/// applications as opaque integer variables. This is sound for UNSAT transfer:
/// the abstraction is a relaxation of the original UFLIA constraints. A
/// satisfiable abstraction is not a full UFLIA model, so it deliberately returns
/// `Unknown` instead of `Sat`.
pub(crate) fn check_with_lia_opaque_apps(
    arena: &TermArena,
    assertions: &[TermId],
) -> Result<CheckResult, SolverError> {
    lia_simplex_with_options(arena, assertions, None, true)
}

/// Deadline-aware variant of [`check_with_lia_opaque_apps`].
pub(crate) fn check_with_lia_opaque_apps_within(
    arena: &TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
) -> Result<CheckResult, SolverError> {
    lia_simplex_with_options(arena, assertions, deadline, true)
}

/// Deadline-aware variant of [`check_with_lia_opaque_apps`] that KEEPS the
/// deterministic [`MAX_LIA_BNB_NODES`] backstop instead of the deadline-relaxed
/// [`MAX_LIA_BNB_NODES_DEADLINED`] one.
///
/// This exists for the *inner* oracle of a lazy-SMT loop
/// ([`crate::dpll_lia`]), where the caller's deadline bounds the **whole**
/// refinement loop rather than this single conjunctive check. Handing that
/// oracle the deadline-relaxed node cap would let one theory check spend the
/// entire remaining budget and starve every later round; keeping the fixed cap
/// makes the deadline a *pure addition* to the existing stop, so this call can
/// only ever return sooner than [`check_with_lia_opaque_apps`] does — never
/// later, and never with a different verdict.
///
/// It is a real bound, not a formality: a 3×20 market-split conjunction (binary
/// variables, LP-feasible, integer-infeasible) measured **46 s** inside one such
/// oracle call on this machine, entirely inside a single lazy round, which is
/// why the round-top deadline poll alone could not hold the budget.
pub(crate) fn check_with_lia_opaque_apps_within_node_cap(
    arena: &TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
) -> Result<CheckResult, SolverError> {
    lia_simplex_capped(arena, assertions, deadline, true, MAX_LIA_BNB_NODES)
}

/// [`check_with_lia_opaque_apps_within_node_cap`] with an explicit
/// branch-and-bound node budget, for callers whose question is cheaper than a
/// full decision (a deletion-minimization trial, where `unknown` just keeps the
/// candidate in the core).
pub(crate) fn check_with_lia_opaque_apps_within_nodes(
    arena: &TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
    node_cap: u64,
) -> Result<CheckResult, SolverError> {
    lia_simplex_capped(arena, assertions, deadline, true, node_cap)
}

fn lia_simplex_within(
    arena: &TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
) -> Result<CheckResult, SolverError> {
    lia_simplex_with_options(arena, assertions, deadline, false)
}

fn lia_simplex_with_options(
    arena: &TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
    allow_opaque_apps: bool,
) -> Result<CheckResult, SolverError> {
    let node_cap = lia_bnb_node_cap(deadline);
    lia_simplex_capped(arena, assertions, deadline, allow_opaque_apps, node_cap)
}

/// [`lia_simplex_with_options`] with the branch-and-bound node budget supplied
/// explicitly rather than derived from `deadline.is_some()`.
/// Integer tightening (gcd-aware), in place; returns how many constraints were
/// tightened.
///
/// A *strict* constraint `L + c0 < 0` whose variable part `L = Σ aᵢ·xᵢ` has
/// integral coefficients and integral constant is, over the integers,
/// equivalent to a NON-strict bound — and tightening it makes the LP relaxation
/// EXACT, so the integer-infeasible cases decide immediately instead of
/// branch-and-bound grinding. `L` is a multiple of `g = gcd(aᵢ)`, so
/// `L + c0 < 0` ⟺ `L ≤ -c0-1` ⟺ `L ≤ g·⌊(-c0-1)/g⌋`. The new constant is
/// `-g·⌊(-c0-1)/g⌋` (which reduces to `c0+1` when `g = 1`). E.g. `2x < 2y`
/// (g=2) ⟹ `2x-2y ≤ -2` (not the loose `≤ -1`), so `2x<2y ∧ 2y<2x+2` is
/// LP-infeasible (`unsat`).
///
/// Only applied when `L`/`c0` are provably integral, and only within
/// [`TIGHTEN_COEFF_LIMIT`]; anything else is left strict, which is sound
/// because the simplex handles strict bounds directly.
fn tighten_strict_integer_constraints(constraints: &mut [Constraint]) -> u64 {
    let mut tightened = 0u64;
    for constraint in constraints {
        if !constraint.strict
            || !constraint.expr.constant.is_integer()
            || !constraint.expr.coeffs.values().all(|r| r.is_integer())
        {
            continue;
        }
        let c0 = constraint.expr.constant.numerator();
        // Guard magnitudes so the arithmetic below cannot overflow; an
        // out-of-range coefficient just leaves this constraint strict.
        if c0.abs() >= TIGHTEN_COEFF_LIMIT
            || constraint
                .expr
                .coeffs
                .values()
                .any(|r| r.numerator().abs() >= TIGHTEN_COEFF_LIMIT)
        {
            continue;
        }
        let g = constraint
            .expr
            .coeffs
            .values()
            .fold(0i128, |g, r| gcd_i128(g, r.numerator()));
        // `L + c0 < 0` (L a multiple of g) ⟺ `L ≤ g·⌊(-c0-1)/g⌋`; the new
        // constant is its negation. `g = 0` (no variables) ⟹ `c0 + 1`, the same
        // as the `g = 1` formula.
        let new_const = if g == 0 {
            c0 + 1
        } else {
            -g * (-c0 - 1).div_euclid(g)
        };
        constraint.expr.constant = Rational::integer(new_const);
        constraint.strict = false;
        tightened += 1;
    }
    tightened
}

/// Runs the offline `QF_LIA` engines over an already-collected,
/// already-tightened constraint set: the bounded Gomory cut round first, then
/// branch-and-bound when it declines.
///
/// Factored out of [`lia_simplex_capped`] so the warm decider ([`warm`]) drives
/// the identical engines, in the identical order, with the identical counter
/// recording, over a system it assembled incrementally. The counters matter as
/// much as the engines here: `lia_counters::offline_calls` is the offline
/// group's entry counter, and a warm path that decided systems without
/// recording would make that counter read zero on exactly the queries it was
/// built to measure.
///
/// When every engine ran out of branch-and-bound nodes on a full decision
/// budget (`node_cap >= MAX_LIA_BNB_NODES`), one more Gomory pass runs with
/// [`MAX_GOMORY_EXTENDED_ROUNDS`] (see there for why it is a fallback and not a
/// larger first-pass cap). A caller that chose a smaller budget asked a cheaper
/// question, where `unknown` is an acceptable answer: a deletion-minimization
/// trial (`MINIMIZATION_TRIAL_BNB_NODES` in `dpll_lia.rs`, 2,000 nodes) keeps its
/// literal on `unknown`. Measured on the `usc-t2-s6314` readings-differ
/// obligation (release): running the pass in those trials too doubled the
/// evidence time, 0.164 s to 0.314 s, for a `sat` answer the trials cannot
/// change.
fn decide_int_constraints(
    constraints: &mut Vec<Constraint>,
    nvars: usize,
    node_cap: u64,
    deadline: Option<Instant>,
) -> LiaBnb {
    let outcome = decide_int_constraints_eliminating(constraints, nvars, node_cap, deadline);
    if let LiaBnb::Unknown(cause) = &outcome
        && *cause == BNB_NODE_BUDGET_EXHAUSTED
        && node_cap >= MAX_LIA_BNB_NODES
        && !past_deadline(deadline)
        && let Some(decided) =
            lia_gomory_cuts_within_rounds(constraints, nvars, deadline, MAX_GOMORY_EXTENDED_ROUNDS)
    {
        return decided;
    }
    outcome
}

/// [`decide_int_constraints`] before the extended Gomory fallback: unit-equality
/// elimination, then the bounded Gomory round and branch-and-bound.
fn decide_int_constraints_eliminating(
    constraints: &mut Vec<Constraint>,
    nvars: usize,
    node_cap: u64,
    deadline: Option<Instant>,
) -> LiaBnb {
    // Unit-coefficient equality elimination first (see
    // [`eliminate_unit_int_equalities`]). Without it the engines below search
    // the equalities' auxiliary columns as independent integers: a strict
    // `a5 > b5` over `a5 = 100000·a2`, `b5 = 100000·a4 + 100000` is tightened
    // only to `a5 - b5 ≥ 1`, the LP relaxation keeps the thin slab
    // `1 < a2 - a4 < 2` open, and branch-and-bound walks it node by node (the
    // `usc-t2-s6314` readings-differ obligation ran for 40 minutes). After
    // substitution the same row is `100000·(a2 - a4) > 100000`, which the gcd
    // tightening closes to `a2 - a4 ≥ 2` and the relaxation refutes at once.
    if let Some(reduced) = eliminate_unit_int_equalities(constraints) {
        let UnitEqualityElimination {
            constraints: mut system,
            definitions,
            infeasible,
        } = reduced;
        if infeasible {
            return LiaBnb::Unsat;
        }
        tighten_strict_integer_constraints(&mut system);
        tighten_nonstrict_integer_constraints(&mut system);
        match decide_int_constraints_direct(&mut system, nvars, node_cap, deadline) {
            LiaBnb::Unsat => return LiaBnb::Unsat,
            LiaBnb::Sat(mut values) => {
                // Reverse order: a definition only mentions columns still live
                // when it was made, which were eliminated (if at all) LATER.
                let mut reconstructed = true;
                for (column, definition) in definitions.iter().rev() {
                    match eval_lin_expr(definition, &values) {
                        Some(value) if value.is_integer() => values[*column] = value,
                        _ => {
                            reconstructed = false;
                            break;
                        }
                    }
                }
                if reconstructed {
                    return LiaBnb::Sat(values);
                }
            }
            // A search that ran out of nodes or clock on the reduced system is
            // not retried on the larger original one (that only doubles the
            // grind); any other decline (an `i128` overflow the substitution's
            // larger coefficients provoked) falls back to the unreduced system.
            LiaBnb::Unknown(cause) => {
                if past_deadline(deadline) || cause == BNB_NODE_BUDGET_EXHAUSTED {
                    return LiaBnb::Unknown(cause);
                }
            }
        }
    }
    decide_int_constraints_direct(constraints, nvars, node_cap, deadline)
}

/// The `LiaBnb::Unknown` cause [`lia_branch_and_bound`] reports when its node
/// budget runs out.
const BNB_NODE_BUDGET_EXHAUSTED: &str = "node budget exhausted";

/// What [`eliminate_unit_int_equalities`] produced.
struct UnitEqualityElimination {
    /// The system with every eliminated column substituted away.
    constraints: Vec<Constraint>,
    /// `(column, definition)` in elimination order: `column = definition`.
    definitions: Vec<(usize, LinExpr)>,
    /// A constant row the substitution produced is false.
    infeasible: bool,
}

/// Bound on equality eliminations per call; above it the remaining equalities
/// simply stay in the system (sound, only less reduced).
const MAX_UNIT_EQUALITY_ELIMINATIONS: usize = 256;

/// Integer Gaussian elimination restricted to unit pivots.
///
/// An equality is a pair of non-strict rows `e ≤ 0`, `-e ≤ 0` (the collector
/// emits every `=` that way). When `e = c·x + R` has integral coefficients and
/// constant and `c = ±1`, then `x = -c·R` is an integer at every integer point of
/// the remaining columns, so substituting it everywhere and dropping the pair is
/// a bijection between the integer solutions of the two systems: `unsat`
/// transfers, and a solution of the reduced system extends to the original by
/// evaluating the definitions. No non-unit pivot is ever taken (that would need
/// the Omega test's divisibility bookkeeping), so the reduction introduces no
/// new integrality conditions.
///
/// `None` when no equality was eliminated, or when an `i128` overflow stopped
/// the substitution: the caller then decides the unreduced system unchanged.
fn eliminate_unit_int_equalities(constraints: &[Constraint]) -> Option<UnitEqualityElimination> {
    let integral =
        |expr: &LinExpr| expr.constant.is_integer() && expr.coeffs.values().all(|c| c.is_integer());
    let mut system: Vec<Constraint> = constraints.to_vec();
    let mut definitions: Vec<(usize, LinExpr)> = Vec::new();
    while definitions.len() < MAX_UNIT_EQUALITY_ELIMINATIONS {
        // The first (in row order) non-strict integral row with a unit column
        // whose exact negation is also a non-strict row. Rows are compared by a
        // canonical key so the pairing is linear-time per round.
        let mut by_key: HashMap<Vec<(usize, i128, i128)>, usize> = HashMap::new();
        let key = |expr: &LinExpr| -> Vec<(usize, i128, i128)> {
            let mut key: Vec<(usize, i128, i128)> = expr
                .coeffs
                .iter()
                .filter(|(_, c)| !c.is_zero())
                .map(|(&i, c)| (i, c.numerator(), c.denominator()))
                .collect();
            key.push((
                usize::MAX,
                expr.constant.numerator(),
                expr.constant.denominator(),
            ));
            key
        };
        for (index, row) in system.iter().enumerate() {
            if !row.strict && integral(&row.expr) {
                by_key.entry(key(&row.expr)).or_insert(index);
            }
        }
        let mut chosen: Option<(usize, usize, usize, Rational)> = None;
        for (index, row) in system.iter().enumerate() {
            if row.strict || !integral(&row.expr) {
                continue;
            }
            let Some((&column, &coeff)) = row
                .expr
                .coeffs
                .iter()
                .find(|(_, c)| c.numerator().abs() == 1 && c.denominator() == 1)
            else {
                continue;
            };
            let Some(negated) = row.expr.neg() else {
                continue;
            };
            if let Some(&partner) = by_key.get(&key(&negated))
                && partner != index
            {
                chosen = Some((index, partner, column, coeff));
                break;
            }
        }
        let Some((index, partner, column, coeff)) = chosen else {
            break;
        };
        // `coeff·x + R = 0` ⟹ `x = -coeff·R` (`coeff = ±1`, so `1/coeff = coeff`).
        let mut rest = system[index].expr.clone();
        rest.coeffs.remove(&column);
        let definition = rest.scale(coeff.checked_neg()?)?;
        let mut next = Vec::with_capacity(system.len() - 2);
        for (row_index, mut row) in system.into_iter().enumerate() {
            if row_index == index || row_index == partner {
                continue;
            }
            if let Some(a) = row.expr.coeffs.remove(&column) {
                row.expr = row.expr.add(&definition.scale(a)?)?;
            }
            next.push(row);
        }
        system = next;
        definitions.push((column, definition));
    }
    if definitions.is_empty() {
        return None;
    }
    // Constant rows decide themselves; keep only rows that still mention a column.
    let mut infeasible = false;
    system.retain(|row| {
        if !row.expr.is_constant() {
            return true;
        }
        let c = row.expr.constant;
        let holds = if row.strict {
            c < Rational::zero()
        } else {
            c <= Rational::zero()
        };
        infeasible |= !holds;
        false
    });
    Some(UnitEqualityElimination {
        constraints: system,
        definitions,
        infeasible,
    })
}

/// `expr` at `values`, `None` on overflow or a column outside `values`.
fn eval_lin_expr(expr: &LinExpr, values: &[Rational]) -> Option<Rational> {
    let mut total = expr.constant;
    for (&column, &coeff) in &expr.coeffs {
        total = total.checked_add(coeff.checked_mul(*values.get(column)?)?)?;
    }
    Some(total)
}

/// The non-strict companion of [`tighten_strict_integer_constraints`]: an
/// integral row `L + c0 ≤ 0` whose variable part `L` is a multiple of
/// `g = gcd(coefficients)` holds at an integer point iff `L ≤ g·⌊-c0/g⌋`. Used
/// only on the reduced system of [`decide_int_constraints`], where substitution
/// produces rows like `100000·a2 - 100000·a4 - 150000 ≤ 0` whose rounding
/// (`a2 - a4 ≤ 1`) the relaxation otherwise never sees.
fn tighten_nonstrict_integer_constraints(constraints: &mut [Constraint]) {
    for constraint in constraints {
        if constraint.strict
            || !constraint.expr.constant.is_integer()
            || !constraint.expr.coeffs.values().all(|r| r.is_integer())
        {
            continue;
        }
        let c0 = constraint.expr.constant.numerator();
        if c0.abs() >= TIGHTEN_COEFF_LIMIT
            || constraint
                .expr
                .coeffs
                .values()
                .any(|r| r.numerator().abs() >= TIGHTEN_COEFF_LIMIT)
        {
            continue;
        }
        let g = constraint
            .expr
            .coeffs
            .values()
            .fold(0i128, |g, r| gcd_i128(g, r.numerator()));
        if g <= 1 {
            continue;
        }
        constraint.expr.constant = Rational::integer(-g * (-c0).div_euclid(g));
    }
}

/// [`decide_int_constraints`] without the equality elimination: the bounded
/// Gomory round, then branch-and-bound.
fn decide_int_constraints_direct(
    constraints: &mut Vec<Constraint>,
    nvars: usize,
    node_cap: u64,
    deadline: Option<Instant>,
) -> LiaBnb {
    // ADDITIVE coverage (P2.4). Branch-and-bound below decides bounded systems
    // but STALLS (`Unknown`, grinding to the node budget) on LP-feasible-but-
    // integer-infeasible systems over UNBOUNDED variables (e.g. `3x = 3y + 1`-
    // shaped polytopes). A bounded round of sound Gomory fractional cuts closes
    // many such cases to `unsat` (or finds an integer point), and is fast and
    // deterministic (bounded rounds/rows/cols/magnitude). It is run FIRST as a
    // cheap, fully-sound oracle: every verdict it returns is checked the same way
    // B&B's is (`unsat` by a standard-form infeasibility certificate built only
    // from integer-valid cuts; `sat` by replay against the original assertions).
    // When it DECLINES (`None`) we fall through to the unchanged B&B, so no case
    // B&B already decides loses coverage and — both engines being sound — no
    // verdict can change to a wrong one.
    // A Gomory `Sat` is still replayed below (the shared trust anchor): a
    // reconstruction slip can only ever cause a (rejected, alarmed) replay
    // failure, never an unsound `sat`.
    if let Some(decided) = lia_gomory_cuts(constraints, nvars, deadline) {
        decided
    } else {
        let mut budget = node_cap;
        let result = lia_branch_and_bound(constraints, nvars, &mut budget, deadline);
        // Node count from the budget delta rather than an increment per node, so
        // arming the counters cannot change the shape of the search being
        // measured. `budget == 0` is exactly the branch that returns the
        // "node budget exhausted" `Unknown`.
        lia_counters::record_bnb(node_cap.saturating_sub(budget), budget == 0);
        result
    }
}

/// The collected, tightened system the cold path would hand the engines for
/// `assertions` — the exact intermediate the warm decider claims to reproduce.
///
/// Test-only, and deliberately *not* the verdict: two sound engines agreeing on a
/// verdict says nothing about whether the warm path built the same system, and
/// building a different one is a silent coverage change (see [`warm`]).
#[cfg(test)]
pub(crate) fn cold_int_system(
    arena: &TermArena,
    assertions: &[TermId],
    allow_opaque_apps: bool,
) -> Result<ColdIntSystem, SolverError> {
    let mut ctx = IntCollector::new(allow_opaque_apps);
    for (index, &assertion) in assertions.iter().enumerate() {
        ctx.current_origin = index;
        ctx.collect(arena, assertion, false)?;
    }
    let nvars = ctx.variable_count();
    let has_opaque_vars = ctx.has_opaque_vars();
    let trivially_unsat = ctx.trivially_unsat;
    let overflow = ctx.overflow;
    let mut constraints = ctx.constraints;
    tighten_strict_integer_constraints(&mut constraints);
    Ok(ColdIntSystem {
        constraints,
        nvars,
        has_opaque_vars,
        trivially_unsat,
        overflow,
    })
}

/// What [`cold_int_system`] returns.
#[cfg(test)]
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct ColdIntSystem {
    pub(crate) constraints: Vec<Constraint>,
    pub(crate) nvars: usize,
    pub(crate) has_opaque_vars: bool,
    pub(crate) trivially_unsat: bool,
    pub(crate) overflow: bool,
}

fn lia_simplex_capped(
    arena: &TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
    allow_opaque_apps: bool,
    node_cap: u64,
) -> Result<CheckResult, SolverError> {
    let _phase = crate::phase_breadcrumb::enter("lia:simplex-capped");
    let mut ctx = IntCollector::new(allow_opaque_apps);
    for (index, &assertion) in assertions.iter().enumerate() {
        ctx.current_origin = index;
        match ctx.collect_within(arena, assertion, false, deadline) {
            Ok(true) => {}
            Ok(false) => {
                lia_counters::record_offline_early_exit();
                return Ok(lia_collection_timeout());
            }
            // Outside the conjunctive linear-integer fragment: still an entry to
            // this decider, and one whose cost is the collection walk. Counted
            // before the `?` so a query that only ever declines is visible as
            // `offline_calls == offline_early_exits` rather than as silence.
            Err(error) => {
                lia_counters::record_offline_early_exit();
                return Err(error);
            }
        }
    }
    // An `i128` overflow while linearizing poisons the collection; degrade to a
    // graceful `unknown` before any constraint is interpreted (never a wrong
    // verdict).
    if ctx.overflow {
        lia_counters::record_offline_early_exit();
        return Ok(CheckResult::Unknown(UnknownReason {
            kind: UnknownKind::ResourceLimit,
            detail: "lia simplex: i128 overflow while linearizing the integer constraints"
                .to_owned(),
        }));
    }
    if ctx.trivially_unsat {
        lia_counters::record_offline_early_exit();
        return Ok(CheckResult::Unsat);
    }
    let nvars = ctx.variable_count();
    let has_opaque_vars = ctx.has_opaque_vars();
    let mut constraints = ctx.constraints;
    let tightened = tighten_strict_integer_constraints(&mut constraints);
    // The offline group's entry counter, recorded once the system this call is
    // actually going to search is known. Every early return above records an
    // early exit instead, so `offline_calls` counts entries either way and a
    // zero in any other offline field is readable against it.
    lia_counters::record_offline_call(constraints.len() as u64);
    lia_counters::record_tightened(tightened);
    let outcome = decide_int_constraints(&mut constraints, nvars, node_cap, deadline);
    match outcome {
        LiaBnb::Unsat => Ok(CheckResult::Unsat),
        LiaBnb::Unknown(cause) => Ok(lia_bnb_undecided(cause, node_cap)),
        LiaBnb::Sat(values) => {
            if has_opaque_vars {
                return Ok(CheckResult::Unknown(UnknownReason {
                    kind: UnknownKind::Incomplete,
                    detail: "opaque integer UF abstraction is satisfiable; SAT model lifting is \
                             owned by the UFLIA backend"
                        .to_owned(),
                }));
            }
            let mut model = Model::new();
            let mut assignment = axeyum_ir::Assignment::new();
            for (&symbol, &index) in &ctx.var_index {
                let value = values[index];
                debug_assert!(
                    value.is_integer(),
                    "branch-and-bound returned a fractional value"
                );
                model.set(symbol, Value::Int(value.numerator()));
                assignment.set(symbol, Value::Int(value.numerator()));
            }
            for &assertion in assertions {
                match eval(arena, assertion, &assignment) {
                    Ok(Value::Bool(true)) => {}
                    Ok(_) => {
                        return Err(SolverError::Backend(format!(
                            "lia simplex sat model replay failed: assertion #{} not satisfied",
                            assertion.index()
                        )));
                    }
                    Err(error) => {
                        return Err(SolverError::Backend(format!(
                            "lia simplex sat model replay error on assertion #{}: {error}",
                            assertion.index()
                        )));
                    }
                }
            }
            Ok(CheckResult::Sat(model))
        }
    }
}

/// Three-valued outcome of the **LP relaxation** of an integer constraint set —
/// the cheap entailment probe the online [`crate::lia_online`] theory propagation
/// uses. Soundness anchor: the LP relaxation drops the integrality requirement, so
/// `Infeasible` over the reals implies the integer system is infeasible too (the
/// integer points are a subset of the real points). `Feasible` is therefore
/// *inconclusive* about integer feasibility — the probe declines to propagate on it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum LpRelaxation {
    /// The real relaxation has a satisfying point. Inconclusive about ℤ (may still
    /// be integer-infeasible) — the caller must NOT treat this as entailment.
    Feasible,
    /// The real relaxation is infeasible ⇒ the integer system is infeasible too.
    Infeasible,
    /// Overflow / outside the conjunctive-linear-integer fragment / iteration
    /// backstop: inconclusive (never asserted as `Infeasible`).
    Unknown,
}

/// Tests the **LP relaxation** of the conjunctive integer atom set `assertions`
/// (each a linear integer order atom or its `BoolNot`, or a true integer equality)
/// by a single exact-rational simplex feasibility solve — **no** integer
/// tightening, Gomory cuts, or branch-and-bound (those are what make a full
/// integer decision heavy). The cheap, sound entailment probe driving online `LIA`
/// theory propagation in [`crate::lia_online`].
///
/// Returns [`LpRelaxation::Infeasible`] only when the real relaxation has no
/// satisfying point — which soundly implies the integer system is infeasible
/// (integer solutions are a subset of real ones). [`LpRelaxation::Feasible`] is
/// inconclusive about ℤ. Any overflow, an unsupported (e.g. disjunctive /
/// disequality) atom, or the simplex backstop yields [`LpRelaxation::Unknown`] —
/// never a wrong `Infeasible`.
pub(crate) fn lp_relaxation_feasibility(
    arena: &TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
) -> LpRelaxation {
    lp_relaxation_feasibility_with_options(arena, assertions, false, deadline)
}

/// The same real-relaxation feasibility probe as [`lp_relaxation_feasibility`],
/// but treating integer-valued uninterpreted-function applications as fresh
/// opaque integer variables. Returning [`LpRelaxation::Infeasible`] is sound for
/// the original UFLIA problem because the abstraction is a relaxation; feasible
/// remains inconclusive.
pub(crate) fn lp_relaxation_feasibility_opaque_apps(
    arena: &TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
) -> LpRelaxation {
    lp_relaxation_feasibility_with_options(arena, assertions, true, deadline)
}

fn lp_relaxation_feasibility_with_options(
    arena: &TermArena,
    assertions: &[TermId],
    allow_opaque_apps: bool,
    deadline: Option<Instant>,
) -> LpRelaxation {
    lia_counters::record_lp_relaxation();
    if past_deadline(deadline) {
        return LpRelaxation::Unknown;
    }
    let mut ctx = IntCollector::new(allow_opaque_apps);
    for (index, &assertion) in assertions.iter().enumerate() {
        ctx.current_origin = index;
        if !matches!(ctx.collect_within(arena, assertion, false, deadline), Ok(true)) {
            return LpRelaxation::Unknown;
        }
    }
    if ctx.overflow {
        return LpRelaxation::Unknown;
    }
    if ctx.trivially_unsat {
        return LpRelaxation::Infeasible;
    }
    match simplex_feasible_lia(&ctx.constraints, ctx.variable_count(), deadline) {
        Some(SimplexOutcome::Sat(_)) => LpRelaxation::Feasible,
        Some(SimplexOutcome::Unsat(_)) => LpRelaxation::Infeasible,
        // Iteration backstop without a verdict: stay conservative.
        None => LpRelaxation::Unknown,
    }
}

/// Returns a sound core of a conjunctive integer system whose LP relaxation is
/// already infeasible. The core indices refer to `assertions`.
///
/// This is deliberately only the relaxation core: if the real relaxation is
/// feasible but the integer system is infeasible, this returns `Ok(None)` and the
/// caller must use a full integer procedure. When a core is returned, it is
/// self-checked by re-running the LP relaxation on the subset, so it can be used
/// directly as a theory lemma for integer arithmetic.
pub(crate) fn lia_lp_relaxation_unsat_core(
    arena: &TermArena,
    assertions: &[TermId],
    allow_opaque_apps: bool,
) -> Result<Option<Vec<usize>>, SolverError> {
    let mut ctx = IntCollector::new(allow_opaque_apps);
    for (index, &assertion) in assertions.iter().enumerate() {
        ctx.current_origin = index;
        if !ctx.collect_within(arena, assertion, false, None)? {
            return Ok(None);
        }
    }
    if ctx.overflow || ctx.trivially_unsat || ctx.constraints.is_empty() {
        return Ok(None);
    }
    let Some(SimplexOutcome::Unsat(multipliers)) =
        simplex_feasible_lia(&ctx.constraints, ctx.variable_count(), None)
    else {
        return Ok(None);
    };

    let mut core: Vec<usize> = ctx
        .constraints
        .iter()
        .zip(&multipliers)
        .filter(|(_, multiplier)| !multiplier.is_zero())
        .map(|(constraint, _)| constraint.origin)
        .collect();
    core.sort_unstable();
    core.dedup();
    if core.is_empty() {
        return Ok(None);
    }

    minimize_lp_relaxation_core(arena, assertions, allow_opaque_apps, &mut core);

    let subset: Vec<TermId> = core.iter().map(|&i| assertions[i]).collect();
    if !matches!(
        lp_relaxation_feasibility_with_options(arena, &subset, allow_opaque_apps, None),
        LpRelaxation::Infeasible
    ) {
        return Err(SolverError::Backend(
            "lia LP unsat-core self-check failed: extracted core is feasible".to_owned(),
        ));
    }
    Ok(Some(core))
}

fn minimize_lp_relaxation_core(
    arena: &TermArena,
    assertions: &[TermId],
    allow_opaque_apps: bool,
    core: &mut Vec<usize>,
) {
    if core.len() > LP_RELAXATION_CORE_MINIMIZE_LIMIT {
        return;
    }
    let candidates = core.clone();
    for candidate in candidates {
        if core.len() <= 1 {
            break;
        }
        let trial: Vec<TermId> = core
            .iter()
            .copied()
            .filter(|&i| i != candidate)
            .map(|i| assertions[i])
            .collect();
        if !trial.is_empty()
            && matches!(
                lp_relaxation_feasibility_with_options(arena, &trial, allow_opaque_apps, None),
                LpRelaxation::Infeasible
            )
        {
            core.retain(|&i| i != candidate);
        }
    }
}

/// Result of one branch-and-bound subtree.
enum LiaBnb {
    Sat(Vec<Rational>),
    Unsat,
    /// Undecided, carrying the *actual* stop that fired.
    ///
    /// This used to be a bare variant and every route out of it reported
    /// "branch-and-bound exceeded N nodes". That message is what a diagnosis
    /// lane reads, and it named the wrong lever: on the `QF_LIA`
    /// `CAV_2009_benchmarks` residual the node budget was never touched — an
    /// `i128` overflow inside `pivot_and_update` abandoned the tree after a few
    /// hundred nodes. An `unknown` that misattributes its own cause is worse
    /// than an opaque one, so the cause travels with the variant.
    Unknown(&'static str),
}

/// Branch-and-bound over the simplex relaxation. `constraints` is used as a
/// backtracking stack: branch constraints are pushed and popped around each
/// branch it explores.
///
/// At most ONE upper and one lower branch row exists per column at any depth:
/// a deeper branch on a column that already carries a branch bound on that side
/// tightens the existing row in place (and restores it on the way back) instead
/// of pushing another. The feasible set is identical — the LP point satisfies
/// the old bound, so `x ≤ ⌊v⌋` implies `x ≤ g` and `x ≥ ⌊v⌋+1` implies `x ≥ h`
/// — but the simplex at depth `d` no longer carries `d` rows. Measured on the
/// `usc-t2-s6314` readings-differ obligation: an unbounded thin-slab core walked
/// one column down 50,000 levels, each node re-solving a simplex over every
/// bound above it, and a single 50,000-node theory check ran past 100 s.
///
/// The search is an explicit stack, not native recursion: once nodes are cheap
/// a one-column walk reaches depth 50,000 within a second, and the recursive
/// form overflowed a worker thread's stack there (an abort, not an `unknown`).
fn lia_branch_and_bound(
    constraints: &mut Vec<Constraint>,
    nvars: usize,
    budget: &mut u64,
    deadline: Option<Instant>,
) -> LiaBnb {
    let mut upper_rows: Vec<Option<usize>> = vec![None; nvars];
    let mut lower_rows: Vec<Option<usize>> = vec![None; nvars];
    let mut stack: Vec<BranchFrame> = Vec::new();
    loop {
        let result = match lia_branch_and_bound_node(constraints, nvars, budget, deadline) {
            BnbNode::Leaf(result) => result,
            BnbNode::Branch {
                var,
                neg_floor,
                next,
            } => {
                // Left branch first: x_i <= floor, i.e. `1*x_i + (-floor) <= 0`.
                let undo = apply_branch_bound(
                    constraints,
                    &mut upper_rows,
                    &mut lower_rows,
                    var,
                    true,
                    neg_floor,
                );
                stack.push(BranchFrame {
                    var,
                    next,
                    right_taken: false,
                    undo,
                });
                continue;
            }
        };
        // Unwind: a `Sat`/`Unknown` left branch answers its parent; an `Unsat`
        // left branch sends the parent to its right branch; a right branch's
        // verdict is the parent's.
        loop {
            let Some(frame) = stack.last_mut() else {
                return result;
            };
            undo_branch_bound(constraints, &mut upper_rows, &mut lower_rows, frame.undo);
            if !frame.right_taken && matches!(result, LiaBnb::Unsat) {
                // Right branch: x_i >= floor+1, i.e. `-1*x_i + (floor+1) <= 0`.
                frame.right_taken = true;
                frame.undo = apply_branch_bound(
                    constraints,
                    &mut upper_rows,
                    &mut lower_rows,
                    frame.var,
                    false,
                    frame.next,
                );
                break;
            }
            // This frame is closed; `result` is its verdict, handed to its parent.
            stack.pop();
        }
    }
}

/// One open branch point of [`lia_branch_and_bound`].
struct BranchFrame {
    var: usize,
    /// The right branch's constant, `floor + 1`.
    next: i128,
    right_taken: bool,
    undo: BranchUndo,
}

/// How to retract the branch bound a frame applied.
#[derive(Clone, Copy)]
enum BranchUndo {
    /// The bound tightened an existing branch row; restore its constant.
    Restore { row: usize, previous: Rational },
    /// The bound was pushed as a new row for `var` on side `upper`.
    Pop { var: usize, upper: bool },
}

/// Applies the branch bound `±x_var + constant ≤ 0` (`+` when `upper`),
/// tightening the column's existing branch row on that side when there is one.
fn apply_branch_bound(
    constraints: &mut Vec<Constraint>,
    upper_rows: &mut [Option<usize>],
    lower_rows: &mut [Option<usize>],
    var: usize,
    upper: bool,
    constant: i128,
) -> BranchUndo {
    let rows = if upper { upper_rows } else { lower_rows };
    if let Some(row) = rows[var] {
        let previous = constraints[row].expr.constant;
        constraints[row].expr.constant = Rational::integer(constant);
        return BranchUndo::Restore { row, previous };
    }
    let coeff = if upper { 1 } else { -1 };
    constraints.push(bound_constraint(
        var,
        Rational::integer(coeff),
        Rational::integer(constant),
    ));
    rows[var] = Some(constraints.len() - 1);
    BranchUndo::Pop { var, upper }
}

fn undo_branch_bound(
    constraints: &mut Vec<Constraint>,
    upper_rows: &mut [Option<usize>],
    lower_rows: &mut [Option<usize>],
    undo: BranchUndo,
) {
    match undo {
        BranchUndo::Restore { row, previous } => constraints[row].expr.constant = previous,
        BranchUndo::Pop { var, upper } => {
            if upper {
                upper_rows[var] = None;
            } else {
                lower_rows[var] = None;
            }
            constraints.pop();
        }
    }
}

/// What one branch-and-bound node decided.
enum BnbNode {
    Leaf(LiaBnb),
    Branch {
        var: usize,
        neg_floor: i128,
        next: i128,
    },
}

fn lia_branch_and_bound_node(
    constraints: &[Constraint],
    nvars: usize,
    budget: &mut u64,
    deadline: Option<Instant>,
) -> BnbNode {
    // A 2-variable unbounded difference constraint (e.g. `c > y ∧ c < y+1`) is
    // integer-infeasible but real-feasible, and branch-and-bound keeps finding
    // shifted fractional points — grinding toward the node budget. The
    // wall-clock deadline keeps it honoring `config.timeout` (the node budget
    // alone is the deterministic backstop).
    if *budget == 0 {
        return BnbNode::Leaf(LiaBnb::Unknown(BNB_NODE_BUDGET_EXHAUSTED));
    }
    if past_deadline(deadline) {
        return BnbNode::Leaf(LiaBnb::Unknown(LIA_BNB_DEADLINE));
    }
    *budget -= 1;

    let values = match simplex_feasible_lia(constraints, nvars, deadline) {
        Some(SimplexOutcome::Sat(values)) => values,
        Some(SimplexOutcome::Unsat(_)) => return BnbNode::Leaf(LiaBnb::Unsat),
        None if past_deadline(deadline) => return BnbNode::Leaf(LiaBnb::Unknown(LIA_BNB_DEADLINE)),
        None => {
            return BnbNode::Leaf(LiaBnb::Unknown(
                "exact-rational simplex declined (i128 overflow or iteration backstop)",
            ));
        }
    };
    let Some(var) = (0..nvars).find(|&i| !values[i].is_integer()) else {
        return BnbNode::Leaf(LiaBnb::Sat(values));
    };
    let floor = values[var]
        .numerator()
        .div_euclid(values[var].denominator());

    // `-floor` and `floor + 1` are the branch constants; an out-of-range floor
    // (a colossal fractional coordinate) makes them overflow `i128`. Degrade to a
    // graceful `unknown` rather than panic (never a wrong verdict).
    let (Some(neg_floor), Some(next)) = (floor.checked_neg(), floor.checked_add(1)) else {
        return BnbNode::Leaf(LiaBnb::Unknown("branch constant out of i128 range"));
    };
    BnbNode::Branch {
        var,
        neg_floor,
        next,
    }
}

/// A non-strict bound `coeff * x_i + constant <= 0`.
fn bound_constraint(index: usize, coeff: Rational, constant: Rational) -> Constraint {
    let mut coeffs = BTreeMap::new();
    coeffs.insert(index, coeff);
    Constraint {
        expr: LinExpr { coeffs, constant },
        strict: false,
        mult: Vec::new(),
        origin: 0,
    }
}

// ---------------------------------------------------------------------------
// Gomory fractional cuts over a self-contained integer standard-form tableau
// (P2.4). Used only as an ADDITIVE fallback when branch-and-bound stalls on an
// LP-feasible-but-integer-infeasible system over UNBOUNDED variables.
//
// SOUNDNESS DESIGN — why a self-contained standard form, not the LRA simplex's
// own tableau. The `QF_LRA` general simplex above (`simplex_feasible`) is a
// Dutertre–de Moura "simplex with bounds": its original variables are FREE (no
// `x >= 0`) and its slacks sit at upper bounds. The textbook Gomory fractional
// cut `Σ_j frac(a_j)·x_Nj >= frac(β)` is valid ONLY under the standard
// assumption that every nonbasic variable is integer and `>= 0`. That
// assumption does NOT hold in the bounds form, so extracting a cut from that
// tableau would be unsound without a transformation we would then have to
// re-prove. Instead this engine builds its OWN classical integer standard form
// in which EVERY structural variable is integer-constrained and `>= 0`, so the
// derivation is verbatim valid and self-evidently sound:
//
//   * each (free, possibly-negative) integer variable `x_i` is split into
//     `x_i = p_i - n_i` with `p_i, n_i >= 0` integers;
//   * each constraint `Σ a_i·x_i + c (<= | =) 0` becomes an EQUALITY
//     `Σ a_i·(p_i - n_i) + c + s = 0` with a slack `s >= 0`.
//
// We REQUIRE all `a_i` and `c` to be integers and the constraint to be
// non-strict; then every slack `s = -c - Σ a_i·x_i` is an integer at any
// integer point, so all of `p_i, n_i, s` are nonneg INTEGER variables. Any
// constraint that is strict or has a non-integer coefficient/constant ⇒ we
// DECLINE (`unknown`): we never emit a cut whose integer-validity we cannot
// guarantee. The Gomory cut on a fractional basic variable of THIS tableau is
// therefore valid for every integer-feasible point and cuts off the current
// fractional vertex.
//
// Everything is exact `Rational`/`i128` with `checked_*`; any overflow, the
// round bound, the row/column-count guard, or the deadline ⇒ graceful
// `unknown` (`None`), never OOM, never a loop, never a wrong verdict.
// ---------------------------------------------------------------------------

/// Maximum number of cut-and-re-solve rounds before declining to `unknown`.
const MAX_GOMORY_ROUNDS: usize = 16;

/// Round cap of the second Gomory pass [`decide_int_constraints`] runs only
/// after branch-and-bound exhausted its node budget.
///
/// Why the first pass declined on the thin slabs, measured: on the
/// `usc-t2-s6314` readings-differ core and its deletion-trial remainder (an
/// LP-feasible, integer-infeasible slab `1 < a2 - b4 < 2` over unbounded
/// columns, see `unit_equality_and_branch_row_tests`), the cut loop reaches an
/// infeasible tableau after 26 to 32 rounds whichever fractional row it cuts
/// (first, last or most fractional; 34 to 113 pivots, every coefficient well
/// inside [`GOMORY_MAGNITUDE_LIMIT`]). [`MAX_GOMORY_ROUNDS`] stops it at 16, so
/// the pass declined on its round cap, not on a guard or a fault, and
/// branch-and-bound then walked the slab to its node budget.
///
/// A fallback rather than a larger first-pass cap because the first pass runs
/// on EVERY offline integer decision, including the many inside DPLL(T) loops
/// that branch-and-bound settles in a few nodes; multiplying the cut work there
/// would be paid by queries that never needed it. Here it is paid only by a
/// decision that would otherwise return `unknown`. Each round still adds one
/// row, so [`MAX_GOMORY_ROWS`], [`MAX_GOMORY_COLS`], the magnitude guard and the
/// deadline bound this pass exactly as they bound the first.
const MAX_GOMORY_EXTENDED_ROUNDS: usize = 128;

/// Maximum number of rows (constraints) the Gomory tableau will admit; above
/// this we decline (`unknown`) rather than risk a large dense pivot blow-up.
const MAX_GOMORY_ROWS: usize = 256;

/// Maximum number of structural columns (`2*nvars + nrows` plus accumulated
/// cuts) the Gomory tableau will admit; above this we decline (`unknown`).
const MAX_GOMORY_COLS: usize = 1024;

/// Maximum absolute integer magnitude allowed in any tableau coefficient's
/// numerator/denominator; beyond it we decline, keeping all arithmetic well
/// inside `i128` even after repeated pivots/cuts.
const GOMORY_MAGNITUDE_LIMIT: i128 = 1 << 40;

/// A dense exact-rational standard-form simplex tableau in which EVERY column is
/// a nonneg integer-constrained variable. Row `i` reads
/// `x_{basis[i]} = rhs[i] + Σ_j body[i][j]·x_{nonbasic[j]}` (nonbasic vars at 0).
struct GomoryTableau {
    /// `body[i][j]` is the coefficient of the `j`-th nonbasic in row `i`.
    body: Vec<Vec<Rational>>,
    /// `rhs[i]` is the value of basic variable `basis[i]` at the current vertex.
    rhs: Vec<Rational>,
    /// Global index of the basic variable owning row `i`.
    basis: Vec<usize>,
    /// Global indices of the nonbasic (column) variables, in column order.
    nonbasic: Vec<usize>,
    /// Number of leading global indices (`0..integral_upto`) that are
    /// integer-constrained. In our build EVERY structural variable is integer,
    /// so this equals the total variable count; kept explicit for clarity.
    integral_upto: usize,
}

/// Builds the integer standard-form tableau from the collected constraints, or
/// `None` if any constraint is unfit for a sound Gomory cut (strict, or a
/// non-integer coefficient/constant) or any guard (size/magnitude/overflow)
/// trips. `nvars` is the original-variable count.
///
/// Layout of global variable indices:
///   `0 .. nvars`            → `p_i` (positive part of original `x_i`)
///   `nvars .. 2*nvars`      → `n_i` (negative part of original `x_i`)
///   `2*nvars .. 2*nvars+m`  → `s_j` (slack of constraint `j`)
/// All are nonneg integers. `x_i = p_i - n_i`.
fn build_gomory_tableau(constraints: &[Constraint], nvars: usize) -> Option<GomoryTableau> {
    let m = constraints.len();
    if m == 0 || m > MAX_GOMORY_ROWS {
        return None;
    }
    let total = 2usize.checked_mul(nvars)?.checked_add(m)?;
    if total > MAX_GOMORY_COLS {
        return None;
    }
    // Nonbasic columns: the `2*nvars` split variables (p_i, n_i). Basic: the m
    // slacks (one per constraint), initially equal to `-constant`.
    let nonbasic: Vec<usize> = (0..2 * nvars).collect();
    let col_of: BTreeMap<usize, usize> =
        nonbasic.iter().enumerate().map(|(j, &g)| (g, j)).collect();

    let mut body: Vec<Vec<Rational>> = Vec::with_capacity(m);
    let mut rhs: Vec<Rational> = Vec::with_capacity(m);
    let mut basis: Vec<usize> = Vec::with_capacity(m);

    for (j, c) in constraints.iter().enumerate() {
        // A sound Gomory cut in this form needs an INTEGER, NON-STRICT row.
        if c.strict || !c.expr.constant.is_integer() {
            return None;
        }
        // Slack form: s_j = -c - Σ a_i·(p_i - n_i).
        // As a tableau row over the nonbasic (p,n) columns:
        //   s_j = (-c) + Σ_i (-a_i)·p_i + Σ_i (a_i)·n_i.
        let mut row = vec![Rational::zero(); nonbasic.len()];
        for (&i, &a) in &c.expr.coeffs {
            if !a.is_integer() {
                return None;
            }
            if a.numerator().abs() >= GOMORY_MAGNITUDE_LIMIT {
                return None;
            }
            // p_i column gets -a; n_i column gets +a.
            let neg_a = a.checked_neg()?;
            let pj = *col_of.get(&i)?;
            let nj = *col_of.get(&(nvars + i))?;
            row[pj] = row[pj].checked_add(neg_a)?;
            row[nj] = row[nj].checked_add(a)?;
        }
        if c.expr.constant.numerator().abs() >= GOMORY_MAGNITUDE_LIMIT {
            return None;
        }
        let r = c.expr.constant.checked_neg()?;
        body.push(row);
        rhs.push(r);
        basis.push(2 * nvars + j); // slack s_j
    }

    Some(GomoryTableau {
        body,
        rhs,
        basis,
        nonbasic,
        integral_upto: total,
    })
}

/// Result of [`gomory_solve_lp`]: the LP relaxation of the current tableau is
/// feasible (and the tableau is left at an optimal/feasible vertex), infeasible,
/// or the search declined (overflow / iteration backstop → `unknown`).
enum GomoryLp {
    Feasible,
    Infeasible,
    Decline,
}

/// Drives the dense standard-form tableau to a feasible vertex (all `rhs >= 0`)
/// by a dual-simplex-style / Bland primal repair: while some basic variable is
/// negative, pivot to restore feasibility. Returns `Infeasible` when a negative
/// basic row has no entering column (a Farkas-style certificate of infeasibility
/// in standard form), `Decline` on overflow or the iteration backstop.
///
/// All structural variables are `>= 0`; a feasible vertex has every `rhs[i] >= 0`.
fn gomory_solve_lp(t: &mut GomoryTableau, pivots: &mut u64) -> GomoryLp {
    let nrows = t.body.len();
    let ncols = t.nonbasic.len();
    // Generous deterministic backstop; Bland's rule (smallest-index choice)
    // guarantees termination, this only bounds pathological inputs.
    let max_iters = 2000usize.saturating_add(40usize.saturating_mul(nrows.saturating_mul(ncols)));
    for _ in 0..max_iters {
        // Find the smallest-index basic variable whose value is negative.
        let mut leave: Option<usize> = None;
        let mut leave_basic = usize::MAX;
        for i in 0..nrows {
            if t.rhs[i].numerator() < 0 && t.basis[i] < leave_basic {
                leave_basic = t.basis[i];
                leave = Some(i);
            }
        }
        let Some(li) = leave else {
            return GomoryLp::Feasible;
        };
        // Row `li`: x_basic = rhs(<0) + Σ_j body·x_nonbasic. To raise it, we need
        // a nonbasic column whose increase raises x_basic, i.e. a POSITIVE body
        // coefficient (all nonbasics are currently 0 and bounded below by 0, so
        // they can only increase). Bland: smallest global index.
        let mut enter: Option<usize> = None;
        let mut enter_global = usize::MAX;
        for j in 0..ncols {
            if t.body[li][j].numerator() > 0 && t.nonbasic[j] < enter_global {
                enter_global = t.nonbasic[j];
                enter = Some(j);
            }
        }
        let Some(ej) = enter else {
            // Row `li`: x_basic = rhs(<0) + Σ body_j·x_nonbasic, every body_j <= 0
            // and every x_nonbasic >= 0, so x_basic <= rhs < 0, contradicting
            // x_basic >= 0. The standard-form system is infeasible.
            return GomoryLp::Infeasible;
        };
        *pivots += 1;
        if gomory_pivot(t, li, ej).is_none() {
            return GomoryLp::Decline;
        }
        // Magnitude guard after each pivot: bail before coefficients can blow up.
        if !gomory_within_magnitude(t) {
            return GomoryLp::Decline;
        }
    }
    GomoryLp::Decline
}

/// Whether every coefficient in the tableau is within [`GOMORY_MAGNITUDE_LIMIT`]
/// (numerator and denominator), so subsequent exact arithmetic stays in `i128`.
fn gomory_within_magnitude(t: &GomoryTableau) -> bool {
    let ok = |r: &Rational| {
        r.numerator().abs() < GOMORY_MAGNITUDE_LIMIT
            && r.denominator().abs() < GOMORY_MAGNITUDE_LIMIT
    };
    t.rhs.iter().all(ok) && t.body.iter().all(|row| row.iter().all(ok))
}

/// Pivots nonbasic column `ej` into the basis in place of the basic owning row
/// `li`. Standard dense Gauss–Jordan pivot over exact rationals; `None` on any
/// `i128` overflow (caller declines to `unknown`).
fn gomory_pivot(t: &mut GomoryTableau, li: usize, ej: usize) -> Option<()> {
    let nrows = t.body.len();
    let ncols = t.nonbasic.len();
    // Row `li`: x_basic = rhs + Σ_j body[li][j]·x_nonbasic. Solve for x_{enter}:
    //   x_enter = (-rhs/p) - (1/p)·x_basic + Σ_{j≠ej} (-body[li][j]/p)·x_nonbasic
    // where p = body[li][ej] (the pivot, nonzero). After the pivot, row `li` is
    // owned by `enter` and column `ej` is owned by the leaving basic.
    let p = t.body[li][ej];
    if p.is_zero() {
        return None;
    }
    let leaving = t.basis[li];
    // New row for the entering variable.
    // Solve row `li` (`l = rhs + Σ_k body·N_k`, `N_ej = e`, `p = body[ej]`) for
    // the entering var `e`:
    //   e = (1/p)·l − (rhs/p) − Σ_{k≠ej} (body[k]/p)·N_k.
    // So in the new row owned by `e`, the column `ej` (now hosting the leaving
    // var `l`) has coefficient `+1/p`, and every other column `k` has
    // `−body[k]/p`.
    let mut new_row = vec![Rational::zero(); ncols];
    for (j, slot) in new_row.iter_mut().enumerate() {
        if j == ej {
            // This column position now hosts the (former) leaving basic, coeff +1/p.
            *slot = Rational::integer(1).checked_div(p)?;
        } else {
            *slot = t.body[li][j].checked_neg()?.checked_div(p)?;
        }
    }
    let new_rhs = t.rhs[li].checked_neg()?.checked_div(p)?;
    // Substitute into every OTHER row that mentions column `ej`.
    for i in 0..nrows {
        if i == li {
            continue;
        }
        let a = t.body[i][ej];
        if a.is_zero() {
            continue;
        }
        // Row i has a term `a·x_enter`. We substitute
        //   x_enter = new_rhs + Σ_k new_row[k]·x_k,
        // where column `ej` now hosts the LEAVING variable. The old value at
        // column `ej` (`= a`, the entering-var coefficient) is the term being
        // substituted away, so it MUST be cleared before folding in
        // `a·new_row[ej]` — otherwise the stale `a` is double-counted (an unsound
        // tableau, caught here as a `sat` replay failure rather than escaping).
        t.body[i][ej] = Rational::zero();
        let row_i = &mut t.body[i];
        for (slot, &nr) in row_i.iter_mut().zip(new_row.iter()) {
            *slot = slot.checked_add(a.checked_mul(nr)?)?;
        }
        t.rhs[i] = t.rhs[i].checked_add(a.checked_mul(new_rhs)?)?;
    }
    // The entering variable's global index (`t.nonbasic[ej]`) now owns row `li`;
    // column `ej` now hosts the leaving variable.
    let entering_global = t.nonbasic[ej];
    t.body[li] = new_row;
    t.rhs[li] = new_rhs;
    t.basis[li] = entering_global;
    t.nonbasic[ej] = leaving;
    Some(())
}

/// `frac(t) = t - floor(t)` ∈ [0,1), exact; `None` on `i128` overflow.
fn rational_frac(r: Rational) -> Option<Rational> {
    let num = r.numerator();
    let den = r.denominator();
    // `den > 0` always; floor = div_euclid gives the largest integer <= r.
    let floor = num.div_euclid(den);
    r.checked_sub(Rational::integer(floor))
}

/// Adds a Gomory fractional cut derived from row `li` (whose basic variable is
/// integer-constrained and currently fractional) as a NEW row with a fresh
/// slack column `g`. Our row convention is `x_B = β + Σ_j a_j·x_Nj`; in it the
/// valid cut is `Σ_j frac(-a_j)·x_Nj >= frac(β)` (see the SIGN CONVENTION note in
/// the body for why `frac(-a_j)`, NOT `frac(a_j)`), encoded as the equality
///   `g = -frac(β) + Σ_j frac(-a_j)·x_Nj`   (so `g >= 0` ⇔ the cut holds).
///
/// Returns `None` on overflow / a size or magnitude guard (caller declines).
///
/// SOUNDNESS (short form; full re-derivation in the body): every nonbasic `x_Nj`
/// is a nonneg INTEGER variable and the basic variable of row `li` is
/// integer-constrained, so at any integer-feasible point
/// `S := Σ frac(-a_j)·x_Nj` is `>= 0` and `≡ frac(β) ∈ (0,1) (mod 1)`, hence
/// `S >= frac(β)`: the cut NEVER removes an integer point. It is violated at the
/// current vertex (`x_Nj = 0` ⇒ `0 >= frac(β) > 0`, false), so re-solving makes
/// progress. We never *assert* `g`'s integrality — we only rely on the cut's
/// validity, the soundness direction.
fn add_gomory_cut(t: &mut GomoryTableau, li: usize) -> Option<()> {
    let ncols = t.nonbasic.len();
    if t.body.len() >= MAX_GOMORY_ROWS || ncols >= MAX_GOMORY_COLS {
        return None;
    }
    let frac_beta = rational_frac(t.rhs[li])?;
    if frac_beta.is_zero() {
        return None; // not actually fractional; nothing to cut.
    }
    // SIGN CONVENTION. Our tableau row is `x_B = β + Σ_j a_j·x_Nj`, i.e.
    // `x_B + Σ_j (-a_j)·x_Nj = β`. Matching the textbook standard form
    // `x_B + Σ_j ā_j·x_Nj = β̄` gives `ā_j = -a_j` and `β̄ = β`. The textbook
    // Gomory fractional cut `Σ_j frac(ā_j)·x_Nj >= frac(β̄)` is therefore
    // `Σ_j frac(-a_j)·x_Nj >= frac(β)` IN OUR CONVENTION — the cut coefficient is
    // `frac(-a_j)`, NOT `frac(a_j)`.
    //
    // Validity (re-derived in this convention): at any integer-feasible point,
    // x_B and every x_Nj are integers, so from `x_B = β + Σ a_j x_Nj`,
    // `S := Σ frac(-a_j) x_Nj ≡ Σ(-a_j)x_Nj ≡ β - x_B ≡ β (mod 1)`; since `S >= 0`
    // and `S ≡ frac(β) ∈ (0,1) (mod 1)`, `S >= frac(β)`. So the cut never removes
    // an integer point (the soundness direction). It cuts off the current vertex
    // (all x_Nj = 0 ⇒ `0 >= frac(β) > 0`, false).
    //
    // The cut introduces exactly ONE new basic variable `g` (its slack) and NO
    // new nonbasic column — its body is `Σ_j frac(-a_j)·x_Nj` over the EXISTING
    // nonbasic columns, with `g = -frac(β) + Σ_j frac(-a_j)·x_Nj` (so `g >= 0`
    // ⇔ the cut holds).
    let mut new_row = Vec::with_capacity(ncols);
    for coeff in &t.body[li] {
        new_row.push(rational_frac(coeff.checked_neg()?)?);
    }
    let basic_global = next_fresh_global(t);
    t.body.push(new_row);
    t.rhs.push(frac_beta.checked_neg()?);
    t.basis.push(basic_global);
    if !gomory_within_magnitude(t) {
        return None;
    }
    Some(())
}

/// The smallest global index not currently used by any basic or nonbasic var.
fn next_fresh_global(t: &GomoryTableau) -> usize {
    let mut max = t.integral_upto;
    for &b in &t.basis {
        max = max.max(b + 1);
    }
    for &n in &t.nonbasic {
        max = max.max(n + 1);
    }
    max
}

/// Runs a bounded round of Gomory fractional cuts on the integer standard form.
/// Returns `Some(LiaBnb::Unsat)` if the system is integer-infeasible,
/// `Some(LiaBnb::Sat(values))` if an integer point is found (values over the
/// `nvars` ORIGINAL variables, for the caller's replay), or `None` to DECLINE
/// (`unknown`) — round bound, size/magnitude guard, overflow, or deadline.
///
/// `None` is always sound: declining never converts a decided case to a wrong
/// verdict, and the only definite verdicts we return are integer-valid.
fn lia_gomory_cuts(
    constraints: &[Constraint],
    nvars: usize,
    deadline: Option<Instant>,
) -> Option<LiaBnb> {
    lia_gomory_cuts_within_rounds(constraints, nvars, deadline, MAX_GOMORY_ROUNDS)
}

/// [`lia_gomory_cuts`] with an explicit round cap (the extended fallback pass
/// of [`decide_int_constraints`] uses [`MAX_GOMORY_EXTENDED_ROUNDS`]).
fn lia_gomory_cuts_within_rounds(
    constraints: &[Constraint],
    nvars: usize,
    deadline: Option<Instant>,
    max_rounds: usize,
) -> Option<LiaBnb> {
    // Work is accumulated in a local and recorded ONCE, after the inner
    // function returns, so counting adds nothing to the pivot loop and no exit
    // path can forget to report. A call that never builds a tableau is not
    // recorded at all: it ran no rounds, and counting it would put a structural
    // zero into `gomory_rounds / gomory_calls`.
    let mut work = GomoryWork::default();
    let outcome = lia_gomory_cuts_counting(constraints, nvars, deadline, max_rounds, &mut work);
    if work.built {
        lia_counters::record_gomory_work(
            outcome.is_some(),
            work.rounds,
            work.cuts,
            work.pivots,
            work.rows,
            work.columns,
        );
    }
    outcome
}

/// What one [`lia_gomory_cuts`] call did, for [`crate::lia_counters`].
///
/// `gomory_pivots` is the counter that was missing when this instrumentation
/// first landed, and its absence was actively misleading: on
/// `BART-PT-020/RF-13.smt2` the sweep reported `simplex_pivots=0` against
/// 10,102 Gomory calls, which reads as "no pivoting happened" when in fact
/// every pivot had moved into this engine, where nothing was watching. A
/// counter that is silent about the engine actually doing the work is the
/// confident zero in its most expensive form.
#[derive(Default)]
struct GomoryWork {
    /// Whether a tableau was built at all. False means this call is not a
    /// `gomory_call` — see [`lia_gomory_cuts`].
    built: bool,
    /// Cut-and-re-solve rounds entered.
    rounds: u64,
    /// Cut rows appended.
    cuts: u64,
    /// Pivots performed inside `gomory_solve_lp`, summed over rounds.
    pivots: u64,
    /// Rows of the standard-form tableau as built (before cuts).
    rows: u64,
    /// Columns of the standard-form tableau as built (before cuts).
    columns: u64,
}

fn lia_gomory_cuts_counting(
    constraints: &[Constraint],
    nvars: usize,
    deadline: Option<Instant>,
    max_rounds: usize,
    work: &mut GomoryWork,
) -> Option<LiaBnb> {
    if past_deadline(deadline) {
        return None;
    }
    let mut t = build_gomory_tableau(constraints, nvars)?;
    work.built = true;
    work.rows = t.body.len() as u64;
    work.columns = t.nonbasic.len() as u64;

    for _round in 0..max_rounds {
        if past_deadline(deadline) {
            return None;
        }
        work.rounds += 1;
        match gomory_solve_lp(&mut t, &mut work.pivots) {
            GomoryLp::Infeasible => return Some(LiaBnb::Unsat),
            GomoryLp::Decline => return None,
            GomoryLp::Feasible => {}
        }
        // Find a basic, integer-constrained variable whose value is fractional.
        let mut cut_row: Option<usize> = None;
        for i in 0..t.body.len() {
            // Only original-form integer variables (p_i, n_i, s_j) are
            // integer-constrained; the fresh cut slacks (global >= integral_upto)
            // we do NOT require to be integral, so we never cut on them.
            if t.basis[i] < t.integral_upto && !t.rhs[i].is_integer() {
                cut_row = Some(i);
                break;
            }
        }
        let Some(li) = cut_row else {
            // No fractional integer-constrained basic ⇒ the structural variables
            // are all integers; reconstruct the original `x_i = p_i - n_i` and
            // return it for replay. (Cut slacks may be fractional; irrelevant.)
            return gomory_reconstruct(&t, nvars).map(LiaBnb::Sat);
        };
        add_gomory_cut(&mut t, li)?;
        work.cuts += 1;
    }
    None // round bound hit ⇒ decline (never loop, never a wrong verdict).
}

/// Reads the integer values of the original variables `x_i = p_i - n_i` out of a
/// feasible all-integer tableau. `None` on overflow. The caller replays this
/// against the original assertions, so a reconstruction slip can only ever cause
/// a (rejected, alarmed) replay failure, never an unsound `sat`.
fn gomory_reconstruct(t: &GomoryTableau, nvars: usize) -> Option<Vec<Rational>> {
    // Value of every global variable: basics from `rhs`, nonbasics are 0.
    let mut val: BTreeMap<usize, Rational> = BTreeMap::new();
    for (i, &b) in t.basis.iter().enumerate() {
        val.insert(b, t.rhs[i]);
    }
    let get = |g: usize| val.get(&g).copied().unwrap_or_else(Rational::zero);
    let mut out = Vec::with_capacity(nvars);
    for i in 0..nvars {
        let p = get(i);
        let n = get(nvars + i);
        let x = p.checked_sub(n)?;
        out.push(x);
    }
    Some(out)
}

fn negate_int_op(op: Op) -> Op {
    match op {
        Op::IntLt => Op::IntGe,
        Op::IntLe => Op::IntGt,
        Op::IntGt => Op::IntLe,
        Op::IntGe => Op::IntLt,
        _ => unreachable!("negate_int_op only handles integer order relations"),
    }
}

fn is_int(arena: &TermArena, term: TermId) -> bool {
    arena.sort_of(term) == Sort::Int
}

fn unsupported_lia(what: &str) -> SolverError {
    SolverError::Unsupported(format!("QF_LIA: {what}"))
}

/// Collects the conjunctive linear-integer constraints of an assertion, into the
/// same dense `Constraint`/`LinExpr` form the simplex consumes. Mirrors the LRA
/// [`Collector`] for the integer operator set; the LRA collector is left
/// untouched.
/// Whether an [`IntCollector`] records the column touch order of the assertion
/// it is collecting. See [`IntCollector::record_touches`].
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
enum TouchLog {
    /// Do not record. Every cold-path collector.
    #[default]
    Off,
    /// Record every touch, repeats included — what the warm decider needs to
    /// re-derive the cold path's column numbering.
    On,
}

#[derive(Default, Debug)]
struct IntCollector {
    var_index: BTreeMap<SymbolId, usize>,
    opaque_var_index: BTreeMap<TermId, usize>,
    vars: Vec<SymbolId>,
    next_var: usize,
    allow_opaque_apps: bool,
    constraints: Vec<Constraint>,
    trivially_unsat: bool,
    current_origin: usize,
    /// Set on an `i128` overflow while linearizing; poisons the collection so the
    /// caller degrades to `unknown` (mirrors the LRA [`Collector`]).
    overflow: bool,
    /// When set, every [`IntCollector::index_of`] / [`IntCollector::index_of_opaque`]
    /// call appends its column index to [`IntCollector::touch_log`] — including a
    /// repeat touch of a column this collector already knows.
    ///
    /// The warm decider ([`warm`]) needs this because it collects each literal
    /// ONCE into a persistent collector and then re-derives, per check, the
    /// column numbering the cold path would have produced for the live literal
    /// list. The cold numbering is exactly
    /// `dedup(concat(touch_log(l) for l in live order))`, which is recoverable
    /// only if a repeat touch is recorded too: a column first seen inside an
    /// earlier literal must still take its place in a later literal's order when
    /// that earlier literal is not live.
    ///
    /// [`TouchLog::Off`] on every cold-path collector, where it costs one branch
    /// per column touch and nothing else.
    ///
    /// An enum rather than a fourth `bool`: it is a MODE fixed for the
    /// collector's whole life, while `allow_opaque_apps`, `trivially_unsat` and
    /// `overflow` are per-collection state.
    record_touches: TouchLog,
    /// Column indices in touch order for the assertion currently being collected
    /// (see [`IntCollector::record_touches`]). Never read unless recording is on.
    touch_log: Vec<usize>,
}

impl IntCollector {
    fn new(allow_opaque_apps: bool) -> Self {
        Self {
            allow_opaque_apps,
            ..Self::default()
        }
    }

    /// Unwraps an overflow-checked `LinExpr`; on overflow sets the poison flag and
    /// returns a harmless placeholder (never acted on — the caller bails first).
    fn guard(&mut self, expr: Option<LinExpr>) -> LinExpr {
        if let Some(e) = expr {
            e
        } else {
            self.overflow = true;
            LinExpr::constant(Rational::zero())
        }
    }

    fn index_of(&mut self, symbol: SymbolId) -> usize {
        if let Some(&index) = self.var_index.get(&symbol) {
            self.touch(index);
            return index;
        }
        let index = self.next_var;
        self.next_var += 1;
        self.vars.push(symbol);
        self.var_index.insert(symbol, index);
        self.touch(index);
        index
    }

    fn index_of_opaque(&mut self, term: TermId) -> usize {
        if let Some(&index) = self.opaque_var_index.get(&term) {
            self.touch(index);
            return index;
        }
        let index = self.next_var;
        self.next_var += 1;
        self.opaque_var_index.insert(term, index);
        self.touch(index);
        index
    }

    /// Records one column touch when [`IntCollector::record_touches`] is on.
    fn touch(&mut self, index: usize) {
        if self.record_touches == TouchLog::On {
            self.touch_log.push(index);
        }
    }

    fn variable_count(&self) -> usize {
        self.next_var
    }

    fn has_opaque_vars(&self) -> bool {
        !self.opaque_var_index.is_empty()
    }

    fn collect(
        &mut self,
        arena: &TermArena,
        term: TermId,
        negated: bool,
    ) -> Result<(), SolverError> {
        self.collect_until(arena, term, negated, || false).map(|_| ())
    }

    /// Collects one assertion with an explicit worklist and optional deadline.
    ///
    /// Boolean spine depth is controlled directly by SMT-LIB input. The former
    /// recursive walk aborted on an 18,000-deep `BlockedNQueens` conjunction,
    /// preventing the deadline-aware caller from returning `unknown`. Pushing
    /// the right operand first preserves the recursive walk's left-to-right
    /// variable and constraint order.
    fn collect_within(
        &mut self,
        arena: &TermArena,
        term: TermId,
        negated: bool,
        deadline: Option<Instant>,
    ) -> Result<bool, SolverError> {
        // A portfolio stop token can interrupt even a deadline-free
        // relaxation. Only callers that handle an incomplete walk poll it.
        self.collect_until(arena, term, negated, || past_deadline(deadline))
    }

    fn collect_until(
        &mut self,
        arena: &TermArena,
        term: TermId,
        negated: bool,
        interrupted: impl Fn() -> bool,
    ) -> Result<bool, SolverError> {
        let mut work = vec![(term, negated)];
        while let Some((current, current_negated)) = work.pop() {
            if interrupted() {
                return Ok(false);
            }
            match arena.node(current) {
                TermNode::BoolConst(value) => {
                    if *value == current_negated {
                        self.trivially_unsat = true;
                    }
                }
                TermNode::App {
                    op: Op::BoolNot,
                    args,
                } => work.push((args[0], !current_negated)),
                TermNode::App {
                    op: Op::BoolAnd,
                    args,
                } if !current_negated => {
                    work.push((args[1], false));
                    work.push((args[0], false));
                }
                TermNode::App {
                    op: Op::BoolOr,
                    args,
                } if current_negated => {
                    work.push((args[1], true));
                    work.push((args[0], true));
                }
                TermNode::App { op, args }
                    if matches!(op, Op::IntLt | Op::IntLe | Op::IntGt | Op::IntGe) =>
                {
                    let left = self.linearize(arena, args[0])?;
                    let right = self.linearize(arena, args[1])?;
                    self.push_comparison(*op, &left, &right, current_negated);
                }
                TermNode::App { op: Op::Eq, args } if is_int(arena, args[0]) => {
                    if current_negated {
                        return Err(unsupported_lia("integer disequality (needs DPLL(T))"));
                    }
                    let left = self.linearize(arena, args[0])?;
                    let right = self.linearize(arena, args[1])?;
                    let diff = self.guard(left.sub(&right));
                    let diff_neg = self.guard(diff.neg());
                    self.constraints.push(Constraint {
                        expr: diff,
                        strict: false,
                        mult: Vec::new(),
                        origin: self.current_origin,
                    });
                    self.constraints.push(Constraint {
                        expr: diff_neg,
                        strict: false,
                        mult: Vec::new(),
                        origin: self.current_origin,
                    });
                }
                _ => {
                    return Err(unsupported_lia(
                        "assertion is not a conjunctive linear integer constraint",
                    ));
                }
            }
        }
        Ok(true)
    }

    fn push_comparison(&mut self, op: Op, left: &LinExpr, right: &LinExpr, negated: bool) {
        let effective = if negated { negate_int_op(op) } else { op };
        let (expr, strict) = match effective {
            Op::IntLt => (left.sub(right), true),
            Op::IntLe => (left.sub(right), false),
            Op::IntGt => (right.sub(left), true),
            Op::IntGe => (right.sub(left), false),
            _ => unreachable!("push_comparison only handles integer order relations"),
        };
        let expr = self.guard(expr);
        self.constraints.push(Constraint {
            expr,
            strict,
            mult: Vec::new(),
            origin: self.current_origin,
        });
    }

    /// Turns an integer term into a linear expression over the tracked columns.
    ///
    /// # Why this is an explicit worklist and not native recursion
    ///
    /// The walk's depth is the term's *nesting* depth, which an SMT-LIB source
    /// controls directly with a left-associated `(+ (+ (+ n 1) 1) 1)` spine.
    /// A recursive walk **aborted** the process with a stack overflow there,
    /// which is strictly worse than declining: the solver cannot report a
    /// first-class `unknown` and a harness reads the exit as a crash (the
    /// failure mode fixed in `fcc8760d`). Operands are entered left to right, so
    /// column indices are still assigned in the order the recursive walk
    /// assigned them.
    fn linearize(&mut self, arena: &TermArena, term: TermId) -> Result<LinExpr, SolverError> {
        enum Step {
            Enter(TermId),
            Build(TermId),
        }
        let mut work = vec![Step::Enter(term)];
        // Operand results, in completion order; a `Build` pops exactly its own.
        let mut values: Vec<LinExpr> = Vec::new();
        // Application nodes already linearized on THIS call (ADR-1940). The
        // worklist below removed the stack overflow, not the exponential: an
        // `Enter` pushes BOTH operands, so on a `let`-shared DAG the number of
        // work items is the number of root-to-leaf PATHS. An explicit worklist
        // bounds STACK, a depth cap bounds path LENGTH, and neither bounds path
        // COUNT.
        //
        // Scoped to one call, never to the collector: `index_of` appends to
        // `touch_log` when recording is on, and a shared entry skips the repeat
        // touches. Within one literal that is invisible -- the cold numbering is
        // `dedup(concat(...))`, the FIRST touch of every column still happens on
        // the walk that fills the memo, and dedup drops exactly the repeats a
        // memo hit skips. Across literals it would not be, so the memo dies with
        // the call.
        let mut memo: HashMap<TermId, LinExpr> = HashMap::new();
        while let Some(step) = work.pop() {
            match step {
                Step::Enter(t) if memo.contains_key(&t) => {
                    values.push(memo[&t].clone());
                }
                Step::Enter(t) => match arena.node(t) {
                    TermNode::IntConst(value) => {
                        values.push(LinExpr::constant(Rational::integer(*value)));
                    }
                    TermNode::Symbol(symbol) if is_int(arena, t) => {
                        let index = self.index_of(*symbol);
                        values.push(LinExpr::var(index));
                    }
                    TermNode::App {
                        op: Op::Apply(_), ..
                    } if self.allow_opaque_apps && is_int(arena, t) => {
                        let index = self.index_of_opaque(t);
                        values.push(LinExpr::var(index));
                    }
                    TermNode::App {
                        op: Op::IntNeg,
                        args,
                    } => {
                        let arg = args[0];
                        work.push(Step::Build(t));
                        work.push(Step::Enter(arg));
                    }
                    TermNode::App {
                        op: Op::IntAdd | Op::IntSub | Op::IntMul,
                        args,
                    } => {
                        let (left, right) = (args[0], args[1]);
                        work.push(Step::Build(t));
                        // Pushed right-first so the left operand is entered
                        // first and lands first in `values`.
                        work.push(Step::Enter(right));
                        work.push(Step::Enter(left));
                    }
                    _ => {
                        return Err(unsupported_lia(
                            "non-linear or non-integer subterm in a constraint",
                        ));
                    }
                },
                Step::Build(t) => {
                    let TermNode::App { op, .. } = arena.node(t) else {
                        unreachable!("Build is only pushed for integer applications")
                    };
                    let built = match op {
                        Op::IntNeg => {
                            let a = values.pop().expect("one operand");
                            self.guard(a.neg())
                        }
                        Op::IntAdd => {
                            let b = values.pop().expect("right operand");
                            let a = values.pop().expect("left operand");
                            self.guard(a.add(&b))
                        }
                        Op::IntSub => {
                            let b = values.pop().expect("right operand");
                            let a = values.pop().expect("left operand");
                            self.guard(a.sub(&b))
                        }
                        Op::IntMul => {
                            let b = values.pop().expect("right operand");
                            let a = values.pop().expect("left operand");
                            if a.is_constant() {
                                self.guard(b.scale(a.constant))
                            } else if b.is_constant() {
                                self.guard(a.scale(b.constant))
                            } else {
                                return Err(unsupported_lia("nonlinear integer multiplication"));
                            }
                        }
                        _ => {
                            unreachable!("Build is only pushed for the arithmetic operators above")
                        }
                    };
                    memo.insert(t, built.clone());
                    values.push(built);
                }
            }
        }
        Ok(values.pop().expect("the root's value"))
    }
}

// ---------------------------------------------------------------------------
// Exact-rational general simplex (a second, independent QF_LRA engine).
//
// `check_with_lra_simplex` decides the same conjunctive `QF_LRA` fragment as
// `check_with_lra`, by the Dutertre–de Moura "simplex with bounds" over exact
// δ-rationals (the δ infinitesimal encodes strict inequalities). It is an
// alternative search guarded by the same trust anchors: every `sat` model is
// replayed through the ground evaluator, and every `unsat` is cross-checked
// against the Fourier–Motzkin engine's Farkas certificate (a disagreement is a
// soundness alarm). Native Farkas extraction from the final tableau is future
// work; for now the certificate is supplied (and independently verified) via
// `lra_farkas_certificate`, so the two engines validate each other.
// ---------------------------------------------------------------------------

/// A δ-rational `c + k·δ`, where δ is a positive infinitesimal used to model
/// strict bounds exactly. Ordered lexicographically by `(c, k)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Delta {
    c: Rational,
    k: Rational,
}

impl Delta {
    fn rational(c: Rational) -> Self {
        Delta {
            c,
            k: Rational::zero(),
        }
    }
    fn zero() -> Self {
        Delta::rational(Rational::zero())
    }
    /// Exact addition; `None` on `i128` overflow (degrades to `unknown`).
    fn add(self, other: Self) -> Option<Self> {
        Some(Delta {
            c: self.c.checked_add(other.c)?,
            k: self.k.checked_add(other.k)?,
        })
    }
    /// Exact subtraction; `None` on `i128` overflow (degrades to `unknown`).
    fn sub(self, other: Self) -> Option<Self> {
        Some(Delta {
            c: self.c.checked_sub(other.c)?,
            k: self.k.checked_sub(other.k)?,
        })
    }
    /// Exact scaling; `None` on `i128` overflow (degrades to `unknown`).
    fn scale(self, factor: Rational) -> Option<Self> {
        Some(Delta {
            c: self.c.checked_mul(factor)?,
            k: self.k.checked_mul(factor)?,
        })
    }
    /// Lexicographic `(c, k)` comparison; `None` on `i128` overflow during the
    /// cross-multiplication (the caller defers to `unknown`, never a wrong answer).
    fn checked_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(
            self.c
                .checked_cmp(&other.c)?
                .then(self.k.checked_cmp(&other.k)?),
        )
    }
}

/// Decides a conjunctive `QF_LRA` query by the exact-rational general simplex.
///
/// The returned [`Model`] assigns each real variable a [`Value::Real`] and
/// replays against the original assertions (the `sat` trust anchor). On `unsat`
/// the result is cross-checked against the Fourier–Motzkin Farkas certificate.
///
/// # Errors
///
/// Returns [`SolverError::Unsupported`] for non-conjunctive-`QF_LRA` input, or
/// [`SolverError::Backend`] on a `sat` replay failure or a disagreement with the
/// Fourier–Motzkin engine (either is a soundness alarm).
pub fn check_with_lra_simplex(
    arena: &TermArena,
    assertions: &[TermId],
) -> Result<CheckResult, SolverError> {
    let mut ctx = Collector::default();
    for &assertion in assertions {
        ctx.collect(arena, assertion, false)?;
    }
    if ctx.trivially_unsat {
        return Ok(CheckResult::Unsat);
    }

    match simplex_feasible(&ctx.constraints, ctx.variable_count()) {
        Some(SimplexOutcome::Sat(values)) => {
            let mut model = Model::new();
            let mut assignment = axeyum_ir::Assignment::new();
            for (&symbol, &index) in &ctx.var_index {
                model.set(symbol, Value::Real(values[index]));
                assignment.set(symbol, Value::Real(values[index]));
            }
            for &assertion in assertions {
                match eval(arena, assertion, &assignment) {
                    Ok(Value::Bool(true)) => {}
                    Ok(_) => {
                        return Err(SolverError::Backend(format!(
                            "lra simplex sat model replay failed: assertion #{} not satisfied",
                            assertion.index()
                        )));
                    }
                    Err(error) => {
                        return Err(SolverError::Backend(format!(
                            "lra simplex sat model replay failed: assertion #{} eval error: {error}",
                            assertion.index()
                        )));
                    }
                }
            }
            Ok(CheckResult::Sat(model))
        }
        Some(SimplexOutcome::Unsat(multipliers)) => {
            // Self-check the simplex's own Farkas certificate (no Fourier–Motzkin
            // dependency): the multipliers must independently refute the system.
            let atoms: Vec<FarkasAtom> = ctx.constraints.iter().map(FarkasAtom::from).collect();
            let origins: Vec<usize> = ctx.constraints.iter().map(|c| c.origin).collect();
            let certificate = FarkasCertificate {
                atoms,
                multipliers,
                origins,
                vars: ctx.vars.clone(),
            };
            if certificate.verify() {
                Ok(CheckResult::Unsat)
            } else {
                Err(SolverError::Backend(
                    "lra simplex Farkas certificate failed self-check (tableau extraction bug)"
                        .to_string(),
                ))
            }
        }
        // Iteration backstop hit without a verdict: defer to Fourier–Motzkin.
        None => check_with_lra(arena, assertions),
    }
}

/// The result of the general simplex: a satisfying rational assignment, or the
/// Farkas multipliers (over the original constraints) refuting the system. `None`
/// from [`simplex_feasible`] means the iteration backstop was hit without a
/// verdict (practically unreachable under Bland's rule), and the caller defers.
enum SimplexOutcome {
    Sat(Vec<Rational>),
    Unsat(Vec<Rational>),
}

/// Exact-rational general simplex: returns a satisfying rational assignment for
/// the `nvars` original variables ([`SimplexOutcome::Sat`]) or the Farkas
/// multipliers refuting the system ([`SimplexOutcome::Unsat`]); `None` only if
/// the iteration backstop is reached without deciding.
fn simplex_feasible(constraints: &[Constraint], nvars: usize) -> Option<SimplexOutcome> {
    let mut pivots = 0;
    simplex_feasible_counting_pivots(constraints, nvars, &mut pivots, None)
}

/// [`simplex_feasible`] with its pivot count recorded into the integer-route
/// counters ([`crate::lia_counters`]).
///
/// Separate from [`simplex_feasible`] on purpose: the LRA entry point
/// ([`check_with_lra_simplex`]) shares this engine, and folding its solves into
/// `simplex_solves` would make a `QF_LIA` figure include work no integer route
/// did. Only the three integer call sites — branch-and-bound, the LP relaxation
/// probe and the relaxation-core extractor — go through here.
fn simplex_feasible_lia(
    constraints: &[Constraint],
    nvars: usize,
    deadline: Option<Instant>,
) -> Option<SimplexOutcome> {
    let mut pivots = 0u64;
    let outcome = simplex_feasible_counting_pivots(constraints, nvars, &mut pivots, deadline);
    lia_counters::record_simplex_solve(
        pivots,
        constraints.len() as u64,
        (nvars + constraints.len()) as u64,
        outcome.is_none(),
    );
    outcome
}

/// The engine itself. `pivots` is incremented once per `pivot_and_update`; it is
/// a local at every call site and recorded (if at all) once on return, so the
/// hot loop takes no thread-local read.
#[allow(clippy::too_many_lines)]
fn simplex_feasible_counting_pivots(
    constraints: &[Constraint],
    nvars: usize,
    pivots: &mut u64,
    deadline: Option<Instant>,
) -> Option<SimplexOutcome> {
    use core::cmp::Ordering;
    if past_deadline(deadline) {
        return None;
    }
    let zero = Rational::zero();
    let m = constraints.len();
    let total = nvars + m;
    // Variable layout: 0..nvars original (free), nvars..total slacks (one per
    // constraint). Slack j = the linear part of constraint j; its upper bound is
    // -constant (minus δ when the constraint is strict). Originals are free.
    let mut upper: Vec<Option<Delta>> = vec![None; total];
    let mut value: Vec<Delta> = vec![Delta::zero(); total];
    // Tableau rows: for each basic var, coefficients over the (current) nonbasic
    // vars. Initially every slack is basic over the original nonbasic vars.
    let mut row: std::collections::HashMap<usize, std::collections::HashMap<usize, Rational>> =
        std::collections::HashMap::new();
    let mut basic: std::collections::BTreeSet<usize> = std::collections::BTreeSet::new();
    let mut nonbasic: std::collections::BTreeSet<usize> = (0..nvars).collect();

    for (j, constraint) in constraints.iter().enumerate() {
        if j % 256 == 0 && past_deadline(deadline) {
            return None;
        }
        let slack = nvars + j;
        // `-constant` can overflow (`i128::MIN`); on overflow defer to `unknown`.
        let bound_c = constraint.expr.constant.checked_neg()?;
        let bound_k = if constraint.strict {
            Rational::integer(-1)
        } else {
            Rational::zero()
        };
        upper[slack] = Some(Delta {
            c: bound_c,
            k: bound_k,
        });
        let mut coeffs = std::collections::HashMap::new();
        for (&i, &a) in &constraint.expr.coeffs {
            if !a.is_zero() {
                coeffs.insert(i, a);
            }
        }
        row.insert(slack, coeffs);
        basic.insert(slack);
        // slack value = Σ a_i·value[x_i] = 0 (all originals start at 0).
    }

    // Bland's rule guarantees termination; the bound is a generous backstop.
    for _ in 0..(100_000 + 50 * total * total) {
        if past_deadline(deadline) {
            return None;
        }
        // Smallest-index basic variable violating its (upper) bound (`Overflow`
        // = an `i128` overflow during a comparison, deferred to `unknown`).
        let b = match first_violating(&basic, &value, &upper) {
            Violating::Some(b) => b,
            Violating::Overflow => return None,
            // Feasible: instantiate δ to a concrete positive rational.
            Violating::None => {
                return Some(SimplexOutcome::Sat(extract_model(
                    constraints,
                    nvars,
                    &value,
                    deadline,
                )?));
            }
        };
        let target = upper[b].expect("violating basic has an upper bound");

        // b is above its upper bound and must decrease. Find a suitable entering
        // nonbasic (smallest index, Bland): one that can move in the direction
        // that decreases b.
        let mut entering: Option<usize> = None;
        for &n in &nonbasic {
            let a = row[&b].get(&n).copied().unwrap_or(zero);
            if a.is_zero() {
                continue;
            }
            // Sign of `a` (compared to zero) never overflows.
            let suitable = if a.cmp(&zero) == Ordering::Greater {
                // decrease n (no lower bounds anywhere → always possible)
                true
            } else {
                // increase n (possible unless n is at its upper bound)
                match upper[n] {
                    Some(u) => value[n].checked_cmp(&u)? == Ordering::Less,
                    None => true,
                }
            };
            if suitable {
                entering = Some(n);
                break;
            }
        }
        let Some(n) = entering else {
            // Infeasible. `b` is a slack above its upper bound that cannot
            // decrease; every blocking nonbasic is a slack at its upper bound
            // with a negative coefficient. The Farkas refutation is
            // 1·(constraint of b) + Σ (−c_n)·(constraint of slack n); free
            // original nonbasics have coefficient 0 here and are skipped.
            // Coefficient overflow here defers to `unknown` (never a wrong unsat;
            // the certificate is independently re-verified upstream anyway).
            let mut multipliers = vec![Rational::zero(); m];
            multipliers[b - nvars] = multipliers[b - nvars].checked_add(Rational::integer(1))?;
            for (&var, &coeff) in &row[&b] {
                if var >= nvars {
                    multipliers[var - nvars] = multipliers[var - nvars].checked_sub(coeff)?;
                }
            }
            return Some(SimplexOutcome::Unsat(multipliers));
        };

        *pivots += 1;
        pivot_and_update(
            &mut row,
            &mut basic,
            &mut nonbasic,
            &mut value,
            (b, n),
            target,
            deadline,
        )?;
    }
    // Backstop reached without a verdict: report feasible only if no bound is
    // violated, otherwise defer (`None`) — the caller falls back to the
    // Fourier–Motzkin engine rather than risk a wrong answer.
    match first_violating(&basic, &value, &upper) {
        Violating::Some(_) | Violating::Overflow => None,
        Violating::None => Some(SimplexOutcome::Sat(extract_model(
            constraints,
            nvars,
            &value,
            deadline,
        )?)),
    }
}

/// Outcome of [`first_violating`]: a violating basic variable, none violating, or
/// an `i128` overflow during a bound comparison (deferred to a graceful
/// `unknown` upstream — never a wrong verdict).
enum Violating {
    Some(usize),
    None,
    Overflow,
}

/// The smallest-index basic variable above its upper bound.
fn first_violating(
    basic: &std::collections::BTreeSet<usize>,
    value: &[Delta],
    upper: &[Option<Delta>],
) -> Violating {
    use core::cmp::Ordering;
    for &b in basic {
        if let Some(u) = upper[b] {
            match value[b].checked_cmp(&u) {
                Some(Ordering::Greater) => return Violating::Some(b),
                Some(_) => {}
                None => return Violating::Overflow,
            }
        }
    }
    Violating::None
}

/// Pivots basic `b` out and nonbasic `n` in, setting `value[b]` to `target` and
/// updating every value and tableau row (Dutertre–de Moura `pivotAndUpdate`).
///
/// Returns `None` on any `i128` overflow (the caller defers to a graceful
/// `unknown`, never a wrong verdict). On `None` the tableau may be left partially
/// updated, but the caller discards it.
fn pivot_and_update(
    row: &mut std::collections::HashMap<usize, std::collections::HashMap<usize, Rational>>,
    basic: &mut std::collections::BTreeSet<usize>,
    nonbasic: &mut std::collections::BTreeSet<usize>,
    value: &mut [Delta],
    pivot: (usize, usize),
    target: Delta,
    deadline: Option<Instant>,
) -> Option<()> {
    let (b, n) = pivot;
    let a_bn = row[&b][&n];
    // `1 / a_bn` is `a_bn.recip()`, made overflow-safe via `checked_div`.
    let inv = Rational::integer(1).checked_div(a_bn)?;
    let theta = target.sub(value[b])?.scale(inv)?;
    value[n] = value[n].add(theta)?;
    value[b] = target;
    for (index, &i) in basic.iter().enumerate() {
        if index % 256 == 0 && past_deadline(deadline) {
            return None;
        }
        if i == b {
            continue;
        }
        if let Some(&a_in) = row[&i].get(&n)
            && !a_in.is_zero()
        {
            value[i] = value[i].add(theta.scale(a_in)?)?;
        }
    }

    // Rewrite the tableau: express n in terms of b and the other nonbasics.
    let row_b = row.remove(&b).expect("b is basic");
    let mut row_n: std::collections::HashMap<usize, Rational> = std::collections::HashMap::new();
    row_n.insert(b, inv);
    for (&k, &coeff) in &row_b {
        if k != n {
            row_n.insert(k, coeff.checked_mul(inv)?.checked_neg()?);
        }
    }
    // Substitute the new n-row into every other basic row mentioning n.
    let others: Vec<usize> = basic.iter().copied().filter(|&i| i != b).collect();
    for (index, i) in others.into_iter().enumerate() {
        if index % 256 == 0 && past_deadline(deadline) {
            return None;
        }
        if let Some(a_in) = row.get_mut(&i).and_then(|r| r.remove(&n))
            && !a_in.is_zero()
        {
            let additions: Vec<(usize, Rational)> = row_n
                .iter()
                .map(|(&k, &c)| a_in.checked_mul(c).map(|p| (k, p)))
                .collect::<Option<_>>()?;
            let r = row.get_mut(&i).expect("basic row exists");
            for (k, delta) in additions {
                let entry = r.entry(k).or_insert_with(Rational::zero);
                *entry = (*entry).checked_add(delta)?;
            }
            r.retain(|_, c| !c.is_zero());
        }
    }
    row.insert(n, row_n);

    basic.remove(&b);
    basic.insert(n);
    nonbasic.remove(&n);
    nonbasic.insert(b);
    Some(())
}

/// Turns the δ-rational assignment into a concrete rational model by choosing a
/// positive δ small enough that every original constraint still holds. `None` on
/// any `i128` overflow (the caller defers to a graceful `unknown`).
fn extract_model(
    constraints: &[Constraint],
    nvars: usize,
    value: &[Delta],
    deadline: Option<Instant>,
) -> Option<Vec<Rational>> {
    use core::cmp::Ordering;
    let zero = Rational::zero();
    // Each original variable is `c_i + k_i·δ`. For a constraint with combined
    // δ-coefficient K > 0 the bound on δ is -C/K (C < 0 in any δ-feasible
    // solution); δ* is half the tightest such bound (or 1/2 if unbounded).
    let mut delta_star = Rational::integer(1);
    for (index, constraint) in constraints.iter().enumerate() {
        if index % 256 == 0 && past_deadline(deadline) {
            return None;
        }
        let mut big_c = constraint.expr.constant;
        let mut big_k = Rational::zero();
        for (&i, &a) in &constraint.expr.coeffs {
            big_c = big_c.checked_add(a.checked_mul(value[i].c)?)?;
            big_k = big_k.checked_add(a.checked_mul(value[i].k)?)?;
        }
        if big_k.checked_cmp(&zero)? == Ordering::Greater {
            let bound = big_c.checked_neg()?.checked_div(big_k)?;
            if bound.checked_cmp(&delta_star)? == Ordering::Less {
                delta_star = bound;
            }
        }
    }
    delta_star = delta_star.checked_mul(Rational::new(1, 2))?;

    (0..nvars)
        .map(|i| value[i].c.checked_add(value[i].k.checked_mul(delta_star)?))
        .collect()
}

#[cfg(test)]
mod gomory_internal_tests {
    use super::*;

    #[test]
    fn integer_simplex_inner_call_honors_its_deadline() {
        let constraint = bound_constraint(0, Rational::integer(1), Rational::integer(0));
        assert!(matches!(
            simplex_feasible_lia(std::slice::from_ref(&constraint), 1, None),
            Some(SimplexOutcome::Sat(_))
        ));
        assert!(simplex_feasible_lia(&[constraint], 1, Some(Instant::now())).is_none());
    }

    #[test]
    fn int_collector_survives_a_deep_boolean_spine() {
        const DEPTH: usize = 100_000;
        let mut arena = TermArena::new();
        let leaf = arena.bool_const(true);
        let mut root = leaf;
        for _ in 0..DEPTH {
            root = arena.and(root, leaf).expect("Boolean conjunction");
        }

        let mut collector = IntCollector::new(false);
        collector
            .collect(&arena, root, false)
            .expect("deep conjunction collection");
        assert!(!collector.trivially_unsat);
        assert!(collector.constraints.is_empty());
    }

    #[test]
    fn int_collector_honors_an_expired_deadline() {
        let mut arena = TermArena::new();
        let leaf = arena.bool_const(true);
        let root = arena.and(leaf, leaf).expect("Boolean conjunction");
        let expired = Instant::now()
            .checked_sub(std::time::Duration::from_secs(1))
            .expect("representable prior instant");

        let mut collector = IntCollector::new(false);
        assert!(
            !collector
                .collect_within(&arena, root, false, Some(expired))
                .expect("deadline-aware collection")
        );
        assert!(collector.constraints.is_empty());
    }

    /// Builds the constraint set for `2x + 2y <= 1 ∧ 2x + 2y >= 1`
    /// (i.e. `x + y = 1/2`), which is LP-feasible but has NO integer point.
    /// Variables: index 0 = x, index 1 = y.
    fn x_plus_y_half() -> Vec<Constraint> {
        // 2x + 2y <= 1  →  2x + 2y - 1 <= 0
        let mut c0 = BTreeMap::new();
        c0.insert(0, Rational::integer(2));
        c0.insert(1, Rational::integer(2));
        // 2x + 2y >= 1  →  1 - 2x - 2y <= 0
        let mut c1 = BTreeMap::new();
        c1.insert(0, Rational::integer(-2));
        c1.insert(1, Rational::integer(-2));
        vec![
            Constraint {
                expr: LinExpr {
                    coeffs: c0,
                    constant: Rational::integer(-1),
                },
                strict: false,
                mult: Vec::new(),
                origin: 0,
            },
            Constraint {
                expr: LinExpr {
                    coeffs: c1,
                    constant: Rational::integer(1),
                },
                strict: false,
                mult: Vec::new(),
                origin: 1,
            },
        ]
    }

    #[test]
    fn bnb_alone_leaves_x_plus_y_half_unknown() {
        // Branch-and-bound with a generous-but-finite budget keeps finding shifted
        // fractional vertices and exhausts the budget → `Unknown`. This documents
        // that the Gomory round adds STRICTLY NEW coverage.
        let mut constraints = x_plus_y_half();
        // A small finite node budget; B&B keeps finding shifted fractional
        // vertices and never closes the tree, so it exhausts the budget →
        // `Unknown`. (The production path uses MAX_LIA_BNB_NODES = 50_000 and is
        // likewise inconclusive here; a small budget keeps this test fast while
        // making the same point.)
        let mut budget = 300u64;
        let outcome = lia_branch_and_bound(&mut constraints, 2, &mut budget, None);
        assert!(
            matches!(outcome, LiaBnb::Unknown(_)),
            "B&B alone must stall to Unknown on x+y=1/2, got a decision"
        );
        assert_eq!(budget, 0, "B&B should have consumed its whole node budget");
    }

    #[test]
    fn gomory_decides_x_plus_y_half_unsat() {
        // The same system is decided `unsat` by the bounded Gomory cut round.
        let constraints = x_plus_y_half();
        let outcome = lia_gomory_cuts(&constraints, 2, None);
        assert!(
            matches!(outcome, Some(LiaBnb::Unsat)),
            "Gomory cuts must decide x+y=1/2 unsat, got {:?}",
            outcome.map(|o| match o {
                LiaBnb::Sat(_) => "Sat",
                LiaBnb::Unsat => "Unsat",
                LiaBnb::Unknown(_) => "Unknown",
            })
        );
    }

    #[test]
    fn cancelled_relaxation_never_uses_an_incomplete_collection() {
        use axeyum_ir::stop::{StopScope, StopToken};
        let mut arena = TermArena::new();
        let contradiction = arena.bool_const(false);
        let token = StopToken::new();
        token.request();
        let scope = StopScope::install(&token);
        assert_eq!(
            lp_relaxation_feasibility_with_options(&arena, &[contradiction], false, None),
            LpRelaxation::Unknown
        );
        assert_eq!(
            lia_lp_relaxation_unsat_core(&arena, &[contradiction], false).unwrap(),
            None
        );
        drop(scope);
        assert_eq!(
            lp_relaxation_feasibility_with_options(&arena, &[contradiction], false, None),
            LpRelaxation::Infeasible
        );
    }

    #[test]
    fn lp_relaxation_honors_the_caller_deadline() {
        let mut arena = TermArena::new();
        let x = arena.int_var("x").unwrap();
        let zero = arena.int_const(0);
        let one = arena.int_const(1);
        let upper = arena.int_le(x, zero).unwrap();
        let lower = arena.int_ge(x, one).unwrap();
        let assertions = [upper, lower];

        assert_eq!(
            lp_relaxation_feasibility(&arena, &assertions, Some(Instant::now())),
            LpRelaxation::Unknown
        );
        assert_eq!(
            lp_relaxation_feasibility_opaque_apps(&arena, &assertions, Some(Instant::now())),
            LpRelaxation::Unknown
        );
        assert_eq!(
            lp_relaxation_feasibility(&arena, &assertions, None),
            LpRelaxation::Infeasible
        );
    }

    #[test]
    fn lp_relaxation_unsat_core_names_integer_assertions() {
        let mut arena = TermArena::new();
        let x = arena.int_var("x").expect("x");
        let zero = arena.int_const(0);
        let one = arena.int_const(1);
        let ge = arena.int_ge(x, one).expect("x>=1");
        let le = arena.int_le(x, zero).expect("x<=0");

        let core = lia_lp_relaxation_unsat_core(&arena, &[ge, le], false)
            .expect("core extraction")
            .expect("LP-infeasible core");
        assert_eq!(core, vec![0, 1]);
    }

    #[test]
    fn lp_relaxation_unsat_core_allows_opaque_int_apps() {
        let mut arena = TermArena::new();
        let f = arena
            .declare_fun("f", &[Sort::Int], Sort::Int)
            .expect("declare f");
        let zero = arena.int_const(0);
        let app = arena.apply(f, &[zero]).expect("f(0)");
        let one = arena.int_const(1);
        let ge = arena.int_ge(app, one).expect("f(0)>=1");
        let le = arena.int_le(app, zero).expect("f(0)<=0");

        let core = lia_lp_relaxation_unsat_core(&arena, &[ge, le], true)
            .expect("core extraction")
            .expect("LP-infeasible opaque core");
        assert_eq!(core, vec![0, 1]);
    }

    #[test]
    fn lp_relaxation_core_minimizer_removes_redundant_atoms() {
        let mut arena = TermArena::new();
        let x = arena.int_var("x").expect("x");
        let y = arena.int_var("y").expect("y");
        let zero = arena.int_const(0);
        let one = arena.int_const(1);
        let ge = arena.int_ge(x, one).expect("x>=1");
        let le = arena.int_le(x, zero).expect("x<=0");
        let y_ge = arena.int_ge(y, zero).expect("y>=0");

        let assertions = vec![ge, le, y_ge];
        let mut core = vec![0, 1, 2];
        minimize_lp_relaxation_core(&arena, &assertions, false, &mut core);
        assert_eq!(core, vec![0, 1]);
    }
}

/// `SolverConfig::memory_limit_mb` reaching the OFFLINE Fourier–Motzkin route.
///
/// # Why these tests are here rather than in `crate::memory_budget`
///
/// The three `QF_LRA` files the kernel OOM killer took on 2026-09-08 did not go
/// anywhere near the online CDCL(T) route that ADR-1752's admission screen
/// gates. `gdb` on a live 4.4 GB process named the stack:
/// `lra::decide_within` <- `lra::check_with_lra_within_certified` <-
/// `dpll_t::check_with_lra_dpll_within` <- `nra::check_with_nra` <-
/// `auto::check_auto_dispatch`. So the bound has to be tested where the bytes
/// are, and the bytes are here.
#[cfg(test)]
mod cube_order_tests {
    use super::*;

    use crate::lazy_smt_counters::{LazySmtCountersGuard, last_lazy_smt_counters};

    /// `count` real constraints `x_i <= i` over `count` distinct variables plus
    /// one contradiction on `x0`, so the system is UNSAT and large enough to be
    /// over [`crate::lra_route::SIMPLEX_FIRST_AT_CONSTRAINTS`].
    fn wide_unsatisfiable_system(count: usize) -> (TermArena, Vec<TermId>) {
        let mut arena = TermArena::new();
        let mut assertions = Vec::with_capacity(count + 1);
        for i in 0..count {
            let x = arena
                .real_var(&format!("cube_order_x{i}"))
                .expect("a real variable");
            let bound = arena.real_const(Rational::integer(i as i128));
            assertions.push(arena.real_le(x, bound).expect("x_i <= i"));
        }
        let x0 = arena.real_var("cube_order_x0").expect("a real variable");
        let one = arena.real_const(Rational::integer(1));
        assertions.push(arena.real_ge(x0, one).expect("x0 >= 1"));
        (arena, assertions)
    }

    /// **The elimination does not run at all on a large system, so the
    /// `32*n^2` multiplier matrix is never allocated.**
    ///
    /// This pins the ORDER, which is the composition of two lanes and is what a
    /// refactor would silently undo. The multiplier matrix is built on the
    /// statement immediately before `solve`, so "Fourier–Motzkin did not run" and
    /// "the matrix was not built" are the same observation, and the counters
    /// make it one a test can take: `cube_fm_ms == 0` and `cube_fm_declines == 0`
    /// while `cube_simplex_calls == 1`.
    ///
    /// Moving the `simplex_first` call after the tagging — the arrangement
    /// either lane would have written alone — leaves the verdict identical and
    /// turns all three of those numbers over, which is why the assertion is on
    /// the counters and not on the result.
    #[test]
    fn a_large_system_is_decided_without_entering_fourier_motzkin() {
        let n = crate::lra_route::SIMPLEX_FIRST_AT_CONSTRAINTS + 8;
        let (arena, assertions) = wide_unsatisfiable_system(n);

        let guard = LazySmtCountersGuard::enable();
        let decision = decide(&arena, &assertions).expect("a decision");
        let counters = last_lazy_smt_counters().expect("counting was enabled");
        drop(guard);

        assert!(
            matches!(decision, Decision::UnsatFarkas { .. }),
            "the simplex must decide this system and certify it"
        );
        assert_eq!(
            counters.cube_decisions, 1,
            "exactly one conjunctive decision should have been counted"
        );
        assert_eq!(
            counters.cube_simplex_calls, 1,
            "the simplex should have run exactly once"
        );
        assert_eq!(
            counters.cube_fm_declines, 0,
            "Fourier–Motzkin must not have run, so it cannot have declined"
        );
        assert_eq!(
            counters.cube_fm,
            std::time::Duration::ZERO,
            "no time may be spent inside Fourier–Motzkin"
        );
        assert_eq!(
            counters.cube_matrices, 0,
            "the `32*n^2` multiplier matrix must never be allocated — the whole \
             point of the ordering, and a SEPARATE observation from whether the \
             elimination ran, since moving the simplex-first arm below the \
             tagging leaves the elimination unrun and the matrix built"
        );
    }

    /// The mirror of the test above, and the reason the threshold is a bound
    /// rather than a swap: BELOW it the elimination still goes first, which is
    /// what keeps the exact refutation small systems get.
    ///
    /// Derived from the constant, never a literal — a test that spelled `256`
    /// would keep passing after somebody moved the bound and would then be
    /// measuring nothing.
    #[test]
    fn a_small_system_still_enters_fourier_motzkin_first() {
        let n = 4;
        assert!(
            n < crate::lra_route::SIMPLEX_FIRST_AT_CONSTRAINTS,
            "this test is only meaningful below the threshold"
        );
        let (arena, assertions) = wide_unsatisfiable_system(n);

        let guard = LazySmtCountersGuard::enable();
        let decision = decide(&arena, &assertions).expect("a decision");
        let counters = last_lazy_smt_counters().expect("counting was enabled");
        drop(guard);

        assert!(
            matches!(decision, Decision::UnsatFarkas { .. }),
            "the elimination must decide this system"
        );
        assert_eq!(
            counters.cube_simplex_calls, 0,
            "below the threshold the simplex must not be reached at all"
        );
        assert_eq!(
            counters.cube_decisions, 1,
            "exactly one conjunctive decision should have been counted"
        );
        assert_eq!(
            counters.cube_matrices, 1,
            "below the threshold the elimination runs, so its matrix IS built — \
             the positive control that stops the assertion above from passing \
             merely because nothing is ever counted"
        );
    }
}

#[cfg(test)]
mod memory_limit_tests {
    use super::*;

    use crate::backend::{CheckResult, SolverConfig, UnknownKind};
    use crate::memory_budget::{
        MemoryWatchdog, WATCHDOG_LOCK, clear_watchdog_for_test, set_limit_for_test,
        trip_watchdog_for_test,
    };

    /// `count` real constraints `x_i <= i` over `count` distinct variables — a
    /// trivially satisfiable system whose only interesting property is its SIZE,
    /// so a test about admission is not also a test about the arithmetic.
    fn wide_satisfiable_system(count: usize) -> (TermArena, Vec<TermId>) {
        let mut arena = TermArena::new();
        let mut assertions = Vec::with_capacity(count);
        for i in 0..count {
            let x = arena.real_var(&format!("x{i}")).expect("a real variable");
            let bound = arena.real_const(Rational::integer(i as i128));
            assertions.push(arena.real_le(x, bound).expect("x_i <= i"));
        }
        (arena, assertions)
    }

    /// The projection gate: a multiplier matrix that does not fit the caller's
    /// budget is REFUSED, not allocated.
    ///
    /// The number this pins is the one that mattered: at 200 constraints the
    /// matrix is 1.28 MB, and 1 MiB does not hold it. The same arithmetic at
    /// 28 800 constraints is 26.5 GB, which is what the kernel killed.
    #[test]
    fn a_multiplier_matrix_over_the_budget_is_refused_before_it_is_allocated() {
        if crate::memory_budget::ran_in_watchdog_child() {
            return;
        }
        let _lock = WATCHDOG_LOCK
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        clear_watchdog_for_test();
        let (arena, assertions) = wide_satisfiable_system(200);

        // Sanity FIRST, so a later failure cannot be read as "this query was
        // undecidable anyway": with no budget installed the route decides it.
        let (decided, _) =
            check_with_lra_within_certified(&arena, &assertions, None).expect("no budget");
        assert!(
            matches!(decided, CheckResult::Sat(_)),
            "the control must DECIDE, or the refusal below proves nothing: {decided:?}"
        );

        // A 1 MiB budget with NO sampler: this is a test of the projection,
        // and a real 1 MiB install would trip the watchdog on the first check
        // site (the test binary is hundreds of MiB) so the gate under test
        // would never run. Measured that way round first.
        set_limit_for_test(1024 * 1024);
        let (result, certificate) =
            check_with_lra_within_certified(&arena, &assertions, None).expect("a budgeted check");
        clear_watchdog_for_test();

        assert!(certificate.is_none(), "a refusal carries no certificate");
        let CheckResult::Unknown(reason) = result else {
            panic!("a 1 MiB budget cannot hold a 1.28 MB matrix; got {result:?}");
        };
        assert_eq!(
            reason.kind,
            UnknownKind::MemoryLimit,
            "a memory refusal must not be reported as a timeout or a size guard: {}",
            reason.detail
        );
        assert!(
            reason.detail.contains("200 constraints") && reason.detail.contains("memory_limit_mb"),
            "a refusal must state the numbers a caller can act on: {}",
            reason.detail
        );
    }

    /// The cooperative gate at the FIRST site a query reaches: a watchdog that
    /// was already tripped when `decide_within` started collecting becomes a
    /// reported `unknown` naming the watchdog, not a kernel kill.
    ///
    /// The budget here is deliberately enormous, so the projection gate cannot
    /// fire and only a cooperative site can produce this verdict.
    #[test]
    fn a_tripped_watchdog_stops_the_collection_and_says_so() {
        if crate::memory_budget::ran_in_watchdog_child() {
            return;
        }
        let _lock = WATCHDOG_LOCK
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        clear_watchdog_for_test();
        let (arena, assertions) = wide_satisfiable_system(8);

        // 1 TiB installed, 2 TiB "observed": the projection gate cannot fire.
        trip_watchdog_for_test(1 << 40, 1 << 41);
        let (result, _) =
            check_with_lra_within_certified(&arena, &assertions, None).expect("a tripped check");
        clear_watchdog_for_test();

        let CheckResult::Unknown(reason) = result else {
            panic!("a tripped watchdog must decline, not decide: {result:?}");
        };
        assert_eq!(reason.kind, UnknownKind::MemoryLimit, "{}", reason.detail);
        // The PHASE, not just the mechanism.
        //
        // Asserting only "memory watchdog" made this test pass with the
        // collection guard deleted — the elimination guard downstream rejected
        // in its place, and a mutation run measured exactly that: removing
        // either of the two killed ZERO tests. Two guards, one shared
        // rejection. The phase name is the distinction the producer makes, so
        // it is the distinction the test has to consume.
        assert!(
            reason.detail.contains("at lra constraint collection"),
            "the decline must name the site that observed it, or a later site \
             can stand in for this one: {}",
            reason.detail
        );
    }

    /// The elimination loop's OWN guard, exercised where nothing else can reach
    /// it.
    ///
    /// This test exists because of a measured mutation result, not a hunch:
    /// with only the end-to-end test above, deleting the `watchdog_tripped`
    /// check from `solve`'s per-variable loop killed **zero** tests. The
    /// collection-loop guard, which runs first, was rejecting for it — the
    /// "several guards, one shared rejection" shape that makes a suite look
    /// like it covers more than it does. Calling `solve` directly skips
    /// collection, so this is the only caller that can distinguish the two.
    #[test]
    fn a_tripped_watchdog_stops_the_elimination_loop_itself() {
        if crate::memory_budget::ran_in_watchdog_child() {
            return;
        }
        let _lock = WATCHDOG_LOCK
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        clear_watchdog_for_test();

        // Two already-collected constraints over two variables (`x0 <= 0`,
        // `x1 <= 1`), so the elimination loop runs at least one iteration.
        let constraints: Vec<Constraint> = (0..2usize)
            .map(|i| Constraint {
                expr: LinExpr {
                    coeffs: std::iter::once((i, Rational::integer(1))).collect(),
                    constant: Rational::integer(-(i as i128)),
                },
                strict: false,
                mult: unit_vec(2, i),
                origin: i,
            })
            .collect();

        // Control FIRST: untripped, the same call decides. Without it a guard
        // that refused everything would pass the assertion below.
        assert!(
            matches!(solve(&constraints, 2, None), Feasibility::Sat(_)),
            "the control must decide, or the assertion below proves nothing"
        );

        trip_watchdog_for_test(1 << 40, 1 << 41);
        let outcome = solve(&constraints, 2, None);
        clear_watchdog_for_test();
        assert!(
            matches!(outcome, Feasibility::OutOfMemory),
            "the elimination loop must report a MEMORY decline — not a timeout, \
             and not a verdict it computed while over budget"
        );
    }

    /// The negative control for both gates above: with a budget that COMFORTABLY
    /// holds the matrix, the same query is decided.
    ///
    /// Without this, both tests above pass just as well against a route that
    /// refuses everything the moment a limit is set — which is the failure mode
    /// a memory guard is most likely to have.
    #[test]
    fn a_budget_that_fits_decides_the_query_unchanged() {
        if crate::memory_budget::ran_in_watchdog_child() {
            return;
        }
        let _lock = WATCHDOG_LOCK
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        clear_watchdog_for_test();
        let (arena, assertions) = wide_satisfiable_system(200);

        let config = SolverConfig::default().with_memory_limit_mb(4096);
        let watchdog = MemoryWatchdog::install(&config).expect("Linux installs a watchdog");
        let (result, _) =
            check_with_lra_within_certified(&arena, &assertions, None).expect("a budgeted check");
        drop(watchdog);
        clear_watchdog_for_test();

        assert!(
            matches!(result, CheckResult::Sat(_)),
            "a budget that fits must change nothing: {result:?}"
        );
    }

    /// The quadratic is the finding, so it is pinned as arithmetic rather than
    /// left in prose.
    ///
    /// The kernel's own line for one of the three files was
    /// `anon-rss:26639452kB` — **27 278 798 848 bytes**. This matrix reaches
    /// that size at about 29 200 constraints, which is the order of magnitude
    /// these `QF_LRA` benchmarks carry, and it is the reason the KERNEL and not
    /// the solver ended those runs. The bracket is a range, not a point,
    /// because the file's exact constraint count was never recorded — the
    /// process died before it could report anything.
    #[test]
    fn the_multiplier_matrix_cost_is_quadratic_and_reaches_the_measured_oom() {
        /// The kernel's own line for one of the three files:
        /// `anon-rss:26639452kB`.
        const MEASURED_ANON_RSS_BYTES: u64 = 26_639_452 * 1024;

        assert_eq!(fm_multiplier_bytes(0), 0);
        assert_eq!(fm_multiplier_bytes(1), 32 + 24);
        // Doubling the constraint count quadruples the matrix.
        assert!(fm_multiplier_bytes(2_000) > 3 * fm_multiplier_bytes(1_000));

        assert!(
            fm_multiplier_bytes(29_000) < MEASURED_ANON_RSS_BYTES,
            "the matrix is already at the measured OOM by 29 000 constraints"
        );
        assert!(
            fm_multiplier_bytes(29_400) > MEASURED_ANON_RSS_BYTES,
            "the matrix never reaches the measured OOM, so it is not what the \
             kernel killed"
        );
    }

    /// The simplex retry is priced on the TABLEAU it builds, not on the rows it
    /// is handed — a distinction worth a test because getting it wrong is what
    /// let 11.8 GB through after the multiplier matrix was already gated.
    ///
    /// `Tableau::reset_structure` builds `m` dense rows of `nvars + m` cells,
    /// so the two models differ by a factor of `(nvars + n)/nvars`, which on
    /// the measured file is **17x**: 690 MB projected against 11.0 GiB real.
    #[test]
    fn the_simplex_retry_is_priced_on_its_tableau_and_not_on_its_input_rows() {
        // The measured file: 18 402 constraints over 1 173 variables.
        let rows_only = 18_402u64 * 1_173 * 32;
        let tableau = simplex_tableau_bytes(18_402, 1_173);
        assert!(
            tableau > 16 * rows_only,
            "the tableau model must be far above the input-row model; it is \
             {tableau} against {rows_only}"
        );
        // 360 million cells is 11.0 GiB, which is what the sampler saw.
        let gib = 1024 * 1024 * 1024;
        assert!(
            (10 * gib..12 * gib).contains(&tableau),
            "18 402 x 19 575 cells project to {tableau} bytes; the sampler \
             measured a peak of 11 769 MiB"
        );
        // A square-ish small system is dominated by the slack columns, not the
        // variables — the property the wrong model missed entirely.
        assert_eq!(simplex_tableau_bytes(10, 0), 10 * 10 * 32);
    }

    /// With NO budget installed the gate admits everything, at any size.
    ///
    /// This is the property that keeps the default build byte-identical, and it
    /// is asserted rather than assumed because the first version of this gate
    /// did NOT have it: it skipped the matrix unconditionally above
    /// [`MAX_FM_CONSTRAINTS`], on the belief that `eliminate` would refuse such
    /// a system anyway. `eliminate` refuses on
    /// `out.len() + pos.len() * neg.len()`, so a variable with no negative
    /// coefficient makes the product zero and the step proceeds — a 25 000
    /// constraint system can be decided by Fourier–Motzkin, and that version
    /// would have lost it for a caller who never asked for a memory bound.
    #[test]
    fn no_budget_admits_the_matrix_at_any_size() {
        if crate::memory_budget::ran_in_watchdog_child() {
            return;
        }
        let _lock = WATCHDOG_LOCK
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        clear_watchdog_for_test();
        assert!(fm_admission(MAX_FM_CONSTRAINTS + 1, 10).is_none());
        assert!(fm_admission(10_000_000, 10).is_none());
        assert!(simplex_admission(10_000_000, 10).is_none());

        // ...and with one installed, the same sizes are refused, so the test
        // above is measuring the ABSENCE of a budget rather than a gate that
        // never fires.
        set_limit_for_test(1024 * 1024);
        assert!(fm_admission(MAX_FM_CONSTRAINTS + 1, 10).is_some());
        assert!(simplex_admission(MAX_FM_CONSTRAINTS + 1, 10).is_some());
        clear_watchdog_for_test();
    }

    /// An expired deadline ends the conjunctive decider without a verdict.
    ///
    /// The lazy-SMT and CEGAR loops above call `decide_within` once per
    /// theory-conflict scan, so "the caller polls once per round" leaves a
    /// whole round of decisions running past the budget. Measured 2026-09-12 on
    /// a `QF_UFLRA` run the harness watchdog had to kill,
    /// `dpll_lia::theory_conflicts_for_indices` was on the stack for 1,065 of
    /// 1,082 samples.
    ///
    /// The system below is decided instantly with no deadline (the positive
    /// control), so the give-up here is about the clock and not about the query.
    ///
    /// **This used to be unable to pin WHICH poll fired, and now it is.** Its
    /// own note said so: `decide_within` polls at four boundaries — its entry,
    /// `collect_constraints`, the Farkas multiplier-matrix loop, and
    /// `simplex_fallback`'s row build — and *"deleting the entry poll alone
    /// leaves all 1,705 unit tests green, because collection's own poll then
    /// produces the same `TimedOut`"*. That was a true statement about a variant
    /// that could not tell two gates apart. Since ADR-2060 it can, so the
    /// assertion below names [`GaveUp::DeadlineOnEntry`] and deleting the entry
    /// poll makes this test fail on
    /// `GaveUp::DeadlineCollectingConstraints` — verified by deleting it.
    #[test]
    fn an_expired_deadline_ends_the_conjunctive_decider_without_a_verdict() {
        let _lock = WATCHDOG_LOCK
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        clear_watchdog_for_test();
        let (arena, assertions) = wide_satisfiable_system(8);
        let expired = Instant::now()
            .checked_sub(Duration::from_secs(1))
            .expect("an instant one second ago");
        assert!(
            matches!(
                decide_within(&arena, &assertions, Some(expired)).expect("a decision"),
                Decision::GaveUp(GaveUp::DeadlineOnEntry)
            ),
            "an expired deadline must end the decision AT THE ENTRY POLL, before collection"
        );
        assert!(
            matches!(
                decide_within(&arena, &assertions, None).expect("a decision"),
                Decision::Sat(_)
            ),
            "with no deadline the same system must still be decided sat"
        );
    }
}

#[cfg(test)]
mod fragment_probe_tests {
    use super::*;

    /// The probe agrees with the decision it replaced, on exactly the bit the
    /// caller reads.
    ///
    /// This is the whole justification for [`atom_in_lra_fragment`]: it is
    /// allowed to skip the search only because the search could never change
    /// the `Unsupported`/not-`Unsupported` answer. A literal list of expected
    /// classifications would measure the author's memory, so the expectation is
    /// DERIVED — the full decision runs beside the probe on every case and the
    /// two are compared. If an `Unsupported` is ever raised past collection,
    /// this fails here rather than as a silently admitted atom in production.
    #[test]
    fn the_real_probe_agrees_with_the_decision_it_replaced() {
        let mut arena = TermArena::new();
        let x = arena.real_var("probe_x").expect("real var");
        let y = arena.real_var("probe_y").expect("real var");
        let zero = arena.real_const(Rational::integer(0));
        let two = arena.real_const(Rational::integer(2));
        let scaled = arena.real_mul(two, x).expect("linear scaling");
        let product = arena.real_mul(x, y).expect("nonlinear product");
        let equality = arena.eq(x, y).expect("eq");

        let cases = vec![
            ("linear le", arena.real_le(x, zero).expect("atom")),
            ("linear lt", arena.real_lt(scaled, y).expect("atom")),
            ("equality", equality),
            ("disequality", arena.not(equality).expect("atom")),
            ("nonlinear", arena.real_le(product, zero).expect("atom")),
        ];

        let mut supported = 0;
        let mut refused = 0;
        for (label, atom) in cases {
            let decided = check_with_lra(&arena, &[atom]);
            let probed = atom_in_lra_fragment(&arena, atom);
            let decided_unsupported = matches!(decided, Err(SolverError::Unsupported(_)));
            let probed_unsupported = matches!(probed, Err(SolverError::Unsupported(_)));
            assert_eq!(
                decided_unsupported, probed_unsupported,
                "{label}: the probe and the full decision must classify the \
                 fragment identically (decided={decided:?}, probed={probed:?})"
            );
            if probed_unsupported {
                refused += 1;
            } else {
                supported += 1;
            }
        }
        // Both sides of the distinction are exercised: an all-supported or
        // all-refused case list would let a probe that always says one thing
        // pass.
        assert!(supported > 0, "no atom was admitted; the test is vacuous");
        assert!(refused > 0, "no atom was refused; the test is vacuous");
    }

    /// Same derivation on the integer side.
    #[test]
    fn the_int_probe_agrees_with_the_decision_it_replaced() {
        let mut arena = TermArena::new();
        let x = arena.int_var("probe_i").expect("int var");
        let y = arena.int_var("probe_j").expect("int var");
        let zero = arena.int_const(0);
        let product = arena.int_mul(x, y).expect("nonlinear product");
        let equality = arena.eq(x, y).expect("eq");

        let cases = vec![
            ("linear le", arena.int_le(x, zero).expect("atom")),
            ("linear lt", arena.int_lt(x, y).expect("atom")),
            ("equality", equality),
            ("disequality", arena.not(equality).expect("atom")),
            ("nonlinear", arena.int_le(product, zero).expect("atom")),
        ];

        let mut supported = 0;
        let mut refused = 0;
        for (label, atom) in cases {
            let decided = check_with_lia_opaque_apps(&arena, &[atom]);
            let probed = atom_in_lia_opaque_fragment(&arena, atom);
            let decided_unsupported = matches!(decided, Err(SolverError::Unsupported(_)));
            let probed_unsupported = matches!(probed, Err(SolverError::Unsupported(_)));
            assert_eq!(
                decided_unsupported, probed_unsupported,
                "{label}: the probe and the full decision must classify the \
                 fragment identically (decided={decided:?}, probed={probed:?})"
            );
            if probed_unsupported {
                refused += 1;
            } else {
                supported += 1;
            }
        }
        assert!(supported > 0, "no atom was admitted; the test is vacuous");
        assert!(refused > 0, "no atom was refused; the test is vacuous");
    }
}

/// ADR-2060: every give-up reason is tied to the producer that makes it.
///
/// # What this module exists to stop happening again
///
/// `Decision::TimedOut` was a unit variant rendered as one fixed sentence about
/// the Fourier–Motzkin elimination, and **nothing in the workspace asserted
/// anything about that sentence** — a `grep` over `crates/` and `tests/`
/// returned only the definition, and the compiler found exactly ONE test
/// referencing the variant at all, which asserted only *that* the decision gave
/// up. So it was free to be wrong, and ADR-2045 measured that it was: 34 of 34
/// `QF_LRA` rows wearing it had `cube_matrices=0`.
///
/// The checks below are deliberately different in kind, because a suite where
/// every guard rejects through one shared check is a suite with one guard:
///
/// 1. [`every_declared_give_up_variant_is_listed`] derives its population from
///    **this file's own source text**, not from a literal in the test. Adding a
///    variant without listing it fails here; and `name()` is an exhaustive
///    `match`, so adding one without naming it does not compile at all.
/// 2. [`each_producer_reports_its_own_reason`] drives the producers and asserts
///    the value each one yields, and checks the set it drove against the set
///    the source declares minus an explicit, reasoned undrivable list.
/// 3. [`no_detail_blames_an_engine_that_did_not_run`] is the regression itself:
///    a gate that is not the elimination must not render as the elimination,
///    and a cause that is not a budget must say so.
#[cfg(test)]
mod give_up_reason_tests {
    use super::*;

    use crate::memory_budget::{WATCHDOG_LOCK, clear_watchdog_for_test, trip_watchdog_for_test};
    use std::collections::BTreeSet;

    impl GaveUp {
        /// A stable, matchable key for one gate. Exhaustive, so a new variant
        /// does not compile until it is named here.
        fn name(self) -> &'static str {
            match self {
                Self::DeadlineOnEntry => "DeadlineOnEntry",
                Self::DeadlineCollectingConstraints => "DeadlineCollectingConstraints",
                Self::DeadlineBuildingFarkasMatrix => "DeadlineBuildingFarkasMatrix",
                Self::SimplexThenEliminationDeclined { .. } => "SimplexThenEliminationDeclined",
                Self::EliminationThenSimplexDeclined { .. } => "EliminationThenSimplexDeclined",
            }
        }
    }

    impl FmDecline {
        fn name(self) -> &'static str {
            match self {
                Self::DeadlineBetweenVariables => "DeadlineBetweenVariables",
                Self::DeadlineInCrossProduct => "DeadlineInCrossProduct",
                Self::SizeGuard => "SizeGuard",
                Self::OverflowEliminating => "OverflowEliminating",
                Self::OverflowBackSubstituting => "OverflowBackSubstituting",
            }
        }
    }

    impl SimplexDecline {
        fn name(self) -> &'static str {
            match self {
                Self::DeadlineBuildingRows => "DeadlineBuildingRows",
                Self::OverflowBuildingRows => "OverflowBuildingRows",
                Self::ModelDidNotReplay => "ModelDidNotReplay",
                Self::CertificateFailedSelfCheck => "CertificateFailedSelfCheck",
                Self::InfeasibleWithoutCertificate => "InfeasibleWithoutCertificate",
                Self::EngineDeclined => "EngineDeclined",
                Self::OpaqueAbstractionSatisfiable => "OpaqueAbstractionSatisfiable",
            }
        }
    }

    const ANY_FM: FmDecline = FmDecline::SizeGuard;
    const ANY_SIMPLEX: SimplexDecline = SimplexDecline::EngineDeclined;

    fn listed_give_ups() -> Vec<GaveUp> {
        vec![
            GaveUp::DeadlineOnEntry,
            GaveUp::DeadlineCollectingConstraints,
            GaveUp::DeadlineBuildingFarkasMatrix,
            GaveUp::SimplexThenEliminationDeclined {
                simplex: ANY_SIMPLEX,
                fm: ANY_FM,
            },
            GaveUp::EliminationThenSimplexDeclined {
                fm: ANY_FM,
                simplex: ANY_SIMPLEX,
            },
        ]
    }

    fn listed_fm_declines() -> Vec<FmDecline> {
        vec![
            FmDecline::DeadlineBetweenVariables,
            FmDecline::DeadlineInCrossProduct,
            FmDecline::SizeGuard,
            FmDecline::OverflowEliminating,
            FmDecline::OverflowBackSubstituting,
        ]
    }

    fn listed_simplex_declines() -> Vec<SimplexDecline> {
        vec![
            SimplexDecline::DeadlineBuildingRows,
            SimplexDecline::OverflowBuildingRows,
            SimplexDecline::ModelDidNotReplay,
            SimplexDecline::CertificateFailedSelfCheck,
            SimplexDecline::InfeasibleWithoutCertificate,
            SimplexDecline::EngineDeclined,
            SimplexDecline::OpaqueAbstractionSatisfiable,
        ]
    }

    /// The variant names an `enum` DECLARES, read out of this file's own source.
    ///
    /// The authority for "which reasons exist" is the enum declaration, and the
    /// only way for a test to consult it rather than the author's memory is to
    /// read it. Brace-depth tracking is what keeps a struct variant's FIELDS
    /// (`simplex: SimplexDecline,`) from being counted as variants of their own.
    fn declared_variants(enum_name: &str) -> Vec<String> {
        let src = include_str!("lra.rs");
        let head = format!("\nenum {enum_name} {{\n");
        let start = src
            .find(&head)
            .unwrap_or_else(|| panic!("`enum {enum_name}` is declared in lra.rs"))
            + head.len();
        let body = &src[start..];
        let end = body
            .find("\n}\n")
            .expect("the enum declaration has a closing brace at column 0");
        let mut depth = 0usize;
        let mut names = Vec::new();
        for line in body[..end].lines() {
            let trimmed = line.trim();
            if depth == 0
                && !trimmed.is_empty()
                && !trimmed.starts_with("//")
                && !trimmed.starts_with('#')
            {
                let name: String = trimmed
                    .chars()
                    .take_while(|c| c.is_alphanumeric() || *c == '_')
                    .collect();
                assert!(!name.is_empty(), "unparsed variant line: {trimmed:?}");
                names.push(name);
            }
            depth = depth + line.matches('{').count() - line.matches('}').count();
        }
        names
    }

    /// The population every reason test runs against comes from the source, and
    /// the source says the same thing the lists above do.
    ///
    /// **Controls.** The positive control is that the parse is non-empty and
    /// contains a name known to exist; the negative control is that asking for
    /// an enum that is not declared here panics rather than returning an empty
    /// list, because an empty list from a parser that never found its subject is
    /// indistinguishable from a strong negative.
    #[test]
    fn every_declared_give_up_variant_is_listed() {
        let gave_up = declared_variants("GaveUp");
        assert!(
            gave_up.contains(&"DeadlineOnEntry".to_owned()),
            "positive control: the source parse found {gave_up:?}"
        );
        let missing = std::panic::catch_unwind(|| declared_variants("NoSuchDeclineEnum"));
        assert!(
            missing.is_err(),
            "negative control: a parse that never found its subject must panic, not return \
             an empty list"
        );

        for (enum_name, listed) in [
            (
                "GaveUp",
                listed_give_ups()
                    .iter()
                    .map(|g| g.name())
                    .collect::<Vec<_>>(),
            ),
            (
                "FmDecline",
                listed_fm_declines()
                    .iter()
                    .map(|f| f.name())
                    .collect::<Vec<_>>(),
            ),
            (
                "SimplexDecline",
                listed_simplex_declines()
                    .iter()
                    .map(|s| s.name())
                    .collect::<Vec<_>>(),
            ),
        ] {
            let declared = declared_variants(enum_name);
            assert!(
                !declared.is_empty(),
                "{enum_name}: the source parse found no variants at all"
            );
            assert_eq!(
                declared, listed,
                "{enum_name}: the variants DECLARED in lra.rs and the ones this module \
                 exercises have drifted apart"
            );
        }
    }

    /// Every reason renders a detail of its own, and no detail blames an engine
    /// that did not run.
    ///
    /// This is the defect, stated as an assertion. The string it replaces said
    /// "Fourier–Motzkin elimination exceeded the wall-clock / size budget" for
    /// all six producers, of which four never entered the elimination, one never
    /// entered either engine, and one was an `i128` overflow.
    #[test]
    fn no_detail_blames_an_engine_that_did_not_run() {
        let mut seen: Vec<String> = Vec::new();
        for gave_up in listed_give_ups() {
            let detail = gave_up.detail();
            assert!(
                detail.starts_with("lra: "),
                "{}: every detail keeps the module prefix a census greps on: {detail:?}",
                gave_up.name()
            );
            // A `\`-continued string literal that `rustfmt` rejoins keeps the
            // continuation's INDENTATION inside the literal. It happened on
            // this very change and no substring assertion noticed, because a
            // run of spaces breaks nothing a `contains` looks for -- it only
            // corrupts the sentence a human and a census both read.
            assert!(
                !detail.contains("  ") && !detail.contains('\n') && !detail.contains('\t'),
                "{}: a detail must be one clean line: {detail:?}",
                gave_up.name()
            );
            assert!(
                !seen.contains(&detail),
                "{}: two gates render the SAME sentence, which is the whole defect: {detail:?}",
                gave_up.name()
            );
            seen.push(detail);
        }

        // Neither engine has run at these two gates, so neither may be blamed.
        for gave_up in [
            GaveUp::DeadlineOnEntry,
            GaveUp::DeadlineCollectingConstraints,
        ] {
            let detail = gave_up.detail();
            assert!(
                !detail.contains("Fourier") && !detail.contains("simplex"),
                "{}: no engine had run, so the detail must not name one: {detail:?}",
                gave_up.name()
            );
        }
        // The multiplier matrix IS Fourier–Motzkin's, so naming it is right —
        // but the elimination had not started, and the old string said it had.
        let matrix = GaveUp::DeadlineBuildingFarkasMatrix.detail();
        assert!(
            matrix.contains("Fourier") && matrix.contains("never started"),
            "the matrix is the elimination's, but the elimination had not run: {matrix:?}"
        );

        // A cause that is not a budget must say so, because the `unknown` it
        // produces carries `UnknownKind::ResourceLimit` and a reader who stops
        // at the kind would draw exactly the wrong conclusion.
        for fm in listed_fm_declines() {
            assert!(
                !fm.describe().contains("  "),
                "FmDecline::{}: {:?}",
                fm.name(),
                fm.describe()
            );
            assert_eq!(
                fm.name().starts_with("Overflow"),
                fm.describe().contains("not a budget"),
                "FmDecline::{}: an overflow must disclaim the budget and a budget must not: {:?}",
                fm.name(),
                fm.describe()
            );
        }
        for simplex in listed_simplex_declines() {
            assert!(
                !simplex.describe().contains("  "),
                "SimplexDecline::{}: {:?}",
                simplex.name(),
                simplex.describe()
            );
            let is_a_budget = matches!(
                simplex,
                SimplexDecline::DeadlineBuildingRows | SimplexDecline::EngineDeclined
            );
            assert_ne!(
                is_a_budget,
                simplex.describe().contains("not a budget"),
                "SimplexDecline::{}: {:?}",
                simplex.name(),
                simplex.describe()
            );
        }

        // Both engines ran, so both are named, with both causes. The old string
        // named one engine for every case and it was usually the wrong one.
        let both = GaveUp::EliminationThenSimplexDeclined {
            fm: FmDecline::SizeGuard,
            simplex: SimplexDecline::ModelDidNotReplay,
        }
        .detail();
        assert!(
            both.contains("Fourier") && both.contains("simplex"),
            "when both engines declined, both must appear: {both:?}"
        );
        assert!(
            both.contains("MAX_FM_CONSTRAINTS") && both.contains("did not replay"),
            "and so must BOTH causes: {both:?}"
        );
    }

    // ---- driving the producers -----------------------------------------

    /// An instant one second in the past. Returned bare rather than as
    /// `Option<Instant>` so the `Some` is visible at the call site: a deadline
    /// argument of `None` means "no bound at all" and is the CONTROL in most of
    /// the cases below, so the two must not look alike here.
    fn expired() -> Instant {
        Instant::now()
            .checked_sub(Duration::from_secs(1))
            .expect("an instant one second ago")
    }

    /// One row `coeff·x0 + constant {<,≤} 0`, with no multiplier vector (the
    /// decline paths below never read one).
    fn row(coeff: i128, constant: i128) -> Constraint {
        let mut coeffs = BTreeMap::new();
        coeffs.insert(0usize, Rational::integer(coeff));
        Constraint {
            expr: LinExpr {
                coeffs,
                constant: Rational::integer(constant),
            },
            strict: false,
            mult: Vec::new(),
            origin: 0,
        }
    }

    /// `pos` upper bounds and `neg` lower bounds on `x0`; the cross product is
    /// `pos · neg`, which is what [`MAX_FM_CONSTRAINTS`] bounds.
    fn crossing_system(pos: usize, neg: usize) -> Vec<Constraint> {
        let mut system = Vec::with_capacity(pos + neg);
        for i in 0..pos {
            system.push(row(1, -(i as i128) - 1));
        }
        for i in 0..neg {
            system.push(row(-1, -(i as i128) - 1));
        }
        system
    }

    /// `x <= 5`, collected, so the tests below hold a real [`Collector`] rather
    /// than a hand-built one whose invariants nobody checks.
    fn collected_x_le_5() -> (TermArena, Vec<TermId>, Collector) {
        let mut arena = TermArena::new();
        let x = arena.real_var("give_up_x").expect("a real variable");
        let five = arena.real_const(Rational::integer(5));
        let assertion = arena.real_le(x, five).expect("x <= 5");
        let assertions = vec![assertion];
        let ctx = collect_constraints(&arena, &assertions, None)
            .expect("collection succeeds")
            .expect("nothing declines with no deadline and no watchdog");
        (arena, assertions, ctx)
    }

    /// The producers no test below drives, each with the reason it cannot be
    /// driven. **Named rather than omitted**: a coverage set that silently
    /// covers fewer producers is exactly the shape this whole change exists to
    /// remove.
    ///
    /// - `SimplexDecline::CertificateFailedSelfCheck` — reachable only when the
    ///   simplex reports `Infeasible` with multipliers that then fail
    ///   `FarkasCertificate::verify`, i.e. only from a procedure bug in one of
    ///   the two. Constructing it means constructing the bug.
    /// - `SimplexDecline::InfeasibleWithoutCertificate` — needs
    ///   `SimplexOutcome::Infeasible` with an EMPTY multiplier vector, which
    ///   `narrow` produces only for a strict-delta refutation the engine cannot
    ///   express in rationals. No input is known to produce one.
    const UNDRIVABLE_SIMPLEX_DECLINES: &[&str] =
        &["CertificateFailedSelfCheck", "InfeasibleWithoutCertificate"];

    /// Reasons whose producer needs the clock to expire INSIDE one phase rather
    /// than before it, so the test calibrates the machine and sets the deadline
    /// as a ratio of a measured run. They are driven, and asserted — but a
    /// miss is reported as a miss instead of failing the suite, because a
    /// scheduler stall is not a defect in the code under test.
    ///
    /// Everything NOT listed here is asserted unconditionally.
    const CALIBRATED_FM_DECLINES: &[&str] = &["DeadlineInCrossProduct"];
    const CALIBRATED_GIVE_UPS: &[&str] = &[
        "DeadlineCollectingConstraints",
        "DeadlineBuildingFarkasMatrix",
    ];

    /// Each producer, driven, reports its own reason — and the set driven is
    /// checked against the set the SOURCE declares.
    ///
    /// Every case carries a control that must move: the same construction
    /// without the condition under test decides, so a case cannot pass by the
    /// engine failing for an unrelated reason.
    #[test]
    #[allow(clippy::too_many_lines)]
    fn each_producer_reports_its_own_reason() {
        if crate::memory_budget::ran_in_watchdog_child() {
            return;
        }
        let _lock = WATCHDOG_LOCK
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        clear_watchdog_for_test();

        let mut fm_seen: BTreeSet<&'static str> = BTreeSet::new();
        let mut simplex_seen: BTreeSet<&'static str> = BTreeSet::new();
        let mut gave_up_seen: BTreeSet<&'static str> = BTreeSet::new();

        // --- `eliminate`: four bails that used to be one bare `None` --------
        let big = crossing_system(150, 150); // 22 500 > MAX_FM_CONSTRAINTS
        assert_eq!(
            eliminate(&big, 0, None).err(),
            Some(ElimBail::SizeGuard),
            "the deterministic size guard is not a clock"
        );
        let small = crossing_system(3, 3); // the control: 9 rows, well under
        assert!(
            eliminate(&small, 0, None).is_ok(),
            "control: the same shape under the guard must eliminate"
        );

        let overflowing = vec![row(1, -1), row(i128::MIN, -1)];
        assert_eq!(
            eliminate(&overflowing, 0, None).err(),
            Some(ElimBail::Overflow),
            "an i128 overflow is not a clock either"
        );
        assert!(
            eliminate(&[row(1, -1), row(-1, -1)], 0, None).is_ok(),
            "control: the same shape with a representable coefficient eliminates"
        );

        assert_eq!(
            eliminate(&small, 0, Some(expired())).err(),
            Some(ElimBail::Deadline),
            "and the clock is still the clock"
        );

        trip_watchdog_for_test(1, 2);
        assert_eq!(
            eliminate(&small, 0, None).err(),
            Some(ElimBail::MemoryWatchdog),
            "a tripped watchdog reports itself instead of being recovered by the caller"
        );
        clear_watchdog_for_test();

        // --- `solve`: the elimination's four reported reasons ---------------
        for (system, nvars, deadline, expected) in [
            (
                crossing_system(3, 3),
                1,
                Some(expired()),
                FmDecline::DeadlineBetweenVariables,
            ),
            (crossing_system(150, 150), 1, None, FmDecline::SizeGuard),
            (
                vec![row(1, -1), row(i128::MIN, -1)],
                1,
                None,
                FmDecline::OverflowEliminating,
            ),
            // The projection is FEASIBLE here and the overflow is in the back
            // substitution, so the query is satisfiable and we merely cannot
            // name the point — the case the old label described as an exhausted
            // budget.
            (
                vec![row(1, i128::MIN)],
                1,
                None,
                FmDecline::OverflowBackSubstituting,
            ),
        ] {
            let outcome = solve(&system, nvars, deadline);
            let Feasibility::Declined(fm) = outcome else {
                panic!("expected FmDecline::{}", expected.name());
            };
            assert_eq!(fm, expected, "solve reported FmDecline::{}", fm.name());
            fm_seen.insert(fm.name());
        }
        // Control: a system with none of those properties is decided.
        assert!(
            matches!(solve(&crossing_system(3, 3), 1, None), Feasibility::Sat(_)),
            "control: an ordinary small system is still decided"
        );

        // `DeadlineInCrossProduct` is `solve`'s mapping of `ElimBail::Deadline`,
        // and reaching it needs the clock to expire AFTER `solve`'s own
        // per-variable poll and INSIDE one variable's cross product. The budget
        // is calibrated from the machine rather than assumed: the uninterrupted
        // elimination is timed first and the deadline set to a quarter of it,
        // so the margin is a ratio on this host and not a constant.
        let crossing = crossing_system(100, 100);
        let started = Instant::now();
        assert!(
            eliminate(&crossing, 0, None).is_ok(),
            "control: the calibration run itself must eliminate"
        );
        let uninterrupted = started.elapsed();
        let deadline = Some(Instant::now() + uninterrupted / 4);
        match solve(&crossing, 1, deadline) {
            Feasibility::Declined(fm @ FmDecline::DeadlineInCrossProduct) => {
                fm_seen.insert(fm.name());
            }
            other => {
                // Not a failure: on a machine where the calibration run is
                // shorter than the scheduler's own granularity the poll at the
                // top of `solve` wins instead. Report it rather than assert a
                // timing race.
                let named = match other {
                    Feasibility::Declined(fm) => fm.name(),
                    _ => "a verdict",
                };
                println!(
                    "NOT DRIVEN: FmDecline::DeadlineInCrossProduct (calibration \
                     {uninterrupted:?} reached {named} instead); the `ElimBail::Deadline` \
                     half is pinned above"
                );
            }
        }

        // --- `simplex_fallback`: six declines that used to be one `Ok(None)` --
        let (arena, assertions, ctx) = collected_x_le_5();
        assert_eq!(
            simplex_fallback(&arena, &assertions, &ctx, Some(expired()))
                .expect("no backend error")
                .err(),
            Some(SimplexDecline::DeadlineBuildingRows)
        );
        assert!(
            matches!(
                simplex_fallback(&arena, &assertions, &ctx, None).expect("no backend error"),
                Ok(Decision::Sat(_))
            ),
            "control: with no deadline the same system is decided sat"
        );
        simplex_seen.insert("DeadlineBuildingRows");

        let mut poisoned = collected_x_le_5().2;
        poisoned.constraints[0].expr.constant = Rational::integer(i128::MIN);
        assert_eq!(
            simplex_fallback(&arena, &assertions, &poisoned, None)
                .expect("no backend error")
                .err(),
            Some(SimplexDecline::OverflowBuildingRows)
        );
        simplex_seen.insert("OverflowBuildingRows");

        // A satisfiable system whose model cannot replay, because the assertion
        // it is replayed against is `false`. This decline is a standing signal
        // about the trust anchor for every `sat` on this route, and before
        // ADR-2060 it was rendered as a Fourier–Motzkin timeout.
        let mut false_arena = TermArena::new();
        let never = false_arena.bool_const(false);
        assert_eq!(
            simplex_fallback(&false_arena, &[never], &ctx, None)
                .expect("no backend error")
                .err(),
            Some(SimplexDecline::ModelDidNotReplay)
        );
        simplex_seen.insert("ModelDidNotReplay");

        // Zero rows: the row loop never runs, so the expired deadline reaches
        // `simplex::feasible_within`, whose pivot loop polls on entry.
        let empty = Collector::default();
        assert_eq!(
            simplex_fallback(&arena, &[], &empty, Some(expired()))
                .expect("no backend error")
                .err(),
            Some(SimplexDecline::EngineDeclined)
        );
        assert!(
            matches!(
                simplex_fallback(&arena, &[], &empty, None).expect("no backend error"),
                Ok(Decision::Sat(_))
            ),
            "control: the empty system with no deadline is decided sat"
        );
        simplex_seen.insert("EngineDeclined");

        // --- the two two-engine gates ---------------------------------------
        let mut stages = CubeStages {
            simplex: Some(Duration::ZERO),
            ..CubeStages::default()
        };
        let decision = simplex_after_elimination(
            &arena,
            &assertions,
            &ctx,
            1,
            1,
            false,
            &mut stages,
            Some(SimplexDecline::ModelDidNotReplay),
            FmDecline::SizeGuard,
            None,
        )
        .expect("no backend error");
        assert_eq!(
            decision_gave_up(&decision),
            Some(GaveUp::SimplexThenEliminationDeclined {
                simplex: SimplexDecline::ModelDidNotReplay,
                fm: FmDecline::SizeGuard,
            }),
            "a simplex that already declined is not re-run, and BOTH causes are reported"
        );
        gave_up_seen.insert("SimplexThenEliminationDeclined");

        let mut stages = CubeStages::default();
        let decision = simplex_after_elimination(
            &arena,
            &assertions,
            &ctx,
            1,
            1,
            false,
            &mut stages,
            None,
            FmDecline::OverflowEliminating,
            Some(expired()),
        )
        .expect("no backend error");
        assert_eq!(
            decision_gave_up(&decision),
            Some(GaveUp::EliminationThenSimplexDeclined {
                fm: FmDecline::OverflowEliminating,
                simplex: SimplexDecline::DeadlineBuildingRows,
            }),
            "the elimination's overflow and the simplex's clock are DIFFERENT facts"
        );
        gave_up_seen.insert("EliminationThenSimplexDeclined");

        // --- ADR-2065's opaque-real abstraction: the seventh cause ----------
        //
        // Driven here rather than exempted, because it is trivially drivable and
        // an exemption for a reachable variant is exactly the quiet hole this
        // test closes. The system is 300 constraints over 300 DISTINCT opaque
        // applications `f(x_i) <= i` — feasible, and feasible only as a
        // relaxation.
        {
            let mut arena = TermArena::new();
            let f = arena
                .declare_fun("opaque_seventh_f", &[Sort::Real], Sort::Real)
                .expect("declare f");
            let mut opaque = Vec::new();
            let mut plain = Vec::new();
            for i in 0..300_i128 {
                let x = arena
                    .real_var(&format!("opaque_seventh_x{i}"))
                    .expect("a real variable");
                let fx = arena.apply(f, &[x]).expect("f(x_i)");
                let bound = arena.real_const(Rational::integer(i));
                opaque.push(arena.real_le(fx, bound).expect("f(x_i) <= i"));
                plain.push(arena.real_le(x, bound).expect("x_i <= i"));
            }

            let ctx =
                collect_constraints_with_options(&arena, &opaque, None, OpaqueReals::Abstract)
                    .expect("no backend error")
                    .expect("the abstraction admits it");
            assert!(ctx.has_opaque_vars(), "the fixture must actually abstract");
            assert_eq!(
                simplex_fallback(&arena, &opaque, &ctx, None)
                    .expect("no backend error")
                    .err(),
                Some(SimplexDecline::OpaqueAbstractionSatisfiable),
                "a feasible point over an abstracted system is a relaxation's solution, \
                 and the decline must say so rather than pass for a budget"
            );
            simplex_seen.insert("OpaqueAbstractionSatisfiable");

            // The control that must MOVE: the same 300 constraints over plain
            // real symbols instead of opaque applications are decided `sat`, so
            // the decline above is about the abstraction and not about the size.
            let plain_ctx = collect_constraints(&arena, &plain, None)
                .expect("no backend error")
                .expect("plain reals collect");
            assert!(
                !plain_ctx.has_opaque_vars(),
                "control: the plain system must carry no opaque column"
            );
            assert!(
                matches!(
                    simplex_fallback(&arena, &plain, &plain_ctx, None).expect("no backend error"),
                    Ok(Decision::Sat(_))
                ),
                "control: the same shape without the opaque application is decided"
            );
        }

        // --- `decide_within`'s own gates ------------------------------------
        let (wide_arena, wide) = wide_system(1_500);
        assert_eq!(
            decide_within(&wide_arena, &wide, Some(expired()))
                .ok()
                .as_ref()
                .and_then(decision_gave_up),
            Some(GaveUp::DeadlineOnEntry),
            "an expired deadline stops at the entry poll, before collection"
        );
        gave_up_seen.insert("DeadlineOnEntry");

        // Collection is timed on THIS machine and the deadline set inside it,
        // so the margin is a ratio rather than a constant.
        let started = Instant::now();
        assert!(
            collect_constraints(&wide_arena, &wide, None)
                .expect("no backend error")
                .is_ok(),
            "control: the calibration collection itself succeeds"
        );
        let collect_took = started.elapsed();
        assert_eq!(
            collect_constraints(&wide_arena, &wide, Some(expired()))
                .expect("no backend error")
                .err(),
            Some(CollectDecline::Deadline),
            "collection reports the clock itself instead of leaving the caller to re-read it"
        );
        match decide_within(&wide_arena, &wide, Some(Instant::now() + collect_took / 3))
            .ok()
            .as_ref()
            .and_then(decision_gave_up)
        {
            Some(GaveUp::DeadlineCollectingConstraints) => {
                gave_up_seen.insert("DeadlineCollectingConstraints");
            }
            other => println!(
                "NOT DRIVEN: GaveUp::DeadlineCollectingConstraints (collection took \
                 {collect_took:?}, got {other:?}); the `CollectDecline::Deadline` half is \
                 pinned above"
            ),
        }

        // The multiplier-matrix gate, with the deadline set PAST collection
        // instead of inside it. 1 500 rows is at or above
        // `lra_route::SIMPLEX_FIRST_AT_CONSTRAINTS`, so the simplex runs first,
        // its `O(n²)` dense row build overruns a deadline that `O(n)` collection
        // cleared, and the elimination's `O(n²)` multiplier loop is then the
        // next thing polled. The margin is structural (one phase is quadratic in
        // what the other is linear in), not a constant.
        match decide_within(&wide_arena, &wide, Some(Instant::now() + collect_took * 3))
            .ok()
            .as_ref()
            .and_then(decision_gave_up)
        {
            Some(GaveUp::DeadlineBuildingFarkasMatrix) => {
                gave_up_seen.insert("DeadlineBuildingFarkasMatrix");
            }
            other => println!(
                "NOT DRIVEN: GaveUp::DeadlineBuildingFarkasMatrix (collection took \
                 {collect_took:?}, got {other:?})"
            ),
        }

        // Coverage, against the SOURCE and not against a literal. Each
        // exemption list is itself checked against the source, so a list that
        // names a variant which no longer exists fails rather than silently
        // excusing nothing.
        for (kind, seen, exempt) in [
            ("FmDecline", &fm_seen, CALIBRATED_FM_DECLINES),
            ("SimplexDecline", &simplex_seen, UNDRIVABLE_SIMPLEX_DECLINES),
            ("GaveUp", &gave_up_seen, CALIBRATED_GIVE_UPS),
        ] {
            let declared: BTreeSet<String> = declared_variants(kind).into_iter().collect();
            let exempt_set: BTreeSet<&str> = exempt.iter().copied().collect();
            assert!(
                exempt_set.iter().all(|n| declared.contains(*n)),
                "{kind}: an exemption names a variant the source no longer declares: \
                 {exempt_set:?} vs {declared:?}"
            );
            let required: BTreeSet<&str> = declared
                .iter()
                .map(String::as_str)
                .filter(|n| !exempt_set.contains(n))
                .collect();
            let missing: Vec<&&str> = required.iter().filter(|n| !seen.contains(**n)).collect();
            assert!(
                missing.is_empty(),
                "{kind}: the source declares reasons no producer in this test drives: \
                 {missing:?}. Add a case, or add it to the exemption list WITH A REASON."
            );
            for name in &exempt_set {
                if !seen.contains(name) {
                    println!("NOT DRIVEN (exempt): {kind}::{name}");
                }
            }
        }
    }

    /// `GaveUp` if the decision gave up at a resource gate.
    fn decision_gave_up(decision: &Decision) -> Option<GaveUp> {
        match decision {
            Decision::GaveUp(g) => Some(*g),
            _ => None,
        }
    }

    /// `count` real constraints `x_i <= i` over `count` distinct variables.
    fn wide_system(count: usize) -> (TermArena, Vec<TermId>) {
        let mut arena = TermArena::new();
        let mut assertions = Vec::with_capacity(count);
        for i in 0..count {
            let x = arena
                .real_var(&format!("give_up_wide_x{i}"))
                .expect("a real variable");
            let bound = arena.real_const(Rational::integer(i as i128));
            assertions.push(arena.real_le(x, bound).expect("x_i <= i"));
        }
        (arena, assertions)
    }

    /// An `i128` overflow while linearizing is reported as an INCOMPLETENESS,
    /// not as a clock.
    ///
    /// This is the producer ADR-2045 singled out: `lra.rs`'s `ctx.overflow`
    /// branch returned `Decision::TimedOut` at a line where NEITHER engine has
    /// run, and it rendered as "Fourier–Motzkin elimination exceeded the
    /// wall-clock / size budget". The control below is the same query with a
    /// representable coefficient, which is decided.
    #[test]
    fn an_overflow_while_linearizing_is_an_incompleteness_and_not_a_timeout() {
        let _lock = WATCHDOG_LOCK
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        clear_watchdog_for_test();

        let build = |scale: i128| {
            let mut arena = TermArena::new();
            let x = arena.real_var("overflow_x").expect("a real variable");
            let doubled = arena.real_add(x, x).expect("x + x");
            let factor = arena.real_const(Rational::integer(scale));
            let scaled = arena.real_mul(factor, doubled).expect("scale * (x + x)");
            let zero = arena.real_const(Rational::zero());
            let assertion = arena.real_le(scaled, zero).expect("<= 0");
            (arena, vec![assertion])
        };

        let (arena, assertions) = build(i128::MAX);
        let decision = decide_within(&arena, &assertions, None).expect("a decision");
        let Decision::Incomplete(detail) = &decision else {
            panic!("an i128 overflow must not be a resource gate");
        };
        assert!(
            detail.contains("i128 overflow") && detail.contains("not a clock"),
            "the detail must say what it is and what it is not: {detail:?}"
        );
        assert!(
            !detail.contains("Fourier") && !detail.contains("simplex"),
            "neither engine has run at this line: {detail:?}"
        );

        // The public surface carries the corrected kind, which is the half a
        // machine reads.
        let result = check_with_lra_within(&arena, &assertions, None).expect("a result");
        let CheckResult::Unknown(reason) = &result else {
            panic!("an overflowed collection cannot be a verdict: {result:?}");
        };
        assert_eq!(reason.kind, UnknownKind::Incomplete);

        let (control_arena, control) = build(2);
        assert!(
            matches!(
                decide_within(&control_arena, &control, None).expect("a decision"),
                Decision::Sat(_)
            ),
            "control: the same query with a representable coefficient is decided"
        );
    }
}

#[cfg(test)]
mod opaque_real_guard_tests {
    use super::*;

    use axeyum_ir::Sort;

    /// Names a [`Decision`] variant for an assertion message. `Decision` is not
    /// `Debug` (it carries a `Model`), and a failure that says only "not Sat"
    /// cannot tell a decline apart from a refusal.
    fn name(decision: &Decision) -> &'static str {
        match decision {
            Decision::Sat(_) => "Sat",
            Decision::UnsatFarkas { .. } => "UnsatFarkas",
            Decision::UnsatTrivial(_) => "UnsatTrivial",
            Decision::GaveUp(_) => "GaveUp",
            Decision::Incomplete(_) => "Incomplete",
            Decision::OutOfMemory(_) => "OutOfMemory",
        }
    }

    /// A satisfiable system carrying ONE opaque real column, small enough that
    /// Fourier-Motzkin decides it: `f(x) >= 0`.
    fn tiny_satisfiable_with_opaque() -> (TermArena, Vec<TermId>) {
        let mut arena = TermArena::new();
        let x = arena.real_var("x").expect("x");
        let f = arena
            .declare_fun("f", &[Sort::Real], Sort::Real)
            .expect("declare f");
        let fx = arena.apply(f, &[x]).expect("f(x)");
        let zero = arena.real_const(Rational::zero());
        let atom = arena.real_ge(fx, zero).expect("f(x) >= 0");
        (arena, vec![atom])
    }

    /// The same, but WIDE enough that the route sends it to the exact-rational
    /// simplex before Fourier-Motzkin ever runs
    /// ([`crate::lra_route::SIMPLEX_FIRST_AT_CONSTRAINTS`] is 256), so the
    /// `sat` exit exercised is `simplex_fallback`'s and not `replayed_sat`'s.
    fn wide_satisfiable_with_opaque() -> (TermArena, Vec<TermId>) {
        let mut arena = TermArena::new();
        let f = arena
            .declare_fun("f", &[Sort::Real], Sort::Real)
            .expect("declare f");
        let mut assertions = Vec::new();
        for i in 0..300_i128 {
            let x = arena.real_var(&format!("x{i}")).expect("a real variable");
            let fx = arena.apply(f, &[x]).expect("f(x_i)");
            let bound = arena.real_const(Rational::integer(i));
            assertions.push(arena.real_le(fx, bound).expect("f(x_i) <= i"));
        }
        (arena, assertions)
    }

    /// GUARD G1 -- `replayed_sat`. Deleting it makes this test, and only this
    /// test, die.
    ///
    /// Observable only from INSIDE the module: the public entry
    /// ([`check_with_lra_opaque_apps_within`]) returns a type with no `Sat`
    /// variant, so from outside the crate a deleted G1 is invisible. That is
    /// the type doing its job and is exactly why this test reaches past it --
    /// a guard nothing can observe is a guard nobody will keep.
    #[test]
    fn g1_fourier_motzkin_sat_over_an_abstraction_is_incomplete_not_sat() {
        let (arena, assertions) = tiny_satisfiable_with_opaque();
        // Control FIRST: without the abstraction this query is not even in the
        // fragment, so a later `Incomplete` cannot be read as "nothing ran".
        let refused = decide_within_with_options(&arena, &assertions, None, OpaqueReals::Refuse);
        assert!(
            matches!(refused, Err(SolverError::Unsupported(_))),
            "unabstracted, `f(x) >= 0` is outside the linear-real fragment; got {}",
            refused.as_ref().map_or("an error", |d| name(d))
        );

        let decided = decide_within_with_options(&arena, &assertions, None, OpaqueReals::Abstract)
            .expect("the abstraction admits it");
        match decided {
            Decision::Sat(_) => panic!(concat!(
                "a feasible point of a RELAXATION is not a model of the query; ",
                "`replayed_sat` must decline on an opaque column",
            )),
            Decision::Incomplete(detail) => assert!(
                detail.contains("opaque real-subterm abstraction is satisfiable"),
                concat!(
                    "the decline must say WHICH guard fired, or a later change cannot ",
                    "tell this apart from a resource gate: {}",
                ),
                detail
            ),
            ref other => panic!("expected the opaque decline, got {}", name(other)),
        }
    }

    /// GUARD G2 -- `simplex_fallback`. Same statement for the other engine.
    ///
    /// The width selects the engine: 300 constraints is above
    /// [`crate::lra_route::SIMPLEX_FIRST_AT_CONSTRAINTS`], so the simplex runs
    /// first and this `sat` exit is `simplex_fallback`'s, not `replayed_sat`'s.
    ///
    /// **Rewritten for ADR-2060.** It used to assert a `Decision::Incomplete`
    /// carrying its own sentence, because before that ADR `simplex_fallback`
    /// returned a `Decision` directly. It now returns a named
    /// [`SimplexDecline`], and the decider short-circuits that one variant
    /// rather than handing the same abstracted system to the elimination. So the
    /// assertion is on the decider's own `Incomplete`, and the NAME it asserts
    /// is checked twice more:
    /// the name is also checked by `give_up_reason_tests`' derived coverage
    /// (a variant declared and not listed fails there) and by
    /// `no_detail_blames_an_engine_that_did_not_run` (a cause that is not a
    /// budget must say so).
    #[test]
    fn g2_simplex_sat_over_an_abstraction_is_not_sat() {
        let (arena, assertions) = wide_satisfiable_with_opaque();
        let decided = decide_within_with_options(&arena, &assertions, None, OpaqueReals::Abstract)
            .expect("the abstraction admits it");
        match decided {
            Decision::Sat(_) => panic!(concat!(
                "a feasible point of a RELAXATION is not a model of the query, on ",
                "either engine",
            )),
            Decision::Incomplete(detail) => {
                assert!(
                    detail.contains("the opaque-real abstraction is feasible"),
                    concat!(
                        "the SIMPLEX guard must be the one that fired -- this fixture is ",
                        "wide enough that the simplex decides it first -- and the give-up ",
                        "detail must NAME it, or deleting it is invisible: {}",
                    ),
                    detail
                );
                assert!(
                    detail.contains("not a clock") && detail.contains("not a memory budget"),
                    concat!(
                        "ADR-2060's rule: a cause that is not a resource gate must say so. ",
                        "Nothing about this decline is a budget -- the engine answered: {}",
                    ),
                    detail
                );
            }
            ref other => panic!(
                concat!(
                    "expected the simplex's opaque decline, got {}. If this fixture ",
                    "stopped reaching the simplex the test is measuring the WRONG guard ",
                    "and must be rebuilt, not relaxed.",
                ),
                name(other)
            ),
        }
    }

    /// The opaque short-circuit records its stages EXACTLY ONCE (ADR-2060).
    ///
    /// `simplex_first` deliberately does not record when it declines — the
    /// reason travels on and "recording is left to the elimination's own exit".
    /// ADR-2065 added an exit that does NOT travel on, so that exit has to
    /// record, and an exit that records twice is as wrong as one that forgets.
    ///
    /// This matters because of what `CubeStages` is for: ADR-2060's own comment
    /// says an exit that forgets to record is INVISIBLE — the counters still
    /// add up against each other and simply describe fewer decisions than
    /// happened. A miscount here would not fail anything else in the workspace.
    #[test]
    fn the_opaque_short_circuit_records_one_cube_decision() {
        let (arena, assertions) = wide_satisfiable_with_opaque();

        let guard = crate::lazy_smt_counters::LazySmtCountersGuard::enable();
        let decided = decide_within_with_options(&arena, &assertions, None, OpaqueReals::Abstract)
            .expect("the abstraction admits it");
        let counters =
            crate::lazy_smt_counters::last_lazy_smt_counters().expect("counting was enabled");
        drop(guard);

        assert!(
            matches!(decided, Decision::Incomplete(_)),
            "fixture check: this must be the opaque decline, or the counter assertion \
             below is about some other exit"
        );
        assert_eq!(
            counters.cube_decisions, 1,
            "the short-circuit is an EXIT, so it records once -- not zero (invisible) \
             and not twice (double-counted against every other decision)"
        );
        assert!(
            counters.cube_simplex_calls >= 1,
            "the simplex must actually have run; a decline recorded without the engine \
             running would mean this test is pinning the wrong path"
        );
        assert_eq!(
            counters.cube_matrices, 0,
            "the whole point of short-circuiting is that Fourier-Motzkin's multiplier \
             matrix is never built on a system whose answer is already known"
        );
    }

    /// The direction that DOES transfer, through the same entry point: an
    /// abstracted system that is genuinely infeasible is `Unsat`.
    ///
    /// Paired with the two above so the pair says "the guard rejects `sat` and
    /// does not reject everything" -- a guard that declined unconditionally
    /// would pass both of those and fail this one.
    #[test]
    fn an_infeasible_abstraction_still_reaches_unsat() {
        let mut arena = TermArena::new();
        let x = arena.real_var("x").expect("x");
        let f = arena
            .declare_fun("f", &[Sort::Real], Sort::Real)
            .expect("declare f");
        let fx = arena.apply(f, &[x]).expect("f(x)");
        let zero = arena.real_const(Rational::zero());
        let one = arena.real_const(Rational::integer(1));
        let lo = arena.real_ge(fx, one).expect("f(x) >= 1");
        let hi = arena.real_le(fx, zero).expect("f(x) <= 0");
        let outcome = check_with_lra_opaque_apps_within(&arena, &[lo, hi], None)
            .expect("in the fragment with the abstraction on");
        assert!(
            matches!(outcome, LraOpaqueOutcome::Unsat),
            "1 <= f(x) <= 0 is infeasible in the relaxation, hence in the original: \
             {outcome:?}"
        );
    }

    /// The kill switch's polarity, without touching process environment.
    ///
    /// `AXEYUM_LRA_OPAQUE_APPS` is INVERTED relative to a normal opt-in flag.
    /// A runner that gets this backwards measures the shipped arm in both halves
    /// and reports the zero as a null, which is the failure ADR-2025 recorded.
    #[test]
    fn the_kill_switch_is_off_only_for_exactly_zero() {
        assert!(!parse_opaque_real_apps_lever(Some("0")), "`0` disables");
        assert!(parse_opaque_real_apps_lever(None), "unset is ON");
        assert!(parse_opaque_real_apps_lever(Some("1")), "`1` is ON");
        assert!(parse_opaque_real_apps_lever(Some("")), "empty is ON");
        assert!(
            parse_opaque_real_apps_lever(Some("off")),
            "a typo is ON, not OFF"
        );
    }
}

/// The `usc-t2-s6314` readings-differ regressions (unit-equality elimination,
/// one branch row per column side, the iterative search). Every test here is
/// bounded by a node budget, never by a clock: without the fixes each one
/// either returns the wrong kind of answer at that budget or aborts on stack
/// overflow, so it fails fast instead of hanging.
#[cfg(all(test, feature = "full"))]
mod unit_equality_and_branch_row_tests {
    use super::*;

    /// The 6314 thin-slab core: `a1 = 6p`, `1e6·a2 - 999999 ≤ a1`,
    /// `a5 = 1e5·a2`, `b3 = 6q`, `b3 ≤ 1e6·b4 + 999999`, `b5 = 1e5·b4 + 1e5`,
    /// `p = q`, `a5 > b5`. Unsat over the integers (`a2 - b4 ≥ 2` against
    /// `a2 - b4 < 2`) but LP-feasible over unbounded columns.
    const READINGS_DIFFER_CORE: &str = "
        (declare-const p Int) (declare-const q Int)
        (declare-const a1 Int) (declare-const a2 Int) (declare-const a5 Int)
        (declare-const b3 Int) (declare-const b4 Int) (declare-const b5 Int)
        (assert (= a1 (+ (* 5 p) p)))
        (assert (<= (+ (* 1000000 a2) (- 999999)) a1))
        (assert (= a5 (* 100000 a2)))
        (assert (= b3 (+ (* 5 q) q)))
        (assert (<= b3 (+ (* 1000000 b4) 999999)))
        (assert (= b5 (+ (* 100000 b4) 100000)))
        (assert (= p q))
        (assert (> a5 b5))";

    /// As [`READINGS_DIFFER_CORE`] with the equality `a5 = 1e5·a2` weakened to
    /// `a5 ≤ 1e5·a2` (what a deletion-minimization trial sees): still unsat, no
    /// longer closable by elimination, and an endless one-column walk for
    /// branch-and-bound.
    const SLAB_WALK: &str = "
        (declare-const p Int) (declare-const q Int)
        (declare-const a1 Int) (declare-const a2 Int) (declare-const a5 Int)
        (declare-const b3 Int) (declare-const b4 Int) (declare-const b5 Int)
        (assert (<= a1 (* 6 p)))
        (assert (<= (+ (* 1000000 a2) (- 999999)) a1))
        (assert (<= a5 (* 100000 a2)))
        (assert (= b3 (* 6 q)))
        (assert (<= b3 (+ (* 1000000 b4) 999999)))
        (assert (= b5 (+ (* 100000 b4) 100000)))
        (assert (= p q))
        (assert (<= (+ b5 1) a5))";

    fn system(source: &str) -> (Vec<Constraint>, usize) {
        let script = axeyum_smtlib::parse_script(source).expect("fixture parses");
        let system = cold_int_system(&script.arena, &script.assertions, false)
            .expect("conjunctive linear integer fixture");
        (system.constraints, system.nvars)
    }

    #[test]
    fn unit_equality_elimination_closes_the_readings_differ_core() {
        let (mut constraints, nvars) = system(READINGS_DIFFER_CORE);
        // Without the elimination the same budget is spent walking the slab.
        let mut direct = constraints.clone();
        assert!(matches!(
            decide_int_constraints_direct(&mut direct, nvars, 1_000, None),
            LiaBnb::Unknown(BNB_NODE_BUDGET_EXHAUSTED)
        ));
        let reduced = eliminate_unit_int_equalities(&constraints).expect("unit pivots exist");
        assert_eq!(
            reduced.definitions.len(),
            5,
            "a1, a5, b3, b5 and one of p/q"
        );
        assert!(matches!(
            decide_int_constraints(&mut constraints, nvars, 1_000, None),
            LiaBnb::Unsat
        ));
    }

    #[test]
    fn unit_equality_elimination_reconstructs_eliminated_columns() {
        // The `<` reading of the same core is satisfiable; every eliminated
        // column must come back integral and the model must satisfy the
        // ORIGINAL rows, not just the reduced ones.
        let source = READINGS_DIFFER_CORE.replace("(assert (> a5 b5))", "(assert (< a5 b5))");
        let (mut constraints, nvars) = system(&source);
        let original = constraints.clone();
        let LiaBnb::Sat(values) = decide_int_constraints(&mut constraints, nvars, 1_000, None)
        else {
            panic!("the `<` reading is satisfiable");
        };
        for row in &original {
            let value = eval_lin_expr(&row.expr, &values).expect("no overflow");
            assert!(value.is_integer());
            if row.strict {
                assert!(value < Rational::zero(), "violated strict row {row:?}");
            } else {
                assert!(value <= Rational::zero(), "violated row {row:?}");
            }
        }
    }

    #[test]
    fn unit_equality_elimination_refuses_non_unit_pivots() {
        // `2x = 2y + 1` has no unit column: eliminating it would need a
        // divisibility side condition, so the pass must decline and leave the
        // gcd tightening to refute it.
        let (constraints, _) = system(
            "(declare-const x Int) (declare-const y Int)
             (assert (= (* 2 x) (+ (* 2 y) 1)))",
        );
        assert!(eliminate_unit_int_equalities(&constraints).is_none());
    }

    #[test]
    fn branch_rows_are_tightened_in_place_not_stacked() {
        let (mut constraints, nvars) = system(SLAB_WALK);
        let base = constraints.len();
        let mut upper = vec![None; nvars];
        let mut lower = vec![None; nvars];
        let first = apply_branch_bound(&mut constraints, &mut upper, &mut lower, 0, true, -5);
        let second = apply_branch_bound(&mut constraints, &mut upper, &mut lower, 0, true, -3);
        let third = apply_branch_bound(&mut constraints, &mut upper, &mut lower, 0, false, 2);
        assert_eq!(constraints.len(), base + 2, "one row per column side");
        assert_eq!(constraints[base].expr.constant, Rational::integer(-3));
        undo_branch_bound(&mut constraints, &mut upper, &mut lower, third);
        undo_branch_bound(&mut constraints, &mut upper, &mut lower, second);
        assert_eq!(constraints[base].expr.constant, Rational::integer(-5));
        undo_branch_bound(&mut constraints, &mut upper, &mut lower, first);
        assert_eq!(constraints.len(), base);
        assert!(upper.iter().chain(&lower).all(Option::is_none));
    }

    #[test]
    fn extended_gomory_pass_closes_the_slab_branch_and_bound_cannot() {
        let (constraints, nvars) = system(SLAB_WALK);
        // The first pass declines on its round cap (the loop needs 26-32
        // rounds here), not on a guard: the same tableau with the extended cap
        // reaches an infeasible row.
        assert!(lia_gomory_cuts(&constraints, nvars, None).is_none());
        assert!(matches!(
            lia_gomory_cuts_within_rounds(&constraints, nvars, None, MAX_GOMORY_EXTENDED_ROUNDS),
            Some(LiaBnb::Unsat)
        ));
        // Branch-and-bound alone walks the slab to any budget ...
        let mut walked = constraints.clone();
        assert!(matches!(
            decide_int_constraints_eliminating(&mut walked, nvars, 1_000, None),
            LiaBnb::Unknown(BNB_NODE_BUDGET_EXHAUSTED)
        ));
        // ... and on a full decision budget the decider's fallback pass refutes
        // it, leaving the caller's system as it found it.
        let mut decided = constraints.clone();
        assert!(matches!(
            decide_int_constraints(&mut decided, nvars, MAX_LIA_BNB_NODES, None),
            LiaBnb::Unsat
        ));
        assert_eq!(decided, constraints);
        // Below that budget the pass does not run.
        let mut capped = constraints.clone();
        assert!(matches!(
            decide_int_constraints(&mut capped, nvars, 1_000, None),
            LiaBnb::Unknown(BNB_NODE_BUDGET_EXHAUSTED)
        ));
    }

    #[test]
    fn the_fallback_pass_runs_on_a_full_decision_budget_only() {
        let script = axeyum_smtlib::parse_script(SLAB_WALK).expect("fixture parses");
        // A full decision (the default 50,000-node cap): branch-and-bound walks
        // the slab to its budget, then the extended pass refutes it. Before the
        // pass this was `unknown`.
        assert_eq!(
            check_with_lia_opaque_apps(&script.arena, &script.assertions)
                .expect("conjunctive linear integer fixture"),
            CheckResult::Unsat
        );
        // A deletion-minimization trial's budget is a cheaper question: it stays
        // `unknown` (the trial keeps its literal) rather than pay for the pass.
        assert!(matches!(
            check_with_lia_opaque_apps_within_nodes(&script.arena, &script.assertions, None, 2_000)
                .expect("conjunctive linear integer fixture"),
            CheckResult::Unknown(_)
        ));
    }

    #[test]
    fn a_deep_branch_walk_neither_recurses_nor_stacks_rows() {
        // 5,000 nodes down one column on a 256 KiB stack: the recursive search
        // overflowed here (an abort that takes the test binary with it), and
        // the row-stacking search re-solved a simplex over every bound above
        // the node. The budget is the only stop, and it must be what fired.
        let (mut constraints, nvars) = system(SLAB_WALK);
        let base = constraints.len();
        let outcome = std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(move || {
                let mut budget = 5_000u64;
                let outcome = lia_branch_and_bound(&mut constraints, nvars, &mut budget, None);
                (outcome, budget, constraints.len())
            })
            .expect("spawn")
            .join()
            .expect("no stack overflow");
        assert!(matches!(
            outcome.0,
            LiaBnb::Unknown(BNB_NODE_BUDGET_EXHAUSTED)
        ));
        assert_eq!(outcome.1, 0);
        assert_eq!(outcome.2, base, "every branch row was retracted");
    }
}
