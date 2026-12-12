//! Route-trace / decline-reason telemetry for the [`crate::check_auto`]
//! dispatcher.
//!
//! # The additive-telemetry contract
//!
//! A [`RouteTrace`] records *which* dispatch routes the auto-solver tried and
//! *why* each one declined, with the decisive route at the end of the trail. It
//! is the structured backing for a `(get-info :reason-unknown)`-style surface.
//!
//! The single load-bearing invariant is **verdict invariance**: producing a
//! trace must never change the answer. Concretely,
//!
//! ```text
//! check_auto_explained(arena, &a, &cfg).map(|(r, _)| r)
//!     == check_auto(arena, &a, &cfg)
//! ```
//!
//! for every query, always. This is achieved structurally rather than by
//! convention: [`crate::check_auto`] and [`crate::check_auto_explained`] call
//! the **same** internal dispatch, distinguished only by whether a
//! `&mut RouteTrace` recorder is threaded in. Recording is a pure side effect at
//! the decide/decline sites that already exist — it never participates in a
//! branch condition, so the control flow (and therefore the verdict) is
//! identical whether or not a recorder is present. The differential gate in
//! `tests/route_trace.rs` pins this for a deterministic corpus.
//!
//! The taxonomy deliberately **reuses** the existing decline vocabulary:
//! [`DeclineReason`] wraps [`crate::UnknownReason`] / [`crate::UnknownKind`]
//! content rather than inventing a parallel set of strings, so a route that
//! returns `Unknown(reason)` and one that records why it declined speak the same
//! language.

use core::fmt::Write as _;

// Native uses the std clock; wasm uses the `web_time` drop-in (ADR-0017),
// matching the shim already used at the dispatch call sites in `auto.rs`.
#[cfg(not(target_arch = "wasm32"))]
use std::time::{Duration, Instant};
#[cfg(target_arch = "wasm32")]
use web_time::{Duration, Instant};

use crate::backend::{CheckResult, UnknownKind, UnknownReason};

/// A decisive verdict recorded against a route — the satisfiability answer a
/// route returned when it did *not* decline.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Verdict {
    /// The route decided the query satisfiable.
    Sat,
    /// The route decided the query unsatisfiable.
    Unsat,
}

// ---------------------------------------------------------------------------
// The route-label vocabulary as a type (ADR-2101)
// ---------------------------------------------------------------------------

/// Declares [`Route`] together with its wire spelling, its exhaustive
/// [`Route::as_str`], the authority list [`Route::ALL`], and the inverse
/// [`Route::from_wire`] — from ONE list, so the four can never disagree.
///
/// A second, hand-maintained `name()`-style table is exactly the shape
/// ADR-2060 found lying: the enum grew a variant, the table did not, and the
/// mismatch was invisible because nothing derived one from the other. Here a
/// new variant that is not given a wire string does not compile, and a variant
/// that is given one is in `ALL` and in `from_wire` by construction.
macro_rules! declare_routes {
    ($(
        $(#[$meta:meta])*
        $variant:ident => $wire:literal
    ),+ $(,)?) => {
        /// A route label from the **closed** front-door / quantified-ladder
        /// vocabulary, as a type rather than as a `&'static str`.
        ///
        /// # What this is and is not total over
        ///
        /// [`Route`] covers exactly the labels the [`front_door_stage`] and
        /// [`quant_rung`] modules declare as `pub const`, plus the `"probe"`
        /// label [`RouteTrace::record_probe`] hardcodes. Those are the
        /// vocabularies that were *declared* — a consumer that names one of
        /// them now fails to compile if the label does not exist.
        ///
        /// It is deliberately **not** total over the trail. The dispatch
        /// ladder's own rung labels (`"qf-bv"`, `"lia-dpll"`, …) are string
        /// literals at their call sites inside `auto.rs`, not declared
        /// constants, so there is no authority to derive an enum from; typing
        /// them is the ownership work (Phase 1), not this. [`Route::from_wire`]
        /// therefore returns `None` for a dispatch rung, and every consumer
        /// keeps the raw `&'static str` it always had. Nothing is narrowed;
        /// the declared half simply stopped being stringly typed.
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum Route {
            $(
                $(#[$meta])*
                $variant,
            )+
        }

        impl Route {
            /// This route's wire spelling — byte-identical to the `pub const`
            /// it replaces, which `route_enum_tests` pins const by const.
            ///
            /// `const fn` so the constants in [`front_door_stage`] and
            /// [`quant_rung`] can be *defined* as `Route::X.as_str()`: there is
            /// then one source of the bytes, not two that agree today.
            #[must_use]
            pub const fn as_str(self) -> &'static str {
                match self {
                    $( Route::$variant => $wire, )+
                }
            }

            /// Every declared route, in declaration order.
            ///
            /// The authority a test must derive its population from — a test
            /// that lists the routes itself measures the maintainer's memory.
            pub const ALL: &'static [Route] = &[ $( Route::$variant, )+ ];

            /// The route with this wire spelling, or `None`.
            ///
            /// `None` for a dispatch-ladder rung label, which is a real answer
            /// and not a failure — see the type docs.
            #[must_use]
            pub fn from_wire(wire: &str) -> Option<Self> {
                match wire {
                    $( $wire => Some(Route::$variant), )+
                    _ => None,
                }
            }
        }
    };
}

declare_routes! {
    /// The probe classification preamble, recorded by
    /// [`RouteTrace::record_probe`].
    Probe => "probe",

    // -- front-door stages (`fd:`) --
    /// Script ingest (parse).
    FdParse => "fd:parse",
    /// The source-first word-only parse fallback.
    FdWordOnlyFallback => "fd:word-only-fallback",
    /// The source-level FP prefix monotonic fold.
    FdSourceFpPrefix => "fd:source-fp-prefix",
    /// The source-level string route ladder.
    FdSourceString => "fd:source-string",
    /// The flat auto-dispatch seen as one front-door stage.
    FdDispatch => "fd:dispatch",
    /// The `StringGate` confirmation.
    FdStringGate => "fd:string-gate",
    /// The source-level semantic-unsat upgrade.
    FdSourceStringSemanticUnsat => "fd:source-string-semantic-unsat",
    /// The flat word-equation second chance.
    FdWordRoute => "fd:word-route",
    /// The online CDCL(T) string second chance.
    FdOnlineString => "fd:online-string",
    /// The regex-membership second chance.
    FdMembership => "fd:membership",
    /// The lexicographic-order second chance.
    FdLexOrder => "fd:lex-order",
    /// The length-to-LIA second chance.
    FdLengthLia => "fd:length-lia",
    /// The bounded concrete source-witness probe.
    FdSourceStringSatProbe => "fd:source-string-sat-probe",
    /// The bounded-completeness `unknown` -> `unsat` upgrade.
    FdBoundedCompletenessUnsat => "fd:bounded-completeness-unsat",

    // -- quantified-ladder rungs (`q:`) --
    /// Ground-subset refutation.
    QGroundSubset => "q:ground-subset",
    /// Boolean-skeleton refutation.
    QBoolSkeleton => "q:bool-skeleton",
    /// The checked quantified fast paths.
    QCheckedFastPath => "q:checked-fast-path",
    /// Top-level existential skolemization left a QF residual.
    QSkolemQf => "q:skolem-qf",
    /// Valid-universal elimination left a QF residual.
    QValidUniversalQf => "q:valid-universal-qf",
    /// Vacuous-universal elimination left a QF residual.
    QVacuousUniversalQf => "q:vacuous-universal-qf",
    /// The exact finite equality-partition refutation.
    QEqPartition => "q:eq-partition",
    /// The always-false single-atom universal detector.
    QUnsatUniversal => "q:unsat-universal",
    /// Fourier-Motzkin universal elimination.
    QFourierMotzkin => "q:fourier-motzkin",
    /// Bounded `∀∃` Skolem-witness synthesis.
    QForallExistsWitness => "q:forall-exists-witness",
    /// Finite quantifier expansion.
    QFiniteExpansion => "q:finite-expansion",
    /// The bounded pure-UF finite-model-finding probe.
    QUfFmfProbe => "q:uf-fmf-probe",
    /// The bounded first-refusal MBQI rung.
    QMbqiQuick => "q:mbqi-quick",
    /// The e-graph instantiation refuter.
    QEgraph => "q:egraph",
    /// The full MBQI pass.
    QMbqi => "q:mbqi",
    /// The full pure-UF finite-model finder.
    QUfFmfFull => "q:uf-fmf-full",
    /// ℕ-induction over a guarded negated universal.
    QNatInduction => "q:nat-induction",
    /// The ladder ran out of wall-clock budget at the named stage.
    QTimeout => "q:timeout",
}

impl core::fmt::Display for Route {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.as_str())
    }
}

/// The structured payload for [`DeclineReason::UnsupportedDetail`] (ADR-2104).
///
/// Three sources hand an `UnsupportedDetail` its message, and they are
/// genuinely different situations rather than one free-text bucket wearing
/// three names:
///
/// * a decider/backend's own `SolverError::Unsupported` message — free text
///   this crate does not control the shape of (an operator name, a sort, a
///   term-shape description — whatever the refusing call said);
/// * an SMT-LIB ingest (front-door parse) refusal's own message — likewise
///   free text, from a different producer (the parser, not a decider);
/// * ADR-2100's route-ownership inconsistency: a route that declares
///   [`crate::auto`]-internal ownership of a construct set and then refused
///   the fragment anyway. This one is *not* free text from an external
///   producer — it is a fixed marker plus the refusal this crate already had
///   in hand, built once at its single call site.
///
/// Following ADR-2060's own rule for keeping `String` where it belongs: the
/// first two interpolate a message from a producer outside this enum's
/// control (not a closed set to enumerate further), so they keep one, the
/// same way [`DeclineReason::Incomplete`]'s payload does.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UnsupportedDetail {
    /// A refusing producer's own message: most often a decider/backend's
    /// `SolverError::Unsupported` payload, and also `check_auto_explained`'s
    /// own terminal `SolverError::Display` on the dispatch-error path, and
    /// MILP's own error — every one an external `Display`, not a sentence
    /// this crate composes.
    Backend(String),
    /// An SMT-LIB ingest (front-door parse) refusal's own message.
    IngestRefusal(String),
    /// ADR-2100's route-ownership inconsistency marker plus the refusal
    /// message, already fully formatted at its one call site in `auto.rs`
    /// (`record_route_refusal`) — kept as one field rather than decomposed so
    /// this ADR's diff does not reach into the ownership table another lane
    /// owns.
    OwnershipInconsistency(String),
    /// ADR-2103's QUANTIFIED-ladder ownership decline: a rung whose
    /// non-decision the rule converted into a decline, with the declaration it
    /// was measured against and the rung's own reason. Distinct from
    /// [`Self::OwnershipInconsistency`] because the two say opposite things —
    /// this one is the rule WORKING, that one is a declaration disagreeing with
    /// its code — and a census that cannot tell them apart would count every
    /// healthy decline as a bug report.
    QuantOwnershipDecline(String),
    /// ADR-2103's quantified-ladder counterpart of
    /// [`Self::OwnershipInconsistency`]: a `q:` rung that declared it owns the
    /// query's fragment and then refused it. Kept separate from the
    /// quantifier-free one so a census can attribute an inconsistency to the
    /// ladder it came from without parsing the route name out of the sentence
    /// — the "split on a string that also appears inside the field" defect
    /// ADR-2020 measured.
    QuantOwnershipInconsistency(String),
}

impl UnsupportedDetail {
    /// A stable, exhaustive short name for the variant — no wildcard arm, so
    /// a new variant that is not named here fails to compile.
    #[must_use]
    pub fn name(&self) -> &'static str {
        match self {
            UnsupportedDetail::Backend(_) => "backend",
            UnsupportedDetail::IngestRefusal(_) => "ingest-refusal",
            UnsupportedDetail::OwnershipInconsistency(_) => "ownership-inconsistency",
            UnsupportedDetail::QuantOwnershipDecline(_) => "quant-ownership-decline",
            UnsupportedDetail::QuantOwnershipInconsistency(_) => "quant-ownership-inconsistency",
        }
    }
}

impl core::fmt::Display for UnsupportedDetail {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            UnsupportedDetail::Backend(detail)
            | UnsupportedDetail::IngestRefusal(detail)
            | UnsupportedDetail::OwnershipInconsistency(detail)
            | UnsupportedDetail::QuantOwnershipDecline(detail)
            | UnsupportedDetail::QuantOwnershipInconsistency(detail) => f.write_str(detail),
        }
    }
}

/// The structured payload for [`DeclineReason::Budget`] (ADR-2104).
///
/// Four gates construct this directly, each a distinct, closed situation this
/// crate detects itself, so each gets its own name and fixed text rather than
/// an interpolated sentence. Solver limits retain the upstream kind and
/// detail separately. `Other` covers local declines without that classification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Budget {
    /// `nia_linearize`'s refinement loop: the relaxation slice's deadline
    /// expired between refinement rounds.
    NiaRelaxationSliceExpired,
    /// `nia_linearize`'s refinement loop: [`MAX_REFINEMENT_ROUNDS`] was
    /// reached with the relaxation model still spurious.
    ///
    /// [`MAX_REFINEMENT_ROUNDS`]: crate::nia_linearize
    NiaRefinementRoundCapReached,
    /// `nia_square`'s single-variable polynomial decider: a coefficient's
    /// magnitude would overflow the `i128` arithmetic the quadratic/Horner
    /// evaluation needs, so the guard declines before attempting it.
    SquareCoefficientGuardExceeded,
    /// The exact-bounded-box decider: the blast declined and the proven
    /// integer box still exceeds the exhaustive-enumeration case cap.
    IntBoxEnumerationCapExceeded,
    /// The solver reported a timeout.
    Timeout(String),
    /// The solver reached a work or resource limit.
    ResourceLimit(String),
    /// The solver reported its memory limit.
    MemoryLimit(String),
    /// The solver reported its node limit.
    NodeBudget(String),
    /// The solver reported its encoding limit.
    EncodingBudget(String),
    /// A local budget decline with no upstream `UnknownKind`.
    Other(String),
}

impl Budget {
    /// A stable, exhaustive short name for the variant — no wildcard arm, so
    /// a new variant that is not named here fails to compile.
    #[must_use]
    pub fn name(&self) -> &'static str {
        match self {
            Budget::NiaRelaxationSliceExpired => "nia-relaxation-slice-expired",
            Budget::NiaRefinementRoundCapReached => "nia-refinement-round-cap-reached",
            Budget::SquareCoefficientGuardExceeded => "square-coefficient-guard-exceeded",
            Budget::IntBoxEnumerationCapExceeded => "int-box-enumeration-cap-exceeded",
            Budget::Timeout(_) => unknown_kind_str(UnknownKind::Timeout),
            Budget::ResourceLimit(_) => unknown_kind_str(UnknownKind::ResourceLimit),
            Budget::MemoryLimit(_) => unknown_kind_str(UnknownKind::MemoryLimit),
            Budget::NodeBudget(_) => unknown_kind_str(UnknownKind::NodeBudget),
            Budget::EncodingBudget(_) => unknown_kind_str(UnknownKind::EncodingBudget),
            Budget::Other(_) => "other",
        }
    }
}

impl core::fmt::Display for Budget {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Budget::NiaRelaxationSliceExpired => {
                f.write_str("nia relaxation slice expired during refinement")
            }
            Budget::NiaRefinementRoundCapReached => {
                f.write_str("nia refinement round cap reached with a spurious relaxation model")
            }
            Budget::SquareCoefficientGuardExceeded => {
                f.write_str("single-variable polynomial coefficients exceed the i128 safety guard")
            }
            Budget::IntBoxEnumerationCapExceeded => f.write_str(
                "exact box blast declined and the proven int box exceeds the \
                 exhaustive-enumeration cap",
            ),
            Budget::Timeout(detail)
            | Budget::ResourceLimit(detail)
            | Budget::MemoryLimit(detail)
            | Budget::NodeBudget(detail)
            | Budget::EncodingBudget(detail)
            | Budget::Other(detail) => f.write_str(detail),
        }
    }
}

/// The structured payload for [`DeclineReason::VerifierRejected`] (ADR-2104).
///
/// Every gate that constructs this ran a route to a candidate answer and then
/// caught its own re-check failing — the route's trust anchor, not a budget.
/// Ten of the eleven producers are a fixed, closed sentence; the eleventh
/// ([`VerifierRejected::Backend`]) is `uf-arith-lazy-overbound-pre-lia`'s
/// `SolverError::Backend(detail)` arm, whose `detail` is a message from that
/// backend, not a sentence this crate composes — kept a `String` for the same
/// reason [`Budget::Other`] is.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VerifierRejected {
    /// The full MBQI rung produced a `sat` candidate with no checked model for
    /// the original assertion sequence.
    MbqiCandidateUnchecked,
    /// `coercion-relax`'s candidate model failed the original int/real
    /// coupling check.
    CoercionRelaxCouplingFailed,
    /// `uf-arith-lazy-overbound-pre-lia`'s `SolverError::Backend(detail)` arm:
    /// the backend's own message, not a sentence this crate composes.
    Backend(String),
    /// The bounded first-refusal MBQI rung (`q:mbqi-quick`) produced a `sat`
    /// candidate that did not replay against the original assertions.
    MbqiQuickReplayFailed,
    /// `cas-identity-refuter`: the polynomial normal form disagreed with the
    /// independent expansion.
    CasNormalFormDisagreement,
    /// `cas-int-units`: the divisibility certificate failed its independent
    /// re-check.
    CasDivisibilityCertificateFailed,
    /// `cas-ideal-refuter`: the ideal combination failed its independent
    /// re-check.
    CasIdealCombinationFailed,
    /// `nia_linearize`'s refinement loop: the relaxation model failed
    /// ground-evaluator replay against the original assertions.
    NiaRelaxationReplayFailed,
    /// `nia_linearize`'s refinement loop: the relaxation model failed replay
    /// and no new refinement lemma applies (the loop cannot make progress).
    NiaRefinementNoNewLemma,
    /// `nia_square`'s single-variable polynomial decider: the witness failed
    /// ground-evaluator replay against the original assertion.
    SquareWitnessReplayFailed,
    /// `refute_int_via_real_relaxation`: the real relaxation is satisfiable,
    /// which does not transfer to the integers.
    RealRelaxationSatDoesNotTransfer,
}

impl VerifierRejected {
    /// A stable, exhaustive short name for the variant — no wildcard arm, so
    /// a new variant that is not named here fails to compile.
    #[must_use]
    pub fn name(&self) -> &'static str {
        match self {
            VerifierRejected::MbqiCandidateUnchecked => "mbqi-candidate-unchecked",
            VerifierRejected::CoercionRelaxCouplingFailed => "coercion-relax-coupling-failed",
            VerifierRejected::Backend(_) => "backend",
            VerifierRejected::MbqiQuickReplayFailed => "mbqi-quick-replay-failed",
            VerifierRejected::CasNormalFormDisagreement => "cas-normal-form-disagreement",
            VerifierRejected::CasDivisibilityCertificateFailed => {
                "cas-divisibility-certificate-failed"
            }
            VerifierRejected::CasIdealCombinationFailed => "cas-ideal-combination-failed",
            VerifierRejected::NiaRelaxationReplayFailed => "nia-relaxation-replay-failed",
            VerifierRejected::NiaRefinementNoNewLemma => "nia-refinement-no-new-lemma",
            VerifierRejected::SquareWitnessReplayFailed => "square-witness-replay-failed",
            VerifierRejected::RealRelaxationSatDoesNotTransfer => {
                "real-relaxation-sat-does-not-transfer"
            }
        }
    }
}

impl core::fmt::Display for VerifierRejected {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            VerifierRejected::MbqiCandidateUnchecked => f.write_str(
                "MBQI candidate lacks a checked model for the original assertion sequence",
            ),
            VerifierRejected::CoercionRelaxCouplingFailed => {
                f.write_str("candidate fails the original int↔real coupling")
            }
            VerifierRejected::Backend(detail) => f.write_str(detail),
            VerifierRejected::MbqiQuickReplayFailed => f.write_str(
                "MBQI-quick candidate model did not replay against the original assertions",
            ),
            VerifierRejected::CasNormalFormDisagreement => {
                f.write_str("polynomial normal form disagreed with the independent expansion")
            }
            VerifierRejected::CasDivisibilityCertificateFailed => {
                f.write_str("divisibility certificate failed its independent re-check")
            }
            VerifierRejected::CasIdealCombinationFailed => {
                f.write_str("ideal combination failed its independent re-check")
            }
            VerifierRejected::NiaRelaxationReplayFailed => {
                f.write_str("relaxation model failed ground-evaluator replay against the originals")
            }
            VerifierRejected::NiaRefinementNoNewLemma => {
                f.write_str("relaxation model failed replay and no new refinement lemma applies")
            }
            VerifierRejected::SquareWitnessReplayFailed => {
                f.write_str("square-constraint witness failed ground-evaluator replay")
            }
            VerifierRejected::RealRelaxationSatDoesNotTransfer => f.write_str(
                "the real relaxation is satisfiable, which does not transfer to the integers",
            ),
        }
    }
}

/// Why a dispatch route declined to decide the query.
///
/// This reuses the existing [`UnknownKind`] / [`UnknownReason`] vocabulary
/// rather than introducing a parallel taxonomy: `Incomplete`, `ResourceLimit`,
/// and `Budget` carry the same classification (and detail string) the solver
/// would surface in a [`CheckResult::Unknown`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DeclineReason {
    /// The route does not handle this theory/fragment at all (it reported an
    /// `Unsupported` decline, or its feature gate did not match).
    ///
    /// This is the **payload-free** form, for a site that genuinely had nothing
    /// to add. When the refusing call handed back a message, record
    /// [`DeclineReason::UnsupportedDetail`] instead — an `Unsupported` decline
    /// whose message was in hand and discarded is the "records a placeholder"
    /// shape this taxonomy exists to avoid.
    Unsupported,
    /// The route does not handle this query, **and said why**: the payload is
    /// the refusing call's own message (a `SolverError::Unsupported` string, or
    /// an ingest refusal), typed by [`UnsupportedDetail`] (ADR-2104).
    ///
    /// Distinct from [`DeclineReason::Unsupported`] so the two are countable
    /// apart: "declined and told us nothing" and "declined and told us what"
    /// are different diagnostic situations, and collapsing them is what made
    /// eleven `auto.rs` sites indistinguishable from a feature-gate miss.
    /// Renders as the same `"unsupported"` JSON reason with an added `detail`
    /// field, so a consumer matching on the reason string is unaffected.
    UnsupportedDetail(UnsupportedDetail),
    /// The probe determined this route does not match the query's shape, so it
    /// was skipped without running.
    NotApplicable,
    /// A deterministic resource budget — a node, CNF, round, or width cap —
    /// was exhausted, typed by [`Budget`] (ADR-2104).
    Budget(Budget),
    /// The route ran but returned `Unknown` for an incompleteness reason; the
    /// payload preserves the original [`UnknownReason`].
    Incomplete(UnknownReason),
    /// A verify-before-return route ran and produced a candidate, but its own
    /// re-check rejected it (so the candidate was discarded, not returned),
    /// typed by [`VerifierRejected`] (ADR-2104).
    VerifierRejected(VerifierRejected),
}

impl DeclineReason {
    /// Maps an [`UnknownReason`] onto a [`DeclineReason`], routing the
    /// budget-style kinds to [`DeclineReason::Budget`] and the rest to
    /// [`DeclineReason::Incomplete`] (which preserves the full reason).
    #[must_use]
    pub fn from_unknown(reason: &UnknownReason) -> Self {
        match reason.kind {
            UnknownKind::Timeout => DeclineReason::Budget(Budget::Timeout(reason.detail.clone())),
            UnknownKind::ResourceLimit => {
                DeclineReason::Budget(Budget::ResourceLimit(reason.detail.clone()))
            }
            UnknownKind::MemoryLimit => {
                DeclineReason::Budget(Budget::MemoryLimit(reason.detail.clone()))
            }
            UnknownKind::NodeBudget => {
                DeclineReason::Budget(Budget::NodeBudget(reason.detail.clone()))
            }
            UnknownKind::EncodingBudget => {
                DeclineReason::Budget(Budget::EncodingBudget(reason.detail.clone()))
            }
            UnknownKind::Incomplete | UnknownKind::Other => {
                DeclineReason::Incomplete(reason.clone())
            }
        }
    }
}

impl core::fmt::Display for DeclineReason {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            DeclineReason::Unsupported => write!(f, "unsupported"),
            DeclineReason::UnsupportedDetail(detail) => write!(f, "unsupported: {detail}"),
            DeclineReason::NotApplicable => write!(f, "not-applicable"),
            DeclineReason::Budget(detail) => write!(f, "budget: {detail}"),
            DeclineReason::Incomplete(reason) => {
                write!(f, "incomplete: {}", reason.detail)
            }
            DeclineReason::VerifierRejected(detail) => {
                write!(f, "verifier-rejected: {detail}")
            }
        }
    }
}

/// The outcome of a single recorded route attempt.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RouteOutcome {
    /// The probe classification preamble (not a real route): records the
    /// detected fragment and the planned route ordering.
    Probe(String),
    /// The route decided the query.
    Decided(Verdict),
    /// The route declined; the query continued to the next route.
    Declined(DeclineReason),
}

impl core::fmt::Display for RouteOutcome {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            RouteOutcome::Probe(detail) => write!(f, "{detail}"),
            RouteOutcome::Decided(Verdict::Sat) => write!(f, "decided sat"),
            RouteOutcome::Decided(Verdict::Unsat) => write!(f, "decided unsat"),
            RouteOutcome::Declined(reason) => write!(f, "declined ({reason})"),
        }
    }
}

/// One entry in a [`RouteTrace`]: a route label and what happened.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RouteAttempt {
    /// A stable, deterministic route label (a `&'static str`), e.g. `"qf-bv"`.
    pub route: &'static str,
    /// What the route did.
    pub outcome: RouteOutcome,
}

impl core::fmt::Display for RouteAttempt {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{}: {}", self.route, self.outcome)
    }
}

/// An ordered record of the dispatch routes tried for one auto-solve, with the
/// decisive route (if any) last.
///
/// See the [module documentation](crate::route_trace) for the verdict-invariance
/// contract this telemetry upholds.
///
/// # Timing
///
/// Each recorded attempt also carries the wall-clock time elapsed since the
/// *previous* recorded attempt (or since the trace was created, for the
/// first) — see [`Self::elapsed`] / [`Self::total_elapsed`]. This is what
/// makes a declined route's cost visible: a route that ran for 20 of a 24 s
/// budget before giving up otherwise leaves no trace of where the time went.
///
/// Timing is **not** part of [`RouteTrace`]'s [`PartialEq`]/[`Eq`]: those
/// compare only the recorded `attempts` (route, outcome), never the elapsed
/// durations. Wall-clock time is inherently non-reproducible run to run, and
/// the determinism contract this module upholds (see the module docs, and
/// `tests/route_trace.rs::trace_is_deterministic_across_runs`) is about
/// dispatch *order and outcome*, not timing. Comparing two traces for
/// equality therefore still answers exactly the question it always did.
#[derive(Debug, Clone)]
pub struct RouteTrace {
    attempts: Vec<RouteAttempt>,
    /// Wall-clock elapsed per attempt, aligned by index with `attempts`.
    /// Deliberately excluded from `PartialEq`/`Eq` — see the struct docs.
    elapsed: Vec<Duration>,
    /// The instant the most recently recorded attempt was recorded (or the
    /// instant the trace was created, before any attempt exists). Used to
    /// compute the next `elapsed` entry.
    last: Instant,
    /// `Some` when this trace is a reading taken while the query was still
    /// running. `None` — the default — means the dispatch finished and the
    /// trail is everything that happened. Part of `PartialEq`: see
    /// [`PartialReading`] for why the distinction is not optional.
    partial: Option<PartialReading>,
    /// The construct set of the **first genuinely-outermost query the
    /// quantifier-free dispatch ladder scanned**, already rendered to its
    /// wire form (`"Int|Real"`, or `"none"` for an empty set) — ADR-2105.
    ///
    /// # Why this lives on the trace, not a process-global
    ///
    /// ADR-2102 recorded this in a process-global `static AtomicU32` (since
    /// removed, `route_ownership`'s old "last query constructs" cell)
    /// because there was no other route from deep inside the dispatcher back
    /// to a caller — the trace is the API
    /// (ADR-2101), so once every dispatch call already threads a
    /// [`Recorder`], the construct set belongs on the same object every
    /// other observation of that dispatch lives on.
    ///
    /// # First writer wins, and why that is almost never a live question
    ///
    /// [`Self::record_features`] sets this only when it is still `None`. In
    /// this crate's call graph a NESTED dispatch (a route's own sub-solve —
    /// `check_auto` called under an armed `NestedDispatchGuard`, or while
    /// [`with_outermost_dispatch`] is already true for an enclosing frame)
    /// always runs with `rec == None`, so [`with_recorder`] never even offers
    /// it a trace to write to — a sub-solve's scan cannot overwrite the
    /// outermost one because it never reaches a trace at all. The guard still
    /// has to exist and still has to be tested, because [`Self::absorb`] can
    /// merge a SECOND genuinely-outermost dispatch's features into a trace
    /// that already has one (the front door's post-dispatch second chances,
    /// or two disjoint outermost calls sharing one thread's attribution), and
    /// the first one recorded must stay authoritative there too.
    ///
    /// # What it does and does not name
    ///
    /// `None` means no genuinely-outermost dispatch reached the
    /// quantifier-free ladder in this trace's lifetime at all (the CLI's
    /// `not-dispatched`). `Some("none")` means the scan RAN and found no
    /// construct. On a QUANTIFIED query this is the first SUB-SOLVE's
    /// fragment, not the file's — `check_with_quantifiers` runs first and the
    /// ladder is only ever reached from underneath it, so a query full of
    /// arrays and reals can legitimately record `none` when the residual that
    /// reaches the ladder is a trivial one. See `route_ownership`'s own docs
    /// in `auto.rs` before quoting this as "the file's features".
    features: Option<String>,
}

/// What a PARTIAL reading of a [`RouteTrace`] knows about the attempt that was
/// still in flight when the reading was taken.
///
/// # Why completeness is a field and not a prefix
///
/// The CLI used to say this by writing `; partial route …` instead of
/// `; route …`. That is a real distinction and the prefix really carried it —
/// but only the writer ever knew about it. Every census in this repository
/// greps `^; route `, so twelve files printing fourteen diagnostic lines each
/// matched nothing and became "the second-largest unexplained bucket" in two
/// ADRs (ADR-2075). A field cannot go unread that way: a consumer that reads
/// the JSON gets `partial` whether it asked for it or not, and the aggregate
/// helper refuses to sum over partials unless told.
///
/// # What it can and cannot name
///
/// [`Self::in_flight_after`] is the route the trail most recently RECORDED, and
/// an attempt is recorded when it FINISHES — so this names the *boundary* the
/// open segment started at, not the route that was running. That is as much as
/// the instrument honestly knows and the name says so. The route that was
/// actually consuming the budget has contributed nothing to
/// [`RouteTrace::bound_by`], which is exactly why
/// [`Self::open_segment`] has to travel with it: when the open segment
/// dominates the attributed total, `bound_by` is not the answer to "where did
/// the budget go". Measured 2026-09-08 on the one `QF_LRA` file in the blind
/// population that took the watchdog path: `bound_by=dl-online bound_ms=20
/// total_ms=26` on a 25,241 ms run.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PartialReading {
    /// The route after which the open segment has been running — the boundary,
    /// not the route in flight. `None` for a reading with no recorded attempt.
    pub in_flight_after: Option<&'static str>,
    /// How long the segment that no attempt accounts for had been open when
    /// the reading was taken.
    pub open_segment: Duration,
}

impl Default for RouteTrace {
    fn default() -> Self {
        Self {
            attempts: Vec::new(),
            elapsed: Vec::new(),
            last: Instant::now(),
            partial: None,
            features: None,
        }
    }
}

/// Structural equality: same recorded `(route, outcome)` sequence, **the same
/// completeness**, and **the same recorded features**. Timing is deliberately
/// excluded — see the [`RouteTrace`] struct docs.
///
/// Completeness is *in* the comparison on purpose. A partial reading and a
/// completed run that happened to record the same prefix are not the same
/// observation, and an equality that says they are is the same collapse the
/// prose prefix suffered from. The `open_segment` inside a
/// [`PartialReading`] is a wall-clock duration and would break determinism, so
/// only the presence of the reading and its `in_flight_after` boundary
/// participate — the two fields that are a function of the dispatch rather
/// than of the clock.
///
/// `features` participates too: it is a function of the dispatch (which
/// construct set the first genuinely-outermost scan found), not of the clock,
/// so two runs of the same query record the same value and this adds no
/// non-determinism risk to `trace_is_deterministic_across_runs`.
impl PartialEq for RouteTrace {
    fn eq(&self, other: &Self) -> bool {
        self.attempts == other.attempts
            && self.partial.map(|p| p.in_flight_after) == other.partial.map(|p| p.in_flight_after)
            && self.features == other.features
    }
}

impl Eq for RouteTrace {}

impl RouteTrace {
    // Retain the candidate and elapsed time on the wire without attributing
    // a source decision to a residual solver. Scope this to the latest probe.
    fn demote_residual_decisions(&mut self, route: &'static str) {
        if let Some(start) = self.attempts.iter().rposition(|attempt| {
            attempt.route == route && matches!(attempt.outcome, RouteOutcome::Probe(_))
        }) {
            for attempt in &mut self.attempts[start + 1..] {
                if let RouteOutcome::Decided(verdict) = attempt.outcome {
                    attempt.outcome = RouteOutcome::Probe(format!(
                        "residual {verdict:?} only, source decision unavailable"
                    ));
                }
            }
        }
    }

    /// An empty trace. Starts its elapsed-time clock now.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// The recorded attempts, in dispatch order.
    #[must_use]
    pub fn attempts(&self) -> &[RouteAttempt] {
        &self.attempts
    }

    /// Whether this trace is a PARTIAL reading — sampled while the query was
    /// still running — rather than a completed dispatch.
    #[must_use]
    pub fn is_partial(&self) -> bool {
        self.partial.is_some()
    }

    /// What a partial reading knows about the attempt still in flight, or
    /// `None` on a completed trace. See [`PartialReading`].
    #[must_use]
    pub fn partial_reading(&self) -> Option<PartialReading> {
        self.partial
    }

    /// The construct set of the first genuinely-outermost query the
    /// quantifier-free dispatch ladder scanned, already rendered to its wire
    /// form — `None` when no such scan happened in this trace's lifetime. See
    /// the [`RouteTrace::features`] field docs.
    #[must_use]
    pub fn features(&self) -> Option<&str> {
        self.features.as_deref()
    }

    /// Records the construct set of a genuinely-outermost dispatch's scan,
    /// **first writer wins**: a no-op once [`Self::features`] is already
    /// `Some`. `rendered` is the already-computed wire form (`"Int|Real"` /
    /// `"none"`) — this method knows nothing about `ConstructSet` and never
    /// will, so `route_trace` stays independent of `auto`'s construct
    /// vocabulary (see `auto::route_ownership::render_query_constructs`, the
    /// one caller).
    pub(crate) fn record_features(&mut self, rendered: impl Into<String>) {
        if self.features.is_none() {
            self.features = Some(rendered.into());
        }
    }

    /// Marks this trace as a partial reading, capturing the open segment and
    /// the boundary route **now**.
    ///
    /// Called by whoever takes the reading — the watchdog path, which is the
    /// only code that knows the query was killed rather than finished. Doing it
    /// here rather than at render time is what makes the completeness travel
    /// with the trace through a clone, a mirror, and a serialisation, instead
    /// of living only in the format string of one printer.
    ///
    /// Idempotent in the sense that re-marking re-reads the clock; a trace is
    /// never un-marked, because nothing can un-kill a query.
    #[must_use]
    pub fn marked_partial(mut self) -> Self {
        self.partial = Some(PartialReading {
            in_flight_after: self.last_recorded_route(),
            open_segment: self.open_segment(),
        });
        self
    }

    /// Wall-clock elapsed per recorded attempt, aligned by index with
    /// [`Self::attempts`]: `elapsed()[i]` is the time from the previous
    /// attempt's record call (or trace creation, for `i == 0`) to attempt
    /// `i`'s record call. Always the same length as `attempts`.
    #[must_use]
    pub fn elapsed(&self) -> &[Duration] {
        &self.elapsed
    }

    /// The sum of [`Self::elapsed`] — the total wall-clock time spent inside
    /// dispatch since the trace was created, across every recorded attempt.
    #[must_use]
    pub fn total_elapsed(&self) -> Duration {
        self.elapsed
            .iter()
            .copied()
            .fold(Duration::ZERO, |acc, d| acc + d)
    }

    /// Whether the trace recorded no attempts.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.attempts.is_empty()
    }

    /// The last recorded attempt, if any.
    #[must_use]
    pub fn last(&self) -> Option<&RouteAttempt> {
        self.attempts.last()
    }

    /// Records the wall-clock time since the previous record call (or trace
    /// creation) as the next `elapsed` entry. Called once per `record_*`
    /// method, immediately alongside the corresponding `attempts` push, so
    /// the two vectors stay aligned.
    fn tick(&mut self) {
        let now = Instant::now();
        self.elapsed.push(now.saturating_duration_since(self.last));
        self.last = now;
    }

    /// Records the probe preamble: the detected fragment and planned route
    /// ordering. Conventionally the first entry of a trace.
    pub fn record_probe(&mut self, detail: impl Into<String>) {
        self.attempts.push(RouteAttempt {
            route: "probe",
            outcome: RouteOutcome::Probe(detail.into()),
        });
        self.tick();
    }

    /// Records that `route` decided the query with `verdict`.
    pub fn record_decided(&mut self, route: &'static str, verdict: Verdict) {
        self.attempts.push(RouteAttempt {
            route,
            outcome: RouteOutcome::Decided(verdict),
        });
        self.tick();
    }

    /// Records that `route` declined for `reason`.
    pub fn record_declined(&mut self, route: &'static str, reason: DeclineReason) {
        self.attempts.push(RouteAttempt {
            route,
            outcome: RouteOutcome::Declined(reason),
        });
        self.tick();
    }

    /// Appends every attempt of `other` onto this trace, **preserving each
    /// attempt's own measured elapsed time** rather than re-timing it.
    ///
    /// This is how a completed dispatch [`RouteTrace`] (produced by
    /// [`crate::check_auto_explained`], which times itself from its own
    /// creation) is folded into the front door's attribution without either
    /// losing the per-route timing or charging the whole dispatch to a single
    /// segment. The clock is then restarted, so the next locally recorded
    /// attempt measures only the time after `other` finished — without this the
    /// following front-door stage would be charged the entire dispatch again.
    ///
    /// `features` is merged **first writer wins**, the same rule
    /// [`Self::record_features`] applies within one trace: if `self` already
    /// has a recorded construct set, `other`'s is discarded rather than
    /// overwriting it. This is what makes the outermost-scan guarantee
    /// survive a merge, not only a single dispatch — a SECOND
    /// genuinely-outermost dispatch absorbed later (the front door's
    /// post-dispatch second chances) must not silently replace the first
    /// scan the file's `features` column is supposed to name.
    /// A partial input makes the merged trace partial. Keep the earliest
    /// missing boundary and its sampled duration across subsequent merges.
    pub fn absorb(&mut self, other: &Self) {
        self.partial = self.partial.or(other.partial);
        self.attempts.extend_from_slice(&other.attempts);
        self.elapsed.extend_from_slice(&other.elapsed);
        self.last = Instant::now();
        if self.features.is_none() {
            self.features.clone_from(&other.features);
        }
    }

    /// How long the segment that no attempt accounts for has been open: the
    /// time since the most recent attempt was recorded, measured now.
    ///
    /// # Why a reader has to print this on a partial trace
    ///
    /// [`RouteTrace::bound_by`] maximises over RECORDED attempts, and an
    /// attempt is recorded when it FINISHES. On a trace sampled while the query
    /// is still running, the route that is actually consuming the budget has
    /// therefore contributed nothing to the comparison — so `bound_by` names
    /// the most expensive route that already returned, which can be a
    /// millisecond-scale probe on a file that has been running for half a
    /// minute. Measured 2026-09-08 on the one `QF_LRA` file in the blind
    /// population that took the watchdog path: `bound_by=dl-online bound_ms=20
    /// total_ms=26` on a 25,241 ms run. Every one of those numbers is correct
    /// and the conclusion a reader draws from them is wrong.
    ///
    /// This is the missing 25,215 ms. When it dominates
    /// [`RouteTrace::total_elapsed`], `bound_by` is not the answer to "where
    /// did the budget go" and the trace cannot say what is — but it can say
    /// that it cannot, which is the whole difference.
    ///
    /// On a COMPLETED trace this is the time since the final attempt returned,
    /// which is the reporting code itself and is near zero. It is reported only
    /// on the partial path for that reason.
    #[must_use]
    pub fn open_segment(&self) -> Duration {
        Instant::now().saturating_duration_since(self.last)
    }

    /// Closes the currently open segment, **removes** it from the running
    /// clock, and returns its duration. The caller now OWNS that duration and
    /// is obliged to charge it to exactly one attempt, via
    /// [`Self::record_result_with_elapsed`].
    ///
    /// # Why this exists (ADR-1906)
    ///
    /// A segment is charged to whoever records NEXT, so the order of the
    /// `record_*` calls fixes the attribution — and that holds only while every
    /// recorder records in the order it ran. The quantified ladder's terminal
    /// arm does not: it runs the full MBQI pass, then the full finite-model
    /// finder, and then records MBQI **last**, deliberately, so MBQI owns the
    /// trail's final word ([`Self::last`], printed as `last=`) instead of a
    /// declined probe. Under the plain model that charged MBQI's whole wall
    /// clock to `q:uf-fmf-full` and left `q:mbqi` reading 0 ms on every file.
    ///
    /// Timing attribution wants the record immediately after the pass;
    /// last-word attribution wants it last; recording at both points
    /// double-counts, because both records tick. This primitive resolves that
    /// by making the **cost** movable while the **verdict** stays where it
    /// belongs.
    ///
    /// # The obligation, and why the total is the guard
    ///
    /// This is a **move**, not a copy: the returned duration is no longer
    /// inside any future tick. That is what makes
    /// [`Self::total_elapsed`] invariant — every nanosecond is inside exactly
    /// one tick or inside exactly one taken segment, and a taken segment is
    /// re-attached exactly once. It is also the one failure mode this design
    /// admits that the old one could not have: a caller that takes a segment
    /// and then **drops** it silently loses time from the total. Any use of
    /// this method owes a test that pins the total.
    ///
    /// A consequence worth stating: `elapsed` stops being chronologically
    /// monotone with respect to `attempts` order wherever this is used.
    /// `elapsed()[i]` remains "attempt `i`'s own cost", which is all any
    /// consumer reads it as — [`Self::bound_by`] maximises, [`Self::total_elapsed`]
    /// sums, and the JSON renders per attempt — but the intervals are no longer
    /// in trail order.
    pub fn take_open_segment(&mut self) -> Duration {
        let now = Instant::now();
        let taken = now.saturating_duration_since(self.last);
        self.last = now;
        taken
    }

    /// Records `route`'s terminal [`CheckResult`] carrying a **caller-supplied**
    /// `elapsed` instead of ticking — the re-attachment half of
    /// [`Self::take_open_segment`], with which it forms one primitive pair.
    ///
    /// Deliberately does **not** tick: the segment that has been open since the
    /// last record stays open and is charged to whoever records next, exactly as
    /// it would have been. Ticking here as well would both discard `elapsed` and
    /// charge this attempt a near-zero interval, which is the defect being
    /// fixed.
    ///
    /// Passing an `elapsed` that did **not** come from [`Self::take_open_segment`]
    /// inflates [`Self::total_elapsed`] — the denominator every published clock
    /// share divides by. Use the pair together.
    pub fn record_result_with_elapsed(
        &mut self,
        route: &'static str,
        result: &CheckResult,
        elapsed: Duration,
    ) {
        let outcome = match result {
            CheckResult::Sat(_) => RouteOutcome::Decided(Verdict::Sat),
            CheckResult::Unsat => RouteOutcome::Decided(Verdict::Unsat),
            CheckResult::Unknown(reason) => {
                RouteOutcome::Declined(DeclineReason::from_unknown(reason))
            }
        };
        self.record_with_elapsed(route, outcome, elapsed);
    }

    /// Pushes `outcome` against `route` with a **caller-supplied** `elapsed`
    /// instead of ticking — the general form of
    /// [`Self::record_result_with_elapsed`], for a route whose outcome is not a
    /// [`CheckResult`] (a decline the route classified itself).
    ///
    /// Same contract: no tick, so the segment that is open stays open for the
    /// next recorder, and `elapsed` should have come from
    /// [`Self::take_open_segment`] or the total inflates.
    pub fn record_with_elapsed(
        &mut self,
        route: &'static str,
        outcome: RouteOutcome,
        elapsed: Duration,
    ) {
        self.attempts.push(RouteAttempt { route, outcome });
        self.elapsed.push(elapsed);
    }

    /// The route recorded most recently — the one after which
    /// [`RouteTrace::open_segment`] has been running.
    ///
    /// Not the route that is running: a trace only learns a route's name when
    /// the attempt is recorded, which happens on the way out. This names the
    /// boundary, and that is as much as the instrument honestly knows.
    #[must_use]
    pub fn last_recorded_route(&self) -> Option<&'static str> {
        self.attempts.last().map(|a| a.route)
    }

    /// The attempt that **decided** the query: the last recorded
    /// [`RouteOutcome::Decided`], with its index and its own elapsed time.
    /// `None` when nothing decided (the query came back `unknown`).
    ///
    /// The *last* decided entry rather than the first because the front door's
    /// second-chance ladder can legitimately re-decide: a route returns `sat`
    /// and a later gate confirms or replaces it. The final decisive entry is
    /// the one whose verdict was actually returned.
    #[must_use]
    pub fn decided_by(&self) -> Option<(usize, &RouteAttempt, Duration)> {
        self.attempts
            .iter()
            .enumerate()
            .rev()
            .find(|(_, a)| matches!(a.outcome, RouteOutcome::Decided(_)))
            .map(|(i, a)| (i, a, self.elapsed[i]))
    }

    /// The attempt that **bound** the query: the one that consumed the most
    /// wall-clock time, with its index and elapsed.
    ///
    /// # Why this is a different question from [`Self::last`]
    ///
    /// For an *undecided* file, "which route printed last" and "which route
    /// actually consumed the budget" are routinely different routes, and this
    /// repository has been wrong about the difference more than once: a census
    /// classified 403 files by the last route's message and was refuted on 67
    /// of 70 in two divisions; "23 admission declines" in another division
    /// turned out to be timeouts. The last entry is whichever cheap route
    /// happened to decline after the expensive one gave up — it is a *message*,
    /// not a *constraint*.
    ///
    /// The binding route is the one a portfolio would have to beat, so it is
    /// the one that decides whether more budget, a better route, or parallelism
    /// is the fix. `None` for an empty trace.
    #[must_use]
    pub fn bound_by(&self) -> Option<(usize, &RouteAttempt, Duration)> {
        // `max_by_key` returns the LAST maximum on ties, which is the right
        // tie-break here: among equally expensive segments the later one is
        // the closer cause of the budget running out.
        let (index, elapsed) = self
            .elapsed
            .iter()
            .copied()
            .enumerate()
            .max_by_key(|(_, d)| *d)?;
        Some((index, &self.attempts[index], elapsed))
    }

    /// Records the terminal outcome derived from a [`CheckResult`]: a `Decided`
    /// entry for `Sat`/`Unsat`, or a `Declined(Incomplete/Budget)` entry that
    /// preserves the `Unknown` reason. This is the single sink that closes a
    /// trace once a route's [`CheckResult`] is in hand, keeping the last entry
    /// consistent with the overall verdict.
    pub fn record_result(&mut self, route: &'static str, result: &CheckResult) {
        match result {
            CheckResult::Sat(_) => self.record_decided(route, Verdict::Sat),
            CheckResult::Unsat => self.record_decided(route, Verdict::Unsat),
            CheckResult::Unknown(reason) => {
                self.record_declined(route, DeclineReason::from_unknown(reason));
            }
        }
    }
}

impl core::fmt::Display for RouteTrace {
    /// Prints the ordered trail, one `route: outcome` per line.
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        for (i, attempt) in self.attempts.iter().enumerate() {
            if i > 0 {
                writeln!(f)?;
            }
            write!(f, "{attempt}")?;
        }
        Ok(())
    }
}

/// Schema version of [`RouteTrace::to_json`]'s output. Bump on any field
/// rename/removal so a consumer can reject a rendering it does not understand.
///
/// # Why 2 (ADR-2101)
///
/// Version 2 added the top-level `partial` member. Adding a member is not a
/// rename or a removal, so by the rule above this did not have to bump — and
/// bumping is nevertheless the whole point. Without it a reader cannot tell a
/// v1 object (completeness ABSENT, and therefore unknown) from a v2 object
/// that says `"partial":false`. Treating the first as the second is precisely
/// how ADR-2075's twelve partial files were swept into an aggregate that
/// thought it had totals. The version is what lets the shared reader say "this
/// artifact predates the field" instead of guessing `false`.
///
/// # Why 3 (ADR-2105)
///
/// Two members added, same "adding is not a rename, bump anyway" rule as
/// version 2's own justification — a reader has to be able to say "this
/// artifact predates the field" rather than reading an absence as a stated
/// negative:
///
/// * a per-attempt `"name"` member on a `declined` outcome whose reason
///   carries a typed detail (`UnsupportedDetail`/`Budget`/`VerifierRejected`,
///   ADR-2104) — the exhaustive variant name beside the free-text `detail`
///   that already existed, so `scripts/outcome_ledger.py`'s `decline_names`
///   column (added in schema 2 of the *ledger's own* TSV, ADR-2102, and empty
///   on every row until this landed) has something to read;
/// * a top-level `"features"` member: the construct set of the first
///   genuinely-outermost query the quantifier-free dispatch ladder scanned
///   (ADR-2102's `features` ledger column), now recorded ON the trace instead
///   of in a process-global `static` — "the trace is the API, the prose is a
///   rendering" (ADR-2101), applied to the one field that had not yet moved.
pub const ROUTE_TRACE_JSON_SCHEMA_VERSION: u32 = 3;

/// Appends `value` to `out` as a JSON string literal, escaping per RFC 8259.
///
/// Non-ASCII scalar values pass through unescaped (they are already valid UTF-8
/// JSON); only `"`, `\`, and the C0 controls need transformation.
///
/// This is public so a consumer embedding [`RouteTrace::to_json`] inside a
/// larger artifact (a bench record, a JSONL line) escapes its *own* fields with
/// the same tested routine instead of hand-rolling a second one that drifts.
/// A subtly different escaper is how an artifact silently becomes invalid JSON.
pub fn push_json_string(out: &mut String, value: &str) {
    out.push('"');
    for ch in value.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => {
                // `write!` into the buffer rather than allocating a temporary
                // `format!` string per control character.
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

/// The stable wire name of an [`UnknownKind`].
///
/// [`UnknownKind`] is `#[non_exhaustive]`, so the wildcard arm is required; an
/// unrecognised kind renders as `"other"` rather than failing, because this is
/// telemetry and must never be able to abort a solve.
fn unknown_kind_str(kind: UnknownKind) -> &'static str {
    match kind {
        UnknownKind::Timeout => "timeout",
        UnknownKind::ResourceLimit => "resource-limit",
        UnknownKind::MemoryLimit => "memory-limit",
        UnknownKind::NodeBudget => "node-budget",
        UnknownKind::EncodingBudget => "encoding-budget",
        UnknownKind::Incomplete => "incomplete",
        _ => "other",
    }
}

impl RouteTrace {
    /// Renders the trace as a single-line, deterministic JSON object.
    ///
    /// This is the persistence form consumed by `axeyum-bench` artifacts and by
    /// the bridge-catalogue replay validator, which needs the observed dispatch
    /// order as data rather than as `Display` prose.
    ///
    /// # Determinism
    ///
    /// The output is a pure function of the recorded attempts: field order is
    /// fixed by construction, attempts keep dispatch order, and no map is
    /// iterated. Two runs that record the same attempts render byte-identical
    /// text, which is what makes the rendering usable in a golden test.
    ///
    /// # Schema
    ///
    /// ```text
    /// {"schema_version":3,"partial":false,"features":"Int|Real","attempts":[
    ///   {"route":"probe","outcome":"probe","detail":"…"},
    ///   {"route":"qf-bv","outcome":"decided","verdict":"unsat"},
    ///   {"route":"nra-real-root","outcome":"declined","reason":"not-applicable"},
    ///   {"route":"lia-simplex","outcome":"declined","reason":"budget",
    ///    "name":"nia-relaxation-slice-expired","detail":"…"},
    ///   {"route":"euf-online","outcome":"declined","reason":"incomplete",
    ///    "kind":"incomplete","detail":"…"}
    /// ]}
    /// ```
    ///
    /// `detail` is present exactly when the variant carries one; `kind` only on
    /// `incomplete`, where it preserves the original [`UnknownKind`]
    /// classification; `name` only on the three typed-detail declines
    /// (`unsupported`/`budget`/`verifier-rejected` carrying a
    /// [`UnsupportedDetail`]/[`Budget`]/[`VerifierRejected`] payload,
    /// ADR-2104) — the exhaustive variant name beside the free-text `detail`.
    /// The top-level `features` member is present exactly when
    /// [`Self::features`] is `Some` (ADR-2105).
    #[must_use]
    pub fn to_json(&self) -> String {
        self.render_json(false)
    }

    /// Renders the trace exactly like [`Self::to_json`], with one addition:
    /// each attempt object carries an extra `"elapsed_ns"` member giving that
    /// attempt's [`Self::elapsed`] entry as whole nanoseconds.
    ///
    /// This is the opt-in serializer the timing feature adds. [`Self::to_json`]
    /// is left byte-for-byte unchanged by design (see the `RouteTrace` struct
    /// docs and `tests/route_trace.rs`) precisely so every existing consumer —
    /// golden tests, committed bench artifacts, the bridge-catalogue replay
    /// validator — keeps parsing the schema it already expects. A caller that
    /// wants to see where a declined route's time went (`explain_corpus`,
    /// `smtcomp_cli`'s trace output) opts in explicitly by calling this method
    /// instead.
    ///
    /// # Schema
    ///
    /// ```text
    /// {"schema_version":3,"partial":false,"features":"none","attempts":[
    ///   {"route":"probe","outcome":"probe","detail":"…","elapsed_ns":1200},
    ///   {"route":"qf-bv","outcome":"decided","verdict":"unsat","elapsed_ns":48200000}
    /// ]}
    /// ```
    #[must_use]
    pub fn to_json_with_timing(&self) -> String {
        self.render_json(true)
    }

    fn render_json(&self, include_timing: bool) -> String {
        let per_attempt_capacity = if include_timing { 96 } else { 64 };
        let mut out = String::with_capacity(64 + self.attempts.len() * per_attempt_capacity);
        out.push_str("{\"schema_version\":");
        out.push_str(&ROUTE_TRACE_JSON_SCHEMA_VERSION.to_string());
        // Completeness, ALWAYS present, immediately after the version: a
        // consumer that reads the object at all reads this, which is the one
        // property the prose prefix could not give it. `in_flight_after` /
        // `open_segment_ns` follow only on a partial reading, the same
        // "present exactly when there is something to say" rule `detail`
        // follows on an attempt.
        match &self.partial {
            None => out.push_str(",\"partial\":false"),
            Some(reading) => {
                out.push_str(",\"partial\":true,\"in_flight_after\":");
                match reading.in_flight_after {
                    Some(route) => push_json_string(&mut out, route),
                    None => out.push_str("null"),
                }
                out.push_str(",\"open_segment_ns\":");
                out.push_str(&reading.open_segment.as_nanos().to_string());
            }
        }
        // `features`, present exactly when a genuinely-outermost dispatch has
        // recorded one (ADR-2105) — same "present exactly when there is
        // something to say" rule `detail` follows on an attempt. Absence means
        // no such dispatch reached the quantifier-free ladder in this trace's
        // lifetime, which the CLI renders as `not-dispatched`; `"none"` is a
        // real, different answer (the scan ran and found no construct).
        if let Some(features) = &self.features {
            out.push_str(",\"features\":");
            push_json_string(&mut out, features);
        }
        out.push_str(",\"attempts\":[");
        for (i, attempt) in self.attempts.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"route\":");
            push_json_string(&mut out, attempt.route);
            match &attempt.outcome {
                RouteOutcome::Probe(detail) => {
                    out.push_str(",\"outcome\":\"probe\",\"detail\":");
                    push_json_string(&mut out, detail);
                }
                RouteOutcome::Decided(verdict) => {
                    out.push_str(",\"outcome\":\"decided\",\"verdict\":");
                    push_json_string(
                        &mut out,
                        match verdict {
                            Verdict::Sat => "sat",
                            Verdict::Unsat => "unsat",
                        },
                    );
                }
                RouteOutcome::Declined(reason) => {
                    out.push_str(",\"outcome\":\"declined\",\"reason\":");
                    match reason {
                        DeclineReason::Unsupported => {
                            push_json_string(&mut out, "unsupported");
                        }
                        DeclineReason::UnsupportedDetail(detail) => {
                            push_json_string(&mut out, "unsupported");
                            out.push_str(",\"name\":");
                            push_json_string(&mut out, detail.name());
                            out.push_str(",\"detail\":");
                            push_json_string(&mut out, &detail.to_string());
                        }
                        DeclineReason::NotApplicable => {
                            push_json_string(&mut out, "not-applicable");
                        }
                        DeclineReason::Budget(detail) => {
                            push_json_string(&mut out, "budget");
                            out.push_str(",\"name\":");
                            push_json_string(&mut out, detail.name());
                            out.push_str(",\"detail\":");
                            push_json_string(&mut out, &detail.to_string());
                        }
                        DeclineReason::Incomplete(unknown) => {
                            push_json_string(&mut out, "incomplete");
                            out.push_str(",\"kind\":");
                            push_json_string(&mut out, unknown_kind_str(unknown.kind));
                            out.push_str(",\"detail\":");
                            push_json_string(&mut out, &unknown.detail);
                        }
                        DeclineReason::VerifierRejected(detail) => {
                            push_json_string(&mut out, "verifier-rejected");
                            out.push_str(",\"name\":");
                            push_json_string(&mut out, detail.name());
                            out.push_str(",\"detail\":");
                            push_json_string(&mut out, &detail.to_string());
                        }
                    }
                }
            }
            if include_timing {
                out.push_str(",\"elapsed_ns\":");
                out.push_str(&self.elapsed[i].as_nanos().to_string());
            }
            out.push('}');
        }
        out.push_str("]}");
        out
    }
}

/// An optional route-trace recorder threaded through the dispatch.
///
/// The auto-dispatcher takes a `Recorder` so the *same* code path serves both
/// [`crate::check_auto`] (no recorder) and [`crate::check_auto_explained`] (a
/// recorder). The methods are no-ops when the recorder is absent, so threading
/// one in never changes a branch condition — the verdict-invariance guarantee.
pub(crate) type Recorder<'a> = Option<&'a mut RouteTrace>;

/// Records `f` against an optional recorder, doing nothing when absent.
pub(crate) fn with_recorder(rec: &mut Recorder<'_>, f: impl FnOnce(&mut RouteTrace)) {
    if let Some(trace) = rec.as_deref_mut() {
        f(trace);
        mirror_dispatch_progress(trace);
    }
}

/// Mirrors the front-door attribution with the dispatch's IN-PROGRESS trail
/// merged in, for a reader on another thread.
///
/// The dispatch ladder records into a local [`RouteTrace`] and only hands it to
/// this thread's attribution when it returns ([`absorb_dispatch_trace`]). A
/// query killed by a watchdog *inside* the ladder therefore mirrored only the
/// stages that ran before it — a trail with one `fd:parse` entry, whose
/// `bound_by` is `fd:parse` and is not the route that was actually eating the
/// budget. That is the exact failure mode ADR-1760 exists to prevent, since
/// `bound_by` is the field that matters on an undecided file.
///
/// Merged onto a CLONE, so the thread-local attribution is untouched and the
/// eventual `absorb_dispatch_trace` still produces the authoritative trail.
/// Only the outermost dispatch mirrors, matching what `absorb` publishes:
/// `check_auto` is called from inside a dozen routes, and a nested solve's
/// ladder is internal detail of the route that made it, not a top-level
/// attribution.
///
/// Costs one `Cell<bool>` read per recorded attempt with no board installed,
/// and dispatch attempts are counted in the tens per query, never in the loop.
fn mirror_dispatch_progress(dispatch: &RouteTrace) {
    if !attribution_collecting()
        || !crate::live_instruments::installed()
        || DISPATCH_DEPTH.with(core::cell::Cell::get) > 1
    {
        return;
    }
    let merged = ATTRIBUTION.with(|a| {
        a.try_borrow().ok().map(|attribution| {
            let mut merged = attribution.clone();
            merged.absorb(dispatch);
            merged
        })
    });
    if let Some(merged) = merged {
        crate::live_instruments::publish_live(
            crate::live_instruments::instrument::ROUTE,
            merged,
            crate::live_instruments::Sampled::InFlight,
        );
    }
}

// ---------------------------------------------------------------------------
// Front-door route attribution (ADR-1760)
// ---------------------------------------------------------------------------

/// Labels for the stages the **front door** (`crate::solve_smtlib` and friends)
/// runs that are *not* inside [`crate::check_auto`]'s dispatch ladder.
///
/// # Why this exists at all
///
/// [`RouteTrace`] was only ever reachable through [`crate::check_auto_explained`],
/// which decides the *flat assertion view* of a script. The shipped front door
/// does considerably more than that: a word-only source fallback, an FP prefix
/// fold, a source-level string ladder, a `StringGate` confirmation, and seven
/// post-dispatch string second chances all sit **outside** `check_auto` and can
/// each supply the file's verdict on their own. That is why `explain_corpus`
/// (which classifies from the flat view) disagrees with the front door on 134
/// of 397 benchmarks — the two are not running the same decision procedure.
///
/// So attributing "which route decided this file" *from the front door* needs
/// entries for these stages as well as for the dispatch ladder. The labels are
/// `&'static str` for the same reason the dispatch route labels are: a closed,
/// deterministic vocabulary, not free text. They are `fd:`-prefixed so a
/// consumer can tell a front-door stage from a dispatch route by inspection.
pub mod front_door_stage {
    /// Script ingest (parse). Recorded so a file whose whole budget went to
    /// parsing is attributed to parsing rather than to whichever route printed
    /// last.
    pub const PARSE: &str = super::Route::FdParse.as_str();
    /// The source-first word-only parse fallback (`decide_word_only`).
    pub const WORD_ONLY_FALLBACK: &str = super::Route::FdWordOnlyFallback.as_str();
    /// The source-level FP prefix monotonic fold.
    pub const SOURCE_FP_PREFIX: &str = super::Route::FdSourceFpPrefix.as_str();
    /// The source-level string route ladder, given first refusal ahead of the
    /// bounded encoding.
    pub const SOURCE_STRING: &str = super::Route::FdSourceString.as_str();
    /// The flat auto-dispatch (`crate::check_auto`) seen as one front-door
    /// stage. Recorded only when the dispatch produced no attempts of its own,
    /// so the stage is never double-counted against its own route entries.
    pub const DISPATCH: &str = super::Route::FdDispatch.as_str();
    /// The `StringGate` confirmation applied to the flat dispatch's verdict.
    pub const STRING_GATE: &str = super::Route::FdStringGate.as_str();
    /// The source-level semantic-unsat upgrade.
    pub const SOURCE_STRING_SEMANTIC_UNSAT: &str =
        super::Route::FdSourceStringSemanticUnsat.as_str();
    /// The flat word-equation second chance.
    pub const WORD_ROUTE: &str = super::Route::FdWordRoute.as_str();
    /// The online CDCL(T) string second chance.
    pub const ONLINE_STRING: &str = super::Route::FdOnlineString.as_str();
    /// The regex-membership second chance.
    pub const MEMBERSHIP: &str = super::Route::FdMembership.as_str();
    /// The lexicographic-order second chance.
    pub const LEX_ORDER: &str = super::Route::FdLexOrder.as_str();
    /// The length-to-LIA second chance.
    pub const LENGTH_LIA: &str = super::Route::FdLengthLia.as_str();
    /// The bounded concrete source-witness probe.
    pub const SOURCE_STRING_SAT_PROBE: &str = super::Route::FdSourceStringSatProbe.as_str();
    /// The bounded-completeness `unknown` -> `unsat` upgrade.
    pub const BOUNDED_COMPLETENESS_UNSAT: &str = super::Route::FdBoundedCompletenessUnsat.as_str();
}

/// Labels for the rungs of the **quantified ladder** (`crate::solve`).
///
/// # Why this exists
///
/// [`crate::solve`] is the front door for a *quantified* query, and it is a
/// ladder of its own: a ground-subset refutation, checked fast paths,
/// skolemization, valid-/vacuous-universal elimination, an equality partition,
/// an unsatisfiable-universal detector, Fourier-Motzkin, a `∀∃` witness search,
/// finite expansion, two finite-model-finding rungs, MBQI, an e-graph refuter,
/// and ℕ-induction. Until 2026-09-09 **not one of them recorded anything**:
/// they reported to stderr under `AXEYUM_QTRACE` and nowhere else.
///
/// The consequence was not a missing trace but a *wrong* one. Most of these
/// rungs decide their own sub-queries through [`crate::check_auto`], and each
/// such call was, on the attribution's own accounting, an OUTERMOST dispatch
/// (`solve` is not itself `check_auto`, so `DISPATCH_DEPTH` was still zero).
/// So a quantified file's attribution was the concatenation of every
/// speculative sub-solve's QF route trail, and
/// [`RouteTrace::decided_by`] named whichever QF route last said `sat`/`unsat`
/// inside one of those probes. Measured on the twelve `uflia_induction`
/// corpus files before this change: nine were attributed to `uf-arithmetic`,
/// `lia-dpll`, `uf-arith-online` or `qf-bv`, and on six of them the named
/// route's recorded verdict was `sat` while the file's verdict was `unknown` —
/// a route that did not decide the file, reporting a verdict the file does not
/// have.
///
/// The labels are `q:`-prefixed for the same reason the front-door stages are
/// `fd:`-prefixed: a closed, deterministic vocabulary a consumer can classify
/// by inspection.
pub mod quant_rung {
    /// Ground-subset refutation of the quantified query.
    pub const GROUND_SUBSET: &str = super::Route::QGroundSubset.as_str();
    /// Boolean-skeleton refutation: every maximal quantified subformula
    /// replaced by an opaque atom, and the abstraction refuted on its own.
    /// Distinct from [`GROUND_SUBSET`], which DROPS whole conjuncts that
    /// contain a quantifier and so cannot see a refutation living inside one
    /// (ADR-2025).
    pub const BOOL_SKELETON: &str = super::Route::QBoolSkeleton.as_str();
    /// The checked quantified fast paths (`checked_quantified_fast_path`).
    pub const CHECKED_FAST_PATH: &str = super::Route::QCheckedFastPath.as_str();
    /// Top-level existential skolemization left a quantifier-free residual,
    /// decided by the ordinary QF dispatch.
    pub const SKOLEM_QF: &str = super::Route::QSkolemQf.as_str();
    /// Valid-universal elimination left a quantifier-free residual.
    pub const VALID_UNIVERSAL_QF: &str = super::Route::QValidUniversalQf.as_str();
    /// Vacuous-universal elimination left a quantifier-free residual.
    pub const VACUOUS_UNIVERSAL_QF: &str = super::Route::QVacuousUniversalQf.as_str();
    /// The exact finite equality-partition refutation (ADR-0101).
    pub const EQ_PARTITION: &str = super::Route::QEqPartition.as_str();
    /// The always-false single-atom universal detector.
    pub const UNSAT_UNIVERSAL: &str = super::Route::QUnsatUniversal.as_str();
    /// Fourier-Motzkin universal elimination — an outright `unsat`, or a
    /// rewrite that left a quantifier-free residual.
    pub const FOURIER_MOTZKIN: &str = super::Route::QFourierMotzkin.as_str();
    /// Bounded `∀∃` Skolem-witness synthesis.
    pub const FORALL_EXISTS_WITNESS: &str = super::Route::QForallExistsWitness.as_str();
    /// Finite quantifier expansion.
    pub const FINITE_EXPANSION: &str = super::Route::QFiniteExpansion.as_str();
    /// The bounded pure-UF finite-model-finding probe.
    pub const UF_FMF_PROBE: &str = super::Route::QUfFmfProbe.as_str();
    /// The bounded first-refusal MBQI rung.
    pub const MBQI_QUICK: &str = super::Route::QMbqiQuick.as_str();
    /// The e-graph instantiation refuter.
    pub const EGRAPH: &str = super::Route::QEgraph.as_str();
    /// The full MBQI pass.
    pub const MBQI: &str = super::Route::QMbqi.as_str();
    /// The full pure-UF finite-model finder.
    pub const UF_FMF_FULL: &str = super::Route::QUfFmfFull.as_str();
    /// ℕ-induction over a guarded negated universal.
    pub const NAT_INDUCTION: &str = super::Route::QNatInduction.as_str();
    /// The ladder ran out of wall-clock budget at the named stage.
    pub const TIMEOUT: &str = super::Route::QTimeout.as_str();

    /// Every label in this module, for a test that must derive the vocabulary
    /// from the authority rather than from a maintainer's memory.
    pub const ALL: &[&str] = &[
        GROUND_SUBSET,
        BOOL_SKELETON,
        CHECKED_FAST_PATH,
        SKOLEM_QF,
        VALID_UNIVERSAL_QF,
        VACUOUS_UNIVERSAL_QF,
        EQ_PARTITION,
        UNSAT_UNIVERSAL,
        FOURIER_MOTZKIN,
        FORALL_EXISTS_WITNESS,
        FINITE_EXPANSION,
        UF_FMF_PROBE,
        MBQI_QUICK,
        EGRAPH,
        MBQI,
        UF_FMF_FULL,
        NAT_INDUCTION,
        TIMEOUT,
    ];
}

std::thread_local! {
    /// Whether front-door route attribution is being collected on this thread.
    /// A single `Cell<bool>` read is the entire cost on the default path.
    static COLLECT_ATTRIBUTION: core::cell::Cell<bool> =
        const { core::cell::Cell::new(false) };
    /// The attribution accumulated since the active [`RouteAttributionGuard`]
    /// (or the most recently dropped one) was created.
    static ATTRIBUTION: core::cell::RefCell<RouteTrace> =
        core::cell::RefCell::new(RouteTrace::new());
    static COLLECTIONS: core::cell::RefCell<Vec<CollectionFrame>> =
        const { core::cell::RefCell::new(Vec::new()) };
    /// Re-entrancy depth of [`crate::check_auto`] while collecting. Only the
    /// OUTERMOST dispatch publishes its trace: `check_auto` is called from
    /// inside a dozen routes (IMC, PDR, quantifier instantiation, the
    /// conjunct/disjunct refuters, the finite-domain splitter, ...), and those
    /// nested solves are internal detail of the route that made them, not
    /// top-level dispatch decisions. Without this a single file's attribution
    /// is dominated by whichever route recursed the most.
    static DISPATCH_DEPTH: core::cell::Cell<u32> = const { core::cell::Cell::new(0) };
}

/// Whether route attribution is currently enabled on this thread.
///
/// Every recording site is gated on this, so with collection off the added
/// cost is one thread-local `Cell<bool>` read per site — no clock read, no
/// allocation. Same convention as `crate::FrontDoorStatsGuard` and
/// `crate::BvLayerStatsGuard`.
#[must_use]
pub fn attribution_collecting() -> bool {
    COLLECT_ATTRIBUTION.with(core::cell::Cell::get)
}

/// Enables front-door route attribution on this thread for the lifetime of the
/// returned guard, restoring the previous setting on drop and clearing the
/// accumulator on `enable()` — the same shape as `crate::FrontDoorStatsGuard`,
/// `crate::BvLayerStatsGuard` and `crate::DlOnlineStatsGuard`. That is
/// deliberate: `smtcomp_cli` composes all of them from the one existing
/// `--trace` flag, with no new CLI surface.
///
/// # Verdict invariance
///
/// Enabling this guard cannot change a verdict. On the dispatch side it
/// switches [`crate::check_auto`] to obtain its result from
/// [`crate::check_auto_explained`] — and those two returning the same verdict
/// for every query is the invariant this module already exists to uphold,
/// pinned by `tests/route_trace.rs`. On the front-door side every recording
/// site is a statement-level side effect between two existing stages; none
/// appears in a branch condition. `tests/route_attribution.rs` pins the
/// end-to-end property directly: the front door returns the identical verdict
/// with the guard on and off, over a corpus.
///
/// Dropping this guard restores thread-local state on its installing thread.
///
/// ```compile_fail,E0277
/// fn transferable<T: Send>() {}
/// transferable::<axeyum_solver::RouteAttributionGuard>();
/// ```
pub struct RouteAttributionGuard(usize, core::marker::PhantomData<*const ()>);

struct CollectionFrame {
    active: bool,
    previous: Option<(RouteTrace, u32)>,
}

impl RouteAttributionGuard {
    /// Enables collection for the lifetime of the returned guard.
    #[must_use]
    pub fn enable() -> Self {
        let nested = COLLECT_ATTRIBUTION.with(|c| c.replace(true));
        let trace = ATTRIBUTION.with(core::cell::RefCell::take);
        let depth = DISPATCH_DEPTH.with(|d| d.replace(0));
        let index = COLLECTIONS.with(|frames| {
            let mut frames = frames.borrow_mut();
            frames.push(CollectionFrame {
                active: true,
                previous: nested.then_some((trace, depth)),
            });
            frames.len() - 1
        });
        RouteAttributionGuard(index, core::marker::PhantomData)
    }
}

impl Drop for RouteAttributionGuard {
    fn drop(&mut self) {
        COLLECTIONS.with(|frames| {
            let mut frames = frames.borrow_mut();
            frames[self.0].active = false;
            while frames.last().is_some_and(|frame| !frame.active) {
                if let Some((trace, depth)) = frames.pop().and_then(|frame| frame.previous) {
                    ATTRIBUTION.with(|a| *a.borrow_mut() = trace);
                    DISPATCH_DEPTH.with(|d| d.set(depth));
                }
            }
            COLLECT_ATTRIBUTION.with(|c| c.set(!frames.is_empty()));
        });
    }
}

/// The [`RouteTrace`] accumulated on this thread since the active
/// [`RouteAttributionGuard`] was created. A nested guard has its own trace.
/// Read it before dropping that guard, which restores the enclosing trace.
///
/// The outermost trace remains readable after its guard drops. The intended use
/// is to read this right after a guarded `solve_smtlib` call returns and the
/// guard has already dropped, exactly like `crate::last_front_door_stats`.
///
/// An empty trace means collection was never enabled — a front-door call that
/// ran at all records at least its parse stage.
#[must_use]
pub fn last_route_attribution() -> RouteTrace {
    ATTRIBUTION.with(|a| a.borrow().clone())
}

/// Records one front-door stage attempt, if collection is on. A no-op
/// otherwise, with no clock read and no allocation.
///
/// `try_borrow_mut` rather than `borrow_mut` because this is telemetry: a
/// re-entrant record (which no current call path produces) must drop the entry,
/// never panic mid-solve.
pub(crate) fn record_front_door(route: &'static str, outcome: RouteOutcome) {
    if !attribution_collecting() {
        return;
    }
    ATTRIBUTION.with(|a| {
        if let Ok(mut trace) = a.try_borrow_mut() {
            trace.attempts.push(RouteAttempt { route, outcome });
            trace.tick();
        }
    });
    mirror_attribution();
}

/// Copies this thread's attribution onto the cross-thread board
/// (`crate::live_instruments`), so a watchdog firing on another thread can
/// still say which routes ran and which one was consuming the budget.
///
/// Always `InFlight`: the trail is appended to as the front door proceeds, so
/// a reading is by construction a prefix — the elapsed time of the attempt
/// currently running is not in it, and `bound_by` may still change.
///
/// A no-op with no board installed, and reached only from a site already gated
/// on [`attribution_collecting`], so a default run neither clones the trace nor
/// tests anything extra.
fn mirror_attribution() {
    if !crate::live_instruments::installed() {
        return;
    }
    let trace = ATTRIBUTION.with(|a| a.try_borrow().ok().map(|t| t.clone()));
    if let Some(trace) = trace {
        crate::live_instruments::publish_live(
            crate::live_instruments::instrument::ROUTE,
            trace,
            crate::live_instruments::Sampled::InFlight,
        );
    }
}

/// Gate sub-solves are residual even when the input was already unknown.
pub(crate) fn record_gate_miss() {
    if !attribution_collecting() {
        return;
    }
    ATTRIBUTION.with(|a| {
        if let Ok(mut trace) = a.try_borrow_mut() {
            trace.demote_residual_decisions(front_door_stage::PARSE);
        }
    });
    record_front_door(
        front_door_stage::STRING_GATE,
        RouteOutcome::Probe("no source verdict".into()),
    );
}

/// Records a front-door stage's [`CheckResult`], if collection is on: a
/// `Decided` entry for `sat`/`unsat`, a `Declined` entry preserving the
/// `Unknown` reason.
pub(crate) fn record_front_door_result(route: &'static str, result: &CheckResult) {
    if !attribution_collecting() {
        return;
    }
    ATTRIBUTION.with(|a| {
        if let Ok(mut trace) = a.try_borrow_mut() {
            // A string gate can withdraw a bounded refutation or run
            // auxiliary relaxation queries. Only its source result counts.
            if route == front_door_stage::STRING_GATE {
                trace.demote_residual_decisions(front_door_stage::PARSE);
            } else if matches!(result, CheckResult::Unknown(_))
                && matches!(
                    route,
                    quant_rung::SKOLEM_QF
                        | quant_rung::VALID_UNIVERSAL_QF
                        | quant_rung::VACUOUS_UNIVERSAL_QF
                )
            {
                trace.demote_residual_decisions(route);
            }
            trace.record_result(route, result);
        }
    });
    mirror_attribution();
}

/// Appends a completed dispatch [`RouteTrace`] into this thread's attribution,
/// preserving each attempt's own measured elapsed time.
pub(crate) fn absorb_dispatch_trace(dispatch: &RouteTrace) {
    if !attribution_collecting() {
        return;
    }
    ATTRIBUTION.with(|a| {
        if let Ok(mut trace) = a.try_borrow_mut() {
            trace.absorb(dispatch);
        }
    });
    mirror_attribution();
}

/// Runs `f` as the outermost dispatch if attribution is on and no dispatch is
/// already in progress on this thread, handing it `true`; otherwise hands it
/// `false`. The depth counter is restored even if `f` returns early or unwinds.
///
/// This is what keeps nested [`crate::check_auto`] calls (a route solving a
/// sub-query) out of the top-level attribution.
pub(crate) fn with_outermost_dispatch<R>(f: impl FnOnce(bool) -> R) -> R {
    if !attribution_collecting() {
        return f(false);
    }
    let outermost = DISPATCH_DEPTH.with(|d| {
        let depth = d.get();
        d.set(depth + 1);
        depth == 0
    });
    let _depth = DepthGuard;
    f(outermost)
}

/// Decrements [`DISPATCH_DEPTH`] on drop, so the depth is restored even if the
/// dispatch returns early or unwinds. Declared at module scope rather than
/// inside [`with_outermost_dispatch`] because an item after a statement reads
/// as if it were scoped to the branch above it, and it is not.
struct DepthGuard;

impl Drop for DepthGuard {
    fn drop(&mut self) {
        DISPATCH_DEPTH.with(|d| d.set(d.get().saturating_sub(1)));
    }
}

/// Marks the enclosing region as being *inside* a dispatch, so any
/// [`crate::check_auto`] called from it is not treated as the outermost one and
/// does not publish its route trail into the attribution.
///
/// # Why the quantified ladder needs this
///
/// [`with_outermost_dispatch`] keeps a route's *nested* `check_auto` out of the
/// attribution, and it works because those calls really are nested inside a
/// `check_auto` frame. The quantified ladder in [`crate::solve`] is not: it sits
/// *above* `check_auto`, and every speculative sub-solve it makes — the
/// valid-universal validity checks, the `∀∃` witness validation, MBQI's ground
/// rounds, ℕ-induction's base and step queries — therefore entered at depth
/// zero and published as if it had decided the file. Arming this guard for the
/// span of the quantified ladder makes those sub-solves nested in fact as well
/// as in intent.
///
/// The guard is a no-op (no thread-local write at all) when attribution is not
/// being collected, which is every default run.
///
/// # Verdict invariance
///
/// This changes nothing but which telemetry entries are kept. The depth counter
/// is read by exactly one site ([`with_outermost_dispatch`]) whose only effect
/// is whether [`crate::check_auto`] takes its result from
/// [`crate::check_auto_explained`] — and those two agree on every verdict, which
/// is the invariant this module exists to uphold.
pub(crate) struct NestedDispatchGuard(bool);

impl NestedDispatchGuard {
    /// Arms the guard when `armed` is true *and* attribution is being
    /// collected. A disarmed guard touches no thread-local state on drop.
    pub(crate) fn arm_if(armed: bool) -> Self {
        if !armed || !attribution_collecting() {
            return NestedDispatchGuard(false);
        }
        DISPATCH_DEPTH.with(|d| d.set(d.get() + 1));
        NestedDispatchGuard(true)
    }

    /// Restores the depth immediately rather than on drop.
    ///
    /// Used where the quantified ladder stops being speculative and hands a
    /// quantifier-free residual to [`crate::check_auto`] as the *whole* answer:
    /// that dispatch is a genuine outermost one and should publish its route
    /// trail, so the rung takes the guard off before making it. Idempotent.
    pub(crate) fn disarm(&mut self) {
        if self.0 {
            DISPATCH_DEPTH.with(|d| d.set(d.get().saturating_sub(1)));
            self.0 = false;
        }
    }
}

impl Drop for NestedDispatchGuard {
    fn drop(&mut self) {
        if self.0 {
            DISPATCH_DEPTH.with(|d| d.set(d.get().saturating_sub(1)));
        }
    }
}

/// Records one quantified-ladder rung's [`CheckResult`] into this thread's
/// attribution, if it is being collected.
///
/// The ladder is a stage sequence in exactly the sense the front door's is, so
/// this deliberately writes into the same accumulator through the same sink
/// rather than introducing a second mechanism; only the label vocabulary
/// ([`quant_rung`]) differs.
pub(crate) fn record_quant_rung_result(route: &'static str, result: &CheckResult) {
    record_front_door_result(route, result);
}

/// Records that a quantified-ladder rung ran and declined, so the trail shows
/// the ladder and not only its last step.
pub(crate) fn record_quant_rung_declined(route: &'static str, reason: DeclineReason) {
    record_front_door(route, RouteOutcome::Declined(reason));
}

/// Closes and **takes** the attribution's currently open segment, returning its
/// duration — [`RouteTrace::take_open_segment`] applied to this thread's
/// accumulator.
///
/// `Duration::ZERO` when attribution is not being collected, with no clock read
/// at all, so a default run pays one `Cell<bool>` test. The caller is obliged to
/// charge the returned duration to exactly one attempt via
/// [`record_quant_rung_result_with_elapsed`]; dropping it loses the time from
/// [`RouteTrace::total_elapsed`]. See ADR-1906.
pub(crate) fn take_attribution_open_segment() -> Duration {
    if !attribution_collecting() {
        return Duration::ZERO;
    }
    ATTRIBUTION.with(|a| {
        a.try_borrow_mut()
            .map_or(Duration::ZERO, |mut trace| trace.take_open_segment())
    })
}

/// Records a quantified-ladder rung's [`CheckResult`] carrying a
/// caller-measured `elapsed` — the re-attachment half of
/// [`take_attribution_open_segment`].
///
/// This is what lets a rung keep the trail's **last word** while still being
/// charged its **own** wall clock, which the plain sink cannot do when the rung
/// runs before the record that follows it. See ADR-1906.
pub(crate) fn record_quant_rung_result_with_elapsed(
    route: &'static str,
    result: &CheckResult,
    elapsed: Duration,
) {
    if !attribution_collecting() {
        return;
    }
    ATTRIBUTION.with(|a| {
        if let Ok(mut trace) = a.try_borrow_mut() {
            trace.record_result_with_elapsed(route, result, elapsed);
        }
    });
    mirror_attribution();
}

/// Records that a quantified-ladder rung declined, carrying a caller-measured
/// `elapsed` — the [`DeclineReason`] counterpart of
/// [`record_quant_rung_result_with_elapsed`].
pub(crate) fn record_quant_rung_declined_with_elapsed(
    route: &'static str,
    reason: DeclineReason,
    elapsed: Duration,
) {
    if !attribution_collecting() {
        return;
    }
    ATTRIBUTION.with(|a| {
        if let Ok(mut trace) = a.try_borrow_mut() {
            trace.record_with_elapsed(route, RouteOutcome::Declined(reason), elapsed);
        }
    });
    mirror_attribution();
}

/// Records that a quantified-ladder rung is about to hand the (now
/// quantifier-free) residual to [`crate::check_auto`]. The dispatch's own route
/// entries follow, and the rung's `record_quant_rung_result` closes the trail
/// after them — so the trace keeps the QF detail while still naming the rung as
/// the decider.
pub(crate) fn record_quant_rung_probe(route: &'static str, detail: &str) {
    // Gated here as well as inside the sink: `to_owned` would otherwise
    // allocate on every default run, which is the one cost this telemetry
    // promises not to have.
    if !attribution_collecting() {
        return;
    }
    record_front_door(route, RouteOutcome::Probe(detail.to_owned()));
}

#[cfg(test)]
mod json_tests {
    use super::*;

    #[test]
    fn partial_input_never_becomes_a_complete_merged_trace() {
        let mut merged = RouteTrace::new();
        merged.record_probe("prefix");
        let mut inner = RouteTrace::new();
        inner.record_declined("cut", DeclineReason::Unsupported);
        let inner = inner.marked_partial();
        merged.absorb(&inner);
        assert!(merged.is_partial());
        assert_eq!(merged.partial_reading(), inner.partial_reading());
        merged.absorb(&RouteTrace::new());
        assert!(merged.is_partial());
    }

    #[test]
    fn nested_collection_restores_the_enclosing_trace_and_dispatch_depth() {
        let outer = RouteAttributionGuard::enable();
        record_front_door("outer", RouteOutcome::Probe("start".into()));
        with_outermost_dispatch(|first| {
            assert!(first);
            {
                let _inner = RouteAttributionGuard::enable();
                record_front_door("inner", RouteOutcome::Decided(Verdict::Unsat));
                assert_eq!(
                    last_route_attribution().last_recorded_route(),
                    Some("inner")
                );
            }
            assert_eq!(
                last_route_attribution().last_recorded_route(),
                Some("outer")
            );
            with_outermost_dispatch(|inner| assert!(!inner));
        });
        drop(outer);
        assert!(!attribution_collecting());
        assert!(last_route_attribution().decided_by().is_none());
    }

    #[test]
    fn dropping_outer_collection_first_does_not_resurrect_it() {
        let outer = RouteAttributionGuard::enable();
        record_front_door("outer", RouteOutcome::Probe("start".into()));
        let inner = RouteAttributionGuard::enable();
        drop(outer);
        record_front_door("inner", RouteOutcome::Probe("still active".into()));
        assert_eq!(
            last_route_attribution().last_recorded_route(),
            Some("inner")
        );
        drop(inner);
        assert!(!attribution_collecting());
        assert_eq!(
            last_route_attribution().last_recorded_route(),
            Some("outer")
        );
    }

    #[test]
    fn cooperative_interruption_does_not_train_the_clock() {
        let token = axeyum_ir::stop::StopToken::new();
        let _scope = axeyum_ir::stop::StopScope::install(&token);
        let expired = UnknownReason::interrupted("expired");
        assert_eq!(expired.kind, UnknownKind::Timeout);
        token.request();
        let cancelled = UnknownReason::interrupted("expired");
        assert_eq!(cancelled.kind, UnknownKind::Other);
        assert_eq!(cancelled.detail, "cooperative stop requested");
        assert!(matches!(
            DeclineReason::from_unknown(&cancelled),
            DeclineReason::Incomplete(_)
        ));
    }

    #[test]
    fn empty_trace_renders_an_empty_attempt_list() {
        assert_eq!(
            RouteTrace::new().to_json(),
            "{\"schema_version\":3,\"partial\":false,\"attempts\":[]}"
        );
    }

    #[test]
    fn every_outcome_variant_renders_its_documented_shape() {
        let mut trace = RouteTrace::new();
        trace.record_probe("bv");
        trace.record_declined("a", DeclineReason::Unsupported);
        trace.record_declined("b", DeclineReason::NotApplicable);
        trace.record_declined("c", DeclineReason::Budget(Budget::Other("nodes".into())));
        trace.record_declined(
            "d",
            DeclineReason::Incomplete(UnknownReason {
                kind: UnknownKind::Incomplete,
                detail: "nl".into(),
            }),
        );
        trace.record_declined(
            "e",
            DeclineReason::VerifierRejected(VerifierRejected::Backend("replay".into())),
        );
        trace.record_decided("f", Verdict::Unsat);
        assert_eq!(
            trace.to_json(),
            "{\"schema_version\":3,\"partial\":false,\"attempts\":[\
{\"route\":\"probe\",\"outcome\":\"probe\",\"detail\":\"bv\"},\
{\"route\":\"a\",\"outcome\":\"declined\",\"reason\":\"unsupported\"},\
{\"route\":\"b\",\"outcome\":\"declined\",\"reason\":\"not-applicable\"},\
{\"route\":\"c\",\"outcome\":\"declined\",\"reason\":\"budget\",\"name\":\"other\",\
\"detail\":\"nodes\"},\
{\"route\":\"d\",\"outcome\":\"declined\",\"reason\":\"incomplete\",\
\"kind\":\"incomplete\",\"detail\":\"nl\"},\
{\"route\":\"e\",\"outcome\":\"declined\",\"reason\":\"verifier-rejected\",\
\"name\":\"backend\",\"detail\":\"replay\"},\
{\"route\":\"f\",\"outcome\":\"decided\",\"verdict\":\"unsat\"}]}"
        );
    }

    /// The reason a route gave for refusing must survive to the wire.
    ///
    /// `UnsupportedDetail` shares the `"unsupported"` reason token with the
    /// payload-free form on purpose — a consumer that groups by reason must
    /// keep seeing one bucket — so the ONLY observable difference is the
    /// `detail` field. If that field is dropped, the two render identically
    /// and the distinction this variant exists for is gone; this test is what
    /// makes that dropping visible.
    #[test]
    fn an_unsupported_decline_with_a_message_renders_the_message() {
        let mut trace = RouteTrace::new();
        trace.record_declined("payload-free", DeclineReason::Unsupported);
        trace.record_declined(
            "with-message",
            DeclineReason::UnsupportedDetail(UnsupportedDetail::Backend(
                "free datatype variable under is-c".into(),
            )),
        );
        assert_eq!(
            trace.to_json(),
            "{\"schema_version\":3,\"partial\":false,\"attempts\":[\
{\"route\":\"payload-free\",\"outcome\":\"declined\",\"reason\":\"unsupported\"},\
{\"route\":\"with-message\",\"outcome\":\"declined\",\"reason\":\"unsupported\",\
\"name\":\"backend\",\"detail\":\"free datatype variable under is-c\"}]}"
        );
        assert_eq!(
            DeclineReason::UnsupportedDetail(UnsupportedDetail::Backend("m".into())).to_string(),
            "unsupported: m"
        );
        assert_eq!(DeclineReason::Unsupported.to_string(), "unsupported");
    }

    #[test]
    fn budget_kinds_map_onto_their_stable_wire_names() {
        for (kind, wire) in [
            (UnknownKind::Timeout, "timeout"),
            (UnknownKind::ResourceLimit, "resource-limit"),
            (UnknownKind::MemoryLimit, "memory-limit"),
            (UnknownKind::NodeBudget, "node-budget"),
            (UnknownKind::EncodingBudget, "encoding-budget"),
            (UnknownKind::Incomplete, "incomplete"),
            (UnknownKind::Other, "other"),
        ] {
            assert_eq!(unknown_kind_str(kind), wire);
        }
    }

    /// Detail strings are backend-supplied and can contain quotes, backslashes,
    /// and newlines; an unescaped render would emit invalid JSON and silently
    /// corrupt every downstream artifact that embeds a trace.
    #[test]
    fn detail_strings_are_json_escaped() {
        let mut trace = RouteTrace::new();
        trace.record_declined(
            "x",
            DeclineReason::Budget(Budget::Other("a\"b\\c\nd\te\u{1}f".into())),
        );
        assert_eq!(
            trace.to_json(),
            "{\"schema_version\":3,\"partial\":false,\"attempts\":[{\"route\":\"x\",\
\"outcome\":\"declined\",\"reason\":\"budget\",\"name\":\"other\",\
\"detail\":\"a\\\"b\\\\c\\nd\\te\\u0001f\"}]}"
        );
    }

    #[test]
    fn rendering_is_byte_stable_and_preserves_dispatch_order() {
        let mut trace = RouteTrace::new();
        trace.record_probe("int");
        trace.record_declined("first", DeclineReason::Unsupported);
        trace.record_decided("second", Verdict::Sat);
        assert_eq!(trace.to_json(), trace.to_json());
        let rendered = trace.to_json();
        let first = rendered.find("first").expect("first route present");
        let second = rendered.find("second").expect("second route present");
        assert!(first < second, "attempts must keep dispatch order");
    }

    /// A declined route followed by a decided one records two elapsed values
    /// (one per attempt), and their sum equals the trace's total — the
    /// invariant that makes a declined route's cost visible instead of just
    /// its outcome.
    #[test]
    fn declined_then_decided_carries_two_elapsed_values_summing_to_total() {
        let mut trace = RouteTrace::new();
        trace.record_declined("a", DeclineReason::Unsupported);
        std::thread::sleep(Duration::from_millis(2));
        trace.record_decided("b", Verdict::Sat);

        let elapsed = trace.elapsed();
        assert_eq!(elapsed.len(), 2, "one elapsed entry per attempt");
        assert_eq!(elapsed.len(), trace.attempts().len());

        let summed = elapsed.iter().copied().fold(Duration::ZERO, |a, d| a + d);
        assert_eq!(summed, trace.total_elapsed());

        // The sleep between the two records means the second attempt's
        // elapsed dominates and is observably nonzero.
        assert!(
            elapsed[1] >= Duration::from_millis(1),
            "declined route's cost must be visible: elapsed[1]={:?}",
            elapsed[1]
        );
    }

    /// Adding per-attempt timing must not change [`RouteTrace::to_json`]'s
    /// output: it is pinned against the same literal
    /// [`every_outcome_variant_renders_its_documented_shape`] already checks,
    /// built the identical way. Timing is opt-in via
    /// [`RouteTrace::to_json_with_timing`] only.
    #[test]
    fn default_to_json_is_unchanged_by_timing_support() {
        let mut trace = RouteTrace::new();
        trace.record_probe("bv");
        trace.record_declined("a", DeclineReason::Unsupported);
        trace.record_declined("b", DeclineReason::NotApplicable);
        trace.record_declined("c", DeclineReason::Budget(Budget::Other("nodes".into())));
        trace.record_declined(
            "d",
            DeclineReason::Incomplete(UnknownReason {
                kind: UnknownKind::Incomplete,
                detail: "nl".into(),
            }),
        );
        trace.record_declined(
            "e",
            DeclineReason::VerifierRejected(VerifierRejected::Backend("replay".into())),
        );
        trace.record_decided("f", Verdict::Unsat);
        assert_eq!(
            trace.to_json(),
            "{\"schema_version\":3,\"partial\":false,\"attempts\":[\
{\"route\":\"probe\",\"outcome\":\"probe\",\"detail\":\"bv\"},\
{\"route\":\"a\",\"outcome\":\"declined\",\"reason\":\"unsupported\"},\
{\"route\":\"b\",\"outcome\":\"declined\",\"reason\":\"not-applicable\"},\
{\"route\":\"c\",\"outcome\":\"declined\",\"reason\":\"budget\",\"name\":\"other\",\
\"detail\":\"nodes\"},\
{\"route\":\"d\",\"outcome\":\"declined\",\"reason\":\"incomplete\",\
\"kind\":\"incomplete\",\"detail\":\"nl\"},\
{\"route\":\"e\",\"outcome\":\"declined\",\"reason\":\"verifier-rejected\",\
\"name\":\"backend\",\"detail\":\"replay\"},\
{\"route\":\"f\",\"outcome\":\"decided\",\"verdict\":\"unsat\"}]}",
            "to_json must stay byte-identical once timing support lands"
        );
    }

    /// The opt-in timed serializer adds `elapsed_ns` per attempt and nothing
    /// else: same route/outcome content as `to_json`, one extra member.
    #[test]
    fn to_json_with_timing_adds_elapsed_ns_per_attempt_only() {
        let mut trace = RouteTrace::new();
        trace.record_declined("a", DeclineReason::Unsupported);
        trace.record_decided("b", Verdict::Sat);

        let plain = trace.to_json();
        let timed = trace.to_json_with_timing();
        assert_ne!(plain, timed, "timed rendering must differ from the default");
        assert_eq!(
            timed.matches("\"elapsed_ns\":").count(),
            2,
            "one elapsed_ns member per attempt"
        );
        // Stripping every `,"elapsed_ns":<digits>` from the timed rendering
        // must recover the plain rendering exactly.
        let mut stripped = String::new();
        let mut rest = timed.as_str();
        while let Some(pos) = rest.find(",\"elapsed_ns\":") {
            stripped.push_str(&rest[..pos]);
            rest = &rest[pos + ",\"elapsed_ns\":".len()..];
            let digits_end = rest
                .find(|c: char| !c.is_ascii_digit())
                .unwrap_or(rest.len());
            rest = &rest[digits_end..];
        }
        stripped.push_str(rest);
        assert_eq!(stripped, plain);
    }

    /// Ground truth by construction (ADR-1906): two `sleep`s of known,
    /// deliberately unequal length stand in for the two passes the quantified
    /// ladder's terminal arm runs. The expensive one records **last**, the way
    /// MBQI does, and must still come out carrying its own cost.
    ///
    /// This is the shape the defect had: without `take_open_segment` the cheap
    /// route's tick spans BOTH sleeps and the expensive route reads ~0. The
    /// assertions below are one-sided against exactly that — `cheap` must be
    /// well under the long sleep, and `expensive` well over it — so the old
    /// ordering cannot pass them.
    #[test]
    fn a_deferred_verdict_keeps_its_own_cost_and_the_trail_last_word() {
        let mut trace = RouteTrace::new();
        trace.record_probe("q");

        // Pass 1: the expensive one, which will be recorded last.
        std::thread::sleep(Duration::from_millis(60));
        let expensive = trace.take_open_segment();

        // Pass 2: the cheap one, which records first.
        std::thread::sleep(Duration::from_millis(5));
        trace.record_declined("cheap", DeclineReason::NotApplicable);

        trace.record_result_with_elapsed("expensive", &CheckResult::Unsat, expensive);

        let by_route = |name: &str| {
            let i = trace
                .attempts()
                .iter()
                .position(|a| a.route == name)
                .expect("route recorded");
            trace.elapsed()[i]
        };

        assert!(
            by_route("expensive") >= Duration::from_millis(50),
            "the deferred route must carry its OWN 60ms pass, not ~0: {:?}",
            by_route("expensive")
        );
        assert!(
            by_route("cheap") < Duration::from_millis(40),
            "the earlier record must NOT be charged the deferred route's pass: {:?}",
            by_route("cheap")
        );
        assert_eq!(
            trace.bound_by().map(|(_, a, _)| a.route),
            Some("expensive"),
            "bound_by must name the route that actually consumed the budget"
        );
        assert_eq!(
            trace.last().map(|a| a.route),
            Some("expensive"),
            "the deferred record must still own the trail's last word"
        );
        assert_eq!(
            trace.attempts().len(),
            trace.elapsed().len(),
            "the two vectors stay index-aligned"
        );
    }

    /// The move, not the copy: taking a segment and giving it back must leave
    /// `total_elapsed()` where an un-taken run would have left it.
    ///
    /// This is the guard for the one failure mode this design admits — a caller
    /// that takes a segment and drops it silently loses time from the total,
    /// and `total_ms` is the denominator every published clock share divides by.
    /// Both traces sleep the same 40 ms and are compared against that, from
    /// below and from above, so an inflated total fails as loudly as a lost one.
    #[test]
    fn taking_and_re_attaching_a_segment_preserves_the_total() {
        let mut plain = RouteTrace::new();
        std::thread::sleep(Duration::from_millis(20));
        plain.record_declined("a", DeclineReason::NotApplicable);
        std::thread::sleep(Duration::from_millis(20));
        plain.record_result("b", &CheckResult::Unsat);

        let mut moved = RouteTrace::new();
        std::thread::sleep(Duration::from_millis(20));
        let taken = moved.take_open_segment();
        std::thread::sleep(Duration::from_millis(20));
        moved.record_declined("a", DeclineReason::NotApplicable);
        moved.record_result_with_elapsed("b", &CheckResult::Unsat, taken);

        for (label, total) in [
            ("plain", plain.total_elapsed()),
            ("moved", moved.total_elapsed()),
        ] {
            assert!(
                total >= Duration::from_millis(38),
                "{label}: both sleeps must be inside the total, got {total:?}"
            );
            assert!(
                total < Duration::from_millis(200),
                "{label}: nothing may be double-counted, got {total:?}"
            );
        }
    }

    #[test]
    fn route_trace_equality_ignores_timing() {
        let mut a = RouteTrace::new();
        a.record_decided("x", Verdict::Sat);
        std::thread::sleep(Duration::from_millis(2));
        let mut b = RouteTrace::new();
        b.record_decided("x", Verdict::Sat);

        // Real wall-clock elapsed will differ between the two traces, but
        // structural equality (route/outcome only) must still hold.
        assert_ne!(a.elapsed()[0], b.elapsed()[0]);
        assert_eq!(a, b, "RouteTrace equality must ignore timing");
    }

    // -----------------------------------------------------------------
    // `features` (ADR-2105): recorded on the trace, first writer wins.
    // -----------------------------------------------------------------

    /// A trace that never recorded a construct scan renders no `features`
    /// member at all — the same "absent, not a stated negative" contract
    /// `partial` follows for schema 1 (ADR-2101 §2), now applied to this
    /// field: `not-dispatched` is a DIFFERENT answer from an empty set, and
    /// only the member's absence can say the first.
    #[test]
    fn a_trace_with_no_recorded_features_renders_no_features_member() {
        let mut trace = RouteTrace::new();
        trace.record_decided("qf-bv", Verdict::Sat);
        assert_eq!(trace.features(), None);
        assert!(
            !trace.to_json().contains("\"features\""),
            "{}",
            trace.to_json()
        );
    }

    /// A recorded construct set renders as its own member, between `partial`
    /// and `attempts` — present exactly when there is something to say, the
    /// same rule `detail` follows on an attempt.
    #[test]
    fn a_trace_with_recorded_features_renders_the_member() {
        let mut trace = RouteTrace::new();
        trace.record_features("Int|Real");
        trace.record_decided("qf-bv", Verdict::Sat);
        assert_eq!(trace.features(), Some("Int|Real"));
        assert_eq!(
            trace.to_json(),
            "{\"schema_version\":3,\"partial\":false,\"features\":\"Int|Real\",\
\"attempts\":[{\"route\":\"qf-bv\",\"outcome\":\"decided\",\"verdict\":\"sat\"}]}"
        );
    }

    /// `record_features` is first-writer-wins WITHIN one trace: a second call
    /// is a no-op, even though the first call recorded a DIFFERENT set. This
    /// is the mechanism `quantified_valid_universal_sub_solve_does_not_own_the_recorded_features`
    /// (`tests/route_trace.rs`) exercises end to end through a real quantified
    /// query; this test pins the mechanism directly.
    #[test]
    fn record_features_is_first_writer_wins_within_one_trace() {
        let mut trace = RouteTrace::new();
        trace.record_features("Int");
        trace.record_features("Real");
        assert_eq!(
            trace.features(),
            Some("Int"),
            "the SECOND recorded set must not overwrite the first"
        );
    }

    /// `absorb` preserves first-writer-wins across a merge: a trace that
    /// already has `features` keeps its own value regardless of what the
    /// absorbed trace carries, and a trace with none takes the absorbed
    /// trace's value. This is what makes the outermost-scan guarantee survive
    /// a SECOND genuinely-outermost dispatch sharing one thread's attribution
    /// (the front door's post-dispatch second chances), not only a single
    /// dispatch.
    #[test]
    fn absorb_preserves_the_first_recorded_features() {
        let mut already_set = RouteTrace::new();
        already_set.record_features("Int");
        let mut other = RouteTrace::new();
        other.record_features("Real");
        already_set.absorb(&other);
        assert_eq!(
            already_set.features(),
            Some("Int"),
            "absorbing a SECOND scan must not overwrite the first"
        );

        let mut empty = RouteTrace::new();
        empty.absorb(&other);
        assert_eq!(
            empty.features(),
            Some("Real"),
            "a trace with no scan yet must take the absorbed trace's"
        );
    }
}

/// The route-label vocabulary, checked against its own authority (ADR-2101).
///
/// Every test here derives its population from [`Route::ALL`] or from the
/// constant modules themselves. A test that listed the routes would measure
/// the maintainer's memory, which is the defect this whole lane exists to
/// remove from the instrument side.
#[cfg(test)]
mod route_enum_tests {
    use super::*;

    /// The bytes on the wire did not move. Every constant that existed before
    /// the enum did must still be the same string, checked one by one against
    /// the literal it used to hold — not against `Route::X.as_str()`, which is
    /// now its definition and would make the check circular.
    #[test]
    fn every_constant_keeps_the_exact_bytes_it_had_before_the_enum() {
        let pinned: &[(&str, &str)] = &[
            (front_door_stage::PARSE, "fd:parse"),
            (
                front_door_stage::WORD_ONLY_FALLBACK,
                "fd:word-only-fallback",
            ),
            (front_door_stage::SOURCE_FP_PREFIX, "fd:source-fp-prefix"),
            (front_door_stage::SOURCE_STRING, "fd:source-string"),
            (front_door_stage::DISPATCH, "fd:dispatch"),
            (front_door_stage::STRING_GATE, "fd:string-gate"),
            (
                front_door_stage::SOURCE_STRING_SEMANTIC_UNSAT,
                "fd:source-string-semantic-unsat",
            ),
            (front_door_stage::WORD_ROUTE, "fd:word-route"),
            (front_door_stage::ONLINE_STRING, "fd:online-string"),
            (front_door_stage::MEMBERSHIP, "fd:membership"),
            (front_door_stage::LEX_ORDER, "fd:lex-order"),
            (front_door_stage::LENGTH_LIA, "fd:length-lia"),
            (
                front_door_stage::SOURCE_STRING_SAT_PROBE,
                "fd:source-string-sat-probe",
            ),
            (
                front_door_stage::BOUNDED_COMPLETENESS_UNSAT,
                "fd:bounded-completeness-unsat",
            ),
            (quant_rung::GROUND_SUBSET, "q:ground-subset"),
            (quant_rung::BOOL_SKELETON, "q:bool-skeleton"),
            (quant_rung::CHECKED_FAST_PATH, "q:checked-fast-path"),
            (quant_rung::SKOLEM_QF, "q:skolem-qf"),
            (quant_rung::VALID_UNIVERSAL_QF, "q:valid-universal-qf"),
            (quant_rung::VACUOUS_UNIVERSAL_QF, "q:vacuous-universal-qf"),
            (quant_rung::EQ_PARTITION, "q:eq-partition"),
            (quant_rung::UNSAT_UNIVERSAL, "q:unsat-universal"),
            (quant_rung::FOURIER_MOTZKIN, "q:fourier-motzkin"),
            (quant_rung::FORALL_EXISTS_WITNESS, "q:forall-exists-witness"),
            (quant_rung::FINITE_EXPANSION, "q:finite-expansion"),
            (quant_rung::UF_FMF_PROBE, "q:uf-fmf-probe"),
            (quant_rung::MBQI_QUICK, "q:mbqi-quick"),
            (quant_rung::EGRAPH, "q:egraph"),
            (quant_rung::MBQI, "q:mbqi"),
            (quant_rung::UF_FMF_FULL, "q:uf-fmf-full"),
            (quant_rung::NAT_INDUCTION, "q:nat-induction"),
            (quant_rung::TIMEOUT, "q:timeout"),
        ];
        assert_eq!(
            pinned.len(),
            32,
            "the two constant modules declare 32 labels"
        );
        for (actual, expected) in pinned {
            assert_eq!(actual, expected, "route label changed bytes");
        }
    }

    /// The enum is total over both constant modules: every declared constant is
    /// a `Route`, and every `Route` except the hardcoded probe label is a
    /// declared constant. Derived from `quant_rung::ALL` and from the pinned
    /// front-door list, never from a hand-copy of `Route::ALL`.
    #[test]
    fn the_enum_and_the_constant_modules_cover_each_other() {
        let front_door = [
            front_door_stage::PARSE,
            front_door_stage::WORD_ONLY_FALLBACK,
            front_door_stage::SOURCE_FP_PREFIX,
            front_door_stage::SOURCE_STRING,
            front_door_stage::DISPATCH,
            front_door_stage::STRING_GATE,
            front_door_stage::SOURCE_STRING_SEMANTIC_UNSAT,
            front_door_stage::WORD_ROUTE,
            front_door_stage::ONLINE_STRING,
            front_door_stage::MEMBERSHIP,
            front_door_stage::LEX_ORDER,
            front_door_stage::LENGTH_LIA,
            front_door_stage::SOURCE_STRING_SAT_PROBE,
            front_door_stage::BOUNDED_COMPLETENESS_UNSAT,
        ];
        for label in front_door.iter().chain(quant_rung::ALL.iter()) {
            assert!(
                Route::from_wire(label).is_some(),
                "declared constant {label:?} is not a Route variant"
            );
        }
        assert_eq!(
            Route::ALL.len(),
            front_door.len() + quant_rung::ALL.len() + 1,
            "Route must be exactly the 32 declared constants plus the \
             hardcoded \"probe\" label and nothing else"
        );
        assert_eq!(Route::ALL.len(), 33);
    }

    /// `as_str` and `from_wire` are inverse, in both directions, over the whole
    /// authority — so a variant cannot be given a wire string that another
    /// variant already owns without this failing.
    #[test]
    fn as_str_and_from_wire_round_trip_over_every_variant() {
        for route in Route::ALL {
            assert_eq!(
                Route::from_wire(route.as_str()),
                Some(*route),
                "{route} does not round-trip"
            );
            assert_eq!(route.to_string(), route.as_str(), "Display must be as_str");
        }
        let distinct: std::collections::BTreeSet<&str> =
            Route::ALL.iter().map(|r| r.as_str()).collect();
        assert_eq!(
            distinct.len(),
            Route::ALL.len(),
            "two variants share one wire string"
        );
    }

    /// The honest boundary of the type: a DISPATCH rung label is not a
    /// `Route`, and `from_wire` says `None` rather than inventing one.
    ///
    /// This is a positive control on the negative answer — without it,
    /// `from_wire` returning `None` for everything would pass the round-trip
    /// test above only by accident of the `Some` assertions, and a reader that
    /// silently dropped every dispatch rung would look correct.
    #[test]
    fn a_dispatch_rung_label_is_deliberately_not_a_route() {
        for rung in ["qf-bv", "lia-dpll", "dl-online", "nra-real-root"] {
            assert_eq!(
                Route::from_wire(rung),
                None,
                "{rung} is an auto.rs string literal, not a declared route"
            );
        }
        // …and the probe label, which IS declared here, still resolves — so the
        // `None`s above are a finding about the dispatch rungs and not about a
        // broken lookup.
        assert_eq!(Route::from_wire("probe"), Some(Route::Probe));
    }
}

/// Completeness as a field (ADR-2101).
#[cfg(test)]
mod partial_tests {
    use super::*;

    /// A completed trace says so, in the JSON, without being asked.
    #[test]
    fn a_completed_trace_renders_partial_false() {
        let mut trace = RouteTrace::new();
        trace.record_decided("qf-bv", Verdict::Unsat);
        assert!(!trace.is_partial());
        assert_eq!(trace.partial_reading(), None);
        assert!(
            trace
                .to_json()
                .starts_with("{\"schema_version\":3,\"partial\":false,"),
            "{}",
            trace.to_json()
        );
    }

    /// A marked trace carries the completeness, the boundary route, and the
    /// open segment — the three things the prose prefix could only say one of.
    #[test]
    fn a_partial_reading_renders_its_boundary_and_its_open_segment() {
        let mut trace = RouteTrace::new();
        trace.record_declined("dl-online", DeclineReason::NotApplicable);
        std::thread::sleep(Duration::from_millis(5));
        let trace = trace.marked_partial();

        assert!(trace.is_partial());
        let reading = trace.partial_reading().expect("marked partial");
        assert_eq!(reading.in_flight_after, Some("dl-online"));
        assert!(
            reading.open_segment >= Duration::from_millis(4),
            "the open segment must carry the time no attempt accounts for: {:?}",
            reading.open_segment
        );

        let json = trace.to_json();
        assert!(
            json.starts_with(
                "{\"schema_version\":3,\"partial\":true,\
\"in_flight_after\":\"dl-online\",\"open_segment_ns\":"
            ),
            "{json}"
        );
        // The attempts half is byte-identical to what the same trace would
        // render unmarked: the field was ADDED, the rendering was not rewritten.
        let attempts = &json[json.find(",\"attempts\":").expect("attempts member")..];
        assert_eq!(
            attempts,
            ",\"attempts\":[{\"route\":\"dl-online\",\"outcome\":\"declined\",\
\"reason\":\"not-applicable\"}]}"
        );
    }

    /// A reading taken before any attempt was recorded has no boundary to
    /// name, and says `null` rather than inventing one or omitting the member.
    #[test]
    fn a_partial_reading_with_no_recorded_attempt_names_null() {
        let json = RouteTrace::new().marked_partial().to_json();
        assert!(
            json.starts_with(
                "{\"schema_version\":3,\"partial\":true,\"in_flight_after\":null,\
\"open_segment_ns\":"
            ),
            "{json}"
        );
        assert!(json.ends_with(",\"attempts\":[]}"), "{json}");
    }

    /// Completeness is part of equality. A partial reading and a completed run
    /// that recorded the same attempts are different observations, and a
    /// comparison that calls them equal is the prose prefix's collapse with a
    /// `==` in front of it.
    #[test]
    fn equality_separates_a_partial_reading_from_a_completed_one() {
        let mut complete = RouteTrace::new();
        complete.record_decided("qf-bv", Verdict::Sat);
        let partial = complete.clone().marked_partial();
        assert_ne!(
            complete, partial,
            "completeness must not be invisible to =="
        );
        assert_eq!(
            partial,
            complete.clone().marked_partial(),
            "two partial readings with the same boundary are still equal"
        );
    }

    /// The timed serializer carries the field too — it is the rendering the
    /// CLI actually prints, so a `partial` that only appeared in `to_json`
    /// would be absent from every artifact on disk.
    #[test]
    fn the_timed_serializer_carries_completeness_as_well() {
        let mut trace = RouteTrace::new();
        trace.record_decided("qf-bv", Verdict::Unsat);
        assert!(
            trace
                .to_json_with_timing()
                .starts_with("{\"schema_version\":3,\"partial\":false,")
        );
        assert!(
            trace
                .marked_partial()
                .to_json_with_timing()
                .contains("\"partial\":true")
        );
    }
}
