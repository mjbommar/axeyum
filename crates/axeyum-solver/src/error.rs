//! [`SolverError`] — operational failures from a solve, as a leaf module.
//!
//! This type used to live in [`crate::backend`], which is where it is still
//! re-exported from, so the 60-odd `use crate::backend::SolverError` sites are
//! unchanged. It moved because `backend` is not a leaf: it pulls in
//! [`crate::model::Model`], and `model` in turn reaches the quantifier
//! certificate data. Anything that merely needs to *report* a failure was
//! therefore dragged into that graph, which is how
//!
//! ```text
//! backend → model → quant_sat_certificates → proof → backend
//! ```
//!
//! closed into a four-module cycle when `quant_sat_certificates` was split out
//! (25ab64649). `proof` was in it for one reason: it names `SolverError` in its
//! `Result` types. An error type is a leaf concept and should not be able to
//! create a cycle by being mentioned.
//!
//! `scripts/analyze_solver_module_graph.py --check` is the gate; see
//! `docs/refactor-2026-08/03-solver-decomposition.md`.

use axeyum_ir::TermId;

/// Errors from a backend invocation.
///
/// These are operational failures; an undecided query is
/// [`CheckResult::Unknown`](crate::CheckResult::Unknown), not an error.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SolverError {
    /// An assertion was not of Boolean sort.
    NonBooleanAssertion(TermId),
    /// The backend cannot represent part of the query.
    Unsupported(String),
    /// The backend failed internally (missing model, API failure).
    Backend(String),
    /// The input text could not be parsed (the SMT-LIB text front door).
    Parse(String),
}

impl core::fmt::Display for SolverError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            SolverError::NonBooleanAssertion(t) => {
                write!(f, "assertion #{} is not of Bool sort", t.index())
            }
            SolverError::Unsupported(what) => write!(f, "unsupported by backend: {what}"),
            SolverError::Backend(what) => write!(f, "backend failure: {what}"),
            SolverError::Parse(what) => write!(f, "parse error: {what}"),
        }
    }
}

impl core::error::Error for SolverError {}

impl From<axeyum_ir::IrError> for SolverError {
    /// An IR builder error during solving is an internal backend failure.
    fn from(error: axeyum_ir::IrError) -> Self {
        SolverError::Backend(error.to_string())
    }
}

/// An error from Alethe → Lean reconstruction. Every out-of-scope shape, unknown
/// rule, or kernel rejection surfaces here; reconstruction never panics on
/// malformed or out-of-scope input.
#[cfg(feature = "full")]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReconstructError {
    /// An Alethe term whose shape this slice does not translate (e.g. an
    /// equality of the wrong arity, an indexed operator, or a function symbol of
    /// unsupported arity).
    UnsupportedTerm {
        /// A human-readable s-expression key for the offending term.
        term: String,
    },
    /// A rule outside this slice's equality fragment (resolution, bit-blasting,
    /// arithmetic, `eq_congruent`, …).
    UnsupportedRule {
        /// The unsupported rule name.
        rule: String,
    },
    /// A step's premise/conclusion shape did not match the rule's expected form
    /// (e.g. an `eq_symmetric` whose conclusion is not `(= b a)` of the premise
    /// `(= a b)`, or a wrong premise count).
    MalformedStep {
        /// The rule whose step was malformed.
        rule: String,
        /// What was wrong, for diagnostics.
        detail: String,
    },
    /// The kernel rejected the reconstructed proof term: either `infer` returned
    /// an error, or the inferred proposition was not definitionally equal to the
    /// expected (translated) conclusion. This is the soundness gate firing.
    KernelRejected {
        /// The rule whose reconstructed term the kernel rejected.
        rule: String,
        /// A diagnostic describing the rejection (infer error or type mismatch).
        detail: String,
    },
    /// A `resolution`/`th_resolution` step whose premise/conclusion shape this
    /// EUF slice does not reconstruct (e.g. a premise id is unknown, a non-Horn
    /// theory clause, or a closing resolution whose premises are not a
    /// complementary equality/disequality unit pair).
    UnsupportedResolution {
        /// What was wrong, for diagnostics.
        detail: String,
    },
    /// A reference to a step/assume id that the proof never defined before its
    /// use (premise ordering or a typo in the emitted proof).
    UnknownPremise {
        /// The undefined premise identifier.
        id: String,
    },
    /// The proof walked to completion without a resolution step deriving the
    /// empty clause `(cl)` — so there is no `False` to return.
    NoEmptyClause,
    /// The rendered Lean module's own content class (read off its header) is not
    /// the one [`crate::reconstruct::ProofFragment::lean_module_content`] declares for the routed
    /// fragment. Either the table drifted or a route changed what it emits; a
    /// module is never handed back under a class it does not carry.
    ModuleContentMismatch {
        /// The routed fragment.
        fragment: String,
        /// The class the fragment table declares.
        declared: String,
        /// The class the rendered module actually carries.
        rendered: String,
    },
    /// [`crate::reconstruct::prove_unsat_to_lean_theory_module`] declining: the routed fragment
    /// emits only a [`crate::reconstruct::LeanModuleContent::StructuralAttestation`], so there is no
    /// theory content to return. **This is the honest answer**, not a failure of
    /// the refutation — the query is still `unsat` and the route's Rust
    /// certificate still verified; there is simply no Lean term that says so.
    NoTheoryContent {
        /// The routed fragment that has no theory reconstructor.
        fragment: String,
    },
    /// The rendered module carries an axiom its own prelude refutes, so its
    /// `False` follows without consulting the query at all. See the private
    /// `reject_self_refuting_module`.
    SelfRefutingModule {
        /// The routed fragment.
        fragment: String,
        /// The name of the self-refuting axiom.
        axiom: String,
    },
}

#[cfg(feature = "full")]
impl core::fmt::Display for ReconstructError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ReconstructError::UnsupportedTerm { term } => {
                write!(f, "unsupported Alethe term for reconstruction: {term}")
            }
            ReconstructError::UnsupportedRule { rule } => {
                write!(f, "unsupported Alethe rule for reconstruction: `{rule}`")
            }
            ReconstructError::MalformedStep { rule, detail } => {
                write!(f, "malformed `{rule}` step: {detail}")
            }
            ReconstructError::KernelRejected { rule, detail } => {
                write!(f, "kernel rejected reconstructed `{rule}` term: {detail}")
            }
            ReconstructError::UnsupportedResolution { detail } => {
                write!(
                    f,
                    "unsupported resolution shape for reconstruction: {detail}"
                )
            }
            ReconstructError::UnknownPremise { id } => {
                write!(f, "reference to undefined premise `{id}`")
            }
            ReconstructError::NoEmptyClause => {
                write!(f, "proof does not derive the empty clause `(cl)`")
            }
            ReconstructError::ModuleContentMismatch {
                fragment,
                declared,
                rendered,
            } => {
                write!(
                    f,
                    "fragment `{fragment}` declares Lean module content `{declared}` \
                     but rendered `{rendered}`"
                )
            }
            ReconstructError::SelfRefutingModule { fragment, axiom } => {
                write!(
                    f,
                    "fragment `{fragment}` rendered a SELF-REFUTING module: `{axiom}` is \
                     `Not X` with `X` provable by reflexivity alone, so the module's \
                     `False` follows from that axiom and needs nothing from the query"
                )
            }
            ReconstructError::NoTheoryContent { fragment } => {
                write!(
                    f,
                    "fragment `{fragment}` emits only a structural attestation \
                     (an opaque `axiom P` refuted by `axiom Not P`), which contains none \
                     of the reasoning; there is no theory-reconstructed Lean module for \
                     this query"
                )
            }
        }
    }
}

#[cfg(feature = "full")]
impl core::error::Error for ReconstructError {}
