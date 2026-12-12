//! Denotation-preserving canonicalization.
//!
//! The first canonicalizer is deliberately small and exact: every enabled
//! rule preserves term denotation under every assignment, so no model
//! projection is needed.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use axeyum_ir::{
    ArraySortKey, Assignment, IrError, Op, Sort, TermArena, TermId, TermNode, Value, eval,
    eval_with_memo,
};

use crate::{
    ModelProjection, PreconditionGuard, Preservation, RewriteManifest, RewriteRule, RewriteRuleId,
    RewriteTestRoute, alpha::alpha_equivalent,
};

/// Widest AC operand multiset that is flattened, sorted, and rebuilt as a
/// balanced tree. Past this, the caller's association is kept verbatim.
///
/// Rebuilding a *wide* chain destroys the sharing the source had. A
/// symbolic-execution front end emits a left-associated accumulator
/// (`s1 = a+b`, `s2 = s1+c`, …) and then asserts a bound on MANY of the
/// prefixes; each prefix is one extra adder on top of the previous one, so the
/// whole family costs one chain. Flattening every prefix and rebuilding it as
/// a balanced tree over sorted operands gives each prefix its own tree, and the
/// prefix relationship the SAT solver would have propagated along is gone.
///
/// Measured on `QF_BV/Sage2/bench_6444.smt2` (a 200-term accumulator with 163
/// prefix bounds, declared `unsat`): rebuilt, the CNF is 13 556 vars / 53 598
/// clauses and is UNSOLVED at 60 s — `CaDiCaL` does not crack that same CNF in
/// 120 s either, so it is the encoding, not our SAT core. Association
/// preserved, the CNF is *larger* (29 189 vars / 101 984 clauses) and solves in
/// **8.5 ms**. Bitwuzla's own preprocessing keeps the chain for exactly this
/// reason (its output hoists the constants out and leaves `defN+1 = x + defN`).
///
/// The value is **measured, not guessed**. Narrow chains are where the
/// canonical form pays for itself (`(= (a+(b+c)) (c+(a+b)))` folds to `true`
/// with no bit-blasting), so the cap must sit above every width that benefits.
/// A cap of `16` bought `bench_6444` but cost `QF_BV/float/div3.c.50.smt2`
/// (`sat` 20.4 s uncapped → `unknown` past the 24 s budget capped); `64` keeps
/// both, and in fact decides `div3.c.50` in 10.7 s — better than either. A
/// full 200-file `QF_BV` parity sweep at this cap moved no other verdict.
const AC_REBUILD_MAX_OPERANDS: usize = 64;

const BOOL_CONST_FOLD: &str = "bool.const_fold.v1";
const BOOL_DOUBLE_NOT: &str = "bool.double_not.v1";
const BOOL_AND_IDENTITY: &str = "bool.and_identity.v1";
const BOOL_AND_ANNIHILATOR: &str = "bool.and_annihilator.v1";
const BOOL_AND_IDEMPOTENT: &str = "bool.and_idempotent.v1";
const BOOL_OR_IDENTITY: &str = "bool.or_identity.v1";
const BOOL_OR_ANNIHILATOR: &str = "bool.or_annihilator.v1";
const BOOL_OR_IDEMPOTENT: &str = "bool.or_idempotent.v1";
const BOOL_XOR_IDENTITY: &str = "bool.xor_identity.v1";
const BOOL_XOR_SELF: &str = "bool.xor_self.v1";
const BOOL_IMPLIES_CONST: &str = "bool.implies_const.v1";
const BOOL_IMPLIES_REFLEXIVE: &str = "bool.implies_reflexive.v1";
const EQ_REFLEXIVE: &str = "eq.reflexive.v1";
const EQ_ALPHA_EQUIVALENT: &str = "eq.alpha_equivalent.v1";
const QUANT_NEGATION_DUALITY: &str = "quant.negation_duality.v1";
const EQ_BOOL_CONST: &str = "eq.bool_const.v1";
const BV_EQ_ADD_CONSTANT_CANCEL: &str = "bv.eq_add_constant_cancel.v1";
const SELECT_STORE_SAME: &str = "array.select_store_same.v1";
const SELECT_CONST_ARRAY: &str = "array.select_const.v1";
const BV_COMPARE_REFLEXIVE: &str = "bv.compare_reflexive.v1";
const BV_COMPARE_SATURATE: &str = "bv.compare_saturate.v1";
const ITE_CONST_CONDITION: &str = "ite.const_condition.v1";
const ITE_SAME_BRANCHES: &str = "ite.same_branches.v1";
const ITE_BOOL_IDENTITY: &str = "ite.bool_identity.v1";
const BV_CONST_FOLD: &str = "bv.const_fold.v1";
const INT_CONST_FOLD: &str = "int.const_fold.v1";
const BV_DOUBLE_NOT: &str = "bv.double_not.v1";
const BV_DOUBLE_NEG: &str = "bv.double_neg.v1";
const BV_ADD_ZERO: &str = "bv.add_zero.v1";
const BV_ADD_CONSTANT_CHAIN: &str = "bv.add_constant_chain.v1";
const BV_SUB_ZERO: &str = "bv.sub_zero.v1";
const BV_SUB_SELF: &str = "bv.sub_self.v1";
const BV_MUL_ONE: &str = "bv.mul_one.v1";
const BV_MUL_ZERO: &str = "bv.mul_zero.v1";
const BV_MUL_POW2: &str = "bv.mul_pow2.v1";
const BV_UDIV_POW2: &str = "bv.udiv_pow2.v1";
const BV_UREM_POW2: &str = "bv.urem_pow2.v1";
const BV_AND_IDENTITY: &str = "bv.and_identity.v1";
const BV_AND_ZERO: &str = "bv.and_zero.v1";
const BV_AND_IDEMPOTENT: &str = "bv.and_idempotent.v1";
const BV_OR_IDENTITY: &str = "bv.or_identity.v1";
const BV_OR_ONES: &str = "bv.or_ones.v1";
const BV_OR_IDEMPOTENT: &str = "bv.or_idempotent.v1";
const BV_XOR_IDENTITY: &str = "bv.xor_identity.v1";
const BV_XOR_SELF: &str = "bv.xor_self.v1";
const BV_SHIFT_ZERO: &str = "bv.shift_zero.v1";
const BV_EXTRACT_WHOLE: &str = "bv.extract_whole.v1";
const BV_EXTRACT_NESTED: &str = "bv.extract_nested.v1";
const BV_EXTRACT_CONCAT: &str = "bv.extract_concat.v1";
const BV_EXTRACT_CONCAT_STRADDLE: &str = "bv.extract_concat_straddle.v1";
const BV_EXTRACT_EXTEND: &str = "bv.extract_extend.v1";
const BV_EXTRACT_EXTEND_HIGH: &str = "bv.extract_extend_high.v1";
const BV_EXTRACT_EXTEND_STRADDLE: &str = "bv.extract_extend_straddle.v1";
const BV_EXTRACT_BITWISE: &str = "bv.extract_bitwise.v1";
const BV_EXTRACT_ITE: &str = "bv.extract_ite.v1";
const BV_CONCAT_EXTRACT: &str = "bv.concat_extract.v1";
const BV_EXTEND_ZERO: &str = "bv.extend_zero.v1";
const BV_ROTATE_ZERO: &str = "bv.rotate_zero.v1";
const COMMUTATIVE_ORDER: &str = "commutative.operand_order.v1";

/// Maximum number of exact local rule applications reconsidered at one
/// original DAG node.
///
/// Exhausting this budget returns the exact partially canonicalized term and
/// increments [`RewriteReport::local_fuel_exhaustions`].
pub const DEFAULT_LOCAL_REWRITE_FUEL: usize = 8;

/// A canonicalizer configured by a validated rewrite manifest.
#[derive(Debug, Clone)]
pub struct Canonicalizer {
    manifest: RewriteManifest,
    policy: PreconditionPolicy,
}

impl Canonicalizer {
    /// Creates a canonicalizer from a checked manifest, with the default
    /// [`PreconditionPolicy`].
    pub fn new(manifest: RewriteManifest) -> Self {
        Self {
            manifest,
            policy: PreconditionPolicy::default(),
        }
    }

    /// Creates a canonicalizer with an explicit precondition policy.
    ///
    /// Lowering to [`PreconditionPolicy::Structural`] keeps the operator-scope
    /// and sort guards — those are never optional — and drops only the
    /// denotation guard.
    pub fn with_precondition_policy(manifest: RewriteManifest, policy: PreconditionPolicy) -> Self {
        Self { manifest, policy }
    }

    /// Returns the manifest governing this canonicalizer.
    pub fn manifest(&self) -> &RewriteManifest {
        &self.manifest
    }

    /// Returns the precondition policy this canonicalizer enforces.
    pub fn precondition_policy(&self) -> PreconditionPolicy {
        self.policy
    }

    /// Canonicalizes one root term in place, appending any rewritten terms to
    /// the same arena.
    ///
    /// # Errors
    ///
    /// Returns [`RewriteError::Ir`] if rebuilding a term violates an IR
    /// invariant. For terms built by [`TermArena`], that indicates arena
    /// corruption or cross-arena `TermId` misuse.
    pub fn canonicalize(
        &self,
        arena: &mut TermArena,
        root: TermId,
    ) -> Result<CanonicalizeOutcome, RewriteError> {
        let outcome = self.canonicalize_terms(arena, &[root])?;
        Ok(CanonicalizeOutcome {
            term: outcome.terms[0],
            report: outcome.report,
        })
    }

    /// Canonicalizes multiple roots with one memo table so shared subterms are
    /// rewritten once.
    ///
    /// # Errors
    ///
    /// Returns [`RewriteError::Ir`] on the same conditions as
    /// [`Canonicalizer::canonicalize`].
    pub fn canonicalize_terms(
        &self,
        arena: &mut TermArena,
        roots: &[TermId],
    ) -> Result<CanonicalizeTermsOutcome, RewriteError> {
        let enabled = self.enabled_rule_set();
        let mut check = PreconditionCheck::new(&self.manifest, self.policy, arena);
        let mut memo = HashMap::new();
        let mut report = RewriteReport::default();
        let mut terms = Vec::with_capacity(roots.len());

        for &root in roots {
            let term =
                canonicalize_root(arena, root, &enabled, &mut check, &mut memo, &mut report)?;
            terms.push(term);
        }

        report.audit = check.audit;
        Ok(CanonicalizeTermsOutcome { terms, report })
    }

    fn enabled_rule_set(&self) -> BTreeSet<&str> {
        self.manifest
            .enabled_rules()
            .map(|rule| rule.id.as_str())
            .collect()
    }
}

impl Default for Canonicalizer {
    fn default() -> Self {
        Self::new(default_manifest())
    }
}

/// Result of canonicalizing one root term.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonicalizeOutcome {
    /// Canonical root term.
    pub term: TermId,
    /// Rule applications performed while producing `term`.
    pub report: RewriteReport,
}

impl CanonicalizeOutcome {
    /// Returns `true` if at least one rewrite rule fired.
    pub fn changed(&self) -> bool {
        self.report.changed()
    }
}

/// Result of canonicalizing multiple roots.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonicalizeTermsOutcome {
    /// Canonical root terms, in input order.
    pub terms: Vec<TermId>,
    /// Rule applications performed while producing `terms`.
    pub report: RewriteReport,
}

impl CanonicalizeTermsOutcome {
    /// Returns `true` if at least one rewrite rule fired.
    pub fn changed(&self) -> bool {
        self.report.changed()
    }
}

/// Rule-application trace for a canonicalization pass.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RewriteReport {
    applications: Vec<RuleApplication>,
    local_fuel_exhaustions: u64,
    audit: PreconditionAudit,
}

impl RewriteReport {
    /// Returns all rule applications in deterministic traversal order.
    pub fn applications(&self) -> &[RuleApplication] {
        &self.applications
    }

    /// Returns `true` if at least one rewrite rule fired.
    pub fn changed(&self) -> bool {
        !self.applications.is_empty()
    }

    /// Returns how many original DAG nodes still admitted a local rewrite
    /// after [`DEFAULT_LOCAL_REWRITE_FUEL`] applications.
    ///
    /// Exhaustion is an optimization diagnostic, not an error: the returned
    /// term remains exactly denotation-preserving.
    pub fn local_fuel_exhaustions(&self) -> u64 {
        self.local_fuel_exhaustions
    }

    /// Returns how much precondition checking the pass actually performed.
    ///
    /// Every application in [`Self::applications`] passed the structural tier;
    /// the audit says how many additionally passed the semantic one, and how
    /// many the semantic tier could not reach.
    pub fn precondition_audit(&self) -> PreconditionAudit {
        self.audit
    }

    fn record(&mut self, rule_id: &'static str, before: TermId, after: TermId) {
        self.applications.push(RuleApplication {
            rule_id: rewrite_id(rule_id),
            before,
            after,
        });
    }

    fn record_local_fuel_exhaustion(&mut self) {
        self.local_fuel_exhaustions += 1;
    }
}

/// One local rule application.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuleApplication {
    /// Stable rewrite rule ID.
    pub rule_id: RewriteRuleId,
    /// Term being rewritten.
    pub before: TermId,
    /// Replacement term.
    pub after: TermId,
}

/// Number of deterministic sample assignments the denotation guard uses.
///
/// Sample 0 binds every symbol to the zero/false element, sample 1 to the
/// all-ones/true element, and samples 2 and 3 are seeded pseudorandom. The
/// extremes are not decoration: identity, annihilator, and saturation rules are
/// exactly the ones whose masking bugs hide at the corners, and a purely random
/// sample hits an all-ones bit-vector with probability `2^-w`.
pub const DENOTATION_GUARD_SAMPLES: usize = 4;

/// Largest bit-vector width the denotation guard samples.
///
/// Above this, [`Value::Bv`] gives way to the wide-limb representation and the
/// symbol is left unbound, which the audit counts as unchecked rather than as
/// checked-and-passed.
const DENOTATION_GUARD_MAX_BV_WIDTH: u32 = 128;

/// How hard the canonicalizer checks that a rule stayed inside its precondition.
///
/// The structural tier is not optional and is not represented here: every
/// committed rewrite is always checked against its rule's
/// [`PreconditionGuard`] and for sort agreement, in every build. This policy
/// selects only whether the *semantic* tier also runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum PreconditionPolicy {
    /// Structural guards only: declared operator scope and sort agreement.
    ///
    /// Both are `O(1)` per application, so this tier is always on.
    Structural,
    /// Structural guards plus the denotation guard.
    ///
    /// Every default manifest rule declares [`Preservation::Denotation`] with
    /// [`ModelProjection::Identity`]. That declaration *is* the semantic
    /// precondition, and this tier holds it to it: each committed rewrite is
    /// evaluated on both sides under [`DENOTATION_GUARD_SAMPLES`] fixed
    /// assignments by the `axeyum-ir` ground evaluator — an independent code
    /// path from the matcher that decided to fire — and any disagreement is a
    /// refusal, not a rewrite.
    ///
    /// Cost is linear in the pass, not quadratic: the sample assignments are
    /// fixed for the whole pass and one evaluator memo per sample is carried
    /// across every application, so each arena node is evaluated at most
    /// [`DENOTATION_GUARD_SAMPLES`] times in total.
    #[default]
    Denotational,
}

/// Why a committed rewrite was refused.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PreconditionViolation {
    /// The rule fired on an operator outside its declared scope.
    OperatorOutOfScope {
        /// The operator the rule actually fired on.
        op: Op,
    },
    /// The rewrite changed the term's sort, which no rewrite may do.
    SortChanged {
        /// Sort of the term before the rewrite.
        before: Sort,
        /// Sort of the replacement term.
        after: Sort,
    },
    /// A [`Preservation::Denotation`] rule changed the term's value.
    DenotationChanged {
        /// Index of the sample assignment that disagreed.
        sample: usize,
        /// Value of the original term under that assignment.
        before: Value,
        /// Value of the replacement term under that assignment.
        after: Value,
    },
    /// The committed rule ID is not an enabled rule of the governing manifest,
    /// so it has no precondition to check against.
    UnknownRule,
}

impl core::fmt::Display for PreconditionViolation {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            PreconditionViolation::OperatorOutOfScope { op } => {
                write!(f, "fired on operator {op:?}, which is outside its scope")
            }
            PreconditionViolation::SortChanged { before, after } => {
                write!(f, "changed sort from {before:?} to {after:?}")
            }
            PreconditionViolation::DenotationChanged {
                sample,
                before,
                after,
            } => write!(
                f,
                "changed denotation under sample assignment #{sample}: {before:?} became {after:?}"
            ),
            PreconditionViolation::UnknownRule => {
                write!(f, "is not an enabled rule of the governing manifest")
            }
        }
    }
}

/// How much precondition checking actually happened during a pass.
///
/// A guard that silently declines to check is the defect it was built to
/// prevent, so coverage is reported rather than assumed: compare
/// [`Self::applications`] against [`Self::denotation_checked`] to see how much
/// of a pass the semantic tier really covered.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct PreconditionAudit {
    applications: u64,
    scope_checked: u64,
    scope_unconstrained: u64,
    denotation_checked: u64,
    denotation_unavailable: u64,
}

impl PreconditionAudit {
    /// Rewrites committed during the pass. Every one passed the structural tier.
    pub fn applications(&self) -> u64 {
        self.applications
    }

    /// Applications whose root operator was checked against a declared operator
    /// scope.
    pub fn scope_checked(&self) -> u64 {
        self.scope_checked
    }

    /// Applications by a rule declaring [`PreconditionGuard::AnyOperator`], for
    /// which no operator scope could be checked.
    pub fn scope_unconstrained(&self) -> u64 {
        self.scope_unconstrained
    }

    /// Applications on which at least one sample assignment produced a defined
    /// value on both sides and the two agreed.
    pub fn denotation_checked(&self) -> u64 {
        self.denotation_checked
    }

    /// Applications the denotation guard was asked to check but could not, on
    /// any sample — an unbound symbol of an unsampled sort (array, real,
    /// datatype, uninterpreted, wide bit-vector), an uninterpreted function
    /// application, or a partial operator that the evaluator refused.
    ///
    /// This is a coverage hole, not a pass. It is reported so it can be
    /// measured instead of assumed away.
    pub fn denotation_unavailable(&self) -> u64 {
        self.denotation_unavailable
    }
}

/// A rewrite rule caught firing outside its declared precondition.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreconditionFailure {
    /// The rule that fired.
    pub rule: RewriteRuleId,
    /// The term the rule was applied to.
    pub before: TermId,
    /// The replacement the rule produced.
    pub after: TermId,
    /// What the rule violated.
    pub violation: PreconditionViolation,
}

/// Errors from canonicalization.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RewriteError {
    /// Term construction or evaluation failed while rebuilding a well-typed
    /// term.
    Ir(IrError),
    /// A rewrite rule fired outside its declared precondition.
    ///
    /// The rewrite is refused, not applied: the canonicalizer returns this
    /// error instead of silently emitting a term it cannot justify.
    ///
    /// Boxed because [`PreconditionViolation::DenotationChanged`] carries two
    /// [`Value`]s, and this error rides on the return type of the default
    /// canonicalization path — a large `Err` variant would cost every
    /// successful rewrite.
    PreconditionViolated(Box<PreconditionFailure>),
}

impl From<IrError> for RewriteError {
    fn from(error: IrError) -> Self {
        Self::Ir(error)
    }
}

impl core::fmt::Display for RewriteError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            RewriteError::Ir(error) => write!(f, "IR error during rewrite: {error}"),
            RewriteError::PreconditionViolated(failure) => write!(
                f,
                "rewrite rule `{}` violated its precondition: it {}",
                failure.rule.as_str(),
                failure.violation
            ),
        }
    }
}

impl core::error::Error for RewriteError {}

/// Canonicalizes one term using the default denotation-preserving rule set.
///
/// # Errors
///
/// Returns [`RewriteError::Ir`] if rebuilding a term fails.
pub fn canonicalize(
    arena: &mut TermArena,
    root: TermId,
) -> Result<CanonicalizeOutcome, RewriteError> {
    Canonicalizer::default().canonicalize(arena, root)
}

/// Canonicalizes multiple terms using the default denotation-preserving rule
/// set.
///
/// # Errors
///
/// Returns [`RewriteError::Ir`] if rebuilding a term fails.
pub fn canonicalize_terms(
    arena: &mut TermArena,
    roots: &[TermId],
) -> Result<CanonicalizeTermsOutcome, RewriteError> {
    Canonicalizer::default().canonicalize_terms(arena, roots)
}

/// Returns the default rewrite manifest.
///
/// All rules in this manifest are exact-denotation rules with identity model
/// projection.
///
/// # Panics
///
/// Panics only if the statically declared default rule table violates the
/// manifest contract.
pub fn default_manifest() -> RewriteManifest {
    RewriteManifest::new(default_rules()).expect("default rewrite manifest is valid")
}

#[allow(clippy::too_many_lines)]
fn default_rules() -> Vec<RewriteRule> {
    vec![
        rule(
            BOOL_CONST_FOLD,
            "Boolean constant fold",
            "all operands are Boolean constants and the result sort is Bool",
        ),
        rule(
            BOOL_DOUBLE_NOT,
            "Double Boolean negation",
            "`not` applied to a `not` term",
        ),
        rule(
            BOOL_AND_IDENTITY,
            "Boolean and identity",
            "`and` with one operand equal to true",
        ),
        rule(
            BOOL_AND_ANNIHILATOR,
            "Boolean and annihilator",
            "`and` with one operand equal to false",
        ),
        rule(
            BOOL_AND_IDEMPOTENT,
            "Boolean and idempotence",
            "`and` with structurally identical operands",
        ),
        rule(
            BOOL_OR_IDENTITY,
            "Boolean or identity",
            "`or` with one operand equal to false",
        ),
        rule(
            BOOL_OR_ANNIHILATOR,
            "Boolean or annihilator",
            "`or` with one operand equal to true",
        ),
        rule(
            BOOL_OR_IDEMPOTENT,
            "Boolean or idempotence",
            "`or` with structurally identical operands",
        ),
        rule(
            BOOL_XOR_IDENTITY,
            "Boolean xor identity",
            "`xor` with one operand equal to false",
        ),
        rule(
            BOOL_XOR_SELF,
            "Boolean xor self-cancellation",
            "`xor` with structurally identical operands",
        ),
        rule(
            BOOL_IMPLIES_CONST,
            "Boolean implication constant identities",
            "`=>` with a constant antecedent or consequent",
        ),
        rule(
            BOOL_IMPLIES_REFLEXIVE,
            "Boolean implication reflexivity",
            "`=>` with structurally identical operands",
        ),
        rule(
            EQ_REFLEXIVE,
            "Equality reflexivity",
            "`=` with structurally identical operands",
        ),
        rule(
            EQ_ALPHA_EQUIVALENT,
            "Equality of alpha-equivalent quantified formulas",
            "`=` whose two operands are both quantifiers and differ only in the names of their bound variables",
        ),
        rule(
            QUANT_NEGATION_DUALITY,
            "Quantifier negation duality",
            "`(not (forall x b))` / `(not (exists x b))` — negation exchanges the two quantifiers",
        ),
        rule(
            EQ_BOOL_CONST,
            "Boolean equality with a constant",
            "`=` of a Boolean term with a Boolean constant (`true`/`false`)",
        ),
        rule(
            BV_EQ_ADD_CONSTANT_CANCEL,
            "Bit-vector additive constant cancellation across equality",
            "a same-width bit-vector equality between a constant and an associative `bvadd` containing at least one constant and one symbolic leaf",
        ),
        rule(
            SELECT_STORE_SAME,
            "Array read-over-write same index",
            "`(select (store a i v) i)` — selecting at the just-written index",
        ),
        rule(
            SELECT_CONST_ARRAY,
            "Array select of a constant array",
            "`(select (const-array v) i)` — every index of a constant array is `v`",
        ),
        rule(
            BV_COMPARE_REFLEXIVE,
            "Bit-vector comparison reflexivity",
            "a `bvult`/`bvule`/`bvugt`/`bvuge`/`bvslt`/`bvsle`/`bvsgt`/`bvsge` with structurally identical operands",
        ),
        rule(
            BV_COMPARE_SATURATE,
            "Bit-vector unsigned comparison saturation",
            "an unsigned `bvult`/`bvule`/`bvugt`/`bvuge` against 0 or all-ones that is a tautology/contradiction",
        ),
        rule(
            ITE_CONST_CONDITION,
            "If-then-else constant condition",
            "`ite` with a constant Boolean condition",
        ),
        rule(
            ITE_SAME_BRANCHES,
            "If-then-else same branches",
            "`ite` with structurally identical branches",
        ),
        rule(
            ITE_BOOL_IDENTITY,
            "If-then-else Boolean identity",
            "`ite` of a Boolean condition with branches `true`/`false` is the condition",
        ),
        rule(
            BV_CONST_FOLD,
            "Bit-vector constant fold",
            "all operands are constants and the result sort is a bit-vector",
        ),
        rule(
            INT_CONST_FOLD,
            "Ground integer constant fold",
            "every operand is an `Int` literal and the operator's SMT-LIB value is uniquely determined by them (so NOT `div`/`mod` by a zero divisor, which SMT-LIB leaves underspecified)",
        ),
        rule(
            BV_DOUBLE_NOT,
            "Double bit-vector complement",
            "`bvnot` applied to a `bvnot` term",
        ),
        rule(
            BV_DOUBLE_NEG,
            "Double bit-vector negation",
            "`bvneg` applied to a `bvneg` term",
        ),
        rule(
            BV_ADD_ZERO,
            "Bit-vector addition identity",
            "`bvadd` with one operand equal to zero",
        ),
        rule(
            BV_ADD_CONSTANT_CHAIN,
            "Bit-vector addition constant-chain fold",
            "an associative `bvadd` tree with at least two constant leaves; constants are summed modulo the common width",
        ),
        rule(
            BV_SUB_ZERO,
            "Bit-vector subtraction identity",
            "`bvsub` with the right operand equal to zero",
        ),
        rule(
            BV_SUB_SELF,
            "Bit-vector subtraction self-cancellation",
            "`bvsub` with structurally identical operands",
        ),
        rule(
            BV_MUL_ONE,
            "Bit-vector multiplication identity",
            "`bvmul` with one operand equal to one",
        ),
        rule(
            BV_MUL_ZERO,
            "Bit-vector multiplication zero",
            "`bvmul` with one operand equal to zero",
        ),
        rule(
            BV_MUL_POW2,
            "Bit-vector multiply by power of two",
            "`bvmul` with a power-of-two constant operand",
        ),
        rule(
            BV_UDIV_POW2,
            "Unsigned divide by power of two",
            "`bvudiv` whose divisor (second operand) is a power-of-two constant",
        ),
        rule(
            BV_UREM_POW2,
            "Unsigned remainder by power of two",
            "`bvurem` whose divisor (second operand) is a power-of-two constant",
        ),
        rule(
            BV_AND_IDENTITY,
            "Bit-vector and all-ones identity",
            "`bvand` with one operand equal to all ones",
        ),
        rule(
            BV_AND_ZERO,
            "Bit-vector and zero",
            "`bvand` with one operand equal to zero",
        ),
        rule(
            BV_AND_IDEMPOTENT,
            "Bit-vector and idempotence",
            "`bvand` with structurally identical operands",
        ),
        rule(
            BV_OR_IDENTITY,
            "Bit-vector or zero identity",
            "`bvor` with one operand equal to zero",
        ),
        rule(
            BV_OR_ONES,
            "Bit-vector or all-ones",
            "`bvor` with one operand equal to all ones",
        ),
        rule(
            BV_OR_IDEMPOTENT,
            "Bit-vector or idempotence",
            "`bvor` with structurally identical operands",
        ),
        rule(
            BV_XOR_IDENTITY,
            "Bit-vector xor zero identity",
            "`bvxor` with one operand equal to zero",
        ),
        rule(
            BV_XOR_SELF,
            "Bit-vector xor self-cancellation",
            "`bvxor` with structurally identical operands",
        ),
        rule(
            BV_SHIFT_ZERO,
            "Bit-vector shift-by-zero identity",
            "`bvshl`, `bvlshr`, or `bvashr` with a zero shift amount",
        ),
        rule(
            BV_EXTRACT_WHOLE,
            "Bit-vector whole extract identity",
            "`extract` over the full input width",
        ),
        rule(
            BV_EXTRACT_NESTED,
            "Nested bit-vector extract composition",
            "`extract` of an `extract`, with the outer inclusive indices translated by the inner low index",
        ),
        rule(
            BV_EXTRACT_CONCAT,
            "Extract of concat slice selection",
            "`extract` whose range lies entirely within one side of a `concat`",
        ),
        rule(
            BV_EXTRACT_CONCAT_STRADDLE,
            "Extract straddling a concat boundary",
            "`extract(hi, lo, concat(high, low))` where `lo < width(low) <= hi`",
        ),
        rule(
            BV_EXTRACT_EXTEND,
            "Extract within the original bits of an extend",
            "`extract` over a `zero_extend`/`sign_extend` whose high index lies below the original width",
        ),
        rule(
            BV_EXTRACT_EXTEND_HIGH,
            "Extract within added extension bits",
            "`extract` over a `zero_extend`/`sign_extend` whose low index is at least the original width",
        ),
        rule(
            BV_EXTRACT_EXTEND_STRADDLE,
            "Extract straddling an extension boundary",
            "`extract` over a `zero_extend`/`sign_extend` where `lo < original width <= hi`",
        ),
        rule(
            BV_EXTRACT_BITWISE,
            "Extract distributes through bitwise operators",
            "`extract` of `bvnot` or a binary bitwise operator (`bvand`/`bvor`/`bvxor`/`bvnand`/`bvnor`/`bvxnor`)",
        ),
        rule(
            BV_EXTRACT_ITE,
            "Extract distributes through bit-vector ite",
            "`extract` of a bit-vector `ite`, slicing both value branches while retaining the condition",
        ),
        rule(
            BV_CONCAT_EXTRACT,
            "Concat of adjacent extracts of the same term",
            "`concat` of two `extract`s over the same term with adjacent (gap-free, overlap-free) ranges",
        ),
        rule(
            BV_EXTEND_ZERO,
            "Bit-vector zero-width extension identity",
            "`zero_extend` or `sign_extend` by zero bits",
        ),
        rule(
            BV_ROTATE_ZERO,
            "Bit-vector rotate-by-zero identity",
            "`rotate_left` or `rotate_right` by zero bits",
        ),
        rule(
            COMMUTATIVE_ORDER,
            "Commutative operand order",
            "a commutative operator with operands out of canonical order: AC operators (`and`/`or`/`xor`/`bvadd`/`bvmul`/`bvand`/`bvor`/`bvxor`/`bvxnor`) are flattened across their nested same-op tree and the operands sorted by ascending `TermId`; commutative-only operators (`=`/`bvnand`/`bvnor`) have just their two operands sorted",
        ),
    ]
}

fn rule(id: &str, name: &str, precondition: &str) -> RewriteRule {
    RewriteRule {
        id: RewriteRuleId::new(id).expect("static rewrite rule ID is valid"),
        name: name.to_owned(),
        precondition: precondition.to_owned(),
        guard: default_guard(id),
        preservation: Preservation::Denotation,
        projection: ModelProjection::Identity,
        tests: vec![
            RewriteTestRoute::ExhaustiveSmallWidth,
            RewriteTestRoute::OracleDifferential,
        ],
        enabled_by_default: true,
    }
}

fn ops(list: &[Op]) -> PreconditionGuard {
    PreconditionGuard::RootOperators(list.to_vec())
}

/// The machine-checked operator scope of each default rule.
///
/// These are read off the **dispatch**, not off the precondition prose. The
/// prose is what a human is told; this is what the canonicalizer enforces, and
/// deriving one from the other would make the check a restatement of the thing
/// it is supposed to catch. Where the two disagree, the disagreement is the
/// finding — see `guard_table_matches_the_rules_that_actually_fire`, which
/// drives every default rule and asserts the operator it fired on was inside
/// the scope declared here.
///
/// # Panics
///
/// Panics if a rule is added to [`default_rules`] without a scope here. That is
/// deliberate: a rule with no declared scope has no enforceable precondition,
/// and the panic surfaces at [`default_manifest`], which every manifest test
/// calls.
#[allow(clippy::too_many_lines)]
fn default_guard(id: &str) -> PreconditionGuard {
    const COMPARISONS: &[Op] = &[
        Op::BvUlt,
        Op::BvUle,
        Op::BvUgt,
        Op::BvUge,
        Op::BvSlt,
        Op::BvSle,
        Op::BvSgt,
        Op::BvSge,
    ];
    const EXTRACT: &[Op] = &[Op::Extract { hi: 0, lo: 0 }];

    match id {
        // The two generic constant folds are gated on the *operands* being
        // literals (`all_constant`), which is independent of the operator, so
        // there is no honest operator scope to declare. Their precondition is
        // enforced semantically instead.
        BOOL_CONST_FOLD | BV_CONST_FOLD => PreconditionGuard::AnyOperator,
        // ...unlike the integer fold, whose dispatch (`fold_ground_int`) does
        // enumerate its operators, so it gets a real structural scope.
        INT_CONST_FOLD => ops(&[
            Op::IntNeg,
            Op::IntAdd,
            Op::IntSub,
            Op::IntMul,
            Op::IntAbs,
            Op::IntPow2,
            Op::IntLt,
            Op::IntLe,
            Op::IntGt,
            Op::IntGe,
            Op::IntDiv,
            Op::IntMod,
            Op::Eq,
        ]),
        BOOL_DOUBLE_NOT | QUANT_NEGATION_DUALITY => ops(&[Op::BoolNot]),
        BOOL_AND_IDENTITY | BOOL_AND_ANNIHILATOR | BOOL_AND_IDEMPOTENT => ops(&[Op::BoolAnd]),
        BOOL_OR_IDENTITY | BOOL_OR_ANNIHILATOR | BOOL_OR_IDEMPOTENT => ops(&[Op::BoolOr]),
        BOOL_XOR_IDENTITY | BOOL_XOR_SELF => ops(&[Op::BoolXor]),
        BOOL_IMPLIES_CONST | BOOL_IMPLIES_REFLEXIVE => ops(&[Op::BoolImplies]),
        EQ_REFLEXIVE | EQ_ALPHA_EQUIVALENT | EQ_BOOL_CONST | BV_EQ_ADD_CONSTANT_CANCEL => {
            ops(&[Op::Eq])
        }
        SELECT_STORE_SAME | SELECT_CONST_ARRAY => ops(&[Op::Select]),
        BV_COMPARE_REFLEXIVE => ops(COMPARISONS),
        // Saturation is unsigned-only: `rewrite_bv_compare` matches just the
        // four unsigned comparisons for this rule, and the prose agrees.
        BV_COMPARE_SATURATE => ops(&[Op::BvUlt, Op::BvUle, Op::BvUgt, Op::BvUge]),
        ITE_CONST_CONDITION | ITE_SAME_BRANCHES | ITE_BOOL_IDENTITY => ops(&[Op::Ite]),
        BV_DOUBLE_NOT => ops(&[Op::BvNot]),
        BV_DOUBLE_NEG => ops(&[Op::BvNeg]),
        BV_ADD_ZERO | BV_ADD_CONSTANT_CHAIN => ops(&[Op::BvAdd]),
        BV_SUB_ZERO | BV_SUB_SELF => ops(&[Op::BvSub]),
        BV_MUL_ONE | BV_MUL_ZERO | BV_MUL_POW2 => ops(&[Op::BvMul]),
        BV_UDIV_POW2 => ops(&[Op::BvUdiv]),
        BV_UREM_POW2 => ops(&[Op::BvUrem]),
        BV_AND_IDENTITY | BV_AND_ZERO | BV_AND_IDEMPOTENT => ops(&[Op::BvAnd]),
        BV_OR_IDENTITY | BV_OR_ONES | BV_OR_IDEMPOTENT => ops(&[Op::BvOr]),
        BV_XOR_IDENTITY | BV_XOR_SELF => ops(&[Op::BvXor]),
        BV_SHIFT_ZERO => ops(&[Op::BvShl, Op::BvLshr, Op::BvAshr]),
        BV_EXTRACT_WHOLE
        | BV_EXTRACT_NESTED
        | BV_EXTRACT_CONCAT
        | BV_EXTRACT_CONCAT_STRADDLE
        | BV_EXTRACT_EXTEND
        | BV_EXTRACT_EXTEND_HIGH
        | BV_EXTRACT_EXTEND_STRADDLE
        | BV_EXTRACT_BITWISE
        | BV_EXTRACT_ITE => ops(EXTRACT),
        BV_CONCAT_EXTRACT => ops(&[Op::Concat]),
        BV_EXTEND_ZERO => ops(&[Op::ZeroExt { by: 0 }, Op::SignExt { by: 0 }]),
        BV_ROTATE_ZERO => ops(&[Op::RotateLeft { by: 0 }, Op::RotateRight { by: 0 }]),
        // The union of `is_ac` and `is_commutative`.
        COMMUTATIVE_ORDER => ops(&[
            Op::BoolAnd,
            Op::BoolOr,
            Op::BoolXor,
            Op::BvAdd,
            Op::BvMul,
            Op::BvAnd,
            Op::BvOr,
            Op::BvXor,
            Op::BvXnor,
            Op::Eq,
            Op::BvNand,
            Op::BvNor,
        ]),
        other => panic!("default rewrite rule `{other}` declares no precondition guard"),
    }
}

fn rewrite_id(id: &str) -> RewriteRuleId {
    RewriteRuleId::new(id).expect("static rewrite rule ID is valid")
}

/// The precondition guard, evaluated at the point a rewrite is committed.
///
/// This is the whole point of the manifest carrying a machine-checked companion
/// to its prose: a rule that fires outside its precondition is refused here,
/// rather than producing a term that every downstream stage — the bit-blaster,
/// the SAT core, the DRAT checker — would certify perfectly well, because they
/// would all be certifying the wrong formula.
struct PreconditionCheck<'m> {
    guards: BTreeMap<&'m str, &'m PreconditionGuard>,
    policy: PreconditionPolicy,
    /// One fixed assignment per sample, chosen once for the whole pass, paired
    /// with the evaluator memo carried across every application. Fixing the
    /// assignments is what makes the guard linear rather than quadratic.
    samples: Vec<(Assignment, HashMap<TermId, Value>)>,
    audit: PreconditionAudit,
}

impl<'m> PreconditionCheck<'m> {
    fn new(manifest: &'m RewriteManifest, policy: PreconditionPolicy, arena: &TermArena) -> Self {
        let samples = match policy {
            PreconditionPolicy::Structural => Vec::new(),
            PreconditionPolicy::Denotational => (0..DENOTATION_GUARD_SAMPLES)
                .map(|index| (sample_assignment(arena, index), HashMap::new()))
                .collect(),
        };
        Self {
            guards: manifest.enabled_guards(),
            policy,
            samples,
            audit: PreconditionAudit::default(),
        }
    }

    /// Returns `true` if the caller must materialize the exact local pre-image
    /// of the rewrite. Only the semantic tier evaluates it.
    fn needs_pre_image(&self) -> bool {
        self.policy == PreconditionPolicy::Denotational
    }

    /// Checks one committed rewrite, returning `Err` if the rule fired outside
    /// its precondition.
    fn check(
        &mut self,
        arena: &TermArena,
        rule_id: &str,
        op: Op,
        before: TermId,
        after: TermId,
    ) -> Result<(), RewriteError> {
        let refuse = |violation| {
            Err(RewriteError::PreconditionViolated(Box::new(
                PreconditionFailure {
                    rule: rewrite_id(rule_id),
                    before,
                    after,
                    violation,
                },
            )))
        };

        let Some(guard) = self.guards.get(rule_id) else {
            return refuse(PreconditionViolation::UnknownRule);
        };
        self.audit.applications += 1;

        // Tier A, always on.
        match guard {
            PreconditionGuard::AnyOperator => self.audit.scope_unconstrained += 1,
            PreconditionGuard::RootOperators(_) => {
                if !guard.admits(op) {
                    return refuse(PreconditionViolation::OperatorOutOfScope { op });
                }
                self.audit.scope_checked += 1;
            }
        }
        let before_sort = arena.sort_of(before);
        let after_sort = arena.sort_of(after);
        if before_sort != after_sort {
            return refuse(PreconditionViolation::SortChanged {
                before: before_sort,
                after: after_sort,
            });
        }

        // Tier B, policy-gated.
        if self.policy == PreconditionPolicy::Structural {
            return Ok(());
        }
        let mut compared = false;
        for (sample, (assignment, memo)) in self.samples.iter_mut().enumerate() {
            // An evaluator error is a *coverage hole*, not a pass: partial
            // operators and unsampled sorts simply have no value to compare
            // here. It is counted, never swallowed.
            let Ok(before_value) = eval_with_memo(arena, before, assignment, memo) else {
                continue;
            };
            let Ok(after_value) = eval_with_memo(arena, after, assignment, memo) else {
                continue;
            };
            if before_value != after_value {
                return refuse(PreconditionViolation::DenotationChanged {
                    sample,
                    before: before_value,
                    after: after_value,
                });
            }
            compared = true;
        }
        if compared {
            self.audit.denotation_checked += 1;
        } else {
            self.audit.denotation_unavailable += 1;
        }
        Ok(())
    }
}

/// Builds sample assignment `index` over every symbol currently in `arena`.
///
/// Samples 0 and 1 are the zero and all-ones corners; the rest are seeded
/// pseudorandom. Symbols of sorts with no cheap sampling (arrays, reals,
/// datatypes, uninterpreted carriers, bit-vectors wider than
/// [`DENOTATION_GUARD_MAX_BV_WIDTH`]) are left unbound, which makes the
/// evaluator decline and the audit record a coverage hole.
fn sample_assignment(arena: &TermArena, index: usize) -> Assignment {
    let mut assignment = Assignment::new();
    for (symbol, _name, sort) in arena.symbols() {
        let seed = splitmix(
            (symbol.index() as u64)
                .wrapping_mul(0x9e37_79b9_7f4a_7c15)
                .wrapping_add(index as u64 + 1),
        );
        if let Some(value) = sample_value(sort, index, seed) {
            assignment.set(symbol, value);
        }
    }
    assignment
}

fn sample_value(sort: Sort, index: usize, seed: u64) -> Option<Value> {
    match sort {
        Sort::Bool => Some(Value::Bool(match index {
            0 => false,
            1 => true,
            _ => seed & 1 == 1,
        })),
        Sort::BitVec(width) if width <= DENOTATION_GUARD_MAX_BV_WIDTH => {
            let all_ones = mask(width);
            let value = match index {
                0 => 0,
                1 => all_ones,
                _ => (u128::from(seed) | (u128::from(splitmix(seed)) << 64)) & all_ones,
            };
            Some(Value::Bv { width, value })
        }
        Sort::Int => Some(Value::Int(match index {
            0 => 0,
            1 => 1,
            _ => i128::from(seed % 64) - 32,
        })),
        _ => None,
    }
}

fn splitmix(seed: u64) -> u64 {
    let mut x = seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

fn canonicalize_root(
    arena: &mut TermArena,
    root: TermId,
    enabled: &BTreeSet<&str>,
    check: &mut PreconditionCheck<'_>,
    memo: &mut HashMap<TermId, TermId>,
    report: &mut RewriteReport,
) -> Result<TermId, RewriteError> {
    canonicalize_root_bounded(
        arena,
        root,
        enabled,
        check,
        memo,
        report,
        DEFAULT_LOCAL_REWRITE_FUEL,
    )
}

#[allow(clippy::too_many_arguments)]
fn canonicalize_root_bounded(
    arena: &mut TermArena,
    root: TermId,
    enabled: &BTreeSet<&str>,
    check: &mut PreconditionCheck<'_>,
    memo: &mut HashMap<TermId, TermId>,
    report: &mut RewriteReport,
    local_fuel: usize,
) -> Result<TermId, RewriteError> {
    assert!(local_fuel > 0, "local rewrite fuel must be positive");
    let mut stack = vec![(root, false)];

    while let Some((term, children_ready)) = stack.pop() {
        if memo.contains_key(&term) {
            continue;
        }

        let node = arena.node(term).clone();
        match node {
            TermNode::BoolConst(_)
            | TermNode::BvConst { .. }
            | TermNode::WideBvConst(_)
            | TermNode::IntConst(_)
            | TermNode::WideIntConst(_)
            | TermNode::RealConst(_)
            | TermNode::Symbol(_) => {
                memo.insert(term, term);
            }
            TermNode::App { op, args } if children_ready => {
                let rewritten_args = args.iter().map(|arg| memo[arg]).collect::<Vec<_>>();
                let application = rewrite_app(arena, op, &rewritten_args, enabled)?;
                let mut rewritten = application.term;
                let mut local_applications = 0;
                if let Some(rule_id) = application.rule_id {
                    // Check the *local* step, not `term -> rewritten`: `term`
                    // still has its pre-canonicalization children, so a
                    // violation found against it could belong to any child
                    // rewrite. `App { op, rewritten_args }` is the exact
                    // pre-image of the rule that just fired, so a refusal here
                    // names the rule that is actually at fault. The rebuild is
                    // hash-consed, so it is usually already interned.
                    //
                    // The structural tier does not need it: its operator check
                    // reads `op` directly, and `term` has the same sort as the
                    // pre-image (child rewrites preserve sort, which this very
                    // guard enforces). So under a lowered policy the pre-image
                    // is not built at all, and no term is interned for a check
                    // that will not run.
                    let pre_image = if check.needs_pre_image() {
                        build_app(arena, op, &rewritten_args)?
                    } else {
                        term
                    };
                    check.check(arena, rule_id, op, pre_image, rewritten)?;
                    report.record(rule_id, term, rewritten);
                    local_applications = 1;
                }

                // A replacement root can expose another exact rule (for
                // example nested extraction followed by whole-slice removal).
                // Reconsider only the root and cap the chain so future rule
                // interactions cannot create an unbounded cold-path fixpoint.
                while local_applications > 0 && local_applications < local_fuel {
                    let TermNode::App { op, args } = arena.node(rewritten).clone() else {
                        break;
                    };
                    let next = rewrite_app(arena, op, &args, enabled)?;
                    let Some(rule_id) = next.rule_id else {
                        break;
                    };
                    if next.term == rewritten {
                        break;
                    }
                    check.check(arena, rule_id, op, rewritten, next.term)?;
                    report.record(rule_id, rewritten, next.term);
                    rewritten = next.term;
                    local_applications += 1;
                }

                if local_applications == local_fuel
                    && let TermNode::App { op, args } = arena.node(rewritten).clone()
                {
                    // Probe once to distinguish a consumed budget from an
                    // actual remaining rewrite. The probe may intern an
                    // unreachable exact term, but the returned root stays at
                    // the budget boundary.
                    let next = rewrite_app(arena, op, &args, enabled)?;
                    if next.rule_id.is_some() && next.term != rewritten {
                        report.record_local_fuel_exhaustion();
                    }
                }
                memo.insert(term, rewritten);
            }
            TermNode::App { args, .. } => {
                stack.push((term, true));
                for &arg in args.iter().rev() {
                    stack.push((arg, false));
                }
            }
        }
    }

    Ok(memo[&root])
}

struct LocalRewrite {
    term: TermId,
    rule_id: Option<&'static str>,
}

/// Rule ID of the deliberately WRONG rewrite used as the negative control.
///
/// `default_rules()` never contains it, so it cannot be enabled by any
/// production path; only a test that builds a manifest naming it explicitly can
/// make it fire. See [`CONTROL_WRONG_REWRITE`] for why it exists.
#[cfg(test)]
const CONTROL_WRONG_REWRITE: &str = "control.denotation_violation.v1";

/// A rewrite that is **wrong on purpose**: `bvadd(x, 0) -> bvnot(x)`.
///
/// Every guard needs a test that fails without it, and a guard against
/// denotation-changing rewrites can only be demonstrated by a rewrite that
/// changes denotation. A hand-built `before`/`after` pair fed straight to the
/// checker would test the checker but not the *wiring* — whether the
/// canonicalizer actually consults it before committing. This arm goes through
/// the identical commit path a real rule takes, so the control proves the
/// enforcement point, not just the predicate.
///
/// It is `#[cfg(test)]`, is keyed on a rule ID absent from the default
/// manifest, and is the shape of the defect this whole slice exists to catch:
/// a term the bit-blaster, the SAT core, and the DRAT checker would all
/// certify perfectly, because they would be certifying the wrong formula.
#[cfg(test)]
fn control_rewrite(
    arena: &mut TermArena,
    op: Op,
    args: &[TermId],
    enabled: &BTreeSet<&str>,
) -> Result<Option<LocalRewrite>, IrError> {
    if !enabled.contains(CONTROL_WRONG_REWRITE) || op != Op::BvAdd || args.len() != 2 {
        return Ok(None);
    }
    if !is_bv_zero(arena, args[1]) {
        return Ok(None);
    }
    let wrong = arena.bv_not(args[0])?;
    Ok(Some(applied(wrong, CONTROL_WRONG_REWRITE)))
}

#[cfg(not(test))]
#[allow(
    clippy::unnecessary_wraps,
    reason = "signature must match the `cfg(test)` arm, which can fail"
)]
fn control_rewrite(
    _arena: &mut TermArena,
    _op: Op,
    _args: &[TermId],
    _enabled: &BTreeSet<&str>,
) -> Result<Option<LocalRewrite>, IrError> {
    Ok(None)
}

#[allow(clippy::too_many_lines)]
fn rewrite_app(
    arena: &mut TermArena,
    op: Op,
    args: &[TermId],
    enabled: &BTreeSet<&str>,
) -> Result<LocalRewrite, IrError> {
    if let Some(control) = control_rewrite(arena, op, args, enabled)? {
        return Ok(control);
    }

    if all_constant(arena, args) {
        let rebuilt = build_app(arena, op, args)?;
        let result_sort = arena.sort_of(rebuilt);
        // DECLINE, do not fail, when the value has no constant-term encoding.
        //
        // `all_constant` is VACUOUSLY true for a NULLARY application, so every
        // nullary datatype constructor (`nil`, `zero`, an enum member) reached
        // `value_to_term`, which answers `SortMismatch { expected: "Bool or
        // BitVec", found: Datatype(n) }` for a `Value::Datatype`. That error
        // propagated out of `canonicalize_terms`, which has no partial-failure
        // mode, so ONE such subterm cost the whole query its entire
        // preprocessing pass — measured on the QF_DT parity list, 73 of the 81
        // gap files reported exactly `canonicalize failed: IR error during
        // rewrite: sort mismatch: expected Bool or BitVec, found (Datatype n)`.
        // Not folding is the identity rewrite, so declining is
        // denotation-preserving; the datatype route folds these itself
        // (`simplify_datatypes`, ADR-0022).
        if let Ok(folded) = value_to_term(arena, eval(arena, rebuilt, &Assignment::new())?) {
            // `Value` deliberately represents Float and RoundingMode values by their
            // bit patterns. Restore the original finite-domain sort after folding;
            // otherwise `FpFromBits(const)`/`RoundingModeFromBits(const)` silently
            // become plain bit-vectors and an enclosing well-sorted equality or ITE
            // fails to rebuild.
            let folded = match result_sort {
                Sort::Float { exp, sig } => arena.fp_from_bits(folded, exp, sig)?,
                Sort::RoundingMode => arena.rounding_mode_from_bits(folded)?,
                _ => folded,
            };
            let rule_id = match arena.sort_of(folded) {
                Sort::Bool => BOOL_CONST_FOLD,
                // `all_constant` matches only Bool/BV constants, so a folded term is
                // only ever Bool/BV here; the array and integer arms are unreachable.
                Sort::BitVec(_)
                | Sort::Array { .. }
                | Sort::Int
                | Sort::Real
                | Sort::RoundingMode
                | Sort::Datatype(_)
                | Sort::Uninterpreted(_)
                | Sort::Float { .. }
                | Sort::Seq(_) => BV_CONST_FOLD,
            };
            if enabled.contains(rule_id) {
                return Ok(applied(folded, rule_id));
            }
        }
    }

    // Ground integer arithmetic. `all_constant` above deliberately matches only
    // Bool/BV literals, so `(div 48 4)`, `(+ 11 1)`, `(<= 3 4)` and friends used to
    // survive canonicalization verbatim and reach the backend as *structure*. See
    // `fold_ground_int` for why that is expensive and for the div/mod-by-zero
    // carve-out that keeps the fold sound.
    if enabled.contains(INT_CONST_FOLD)
        && let Some(folded) = fold_ground_int(arena, op, args)?
    {
        return Ok(applied(folded, INT_CONST_FOLD));
    }

    // Commutative-operand canonicalization. Two flavours, both governed by the
    // `commutative.operand_order.v1` rule:
    //
    //   * AC operators (associative *and* commutative — `and`/`or`/`xor`,
    //     `bvadd`/`bvmul`/`bvand`/`bvor`/`bvxor`/`bvxnor`): flatten the whole
    //     nested same-op tree into one operand multiset, sort by ascending
    //     `TermId`, and rebuild a balanced tree over the sorted operands.
    //     So `a*(b*c)`, `(a*b)*c`, and `c*(a*b)` all canonicalize to the SAME
    //     term. This is denotation-preserving because the operator is both
    //     associative (regroup freely) and commutative (reorder freely).
    //   * Commutative-but-not-associative binary operators (`=`, `bvnand`,
    //     `bvnor`): only the two operands are sorted, never flattened — their
    //     grouping is meaningful, so `(= (= a b) c)` must keep its structure.
    //
    // The shared payoff: structurally-identical-operand rules (e.g. `=`
    // reflexivity) then fold goals such as `(= (a*(b*c)) (c*(a*b)))` to `true`
    // with no bit-blasting. The reorder is recorded only if no later rule fires
    // and the rebuilt term actually differs from the input application.
    let mut reordered = false;
    let normalized_args;
    let add_chain_enabled = op == Op::BvAdd && enabled.contains(BV_ADD_CONSTANT_CHAIN);
    let args = if is_ac(op) && (enabled.contains(COMMUTATIVE_ORDER) || add_chain_enabled) {
        if let Some(mut flat) = flatten_ac_bounded(arena, op, args, AC_REBUILD_MAX_OPERANDS) {
            if add_chain_enabled {
                let (normalized, folded) = fold_bv_add_constant_chain(arena, flat)?;
                flat = normalized;
                if folded {
                    let term = if flat.len() == 1 {
                        flat[0]
                    } else {
                        rebuild_balanced(arena, op, &flat)?
                    };
                    return Ok(applied(term, BV_ADD_CONSTANT_CHAIN));
                }
            }
            // A single operand or already-sorted flat list of the same length is a
            // no-op; only treat as a rewrite when the flattened/sorted operands
            // differ from the raw `args`.
            if !enabled.contains(COMMUTATIVE_ORDER) || flat.as_slice() == args {
                args
            } else {
                normalized_args = flat;
                reordered = true;
                normalized_args.as_slice()
            }
        } else {
            // Wide chain: keep the caller's association verbatim (see
            // `AC_REBUILD_MAX_OPERANDS`). Falling through with the original
            // `args` re-runs every op-specific rule below exactly as before —
            // only the flatten/sort/rebuild is skipped.
            args
        }
    } else if is_commutative(op) && args.len() == 2 && args[0] > args[1] {
        normalized_args = vec![args[1], args[0]];
        reordered = enabled.contains(COMMUTATIVE_ORDER);
        if reordered {
            normalized_args.as_slice()
        } else {
            args
        }
    } else {
        args
    };

    // AC flattening can yield more than two operands; the op-specific binary
    // rules below all assume exactly two. When the flattened operand list is
    // wider than binary, skip them and rebuild the canonical balanced AC
    // tree directly. (The binary const-fold/identity/idempotent rules would not
    // fire on the multiset form anyway: constants are folded bottom-up at each
    // binary node when the AC tree is rebuilt, and duplicates remain explicit.)
    if reordered && args.len() != 2 {
        return Ok(applied(
            rebuild_balanced(arena, op, args)?,
            COMMUTATIVE_ORDER,
        ));
    }

    let local = match op {
        Op::BoolNot => rewrite_bool_not(arena, args, enabled)?,
        Op::BoolAnd => rewrite_bool_and(arena, args, enabled),
        Op::BoolOr => rewrite_bool_or(arena, args, enabled),
        Op::BoolXor => rewrite_bool_xor(arena, args, enabled),
        Op::BoolImplies => rewrite_bool_implies(arena, args, enabled)?,
        Op::BvAdd => rewrite_bv_add(arena, args, enabled),
        Op::BvSub => rewrite_bv_sub(arena, args, enabled)?,
        Op::BvMul => rewrite_bv_mul(arena, args, enabled)?,
        Op::BvAnd => rewrite_bv_and(arena, args, enabled),
        Op::BvOr => rewrite_bv_or(arena, args, enabled),
        Op::BvXor => rewrite_bv_xor(arena, args, enabled)?,
        Op::BvShl | Op::BvLshr | Op::BvAshr => rewrite_bv_shift(arena, args, enabled),
        Op::BvUdiv => rewrite_bv_udiv(arena, args, enabled)?,
        Op::BvUrem => rewrite_bv_urem(arena, args, enabled)?,
        Op::BvNot => rewrite_bv_not(arena, args, enabled),
        Op::BvNeg => rewrite_bv_neg(arena, args, enabled),
        Op::Eq => rewrite_eq(arena, args, enabled)?,
        Op::BvUlt
        | Op::BvUgt
        | Op::BvSlt
        | Op::BvSgt
        | Op::BvUle
        | Op::BvUge
        | Op::BvSle
        | Op::BvSge => rewrite_bv_compare(arena, op, args, enabled),
        Op::Ite => rewrite_ite(arena, args, enabled),
        Op::Extract { hi, lo } => rewrite_extract(arena, hi, lo, args, enabled)?,
        Op::ZeroExt { by } | Op::SignExt { by } => rewrite_extend(by, args, enabled),
        Op::RotateLeft { by } | Op::RotateRight { by } => rewrite_rotate(by, args, enabled),
        Op::Concat => rewrite_concat(arena, args, enabled)?,
        Op::Select => rewrite_select(arena, args, enabled),
        Op::BvNand
        | Op::BvNor
        | Op::BvXnor
        | Op::BvSdiv
        | Op::BvSrem
        | Op::BvSmod
        | Op::BvComp
        | Op::Store
        | Op::ConstArray { .. }
        | Op::IntToReal
        | Op::RealToInt
        | Op::RealIsInt
        | Op::Bv2Nat
        | Op::Int2Bv { .. }
        | Op::FpFromBits { .. }
        | Op::RoundingModeFromBits
        | Op::Apply(_)
        | Op::IntNeg
        | Op::IntAdd
        | Op::IntSub
        | Op::IntMul
        | Op::IntDiv
        | Op::IntMod
        | Op::IntAbs
        | Op::IntPow2
        | Op::IntLt
        | Op::IntLe
        | Op::IntGt
        | Op::IntGe
        | Op::RealNeg
        | Op::RealAdd
        | Op::RealSub
        | Op::RealMul
        | Op::RealDiv
        | Op::RealLt
        | Op::RealLe
        | Op::RealGt
        | Op::RealGe
        | Op::Forall(_)
        | Op::Exists(_)
        | Op::DtConstruct { .. }
        | Op::DtSelect { .. }
        | Op::DtTest(_)
        // Sequences (ADR-0051, P2.7): no canonicalization rule yet — decline.
        | Op::SeqLen
        | Op::SeqEmpty(_)
        | Op::SeqUnit
        | Op::SeqConcat => None,
    };

    if let Some(local) = local {
        return Ok(local);
    }

    if reordered {
        return Ok(applied(build_app(arena, op, args)?, COMMUTATIVE_ORDER));
    }

    Ok(LocalRewrite {
        term: build_app(arena, op, args)?,
        rule_id: None,
    })
}

/// Returns `true` if `op` is commutative, so its binary operands may be reordered
/// without changing the term's denotation.
///
/// Only genuinely commutative operators are listed. Non-commutative operators
/// (`bvsub`, the div/rem family, shifts, comparisons, `concat`, `=>`, `ite`,
/// uninterpreted `apply`, and the array ops) are deliberately excluded: their
/// operand order is meaningful.
fn is_commutative(op: Op) -> bool {
    matches!(
        op,
        Op::BoolAnd
            | Op::BoolOr
            | Op::BoolXor
            | Op::Eq
            | Op::BvAdd
            | Op::BvMul
            | Op::BvAnd
            | Op::BvOr
            | Op::BvXor
            | Op::BvNand
            | Op::BvNor
            | Op::BvXnor
    )
}

/// Returns `true` if `op` is both associative **and** commutative, so a nested
/// tree of the same operator may be flattened into one operand multiset, sorted,
/// and rebuilt without changing the term's denotation.
///
/// The included set is exactly the AC operators: `and`/`or`/`xor`,
/// `bvadd`/`bvmul`/`bvand`/`bvor`/`bvxor`, and `bvxnor` (bitwise xnor is
/// associative — `NOT(a XOR b)` reduces to bitwise equivalence, which is
/// associative; confirmed by exhaustive small-width evaluation). Commutative but
/// **not** associative operators are deliberately excluded so they are never
/// flattened: `=` (a binary predicate; `(= (= a b) c)` is a distinct term),
/// `bvnand`, and `bvnor`. All non-commutative operators are excluded as well.
fn is_ac(op: Op) -> bool {
    matches!(
        op,
        Op::BoolAnd
            | Op::BoolOr
            | Op::BoolXor
            | Op::BvAdd
            | Op::BvMul
            | Op::BvAnd
            | Op::BvOr
            | Op::BvXor
            | Op::BvXnor
    )
}

/// Flattens the nested same-`op` tree rooted at `op(args…)` into a single operand
/// list (children whose op equals `op` are recursively inlined), then sorts the
/// operands by ascending `TermId`. The result is the canonical operand multiset
/// for an AC operator: `a*(b*c)`, `(a*b)*c`, and `c*(a*b)` all flatten to the
/// same sorted list. Duplicate operands are kept (the multiset is preserved), so
/// the transform is exact for every AC operator including the non-idempotent ones
/// (`bvadd`, `bvmul`, `bvxor`, `bvxnor`).
///
/// `op` must be an [`is_ac`] operator (so every same-op node is binary).
fn flatten_ac(arena: &TermArena, op: Op, args: &[TermId]) -> Vec<TermId> {
    flatten_ac_bounded(arena, op, args, usize::MAX)
        .expect("an unbounded AC collection cannot exhaust its operand limit")
}

/// Flattens at most `limit` leaves of one AC tree, returning `None` as soon as
/// another leaf proves the tree too wide. The explicit stack visits rightmost
/// operands first, so either a left- or right-associated wide spine reaches the
/// limit without traversing every older prefix. Complete results are sorted, so
/// this discovery order cannot affect the canonical operand multiset.
fn flatten_ac_bounded(
    arena: &TermArena,
    op: Op,
    args: &[TermId],
    limit: usize,
) -> Option<Vec<TermId>> {
    let mut operands = Vec::new();
    let mut pending = args.to_vec();
    while let Some(term) = pending.pop() {
        if let TermNode::App { op: inner, args } = arena.node(term)
            && *inner == op
        {
            pending.extend(args.iter().copied());
        } else {
            operands.push(term);
            if operands.len() > limit {
                return None;
            }
        }
    }
    operands.sort_unstable();
    Some(operands)
}

/// Combines the constant leaves of one flattened `bvadd` tree modulo its
/// common width. Returns `false` unless at least two constants are present, so a
/// single ordinary binary add does not pay for a replacement tree or claim the
/// chain rule. The already-owned flattened list is retained unchanged in that
/// common case. Symbolic leaves retain their multiplicity, and a changed result
/// is sorted for the same deterministic balanced rebuild used by AC ordering.
fn fold_bv_add_constant_chain(
    arena: &mut TermArena,
    mut args: Vec<TermId>,
) -> Result<(Vec<TermId>, bool), IrError> {
    let mut constants = 0usize;
    let mut scalar_sum: Option<(u32, u128)> = None;
    let mut wide_sum: Option<axeyum_ir::WideUint> = None;

    for &arg in &args {
        match arena.node(arg) {
            TermNode::BvConst { width, value } => {
                constants += 1;
                let sum = scalar_sum.get_or_insert((*width, 0));
                debug_assert_eq!(sum.0, *width, "well-typed bvadd has one width");
                sum.1 = sum.1.wrapping_add(*value) & mask(*width);
            }
            TermNode::WideBvConst(value) => {
                constants += 1;
                wide_sum = Some(wide_sum.map_or_else(|| value.clone(), |sum| sum.add(value)));
            }
            TermNode::BoolConst(_)
            | TermNode::IntConst(_)
            | TermNode::WideIntConst(_)
            | TermNode::RealConst(_)
            | TermNode::Symbol(_)
            | TermNode::App { .. } => {}
        }
    }

    if constants < 2 {
        return Ok((args, false));
    }

    let has_nonconstant = constants < args.len();
    args.retain(|&arg| {
        !matches!(
            arena.node(arg),
            TermNode::BvConst { .. } | TermNode::WideBvConst(_)
        )
    });
    let constant = if let Some((width, sum)) = scalar_sum {
        if has_nonconstant && sum == 0 {
            None
        } else {
            Some(arena.bv_const(width, sum)?)
        }
    } else if let Some(sum) = wide_sum {
        if has_nonconstant && sum.is_zero() {
            None
        } else {
            Some(arena.wide_bv_const(sum))
        }
    } else {
        unreachable!("two counted constants have a scalar or wide sum")
    };
    if let Some(constant) = constant {
        args.push(constant);
    }
    args.sort_unstable();
    Ok((args, true))
}

/// Rebuilds a deterministic balanced tree over `args` (length `>= 2`) using the
/// typed arena builders. Pairwise rounds preserve sorted operand order while
/// keeping large AC terms logarithmic-depth for downstream recursive visitors.
///
/// # Errors
///
/// Returns [`IrError`] if a rebuilt node violates the operator's sort contract,
/// which cannot happen when reassembling operands of a well-formed AC term.
fn rebuild_balanced(arena: &mut TermArena, op: Op, args: &[TermId]) -> Result<TermId, IrError> {
    let mut terms = args.to_vec();
    while terms.len() > 1 {
        let mut next = Vec::with_capacity(terms.len().div_ceil(2));
        let (pairs, remainder) = terms.as_chunks::<2>();
        for pair in pairs {
            next.push(build_app(arena, op, pair)?);
        }
        if let [last] = remainder {
            next.push(*last);
        }
        terms = next;
    }
    Ok(terms[0])
}

fn rewrite_bool_not(
    arena: &mut TermArena,
    args: &[TermId],
    enabled: &BTreeSet<&str>,
) -> Result<Option<LocalRewrite>, IrError> {
    if enabled.contains(BOOL_DOUBLE_NOT)
        && let TermNode::App {
            op: Op::BoolNot,
            args: inner,
        } = arena.node(args[0])
    {
        return Ok(Some(applied(inner[0], BOOL_DOUBLE_NOT)));
    }
    if enabled.contains(QUANT_NEGATION_DUALITY)
        && let Some(dual) = push_negation_through_quantifier(arena, args[0])?
    {
        return Ok(Some(applied(dual, QUANT_NEGATION_DUALITY)));
    }
    Ok(None)
}

/// `not (forall x. b) -> exists x. not b` and `not (exists x. b) -> forall x.
/// not b`: negation exchanges the two quantifiers. Returns `None` when
/// `quantified` is not a quantifier.
///
/// # Why this is denotation-preserving unconditionally
///
/// `forall x. b` is true in a structure exactly when `b` holds at every element
/// of `x`'s carrier, so its negation is true exactly when *some* element
/// falsifies `b` — which is `exists x. not b`. The dual reading gives the
/// `exists` case. Neither direction needs a non-empty carrier: over an empty
/// one, `forall x. b` is vacuously true and `exists x. not b` is vacuously
/// false, and both sides of the rewrite agree at `false` (SMT-LIB sorts are
/// non-empty in any case). It is likewise independent of what `b` is: `b` may
/// contain further quantifiers, may not mention `x` at all, and may reuse `x`
/// as an inner binder.
///
/// The rewrite performs **no substitution**. It flips the operator and wraps the
/// body in one `not`, leaving `b` byte-for-byte the term it was, so there is no
/// capture to avoid — the classic soundness hazard of quantifier rewriting is
/// structurally absent here rather than merely handled.
fn push_negation_through_quantifier(
    arena: &mut TermArena,
    quantified: TermId,
) -> Result<Option<TermId>, IrError> {
    let (var, body, is_forall) = match arena.node(quantified) {
        TermNode::App {
            op: Op::Forall(var),
            args,
        } => (*var, args[0], true),
        TermNode::App {
            op: Op::Exists(var),
            args,
        } => (*var, args[0], false),
        _ => return Ok(None),
    };
    let negated_body = arena.not(body)?;
    let dual = if is_forall {
        arena.exists(var, negated_body)?
    } else {
        arena.forall(var, negated_body)?
    };
    Ok(Some(dual))
}

/// `bvnot(bvnot x) -> x`. Bitwise complement is an involution, so two
/// complements cancel exactly under every assignment.
fn rewrite_bv_not(
    arena: &TermArena,
    args: &[TermId],
    enabled: &BTreeSet<&str>,
) -> Option<LocalRewrite> {
    if enabled.contains(BV_DOUBLE_NOT)
        && let TermNode::App {
            op: Op::BvNot,
            args: inner,
        } = arena.node(args[0])
    {
        return Some(applied(inner[0], BV_DOUBLE_NOT));
    }
    None
}

/// `bvneg(bvneg x) -> x`. Two's-complement negation is an involution
/// (`-(-x) = x mod 2^w` for every bit-vector, including the sign-bit-only
/// `INT_MIN` value), so two negations cancel exactly under every assignment.
fn rewrite_bv_neg(
    arena: &TermArena,
    args: &[TermId],
    enabled: &BTreeSet<&str>,
) -> Option<LocalRewrite> {
    if enabled.contains(BV_DOUBLE_NEG)
        && let TermNode::App {
            op: Op::BvNeg,
            args: inner,
        } = arena.node(args[0])
    {
        return Some(applied(inner[0], BV_DOUBLE_NEG));
    }
    None
}

fn rewrite_bool_and(
    arena: &mut TermArena,
    args: &[TermId],
    enabled: &BTreeSet<&str>,
) -> Option<LocalRewrite> {
    let [a, b] = [args[0], args[1]];
    if enabled.contains(BOOL_AND_ANNIHILATOR) {
        if is_bool(arena, a, false) {
            return Some(applied(a, BOOL_AND_ANNIHILATOR));
        }
        if is_bool(arena, b, false) {
            return Some(applied(b, BOOL_AND_ANNIHILATOR));
        }
    }
    if enabled.contains(BOOL_AND_IDENTITY) {
        if is_bool(arena, a, true) {
            return Some(applied(b, BOOL_AND_IDENTITY));
        }
        if is_bool(arena, b, true) {
            return Some(applied(a, BOOL_AND_IDENTITY));
        }
    }
    if enabled.contains(BOOL_AND_IDEMPOTENT) && a == b {
        return Some(applied(a, BOOL_AND_IDEMPOTENT));
    }
    None
}

fn rewrite_bool_or(
    arena: &mut TermArena,
    args: &[TermId],
    enabled: &BTreeSet<&str>,
) -> Option<LocalRewrite> {
    let [a, b] = [args[0], args[1]];
    if enabled.contains(BOOL_OR_ANNIHILATOR) {
        if is_bool(arena, a, true) {
            return Some(applied(a, BOOL_OR_ANNIHILATOR));
        }
        if is_bool(arena, b, true) {
            return Some(applied(b, BOOL_OR_ANNIHILATOR));
        }
    }
    if enabled.contains(BOOL_OR_IDENTITY) {
        if is_bool(arena, a, false) {
            return Some(applied(b, BOOL_OR_IDENTITY));
        }
        if is_bool(arena, b, false) {
            return Some(applied(a, BOOL_OR_IDENTITY));
        }
    }
    if enabled.contains(BOOL_OR_IDEMPOTENT) && a == b {
        return Some(applied(a, BOOL_OR_IDEMPOTENT));
    }
    None
}

fn rewrite_bool_xor(
    arena: &mut TermArena,
    args: &[TermId],
    enabled: &BTreeSet<&str>,
) -> Option<LocalRewrite> {
    let [a, b] = [args[0], args[1]];
    if enabled.contains(BOOL_XOR_IDENTITY) {
        if is_bool(arena, a, false) {
            return Some(applied(b, BOOL_XOR_IDENTITY));
        }
        if is_bool(arena, b, false) {
            return Some(applied(a, BOOL_XOR_IDENTITY));
        }
    }
    if enabled.contains(BOOL_XOR_SELF) && a == b {
        return Some(applied(arena.bool_const(false), BOOL_XOR_SELF));
    }
    None
}

fn rewrite_bool_implies(
    arena: &mut TermArena,
    args: &[TermId],
    enabled: &BTreeSet<&str>,
) -> Result<Option<LocalRewrite>, IrError> {
    let [a, b] = [args[0], args[1]];
    if enabled.contains(BOOL_IMPLIES_CONST) {
        if is_bool(arena, a, false) || is_bool(arena, b, true) {
            return Ok(Some(applied(arena.bool_const(true), BOOL_IMPLIES_CONST)));
        }
        if is_bool(arena, a, true) {
            return Ok(Some(applied(b, BOOL_IMPLIES_CONST)));
        }
        if is_bool(arena, b, false) {
            return Ok(Some(applied(arena.not(a)?, BOOL_IMPLIES_CONST)));
        }
    }
    if enabled.contains(BOOL_IMPLIES_REFLEXIVE) && a == b {
        return Ok(Some(applied(
            arena.bool_const(true),
            BOOL_IMPLIES_REFLEXIVE,
        )));
    }
    Ok(None)
}

fn rewrite_bv_add(
    arena: &TermArena,
    args: &[TermId],
    enabled: &BTreeSet<&str>,
) -> Option<LocalRewrite> {
    let [a, b] = [args[0], args[1]];
    if enabled.contains(BV_ADD_ZERO) {
        if is_bv_zero(arena, a) {
            return Some(applied(b, BV_ADD_ZERO));
        }
        if is_bv_zero(arena, b) {
            return Some(applied(a, BV_ADD_ZERO));
        }
    }
    None
}

fn rewrite_bv_sub(
    arena: &mut TermArena,
    args: &[TermId],
    enabled: &BTreeSet<&str>,
) -> Result<Option<LocalRewrite>, IrError> {
    let [a, b] = [args[0], args[1]];
    if enabled.contains(BV_SUB_ZERO) && is_bv_zero(arena, b) {
        return Ok(Some(applied(a, BV_SUB_ZERO)));
    }
    if enabled.contains(BV_SUB_SELF) && a == b {
        let width = arena
            .sort_of(a)
            .bv_width()
            .expect("bvsub operands have BV sort");
        return Ok(Some(applied(arena.bv_const(width, 0)?, BV_SUB_SELF)));
    }
    Ok(None)
}

fn rewrite_bv_mul(
    arena: &mut TermArena,
    args: &[TermId],
    enabled: &BTreeSet<&str>,
) -> Result<Option<LocalRewrite>, IrError> {
    let [a, b] = [args[0], args[1]];
    if enabled.contains(BV_MUL_ZERO) {
        if let Some((width, 0)) = bv_const(arena, a) {
            return Ok(Some(applied(arena.bv_const(width, 0)?, BV_MUL_ZERO)));
        }
        if let Some((width, 0)) = bv_const(arena, b) {
            return Ok(Some(applied(arena.bv_const(width, 0)?, BV_MUL_ZERO)));
        }
    }
    if enabled.contains(BV_MUL_ONE) {
        if is_bv_one(arena, a) {
            return Ok(Some(applied(b, BV_MUL_ONE)));
        }
        if is_bv_one(arena, b) {
            return Ok(Some(applied(a, BV_MUL_ONE)));
        }
    }
    // Strength reduction: `x * 2^k ≡ (x << k) (mod 2^w)` for `0 < k < w`. Both
    // operand orders are handled (AC-normalization may have already moved the
    // constant). `value == 1` (i.e. `k == 0`) is left to `bv.mul_one.v1`.
    if enabled.contains(BV_MUL_POW2) {
        if let Some(rewritten) = bv_mul_pow2(arena, a, b)? {
            return Ok(Some(rewritten));
        }
        if let Some(rewritten) = bv_mul_pow2(arena, b, a)? {
            return Ok(Some(rewritten));
        }
    }
    Ok(None)
}

/// If `constant` is a power-of-two bit-vector constant greater than one,
/// rewrites `constant * other` to `other << k` where `constant == 2^k`.
///
/// `value.is_power_of_two() && value > 1` selects exactly the powers of two
/// `2^k` with `1 <= k < width` (`value = 2^k < 2^width`), so `k =
/// value.trailing_zeros()` is always `< width` and the shift amount fits the
/// operand width. Multiplying a width-`w` bit-vector by `2^k` is exactly a left
/// shift by `k` with the same modular wraparound, so this is denotation-
/// preserving with identity model projection.
fn bv_mul_pow2(
    arena: &mut TermArena,
    constant: TermId,
    other: TermId,
) -> Result<Option<LocalRewrite>, IrError> {
    if let Some((width, value)) = bv_const(arena, constant)
        && value > 1
        && value.is_power_of_two()
    {
        let k = value.trailing_zeros();
        let shift = arena.bv_const(width, u128::from(k))?;
        return Ok(Some(applied(arena.bv_shl(other, shift)?, BV_MUL_POW2)));
    }
    Ok(None)
}

/// Strength reduction: `bvudiv x 2^k -> bvlshr x k`.
///
/// Unsigned floor division by a power of two `2^k` (`1 <= 2^k < 2^width`) equals
/// a logical (zero-filling) right shift by `k` for **every** value of `x`,
/// including `x = all-ones`. The rule fires only when the *divisor* — the second
/// operand `args[1]` — is the power-of-two constant; division is not commutative,
/// so a power-of-two *dividend* must never trigger it. `value == 1` (`k == 0`)
/// reduces to `bvlshr x 0`, which `bv.shift_zero.v1` then folds to `x`. The
/// divisor `0` is not a power of two, so the SMT-LIB totality case `bvudiv x 0 =
/// all-ones` is correctly skipped.
fn rewrite_bv_udiv(
    arena: &mut TermArena,
    args: &[TermId],
    enabled: &BTreeSet<&str>,
) -> Result<Option<LocalRewrite>, IrError> {
    if enabled.contains(BV_UDIV_POW2)
        && let Some((width, value)) = bv_const(arena, args[1])
        && value.is_power_of_two()
    {
        let k = value.trailing_zeros();
        let shift = arena.bv_const(width, u128::from(k))?;
        return Ok(Some(applied(arena.bv_lshr(args[0], shift)?, BV_UDIV_POW2)));
    }
    Ok(None)
}

/// Strength reduction: `bvurem x 2^k -> bvand x (2^k - 1)`.
///
/// The unsigned remainder of `x` modulo a power of two `2^k` (`1 <= 2^k <
/// 2^width`) is exactly the low `k` bits of `x`, i.e. masking with `2^k - 1`, for
/// **every** value of `x`. The rule fires only when the *divisor* (second operand
/// `args[1]`) is the power-of-two constant; remainder is not commutative, so a
/// power-of-two *first* operand must never trigger it. `value == 1` (`k == 0`)
/// reduces to `bvand x 0`, i.e. `0`. The divisor `0` is not a power of two, so the
/// SMT-LIB totality case `bvurem x 0 = x` is correctly skipped.
fn rewrite_bv_urem(
    arena: &mut TermArena,
    args: &[TermId],
    enabled: &BTreeSet<&str>,
) -> Result<Option<LocalRewrite>, IrError> {
    if enabled.contains(BV_UREM_POW2)
        && let Some((width, value)) = bv_const(arena, args[1])
        && value.is_power_of_two()
    {
        let mask = arena.bv_const(width, value - 1)?;
        return Ok(Some(applied(arena.bv_and(args[0], mask)?, BV_UREM_POW2)));
    }
    Ok(None)
}

fn rewrite_bv_and(
    arena: &TermArena,
    args: &[TermId],
    enabled: &BTreeSet<&str>,
) -> Option<LocalRewrite> {
    let [a, b] = [args[0], args[1]];
    if enabled.contains(BV_AND_ZERO) {
        if is_bv_zero(arena, a) {
            return Some(applied(a, BV_AND_ZERO));
        }
        if is_bv_zero(arena, b) {
            return Some(applied(b, BV_AND_ZERO));
        }
    }
    if enabled.contains(BV_AND_IDENTITY) {
        if is_bv_ones(arena, a) {
            return Some(applied(b, BV_AND_IDENTITY));
        }
        if is_bv_ones(arena, b) {
            return Some(applied(a, BV_AND_IDENTITY));
        }
    }
    if enabled.contains(BV_AND_IDEMPOTENT) && a == b {
        return Some(applied(a, BV_AND_IDEMPOTENT));
    }
    None
}

fn rewrite_bv_or(
    arena: &TermArena,
    args: &[TermId],
    enabled: &BTreeSet<&str>,
) -> Option<LocalRewrite> {
    let [a, b] = [args[0], args[1]];
    if enabled.contains(BV_OR_ONES) {
        if is_bv_ones(arena, a) {
            return Some(applied(a, BV_OR_ONES));
        }
        if is_bv_ones(arena, b) {
            return Some(applied(b, BV_OR_ONES));
        }
    }
    if enabled.contains(BV_OR_IDENTITY) {
        if is_bv_zero(arena, a) {
            return Some(applied(b, BV_OR_IDENTITY));
        }
        if is_bv_zero(arena, b) {
            return Some(applied(a, BV_OR_IDENTITY));
        }
    }
    if enabled.contains(BV_OR_IDEMPOTENT) && a == b {
        return Some(applied(a, BV_OR_IDEMPOTENT));
    }
    None
}

fn rewrite_bv_xor(
    arena: &mut TermArena,
    args: &[TermId],
    enabled: &BTreeSet<&str>,
) -> Result<Option<LocalRewrite>, IrError> {
    let [a, b] = [args[0], args[1]];
    if enabled.contains(BV_XOR_IDENTITY) {
        if is_bv_zero(arena, a) {
            return Ok(Some(applied(b, BV_XOR_IDENTITY)));
        }
        if is_bv_zero(arena, b) {
            return Ok(Some(applied(a, BV_XOR_IDENTITY)));
        }
    }
    if enabled.contains(BV_XOR_SELF) && a == b {
        let width = arena
            .sort_of(a)
            .bv_width()
            .expect("bvxor operands have BV sort");
        return Ok(Some(applied(arena.bv_const(width, 0)?, BV_XOR_SELF)));
    }
    Ok(None)
}

fn rewrite_bv_shift(
    arena: &TermArena,
    args: &[TermId],
    enabled: &BTreeSet<&str>,
) -> Option<LocalRewrite> {
    if enabled.contains(BV_SHIFT_ZERO) && is_bv_zero(arena, args[1]) {
        return Some(applied(args[0], BV_SHIFT_ZERO));
    }
    None
}

fn rewrite_eq(
    arena: &mut TermArena,
    args: &[TermId],
    enabled: &BTreeSet<&str>,
) -> Result<Option<LocalRewrite>, IrError> {
    if enabled.contains(EQ_REFLEXIVE) && args[0] == args[1] {
        return Ok(Some(applied(arena.bool_const(true), EQ_REFLEXIVE)));
    }
    // Two quantified formulas that differ only in the *names* of their bound
    // variables have the same denotation, but not the same term id: the SMT-LIB
    // front end mints a fresh arena symbol per binder occurrence, so even a
    // literally re-typed `(forall ((x U)) (P x))` interns as a second, distinct
    // term. Reflexivity alone therefore cannot see it.
    //
    // The guard is deliberately narrow — *both* operands must be quantifiers at
    // the root, an O(1) test. That leaves every quantifier-free equality (the
    // hot path) untouched, and still covers the shape this exists for: the
    // quantifier-duality identities, whose two sides are quantifiers after
    // `QUANT_NEGATION_DUALITY` has pushed the negations inward.
    if enabled.contains(EQ_ALPHA_EQUIVALENT)
        && is_quantifier(arena, args[0])
        && is_quantifier(arena, args[1])
        && alpha_equivalent(arena, args[0], args[1])
    {
        return Ok(Some(applied(arena.bool_const(true), EQ_ALPHA_EQUIVALENT)));
    }
    // Boolean equality with a Boolean constant: `(= p true)` ≡ `p`, `(= p false)` ≡
    // `(not p)` (and symmetric). A Boolean constant operand forces the other to be
    // Boolean-sorted, so this never matches a bit-vector equality. (An equality of
    // two constants is folded earlier by the constant-fold rule.)
    if enabled.contains(EQ_BOOL_CONST) {
        for (const_arg, other) in [(args[0], args[1]), (args[1], args[0])] {
            if let Some(value) = bool_const(arena, const_arg) {
                return if value {
                    Ok(Some(applied(other, EQ_BOOL_CONST)))
                } else {
                    Ok(Some(applied(arena.not(other)?, EQ_BOOL_CONST)))
                };
            }
        }
    }
    if enabled.contains(BV_EQ_ADD_CONSTANT_CANCEL) {
        for (sum, constant) in [(args[0], args[1]), (args[1], args[0])] {
            if let Some(replacement) = cancel_bv_add_constant_across_eq(arena, sum, constant)? {
                return Ok(Some(applied(replacement, BV_EQ_ADD_CONSTANT_CANCEL)));
            }
        }
    }
    Ok(None)
}

/// Whether `term`'s root operator is a quantifier.
fn is_quantifier(arena: &TermArena, term: TermId) -> bool {
    matches!(
        arena.node(term),
        TermNode::App {
            op: Op::Forall(_) | Op::Exists(_),
            ..
        }
    )
}

/// Cancels the constant part of `sum` across equality with `constant`.
///
/// For same-width bit-vectors, `s + c = k` iff `s = k - c` modulo `2^width`.
/// `sum` may be any associative `bvadd` tree. Symbolic leaves retain their
/// multiplicity and deterministic sorted/balanced rebuild; all constant leaves
/// are combined so the rule remains exact even when used without the preceding
/// constant-chain rule.
fn cancel_bv_add_constant_across_eq(
    arena: &mut TermArena,
    sum: TermId,
    constant: TermId,
) -> Result<Option<TermId>, IrError> {
    let TermNode::App {
        op: Op::BvAdd,
        args,
    } = arena.node(sum).clone()
    else {
        return Ok(None);
    };
    let mut symbolic = Vec::new();
    let mut scalar_sum: Option<(u32, u128)> = None;
    let mut wide_sum: Option<axeyum_ir::WideUint> = None;
    for arg in flatten_ac(arena, Op::BvAdd, &args) {
        match arena.node(arg) {
            TermNode::BvConst { width, value } => {
                let accumulated = scalar_sum.get_or_insert((*width, 0));
                debug_assert_eq!(accumulated.0, *width, "well-typed bvadd has one width");
                accumulated.1 = accumulated.1.wrapping_add(*value) & mask(*width);
            }
            TermNode::WideBvConst(value) => {
                wide_sum = Some(wide_sum.map_or_else(|| value.clone(), |sum| sum.add(value)));
            }
            TermNode::BoolConst(_)
            | TermNode::IntConst(_)
            | TermNode::WideIntConst(_)
            | TermNode::RealConst(_)
            | TermNode::Symbol(_)
            | TermNode::App { .. } => symbolic.push(arg),
        }
    }
    if symbolic.is_empty() || (scalar_sum.is_none() && wide_sum.is_none()) {
        return Ok(None);
    }

    let adjusted = match (arena.node(constant).clone(), scalar_sum, wide_sum) {
        (TermNode::BvConst { width, value }, Some((sum_width, constant_sum)), None)
            if width == sum_width =>
        {
            arena.bv_const(width, value.wrapping_sub(constant_sum) & mask(width))?
        }
        (TermNode::WideBvConst(value), None, Some(constant_sum))
            if value.width() == constant_sum.width() =>
        {
            arena.wide_bv_const(value.sub(&constant_sum))
        }
        _ => return Ok(None),
    };
    let symbolic_sum = if symbolic.len() == 1 {
        symbolic[0]
    } else {
        rebuild_balanced(arena, Op::BvAdd, &symbolic)?
    };
    Ok(Some(arena.eq(symbolic_sum, adjusted)?))
}

/// Bit-vector comparison reflexivity: `op x x` folds to a Boolean constant.
///
/// For structurally identical operands (the same `TermId`, since the arena
/// hash-conses), `x ⋈ x` has the same Boolean value under every assignment,
/// signed or unsigned:
///
///   * strict ordering (`bvult`/`bvugt`/`bvslt`/`bvsgt`) is always `false`;
///   * non-strict ordering (`bvule`/`bvuge`/`bvsle`/`bvsge`) is always `true`.
///
/// The folded result is a `Bool` constant, so later constant-fold rules can
/// take it from there. Exact-denotation, identity model projection.
fn rewrite_bv_compare(
    arena: &mut TermArena,
    op: Op,
    args: &[TermId],
    enabled: &BTreeSet<&str>,
) -> Option<LocalRewrite> {
    if enabled.contains(BV_COMPARE_REFLEXIVE) && args[0] == args[1] {
        let value = match op {
            Op::BvUlt | Op::BvUgt | Op::BvSlt | Op::BvSgt => false,
            Op::BvUle | Op::BvUge | Op::BvSle | Op::BvSge => true,
            _ => return None,
        };
        return Some(applied(arena.bool_const(value), BV_COMPARE_REFLEXIVE));
    }
    // Unsigned comparison saturation against 0 (the unsigned min) and all-ones (the
    // unsigned max). Only the extreme-end direction is a tautology/contradiction
    // (e.g. `x ≤ MAX` is always true, but `x < MAX` is NOT); see each arm.
    if enabled.contains(BV_COMPARE_SATURATE) {
        let (za, zb) = (is_bv_zero(arena, args[0]), is_bv_zero(arena, args[1]));
        let (oa, ob) = (
            is_bv_all_ones(arena, args[0]),
            is_bv_all_ones(arena, args[1]),
        );
        let saturated = match op {
            // a < b: false if b == 0 (nothing < 0) or a == MAX (MAX < nothing).
            Op::BvUlt if zb || oa => Some(false),
            // a ≤ b: true if a == 0 (0 ≤ all) or b == MAX (all ≤ MAX).
            Op::BvUle if za || ob => Some(true),
            // a > b: false if a == 0 (0 > nothing) or b == MAX (nothing > MAX).
            Op::BvUgt if za || ob => Some(false),
            // a ≥ b: true if b == 0 (all ≥ 0) or a == MAX (MAX ≥ all).
            Op::BvUge if zb || oa => Some(true),
            _ => None,
        };
        if let Some(value) = saturated {
            return Some(applied(arena.bool_const(value), BV_COMPARE_SATURATE));
        }
    }
    None
}

fn rewrite_ite(
    arena: &TermArena,
    args: &[TermId],
    enabled: &BTreeSet<&str>,
) -> Option<LocalRewrite> {
    if enabled.contains(ITE_CONST_CONDITION)
        && let Some(condition) = bool_const(arena, args[0])
    {
        return Some(applied(
            if condition { args[1] } else { args[2] },
            ITE_CONST_CONDITION,
        ));
    }
    if enabled.contains(ITE_SAME_BRANCHES) && args[1] == args[2] {
        return Some(applied(args[1], ITE_SAME_BRANCHES));
    }
    // `(ite c true false)` ≡ `c` for a Boolean condition `c` — the ite is just the
    // condition. (The dual `(ite c false true)` ≡ `(not c)` needs a fresh `not`
    // term, so it is left to the general structure rather than this immutable pass.)
    if enabled.contains(ITE_BOOL_IDENTITY)
        && bool_const(arena, args[1]) == Some(true)
        && bool_const(arena, args[2]) == Some(false)
    {
        return Some(applied(args[0], ITE_BOOL_IDENTITY));
    }
    None
}

/// `extract` simplifications.
///
/// `BV_EXTRACT_WHOLE`: `((_ extract (w-1) 0) x)` over the full input width `w`
/// is `x` itself.
///
/// `BV_EXTRACT_NESTED` composes the inclusive offsets of two extracts.
///
/// `BV_EXTRACT_CONCAT` and `BV_EXTRACT_CONCAT_STRADDLE`: when the inner term is
/// a binary `(concat a b)` (with `a` the high bits, `b` the low bits), select
/// directly from the affected operand(s). SMT-LIB places `b` in bits `0..wb`
/// and `a` in bits `wb..`, so with `wb = width(b)`:
///
/// * `hi < wb` — range entirely in the low part `b`: `slice(hi, lo, b)`;
/// * `lo >= wb` — range entirely in the high part `a`: subtract `wb` from both
///   indices, `slice(hi - wb, lo - wb, a)`;
/// * otherwise the range straddles the boundary and becomes
///   `concat(slice(hi - wb, 0, a), slice(wb - 1, lo, b))`.
///
/// This selects exactly the same bits, so it is exact-denotation with identity
/// model projection.
///
/// `BV_EXTRACT_BITWISE` and `BV_EXTRACT_ITE` push a narrow slice through a wide
/// pointwise operation. Besides preserving denotation exactly, this keeps the
/// discarded high bits out of later AIG/CNF construction -- an important shape
/// for machine-code lifters that operate on wide registers and then consume a
/// byte or word slice.
fn rewrite_extract(
    arena: &mut TermArena,
    hi: u32,
    lo: u32,
    args: &[TermId],
    enabled: &BTreeSet<&str>,
) -> Result<Option<LocalRewrite>, IrError> {
    if enabled.contains(BV_EXTRACT_WHOLE)
        && lo == 0
        && arena.sort_of(args[0]).bv_width() == Some(hi + 1)
    {
        return Ok(Some(applied(args[0], BV_EXTRACT_WHOLE)));
    }
    if enabled.contains(BV_EXTRACT_NESTED)
        && let TermNode::App {
            op:
                Op::Extract {
                    hi: inner_hi,
                    lo: inner_lo,
                },
            args: inner_args,
        } = arena.node(args[0]).clone()
    {
        let translated_hi = inner_lo
            .checked_add(hi)
            .expect("valid nested extract high index cannot overflow");
        let translated_lo = inner_lo
            .checked_add(lo)
            .expect("valid nested extract low index cannot overflow");
        debug_assert!(translated_hi <= inner_hi);
        return Ok(Some(applied(
            slice_or_identity(arena, translated_hi, translated_lo, inner_args[0])?,
            BV_EXTRACT_NESTED,
        )));
    }
    if let Some(rewrite) = rewrite_extract_concat(arena, hi, lo, args[0], enabled)? {
        return Ok(Some(rewrite));
    }
    if let Some(rewrite) = rewrite_extract_extend(arena, hi, lo, args[0], enabled)? {
        return Ok(Some(rewrite));
    }
    if enabled.contains(BV_EXTRACT_BITWISE) {
        let bitwise = match arena.node(args[0]) {
            TermNode::App { op, args } if is_extract_distributive_bitwise(*op) => {
                Some((*op, args.clone()))
            }
            _ => None,
        };
        if let Some((op, inner_args)) = bitwise {
            let sliced_args = inner_args
                .iter()
                .map(|&arg| arena.extract(hi, lo, arg))
                .collect::<Result<Vec<_>, _>>()?;
            return Ok(Some(applied(
                build_app(arena, op, &sliced_args)?,
                BV_EXTRACT_BITWISE,
            )));
        }
    }
    if enabled.contains(BV_EXTRACT_ITE) {
        let ite_args = match arena.node(args[0]) {
            TermNode::App { op: Op::Ite, args } => Some(args.clone()),
            _ => None,
        };
        if let Some(ite_args) = ite_args {
            let then_slice = arena.extract(hi, lo, ite_args[1])?;
            let else_slice = arena.extract(hi, lo, ite_args[2])?;
            return Ok(Some(applied(
                arena.ite(ite_args[0], then_slice, else_slice)?,
                BV_EXTRACT_ITE,
            )));
        }
    }
    Ok(None)
}

fn rewrite_extract_concat(
    arena: &mut TermArena,
    hi: u32,
    lo: u32,
    term: TermId,
    enabled: &BTreeSet<&str>,
) -> Result<Option<LocalRewrite>, IrError> {
    let TermNode::App {
        op: Op::Concat,
        args,
    } = arena.node(term).clone()
    else {
        return Ok(None);
    };
    let high_term = args[0];
    let low_term = args[1];
    let low_width = arena
        .sort_of(low_term)
        .bv_width()
        .expect("concat low operand has BV sort");

    if enabled.contains(BV_EXTRACT_CONCAT) && hi < low_width {
        Ok(Some(applied(
            slice_or_identity(arena, hi, lo, low_term)?,
            BV_EXTRACT_CONCAT,
        )))
    } else if enabled.contains(BV_EXTRACT_CONCAT) && lo >= low_width {
        Ok(Some(applied(
            slice_or_identity(arena, hi - low_width, lo - low_width, high_term)?,
            BV_EXTRACT_CONCAT,
        )))
    } else if enabled.contains(BV_EXTRACT_CONCAT_STRADDLE) && lo < low_width && low_width <= hi {
        let high = slice_or_identity(arena, hi - low_width, 0, high_term)?;
        let low = slice_or_identity(arena, low_width - 1, lo, low_term)?;
        Ok(Some(applied(
            arena.concat(high, low)?,
            BV_EXTRACT_CONCAT_STRADDLE,
        )))
    } else {
        Ok(None)
    }
}

// Extension slices partition into original-low, added-high, and boundary-
// straddling regions. Zero extension supplies zeros; sign extension repeats
// the original sign bit. Each replacement preserves the selected bit sequence.
fn rewrite_extract_extend(
    arena: &mut TermArena,
    hi: u32,
    lo: u32,
    term: TermId,
    enabled: &BTreeSet<&str>,
) -> Result<Option<LocalRewrite>, IrError> {
    let TermNode::App { op, args } = arena.node(term).clone() else {
        return Ok(None);
    };
    if !matches!(op, Op::ZeroExt { .. } | Op::SignExt { .. }) {
        return Ok(None);
    }
    let x = args[0];
    let xw = arena
        .sort_of(x)
        .bv_width()
        .expect("extend operand has BV sort");

    if enabled.contains(BV_EXTRACT_EXTEND) && hi < xw {
        return Ok(Some(applied(
            slice_or_identity(arena, hi, lo, x)?,
            BV_EXTRACT_EXTEND,
        )));
    }
    if enabled.contains(BV_EXTRACT_EXTEND_HIGH) && lo >= xw {
        let width = hi - lo + 1;
        let replacement = match op {
            Op::ZeroExt { .. } => arena.bv_const(width, 0)?,
            Op::SignExt { .. } => {
                let sign = slice_or_identity(arena, xw - 1, xw - 1, x)?;
                if width == 1 {
                    sign
                } else {
                    arena.sign_ext(width - 1, sign)?
                }
            }
            _ => unreachable!("extension shape checked above"),
        };
        return Ok(Some(applied(replacement, BV_EXTRACT_EXTEND_HIGH)));
    }
    if enabled.contains(BV_EXTRACT_EXTEND_STRADDLE) && lo < xw && xw <= hi {
        let low = slice_or_identity(arena, xw - 1, lo, x)?;
        let by = hi - xw + 1;
        let replacement = match op {
            Op::ZeroExt { .. } => arena.zero_ext(by, low)?,
            Op::SignExt { .. } => arena.sign_ext(by, low)?,
            _ => unreachable!("extension shape checked above"),
        };
        return Ok(Some(applied(replacement, BV_EXTRACT_EXTEND_STRADDLE)));
    }
    Ok(None)
}

/// Builds an inclusive bit-vector slice, returning `term` directly when the
/// requested range covers its whole width.
fn slice_or_identity(
    arena: &mut TermArena,
    hi: u32,
    lo: u32,
    term: TermId,
) -> Result<TermId, IrError> {
    if lo == 0 && arena.sort_of(term).bv_width() == Some(hi + 1) {
        Ok(term)
    } else {
        arena.extract(hi, lo, term)
    }
}

fn is_extract_distributive_bitwise(op: Op) -> bool {
    matches!(
        op,
        Op::BvNot | Op::BvAnd | Op::BvOr | Op::BvXor | Op::BvNand | Op::BvNor | Op::BvXnor
    )
}

/// `(select (store a i v) i)` → `v` (read-over-write, same index) and
/// `(select (const-array v) i)` → `v` (constant array). Both are exact-denotation
/// and return the stored/constant value directly.
fn rewrite_select(
    arena: &TermArena,
    args: &[TermId],
    enabled: &BTreeSet<&str>,
) -> Option<LocalRewrite> {
    let [array, idx] = [args[0], args[1]];
    match arena.node(array) {
        TermNode::App {
            op: Op::Store,
            args: store_args,
        } if enabled.contains(SELECT_STORE_SAME) && store_args[1] == idx => {
            // store_args = [a, i, v]; reading at the just-written index `i` gives `v`.
            Some(applied(store_args[2], SELECT_STORE_SAME))
        }
        TermNode::App {
            op: Op::ConstArray { .. },
            args: const_args,
        } if enabled.contains(SELECT_CONST_ARRAY) => {
            // A constant array maps every index to its single value.
            Some(applied(const_args[0], SELECT_CONST_ARRAY))
        }
        _ => None,
    }
}

fn rewrite_extend(by: u32, args: &[TermId], enabled: &BTreeSet<&str>) -> Option<LocalRewrite> {
    if enabled.contains(BV_EXTEND_ZERO) && by == 0 {
        return Some(applied(args[0], BV_EXTEND_ZERO));
    }
    None
}

fn rewrite_rotate(by: u32, args: &[TermId], enabled: &BTreeSet<&str>) -> Option<LocalRewrite> {
    if enabled.contains(BV_ROTATE_ZERO) && by == 0 {
        return Some(applied(args[0], BV_ROTATE_ZERO));
    }
    None
}

/// `concat of adjacent extracts of the same term`: reassemble two contiguous
/// slices of one term into a single slice.
///
/// `Op::Concat` is binary: `args[0]` is the HIGH operand and `args[1]` is the
/// LOW operand. When both are extracts over the **same** inner term `x` —
/// `args[0] = ((_ extract hi1 lo1) x)` and `args[1] = ((_ extract hi2 lo2) x)` —
/// and the slices are **adjacent** (`lo1 == hi2 + 1`: the high slice begins
/// exactly one bit above the low slice, with no gap and no overlap), the
/// concatenation reproduces the contiguous range `lo2..=hi1`, so it rewrites to
/// `((_ extract hi1 lo2) x)`. Exact-denotation with identity model projection.
/// A gap/overlap, or extracts over different terms, leaves the term unchanged.
fn rewrite_concat(
    arena: &mut TermArena,
    args: &[TermId],
    enabled: &BTreeSet<&str>,
) -> Result<Option<LocalRewrite>, IrError> {
    if enabled.contains(BV_CONCAT_EXTRACT)
        && let TermNode::App {
            op: Op::Extract { hi: hi1, lo: lo1 },
            args: high_args,
        } = arena.node(args[0])
        && let (hi1, lo1, x_high) = (*hi1, *lo1, high_args[0])
        && let TermNode::App {
            op: Op::Extract { hi: hi2, lo: lo2 },
            args: low_args,
        } = arena.node(args[1])
        && let (hi2, lo2, x_low) = (*hi2, *lo2, low_args[0])
        && x_high == x_low
        && lo1 == hi2 + 1
    {
        return Ok(Some(applied(
            arena.extract(hi1, lo2, x_high)?,
            BV_CONCAT_EXTRACT,
        )));
    }
    Ok(None)
}

/// Rebuilds the application `op(args…)` via the typed arena builders, re-running
/// their sort checks. The inverse of destructuring a [`TermNode::App`]; useful
/// for bottom-up rewrites that reconstruct a node from transformed children.
///
/// # Errors
///
/// Returns [`IrError`] if the operands do not satisfy the operator's sort
/// contract (which cannot happen when reassembling a well-formed term).
pub fn build_app(arena: &mut TermArena, op: Op, args: &[TermId]) -> Result<TermId, IrError> {
    match op {
        Op::BoolNot => arena.not(args[0]),
        Op::BoolAnd => arena.and(args[0], args[1]),
        Op::BoolOr => arena.or(args[0], args[1]),
        Op::BoolXor => arena.xor(args[0], args[1]),
        Op::BoolImplies => arena.implies(args[0], args[1]),
        Op::BvNot => arena.bv_not(args[0]),
        Op::BvAnd => arena.bv_and(args[0], args[1]),
        Op::BvOr => arena.bv_or(args[0], args[1]),
        Op::BvXor => arena.bv_xor(args[0], args[1]),
        Op::BvNand => arena.bv_nand(args[0], args[1]),
        Op::BvNor => arena.bv_nor(args[0], args[1]),
        Op::BvXnor => arena.bv_xnor(args[0], args[1]),
        Op::BvNeg => arena.bv_neg(args[0]),
        Op::BvAdd => arena.bv_add(args[0], args[1]),
        Op::BvSub => arena.bv_sub(args[0], args[1]),
        Op::BvMul => arena.bv_mul(args[0], args[1]),
        Op::BvUdiv => arena.bv_udiv(args[0], args[1]),
        Op::BvUrem => arena.bv_urem(args[0], args[1]),
        Op::BvSdiv => arena.bv_sdiv(args[0], args[1]),
        Op::BvSrem => arena.bv_srem(args[0], args[1]),
        Op::BvSmod => arena.bv_smod(args[0], args[1]),
        Op::BvShl => arena.bv_shl(args[0], args[1]),
        Op::BvLshr => arena.bv_lshr(args[0], args[1]),
        Op::BvAshr => arena.bv_ashr(args[0], args[1]),
        Op::BvUlt => arena.bv_ult(args[0], args[1]),
        Op::BvUle => arena.bv_ule(args[0], args[1]),
        Op::BvUgt => arena.bv_ugt(args[0], args[1]),
        Op::BvUge => arena.bv_uge(args[0], args[1]),
        Op::BvSlt => arena.bv_slt(args[0], args[1]),
        Op::BvSle => arena.bv_sle(args[0], args[1]),
        Op::BvSgt => arena.bv_sgt(args[0], args[1]),
        Op::BvSge => arena.bv_sge(args[0], args[1]),
        Op::Eq => arena.eq(args[0], args[1]),
        Op::Ite => arena.ite(args[0], args[1], args[2]),
        Op::BvComp => arena.bv_comp(args[0], args[1]),
        Op::Extract { hi, lo } => arena.extract(hi, lo, args[0]),
        Op::Concat => arena.concat(args[0], args[1]),
        Op::ZeroExt { by } => arena.zero_ext(by, args[0]),
        Op::SignExt { by } => arena.sign_ext(by, args[0]),
        Op::RotateLeft { by } => arena.rotate_left(by, args[0]),
        Op::RotateRight { by } => arena.rotate_right(by, args[0]),
        Op::Select => arena.select(args[0], args[1]),
        Op::Store => arena.store(args[0], args[1], args[2]),
        Op::ConstArray { index } => {
            let index_sort = arena.array_key_sort(index);
            arena.const_array_with_index_sort(index_sort, args[0])
        }
        Op::IntToReal => arena.int_to_real(args[0]),
        Op::RealToInt => arena.real_to_int(args[0]),
        Op::RealIsInt => arena.real_is_int(args[0]),
        Op::Bv2Nat => arena.bv2nat(args[0]),
        Op::Int2Bv { width } => arena.int2bv(width, args[0]),
        Op::FpFromBits { exp, sig } => arena.fp_from_bits(args[0], exp, sig),
        Op::RoundingModeFromBits => arena.rounding_mode_from_bits(args[0]),
        Op::Apply(func) => arena.apply(func, args),
        Op::IntNeg => arena.int_neg(args[0]),
        Op::IntAdd => arena.int_add(args[0], args[1]),
        Op::IntSub => arena.int_sub(args[0], args[1]),
        Op::IntMul => arena.int_mul(args[0], args[1]),
        Op::IntDiv => arena.int_div(args[0], args[1]),
        Op::IntMod => arena.int_mod(args[0], args[1]),
        Op::IntAbs => arena.int_abs(args[0]),
        Op::IntPow2 => arena.int_pow2(args[0]),
        Op::IntLt => arena.int_lt(args[0], args[1]),
        Op::IntLe => arena.int_le(args[0], args[1]),
        Op::IntGt => arena.int_gt(args[0], args[1]),
        Op::IntGe => arena.int_ge(args[0], args[1]),
        Op::RealNeg => arena.real_neg(args[0]),
        Op::RealAdd => arena.real_add(args[0], args[1]),
        Op::RealSub => arena.real_sub(args[0], args[1]),
        Op::RealMul => arena.real_mul(args[0], args[1]),
        Op::RealDiv => arena.real_div(args[0], args[1]),
        Op::RealLt => arena.real_lt(args[0], args[1]),
        Op::RealLe => arena.real_le(args[0], args[1]),
        Op::RealGt => arena.real_gt(args[0], args[1]),
        Op::RealGe => arena.real_ge(args[0], args[1]),
        Op::Forall(var) => arena.forall(var, args[0]),
        Op::Exists(var) => arena.exists(var, args[0]),
        Op::DtConstruct { constructor, .. } => arena.construct(constructor, args),
        Op::DtSelect { constructor, index } => arena.dt_select(constructor, index, args[0]),
        Op::DtTest(constructor) => arena.dt_test(constructor, args[0]),
        // Sequences (ADR-0051, P2.7): reassemble via the sequence builders.
        Op::SeqLen => arena.seq_len(args[0]),
        Op::SeqEmpty(element) => Ok(arena.seq_empty(element)),
        Op::SeqUnit => arena.seq_unit(args[0]),
        Op::SeqConcat => arena.seq_concat(args[0], args[1]),
    }
}

/// Rebuilds `term`, replacing any subterm that is a key in `replacements` with
/// its mapped value.
///
/// A match is replaced **non-recursively** (the replacement value is returned
/// as-is, not itself rewritten), so a caller can map subterms to fresh variables
/// — e.g. abstracting expensive operators for a low-memory solving strategy —
/// and rebuild any constraints over those variables separately. `memo` shares
/// work across the DAG and across calls under the *same* `replacements` map;
/// pass a fresh `memo` when `replacements` changes.
///
/// # Errors
///
/// Returns [`IrError`] from the IR builders; for a faithful rebuild of
/// well-sorted input this cannot occur.
// The maps are keyed by `TermId` (a small `Copy` id); the default hasher is the
// intended use, so the standard `HashMap` types are part of the signature.
#[allow(clippy::implicit_hasher)]
pub fn replace_subterms(
    arena: &mut TermArena,
    term: TermId,
    replacements: &HashMap<TermId, TermId>,
    memo: &mut HashMap<TermId, TermId>,
) -> Result<TermId, IrError> {
    if let Some(&mapped) = replacements.get(&term) {
        return Ok(mapped);
    }
    if let Some(&cached) = memo.get(&term) {
        return Ok(cached);
    }
    // One frame per active ancestor. Resume at its next argument so a wide
    // application never puts all pending siblings on the stack. A replacement
    // is terminal even when its value is also a key (simultaneous mapping).
    let mut stack = vec![(term, 0)];
    // Share one argument buffer. Each frame owns a suffix beginning at
    // `base`, replaced by its single rebuilt result on return.
    let mut mapped = Vec::new();
    while let Some(&(current, base)) = stack.last() {
        let rebuilt = if let TermNode::App { op, args } = arena.node(current) {
            if let Some(child) = args.get(mapped.len() - base) {
                if let Some(&id) = replacements.get(child).or_else(|| memo.get(child)) {
                    mapped.push(id);
                } else {
                    stack.push((*child, mapped.len()));
                }
                continue;
            }
            build_app(arena, *op, &mapped[base..])?
        } else {
            current
        };
        mapped.truncate(base);
        mapped.push(rebuilt);
        memo.insert(current, rebuilt);
        stack.pop();
    }
    Ok(memo[&term])
}

fn applied(term: TermId, rule_id: &'static str) -> LocalRewrite {
    LocalRewrite {
        term,
        rule_id: Some(rule_id),
    }
}

fn all_constant(arena: &TermArena, args: &[TermId]) -> bool {
    args.iter().all(|&arg| {
        matches!(
            arena.node(arg),
            TermNode::BoolConst(_) | TermNode::BvConst { .. }
        )
    })
}

/// The `i128` value of an `Int` literal term, or `None` for any other node.
fn int_const(arena: &TermArena, term: TermId) -> Option<i128> {
    match arena.node(term) {
        TermNode::IntConst(value) => Some(*value),
        _ => None,
    }
}

/// Folds an application whose operands are **all `Int` literals** into the literal
/// it denotes (`Int`-sorted result) or a Boolean constant (comparison / equality).
/// Returns `Ok(None)` when the application is not of that shape, when the operator
/// is not one this rule is allowed to fold, or when the ground evaluator declines.
///
/// # Why this rule exists
///
/// The generic constant fold above matches only `Bool`/`BitVec` literals, so a
/// ground integer term such as `(div 48 4)` reached the backend as *structure*, not
/// as `12`. That is expensive far out of proportion to its content: every distinct
/// spelling of the same integer becomes a distinct argument term, so an
/// uninterpreted application `(c (+ (div 48 4) 1))` is not syntactically `(c 13)`
/// and the congruence/Ackermann machinery has to prove the arguments equal, and the
/// integer encoder has to blast a divider for a term with no variables in it.
/// Measured on a ground `QF_UFLIA` probe holding everything else fixed and varying
/// only the spelling of an integer: up to 49× slower, and two otherwise-decided
/// instances turned into timeouts (ADR-0383).
///
/// # Soundness — agreement with the ground evaluator
///
/// The folded value is not recomputed here: it is whatever
/// [`axeyum_ir::eval`] returns for the rebuilt application under the empty
/// assignment. Agreement with the evaluator is therefore *definitional* rather
/// than argued — the fold IS an evaluator call — which matters because the
/// evaluator is the same code that replays every `sat` model against the original
/// term. When `eval` reports an error (`i128::MIN / -1`, an out-of-range
/// `int.pow2`, an overflowing sum) the term is left unfolded, so the reference
/// range is never silently exceeded.
///
/// What *is* a judgement call is **which** operators may be folded at all, and the
/// rule is: only those whose value SMT-LIB determines uniquely from the operands.
///
/// * `+`, `-`, `*`, unary `-`, `abs`, `int.pow2`, `<`, `<=`, `>`, `>=`, and `=` are
///   total and fully specified, so the evaluator's value is the only value any
///   SMT-LIB model can give them.
/// * `div`/`mod` are fully specified **only for a non-zero divisor** — the
///   Euclidean pair `a = b·q + r`, `0 ≤ r < |b|` — which is exactly
///   `checked_div_euclid`/`rem_euclid`, i.e. exactly what the evaluator computes.
/// * `div`/`mod` **by zero** are total but *underspecified*: SMT-LIB fixes no
///   value, so different models may give different ones. The evaluator resolves
///   them with the in-tree convention `div a 0 = 0`, `mod a 0 = a` — a legitimate
///   *witness* choice, but not a fact. Folding to it would refute formulas that are
///   satisfiable under a different choice (`(< 775 (mod 0 0))` is `sat`, and folding
///   makes it `775 < 0`). That is the P0 wrong-unsat regressed by `a946f925` and
///   fixed by `52f3b1d1`; this rule therefore **declines** a zero divisor outright
///   and leaves the term for [`crate::eliminate_int_divmod`], which models it as a
///   fresh congruent variable. Declining cannot disagree with the evaluator on any
///   input, because declining computes no value.
fn fold_ground_int(
    arena: &mut TermArena,
    op: Op,
    args: &[TermId],
) -> Result<Option<TermId>, IrError> {
    if args.is_empty() || args.iter().any(|&arg| int_const(arena, arg).is_none()) {
        return Ok(None);
    }
    let foldable = match op {
        Op::IntNeg
        | Op::IntAdd
        | Op::IntSub
        | Op::IntMul
        | Op::IntAbs
        | Op::IntPow2
        | Op::IntLt
        | Op::IntLe
        | Op::IntGt
        | Op::IntGe
        | Op::Eq => true,
        // Underspecified at a zero divisor — see the soundness note above.
        Op::IntDiv | Op::IntMod => int_const(arena, args[1]) != Some(0),
        _ => false,
    };
    if !foldable {
        return Ok(None);
    }
    let rebuilt = build_app(arena, op, args)?;
    // The fold is an evaluator call, so it cannot disagree with evaluation. An
    // evaluator error (out of the `i128` reference range) declines the fold.
    let Ok(value) = eval(arena, rebuilt, &Assignment::new()) else {
        return Ok(None);
    };
    match value {
        Value::Int(value) => Ok(Some(arena.int_const(value))),
        Value::WideInt(value) => Ok(Some(arena.int_const_big(value))),
        Value::Bool(value) => Ok(Some(arena.bool_const(value))),
        _ => Ok(None),
    }
}

fn value_to_term(arena: &mut TermArena, value: Value) -> Result<TermId, IrError> {
    match value {
        Value::Bool(value) => Ok(arena.bool_const(value)),
        Value::Bv { width, value } => arena.bv_const(width, value),
        Value::WideBv(w) => Ok(arena.wide_bv_const(w)),
        Value::Datatype { datatype, .. } => Err(IrError::SortMismatch {
            expected: "Bool or BitVec",
            found: Sort::Datatype(datatype),
        }),
        Value::Array(array) => Err(IrError::SortMismatch {
            expected: "Bool or BitVec",
            found: Sort::Array {
                index: ArraySortKey::BitVec(array.index_width()),
                element: ArraySortKey::BitVec(array.element_width()),
            },
        }),
        Value::GenericArray(array) => Err(IrError::SortMismatch {
            expected: "Bool or BitVec",
            found: Sort::Array {
                index: array.index_sort(),
                element: array.element_sort(),
            },
        }),
        Value::Int(value) => Ok(arena.int_const(value)),
        Value::WideInt(value) => Ok(arena.int_const_big(value)),
        Value::Real(value) => Ok(arena.real_const(value)),
        // A real-algebraic value has no constant-term encoding (ADR-0038): it is
        // produced by the NRA decider's witness model and is never folded back
        // into a term here.
        Value::RealAlgebraic(_) => Err(IrError::Unsupported(
            "real-algebraic value has no constant term (ADR-0038)",
        )),
        Value::Uninterpreted { sort, .. } => Err(IrError::SortMismatch {
            expected: "Bool or BitVec",
            found: Sort::Uninterpreted(sort),
        }),
        // A sequence value has no constant-term encoding yet (ADR-0051, P2.7):
        // sequences are not const-folded back into terms here — decline exactly.
        Value::Seq(_) => Err(IrError::Unsupported(
            "sequence value has no constant term (ADR-0051)",
        )),
    }
}

fn bool_const(arena: &TermArena, term: TermId) -> Option<bool> {
    match arena.node(term) {
        TermNode::BoolConst(value) => Some(*value),
        TermNode::BvConst { .. }
        | TermNode::WideBvConst(_)
        | TermNode::IntConst(_)
        | TermNode::WideIntConst(_)
        | TermNode::RealConst(_)
        | TermNode::Symbol(_)
        | TermNode::App { .. } => None,
    }
}

fn is_bool(arena: &TermArena, term: TermId, expected: bool) -> bool {
    bool_const(arena, term) == Some(expected)
}

fn bv_const(arena: &TermArena, term: TermId) -> Option<(u32, u128)> {
    match arena.node(term) {
        TermNode::BvConst { width, value } => Some((*width, *value)),
        TermNode::BoolConst(_)
        | TermNode::WideBvConst(_)
        | TermNode::IntConst(_)
        | TermNode::WideIntConst(_)
        | TermNode::RealConst(_)
        | TermNode::Symbol(_)
        | TermNode::App { .. } => None,
    }
}

fn is_bv_zero(arena: &TermArena, term: TermId) -> bool {
    bv_const(arena, term).is_some_and(|(_, value)| value == 0)
}

/// Whether `term` is the all-ones bit-vector constant (the unsigned maximum) of its
/// width. Wide (>128-bit) constants return `None` from [`bv_const`] and so are not
/// detected here — the rule simply does not fire on them.
fn is_bv_all_ones(arena: &TermArena, term: TermId) -> bool {
    bv_const(arena, term).is_some_and(|(width, value)| {
        let all_ones = if width >= 128 {
            u128::MAX
        } else {
            (1u128 << width) - 1
        };
        value == all_ones
    })
}

fn is_bv_one(arena: &TermArena, term: TermId) -> bool {
    bv_const(arena, term).is_some_and(|(_, value)| value == 1)
}

fn is_bv_ones(arena: &TermArena, term: TermId) -> bool {
    bv_const(arena, term).is_some_and(|(width, value)| value == mask(width))
}

fn mask(width: u32) -> u128 {
    if width >= 128 {
        u128::MAX
    } else {
        (1u128 << width) - 1
    }
}

#[cfg(test)]
mod commutative_tests {
    use std::collections::HashMap;

    use axeyum_ir::{Assignment, Op, Sort, TermArena, TermId, TermNode, Value, WideUint, eval};

    use super::{
        AC_REBUILD_MAX_OPERANDS, BV_ADD_CONSTANT_CHAIN, BV_CONCAT_EXTRACT,
        BV_EQ_ADD_CONSTANT_CANCEL, BV_EXTRACT_BITWISE, BV_EXTRACT_ITE, BV_EXTRACT_NESTED,
        Canonicalizer, PreconditionCheck, PreconditionPolicy, RewriteReport, canonicalize,
        canonicalize_root_bounded, default_manifest, is_extract_distributive_bitwise, mask,
    };

    #[test]
    fn finite_domain_constant_folds_preserve_float_and_rounding_mode_sorts() {
        let mut arena = TermArena::new();

        let one32 = arena.bv_const(32, 1).unwrap();
        let two32 = arena.bv_const(32, 2).unwrap();
        let sum32 = arena.bv_add(one32, two32).unwrap();
        let float = arena.fp_from_bits(sum32, 8, 24).unwrap();
        let float_symbol = arena.declare("f", Sort::Float { exp: 8, sig: 24 }).unwrap();
        let float_var = arena.var(float_symbol);
        let float_eq = arena.eq(float, float_var).unwrap();
        let folded_float_eq = canonicalize(&mut arena, float_eq).unwrap().term;
        let TermNode::App { op: Op::Eq, args } = arena.node(folded_float_eq) else {
            panic!("float equality must remain an equality");
        };
        assert_eq!(arena.sort_of(args[0]), Sort::Float { exp: 8, sig: 24 });
        assert_eq!(arena.sort_of(args[1]), Sort::Float { exp: 8, sig: 24 });

        let one3 = arena.bv_const(3, 1).unwrap();
        let two3 = arena.bv_const(3, 2).unwrap();
        let sum3 = arena.bv_add(one3, two3).unwrap();
        let mode = arena.rounding_mode_from_bits(sum3).unwrap();
        let mode_symbol = arena.declare("rm", Sort::RoundingMode).unwrap();
        let mode_var = arena.var(mode_symbol);
        let mode_eq = arena.eq(mode, mode_var).unwrap();
        let folded_mode_eq = canonicalize(&mut arena, mode_eq).unwrap().term;
        let TermNode::App { op: Op::Eq, args } = arena.node(folded_mode_eq) else {
            panic!("rounding-mode equality must remain an equality");
        };
        assert_eq!(arena.sort_of(args[0]), Sort::RoundingMode);
        assert_eq!(arena.sort_of(args[1]), Sort::RoundingMode);
    }

    #[test]
    fn bvadd_constant_chain_combines_and_wraps_constants() {
        let mut arena = TermArena::new();
        let x = arena.bv_var("x", 8).unwrap();
        let one = arena.bv_const(8, 1).unwrap();
        let two = arena.bv_const(8, 2).unwrap();
        let three = arena.bv_const(8, 3).unwrap();
        let inner = arena.bv_add(x, one).unwrap();
        let root = arena.bv_add(two, inner).unwrap();
        let expected = arena.bv_add(x, three).unwrap();

        let outcome = canonicalize(&mut arena, root).unwrap();
        assert_eq!(outcome.term, expected);
        assert!(
            outcome
                .report
                .applications()
                .iter()
                .any(|application| { application.rule_id.as_str() == BV_ADD_CONSTANT_CHAIN })
        );

        let two_hundred_fifty = arena.bv_const(8, 250).unwrap();
        let six = arena.bv_const(8, 6).unwrap();
        let wrapping_inner = arena.bv_add(x, two_hundred_fifty).unwrap();
        let wrapping = arena.bv_add(wrapping_inner, six).unwrap();
        assert_eq!(canonicalize(&mut arena, wrapping).unwrap().term, x);
    }

    #[test]
    fn bvadd_constant_chain_preserves_symbol_multiplicity() {
        let mut arena = TermArena::new();
        let x = arena.bv_var("x", 8).unwrap();
        let one = arena.bv_const(8, 1).unwrap();
        let two = arena.bv_const(8, 2).unwrap();
        let left = arena.bv_add(x, one).unwrap();
        let right = arena.bv_add(x, two).unwrap();
        let root = arena.bv_add(left, right).unwrap();
        let three = arena.bv_const(8, 3).unwrap();
        let xx = arena.bv_add(x, x).unwrap();
        let expected_root = arena.bv_add(xx, three).unwrap();
        let expected = canonicalize(&mut arena, expected_root).unwrap().term;

        assert_eq!(canonicalize(&mut arena, root).unwrap().term, expected);
    }

    #[test]
    fn bvadd_constant_chain_supports_wide_modular_wrap() {
        let mut arena = TermArena::new();
        let x = arena.bv_var("x", 129).unwrap();
        let high_bit = WideUint::from_u128(1, 129).shl(128);
        let high_a = arena.wide_bv_const(high_bit.clone());
        let high_b = arena.wide_bv_const(high_bit);
        let inner = arena.bv_add(x, high_a).unwrap();
        let root = arena.bv_add(inner, high_b).unwrap();

        assert_eq!(canonicalize(&mut arena, root).unwrap().term, x);
    }

    #[test]
    fn bvadd_constant_chain_is_exhaustively_equivalent_at_small_widths() {
        for width in 1..=5 {
            let limit = 1u128 << width;
            let mut arena = TermArena::new();
            let symbol = arena.declare("x", Sort::BitVec(width)).unwrap();
            let x = arena.var(symbol);
            for a in 0..limit {
                for b in 0..limit {
                    let ca = arena.bv_const(width, a).unwrap();
                    let cb = arena.bv_const(width, b).unwrap();
                    let inner = arena.bv_add(x, ca).unwrap();
                    let original = arena.bv_add(inner, cb).unwrap();
                    let rewritten = canonicalize(&mut arena, original).unwrap().term;
                    for xv in 0..limit {
                        let mut assignment = Assignment::new();
                        assignment.set(symbol, Value::Bv { width, value: xv });
                        assert_eq!(
                            eval(&arena, original, &assignment).unwrap(),
                            eval(&arena, rewritten, &assignment).unwrap(),
                            "width={width}, x={xv}, a={a}, b={b}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn bvadd_constant_cancels_across_equality_in_both_orientations() {
        let mut arena = TermArena::new();
        let x = arena.bv_var("x", 8).unwrap();
        let y = arena.bv_var("y", 8).unwrap();
        let five = arena.bv_const(8, 5).unwrap();
        let twelve = arena.bv_const(8, 12).unwrap();
        let seven = arena.bv_const(8, 7).unwrap();
        let xy = arena.bv_add(x, y).unwrap();
        let sum = arena.bv_add(xy, five).unwrap();
        let expected_root = arena.eq(xy, seven).unwrap();
        let expected = canonicalize(&mut arena, expected_root).unwrap().term;

        for root in [
            arena.eq(sum, twelve).unwrap(),
            arena.eq(twelve, sum).unwrap(),
        ] {
            let outcome = canonicalize(&mut arena, root).unwrap();
            assert_eq!(outcome.term, expected);
            assert!(
                outcome.report.applications().iter().any(|application| {
                    application.rule_id.as_str() == BV_EQ_ADD_CONSTANT_CANCEL
                })
            );
        }
    }

    #[test]
    fn bvadd_constant_equality_cancellation_wraps_and_preserves_multiplicity() {
        let mut arena = TermArena::new();
        let x = arena.bv_var("x", 8).unwrap();
        let max = arena.bv_const(8, 255).unwrap();
        let one = arena.bv_const(8, 1).unwrap();
        let two = arena.bv_const(8, 2).unwrap();
        let xx = arena.bv_add(x, x).unwrap();
        let sum = arena.bv_add(xx, max).unwrap();
        let root = arena.eq(sum, one).unwrap();
        let expected_root = arena.eq(xx, two).unwrap();
        let expected = canonicalize(&mut arena, expected_root).unwrap().term;

        assert_eq!(canonicalize(&mut arena, root).unwrap().term, expected);
    }

    #[test]
    fn bvadd_constant_equality_cancellation_supports_wide_values() {
        let mut arena = TermArena::new();
        let x = arena.bv_var("x", 129).unwrap();
        let offset = WideUint::from_u128(1, 129).shl(128);
        let target = offset.add(&WideUint::from_u128(7, 129));
        let adjusted = target.sub(&offset);
        let offset_term = arena.wide_bv_const(offset);
        let target_term = arena.wide_bv_const(target);
        let adjusted_term = arena.wide_bv_const(adjusted);
        let sum = arena.bv_add(x, offset_term).unwrap();
        let root = arena.eq(sum, target_term).unwrap();
        let expected_root = arena.eq(x, adjusted_term).unwrap();
        let expected = canonicalize(&mut arena, expected_root).unwrap().term;

        let outcome = canonicalize(&mut arena, root).unwrap();
        assert_eq!(outcome.term, expected);
        assert!(
            outcome
                .report
                .applications()
                .iter()
                .any(|application| { application.rule_id.as_str() == BV_EQ_ADD_CONSTANT_CANCEL })
        );
    }

    #[test]
    fn bvadd_constant_equality_cancellation_rejects_nonconstant_peers() {
        let mut arena = TermArena::new();
        let x = arena.bv_var("x", 8).unwrap();
        let y = arena.bv_var("y", 8).unwrap();
        let z = arena.bv_var("z", 8).unwrap();
        let one = arena.bv_const(8, 1).unwrap();
        let xy = arena.bv_add(x, y).unwrap();
        let x_plus_one = arena.bv_add(x, one).unwrap();
        let no_constant_peer = arena.eq(x_plus_one, z).unwrap();
        let no_constant_addend = arena.eq(xy, one).unwrap();

        for root in [no_constant_peer, no_constant_addend] {
            let outcome = canonicalize(&mut arena, root).unwrap();
            assert!(
                !outcome.report.applications().iter().any(|application| {
                    application.rule_id.as_str() == BV_EQ_ADD_CONSTANT_CANCEL
                })
            );
        }
    }

    #[test]
    #[allow(clippy::many_single_char_names)]
    fn bvadd_constant_equality_cancellation_is_exhaustive_through_width_three() {
        for width in 1..=3 {
            let limit = 1u128 << width;
            let mut arena = TermArena::new();
            let x_symbol = arena.declare("x", Sort::BitVec(width)).unwrap();
            let y_symbol = arena.declare("y", Sort::BitVec(width)).unwrap();
            let x = arena.var(x_symbol);
            let y = arena.var(y_symbol);
            let xy = arena.bv_add(x, y).unwrap();
            for c in 0..limit {
                for k in 0..limit {
                    let constant = arena.bv_const(width, c).unwrap();
                    let target = arena.bv_const(width, k).unwrap();
                    let sum = arena.bv_add(xy, constant).unwrap();
                    let original = arena.eq(sum, target).unwrap();
                    let rewritten = canonicalize(&mut arena, original).unwrap().term;
                    for xv in 0..limit {
                        for yv in 0..limit {
                            let mut assignment = Assignment::new();
                            assignment.set(x_symbol, Value::Bv { width, value: xv });
                            assignment.set(y_symbol, Value::Bv { width, value: yv });
                            assert_eq!(
                                eval(&arena, original, &assignment).unwrap(),
                                eval(&arena, rewritten, &assignment).unwrap(),
                                "width={width}, x={xv}, y={yv}, c={c}, k={k}"
                            );
                        }
                    }
                }
            }
        }
    }

    /// Each pair of binary commutative builders must canonicalize to the same
    /// term regardless of operand order.
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn commutative_ops_canonicalize_order_independently() {
        let mut a = TermArena::new();
        let x = a.bv_var("x", 4).unwrap();
        let y = a.bv_var("y", 4).unwrap();
        let p = a.bool_var("p").unwrap();
        let q = a.bool_var("q").unwrap();

        // (builder applied as (lhs, rhs), then (rhs, lhs)) must agree.
        let bv_cases: [fn(&mut TermArena, TermId, TermId) -> TermId; 8] = [
            |a, l, r| a.bv_add(l, r).unwrap(),
            |a, l, r| a.bv_mul(l, r).unwrap(),
            |a, l, r| a.bv_and(l, r).unwrap(),
            |a, l, r| a.bv_or(l, r).unwrap(),
            |a, l, r| a.bv_xor(l, r).unwrap(),
            |a, l, r| a.bv_nand(l, r).unwrap(),
            |a, l, r| a.bv_nor(l, r).unwrap(),
            |a, l, r| a.bv_xnor(l, r).unwrap(),
        ];
        for case in bv_cases {
            let forward = case(&mut a, x, y);
            let reverse = case(&mut a, y, x);
            let cf = canonicalize(&mut a, forward).unwrap().term;
            let cr = canonicalize(&mut a, reverse).unwrap().term;
            assert_eq!(cf, cr, "bv commutative op did not canonicalize uniquely");
        }

        let bool_cases: [fn(&mut TermArena, TermId, TermId) -> TermId; 3] = [
            |a, l, r| a.and(l, r).unwrap(),
            |a, l, r| a.or(l, r).unwrap(),
            |a, l, r| a.xor(l, r).unwrap(),
        ];
        for case in bool_cases {
            let forward = case(&mut a, p, q);
            let reverse = case(&mut a, q, p);
            let cf = canonicalize(&mut a, forward).unwrap().term;
            let cr = canonicalize(&mut a, reverse).unwrap().term;
            assert_eq!(cf, cr, "bool commutative op did not canonicalize uniquely");
        }

        // `=` is commutative on both BV and Bool operands.
        let eq_bv_fwd = a.eq(x, y).unwrap();
        let eq_bv_rev = a.eq(y, x).unwrap();
        assert_eq!(
            canonicalize(&mut a, eq_bv_fwd).unwrap().term,
            canonicalize(&mut a, eq_bv_rev).unwrap().term,
        );
        let eq_bool_fwd = a.eq(p, q).unwrap();
        let eq_bool_rev = a.eq(q, p).unwrap();
        assert_eq!(
            canonicalize(&mut a, eq_bool_fwd).unwrap().term,
            canonicalize(&mut a, eq_bool_rev).unwrap().term,
        );
    }

    /// The headline win: `(= (bvmul a b) (bvmul b a))` folds to `true` because
    /// both multipliers canonicalize to the same term and the `=` reflexivity
    /// rule then fires — no multiplier bit-blasting.
    #[test]
    fn multiplier_commutativity_goal_folds_to_true() {
        let mut a = TermArena::new();
        let x = a.bv_var("x", 8).unwrap();
        let y = a.bv_var("y", 8).unwrap();
        let xy = a.bv_mul(x, y).unwrap();
        let yx = a.bv_mul(y, x).unwrap();
        let goal = a.eq(xy, yx).unwrap();

        let outcome = canonicalize(&mut a, goal).unwrap();
        assert_eq!(outcome.term, a.bool_const(true));
    }

    /// Non-commutative operators must never have their operands reordered.
    #[test]
    fn non_commutative_ops_are_not_reordered() {
        let mut a = TermArena::new();
        // Declare so that x has the larger TermId; (op x y) with x > y would be
        // "out of ascending order" — but for non-commutative ops it must stay.
        let y = a.bv_var("y", 8).unwrap();
        let x = a.bv_var("x", 8).unwrap();
        assert!(x > y, "test relies on x having the larger TermId");

        let sub = a.bv_sub(x, y).unwrap();
        assert_eq!(canonicalize(&mut a, sub).unwrap().term, sub);

        let udiv = a.bv_udiv(x, y).unwrap();
        assert_eq!(canonicalize(&mut a, udiv).unwrap().term, udiv);

        let ult = a.bv_ult(x, y).unwrap();
        assert_eq!(canonicalize(&mut a, ult).unwrap().term, ult);

        let concat = a.concat(x, y).unwrap();
        assert_eq!(canonicalize(&mut a, concat).unwrap().term, concat);

        // Uninterpreted-function argument order is meaningful.
        let f = a
            .declare_fun("f", &[Sort::BitVec(8), Sort::BitVec(8)], Sort::BitVec(8))
            .unwrap();
        let fxy = a.apply(f, &[x, y]).unwrap();
        assert_eq!(canonicalize(&mut a, fxy).unwrap().term, fxy);
    }

    /// Denotation must be preserved: original and canonicalized terms agree under
    /// every assignment, including nested mixed terms.
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn commutative_canonicalization_preserves_denotation() {
        let mut a = TermArena::new();
        let x_sym = a.declare("x", Sort::BitVec(3)).unwrap();
        let y_sym = a.declare("y", Sort::BitVec(3)).unwrap();
        let z_sym = a.declare("z", Sort::BitVec(3)).unwrap();
        let p_sym = a.declare("p", Sort::Bool).unwrap();
        let x = a.var(x_sym);
        let y = a.var(y_sym);
        let z = a.var(z_sym);
        let p = a.var(p_sym);

        // Nested mixed commutative/non-commutative terms.
        let mul = a.bv_mul(z, x).unwrap();
        let add = a.bv_add(mul, y).unwrap();
        let sub = a.bv_sub(add, x).unwrap();
        let and = a.bv_and(sub, z).unwrap();
        let eq = a.eq(and, y).unwrap();
        let xor = a.bv_xor(y, mul).unwrap();
        let eq2 = a.eq(xor, z).unwrap();
        let body = a.and(eq, eq2).unwrap();
        let goal = a.or(p, body).unwrap();
        let terms = [mul, add, and, goal];

        let rewritten = terms
            .iter()
            .map(|&t| canonicalize(&mut a, t).unwrap().term)
            .collect::<Vec<_>>();

        for xv in 0..8u128 {
            for yv in 0..8u128 {
                for zv in 0..8u128 {
                    for pv in [false, true] {
                        let mut asg = Assignment::new();
                        asg.set(
                            x_sym,
                            Value::Bv {
                                width: 3,
                                value: xv,
                            },
                        );
                        asg.set(
                            y_sym,
                            Value::Bv {
                                width: 3,
                                value: yv,
                            },
                        );
                        asg.set(
                            z_sym,
                            Value::Bv {
                                width: 3,
                                value: zv,
                            },
                        );
                        asg.set(p_sym, Value::Bool(pv));
                        for (&orig, &canon) in terms.iter().zip(&rewritten) {
                            assert_eq!(
                                eval(&a, orig, &asg).unwrap(),
                                eval(&a, canon, &asg).unwrap(),
                            );
                        }
                    }
                }
            }
        }
    }

    /// Every association of an AC operator over the same three operands must
    /// canonicalize to one and the same term: `a*(b*c)`, `(a*b)*c`, and
    /// `c*(a*b)` (and the reversed grouping) all coincide after AC-flattening.
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn ac_ops_canonicalize_associatively() {
        let mut a = TermArena::new();
        let x = a.bv_var("x", 4).unwrap();
        let y = a.bv_var("y", 4).unwrap();
        let z = a.bv_var("z", 4).unwrap();
        let p = a.bool_var("p").unwrap();
        let q = a.bool_var("q").unwrap();
        let r = a.bool_var("r").unwrap();

        // Each bv builder, applied as a*(b*c), (a*b)*c, c*(a*b), must agree.
        let bv_cases: [fn(&mut TermArena, TermId, TermId) -> TermId; 6] = [
            |a, l, r| a.bv_add(l, r).unwrap(),
            |a, l, r| a.bv_mul(l, r).unwrap(),
            |a, l, r| a.bv_and(l, r).unwrap(),
            |a, l, r| a.bv_or(l, r).unwrap(),
            |a, l, r| a.bv_xor(l, r).unwrap(),
            |a, l, r| a.bv_xnor(l, r).unwrap(),
        ];
        for case in bv_cases {
            let bc = case(&mut a, y, z);
            let right = case(&mut a, x, bc); // a*(b*c)
            let ab = case(&mut a, x, y);
            let left = case(&mut a, ab, z); // (a*b)*c
            let ab2 = case(&mut a, x, y);
            let rot = case(&mut a, z, ab2); // c*(a*b)
            let cr = canonicalize(&mut a, right).unwrap().term;
            let cl = canonicalize(&mut a, left).unwrap().term;
            let crot = canonicalize(&mut a, rot).unwrap().term;
            assert_eq!(cr, cl, "AC bv op: a*(b*c) != (a*b)*c");
            assert_eq!(cl, crot, "AC bv op: (a*b)*c != c*(a*b)");
        }

        let bool_cases: [fn(&mut TermArena, TermId, TermId) -> TermId; 3] = [
            |a, l, r| a.and(l, r).unwrap(),
            |a, l, r| a.or(l, r).unwrap(),
            |a, l, r| a.xor(l, r).unwrap(),
        ];
        for case in bool_cases {
            let qr = case(&mut a, q, r);
            let right = case(&mut a, p, qr);
            let pq = case(&mut a, p, q);
            let left = case(&mut a, pq, r);
            let pq2 = case(&mut a, p, q);
            let rot = case(&mut a, r, pq2);
            let cr = canonicalize(&mut a, right).unwrap().term;
            let cl = canonicalize(&mut a, left).unwrap().term;
            let crot = canonicalize(&mut a, rot).unwrap().term;
            assert_eq!(cr, cl, "AC bool op: p*(q*r) != (p*q)*r");
            assert_eq!(cl, crot, "AC bool op: (p*q)*r != r*(p*q)");
        }
    }

    /// The AC headline win: `(= (a*(b*c)) (c*(a*b)))` folds to `true` because
    /// both multiplier trees AC-canonicalize to the same term and `=` reflexivity
    /// then fires — no multiplier bit-blasting, even across the multiplier tree.
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn ac_multiplier_tree_equality_folds_to_true() {
        let mut a = TermArena::new();
        let x = a.bv_var("x", 8).unwrap();
        let y = a.bv_var("y", 8).unwrap();
        let z = a.bv_var("z", 8).unwrap();
        let bc = a.bv_mul(y, z).unwrap();
        let lhs = a.bv_mul(x, bc).unwrap(); // a*(b*c)
        let ab = a.bv_mul(x, y).unwrap();
        let rhs = a.bv_mul(z, ab).unwrap(); // c*(a*b)
        let goal = a.eq(lhs, rhs).unwrap();

        let outcome = canonicalize(&mut a, goal).unwrap();
        assert_eq!(outcome.term, a.bool_const(true));
    }

    /// A `bvadd` accumulator WIDER than [`AC_REBUILD_MAX_OPERANDS`] keeps its
    /// input association, so every prefix stays a subterm of the next one.
    ///
    /// This is the sharing the `QF_BV/Sage2` family depends on: the source
    /// asserts a bound on many prefixes of one accumulator, and rebuilding each
    /// prefix as its own balanced tree over sorted operands gave each of them a
    /// private adder tree — a CNF that neither our SAT core nor `CaDiCaL` cracked
    /// (`bench_6444.smt2`: unsolved at 60 s rebuilt, 8.5 ms preserved).
    ///
    /// The check is structural *and* denotational: the wide chain's prefixes
    /// must still be shared, and canonicalization must not change any value.
    #[test]
    fn wide_bv_add_chains_keep_their_association_and_prefix_sharing() {
        let mut a = TermArena::new();
        let width = 8;
        let syms: Vec<_> = (0..AC_REBUILD_MAX_OPERANDS + 4)
            .map(|i| a.declare(&format!("v{i}"), Sort::BitVec(width)).unwrap())
            .collect();
        // Left-associated accumulator; remember every prefix.
        let mut prefixes = vec![a.var(syms[0])];
        for &sym in &syms[1..] {
            let next = a.var(sym);
            let sum = a.bv_add(*prefixes.last().unwrap(), next).unwrap();
            prefixes.push(sum);
        }
        let canonical: Vec<_> = prefixes
            .iter()
            .map(|&t| canonicalize(&mut a, t).unwrap().term)
            .collect();

        // Structural: past the cap, prefix k+1 must literally contain prefix k.
        for k in AC_REBUILD_MAX_OPERANDS..prefixes.len() - 1 {
            let TermNode::App { op, args } = a.node(canonical[k + 1]).clone() else {
                panic!("prefix {} is not an application", k + 1);
            };
            assert_eq!(op, Op::BvAdd);
            assert!(
                args.contains(&canonical[k]),
                "canonicalizing a {}-operand chain dropped the prefix sharing at k={k}",
                prefixes.len()
            );
        }

        // Denotational: canonicalization changes no value, at or past the cap.
        let mut asg = Assignment::new();
        for (i, &sym) in syms.iter().enumerate() {
            asg.set(
                sym,
                Value::Bv {
                    width,
                    value: (i as u128 * 37 + 11) % 256,
                },
            );
        }
        for (&orig, &canon) in prefixes.iter().zip(&canonical) {
            assert_eq!(
                eval(&a, orig, &asg).unwrap(),
                eval(&a, canon, &asg).unwrap(),
                "wide-chain canonicalization changed a value"
            );
        }
    }

    /// Discovering that an AC chain exceeds the rebuild cap must neither walk
    /// recursively nor rescan every prefix in full. This corpus-shaped depth is
    /// intentionally far beyond the native stack and pins the bounded collector.
    #[test]
    fn deep_wide_ac_chain_declines_rebuild_without_stack_growth() {
        const DEPTH: usize = 100_000;

        let mut arena = TermArena::new();
        let leaf = arena.bv_var("deep_ac_leaf", 8).unwrap();
        let mut root = leaf;
        for _ in 0..DEPTH {
            root = arena.bv_add(root, leaf).unwrap();
        }

        let canonical = canonicalize(&mut arena, root).unwrap().term;
        assert_eq!(arena.sort_of(canonical), Sort::BitVec(8));
        assert!(matches!(
            arena.node(canonical),
            TermNode::App { op: Op::BvAdd, .. }
        ));
    }

    /// AC-flattening must preserve denotation: original and canonical agree under
    /// every 3-bit assignment, for each AC operator over a nested tree — including
    /// `bvxnor`, whose associativity justifies its AC inclusion.
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn ac_flattening_preserves_denotation() {
        let mut a = TermArena::new();
        let x_sym = a.declare("x", Sort::BitVec(3)).unwrap();
        let y_sym = a.declare("y", Sort::BitVec(3)).unwrap();
        let z_sym = a.declare("z", Sort::BitVec(3)).unwrap();
        let w_sym = a.declare("w", Sort::BitVec(3)).unwrap();
        let x = a.var(x_sym);
        let y = a.var(y_sym);
        let z = a.var(z_sym);
        let w = a.var(w_sym);

        // For each AC bv builder, build a deep mixed-association tree over 4 vars.
        let bv_cases: [fn(&mut TermArena, TermId, TermId) -> TermId; 6] = [
            |a, l, r| a.bv_add(l, r).unwrap(),
            |a, l, r| a.bv_mul(l, r).unwrap(),
            |a, l, r| a.bv_and(l, r).unwrap(),
            |a, l, r| a.bv_or(l, r).unwrap(),
            |a, l, r| a.bv_xor(l, r).unwrap(),
            |a, l, r| a.bv_xnor(l, r).unwrap(),
        ];
        let mut terms = Vec::new();
        for case in bv_cases {
            // (x op (y op z)) op ((z op w) op x) — nested, repeated operands.
            let yz = case(&mut a, y, z);
            let left = case(&mut a, x, yz);
            let zw = case(&mut a, z, w);
            let right = case(&mut a, zw, x);
            terms.push(case(&mut a, left, right));
        }
        let rewritten = terms
            .iter()
            .map(|&t| canonicalize(&mut a, t).unwrap().term)
            .collect::<Vec<_>>();

        for xv in 0..8u128 {
            for yv in 0..8u128 {
                for zv in 0..8u128 {
                    for wv in 0..8u128 {
                        let mut asg = Assignment::new();
                        asg.set(
                            x_sym,
                            Value::Bv {
                                width: 3,
                                value: xv,
                            },
                        );
                        asg.set(
                            y_sym,
                            Value::Bv {
                                width: 3,
                                value: yv,
                            },
                        );
                        asg.set(
                            z_sym,
                            Value::Bv {
                                width: 3,
                                value: zv,
                            },
                        );
                        asg.set(
                            w_sym,
                            Value::Bv {
                                width: 3,
                                value: wv,
                            },
                        );
                        for (&orig, &canon) in terms.iter().zip(&rewritten) {
                            assert_eq!(
                                eval(&a, orig, &asg).unwrap(),
                                eval(&a, canon, &asg).unwrap(),
                                "AC flattening changed denotation",
                            );
                        }
                    }
                }
            }
        }
    }

    /// Operators that are commutative but NOT associative (`=`, `bvnand`,
    /// `bvnor`) and non-commutative operators must NOT be AC-flattened: a nested
    /// tree keeps its grouping. We assert each canonicalizes to a term that still
    /// has the original outer op with the original (or merely binary-sorted)
    /// grouping — never collapsed across the nesting.
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn non_ac_ops_are_not_flattened() {
        let mut a = TermArena::new();
        let x = a.bv_var("x", 4).unwrap();
        let y = a.bv_var("y", 4).unwrap();
        let z = a.bv_var("z", 4).unwrap();
        let p = a.bool_var("p").unwrap();
        let q = a.bool_var("q").unwrap();

        // bvnand: associative-looking grouping must be preserved (its denotation
        // depends on grouping). Canonical of nand(nand(x,y), z) must still have a
        // nand whose operand is itself a nand — i.e. NOT flattened to 3 leaves.
        let inner = a.bv_nand(x, y).unwrap();
        let outer = a.bv_nand(inner, z).unwrap();
        let canon = canonicalize(&mut a, outer).unwrap().term;
        let TermNode::App {
            op: Op::BvNand,
            args,
        } = a.node(canon)
        else {
            panic!("bvnand canonical must remain a bvnand");
        };
        let has_nand_child = args
            .iter()
            .any(|&c| matches!(a.node(c), TermNode::App { op: Op::BvNand, .. }));
        assert!(has_nand_child, "bvnand must not be AC-flattened");

        // bvnor likewise.
        let inner = a.bv_nor(x, y).unwrap();
        let outer = a.bv_nor(inner, z).unwrap();
        let canon = canonicalize(&mut a, outer).unwrap().term;
        let TermNode::App {
            op: Op::BvNor,
            args,
        } = a.node(canon)
        else {
            panic!("bvnor canonical must remain a bvnor");
        };
        assert!(
            args.iter()
                .any(|&c| matches!(a.node(c), TermNode::App { op: Op::BvNor, .. })),
            "bvnor must not be AC-flattened"
        );

        // Eq-nesting: (= (= p q) (= q p)) — Eq is commutative-only. The two inner
        // equalities canonicalize equal, so `=` reflexivity folds to true, but the
        // point is the OUTER `=` is never AC-flattened into a 3-way structure.
        let eq_pq = a.eq(p, q).unwrap();
        let eq_qp = a.eq(q, p).unwrap();
        let bool_eq = a.eq(eq_pq, eq_qp).unwrap();
        let canon = canonicalize(&mut a, bool_eq).unwrap().term;
        assert_eq!(
            canon,
            a.bool_const(true),
            "(= (= p q) (= q p)) folds to true"
        );

        // bvsub: non-commutative, nested grouping must be untouched.
        let sub_inner = a.bv_sub(x, y).unwrap();
        let sub_outer = a.bv_sub(sub_inner, z).unwrap();
        assert_eq!(canonicalize(&mut a, sub_outer).unwrap().term, sub_outer);

        // A comparison is not AC-flattenable (Bool result, non-commutative).
        let ult = a.bv_ult(x, y).unwrap();
        assert_eq!(canonicalize(&mut a, ult).unwrap().term, ult);

        // concat is non-commutative; nesting preserved.
        let cc_inner = a.concat(x, y).unwrap();
        let cc_outer = a.concat(cc_inner, z).unwrap();
        assert_eq!(canonicalize(&mut a, cc_outer).unwrap().term, cc_outer);

        // Uninterpreted apply argument order/grouping is meaningful.
        let f = a
            .declare_fun("f", &[Sort::BitVec(4), Sort::BitVec(4)], Sort::BitVec(4))
            .unwrap();
        let fxy = a.apply(f, &[x, y]).unwrap();
        assert_eq!(canonicalize(&mut a, fxy).unwrap().term, fxy);
    }

    /// `bvnot(bvnot x)` cancels to `x`; a triple `bvnot` collapses to a single
    /// `bvnot`; a lone `bvnot x` is left untouched.
    #[test]
    fn bv_double_not_involution() {
        let mut a = TermArena::new();
        let x = a.bv_var("x", 4).unwrap();

        let not_x = a.bv_not(x).unwrap();
        let not_not_x = a.bv_not(not_x).unwrap();
        assert_eq!(canonicalize(&mut a, not_not_x).unwrap().term, x);

        let not_not_not_x = a.bv_not(not_not_x).unwrap();
        assert_eq!(canonicalize(&mut a, not_not_not_x).unwrap().term, not_x);

        // A single complement is not rewritten.
        assert_eq!(canonicalize(&mut a, not_x).unwrap().term, not_x);
    }

    /// `bvneg(bvneg x)` cancels to `x`; a triple `bvneg` collapses to a single
    /// `bvneg`; a lone `bvneg x` is left untouched.
    #[test]
    fn bv_double_neg_involution() {
        let mut a = TermArena::new();
        let x = a.bv_var("x", 4).unwrap();

        let neg_x = a.bv_neg(x).unwrap();
        let neg_neg_x = a.bv_neg(neg_x).unwrap();
        assert_eq!(canonicalize(&mut a, neg_neg_x).unwrap().term, x);

        let neg_neg_neg_x = a.bv_neg(neg_neg_x).unwrap();
        assert_eq!(canonicalize(&mut a, neg_neg_neg_x).unwrap().term, neg_x);

        // A single negation is not rewritten.
        assert_eq!(canonicalize(&mut a, neg_x).unwrap().term, neg_x);
    }

    /// The double-not/double-neg involutions preserve denotation over every
    /// 4-bit assignment, including the all-zeros, all-ones, and sign-bit-only
    /// `INT_MIN` (`1000`) overflow corner where `bvneg` is its own value.
    #[test]
    fn bv_double_involutions_preserve_denotation() {
        let mut a = TermArena::new();
        let x_sym = a.declare("x", Sort::BitVec(4)).unwrap();
        let x = a.var(x_sym);

        let not_not_x = {
            let n = a.bv_not(x).unwrap();
            a.bv_not(n).unwrap()
        };
        let neg_neg_x = {
            let n = a.bv_neg(x).unwrap();
            a.bv_neg(n).unwrap()
        };
        let terms = [not_not_x, neg_neg_x];
        let rewritten = terms
            .iter()
            .map(|&t| canonicalize(&mut a, t).unwrap().term)
            .collect::<Vec<_>>();
        // Both involutions collapse fully to `x`.
        assert!(rewritten.iter().all(|&t| t == x));

        for xv in 0..16u128 {
            let mut asg = Assignment::new();
            asg.set(
                x_sym,
                Value::Bv {
                    width: 4,
                    value: xv,
                },
            );
            for (&orig, &canon) in terms.iter().zip(&rewritten) {
                assert_eq!(
                    eval(&a, orig, &asg).unwrap(),
                    eval(&a, canon, &asg).unwrap(),
                    "double involution changed denotation at x = {xv}",
                );
            }
        }

        // Explicit INT_MIN corner: bvneg(bvneg 0b1000) == 0b1000.
        let mut asg = Assignment::new();
        asg.set(
            x_sym,
            Value::Bv {
                width: 4,
                value: 0b1000,
            },
        );
        assert_eq!(
            eval(&a, neg_neg_x, &asg).unwrap(),
            Value::Bv {
                width: 4,
                value: 0b1000,
            },
        );
    }

    /// All eight BV comparison ops applied to structurally identical operands
    /// fold to the right Boolean constant: `false` for the strict orderings and
    /// `true` for the non-strict ones.
    #[test]
    fn bv_compare_reflexive_folds_all_eight() {
        let mut a = TermArena::new();
        let x = a.bv_var("x", 4).unwrap();
        let truth = a.bool_const(true);
        let falsity = a.bool_const(false);

        // (builder, expected folded constant).
        let strict: [fn(&mut TermArena, TermId, TermId) -> TermId; 4] = [
            |a, l, r| a.bv_ult(l, r).unwrap(),
            |a, l, r| a.bv_ugt(l, r).unwrap(),
            |a, l, r| a.bv_slt(l, r).unwrap(),
            |a, l, r| a.bv_sgt(l, r).unwrap(),
        ];
        for case in strict {
            let cmp = case(&mut a, x, x);
            assert_eq!(
                canonicalize(&mut a, cmp).unwrap().term,
                falsity,
                "strict `x ⋈ x` must fold to false",
            );
        }

        let non_strict: [fn(&mut TermArena, TermId, TermId) -> TermId; 4] = [
            |a, l, r| a.bv_ule(l, r).unwrap(),
            |a, l, r| a.bv_uge(l, r).unwrap(),
            |a, l, r| a.bv_sle(l, r).unwrap(),
            |a, l, r| a.bv_sge(l, r).unwrap(),
        ];
        for case in non_strict {
            let cmp = case(&mut a, x, x);
            assert_eq!(
                canonicalize(&mut a, cmp).unwrap().term,
                truth,
                "non-strict `x ⋈ x` must fold to true",
            );
        }
    }

    /// `(ite c true false)` collapses to the condition `c`; a non-`true`/`false`
    /// branch pair is left alone.
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn ite_bool_identity_collapses_to_condition() {
        let mut a = TermArena::new();
        let c = a.bool_var("c").unwrap();
        let t = a.bool_const(true);
        let f = a.bool_const(false);
        let ite = a.ite(c, t, f).unwrap();
        assert_eq!(
            canonicalize(&mut a, ite).unwrap().term,
            c,
            "`(ite c true false)` is just `c`",
        );

        // Branches that are not exactly true/false do not fold to the condition.
        let p = a.bool_var("p").unwrap();
        let ite2 = a.ite(c, t, p).unwrap();
        assert_ne!(
            canonicalize(&mut a, ite2).unwrap().term,
            c,
            "`(ite c true p)` must not collapse to `c`",
        );
    }

    /// `(= p true)` and `(= true p)` collapse to `p`; `(= p false)` to `(not p)`; a
    /// bit-vector equality with a constant is NOT affected.
    #[test]
    #[allow(clippy::many_single_char_names, clippy::similar_names)]
    fn eq_with_boolean_constant_simplifies() {
        let mut a = TermArena::new();
        let p = a.bool_var("p").unwrap();
        let t = a.bool_const(true);
        let f = a.bool_const(false);
        let not_p = a.not(p).unwrap();

        let eq_pt = a.eq(p, t).unwrap();
        let eq_tp = a.eq(t, p).unwrap();
        let eq_pf = a.eq(p, f).unwrap();
        assert_eq!(canonicalize(&mut a, eq_pt).unwrap().term, p);
        assert_eq!(canonicalize(&mut a, eq_tp).unwrap().term, p);
        assert_eq!(canonicalize(&mut a, eq_pf).unwrap().term, not_p);

        // A bit-vector `=` with a constant is a predicate, not simplified to the var.
        let x = a.bv_var("x", 4).unwrap();
        let five = a.bv_const(4, 5).unwrap();
        let bv_eq = a.eq(x, five).unwrap();
        assert_eq!(
            canonicalize(&mut a, bv_eq).unwrap().term,
            bv_eq,
            "bit-vector equality with a constant must not be rewritten",
        );

        // Denotation: (= q true) ≡ q and (= q false) ≡ ¬q over both Boolean values.
        let qs = a.declare("q", Sort::Bool).unwrap();
        let q = a.var(qs);
        let q_true = a.eq(q, t).unwrap();
        let q_false = a.eq(q, f).unwrap();
        let q_true_c = canonicalize(&mut a, q_true).unwrap().term;
        let q_false_c = canonicalize(&mut a, q_false).unwrap().term;
        for b in [false, true] {
            let mut asg = Assignment::new();
            asg.set(qs, Value::Bool(b));
            assert_eq!(
                eval(&a, q_true, &asg).unwrap(),
                eval(&a, q_true_c, &asg).unwrap(),
            );
            assert_eq!(
                eval(&a, q_false, &asg).unwrap(),
                eval(&a, q_false_c, &asg).unwrap(),
            );
        }
    }

    /// Array select folds: read-over-write at the same index, and select of a
    /// constant array, both return the stored/constant value; a read at a
    /// *different* (non-identical) index is left alone.
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn array_select_folds() {
        let mut a = TermArena::new();
        let arr = a.array_var("arr", 4, 8).unwrap();
        let i = a.bv_var("i", 4).unwrap();
        let j = a.bv_var("j", 4).unwrap();
        let v = a.bv_var("v", 8).unwrap();

        // (select (store arr i v) i) -> v
        let stored = a.store(arr, i, v).unwrap();
        let sel_same = a.select(stored, i).unwrap();
        assert_eq!(canonicalize(&mut a, sel_same).unwrap().term, v);

        // (select (store arr i v) j) with j != i (different TermId) is NOT folded.
        let sel_other = a.select(stored, j).unwrap();
        assert_eq!(canonicalize(&mut a, sel_other).unwrap().term, sel_other);

        // (select (const-array v) j) -> v for any index.
        let ca = a.const_array(4, v).unwrap();
        let sel_const = a.select(ca, j).unwrap();
        assert_eq!(canonicalize(&mut a, sel_const).unwrap().term, v);
    }

    /// A comparison of two *different* operands is never folded by reflexivity.
    #[test]
    fn bv_compare_reflexive_ignores_distinct_operands() {
        let mut a = TermArena::new();
        let x = a.bv_var("x", 4).unwrap();
        let y = a.bv_var("y", 4).unwrap();
        let ult = a.bv_ult(x, y).unwrap();
        assert_eq!(canonicalize(&mut a, ult).unwrap().term, ult);
    }

    /// Unsigned comparison saturation against 0 / all-ones folds the tautologies and
    /// contradictions, and — crucially — leaves the non-extreme directions alone.
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn bv_compare_saturation_folds_only_the_extremes() {
        let mut a = TermArena::new();
        let x = a.bv_var("x", 4).unwrap();
        let y = a.bv_var("y", 4).unwrap();
        let zero = a.bv_const(4, 0).unwrap();
        let ones = a.bv_const(4, 15).unwrap();
        let f = a.bool_const(false);
        let t = a.bool_const(true);

        // (comparison term, expected folded constant).
        let folds: [(TermId, TermId); 8] = [
            (a.bv_ult(x, zero).unwrap(), f), // x < 0 -> false
            (a.bv_ule(x, ones).unwrap(), t), // x <= MAX -> true
            (a.bv_ugt(x, ones).unwrap(), f), // x > MAX -> false
            (a.bv_uge(x, zero).unwrap(), t), // x >= 0 -> true
            (a.bv_ult(ones, y).unwrap(), f), // MAX < y -> false
            (a.bv_ule(zero, y).unwrap(), t), // 0 <= y -> true
            (a.bv_ugt(zero, y).unwrap(), f), // 0 > y -> false
            (a.bv_uge(ones, y).unwrap(), t), // MAX >= y -> true
        ];
        for (cmp, expected) in folds {
            assert_eq!(canonicalize(&mut a, cmp).unwrap().term, expected);
        }

        // Must NOT fold (genuine non-tautologies + a signed case + no extreme const).
        let not_folded: [TermId; 4] = [
            a.bv_ult(x, ones).unwrap(), // x < MAX: false only when x == MAX
            a.bv_ule(x, zero).unwrap(), // x <= 0: true only when x == 0
            a.bv_slt(x, zero).unwrap(), // signed: not handled (extremes differ)
            a.bv_ult(x, y).unwrap(),    // no extreme constant
        ];
        for cmp in not_folded {
            assert_eq!(
                canonicalize(&mut a, cmp).unwrap().term,
                cmp,
                "non-extreme comparison must not be saturated",
            );
        }
    }

    /// Exhaustive denotation gate: each saturation fold must match the original
    /// comparison at every 4-bit value of `x`.
    #[test]
    fn bv_compare_saturation_preserves_denotation() {
        let mut a = TermArena::new();
        let x_sym = a.declare("x", Sort::BitVec(4)).unwrap();
        let x = a.var(x_sym);
        let zero = a.bv_const(4, 0).unwrap();
        let ones = a.bv_const(4, 15).unwrap();

        let cases: [(TermId, bool); 4] = [
            (a.bv_ult(x, zero).unwrap(), false),
            (a.bv_ule(x, ones).unwrap(), true),
            (a.bv_ugt(x, ones).unwrap(), false),
            (a.bv_uge(x, zero).unwrap(), true),
        ];
        for (cmp, expected) in cases {
            for v in 0..16u128 {
                let mut asg = Assignment::new();
                asg.set(x_sym, Value::Bv { width: 4, value: v });
                assert_eq!(
                    eval(&a, cmp, &asg).unwrap(),
                    Value::Bool(expected),
                    "saturation fold must match the comparison at every value",
                );
            }
        }
    }

    /// Denotation cross-check: for a few comparison ops (including a signed one),
    /// the folded constant equals the original comparison evaluated at every
    /// 4-bit value of `x` — covering signed and unsigned semantics, including the
    /// sign-bit-set range where signed/unsigned ordering diverge.
    #[test]
    fn bv_compare_reflexive_preserves_denotation() {
        let mut a = TermArena::new();
        let x_sym = a.declare("x", Sort::BitVec(4)).unwrap();
        let x = a.var(x_sym);

        // Unsigned strict, unsigned non-strict, signed strict, signed non-strict.
        let ult = a.bv_ult(x, x).unwrap();
        let uge = a.bv_uge(x, x).unwrap();
        let slt = a.bv_slt(x, x).unwrap();
        let sle = a.bv_sle(x, x).unwrap();
        let terms = [ult, uge, slt, sle];
        let rewritten = terms
            .iter()
            .map(|&t| canonicalize(&mut a, t).unwrap().term)
            .collect::<Vec<_>>();

        for xv in 0..16u128 {
            let mut asg = Assignment::new();
            asg.set(
                x_sym,
                Value::Bv {
                    width: 4,
                    value: xv,
                },
            );
            for (&orig, &canon) in terms.iter().zip(&rewritten) {
                assert_eq!(
                    eval(&a, orig, &asg).unwrap(),
                    eval(&a, canon, &asg).unwrap(),
                    "compare reflexivity changed denotation at x = {xv}",
                );
            }
        }
    }

    /// `bvmul x 2^k` strength-reduces to `bvshl x k`, regardless of which side
    /// the power-of-two constant sits on.
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn bv_mul_pow2_strength_reduces_left_shift() {
        let mut a = TermArena::new();
        let x = a.bv_var("x", 8).unwrap();
        let four = a.bv_const(8, 4).unwrap();
        let two = a.bv_const(8, 2).unwrap();
        let expected = a.bv_shl(x, two).unwrap();

        // Constant on the right.
        let mul_right = a.bv_mul(x, four).unwrap();
        assert_eq!(canonicalize(&mut a, mul_right).unwrap().term, expected);

        // Constant on the left.
        let mul_left = a.bv_mul(four, x).unwrap();
        assert_eq!(canonicalize(&mut a, mul_left).unwrap().term, expected);
    }

    /// `bvmul x 4` and its canonical `bvshl x 2` agree under every 4-bit value
    /// of `x`, including the high-bit wraparound cases where the product
    /// overflows the width.
    #[test]
    fn bv_mul_pow2_preserves_denotation() {
        let mut a = TermArena::new();
        let x_sym = a.declare("x", Sort::BitVec(4)).unwrap();
        let x = a.var(x_sym);
        let four = a.bv_const(4, 4).unwrap();
        let mul = a.bv_mul(x, four).unwrap();
        let canon = canonicalize(&mut a, mul).unwrap().term;

        // It actually strength-reduced to a left shift by 2.
        let two = a.bv_const(4, 2).unwrap();
        let expected = a.bv_shl(x, two).unwrap();
        assert_eq!(canon, expected);

        for xv in 0..16u128 {
            let mut asg = Assignment::new();
            asg.set(
                x_sym,
                Value::Bv {
                    width: 4,
                    value: xv,
                },
            );
            assert_eq!(
                eval(&a, mul, &asg).unwrap(),
                eval(&a, canon, &asg).unwrap(),
                "mul-by-power-of-two changed denotation at x = {xv}",
            );
        }
    }

    /// Negatives: non-power-of-two and constant-free multiplies are not
    /// strength-reduced; `*1` and `*0` still go to their existing identities.
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn bv_mul_pow2_negatives() {
        let mut a = TermArena::new();
        let x = a.bv_var("x", 8).unwrap();
        let y = a.bv_var("y", 8).unwrap();
        let three = a.bv_const(8, 3).unwrap();
        let one = a.bv_const(8, 1).unwrap();
        let zero = a.bv_const(8, 0).unwrap();

        // Non-power-of-two: unchanged (still a bvmul).
        let mul_three = a.bv_mul(x, three).unwrap();
        let canon_three = canonicalize(&mut a, mul_three).unwrap().term;
        assert!(matches!(
            a.node(canon_three),
            TermNode::App { op: Op::BvMul, .. }
        ));

        // No constant operand: unchanged (still a bvmul).
        let mul_xy = a.bv_mul(x, y).unwrap();
        let canon_xy = canonicalize(&mut a, mul_xy).unwrap().term;
        assert!(matches!(
            a.node(canon_xy),
            TermNode::App { op: Op::BvMul, .. }
        ));

        // `* 1` still folds to `x` via bv.mul_one.v1, not a shift.
        let mul_one = a.bv_mul(x, one).unwrap();
        assert_eq!(canonicalize(&mut a, mul_one).unwrap().term, x);

        // `* 0` still folds to `0` via bv.mul_zero.v1.
        let mul_zero = a.bv_mul(x, zero).unwrap();
        assert_eq!(canonicalize(&mut a, mul_zero).unwrap().term, zero);
    }

    /// `bvudiv x 8` (width 8) strength-reduces to `bvlshr x 3`, and `bvurem x 8`
    /// to `bvand x 7`.
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn bv_udiv_urem_pow2_strength_reduce() {
        let mut a = TermArena::new();
        let x = a.bv_var("x", 8).unwrap();
        let eight = a.bv_const(8, 8).unwrap();

        let three = a.bv_const(8, 3).unwrap();
        let expected_div = a.bv_lshr(x, three).unwrap();
        let udiv = a.bv_udiv(x, eight).unwrap();
        assert_eq!(canonicalize(&mut a, udiv).unwrap().term, expected_div);

        let seven = a.bv_const(8, 7).unwrap();
        let expected_rem = a.bv_and(x, seven).unwrap();
        let urem = a.bv_urem(x, eight).unwrap();
        assert_eq!(canonicalize(&mut a, urem).unwrap().term, expected_rem);
    }

    /// Exhaustive denotation check over all 4-bit `x` (including high-bit-set
    /// values): `bvudiv x 4 ≡ bvlshr x 2` and `bvurem x 4 ≡ bvand x 3`.
    #[test]
    fn bv_udiv_urem_pow2_preserve_denotation() {
        let mut a = TermArena::new();
        let x_sym = a.declare("x", Sort::BitVec(4)).unwrap();
        let x = a.var(x_sym);
        let four = a.bv_const(4, 4).unwrap();

        let udiv = a.bv_udiv(x, four).unwrap();
        let canon_div = canonicalize(&mut a, udiv).unwrap().term;
        let two = a.bv_const(4, 2).unwrap();
        let expected_div = a.bv_lshr(x, two).unwrap();
        assert_eq!(canon_div, expected_div);

        let urem = a.bv_urem(x, four).unwrap();
        let canon_rem = canonicalize(&mut a, urem).unwrap().term;
        let three = a.bv_const(4, 3).unwrap();
        let expected_rem = a.bv_and(x, three).unwrap();
        assert_eq!(canon_rem, expected_rem);

        for xv in 0..16u128 {
            let mut asg = Assignment::new();
            asg.set(
                x_sym,
                Value::Bv {
                    width: 4,
                    value: xv,
                },
            );
            assert_eq!(
                eval(&a, udiv, &asg).unwrap(),
                eval(&a, canon_div, &asg).unwrap(),
                "bvudiv-by-power-of-two changed denotation at x = {xv}",
            );
            assert_eq!(
                eval(&a, urem, &asg).unwrap(),
                eval(&a, canon_rem, &asg).unwrap(),
                "bvurem-by-power-of-two changed denotation at x = {xv}",
            );
        }
    }

    /// Soundness guards: only the UNSIGNED ops with a power-of-two **divisor**
    /// reduce. A non-power-of-two divisor, a power-of-two **dividend** (variable
    /// divisor), and the signed div/rem family are all left unchanged.
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn bv_udiv_urem_pow2_negatives() {
        let mut a = TermArena::new();
        let x = a.bv_var("x", 8).unwrap();
        let three = a.bv_const(8, 3).unwrap();
        let eight = a.bv_const(8, 8).unwrap();
        let four = a.bv_const(8, 4).unwrap();

        // Non-power-of-two divisor: unchanged.
        let udiv_three = a.bv_udiv(x, three).unwrap();
        let canon = canonicalize(&mut a, udiv_three).unwrap().term;
        assert!(matches!(
            a.node(canon),
            TermNode::App { op: Op::BvUdiv, .. }
        ));

        // Power-of-two DIVIDEND, variable divisor: not reduced (only args[1] fires).
        let udiv_const_dividend = a.bv_udiv(eight, x).unwrap();
        let canon = canonicalize(&mut a, udiv_const_dividend).unwrap().term;
        assert!(matches!(
            a.node(canon),
            TermNode::App { op: Op::BvUdiv, .. }
        ));
        let urem_const_first = a.bv_urem(eight, x).unwrap();
        let canon = canonicalize(&mut a, urem_const_first).unwrap().term;
        assert!(matches!(
            a.node(canon),
            TermNode::App { op: Op::BvUrem, .. }
        ));

        // Signed div/rem by a power of two: NOT reduced (unsound shift), stays signed.
        let sdiv = a.bv_sdiv(x, four).unwrap();
        let canon = canonicalize(&mut a, sdiv).unwrap().term;
        assert!(matches!(
            a.node(canon),
            TermNode::App { op: Op::BvSdiv, .. }
        ));
        let srem = a.bv_srem(x, four).unwrap();
        let canon = canonicalize(&mut a, srem).unwrap().term;
        assert!(matches!(
            a.node(canon),
            TermNode::App { op: Op::BvSrem, .. }
        ));
    }

    #[test]
    fn nested_extracts_compose_and_cancel_whole_slices() {
        let mut arena = TermArena::new();
        let x = arena.bv_var("nested_x", 8).unwrap();
        let inner = arena.extract(6, 1, x).unwrap();
        let outer = arena.extract(3, 1, inner).unwrap();
        let expected = arena.extract(4, 2, x).unwrap();
        let outcome = canonicalize(&mut arena, outer).unwrap();
        assert_eq!(outcome.term, expected);
        assert!(
            outcome
                .report
                .applications()
                .iter()
                .any(|application| { application.rule_id.as_str() == BV_EXTRACT_NESTED })
        );

        let whole_inner = arena.extract(5, 2, x).unwrap();
        let whole_outer = arena.extract(3, 0, whole_inner).unwrap();
        let expected_whole = arena.extract(5, 2, x).unwrap();
        assert_eq!(
            canonicalize(&mut arena, whole_outer).unwrap().term,
            expected_whole
        );
    }

    #[test]
    fn nested_extracts_preserve_denotation_exhaustively() {
        let mut arena = TermArena::new();
        let x_sym = arena
            .declare("nested_exhaustive_x", Sort::BitVec(4))
            .unwrap();
        let x = arena.var(x_sym);
        let mut cases = Vec::new();

        for inner_hi in 0..4 {
            for inner_lo in 0..=inner_hi {
                let inner = arena.extract(inner_hi, inner_lo, x).unwrap();
                let inner_width = inner_hi - inner_lo + 1;
                for outer_hi in 0..inner_width {
                    for outer_lo in 0..=outer_hi {
                        let original = arena.extract(outer_hi, outer_lo, inner).unwrap();
                        let rewritten = canonicalize(&mut arena, original).unwrap().term;
                        cases.push((original, rewritten));
                    }
                }
            }
        }

        for value in 0..16u128 {
            let mut assignment = Assignment::new();
            assignment.set(x_sym, Value::Bv { width: 4, value });
            for &(original, rewritten) in &cases {
                assert_eq!(
                    eval(&arena, original, &assignment).unwrap(),
                    eval(&arena, rewritten, &assignment).unwrap(),
                    "nested extract changed denotation at x={value}"
                );
            }
        }
    }

    /// `extract` whose range lies entirely in the low part `b` of `(concat a b)`
    /// rewrites to `extract` of `b` directly; entirely in the high part `a`
    /// rewrites to `extract` of `a` with both indices shifted down by `width(b)`;
    /// a straddling range becomes a concat of the affected slices.
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn extract_of_concat_slice_selection() {
        let mut a = TermArena::new();
        let hi_term = a.bv_var("a", 4).unwrap();
        let lo_term = a.bv_var("b", 4).unwrap();
        // concat(a, b): a is the high 4 bits (4..8), b is the low 4 bits (0..4).
        let concat = a.concat(hi_term, lo_term).unwrap();

        // Low part: extract(2, 0, concat) -> extract(2, 0, b).
        let low = a.extract(2, 0, concat).unwrap();
        let expected_low = a.extract(2, 0, lo_term).unwrap();
        assert_eq!(canonicalize(&mut a, low).unwrap().term, expected_low);

        // High part: extract(6, 4, concat) -> extract(2, 0, a).
        let high = a.extract(6, 4, concat).unwrap();
        let expected_high = a.extract(2, 0, hi_term).unwrap();
        assert_eq!(canonicalize(&mut a, high).unwrap().term, expected_high);

        // Straddle: extract(5, 2, concat) crosses bit 4 and joins a[1:0], b[3:2].
        let straddle = a.extract(5, 2, concat).unwrap();
        let high_slice = a.extract(1, 0, hi_term).unwrap();
        let low_slice = a.extract(3, 2, lo_term).unwrap();
        let expected_straddle = a.concat(high_slice, low_slice).unwrap();
        assert_eq!(
            canonicalize(&mut a, straddle).unwrap().term,
            expected_straddle
        );

        // Exact whole-side selections avoid rebuilding redundant extracts.
        let whole_low = a.extract(3, 0, concat).unwrap();
        let whole_high = a.extract(7, 4, concat).unwrap();
        assert_eq!(canonicalize(&mut a, whole_low).unwrap().term, lo_term);
        assert_eq!(canonicalize(&mut a, whole_high).unwrap().term, hi_term);
    }

    #[test]
    fn slice_rewrites_obey_local_fresh_node_bounds() {
        let mut concat_arena = TermArena::new();
        let high = concat_arena.bv_var("growth_high", 4).unwrap();
        let low = concat_arena.bv_var("growth_low", 4).unwrap();
        let joined = concat_arena.concat(high, low).unwrap();
        let straddling = concat_arena.extract(5, 2, joined).unwrap();
        let before = concat_arena.len();
        canonicalize(&mut concat_arena, straddling).unwrap();
        assert!(concat_arena.len() - before <= 3);

        let mut extension_arena = TermArena::new();
        let x = extension_arena.bv_var("growth_x", 4).unwrap();
        let zext = extension_arena.zero_ext(4, x).unwrap();
        let zext_straddling = extension_arena.extract(5, 2, zext).unwrap();
        let before = extension_arena.len();
        canonicalize(&mut extension_arena, zext_straddling).unwrap();
        assert!(extension_arena.len() - before <= 2);

        let sext = extension_arena.sign_ext(4, x).unwrap();
        let sext_high = extension_arena.extract(6, 5, sext).unwrap();
        let before = extension_arena.len();
        canonicalize(&mut extension_arena, sext_high).unwrap();
        assert!(extension_arena.len() - before <= 2);
    }

    /// Exhaustive denotation check: for width-3 `a` and `b` (concat width 6),
    /// `extract(hi, lo, concat(a, b))` equals its rewritten form over ALL 64
    /// assignments of `(a, b)` and every valid inclusive slice.
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn extract_of_concat_preserves_denotation() {
        let mut a = TermArena::new();
        let a_sym = a.declare("a", Sort::BitVec(3)).unwrap();
        let b_sym = a.declare("b", Sort::BitVec(3)).unwrap();
        let a_term = a.var(a_sym);
        let b_term = a.var(b_sym);
        let concat = a.concat(a_term, b_term).unwrap();

        let mut cases = Vec::new();
        for hi in 0..6 {
            for lo in 0..=hi {
                let original = a.extract(hi, lo, concat).unwrap();
                let rewritten = canonicalize(&mut a, original).unwrap().term;
                cases.push((original, rewritten));
            }
        }

        for av in 0..8u128 {
            for bv in 0..8u128 {
                let mut asg = Assignment::new();
                asg.set(
                    a_sym,
                    Value::Bv {
                        width: 3,
                        value: av,
                    },
                );
                asg.set(
                    b_sym,
                    Value::Bv {
                        width: 3,
                        value: bv,
                    },
                );
                for &(original, rewritten) in &cases {
                    assert_eq!(
                        eval(&a, original, &asg).unwrap(),
                        eval(&a, rewritten, &asg).unwrap(),
                        "extract-of-concat changed denotation at a={av}, b={bv}",
                    );
                }
            }
        }
    }

    /// Extension slices are reduced in the original-low, added-high, and
    /// boundary-straddling regions.
    #[test]
    #[allow(clippy::many_single_char_names, clippy::similar_names)]
    fn extract_within_extend_original_bits() {
        let mut a = TermArena::new();
        let x = a.bv_var("x", 4).unwrap();
        let zext = a.zero_ext(4, x).unwrap();
        let sext = a.sign_ext(4, x).unwrap();

        // hi = 2 < width(x) = 4: drop the zero_extend.
        let from_zext = a.extract(2, 0, zext).unwrap();
        let expected = a.extract(2, 0, x).unwrap();
        assert_eq!(canonicalize(&mut a, from_zext).unwrap().term, expected);

        // Same for sign_extend (low bits are identical to x's).
        let from_sext = a.extract(2, 0, sext).unwrap();
        assert_eq!(canonicalize(&mut a, from_sext).unwrap().term, expected);

        let zext_high = a.extract(6, 5, zext).unwrap();
        let zero2 = a.bv_const(2, 0).unwrap();
        assert_eq!(canonicalize(&mut a, zext_high).unwrap().term, zero2);

        let sext_high = a.extract(6, 5, sext).unwrap();
        let sign = a.extract(3, 3, x).unwrap();
        let repeated_sign = a.sign_ext(1, sign).unwrap();
        assert_eq!(canonicalize(&mut a, sext_high).unwrap().term, repeated_sign);

        let zext_straddle = a.extract(5, 2, zext).unwrap();
        let x_high = a.extract(3, 2, x).unwrap();
        let expected_zext_straddle = a.zero_ext(2, x_high).unwrap();
        assert_eq!(
            canonicalize(&mut a, zext_straddle).unwrap().term,
            expected_zext_straddle
        );

        let sext_straddle = a.extract(5, 2, sext).unwrap();
        let expected_sext_straddle = a.sign_ext(2, x_high).unwrap();
        assert_eq!(
            canonicalize(&mut a, sext_straddle).unwrap().term,
            expected_sext_straddle
        );
    }

    /// Exhaustive denotation check over every valid slice of small zero/sign
    /// extensions.
    #[test]
    #[allow(clippy::many_single_char_names, clippy::similar_names)]
    fn extract_within_extend_preserves_denotation() {
        let mut a = TermArena::new();
        let x_sym = a.declare("x", Sort::BitVec(3)).unwrap();
        let x = a.var(x_sym);
        let zext = a.zero_ext(3, x).unwrap();
        let sext = a.sign_ext(3, x).unwrap();
        let mut cases = Vec::new();
        for extended in [zext, sext] {
            for hi in 0..6 {
                for lo in 0..=hi {
                    let original = a.extract(hi, lo, extended).unwrap();
                    let rewritten = canonicalize(&mut a, original).unwrap().term;
                    cases.push((original, rewritten));
                }
            }
        }

        for xv in 0..8u128 {
            let mut asg = Assignment::new();
            asg.set(
                x_sym,
                Value::Bv {
                    width: 3,
                    value: xv,
                },
            );
            for &(original, rewritten) in &cases {
                assert_eq!(
                    eval(&a, original, &asg).unwrap(),
                    eval(&a, rewritten, &asg).unwrap(),
                    "extract-of-extend changed denotation at x={xv}",
                );
            }
        }
    }

    #[test]
    fn slice_rewrites_preserve_denotation_on_seeded_wide_cases() {
        let mut seed = 0x5a17_c0e5_10ce_f00du64;
        for _ in 0..96 {
            let mut arena = TermArena::new();
            let high_width = 1 + u32::try_from(next_random(&mut seed) % 12).unwrap();
            let low_width = 1 + u32::try_from(next_random(&mut seed) % 12).unwrap();
            let high_sym = arena
                .declare("random_high", Sort::BitVec(high_width))
                .unwrap();
            let low_sym = arena
                .declare("random_low", Sort::BitVec(low_width))
                .unwrap();
            let high_term = arena.var(high_sym);
            let low_term = arena.var(low_sym);
            let joined = arena.concat(high_term, low_term).unwrap();
            let joined_width = high_width + low_width;
            let hi = u32::try_from(next_random(&mut seed) % u64::from(joined_width)).unwrap();
            let lo = u32::try_from(next_random(&mut seed) % u64::from(hi + 1)).unwrap();
            let concat_original = arena.extract(hi, lo, joined).unwrap();
            let concat_rewritten = canonicalize(&mut arena, concat_original).unwrap().term;

            let base_width = 2 + u32::try_from(next_random(&mut seed) % 11).unwrap();
            let base_sym = arena
                .declare("random_base", Sort::BitVec(base_width))
                .unwrap();
            let base = arena.var(base_sym);
            let inner_lo = u32::try_from(next_random(&mut seed) % u64::from(base_width)).unwrap();
            let inner_span = base_width - inner_lo;
            let inner_hi =
                inner_lo + u32::try_from(next_random(&mut seed) % u64::from(inner_span)).unwrap();
            let inner = arena.extract(inner_hi, inner_lo, base).unwrap();
            let inner_width = inner_hi - inner_lo + 1;
            let outer_hi = u32::try_from(next_random(&mut seed) % u64::from(inner_width)).unwrap();
            let outer_lo = u32::try_from(next_random(&mut seed) % u64::from(outer_hi + 1)).unwrap();
            let nested_original = arena.extract(outer_hi, outer_lo, inner).unwrap();
            let nested_rewritten = canonicalize(&mut arena, nested_original).unwrap().term;

            let by = 1 + u32::try_from(next_random(&mut seed) % 12).unwrap();
            let extended = if next_random(&mut seed) & 1 == 0 {
                arena.zero_ext(by, base).unwrap()
            } else {
                arena.sign_ext(by, base).unwrap()
            };
            let extended_width = base_width + by;
            let ext_hi = u32::try_from(next_random(&mut seed) % u64::from(extended_width)).unwrap();
            let ext_lo = u32::try_from(next_random(&mut seed) % u64::from(ext_hi + 1)).unwrap();
            let extend_original = arena.extract(ext_hi, ext_lo, extended).unwrap();
            let extend_rewritten = canonicalize(&mut arena, extend_original).unwrap().term;

            let mut assignment = Assignment::new();
            assignment.set(
                high_sym,
                Value::Bv {
                    width: high_width,
                    value: u128::from(next_random(&mut seed)) & mask(high_width),
                },
            );
            assignment.set(
                low_sym,
                Value::Bv {
                    width: low_width,
                    value: u128::from(next_random(&mut seed)) & mask(low_width),
                },
            );
            assignment.set(
                base_sym,
                Value::Bv {
                    width: base_width,
                    value: u128::from(next_random(&mut seed)) & mask(base_width),
                },
            );

            for (original, rewritten) in [
                (concat_original, concat_rewritten),
                (nested_original, nested_rewritten),
                (extend_original, extend_rewritten),
            ] {
                assert_eq!(
                    eval(&arena, original, &assignment).unwrap(),
                    eval(&arena, rewritten, &assignment).unwrap()
                );
            }
        }
    }

    fn next_random(state: &mut u64) -> u64 {
        *state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        *state
    }

    /// Narrow slices are pushed through wide pointwise operators so downstream
    /// bit-blasting never constructs gates for bits the consumer discarded.
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn extract_distributes_through_bitwise_ops_and_ite() {
        let mut a = TermArena::new();
        let x = a.bv_var("x", 8).unwrap();
        let y = a.bv_var("y", 8).unwrap();
        let p = a.bool_var("p").unwrap();

        let bitwise_cases: [fn(&mut TermArena, TermId, TermId) -> TermId; 6] = [
            |a, l, r| a.bv_and(l, r).unwrap(),
            |a, l, r| a.bv_or(l, r).unwrap(),
            |a, l, r| a.bv_xor(l, r).unwrap(),
            |a, l, r| a.bv_nand(l, r).unwrap(),
            |a, l, r| a.bv_nor(l, r).unwrap(),
            |a, l, r| a.bv_xnor(l, r).unwrap(),
        ];
        for build in bitwise_cases {
            let wide = build(&mut a, x, y);
            let narrow = a.extract(2, 1, wide).unwrap();
            let canonical = canonicalize(&mut a, narrow).unwrap();
            assert!(
                canonical
                    .report
                    .applications()
                    .iter()
                    .any(|application| application.rule_id.as_str() == BV_EXTRACT_BITWISE)
            );
            assert_eq!(a.sort_of(canonical.term), Sort::BitVec(2));
            assert!(
                matches!(a.node(canonical.term), TermNode::App { op, .. } if is_extract_distributive_bitwise(*op))
            );
        }

        let wide_not = a.bv_not(x).unwrap();
        let narrow_not = a.extract(2, 1, wide_not).unwrap();
        let canonical_not = canonicalize(&mut a, narrow_not).unwrap().term;
        assert!(matches!(
            a.node(canonical_not),
            TermNode::App { op: Op::BvNot, .. }
        ));

        let wide_ite = a.ite(p, x, y).unwrap();
        let narrow_ite = a.extract(2, 1, wide_ite).unwrap();
        let canonical_ite = canonicalize(&mut a, narrow_ite).unwrap();
        assert!(
            canonical_ite
                .report
                .applications()
                .iter()
                .any(|application| application.rule_id.as_str() == BV_EXTRACT_ITE)
        );
        assert!(matches!(
            a.node(canonical_ite.term),
            TermNode::App { op: Op::Ite, .. }
        ));
    }

    /// Exhaustive small-width route for every new distribution rule.
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn extract_distribution_preserves_denotation_exhaustively() {
        let mut a = TermArena::new();
        let x_sym = a.declare("x", Sort::BitVec(4)).unwrap();
        let y_sym = a.declare("y", Sort::BitVec(4)).unwrap();
        let p_sym = a.declare("p", Sort::Bool).unwrap();
        let x = a.var(x_sym);
        let y = a.var(y_sym);
        let p = a.var(p_sym);

        let bitwise_cases: [fn(&mut TermArena, TermId, TermId) -> TermId; 6] = [
            |a, l, r| a.bv_and(l, r).unwrap(),
            |a, l, r| a.bv_or(l, r).unwrap(),
            |a, l, r| a.bv_xor(l, r).unwrap(),
            |a, l, r| a.bv_nand(l, r).unwrap(),
            |a, l, r| a.bv_nor(l, r).unwrap(),
            |a, l, r| a.bv_xnor(l, r).unwrap(),
        ];
        let mut original = Vec::new();
        for build in bitwise_cases {
            let wide = build(&mut a, x, y);
            original.push(a.extract(2, 1, wide).unwrap());
        }
        let wide_not = a.bv_not(x).unwrap();
        original.push(a.extract(2, 1, wide_not).unwrap());
        let wide_ite = a.ite(p, x, y).unwrap();
        original.push(a.extract(2, 1, wide_ite).unwrap());
        let canonical = original
            .iter()
            .map(|&term| canonicalize(&mut a, term).unwrap().term)
            .collect::<Vec<_>>();

        for xv in 0..16u128 {
            for yv in 0..16u128 {
                for pv in [false, true] {
                    let mut assignment = Assignment::new();
                    assignment.set(
                        x_sym,
                        Value::Bv {
                            width: 4,
                            value: xv,
                        },
                    );
                    assignment.set(
                        y_sym,
                        Value::Bv {
                            width: 4,
                            value: yv,
                        },
                    );
                    assignment.set(p_sym, Value::Bool(pv));
                    for (&before, &after) in original.iter().zip(&canonical) {
                        assert_eq!(
                            eval(&a, before, &assignment).unwrap(),
                            eval(&a, after, &assignment).unwrap(),
                            "extract distribution changed denotation at x={xv}, y={yv}, p={pv}",
                        );
                    }
                }
            }
        }
    }

    /// `concat` of two adjacent extracts (`lo1 == hi2 + 1`) of the same term
    /// reassembles into one `extract` and local replacement reprocessing removes
    /// that extract when it covers the whole term; a gap, or different inner
    /// terms, is left unchanged.
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn concat_of_adjacent_extracts_reassembled() {
        let mut a = TermArena::new();
        let x = a.bv_var("x", 6).unwrap();
        let y = a.bv_var("y", 6).unwrap();

        // Adjacent: extract(5,3,x) over extract(2,0,x), lo1=3 == hi2+1=3.
        let high = a.extract(5, 3, x).unwrap();
        let low = a.extract(2, 0, x).unwrap();
        let concat = a.concat(high, low).unwrap();
        assert_eq!(canonicalize(&mut a, concat).unwrap().term, x);

        // Gap: extract(5,4,x) over extract(2,0,x), lo1=4 != hi2+1=3. NOT rewritten.
        let high_gap = a.extract(5, 4, x).unwrap();
        let concat_gap = a.concat(high_gap, low).unwrap();
        let canon_gap = canonicalize(&mut a, concat_gap).unwrap().term;
        assert!(matches!(
            a.node(canon_gap),
            TermNode::App { op: Op::Concat, .. }
        ));

        // Different inner terms: extract(5,3,x) over extract(2,0,y). NOT rewritten.
        let low_other = a.extract(2, 0, y).unwrap();
        let concat_other = a.concat(high, low_other).unwrap();
        let canon_other = canonicalize(&mut a, concat_other).unwrap().term;
        assert!(matches!(
            a.node(canon_other),
            TermNode::App { op: Op::Concat, .. }
        ));
    }

    #[test]
    fn local_rewrite_fuel_returns_an_exact_partial_result_and_reports_exhaustion() {
        let mut arena = TermArena::new();
        let x_sym = arena.declare("fuel_x", Sort::BitVec(6)).unwrap();
        let x = arena.var(x_sym);
        let high = arena.extract(5, 3, x).unwrap();
        let low = arena.extract(2, 0, x).unwrap();
        let original = arena.concat(high, low).unwrap();
        let canonicalizer = Canonicalizer::default();
        let enabled = canonicalizer.enabled_rule_set();
        let mut memo = HashMap::new();
        let mut report = RewriteReport::default();
        let manifest = default_manifest();
        let mut check = PreconditionCheck::new(&manifest, PreconditionPolicy::Denotational, &arena);

        let partial = canonicalize_root_bounded(
            &mut arena,
            original,
            &enabled,
            &mut check,
            &mut memo,
            &mut report,
            1,
        )
        .unwrap();
        let expected_partial = arena.extract(5, 0, x).unwrap();
        assert_eq!(partial, expected_partial);
        assert_eq!(report.applications().len(), 1);
        assert_eq!(report.applications()[0].rule_id.as_str(), BV_CONCAT_EXTRACT);
        assert_eq!(report.local_fuel_exhaustions(), 1);

        for value in 0..64u128 {
            let mut assignment = Assignment::new();
            assignment.set(x_sym, Value::Bv { width: 6, value });
            assert_eq!(
                eval(&arena, original, &assignment).unwrap(),
                eval(&arena, partial, &assignment).unwrap()
            );
        }
    }

    /// Exhaustive denotation check: over all 64 values of a 6-bit `x`,
    /// `concat(extract(5,3,x), extract(2,0,x))` equals its reassembled form
    /// `extract(5,0,x)`, which local replacement reprocessing reduces to `x`.
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn concat_of_adjacent_extracts_preserves_denotation() {
        let mut a = TermArena::new();
        let x_sym = a.declare("x", Sort::BitVec(6)).unwrap();
        let x = a.var(x_sym);
        let high = a.extract(5, 3, x).unwrap();
        let low = a.extract(2, 0, x).unwrap();
        let concat = a.concat(high, low).unwrap();
        let canon = canonicalize(&mut a, concat).unwrap().term;
        assert_eq!(canon, x);

        for xv in 0..64u128 {
            let mut asg = Assignment::new();
            asg.set(
                x_sym,
                Value::Bv {
                    width: 6,
                    value: xv,
                },
            );
            assert_eq!(
                eval(&a, concat, &asg).unwrap(),
                eval(&a, canon, &asg).unwrap(),
                "concat-of-adjacent-extracts changed denotation at x={xv}",
            );
        }
    }
}

/// Negative controls for the precondition guard.
///
/// Every test here must FAIL if the guard is removed, and each one shows the
/// failure rather than asserting it: the unguarded outcome is computed
/// side-by-side with the guarded one, so the test states what the code would
/// have done instead of trusting that it would have done something bad.
#[cfg(test)]
mod precondition_control_tests {
    use axeyum_ir::{Assignment, Op, Sort, TermArena, Value, eval};

    use super::{
        BV_ADD_ZERO, CONTROL_WRONG_REWRITE, Canonicalizer, PreconditionPolicy,
        PreconditionViolation, RewriteError, default_manifest, default_rules,
    };
    use crate::{
        ManifestError, PreconditionGuard, RewriteManifest, RewriteRule, RewriteRuleId,
        RewriteTestRoute,
    };

    /// Builds the default manifest with the deliberately wrong control rule
    /// appended. Nothing in production can produce this manifest.
    fn manifest_with_wrong_rule() -> RewriteManifest {
        let mut rules = default_rules();
        rules.push(RewriteRule {
            id: RewriteRuleId::new(CONTROL_WRONG_REWRITE).unwrap(),
            name: "NEGATIVE CONTROL: bvadd(x, 0) -> bvnot(x)".to_owned(),
            precondition: "`bvadd` with a zero right operand".to_owned(),
            // The guard ADMITS `BvAdd`, so the structural tier has no
            // objection. That is the point: this control isolates the semantic
            // tier by giving the structural tier nothing to catch.
            guard: PreconditionGuard::RootOperators(vec![Op::BvAdd]),
            preservation: super::Preservation::Denotation,
            projection: super::ModelProjection::Identity,
            tests: vec![RewriteTestRoute::ExhaustiveSmallWidth],
            enabled_by_default: true,
        });
        RewriteManifest::new(rules).unwrap()
    }

    /// The headline control: a rewrite that changes denotation is REFUSED on
    /// the real commit path, and the same rewrite sails through when the
    /// semantic tier is switched off.
    ///
    /// The `Structural` half is not decoration — it is the "fails without it"
    /// demonstration. It computes and prints the wrong term the canonicalizer
    /// produces without the denotation guard, which is a term every downstream
    /// stage would certify: `bvnot(x)` is a perfectly well-formed bit-vector.
    #[test]
    fn denotation_changing_rewrite_is_refused_and_would_otherwise_ship() {
        let manifest = manifest_with_wrong_rule();

        // --- Without the guard (Structural policy): the wrong term ships. ---
        let mut arena = TermArena::new();
        let x_sym = arena.declare("control_x", Sort::BitVec(4)).unwrap();
        let x = arena.var(x_sym);
        let zero = arena.bv_const(4, 0).unwrap();
        let sum = arena.bv_add(x, zero).unwrap();
        let unguarded = Canonicalizer::with_precondition_policy(
            manifest.clone(),
            PreconditionPolicy::Structural,
        )
        .canonicalize(&mut arena, sum)
        .expect("structural tier has no objection to this rewrite");

        // Show the failure instead of asserting it: the unguarded result really
        // does denote something else. `bvadd(x, 0) = x`, but we got `bvnot(x)`.
        let mut disagreements = 0;
        for value in 0..16u128 {
            let mut assignment = Assignment::new();
            assignment.set(x_sym, Value::Bv { width: 4, value });
            let original = eval(&arena, sum, &assignment).unwrap();
            let rewritten = eval(&arena, unguarded.term, &assignment).unwrap();
            if original != rewritten {
                disagreements += 1;
            }
        }
        assert_eq!(
            disagreements, 16,
            "the control rewrite must be wrong on EVERY input, or it is not a \
             control — a rewrite that happens to agree on the sampled points \
             would let a broken guard pass"
        );

        // --- With the guard (default policy): refused. ---
        let guarded = Canonicalizer::new(manifest).canonicalize(&mut arena, sum);
        let Err(RewriteError::PreconditionViolated(failure)) = guarded else {
            panic!("denotation guard did not refuse the wrong rewrite: {guarded:?}");
        };
        assert_eq!(failure.rule.as_str(), CONTROL_WRONG_REWRITE);
        assert!(
            matches!(
                failure.violation,
                PreconditionViolation::DenotationChanged { .. }
            ),
            "expected a denotation violation, got {:?}",
            failure.violation
        );
    }

    /// A rule that fires on an operator outside its declared scope is refused
    /// by the structural tier, in every build.
    ///
    /// This control mislabels a REAL rule rather than inventing one: it narrows
    /// `bv.add_zero.v1`'s scope to `bvsub`, then feeds it a `bvadd` it genuinely
    /// rewrites. Without the scope check the rewrite is committed and the
    /// manifest's claim about where the rule applies is simply untrue.
    #[test]
    fn rule_firing_outside_its_declared_operator_scope_is_refused() {
        let mut rules = default_rules();
        let target = rules
            .iter_mut()
            .find(|rule| rule.id.as_str() == BV_ADD_ZERO)
            .expect("bv.add_zero.v1 is in the default manifest");
        target.guard = PreconditionGuard::RootOperators(vec![Op::BvSub]);
        let manifest = RewriteManifest::new(rules).unwrap();

        let mut arena = TermArena::new();
        let x = arena.bv_var("scope_x", 4).unwrap();
        let zero = arena.bv_const(4, 0).unwrap();
        let sum = arena.bv_add(x, zero).unwrap();

        // The unmodified manifest rewrites this happily — so the input really
        // does reach the rule, and the control is not vacuous.
        let baseline = Canonicalizer::new(default_manifest())
            .canonicalize(&mut arena, sum)
            .unwrap();
        assert_eq!(
            baseline.term, x,
            "control input must actually trigger the rule"
        );

        let result = Canonicalizer::new(manifest).canonicalize(&mut arena, sum);
        let Err(RewriteError::PreconditionViolated(failure)) = result else {
            panic!("scope guard did not refuse the out-of-scope rewrite: {result:?}");
        };
        assert_eq!(failure.rule.as_str(), BV_ADD_ZERO);
        assert_eq!(
            failure.violation,
            PreconditionViolation::OperatorOutOfScope { op: Op::BvAdd }
        );
    }

    /// The scope guard is checked in EVERY build, not only where the semantic
    /// tier runs. Lowering the policy must not lower this.
    #[test]
    fn structural_policy_still_enforces_operator_scope() {
        let mut rules = default_rules();
        let target = rules
            .iter_mut()
            .find(|rule| rule.id.as_str() == BV_ADD_ZERO)
            .unwrap();
        target.guard = PreconditionGuard::RootOperators(vec![Op::BvSub]);
        let manifest = RewriteManifest::new(rules).unwrap();

        let mut arena = TermArena::new();
        let x = arena.bv_var("structural_x", 4).unwrap();
        let zero = arena.bv_const(4, 0).unwrap();
        let sum = arena.bv_add(x, zero).unwrap();

        let result =
            Canonicalizer::with_precondition_policy(manifest, PreconditionPolicy::Structural)
                .canonicalize(&mut arena, sum);
        let Err(RewriteError::PreconditionViolated(failure)) = result else {
            panic!("structural policy failed to enforce operator scope: {result:?}");
        };
        assert!(matches!(
            failure.violation,
            PreconditionViolation::OperatorOutOfScope { .. }
        ));
    }

    /// A rule that admits no operator could never legally fire, so the manifest
    /// refuses to be built.
    #[test]
    fn manifest_rejects_an_empty_operator_scope() {
        let mut rules = default_rules();
        rules[0].guard = PreconditionGuard::RootOperators(Vec::new());

        assert!(matches!(
            RewriteManifest::new(rules),
            Err(ManifestError::EmptyGuard(_))
        ));
    }

    /// The `AnyOperator` escape hatch is pinned to the two rules that have a
    /// documented reason for it.
    ///
    /// `AnyOperator` means "no structural protection at all", so it must not
    /// spread quietly. If a third rule needs it, this test fails and the author
    /// has to say why in the same commit.
    #[test]
    fn only_the_two_generic_constant_folds_waive_operator_scope() {
        let unconstrained = default_manifest()
            .rules()
            .iter()
            .filter(|rule| rule.guard == PreconditionGuard::AnyOperator)
            .map(|rule| rule.id.as_str().to_owned())
            .collect::<Vec<_>>();

        assert_eq!(
            unconstrained,
            vec![
                "bool.const_fold.v1".to_owned(),
                "bv.const_fold.v1".to_owned()
            ],
            "a rule waived its operator scope; justify it or give it one"
        );
    }

    /// Guards that decline to check are the defect they exist to prevent, so
    /// the coverage the semantic tier ACHIEVES is measured, not assumed.
    ///
    /// This is the test that would catch the guard going inert — the failure
    /// mode where every gate passes because nothing ran.
    #[test]
    fn denotation_guard_actually_covers_the_applications_it_reports() {
        let mut arena = TermArena::new();
        let x = arena.bv_var("cov_x", 8).unwrap();
        let y = arena.bv_var("cov_y", 8).unwrap();
        let p = arena.bool_var("cov_p").unwrap();
        let zero = arena.bv_const(8, 0).unwrap();
        let ones = arena.bv_const(8, 255).unwrap();
        let one = arena.bv_const(8, 1).unwrap();

        let sum = arena.bv_add(x, y).unwrap();
        let nx = arena.bv_not(x).unwrap();
        let roots = vec![
            arena.bv_add(x, zero).unwrap(),
            arena.bv_mul(y, one).unwrap(),
            arena.bv_and(x, ones).unwrap(),
            arena.bv_xor(x, x).unwrap(),
            arena.bv_or(y, zero).unwrap(),
            arena.bv_sub(x, x).unwrap(),
            arena.eq(sum, sum).unwrap(),
            arena.ite(p, x, x).unwrap(),
            arena.bv_not(nx).unwrap(),
            arena.extract(7, 0, x).unwrap(),
        ];

        let outcome = Canonicalizer::new(default_manifest())
            .canonicalize_terms(&mut arena, &roots)
            .unwrap();
        let audit = outcome.report.precondition_audit();

        assert!(
            audit.applications() >= 10,
            "control must exercise many applications, got {}",
            audit.applications()
        );
        assert_eq!(
            audit.applications(),
            audit.scope_checked() + audit.scope_unconstrained(),
            "every application must be accounted for by the structural tier"
        );
        assert_eq!(
            audit.denotation_unavailable(),
            0,
            "every application in this pure Bool/BV control is samplable, so a \
             nonzero coverage hole means the guard silently stopped checking"
        );
        assert_eq!(
            audit.denotation_checked(),
            audit.applications(),
            "the semantic tier must have covered every application"
        );
    }

    /// The audit reports a coverage HOLE rather than a pass when the evaluator
    /// cannot reach a term. An unsampled sort must not read as "checked".
    #[test]
    fn unsamplable_sorts_are_reported_as_holes_not_as_passes() {
        let mut arena = TermArena::new();
        let array = arena.array_var("hole_arr", 4, 8).unwrap();
        let index = arena.bv_var("hole_i", 4).unwrap();
        let value = arena.bv_var("hole_v", 8).unwrap();
        let stored = arena.store(array, index, value).unwrap();
        let read = arena.select(stored, index).unwrap();

        let outcome = Canonicalizer::new(default_manifest())
            .canonicalize(&mut arena, read)
            .unwrap();
        let audit = outcome.report.precondition_audit();

        assert_eq!(audit.applications(), 1, "select-over-store must fire");
        assert_eq!(audit.scope_checked(), 1);
        assert_eq!(
            (audit.denotation_checked(), audit.denotation_unavailable()),
            (0, 1),
            "an array-sorted term has no sampled assignment, and that must be \
             reported as unchecked rather than counted as a pass"
        );
    }

    /// Every default rule has a guard. `default_guard` panics on a rule it does
    /// not know, so building the manifest at all proves the table is complete.
    #[test]
    fn every_default_rule_declares_a_guard() {
        let manifest = default_manifest();
        assert_eq!(manifest.len(), 59);
        assert_eq!(manifest.enabled_guards().len(), 59);
    }
}
