//! E-matching quantifier instantiation on the e-graph keystone (Track 2, P2.6).
//!
//! [`instantiate_forall_via_egraph`] is the keystone-driven path for instantiating
//! a universal `∀x. body`: it builds an [`EGraph`] over the ground terms, selects a
//! trigger — a function-application subterm mentioning the bound variable, which
//! may be **nested** (`f(g(x))`) or **multi-argument with ground parts**
//! (`g(x, a)`) — e-matches it against the e-graph **modulo congruence**
//! ([`EGraph::ematch`]), and for each match substitutes the bound variable with a
//! representative of the matched argument class, producing the ground instances to
//! add and re-check. The solver loop evaluates equality-clause instances lazily:
//! already-true clauses are suppressed, while all-false and unit-like clauses are
//! checked before unresolved traffic. Unit-like equality clauses may detach one
//! literal only with source-bound or bounded-recursive checked provenance; the
//! public instantiation API remains the complete match set. Within one solve,
//! triggers compile/intern once and a shared bridge grows only with asserted source
//! instances; all unique patterns use one batched e-graph index per round
//! (ADR-0111). A revision-checked persistent index and root-symbol candidate
//! queues extend add-only rounds from the new node suffix and rematch only
//! affected patterns (ADR-0112). Merge rounds consume the e-graph union journal,
//! follow inverted parent paths, and root-canonicalize cached substitutions so
//! only reachable trigger roots need rematching (ADR-0113). Shared exact path
//! tries, class/ground filters, and retained top-application delta queues reduce
//! merge work without changing complete source instances (ADR-0114/0115/0116).
//!
//! Matching on the e-graph is congruence-aware for free: if the ground terms force
//! `a = b`, then `f(a)` and `f(b)` are one class and the trigger fires once, so the
//! instances follow the *semantic* term structure, not the syntactic one. This is
//! the migration of trigger instantiation onto the backtrackable, independently
//! checkable keystone (vs the bespoke congruence closure the existing
//! `axeyum_rewrite::instantiate_with_triggers` carries); deeper triggers,
//! inference, and the full instantiation loop build on it.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use axeyum_egraph::{EGraph, EMatchIndex, ENodeId, Pattern, Substitution};
use axeyum_ir::{FuncId, Op, Sort, SymbolId, TermArena, TermId, TermNode};
use axeyum_rewrite::replace_subterms;

// Native uses the std clock; wasm uses the `web_time` drop-in (ADR-0017).
#[cfg(not(target_arch = "wasm32"))]
use std::time::Instant;
#[cfg(target_arch = "wasm32")]
use web_time::Instant;

use crate::auto::{check_auto, config_with_remaining_timeout};
use crate::backend::{CheckResult, SolverConfig, SolverError, UnknownKind, UnknownReason};
use crate::cdclt::{Lit as CdcltLit, Outcome as CdcltOutcome};
use crate::euf_egraph::{Encoder as EufEncoder, EufTheory, collect_euf_atoms};
use crate::native_cdclt::{NativeSolveOutcome, WarmNativeCdclT};
use crate::qinst_session_theory::{EufLiaSessionTheory, session_lia_hostable_atom};

/// Historical e-matching round budget. It is now the *cadence anchor* for the
/// interleaved refutation checks: the first mid-loop ground refutation check
/// fires after this many rounds (exactly where the loop used to exit), so every
/// refutation the historical budget found is still found at the same cost.
const MAX_INSTANTIATION_ROUNDS: usize = 8;

/// Hard ceiling on instantiation rounds. The wall clock (deadline) and the
/// accumulated-ground cap are the practical bounds; this keeps the loop
/// deterministic (the "never hang" rule) when neither is configured.
const MAX_EXTENDED_INSTANTIATION_ROUNDS: usize = 512;

/// Mid-loop (extended-cadence) ground checks run under `remaining / divisor`
/// of the shared budget, so a single check whose inner routes would spend the
/// whole remaining wall clock cannot starve later rounds or the final check.
const MID_LOOP_CHECK_BUDGET_DIVISOR: u32 = 4;

/// How many trigger ALTERNATIVES auto-selection may propose for one universal
/// when no user `:pattern` annotation applies (ADR-2113).
///
/// **Shipped `1`, which is byte for byte the historical behaviour**:
/// [`select_trigger_groups`] at `1` evaluates exactly the expression the
/// compile loop used to inline, so an unset environment cannot reach the new
/// code path at all.
///
/// Both references keep several. z3 turns **every** surviving candidate that
/// covers all bound variables into its own single-pattern
/// (`pattern_inference.cpp:458-467`, `candidates2unary_patterns`) and attaches
/// them all to the quantifier (`pattern_inference.cpp:718`); cvc5 registers a
/// separate `Trigger` per single pattern term and comments the loop *"add all
/// considered single triggers"* (`inst_strategy_e_matching.cpp:277-302`). We
/// keep **one**: [`select_triggers`] returns the FIRST full-cover candidate in
/// pre-order and the compile loop wraps it in a one-element `vec!`. A universal
/// whose single chosen trigger never matches produces nothing for the whole
/// run, which is what the census measures as a *silent* universal.
///
/// Raising this can cost search time and can never cost soundness: a trigger's
/// only output is a substitution, and `∀x. B ⊨ B[x := t]` holds for every
/// ground `t` whatever proposed it — the asymmetry [`usable_trigger_groups`]
/// documents, from the other side.
const TRIGGER_ALTERNATIVE_CAP: usize = 1;

/// How far [`collect_nested_registrations_rec`] may track a POSITIVE POSITION
/// when deciding whether a nested universal gets a [`PositiveContext`]
/// (ADR-2120).
///
/// **Shipped `0`, which is byte for byte the historical behaviour**:
/// [`positive_path_step`] at level `0` evaluates exactly the expression the
/// walk used to inline, `positive && matches!(op, Op::BoolAnd | Op::BoolOr)`,
/// so an unset environment cannot reach one line of the new rule.
///
/// **What the level buys, and why it is sound.** A universal at a positive
/// position of a trusted formula may be replaced by anything it entails:
/// `∀y.B ⊨ B(t)`, so `owner ⊨ owner[∀y.B := B(t)]`. The shipped whitelist
/// establishes positivity by construction — `and` and `or` are monotone in
/// every argument, so a path of them cannot leave a positive position — at the
/// cost of refusing every path that crosses anything else. Level `1` tracks the
/// polarity instead: `not` flips it, `=>` flips its antecedent and keeps its
/// consequent, and `ite(c,t,e) ≡ (c ∧ t) ∨ (¬c ∧ e)` is monotone in both
/// branches. The CONDITION of an `ite`, and both arguments of a boolean `=` or
/// `xor`, occur at BOTH polarities and are refused at every level; so is every
/// step that crosses a binder, which is not conservatism but a real
/// unsoundness ([`PositiveContext`] carries the counterexample).
///
/// **Sized before it was built.** Over all 1,200 Tier 1 rows of the six
/// quantified divisions, the shipped whitelist computes a context on **3 of the
/// 525 undecided files**, while **97** hold a positively occurring universal
/// under a disjunction whose path crosses a connective it refuses — and those
/// files' tuples are joined and then dropped outright, which [ADR-2113]
/// measured at 100.0 % of 2,139,815 rejections on `UFLIA`.
///
/// Raising this can cost search time and can never cost soundness: the CHECKER,
/// [`positive_instance_formula`], enforces the polarity rule itself and is not
/// gated by this level at all. The level decides only what the PRODUCER offers.
///
/// [ADR-2113]: `docs/research/09-decisions/adr-2113-uflia-the-instance-we-never-produce.md`
const POSITIVE_PATH_LEVEL: usize = 0;

/// The level [`positive_instance_formula`] — the CHECKER — always uses,
/// whatever [`POSITIVE_PATH_LEVEL`] or its environment override says.
///
/// A checker that read the lever would make a certificate's validity depend on
/// an environment variable, and the same certificate would be accepted under one
/// process and refused under another. So the checker enforces the widest rule
/// that is SOUND, and the lever governs only what the producer bothers to offer.
/// The consequence is deliberate and is the reason the two are separate
/// constants: at level `0` the producer never builds a `not`/`=>`/`ite` path, so
/// the checker's extra reach is unreachable and the shipped arm is unchanged.
const CHECKER_POSITIVE_PATH_LEVEL: usize = 1;

/// A new instantiation round is started only when the remaining budget is at
/// least this multiple of the previous round's duration: per-round work has
/// grown 10x+ round-over-round on real corpora, and the e-matcher runs with
/// no internal deadline, so starting a round without growth headroom risks a
/// deadline overshoot as large as the round itself.
const ROUND_GROWTH_HEADROOM: u32 = 8;

axeyum_ir::cap_lever! {
    /// The cadence anchor in force: [`MAX_INSTANTIATION_ROUNDS`], or
    /// `AXEYUM_QINST_CADENCE`.
    ///
    /// Unset is the shipped `8`, byte for byte. This is **not** the loop's
    /// stopping condition -- it is where the first interleaved ground check
    /// fires and where the exponential check cadence starts, so moving it
    /// changes how often the loop re-decides, not how long it runs.
    fn instantiation_cadence() -> usize = "AXEYUM_QINST_CADENCE" or MAX_INSTANTIATION_ROUNDS;
}

axeyum_ir::cap_lever! {
    /// The instantiation-round ceiling in force:
    /// [`MAX_EXTENDED_INSTANTIATION_ROUNDS`], or `AXEYUM_QINST_ROUNDS`.
    ///
    /// Unset is the shipped `512`, byte for byte.
    ///
    /// **Read [`InstantiationLoopExit`] before raising this.** The loop has
    /// three stopping conditions and only one of them is this ceiling; the
    /// give-up detail now names which fired, so a run that ends
    /// `reached fixpoint` or `could not fit another round` is telling you this
    /// lever is not its binding constraint.
    fn process_round_ceiling() -> usize =
        "AXEYUM_QINST_ROUNDS" or MAX_EXTENDED_INSTANTIATION_ROUNDS;
}

std::thread_local! {
    /// A per-thread override of the process round ceiling, set by
    /// [`RoundCeilingGuard`].
    ///
    /// `cap_lever!` caches in a `OnceLock` and reads a process-wide variable,
    /// so without this no test could exercise more than one arm — and a lever
    /// whose arms cannot be compared inside one process is a lever whose
    /// promise ("unset is the shipped value") is untested. The same split
    /// `GROUND_BUDGET_OVERRIDE` already uses, for the same reason.
    static ROUND_CEILING_OVERRIDE: std::cell::Cell<Option<usize>> =
        const { std::cell::Cell::new(None) };
}

/// Forces a round ceiling on this thread for the lifetime of the guard,
/// restoring the previous setting on drop.
pub struct RoundCeilingGuard(Option<usize>);

impl RoundCeilingGuard {
    /// Overrides the process ceiling on this thread.
    #[must_use]
    pub fn set(ceiling: usize) -> Self {
        RoundCeilingGuard(ROUND_CEILING_OVERRIDE.with(|cell| cell.replace(Some(ceiling))))
    }
}

impl Drop for RoundCeilingGuard {
    fn drop(&mut self) {
        ROUND_CEILING_OVERRIDE.with(|cell| cell.set(self.0));
    }
}

/// The instantiation-round ceiling in force: a live [`RoundCeilingGuard`]'s
/// choice, else the process arm resolved once from `AXEYUM_QINST_ROUNDS`, else
/// the shipped [`MAX_EXTENDED_INSTANTIATION_ROUNDS`].
#[must_use]
fn instantiation_round_ceiling() -> usize {
    if let Some(ceiling) = ROUND_CEILING_OVERRIDE.with(std::cell::Cell::get) {
        return ceiling;
    }
    process_round_ceiling()
}

axeyum_ir::cap_lever! {
    /// The process-wide trigger-alternative cap: [`TRIGGER_ALTERNATIVE_CAP`],
    /// or `AXEYUM_QINST_TRIGGER_ALTERNATIVES`.
    ///
    /// Unset is the shipped `1`, byte for byte: [`select_trigger_groups`]
    /// short-circuits at `<= 1` to the single call the compile loop used to
    /// inline, so the OFF path does not run one line of the new selection.
    ///
    /// Read through [`trigger_alternative_cap`], never directly — a live
    /// [`TriggerAlternativeCapGuard`] outranks it.
    fn process_trigger_alternative_cap() -> usize =
        "AXEYUM_QINST_TRIGGER_ALTERNATIVES" or TRIGGER_ALTERNATIVE_CAP;
}

std::thread_local! {
    /// A per-thread override of the process cap, set by
    /// [`TriggerAlternativeCapGuard`].
    ///
    /// The process cap resolves ONCE from the environment into a `OnceLock`, so
    /// without this no test in a process could exercise more than one arm — and
    /// a lever whose ON arm is only reachable by re-launching the binary is a
    /// lever whose end-to-end soundness test does not exist. The same reasoning,
    /// and the same shape, as [`GroundBudgetGuard`] and [`RoundCeilingGuard`].
    static TRIGGER_ALTERNATIVE_OVERRIDE: std::cell::Cell<Option<usize>> =
        const { std::cell::Cell::new(None) };
}

/// Forces a trigger-alternative cap on this thread for the guard's lifetime,
/// restoring the previous setting on drop.
pub struct TriggerAlternativeCapGuard(Option<usize>);

impl TriggerAlternativeCapGuard {
    /// Overrides the process cap on this thread.
    #[must_use]
    pub fn set(cap: usize) -> Self {
        TriggerAlternativeCapGuard(
            TRIGGER_ALTERNATIVE_OVERRIDE.with(|cell| cell.replace(Some(cap))),
        )
    }
}

impl Drop for TriggerAlternativeCapGuard {
    fn drop(&mut self) {
        TRIGGER_ALTERNATIVE_OVERRIDE.with(|cell| cell.set(self.0));
    }
}

/// The trigger-alternative cap in force on this thread: a live
/// [`TriggerAlternativeCapGuard`]'s choice, else the process cap.
#[must_use]
fn trigger_alternative_cap() -> usize {
    if let Some(cap) = TRIGGER_ALTERNATIVE_OVERRIDE.with(std::cell::Cell::get) {
        return cap;
    }
    process_trigger_alternative_cap()
}

axeyum_ir::cap_lever! {
    /// The process-wide positive-path level: [`POSITIVE_PATH_LEVEL`], or
    /// `AXEYUM_QINST_POSITIVE_PATH`.
    ///
    /// Unset is the shipped `0`, byte for byte: [`positive_path_step`] at `0`
    /// evaluates exactly the `and`/`or` whitelist the walk used to inline.
    ///
    /// Read through [`positive_path_level`], never directly — a live
    /// [`PositivePathLevelGuard`] outranks it.
    fn process_positive_path_level() -> usize =
        "AXEYUM_QINST_POSITIVE_PATH" or POSITIVE_PATH_LEVEL;
}

std::thread_local! {
    /// A per-thread override of the process level, set by
    /// [`PositivePathLevelGuard`].
    ///
    /// Same reason and same shape as [`TRIGGER_ALTERNATIVE_OVERRIDE`]: the
    /// process level resolves ONCE into a `OnceLock`, so without this no test in
    /// a process could exercise more than one arm, and a lever whose ON arm is
    /// reachable only by re-launching the binary has no in-process soundness
    /// test at all.
    static POSITIVE_PATH_OVERRIDE: std::cell::Cell<Option<usize>> =
        const { std::cell::Cell::new(None) };
}

/// Forces a positive-path level on this thread for the guard's lifetime,
/// restoring the previous setting on drop.
///
/// **It does not cross a thread boundary**, and `smtcomp_cli` solves on a
/// watchdog worker thread — so an A/B must use the environment variable, not
/// this guard. That is not a comment: `the_positive_path_guard_does_not_cross_a_thread_boundary`
/// is the same statement written as a failing condition.
pub struct PositivePathLevelGuard(Option<usize>);

impl PositivePathLevelGuard {
    /// Overrides the process level on this thread.
    #[must_use]
    pub fn set(level: usize) -> Self {
        PositivePathLevelGuard(POSITIVE_PATH_OVERRIDE.with(|cell| cell.replace(Some(level))))
    }
}

impl Drop for PositivePathLevelGuard {
    fn drop(&mut self) {
        POSITIVE_PATH_OVERRIDE.with(|cell| cell.set(self.0));
    }
}

/// The positive-path level in force on this thread: a live
/// [`PositivePathLevelGuard`]'s choice, else the process level.
#[must_use]
fn positive_path_level() -> usize {
    if let Some(level) = POSITIVE_PATH_OVERRIDE.with(std::cell::Cell::get) {
        return level;
    }
    process_positive_path_level()
}

/// The shipped nested-activation level (ADR-2149): `0`, the historical
/// behaviour.
///
/// At `1` the universals a STAGED replacement exposes are scanned before the
/// ones a plain instance exposes, so under `MAX_DISCOVERED_REGISTRATIONS` the
/// budget goes first to the class nothing else produces (a universal under
/// the binder the replacement instantiated -- `InertReason::CrossedBinder`),
/// and a conclusion [`NestedDiscovery::stage`] has ALREADY produced no
/// longer spends `MAX_POSITIVE_INSTANCES` again. The matcher re-emits a
/// registration's tuples after every discovery rebuild (the fresh session
/// re-ingests the ground set), `produced` deduplicates the conclusion, and at
/// level 0 the counter had already moved — which is how a fixture with 248
/// distinct replacements reached the 4,096 cap and stopped staging before the
/// one tuple that refuted it. The cap's own doc says it bounds replacements
/// admitted or promoted; level 1 makes it count that.
///
/// At `2`, in addition, [`InstBridge::add_term`] adds a `Forall`/`Exists`
/// node inside a ground formula as ONE opaque leaf and never walks its body.
/// A term under a binder carries a bound variable and is not ground; walking
/// it let a registration's trigger match its own body inside an admitted
/// instance and hand off, every round, a tuple binding a variable to itself,
/// which `positive_instance_formula` refuses after the handoff slot is spent
/// (`rejected_by_checker`: 17,600 on ADR-2113's 53 `UFLIA` cores at
/// `AXEYUM_QINST_POSITIVE_PATH=1`). z3 internalizes a nested quantifier as one
/// Boolean variable (`smt_internalizer.cpp:656`) and its body not at all until
/// instantiated; this is the same rule.
///
/// What this lever does NOT do, and why: it does not skip the registrations
/// discovery adds from plain instances. ADR-2149 built that on the argument
/// that the static registration of the same position already covers them,
/// and the sweep refuted it (`simplify_javafe.parser.TokenQueue.576`, see
/// [`NestedDiscovery::scan`]).
///
/// Soundness does not depend on the level: every registration goes through
/// the same `positive_instance_formula` producer and
/// `check_positive_replacement` checker (ADR-2120); level 1 changes only a
/// scan order and a budget counter; level 2 only offers the matcher a SUBSET of the terms
/// level 0 offers — a match on a non-ground term was never a sound instance,
/// which is why the checker refused every one of them.
const NESTED_ACTIVATION_LEVEL: usize = 0;

axeyum_ir::cap_lever! {
    /// The process-wide nested-activation level: [`NESTED_ACTIVATION_LEVEL`],
    /// or `AXEYUM_QINST_NESTED_ACTIVATION`.
    ///
    /// Read through [`nested_activation_level`], never directly — a live
    /// [`NestedActivationLevelGuard`] outranks it.
    fn process_nested_activation_level() -> usize =
        "AXEYUM_QINST_NESTED_ACTIVATION" or NESTED_ACTIVATION_LEVEL;
}

std::thread_local! {
    /// A per-thread override of the process nested-activation level, set by
    /// [`NestedActivationLevelGuard`]. Same shape and same reason as
    /// [`POSITIVE_PATH_OVERRIDE`].
    static NESTED_ACTIVATION_OVERRIDE: std::cell::Cell<Option<usize>> =
        const { std::cell::Cell::new(None) };
}

/// Forces a nested-activation level on this thread for the guard's lifetime,
/// restoring the previous setting on drop. Does not cross a thread boundary —
/// an A/B through `smtcomp_cli`'s watchdog worker must use the environment
/// variable, exactly as for [`PositivePathLevelGuard`].
pub struct NestedActivationLevelGuard(Option<usize>);

impl NestedActivationLevelGuard {
    /// Overrides the process level on this thread.
    #[must_use]
    pub fn set(level: usize) -> Self {
        NestedActivationLevelGuard(
            NESTED_ACTIVATION_OVERRIDE.with(|cell| cell.replace(Some(level))),
        )
    }
}

impl Drop for NestedActivationLevelGuard {
    fn drop(&mut self) {
        NESTED_ACTIVATION_OVERRIDE.with(|cell| cell.set(self.0));
    }
}

/// The nested-activation level in force on this thread: a live
/// [`NestedActivationLevelGuard`]'s choice, else the process level.
#[must_use]
fn nested_activation_level() -> usize {
    if let Some(level) = NESTED_ACTIVATION_OVERRIDE.with(std::cell::Cell::get) {
        return level;
    }
    process_nested_activation_level()
}

/// What the e-matching loop did with its NESTED universals — the registrations
/// that are matched but never asserted — read back in-process (ADR-2149).
///
/// This exists because the question "was the tuple computed, and then where
/// did it go?" was previously answerable only by parsing `AXEYUM_QPROBE_CENSUS`
/// stderr, and only at the fixpoint exit, which 35 of 53 reference-minimal
/// `UFLIA` cores never reach (ADR-2120 §7a). A fixture that asserts a verdict
/// alone cannot distinguish "the inner universal was activated and refuted"
/// from "some other route refuted it", and one that asserts a registration
/// count cannot distinguish "registered and dropped" from "registered and
/// handed off". These counters can.
///
/// Every field is a SUM over the loop invocations that ran while a
/// [`NestedActivationStatsGuard`] was live on this thread. The ladder re-enters
/// the loop several times per query, so a per-invocation reading would be a
/// sample; the sum is the population.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct NestedActivationStats {
    /// Compiled registrations (`!active` universals) across all invocations.
    pub registrations: usize,
    /// Registrations carrying a [`PositiveContext`] — the ones whose tuples are
    /// handed off rather than dropped.
    pub with_context: usize,
    /// Registrations inert because their path crosses another universal's
    /// binder below the owner's own prefix.
    pub inert_crossed_binder: usize,
    /// Registrations inert because they sit at a tracked negative position.
    pub inert_negative: usize,
    /// Registrations inert because a connective on the path is refused at the
    /// level in force.
    pub inert_untracked: usize,
    /// Tuples the join emitted for inactive registrations (contextful or not).
    pub joined: usize,
    /// Tuples handed to the discovery driver as positive replacements.
    pub handed_off: usize,
    /// Contextful tuples dropped by the per-round handoff cap.
    pub positive_capped: usize,
    /// Tuples dropped because the registration has no context.
    pub dropped: usize,
    /// The `dropped` subset under a crossed binder.
    pub dropped_crossed_binder: usize,
    /// The `dropped` subset at a negative position.
    pub dropped_negative: usize,
    /// The `dropped` subset behind a refused connective.
    pub dropped_untracked: usize,
    /// Registrations lazy discovery added from admitted instances and staged
    /// replacements (the reference solvers' "instance exposes a universal").
    pub discovered: usize,
    /// Discovered registrations never compiled because the rebuild budget
    /// (`MAX_DISCOVERY_REBUILDS`) was spent first. Nonzero means the loop
    /// held registrations it could not match on.
    pub discovered_uncompiled: usize,
    /// Positive replacements the driver produced from handed-off tuples.
    pub positive_instances: usize,
    /// Binder-free replacements admitted to the ground set.
    pub staged_ground: usize,
    /// Replacements that kept binders and were promoted to universals.
    pub promoted: usize,
    /// Matcher rebuilds discovery caused.
    pub rebuilds: usize,
    /// Replacements the checker refused (a defect signal, never a soundness one).
    pub rejected: usize,
    /// The `rejected` subset the checker itself (`positive_instance_formula`)
    /// refused, as opposed to an untrusted owner or an arity mismatch.
    pub rejected_by_checker: usize,
    /// Loop invocations this reading sums over.
    pub invocations: usize,
}

impl NestedActivationStats {
    fn add(&mut self, other: &Self) {
        self.registrations += other.registrations;
        self.with_context += other.with_context;
        self.inert_crossed_binder += other.inert_crossed_binder;
        self.inert_negative += other.inert_negative;
        self.inert_untracked += other.inert_untracked;
        self.joined += other.joined;
        self.handed_off += other.handed_off;
        self.positive_capped += other.positive_capped;
        self.dropped += other.dropped;
        self.dropped_crossed_binder += other.dropped_crossed_binder;
        self.dropped_negative += other.dropped_negative;
        self.dropped_untracked += other.dropped_untracked;
        self.discovered += other.discovered;
        self.discovered_uncompiled += other.discovered_uncompiled;
        self.positive_instances += other.positive_instances;
        self.staged_ground += other.staged_ground;
        self.promoted += other.promoted;
        self.rebuilds += other.rebuilds;
        self.rejected += other.rejected;
        self.rejected_by_checker += other.rejected_by_checker;
        self.invocations += other.invocations;
    }
}

std::thread_local! {
    static COLLECT_NESTED_ACTIVATION_STATS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// One entry per loop invocation since the guard was enabled; the last
    /// entry is overwritten at every recording point of the running
    /// invocation, so a reading mid-loop is that invocation's latest snapshot.
    static NESTED_ACTIVATION_STATS: std::cell::RefCell<Vec<NestedActivationStats>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

fn nested_activation_stats_collecting() -> bool {
    COLLECT_NESTED_ACTIVATION_STATS.with(std::cell::Cell::get)
}

/// Enables [`NestedActivationStats`] collection on this thread for the guard's
/// lifetime, restoring the previous setting on drop. Resets the accumulator on
/// `enable()` — the same convention as the other opt-in, off-by-default,
/// thread-local diagnostics (`DlOnlineStatsGuard`, `BvLayerStatsGuard`).
///
/// While live it also switches the loop's per-universal
/// [`AdmissionCensus`] on, which `AXEYUM_QPROBE_CENSUS` otherwise gates: the
/// counters are read from that census, and a guard that read an unarmed census
/// would report a zero indistinguishable from "nothing was dropped".
pub struct NestedActivationStatsGuard(bool);

impl NestedActivationStatsGuard {
    /// Enables collection for the lifetime of the returned guard.
    #[must_use]
    pub fn enable() -> Self {
        let previous = COLLECT_NESTED_ACTIVATION_STATS.with(|cell| cell.replace(true));
        NESTED_ACTIVATION_STATS.with(|cell| cell.borrow_mut().clear());
        NestedActivationStatsGuard(previous)
    }
}

impl Drop for NestedActivationStatsGuard {
    fn drop(&mut self) {
        COLLECT_NESTED_ACTIVATION_STATS.with(|cell| cell.set(self.0));
    }
}

/// This thread's summed [`NestedActivationStats`] since the active (or most
/// recently dropped) [`NestedActivationStatsGuard`] was created. All zeros
/// when collection was never enabled OR the query never entered the e-matching
/// loop; `invocations` is what tells those two apart from "entered and found
/// nothing nested".
#[must_use]
pub fn last_nested_activation_stats() -> NestedActivationStats {
    NESTED_ACTIVATION_STATS.with(|cell| {
        let mut total = NestedActivationStats::default();
        for entry in cell.borrow().iter() {
            total.add(entry);
        }
        total
    })
}

/// Opens a new per-invocation entry. Called once at the loop's entry, before
/// any recording point, so the entry every later `record` overwrites exists.
fn open_nested_activation_invocation() {
    if !nested_activation_stats_collecting() {
        return;
    }
    NESTED_ACTIVATION_STATS.with(|cell| {
        cell.borrow_mut().push(NestedActivationStats {
            invocations: 1,
            ..NestedActivationStats::default()
        });
    });
}

/// Overwrites the running invocation's entry with the matcher's and the
/// discovery driver's current counters. Idempotent, so it is called at every
/// round end AND at every exit: a refutation that returns from the middle of a
/// round still carries that round's handoffs.
fn record_nested_activation_stats(
    matcher: &IncrementalEmatchSession,
    discovery: Option<&NestedDiscovery>,
) {
    if !nested_activation_stats_collecting() {
        return;
    }
    let mut snapshot = NestedActivationStats {
        invocations: 1,
        ..NestedActivationStats::default()
    };
    for (index, quantifier) in matcher.quantifiers.iter().enumerate() {
        if quantifier.active {
            continue;
        }
        snapshot.registrations += 1;
        match (quantifier.context.is_some(), quantifier.inert) {
            (true, _) => snapshot.with_context += 1,
            (false, Some(InertReason::CrossedBinder)) => snapshot.inert_crossed_binder += 1,
            (false, Some(InertReason::Negative)) => snapshot.inert_negative += 1,
            (false, Some(InertReason::Untracked) | None) => snapshot.inert_untracked += 1,
        }
        let (emitted, _) = matcher.join_stats.get(index).copied().unwrap_or((0, 0));
        snapshot.joined += emitted;
        let rejects = matcher
            .admission_census
            .per_universal
            .get(index)
            .copied()
            .unwrap_or_default();
        snapshot.handed_off += rejects.inactive_handed_off;
        snapshot.positive_capped += rejects.inactive_positive_capped;
        snapshot.dropped += rejects.inactive_dropped;
        snapshot.dropped_crossed_binder += rejects.inactive_dropped_crossed;
        snapshot.dropped_negative += rejects.inactive_dropped_negative;
        snapshot.dropped_untracked += rejects.inactive_dropped_untracked;
    }
    if let Some(discovery) = discovery {
        snapshot.discovered = discovery.discovered_registrations;
        snapshot.discovered_uncompiled = discovery.pending_registrations.len();
        snapshot.positive_instances = discovery.positive_instances;
        snapshot.staged_ground = discovery.admitted_ground;
        snapshot.promoted = discovery.promoted;
        snapshot.rebuilds = discovery.rebuilds;
        snapshot.rejected = discovery.rejected;
        snapshot.rejected_by_checker = discovery.rejected_by_checker;
    }
    NESTED_ACTIVATION_STATS.with(|cell| {
        let mut entries = cell.borrow_mut();
        match entries.last_mut() {
            Some(last) => *last = snapshot,
            None => entries.push(snapshot),
        }
    });
}

/// The shipped ground-session level (ADR-2124): `0`, the historical behaviour.
///
/// At `0` [`OnlineQuantifierClauseSession::new`] declines any ground set holding
/// a Boolean-position term its `EUF` encoder has no arm for — an arithmetic
/// comparison, a datatype tester, a `distinct` — so `online_clauses` stays
/// `None` and the loop takes the cold branch of the interleaved ground check for
/// its whole run. At `1` those terms are abstracted to opaque propositional
/// variables and the session exists.
///
/// # What the gate selects, precisely
///
/// The loop has TWO interleaved-check sites, one per branch, and they differ by
/// **seven rounds and nothing else**:
///
/// - no session: `interleaved_check_due(round)` =
///   `round < instantiation_cadence() || (round + 1).is_power_of_two()`, so
///   rounds **0,1,2,3,4,5,6**, then 7, 15, 31, 63, …
/// - live session: a separate
///   `round + 1 >= instantiation_cadence() && (round + 1).is_power_of_two()`, so
///   7, 15, 31, 63, … only.
///
/// So by CADENCE the lever removes exactly the first seven per-round cold
/// re-solves. It is not the whole difference — a live session also changes what
/// each round does, because `scoped_candidate_fixpoint_step` proposes candidate
/// equalities on a round that admitted nothing, so the two arms' round SEQUENCES
/// diverge — but it is the part that is forced rather than measured, and an
/// earlier draft of this comment claimed the cold check was suppressed outright.
/// Measured 2026-09-16 (ADR-2124): 38 of 53 cores run an IDENTICAL number of
/// cold checks in both arms, which suppression could not produce.
const GROUND_SESSION_LEVEL: usize = 0;

axeyum_ir::cap_lever! {
    /// The process-wide ground-session level: [`GROUND_SESSION_LEVEL`], or
    /// `AXEYUM_QINST_GROUND_SESSION`.
    ///
    /// Unset is the shipped `0`, byte for byte. Read through
    /// [`ground_session_level`], never directly — a live
    /// [`GroundSessionLevelGuard`] outranks it.
    fn process_ground_session_level() -> usize =
        "AXEYUM_QINST_GROUND_SESSION" or GROUND_SESSION_LEVEL;
}

std::thread_local! {
    /// A per-thread override of the process ground-session level, set by
    /// [`GroundSessionLevelGuard`].
    ///
    /// Same reason and same shape as [`POSITIVE_PATH_OVERRIDE`]: the process
    /// level resolves ONCE into a `OnceLock`, so without this no test in a
    /// process could exercise more than one arm, and a lever whose ON arm is
    /// reachable only by re-launching the binary has no in-process soundness
    /// test at all.
    static GROUND_SESSION_OVERRIDE: std::cell::Cell<Option<usize>> =
        const { std::cell::Cell::new(None) };
}

/// Forces a ground-session level on this thread for the guard's lifetime,
/// restoring the previous setting on drop.
///
/// **It does not cross a thread boundary**, and `smtcomp_cli` solves on a
/// watchdog worker thread — so an A/B must use the environment variable, not
/// this guard.
pub struct GroundSessionLevelGuard(Option<usize>);

impl GroundSessionLevelGuard {
    /// Overrides the process level on this thread.
    #[must_use]
    pub fn set(level: usize) -> Self {
        GroundSessionLevelGuard(GROUND_SESSION_OVERRIDE.with(|cell| cell.replace(Some(level))))
    }
}

impl Drop for GroundSessionLevelGuard {
    fn drop(&mut self) {
        GROUND_SESSION_OVERRIDE.with(|cell| cell.set(self.0));
    }
}

/// The ground-session level in force on this thread: a live
/// [`GroundSessionLevelGuard`]'s choice, else the process level.
#[must_use]
fn ground_session_level() -> usize {
    if let Some(level) = GROUND_SESSION_OVERRIDE.with(std::cell::Cell::get) {
        return level;
    }
    process_ground_session_level()
}

/// Whether the retained session may abstract a Boolean-position term its `EUF`
/// encoder has no arm for (ADR-2124).
#[must_use]
fn ground_session_abstracts() -> bool {
    ground_session_level() >= 1
}

/// Whether the retained session HOSTS the arithmetic theory beside its `EUF`
/// e-graph rather than abstracting the arithmetic away (ADR-2130).
///
/// This is the difference between a session that can decline to re-solve and a
/// session that can **refute**. At level 1 an arithmetic comparison becomes a
/// free propositional variable: sound, because a free variable only adds models,
/// but the session can never derive a contradiction through it. At level 2 the
/// same comparison is registered as a real atom of a
/// [`crate::qinst_session_theory::EufLiaSessionTheory`], whose `LIA` half
/// returns a Farkas core.
///
/// Level 2 implies level 1: an arithmetic comparison is hosted, and every OTHER
/// unencodable Boolean-position shape — a datatype tester, a `distinct` — is
/// still abstracted, because hosting those needs a theory this session does not
/// have. So level 2 is strictly more capable than level 1 on the same file, and
/// the A/B between them measures only the arithmetic.
#[must_use]
fn ground_session_hosts_arithmetic() -> bool {
    ground_session_level() >= 2
}

/// Polarity at the `index`-th argument of `op`, given the polarity at `op`
/// itself — or `None` when the step leaves the monotone fragment and no
/// position below it may be replaced.
///
/// `Some(true)` is a positive position: a subformula there may be replaced by
/// anything it entails without weakening the whole. `Some(false)` is negative,
/// and `None` is "not tracked", which is sticky — every descendant is `None`.
///
/// **Level 0 is the shipped whitelist, expressed in this vocabulary.** `and`
/// and `or` are monotone in every argument, so a path of them starting positive
/// stays positive; anything else yields `None`. That is exactly
/// `positive && matches!(op, Op::BoolAnd | Op::BoolOr)` with the sticky `false`
/// renamed to `None`, so the OFF arm runs the same decisions it always did.
///
/// **Level 1 tracks the polarity.** `not` flips; `=>` flips its antecedent and
/// keeps its consequent; `ite`'s two BRANCHES keep it, because
/// `ite(c,t,e) ≡ (c ∧ t) ∨ (¬c ∧ e)` and `t`, `e` occur only positively there.
///
/// **What stays refused at every level, and why it is not conservatism.** The
/// CONDITION of an `ite` occurs at both polarities in that expansion, so
/// replacing a subformula inside it is not monotone in either direction; the
/// same holds for both arguments of a boolean `=` and of `xor`. `BoolImplies`
/// is accepted at arity 2 only — the front end folds an n-ary `=>` right-
/// associatively into binary pairs (`parse.rs`), so a wider node is a shape this
/// rule has not been argued for and is refused rather than guessed at.
///
/// Binder steps are not this function's business: [`collect_nested_registrations_rec`]
/// handles `Forall` before it is reached, and drops tracking there.
fn positive_path_step(
    op: &Op,
    arity: usize,
    index: usize,
    polarity: bool,
    level: usize,
) -> Option<bool> {
    match op {
        Op::BoolAnd | Op::BoolOr => Some(polarity),
        _ if level == 0 => None,
        Op::BoolNot => (arity == 1).then_some(!polarity),
        Op::BoolImplies if arity == 2 => Some(if index == 0 { !polarity } else { polarity }),
        Op::Ite => (arity == 3 && index >= 1).then_some(polarity),
        _ => None,
    }
}

axeyum_ir::cap_lever! {
    /// The growth-headroom multiple in force: [`ROUND_GROWTH_HEADROOM`], or
    /// `AXEYUM_QINST_ROUND_HEADROOM`.
    ///
    /// Unset is the shipped `8`, byte for byte. Lowering it lets the loop start
    /// a round the remaining clock may not fit, which is why it is a lever and
    /// not a preference: the overshoot it guards against can be as large as the
    /// round itself.
    fn round_growth_headroom() -> u32 =
        "AXEYUM_QINST_ROUND_HEADROOM" or ROUND_GROWTH_HEADROOM;
}

/// Which of the e-matching instantiation loop's three stopping conditions
/// actually ended it.
///
/// # Why this exists
///
/// All three of those exits fell through to one `finish_quantified_ground_check`
/// call emitting one give-up string -- `"e-matching instantiation did not refute
/// within the round budget"` -- and only ONE of the three is a round budget.
/// ADR-1950 ranked that merged string as the largest blocker on the
/// six-division board (177 of 390 winnable files, 45 %) and classified it
/// `ROUND` **from the string**, because the string is all a census can read.
/// The loop's own `qgrounddump` label already admitted the merge: it is spelled
/// `"fixpoint-or-break"`.
///
/// The three have disjoint remedies, so a census that cannot tell them apart
/// points the next lane at the wrong lever:
///
/// - [`Fixpoint`](Self::Fixpoint) -- matching, candidate equalities and term
///   invention all reached fixpoint: **no further instance exists to admit**.
///   More rounds, and more clock, are both worth exactly zero. The gap is
///   instance *selection* or trigger *coverage*.
/// - [`GrowthHeadroom`](Self::GrowthHeadroom) -- the remaining wall clock could
///   not fit another round with `round_growth_headroom` to spare. This is a
///   CLOCK exit wearing a round exit's clothes.
/// - [`RoundCeiling`](Self::RoundCeiling) -- the loop ran
///   `instantiation_round_ceiling` rounds. **This, and only this, is the
///   round budget the historical string names.**
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InstantiationLoopExit {
    /// Matching, candidate equalities and term invention all reached fixpoint
    /// **with the admission ceiling not in force**, so there really is nothing
    /// left to admit.
    Fixpoint,
    /// The same `break`, taken with the accumulated ground set **at or above
    /// [`GroundBudget::join_ceiling`]**.
    ///
    /// # Why this is not [`Fixpoint`](Self::Fixpoint)
    ///
    /// [`Fixpoint`](Self::Fixpoint)'s give-up detail asserts *"no further
    /// instance to admit; more rounds cannot help"*. When the join is capped,
    /// the second clause is a **conclusion the exit is not entitled to**: what
    /// was observed is that nothing more was admitted, and the cap is a
    /// sufficient explanation for that on its own. This file already knew the
    /// shape and named it in a comment — *"every flooded file reaches that arm
    /// only at a CAP-INDUCED fixpoint with `ground=8192`"* — but the exit the
    /// census reads did not distinguish it, so a census ranked both as `SHAPE`.
    ///
    /// Measured on the 129-row winnable `UFNIA`/`UFLIA` population
    /// (ADR-2015's census): **29 of 45 `SHAPE` exits sit at exactly
    /// `ground=8192`**, which is `MAX_GROUND_TERMS`. Two thirds of the
    /// "fixpoints" in that family are saturations.
    ///
    /// This is a statement about the CAP BEING IN FORCE, not a proof that the
    /// cap is what stopped admission — the loop cannot know that at the break.
    /// The point is the reverse: neither can `Fixpoint`, and it said so anyway.
    GroundSaturated,
    /// The remaining budget could not fit another round with growth headroom.
    GrowthHeadroom,
    /// The loop ran its full round ceiling.
    RoundCeiling,
}

impl InstantiationLoopExit {
    /// The `unknown` detail this exit gives up with, after `rounds` rounds were
    /// entered.
    ///
    /// The [`RoundCeiling`](Self::RoundCeiling) wording is the historical string
    /// unchanged, because the historical string was accurate for exactly that
    /// exit; the other two are new and say what the reader needs in order NOT
    /// to reach for the round lever.
    #[must_use]
    pub fn detail(self, rounds: usize) -> String {
        match self {
            Self::Fixpoint => format!(
                "e-matching instantiation reached fixpoint without refuting after {rounds} \
                 rounds (no further instance to admit; more rounds cannot help)"
            ),
            Self::GroundSaturated => format!(
                "e-matching instantiation admitted nothing further after {rounds} rounds with \
                 the ground set at the admission ceiling (a saturation, not a fixpoint: more \
                 rounds cannot help at THIS ceiling, and that is a different claim)"
            ),
            Self::GrowthHeadroom => format!(
                "e-matching instantiation stopped after {rounds} rounds: the remaining budget \
                 could not fit another round with growth headroom"
            ),
            Self::RoundCeiling => {
                "e-matching instantiation did not refute within the round budget".to_owned()
            }
        }
    }

    /// The one-word kind a census should rank this exit under, in the
    /// vocabulary ADR-1950 defines (`SHAPE` / `CLOCK` / `ROUND`).
    #[must_use]
    pub fn census_kind(self) -> &'static str {
        match self {
            Self::Fixpoint => "SHAPE",
            Self::GroundSaturated => "SATURATED",
            Self::GrowthHeadroom => "CLOCK",
            Self::RoundCeiling => "ROUND",
        }
    }
}

/// Deterministic cap on accumulated ground terms: e-matching a universal whose
/// instances generate ever-deeper terms (e.g. `∀x.(x≤y ∨ x≥y+1)` ⇒ `y, y+1, y+2, …`)
/// can explode a single round's `check_auto`, so the loop bails to `unknown` past this
/// many ground terms even with no wall-clock budget (the "never hang" rule).
///
/// This is the SHIPPED ceiling, not the only one the loop can run under: it is
/// the `ceiling` of [`GroundBudget::SHIPPED`], and every use site reads
/// [`ground_budget`] rather than this constant so an A/B can move the ceiling
/// without editing the loop. Read the type's docs before changing the number —
/// on the division this bound governs, moving it is measured to do nothing.
const MAX_GROUND_TERMS: usize = 8192;

/// The accumulated-ground admission policy of the e-matching instantiation
/// loop: one named object for the three ceilings that have always moved
/// together, instead of two `const` expressions derived from a third.
///
/// # Why this is a policy and not three constants
///
/// `MAX_GROUND_TERMS` was a bare `usize` with no environment override and an
/// undated justification, and `MAX_JOINED_SUBSTITUTIONS_PER_ROUND` and
/// `INVENTION_GROUND_CEILING` were `const` expressions over it — so the only
/// way to ask "does this bound decide the division?" was to edit the source and
/// rebuild. It is the operative stop on the `UF` loss population: on the
/// 2026-09-08 loss list (`bench-results/parity-losses-20260908/UF.txt`), 26 of
/// the 32 files drive the loop to this ceiling, and they do it with wall clock
/// still unspent.
///
/// # What the A/B found, 2026-09-09
///
/// Raising the ceiling **decides nothing**. The pool at the ceiling is inert:
/// `AXEYUM_FLOODPROBE=1` reports the overwhelming majority of admitted
/// instances still `Undetermined` as clauses when the cap fires, so more of the
/// same traffic is more of the same nothing. The ceiling is a symptom of
/// instance *selection*, and no value of this field is a fix for that. The
/// object exists so the next lane can re-ask the question in one environment
/// variable rather than in a patch — and so the answer is recorded next to the
/// number instead of in a lane report nobody reads.
///
/// # Fields
///
/// Every field is a ceiling on a different resource, spelled at the use site
/// through the accessor of the same name, so a reader of one number can see the
/// other two it is tied to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GroundBudget {
    /// The arm this value came from, as it appears in a `--trace` reading.
    /// Carried for attribution; nothing branches on it.
    pub name: &'static str,
    /// Ceiling on accumulated ground terms across the whole instantiation loop.
    /// Crossing it makes the loop run one final refutation check and return
    /// `unknown` (`egraph_ground_limit`), even with no wall clock configured
    /// — this is the "never hang" ceiling.
    pub ceiling: usize,
    /// Ceiling on one retained matching round's tuple join, which prevents a
    /// multi-pattern Cartesian product from allocating beyond the loop's own
    /// accumulated-ground budget. Equal to `ceiling` in every arm: a join that
    /// could emit more tuples than the loop can ever hold is allocating for a
    /// cap it cannot reach.
    pub join_ceiling: usize,
    /// Ceiling below which term *invention* may add traffic. Half of `ceiling`
    /// in every arm: the flood class (files that drive ground to the cap) must
    /// not gain extra term traffic from that route, so invention stops well
    /// before the loop does.
    pub invention_ceiling: usize,
}

impl GroundBudget {
    /// The shipped policy, built from the three shipped constants themselves so
    /// the arm cannot drift from them by editing one and forgetting the others.
    pub const SHIPPED: Self = Self {
        name: "shipped",
        ceiling: MAX_GROUND_TERMS,
        join_ceiling: MAX_JOINED_SUBSTITUTIONS_PER_ROUND,
        invention_ceiling: INVENTION_GROUND_CEILING,
    };

    /// A budget scaled from one ceiling, keeping the shipped RATIOS between the
    /// three. `from_ceiling(_, MAX_GROUND_TERMS)` must equal [`Self::SHIPPED`],
    /// which `shipped_ground_budget_is_the_scaled_shipped_ceiling` pins: an
    /// A/B that moved the ceiling while silently changing a ratio would not be
    /// measuring the ceiling.
    #[must_use]
    pub const fn from_ceiling(name: &'static str, ceiling: usize) -> Self {
        Self {
            name,
            ceiling,
            join_ceiling: ceiling,
            invention_ceiling: ceiling / 2,
        }
    }
}

std::thread_local! {
    /// A per-thread override of the process policy, set by
    /// [`GroundBudgetGuard`]. The process policy is read once from the
    /// environment, so without this no test could exercise more than one arm.
    static GROUND_BUDGET_OVERRIDE: std::cell::Cell<Option<GroundBudget>> =
        const { std::cell::Cell::new(None) };
}

/// Forces `budget` on this thread for the lifetime of the guard, restoring the
/// previous setting on drop.
pub struct GroundBudgetGuard(Option<GroundBudget>);

impl GroundBudgetGuard {
    /// Overrides the process policy on this thread.
    #[must_use]
    pub fn set(budget: GroundBudget) -> Self {
        GroundBudgetGuard(GROUND_BUDGET_OVERRIDE.with(|cell| cell.replace(Some(budget))))
    }
}

impl Drop for GroundBudgetGuard {
    fn drop(&mut self) {
        GROUND_BUDGET_OVERRIDE.with(|cell| cell.set(self.0));
    }
}

/// The [`GroundBudget`] in force on this thread: a live [`GroundBudgetGuard`]'s
/// choice, else the process policy resolved once from `AXEYUM_QINST_GROUND`.
///
/// The variable holds a decimal ceiling (`AXEYUM_QINST_GROUND=32768`). An
/// unset, unparseable, or zero value is [`GroundBudget::SHIPPED`], so a typo
/// degrades to the shipped behaviour rather than to a ceiling nobody chose —
/// and in particular `AXEYUM_QINST_GROUND=0` cannot disable the "never hang"
/// ceiling, which is the one property of this bound that is not a preference.
///
/// The resolved arm's `name` is `"shipped"` when it matched the shipped
/// ceiling exactly, whatever route it arrived by, because two runs printing
/// `shipped` must have run the same loop.
#[must_use]
pub fn ground_budget() -> GroundBudget {
    static RESOLVED: std::sync::OnceLock<GroundBudget> = std::sync::OnceLock::new();
    if let Some(budget) = GROUND_BUDGET_OVERRIDE.with(std::cell::Cell::get) {
        return budget;
    }
    *RESOLVED
        .get_or_init(|| parse_ground_budget(std::env::var("AXEYUM_QINST_GROUND").ok().as_deref()))
}

/// The arm `AXEYUM_QINST_GROUND`'s raw value selects.
///
/// Split out of [`ground_budget`] so the degradation rules are testable: the
/// resolver caches in a `OnceLock` and reads a process-wide variable, so a test
/// that went through it could only ever exercise the arm that process started
/// with — which is how a "degrades to shipped" promise stays untested and then
/// stops being true.
fn parse_ground_budget(raw: Option<&str>) -> GroundBudget {
    match raw.and_then(|raw| raw.trim().parse::<usize>().ok()) {
        // `0` resolves to SHIPPED rather than to an unbounded loop: the "never
        // hang" ceiling is the one property of this bound that is not a
        // preference, so the override cannot switch it off.
        Some(ceiling) if ceiling > 0 && ceiling != MAX_GROUND_TERMS => {
            GroundBudget::from_ceiling("env", ceiling)
        }
        _ => GroundBudget::SHIPPED,
    }
}

/// Widest residual a deferred candidate may carry and still be admitted under
/// the narrowing arms of [`RelevancePolicy`].
///
/// A clause's **residual width** is how many of its literals the current
/// congruence has not already falsified — how many more facts must arrive
/// before it can conflict. `1` is a unit (already eager and unbudgeted here),
/// `0` is a conflict, and everything the flood regime actually admits is `>= 2`.
/// The value is the first band above unit: a candidate two or three facts away
/// from a conflict is admitted, one eight facts away waits.
///
/// **Not a shipped bound.** [`RelevancePolicy::SHIPPED`] sets
/// `max_residual_width: usize::MAX`, so nothing is declined by width unless an
/// A/B arm is selected. It is registered as a bound because a selected arm makes
/// it one.
const RELEVANCE_NARROW_RESIDUAL_WIDTH: usize = 3;

/// The accumulated ground size at which the entailed-instance sweep of
/// [`RelevancePolicy::evict_entailed`] starts running.
///
/// Tied to [`FLOOD_THROTTLE_MIN_GROUND`] for the same reason that bound exists:
/// below it the loop is not under ceiling pressure, every release behaves like
/// the historical dump-everything admission, and a sweep over the retained pool
/// would be pure overhead on files that are going to refute from the dump.
const RELEVANCE_EVICT_MIN_GROUND: usize = FLOOD_THROTTLE_MIN_GROUND;

/// What the selection policy is allowed to know when it judges a candidate.
///
/// A filter with one hard-coded notion of "useless" is a narrow special case of
/// a policy that takes the criterion as a parameter, and different callers want
/// different strictness. cvc5's instantiation-evaluation layer carries five such
/// criteria for exactly this reason (`NONE` / `CONFLICT` / `PROP` / `NO_ENTAIL`
/// / `MODEL`), and its E-matching triggers request the entailment one on every
/// trigger while its conflict-find requests the conflict one.
///
/// This is that axis, with the two values our evaluator can actually support
/// today. The gap between them is the finding of
/// `docs/research/12-performance/uf-instance-selection-2026-09-09.md`: on the
/// `UF` loss population **85.6 % of scored candidates carry a literal
/// [`RelevanceCriterion::EqualityOnly`] cannot value at all**, so the shipped
/// criterion is blind on six sevenths of what it is asked to rank.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RelevanceCriterion {
    /// Equalities and disequalities in the congruence, and nothing else.
    ///
    /// This is what `evaluate_equality_clause_with` knows, and it is the
    /// shipped admission classifier's criterion. A literal that is not an
    /// equality — an uninterpreted predicate application, say — is not
    /// *undetermined* to this criterion; it is unspeakable, and the clause
    /// carrying it is deferred by default rather than by judgement.
    EqualityOnly,
    /// Equalities, plus **ground Boolean units, closed under congruence**.
    ///
    /// A ground conjunct that is a Boolean application asserts that
    /// application; its negation asserts the negation; and two congruent
    /// applications share the value. That is the minimum an evaluator needs in
    /// order to have an opinion about a predicate atom at all, and it is the
    /// prerequisite for any partial-substitution pruning layer here: a
    /// criterion that cannot value a completed body cannot value a partial one
    /// either.
    ///
    /// Sound as an admission filter: a literal this valuation calls `True` is
    /// entailed by the ground set, because the unit that gave it the value is
    /// itself a ground conjunct and congruence is a consequence of the ground
    /// equalities.
    BooleanUnits,
}

/// Which generated instances the loop admits, and in what order.
///
/// [`GroundBudget`] is the **volume** policy: how many ground terms the loop may
/// accumulate. This is the **selection** policy: given more candidates than the
/// round will admit, which ones. The two were measured to be different levers on
/// 2026-09-09 — raising the volume ceiling to 32768 decided **zero** additional
/// files of the 32-file `UF` loss population, because the pool it filled was
/// inert (`docs/research/12-performance/uf-quantified-loss-attribution-2026-09-09.md`).
///
/// # What the shipped loop already does, and what it does not
///
/// Read this before adding an arm, because the obvious first idea is already
/// implemented. A candidate whose clause the current congruence already makes
/// `ClauseValue::True` is **never admitted**: `lazy_clause_batches` counts it in
/// `LazyClauseBatch::redundant` and pushes it into no pool. That classification
/// is re-run from scratch every round against the round's congruence, so it does
/// not go stale either. The census figure of "67.6 % of the admitted pool is
/// TRUE" is a *retrospective* reading against the FINAL congruence: those
/// instances were admitted while still undetermined and were entailed later, by
/// facts that arrived after them. See [`RelevancePolicy::evict_entailed`] for
/// the part of that population which can actually be acted on, and
/// `floodprobe_cap_census` for the part which cannot.
///
/// What the shipped loop does *not* do is rank. Above
/// `FLOOD_ROUND_ADMISSION_CAP` the deferred pool is ordered by instantiation
/// generation and then term index — a *provenance* order, which says how deep a
/// candidate was derived and nothing about whether it is close to a conflict.
///
/// # Fields
///
/// Every field is a separate, independently selectable change to that ordering,
/// so an A/B can attribute a moved file to one of them.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RelevancePolicy {
    /// The arm this value came from, as it appears in a `--trace` reading.
    /// Carried for attribution; nothing branches on it.
    pub name: &'static str,
    /// Order the budgeted deferred slice by residual width (fewest open
    /// literals first) before the generation axis. `false` is the shipped
    /// generation-then-index order.
    pub rank_by_residual: bool,
    /// Decline a deferred candidate wider than this while the flood throttle is
    /// engaged. [`usize::MAX`] declines nothing, which is shipped.
    pub max_residual_width: usize,
    /// Once the ground set reaches `RELEVANCE_EVICT_MIN_GROUND`, re-evaluate
    /// retained instances against the current congruence and drop those it now
    /// entails, freeing ceiling slots.
    ///
    /// **Restricted to instances that are not themselves a top-level positive
    /// equality**, and that restriction is what makes the sweep both sound and
    /// non-circular. The matcher's congruence is generated by exactly the
    /// top-level positive equalities in the ground set. If `C` is not one of
    /// them, `C` contributes no merge, so every merge justifying `C` is still
    /// present in `ground \ {C}` — hence `ground \ {C} ⊨ C` and the two sets are
    /// equisatisfiable. Without the restriction the sweep would evict unit
    /// equalities that are "entailed" only by their own merge, deleting real
    /// facts from the ground check.
    pub evict_entailed: bool,
    /// Accumulated ground size at which the deferred throttle -- and therefore
    /// this whole selection point -- engages. Below it every release behaves
    /// like the historical dump-everything admission and no candidate is
    /// scored. `FLOOD_THROTTLE_MIN_GROUND` in every shipped arm; a test arm
    /// lowers it, which is the only way a unit test can reach the selection
    /// point at all without building a two-thousand-term ground set.
    pub throttle_min_ground: usize,
    /// How many *deep* deferred candidates one round admits once the throttle
    /// is engaged. `FLOOD_ROUND_ADMISSION_CAP` in every shipped arm. It is
    /// also the pool size below which the slice is returned untouched, so a
    /// test arm has to lower this to reach the selection point too.
    pub round_admission_cap: usize,
    /// What the policy is allowed to know when it judges a candidate.
    /// [`RelevanceCriterion::EqualityOnly`] in every shipped arm, because that
    /// is what the shipped admission classifier knows and an arm that widened
    /// the criterion while also moving a lever would not be measuring either.
    pub criterion: RelevanceCriterion,
    /// Deferred candidates at or below this instantiation generation bypass the
    /// selection point entirely and are admitted in the historical index order.
    /// `FLOOD_EAGER_GENERATION_MAX` in every shipped arm — delaying shallow
    /// candidates was measured to LOSE refuters, so no shipped arm touches it,
    /// and a selection experiment that also changed it would not be measuring
    /// selection. Lowered only by test arms, which is how a fixture reaches the
    /// selection point without first deriving a generation-2 pool.
    pub eager_generation_max: u32,
}

/// The shipped selection policy: every lever off, every threshold the value of
/// the constant it stands in for.
///
/// At module level rather than only as [`RelevancePolicy::SHIPPED`] for the same
/// reason [`ONLINE_QUANTIFIER_LIMITS`] is: `config_registry` names constants,
/// and its coverage scanner reads only scalar and `Duration` types, so a
/// struct-valued governing value has to be a module-level `const` for the
/// registry to be able to point at it at all. It is registered by hand — no gate
/// would have caught its absence.
const SHIPPED_RELEVANCE_POLICY: RelevancePolicy = RelevancePolicy {
    name: "shipped",
    rank_by_residual: false,
    max_residual_width: usize::MAX,
    evict_entailed: false,
    criterion: RelevanceCriterion::EqualityOnly,
    throttle_min_ground: FLOOD_THROTTLE_MIN_GROUND,
    round_admission_cap: FLOOD_ROUND_ADMISSION_CAP,
    eager_generation_max: FLOOD_EAGER_GENERATION_MAX,
};

impl RelevancePolicy {
    /// Today's behaviour: no ranking, no width filter, no eviction.
    pub const SHIPPED: Self = SHIPPED_RELEVANCE_POLICY;

    /// Residual-width ranking only. Admits exactly as many candidates per round
    /// as shipped, and changes only *which*.
    pub const RANKED: Self = Self {
        name: "ranked",
        rank_by_residual: true,
        ..Self::SHIPPED
    };

    /// Ranking plus the width filter: candidates further than
    /// `RELEVANCE_NARROW_RESIDUAL_WIDTH` from a conflict wait.
    pub const NARROW: Self = Self {
        name: "narrow",
        rank_by_residual: true,
        max_residual_width: RELEVANCE_NARROW_RESIDUAL_WIDTH,
        ..Self::SHIPPED
    };

    /// Ranking plus the entailed-instance sweep.
    pub const EVICT: Self = Self {
        name: "evict",
        rank_by_residual: true,
        evict_entailed: true,
        ..Self::SHIPPED
    };

    /// Ranking under the wider criterion: the same ordering as
    /// [`Self::RANKED`], over an evaluator that can value a predicate atom.
    /// Isolates the criterion from every other lever.
    pub const ENTAIL: Self = Self {
        name: "entail",
        rank_by_residual: true,
        criterion: RelevanceCriterion::BooleanUnits,
        ..Self::SHIPPED
    };

    /// The wider criterion plus the width filter — [`Self::NARROW`]'s levers
    /// over [`Self::ENTAIL`]'s evaluator.
    pub const ENTAIL_NARROW: Self = Self {
        name: "entail-narrow",
        rank_by_residual: true,
        max_residual_width: RELEVANCE_NARROW_RESIDUAL_WIDTH,
        criterion: RelevanceCriterion::BooleanUnits,
        ..Self::SHIPPED
    };

    /// Every lever at once, under the shipped criterion.
    pub const FULL: Self = Self {
        name: "full",
        rank_by_residual: true,
        max_residual_width: RELEVANCE_NARROW_RESIDUAL_WIDTH,
        evict_entailed: true,
        ..Self::SHIPPED
    };

    /// The arms `AXEYUM_QINST_RELEVANCE` can name, in the order they are
    /// documented. `relevance_policy_arms_are_distinct_and_named` pins that the
    /// names round-trip and that no two arms are the same value.
    const ARMS: &'static [Self] = &[
        Self::SHIPPED,
        Self::RANKED,
        Self::NARROW,
        Self::EVICT,
        Self::ENTAIL,
        Self::ENTAIL_NARROW,
        Self::FULL,
    ];
}

std::thread_local! {
    /// A per-thread override of the process policy, set by
    /// [`RelevancePolicyGuard`]. The process policy is read once from the
    /// environment, so without this no test could exercise more than one arm.
    static RELEVANCE_POLICY_OVERRIDE: std::cell::Cell<Option<RelevancePolicy>> =
        const { std::cell::Cell::new(None) };
}

/// Forces `policy` on this thread for the lifetime of the guard, restoring the
/// previous setting on drop.
pub struct RelevancePolicyGuard(Option<RelevancePolicy>);

impl RelevancePolicyGuard {
    /// Overrides the process policy on this thread.
    #[must_use]
    pub fn set(policy: RelevancePolicy) -> Self {
        RelevancePolicyGuard(RELEVANCE_POLICY_OVERRIDE.with(|cell| cell.replace(Some(policy))))
    }
}

impl Drop for RelevancePolicyGuard {
    fn drop(&mut self) {
        RELEVANCE_POLICY_OVERRIDE.with(|cell| cell.set(self.0));
    }
}

/// The [`RelevancePolicy`] in force on this thread: a live
/// [`RelevancePolicyGuard`]'s choice, else the process policy resolved once from
/// `AXEYUM_QINST_RELEVANCE`.
///
/// The variable holds an arm name (`AXEYUM_QINST_RELEVANCE=ranked`). An unset or
/// unrecognized value is [`RelevancePolicy::SHIPPED`], so a typo degrades to the
/// shipped selection rather than to an arm nobody chose.
#[must_use]
pub fn relevance_policy() -> RelevancePolicy {
    static RESOLVED: std::sync::OnceLock<RelevancePolicy> = std::sync::OnceLock::new();
    if let Some(policy) = RELEVANCE_POLICY_OVERRIDE.with(std::cell::Cell::get) {
        return policy;
    }
    *RESOLVED.get_or_init(|| {
        parse_relevance_policy(std::env::var("AXEYUM_QINST_RELEVANCE").ok().as_deref())
    })
}

/// The arm `AXEYUM_QINST_RELEVANCE`'s raw value selects.
///
/// Split out of [`relevance_policy`] for the same reason [`parse_ground_budget`]
/// is split out of [`ground_budget`]: the resolver caches in a `OnceLock` over a
/// process-wide variable, so a test that went through it could only ever
/// exercise the arm that process started with.
fn parse_relevance_policy(raw: Option<&str>) -> RelevancePolicy {
    let Some(raw) = raw else {
        return RelevancePolicy::SHIPPED;
    };
    let raw = raw.trim();
    RelevancePolicy::ARMS
        .iter()
        .copied()
        .find(|arm| arm.name.eq_ignore_ascii_case(raw))
        .unwrap_or(RelevancePolicy::SHIPPED)
}

/// What the selection policy actually saw and actually rejected, accumulated
/// over the whole instantiation loop.
///
/// This is a **funnel**, not an agreement tally, and the distinction is the
/// point: a policy arm that never reaches a candidate and a policy arm that
/// reaches every candidate and changes nothing produce identical verdicts, and
/// only `scored` tells them apart. Every A/B reading of an arm must quote
/// `scored` alongside the verdict, and
/// `relevance_funnel_counts_what_the_policy_saw` pins that a selected arm moves
/// it off zero on a real deferred pool.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct RelevanceFunnel {
    /// The [`RelevancePolicy`] arm that produced these counts. Carried on the
    /// reading itself: a funnel sampled off the live board has no other way to
    /// say which arm it is a funnel for.
    pub policy: &'static str,
    /// Deferred candidates the policy computed a residual width for. Zero means
    /// the policy never ran, whatever the verdict was.
    pub scored: usize,
    /// Candidates dropped from a round's slice by `max_residual_width`.
    pub declined_wide: usize,
    /// Candidates dropped because the congruence already makes some literal
    /// true, and the shipped classifier could not say so: it returns `None` on
    /// the first non-equality literal, so on a predicate-carrying clause it
    /// never reaches the true one. This is the only population on which the
    /// shipped "do not admit entailed instances" filter has a hole.
    pub declined_tautology: usize,
    /// Rounds whose admitted slice differs from the one the shipped order would
    /// have produced. Zero with `scored > 0` means the policy ran and agreed.
    pub reordered_rounds: usize,
    /// Candidates the *generator* declined as already entailed, summed over
    /// rounds. This is the shipped "do not admit TRUE instances" filter, which
    /// predates this policy; it is counted here so a reader can see its size
    /// next to the levers that are new.
    pub redundant_at_generation: usize,
    /// Scored candidates the shipped classifier cannot value at all — clauses
    /// carrying a literal that is not an equality, so
    /// `evaluate_equality_clause_with` returns `None` and the candidate is
    /// deferred by default rather than by judgement.
    ///
    /// This is the ceiling on what any congruence-based relevance signal can
    /// ever do here. A candidate in this bucket is not "far from a conflict";
    /// it is a candidate whose remaining literals the equality oracle has no
    /// opinion about, so ranking it against another one is ranking two numbers
    /// that mean nothing.
    pub scored_unclassifiable: usize,
    /// Retained instances the eviction sweep examined.
    pub evict_scanned: usize,
    /// Retained instances the eviction sweep dropped.
    pub evicted: usize,
    /// Narrowest residual seen. Meaningless while `scored == 0`.
    pub residual_min: usize,
    /// Widest residual seen.
    pub residual_max: usize,
}

impl RelevanceFunnel {
    /// An empty funnel labelled with the arm it will count for.
    fn for_policy(policy: RelevancePolicy) -> Self {
        Self {
            policy: policy.name,
            ..Self::default()
        }
    }

    fn observe_residual(&mut self, width: usize) {
        if self.scored == 0 {
            self.residual_min = width;
            self.residual_max = width;
        } else {
            self.residual_min = self.residual_min.min(width);
            self.residual_max = self.residual_max.max(width);
        }
        self.scored += 1;
    }

    /// Publishes the funnel to the live-instruments board, if one is
    /// installed, and prints it under `AXEYUM_QPROBE`.
    ///
    /// Both halves matter and they fail differently. The printed line is lost
    /// when a watchdog kills the process mid-solve, which on this population is
    /// the common case -- 13 of the 32 `UF` losses time out or are killed. The
    /// board survives it, because the sampling thread is not the one that died.
    fn record(&self, ground: usize, sampled: crate::live_instruments::Sampled) {
        crate::live_instruments::publish_live(
            crate::live_instruments::instrument::QINST_RELEVANCE,
            *self,
            sampled,
        );
        if qprobe_enabled() {
            self.report(ground);
        }
    }

    /// The narrowest residual seen, or `"-"` when nothing was scored. Printed
    /// rather than the raw field because the raw field's zero-initialized value
    /// is `0`, and `residual_min=0` reads as "a conflict was in the pool" —
    /// which is exactly the opposite of "the policy never ran".
    fn residual_band(&self) -> String {
        if self.scored == 0 {
            "-".to_owned()
        } else {
            self.residual_min.to_string()
        }
    }

    fn residual_band_max(&self) -> String {
        if self.scored == 0 {
            "-".to_owned()
        } else {
            self.residual_max.to_string()
        }
    }

    fn report(&self, ground: usize) {
        eprintln!(
            "QPROBE relevance policy={} scored={} declined_wide={} reordered_rounds={} \
             declined_tautology={} redundant_at_generation={} unclassifiable={} \
             evict_scanned={} evicted={} residual_min={} residual_max={} ground={ground}",
            self.policy,
            self.scored,
            self.declined_wide,
            self.declined_tautology,
            self.reordered_rounds,
            self.redundant_at_generation,
            self.scored_unclassifiable,
            self.evict_scanned,
            self.evicted,
            self.residual_band(),
            self.residual_band_max(),
        );
    }
}

/// Flood-regime budget for one round's *deferred* (undetermined-clause)
/// admissions; conflict and unit instances stay eager and unbudgeted. The
/// measured flood mechanism (2026-08-01, `AXEYUM_FLOODPROBE` on the UF parity
/// residual): once a round had no conflict/unit traffic the loop dumped the
/// WHOLE deferred pool — geometric pools of 34 -> 57 -> 129 -> ... -> 5957
/// candidates per round — reaching [`MAX_GROUND_TERMS`] around round 9-15
/// with almost entirely inert traffic (`dl_copy_invariant_19_2`: 8164 of
/// 8166 admitted instances still undetermined at the cap, 8080 of them
/// derived-from-derived). Above this budget the pool is admitted in ascending
/// instantiation-generation order (Z3 `qi_queue.cpp` cost
/// `(+ weight generation)`), `FLOOD_ROUND_ADMISSION_CAP` per round, so
/// shallow-derivation instances flow while deep derived noise waits — it is
/// re-materialized and re-classified (possibly as a conflict by then) on
/// every later round, never dropped. Pools at or under the budget keep the
/// historical admit-everything behavior byte-identical. Budgeting the UNIT
/// pool the same way was measured net-negative (three ~3s unit-heavy
/// refuters lost, no unit-flood file won) and reverted.
const FLOOD_ROUND_ADMISSION_CAP: usize = 256;

/// Z3's `qi.eager_threshold` analogue on the generation axis: deferred
/// instances at or under this generation are admitted eagerly even in the
/// flood regime — delaying them was measured to LOSE refuters main wins by
/// dumping the pool fast (`x2015..1276224`: an early 418-candidate deferred
/// dump carries the refutation; capping it to 256 turned a 4s unsat into
/// unknown). Only deeper-derived traffic waits for the budget.
const FLOOD_EAGER_GENERATION_MAX: u32 = 1;

/// The deferred throttle engages only once the accumulated ground set is at
/// least this large — below it every release behaves exactly like the
/// historical dump-everything admission. Early dumps are cheap and often
/// carry the refutation outright (`uf.1001519`: a ~7000-candidate release at
/// ground=1150 is what main refutes from in 4.4s; throttling its deep tail
/// changed WHICH instances filled the 8192 cap and lost the file). Flood
/// prevention only needs to act when the cap is actually at risk.
const FLOOD_THROTTLE_MIN_GROUND: usize = 2048;

/// The generation-layered final-check lever engages only when the accumulated
/// ground set is at least this large (the measured wall: a final check over
/// 8192 conjuncts burned 26.7s on `uf.1158058` and returned unknown).
const FLOOD_FINAL_SUBSET_CHECK_MIN_GROUND: usize = 2048;

/// Generation ceiling for the subset-first final refutation check: sources
/// (generation 0) plus instances derived purely from source terms.
const FLOOD_FINAL_SUBSET_MAX_GENERATION: u32 = 1;

/// Dated lever, 2026-09-16 (ADR-2133), **OFF in the shipped configuration**:
/// the generation LADDER for the final refutation check.
///
/// The shipped final check is one flat refutation over the whole accumulated
/// ground set, with a single shallow pre-check at generation
/// [`FLOOD_FINAL_SUBSET_MAX_GENERATION`] taken only when the set is already
/// [`FLOOD_FINAL_SUBSET_CHECK_MIN_GROUND`] terms or larger. Measured on
/// ADR-2113's 53 reference-minimal UFLIA cores
/// (`bench-results/quant-instance-select-20260916/`): the dumped ground sets
/// have a **median of 1061** terms, so that pre-check does not run on **26 of
/// 37** of them, and when it does run it admits **69.5 %** of the terms — a
/// weak reduction — while z3's own refutation needs generation **>= 3 on 25 of
/// 53** cores.
///
/// The ladder instead tries `gen <= 0`, `gen <= 1`, … in ascending order,
/// stopping at the first `unsat`, and falls through to the unchanged full
/// check when no layer refutes.
///
/// # Why this cannot produce a wrong verdict, in either direction
///
/// Every layer is a SUBSET of the conjunction the full check would take, and
/// every member of that conjunction is either an original assertion or an
/// admitted instance of an asserted universal. A subset being `unsat` therefore
/// refutes the whole conjunction — the ladder is **strictly additive**: it can
/// turn an `unknown` into an `unsat` and nothing else. It never claims `sat`
/// (a non-`unsat` layer is discarded, not believed), and it never replaces the
/// full check — a ladder that exhausts its budget falls through to it. So the
/// soundness-negative fixture for this lever is not "a `sat` claimed too early"
/// but "a layer's non-`unsat` swallowed the full check"; see
/// `tests/quant_generation_ladder.rs`.
const GENERATION_LADDER_LEVEL: usize = 0;

/// Generation ceiling for the ladder: it builds at most this many layers above
/// generation 0, whatever the ground set's depth. `4` covers every generation
/// present in the measured dumps (max observed: 4).
const GENERATION_LADDER_MAX_GENERATION: u32 = 4;

/// The whole ladder runs under `remaining / this` of the shared budget, split
/// across its layers, so turning the lever on costs no more wall clock before
/// the full check than the shipped single-layer pre-check already could.
const GENERATION_LADDER_BUDGET_DIVISOR: u32 = 4;

axeyum_ir::cap_lever! {
    /// The process-wide generation-ladder level: [`GENERATION_LADDER_LEVEL`],
    /// or `AXEYUM_QINST_GEN_LADDER`.
    ///
    /// `0` is the shipped behaviour, byte for byte — the single
    /// `FLOOD_FINAL_SUBSET_MAX_GENERATION` pre-check. `1` engages the ladder.
    ///
    /// Read through [`generation_ladder_level`], never directly — a live
    /// [`GenerationLadderGuard`] outranks it.
    fn process_generation_ladder_level() -> usize =
        "AXEYUM_QINST_GEN_LADDER" or GENERATION_LADDER_LEVEL;
}

std::thread_local! {
    /// A per-thread override of the process generation-ladder level, set by
    /// [`GenerationLadderGuard`]. Same reason and same shape as
    /// [`GROUND_SESSION_OVERRIDE`]: the process level resolves ONCE into a
    /// `OnceLock`, so without this no test in a process could exercise both
    /// arms, and a lever whose ON arm is reachable only by re-launching the
    /// binary has no in-process soundness test at all.
    static GENERATION_LADDER_OVERRIDE: std::cell::Cell<Option<usize>> =
        const { std::cell::Cell::new(None) };
}

/// Forces a generation-ladder level on this thread for the guard's lifetime,
/// restoring the previous setting on drop.
///
/// **It does not cross a thread boundary**, and `smtcomp_cli` solves on a
/// watchdog worker thread — so an A/B must use `AXEYUM_QINST_GEN_LADDER`, not
/// this guard.
pub struct GenerationLadderGuard(Option<usize>);

impl GenerationLadderGuard {
    /// Overrides the process level on this thread.
    #[must_use]
    pub fn set(level: usize) -> Self {
        GenerationLadderGuard(GENERATION_LADDER_OVERRIDE.with(|cell| cell.replace(Some(level))))
    }
}

impl Drop for GenerationLadderGuard {
    fn drop(&mut self) {
        GENERATION_LADDER_OVERRIDE.with(|cell| cell.set(self.0));
    }
}

/// The generation-ladder level in force on this thread: a live
/// [`GenerationLadderGuard`]'s choice, else the process level.
fn generation_ladder_level() -> usize {
    if let Some(level) = GENERATION_LADDER_OVERRIDE.with(std::cell::Cell::get) {
        return level;
    }
    process_generation_ladder_level()
}

/// Whether the generation ladder is engaged on this run.
fn generation_ladder_enabled() -> bool {
    generation_ladder_level() >= 1
}

/// Internal tuple-join cap per retained matching round. This prevents a
/// multi-pattern Cartesian product from allocating beyond the solver's own
/// accumulated-ground budget. The public one-shot witness API remains complete.
///
/// The SHIPPED value. Use sites read [`GroundBudget::join_ceiling`]; this
/// constant is what the shipped arm must equal, pinned by
/// `shipped_ground_budget_is_the_scaled_shipped_ceiling`.
const MAX_JOINED_SUBSTITUTIONS_PER_ROUND: usize = MAX_GROUND_TERMS;

/// Slice-3 lazy-discovery caps. These are LIVE in the shipped configuration:
/// discovery is gated on `AXEYUM_NESTED_QUANT`, whose default is ON, so only an
/// explicit `AXEYUM_NESTED_QUANT=0` makes them zero-effect. Discovery adds
/// *formulas*, not just terms, so it is
/// budgeted separately from the ground ceiling: a registration whose join
/// emits ten thousand tuples must not convert the whole budget into positive
/// replacements before the ordinary schedules get a round.
const MAX_POSITIVE_TUPLES_PER_ROUND: usize = 256;
/// Total positive replacements admitted or promoted over one attempt.
const MAX_POSITIVE_INSTANCES: usize = 4096;
/// Registrations discovered inside admitted formulas, over one attempt.
const MAX_DISCOVERED_REGISTRATIONS: usize = 256;
/// Universals promoted from a positive replacement that kept binders.
const MAX_PROMOTED_UNIVERSALS: usize = 64;
/// Matcher rebuilds triggered by discovery. A rebuild re-compiles patterns and
/// re-ingests the ground set, so the count is what bounds discovery's overhead.
const MAX_DISCOVERY_REBUILDS: usize = 8;

/// Deterministic retained-CDCL(T) admission caps (ADR-0119). Exceeding one
/// disables only the accelerator; the established fresh-QF route remains live.
const ONLINE_QUANTIFIER_LIMITS: OnlineQuantifierLimits = OnlineQuantifierLimits {
    variables: 65_536,
    clauses: 262_144,
    literals: 262_144,
};

/// Candidate equalities are a bounded search hint, never a proof premise
/// (ADR-0120). Exceeding either cap declines scoped candidate matching only.
const MAX_CANDIDATE_EQUALITIES: usize = 4096;
const MAX_CANDIDATE_APPLICATIONS: usize = 16_384;

/// Term-invention caps for the **term-starved** fixpoint class (measured on
/// the scored UF corpus, e.g. `Arrow_Order/uf.616692`: the loop reaches its
/// instantiation fixpoint in *microseconds* with `ground=2` because no ground
/// application of any trigger's function exists — every application in the
/// file sits under a binder, so e-matching has nothing to match and no
/// selection policy can help; the terms a refutation needs must be BUILT,
/// not found). Invention substitutes seed constants (free symbols anywhere
/// in the assertions, including Skolem constants inside universal bodies,
/// plus ground application terms the e-graph already holds) into the
/// compiled triggers, staged by digit-sum depth, and seeds the resulting
/// ground terms into the **matcher's e-graph only** — never into the
/// asserted ground set — so it asserts no facts and merges no classes.
/// Instances found by matching invented terms flow through the unchanged
/// [`QuantifierInstanceCertificate`] admission gate, so invention adds no
/// trust surface.
const MAX_INVENTED_TERMS_TOTAL: usize = 2048;
/// New invented terms per fixpoint step (across all patterns). Deliberately
/// small: one 64-term step measured on `Arrow_Order/uf.616692` blasted the
/// joined-instance admission from 2 to 4098 ground terms in a single round,
/// drowning the (about nine) refuting instances; small steps keep each
/// admission wave small and the interleaved ground checks meaningful.
const MAX_INVENTED_TERMS_PER_STEP: usize = 32;
/// New invented terms per pattern per fixpoint step.
const MAX_INVENTED_TERMS_PER_PATTERN_STEP: usize = 4;
/// Enumerated (visited) seed tuples per pattern per fixpoint step; bounds the
/// re-enumeration cost on wide prefixes independently of how many tuples are
/// new.
const MAX_INVENTION_TUPLE_VISITS_PER_PATTERN_STEP: usize = 512;
/// Seed terms considered per sort (constants first, then existing ground
/// application representatives, both in deterministic term order).
const MAX_INVENTION_SEEDS_PER_SORT: usize = 12;
/// Invention runs only while the accumulated ground set is comfortably below
/// [`MAX_GROUND_TERMS`]: the flood class (fixpoint-free files that drive
/// ground to the cap) must not gain extra term traffic from this route.
///
/// The SHIPPED value. Use sites read [`GroundBudget::invention_ceiling`]; this
/// constant is what the shipped arm must equal, pinned by
/// `shipped_ground_budget_is_the_scaled_shipped_ceiling`.
const INVENTION_GROUND_CEILING: usize = MAX_GROUND_TERMS / 2;
/// Direct staged instances for universals the matching/join schedules starve
/// completely (measured on `Arrow_Order/uf.616692`: the 4-var universal's
/// 9^4 cartesian consumes the whole shared per-round join budget every
/// round, so the 6-var universal the refutation actually needs emitted ZERO
/// tuples across 12 rounds — `starved_joins=12, admitted=0`). Only
/// universals with no admitted instance at an invention step get direct
/// tuples, each flowing through the unchanged certificate admission gate.
const MAX_DIRECT_INSTANCES_TOTAL: usize = 1024;
const MAX_DIRECT_INSTANCES_PER_UNIVERSAL_STEP: usize = 8;
const MAX_DIRECT_TUPLE_VISITS_PER_UNIVERSAL_STEP: usize = 512;

/// The name prefix `quant_skolemize::fresh_skolem` gives a Skolem **function**
/// (arity > 0). Its constant sibling is `!qsk_`; only the function matters
/// here, because a Skolem constant is already a ground term the e-graph holds.
const SKOLEM_FUNCTION_PREFIX: &str = "!qskf_";

/// Skolem-application **priming**: one bounded pass, run ONCE before the
/// instantiation loop's first round, that instantiates every active universal
/// whose body applies a Skolem function to its own bound variables.
///
/// # Why this exists, and why it is not the invention route
///
/// `does-the-required-instance-enter-our-egraph-2026-09-10.md` measured, on the
/// 32-file `UF` parity-loss slice, that on **10 of 16 attributable files the
/// term z3 instantiates on is never built by us** — while **66 of the 71
/// arguments (93%) of those absent terms are already in our ground set**. Two
/// facts held with zero exceptions across all 16 files: every required term
/// containing no Skolem symbol is PRESENT, and **every absent term contains a
/// Skolem symbol** (22 of 25 a Skolem *function* applied to a compound or
/// ground argument). So the gap is one function application wide, and it is at
/// exactly one syntactic place.
///
/// The existing term-invention route ([`MAX_INVENTED_TERMS_TOTAL`],
/// [`MAX_DIRECT_INSTANCES_TOTAL`]) is the machinery for building rather than
/// finding terms, and it does not run on this class: it sits inside the loop's
/// `if admitted.is_empty()` starvation arm, and — measured 2026-09-10 — every
/// flooded file reaches that arm only at a CAP-INDUCED fixpoint with
/// `ground=8192`, where [`GroundBudget::invention_ceiling`] (4096) then blocks
/// it. Priming is therefore placed **before** the loop: at that point ground is
/// the source assertions, no flood has happened, and eligibility is a syntactic
/// property of the universals rather than of the round.
///
/// # Trust
///
/// Every primed instance goes through the unchanged
/// [`QuantifierInstanceCertificate`] gate in [`admit_generated_ground`], the
/// same check a matched instance passes. This route can only add facts the
/// universals already entail; it adds no trust surface.
///
/// # THE SHIPPED ARM IS OFF, AND THIS IS THE MEASUREMENT THAT PUT IT THERE
///
/// [`building-the-skolem-application-2026-09-10.md`] ran the A/B at
/// [`SKOLEM_PRIME_MEASURED_ARM`] on both `UF` populations, one binary, both
/// arms, `taskset -c 0-7`, 24 s:
///
/// - **The construction gap closes.** On `Hoare/uf.966336` — Q2's sharpest
///   reproducer — the pass builds `(f18 f29 (!qskf_35 !sk_1 !sk_0))`, the exact
///   chain link Q2 measured as absent, and Q2's stated observable "zero
///   applications of any `!qskf_` symbol to `(f19 (f20 f29) f28)`" moves from
///   **0 to 1**. The OFF arm on the same binary still has zero.
/// - **The verdict does not move.** The 32-file loss slice decides **1 of 32**
///   in both arms: gained `[]`, lost `[]`.
/// - **It costs a win.** `Arrow_Order/uf.558544`, run isolated on one binary at
///   one moment: OFF `unsat` in 3.6 s, ON `unknown` at the 24 s budget.
///
/// So construction was **not** the binding constraint, and paying for it is
/// strictly negative. The pass is retained at `0` so the question can be
/// re-asked in one environment variable rather than in a patch — the same
/// reason [`GroundBudget`] is an object — and so the answer sits next to the
/// number instead of only in a note.
const SKOLEM_PRIME_SHIPPED: usize = 0;
/// The budget the 2026-09-10 A/B ran at. Referenced by the arm's own tests and
/// by anyone re-running it; the loop reads [`skolem_prime_budget`].
///
/// Unused outside `cfg(test)` **by design**: the shipped arm is
/// [`SKOLEM_PRIME_SHIPPED`], and this constant exists so the measured arm has a
/// name in the source rather than only in a note. Deleting it would delete the
/// only in-tree record of which value the A/B ran.
#[allow(dead_code, reason = "names the measured arm; the shipped arm is 0")]
const SKOLEM_PRIME_MEASURED_ARM: usize = 512;
/// Primed instances one universal may contribute in the single pass. Small on
/// purpose: the point is the all-Skolem-first tuple and its near neighbours,
/// not a cartesian product.
const SKOLEM_PRIME_INSTANCES_PER_UNIVERSAL: usize = 4;
/// Tuple visits one universal may spend before the pass moves on.
const SKOLEM_PRIME_TUPLE_VISITS_PER_UNIVERSAL: usize = 256;

std::thread_local! {
    /// Per-thread override of the process-wide priming budget, set by
    /// [`SkolemPrimeGuard`]. The process value is resolved once from the
    /// environment, so without this no test could exercise more than one arm.
    static SKOLEM_PRIME_OVERRIDE: std::cell::Cell<Option<usize>> =
        const { std::cell::Cell::new(None) };
}

/// Forces a Skolem-priming budget on this thread for the guard's lifetime.
pub struct SkolemPrimeGuard(Option<usize>);

impl SkolemPrimeGuard {
    /// Overrides the process budget on this thread. `0` disables priming.
    #[must_use]
    pub fn set(budget: usize) -> Self {
        SkolemPrimeGuard(SKOLEM_PRIME_OVERRIDE.with(|cell| cell.replace(Some(budget))))
    }
}

impl Drop for SkolemPrimeGuard {
    fn drop(&mut self) {
        SKOLEM_PRIME_OVERRIDE.with(|cell| cell.set(self.0));
    }
}

/// Total primed instances in force on this thread: a live [`SkolemPrimeGuard`]'s
/// choice, else the process value resolved once from
/// `AXEYUM_QINST_SKOLEM_PRIME`.
///
/// The variable holds a decimal total; `AXEYUM_QINST_SKOLEM_PRIME=512` is the
/// arm the 2026-09-10 A/B ran. An unset or unparseable value is
/// `SKOLEM_PRIME_SHIPPED` (`0`, the pass off), so a typo degrades to the
/// shipped behaviour rather than to a budget nobody chose — and in particular a
/// typo cannot silently turn on a route measured to cost a win.
#[must_use]
pub fn skolem_prime_budget() -> usize {
    static RESOLVED: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    if let Some(budget) = SKOLEM_PRIME_OVERRIDE.with(std::cell::Cell::get) {
        return budget;
    }
    *RESOLVED.get_or_init(|| {
        parse_skolem_prime_budget(std::env::var("AXEYUM_QINST_SKOLEM_PRIME").ok().as_deref())
    })
}

/// The budget `AXEYUM_QINST_SKOLEM_PRIME`'s raw value selects.
///
/// Split out of [`skolem_prime_budget`] for the same reason
/// [`parse_ground_budget`] is: the resolver caches in a `OnceLock` over a
/// process-wide variable, so a test going through it could only ever exercise
/// the arm the process started with.
fn parse_skolem_prime_budget(raw: Option<&str>) -> usize {
    match raw.map(str::trim) {
        Some(text) => text.parse::<usize>().unwrap_or(SKOLEM_PRIME_SHIPPED),
        None => SKOLEM_PRIME_SHIPPED,
    }
}

/// Tries to refute a (possibly quantified) conjunction by **e-matching
/// instantiation on the e-graph** (Track 2, P2.6): it separates the ground
/// assertions from the universals, and repeatedly instantiates each universal over
/// the current ground terms ([`instantiate_forall_via_egraph`]), adds the fresh
/// instances, and re-checks the ground set with [`check_auto`] — until the ground
/// set is `unsat` (⇒ the original is `unsat`, since the universals entail every
/// instance), a round adds no new instance (instantiation fixpoint), or the round
/// budget is exhausted.
///
/// **Sound, incomplete:** a ground `unsat` is a real refutation; otherwise the
/// result is `unknown` (e-matching may simply not have found the refuting
/// instance). Quantifier-free inputs go straight to [`check_auto`].
///
/// # Errors
///
/// Propagates any [`SolverError`] from the ground solver.
pub fn prove_quantified_unsat_via_egraph(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<CheckResult, SolverError> {
    let mut certificate = None;
    prove_quantified_unsat_via_egraph_with_instances(arena, assertions, config, &mut certificate)
}

/// As [`prove_quantified_unsat_via_egraph`], additionally reporting the
/// instances that justified an `unsat`.
///
/// On `Ok(CheckResult::Unsat)` `certificate` holds the checked
/// [`QuantifierGroundDerivation`]s **when the refutation is exactly "the
/// caller's assertions plus checked instances"**, and `None` otherwise — a
/// refutation reached by a sub-routine's own argument, or one whose anchor is a
/// rewrite of the caller's list, is not described by them and is not claimed.
/// `None` is therefore normal and never an error; it simply leaves the result
/// uncertified, exactly as before this existed.
///
/// These derivations name the **producing arena's** terms and are not yet
/// portable evidence; `quant_instance_set_cert::portable_certificate` turns them
/// into a
/// [`QuantifierInstanceSetCertificate`](crate::quant_instance_set_cert::QuantifierInstanceSetCertificate),
/// or declines.
///
/// # Errors
///
/// Propagates any [`SolverError`] from the ground solver.
pub fn prove_quantified_unsat_via_egraph_with_instances(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    certificate: &mut Option<Vec<QuantifierGroundDerivation>>,
) -> Result<CheckResult, SolverError> {
    prove_quantified_unsat_with_derivations(arena, assertions, config, certificate, false)
}

/// Search only when the initial ground set can be replayed from the anchor.
pub(crate) fn prove_quantified_unsat_for_portable_instances(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    certificate: &mut Option<Vec<QuantifierGroundDerivation>>,
) -> Result<CheckResult, SolverError> {
    prove_quantified_unsat_with_derivations(arena, assertions, config, certificate, true)
}

fn prove_quantified_unsat_with_derivations(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    certificate: &mut Option<Vec<QuantifierGroundDerivation>>,
    require_portable_ground: bool,
) -> Result<CheckResult, SolverError> {
    let start = Instant::now();
    let deadline = config.timeout.and_then(|timeout| start.checked_add(timeout));
    if deadline.is_some_and(|deadline| Instant::now() >= deadline) {
        return Ok(egraph_timeout(InstantiationTimeoutSite::Admission));
    }
    // Split independent universal conjuncts to reduce the binder width paid
    // by scheduling, trigger covers and tuple enumeration.
    let extraction = if crate::quant_skolemize::nested_quantifiers_enabled() {
        extract_nested_universals(arena, assertions)
    } else {
        UniversalExtraction {
            assertions: split_universal_conjunctions(arena, assertions),
            nested: Vec::new(),
        }
    };
    if require_portable_ground && extraction.assertions != assertions {
        let asserted: HashSet<_> = assertions.iter().copied().collect();
        if extraction.assertions.iter().any(|&term| {
            !asserted.contains(&term)
                && !matches!(arena.node(term), TermNode::App { op: Op::Forall(_), .. })
        }) {
            // The initial ground set stores no derivations. Admission already
            // marks these terms seen, so none receives an instance derivation
            // later, and eviction only removes terms with such derivations.
            crate::auto::qtrace("evidence-quant-instances", start, "unbound initial ground");
            return Ok(CheckResult::Unknown(UnknownReason::new(
                UnknownKind::Incomplete,
                "quantifier instance evidence cannot replay an extracted ground assertion",
            )));
        }
    }
    prove_quantified_unsat_via_egraph_impl(
        arena,
        &extraction.assertions,
        &extraction.nested,
        config,
        deadline,
        true,
        true,
        &mut QuantifierLoopStats::default(),
        assertions,
        certificate,
    )
}

/// One universal occurring at a position the assertion set does **not** entail
/// standalone — under a disjunction, so `∀x⃗. body` is not itself a consequence.
///
/// It is registered in the driver (own binder prefix, own body, own triggers
/// derived from that body) so matching state exists for it, but no instance of it
/// is ever admitted to the ground set on its own: `A ∨ (∀y. B(y))` does not
/// entail `B(t)`.
///
/// What **is** entailed — and what slice 3 admits — is the *enclosing formula
/// with the universal replaced by its instance*: `A ∨ (∀y. B(y)) ⊨ A ∨ B(t)`,
/// because the universal sits at a positive (monotone) position of an NNF
/// formula. That replacement needs the enclosing formula and the exact position,
/// which [`PositiveContext`] carries.
#[derive(Debug, Clone)]
struct NestedRegistration {
    /// Synthesized `∀vars. body`, for identity and tracing only. Never asserted.
    quantifier: TermId,
    vars: Vec<SymbolId>,
    body: TermId,
    /// The positive-position replacement context, when the universal is reachable
    /// from its owner's matrix through `and`/`or` arguments only. `None` when a
    /// binder sits on the path (see [`PositiveContext`]) — such a registration
    /// stays inert exactly as in slice 2.
    context: Option<PositiveContext>,
    /// Why `context` is `None`, when it is (ADR-2149). `None` exactly when
    /// `context` is `Some`. Recorded at registration so the drop at the join
    /// (`inactive_dropped`) can be attributed to the FIRST refusal on the
    /// path rather than reported as one undifferentiated bucket.
    inert: Option<InertReason>,
}

/// The first reason a nested universal's path lost its positive-position
/// tracking, i.e. why a [`NestedRegistration`] carries no [`PositiveContext`]
/// (ADR-2149).
///
/// These are the three causes `collect_nested_registrations_rec` has, and they
/// have three different remedies, which is why `inactive_dropped` is split by
/// them:
///
/// * [`CrossedBinder`](Self::CrossedBinder) — the path entered another
///   universal's BODY below the owner's own prefix. A replacement here is
///   unsound in general (see [`PositiveContext`]), and the sound route is the
///   reference solvers': the enclosing universal is instantiated first, the
///   instance is scanned, and the inner universal is re-registered against the
///   instance as owner ([`NestedDiscovery::scan`]).
/// * [`Negative`](Self::Negative) — the path arrived at a tracked NEGATIVE
///   position. The universal is effectively existential there; nothing to do.
/// * [`Untracked`](Self::Untracked) — the path took a connective step
///   [`positive_path_step`] refuses at the level in force: everything but
///   `and`/`or` at level 0; the `ite` condition and boolean `=`/`xor` at any
///   level. ADR-2120's lever is what widens this class.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum InertReason {
    CrossedBinder,
    Negative,
    Untracked,
}

/// The polarity bookkeeping of one path in `collect_nested_registrations_rec`:
/// a tracked polarity, or the first reason tracking was lost. Loss is sticky,
/// and the FIRST cause wins, so a binder crossed under a refused connective is
/// attributed to the connective and a connective under a crossed binder to the
/// binder — the attribution names the outermost obstacle, which is the one a
/// remedy has to remove first.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PathTracking {
    Polarity(bool),
    Lost(InertReason),
}

impl PathTracking {
    /// The registration fields for a universal reached at this tracking state.
    fn registration_context(
        self,
        owner: TermId,
        path: &[u32],
    ) -> (Option<PositiveContext>, Option<InertReason>) {
        match self {
            Self::Polarity(true) => (
                Some(PositiveContext {
                    owner,
                    path: path.to_vec(),
                }),
                None,
            ),
            Self::Polarity(false) => (None, Some(InertReason::Negative)),
            Self::Lost(reason) => (None, Some(reason)),
        }
    }

    /// One argument step through `op`, at `index` of `arity`, at `level`.
    fn step(self, op: &Op, arity: usize, index: usize, level: usize) -> Self {
        match self {
            Self::Polarity(polarity) => positive_path_step(op, arity, index, polarity, level)
                .map_or(Self::Lost(InertReason::Untracked), Self::Polarity),
            lost @ Self::Lost(_) => lost,
        }
    }
}

/// Where a [`NestedRegistration`] sits inside a formula that is already trusted
/// (an original assertion, or a ground term admitted with a checked derivation).
///
/// `owner` is `∀outer⃗. matrix`; `path` is the sequence of argument indices from
/// `matrix` down to the registered `forall` node. **Every step is a `BoolAnd` or
/// `BoolOr` argument** — never a `Forall` body, and never a negation, an
/// implication, an `ite`, or a boolean `=`/`xor`. Two consequences, both
/// load-bearing for soundness:
///
/// * `and`/`or` are monotone, so a path made only of them lands on a positive
///   position of a formula that is asserted true, and replacing the subformula
///   there by anything it implies keeps the owner's truth: `∀y.B(y) → B(t)`,
///   hence `owner ⊨ owner[∀y.B(y) := B(t)]`. This does not depend on the input
///   being in NNF — the whitelist is what establishes monotonicity, so a
///   negation anywhere off the path is irrelevant.
/// * Forbidding `Forall` steps is not conservatism, it blocks a real unsoundness:
///   in `A ∨ ∀u.(B(u) ∨ ∀y.Q(u,y))` a positive replacement that also substituted
///   `u := c` would yield `A ∨ ∀u.(B(u) ∨ Q(c,d))`, which the original does *not*
///   entail (it only entails the `u := c` instance of that disjunct).
#[derive(Debug, Clone)]
struct PositiveContext {
    owner: TermId,
    path: Vec<u32>,
}

/// The nesting-aware decomposition of an assertion list.
#[derive(Debug, Default)]
struct UniversalExtraction {
    /// Assertions that are logically **equivalent** to the input list: the
    /// conjunctive skeleton is flattened and each universal chain is re-attached
    /// over only the binders its body actually uses. These are the loop's trust
    /// anchor exactly as the split assertions already are — instance certificates
    /// bind to them syntactically.
    assertions: Vec<TermId>,
    /// Universals in non-entailed positions (see [`NestedRegistration`]).
    nested: Vec<NestedRegistration>,
}

/// Decomposes each assertion along its **conjunctive** skeleton (top-level
/// `forall` chains and `and` spines), emitting one assertion per leaf with a
/// minimized binder prefix, and registering every universal found in a
/// non-entailed position.
///
/// Only conjunctive descent is used, so every emitted assertion is entailed by
/// (in fact equivalent to) the input:
/// `∀x⃗.(A ∧ B) ⟺ (∀x⃗. A) ∧ (∀x⃗. B)`, and dropping a binder the body does not
/// mention is vacuous. Any arena failure abandons that assertion's decomposition
/// and keeps the original untouched.
fn extract_nested_universals(arena: &mut TermArena, assertions: &[TermId]) -> UniversalExtraction {
    let mut out = UniversalExtraction::default();
    for &assertion in assertions {
        let mut local = UniversalExtraction::default();
        let mut prefix = Vec::new();
        if extract_entailed(arena, assertion, &mut prefix, &mut local) {
            out.assertions.append(&mut local.assertions);
            out.nested.append(&mut local.nested);
        } else {
            out.assertions.push(assertion);
        }
    }
    out
}

/// How many nested universals of `assertions` are registered WITH a
/// [`PositiveContext`] at the positive-path level in force on this thread.
///
/// This exists because the lever's effect is otherwise unobservable from
/// outside: a registration without a context is still compiled and still
/// matched, and its tuples are dropped after the join — so an instance count, a
/// witness-tuple count and a verdict are all identical between the two arms on a
/// query the widening reaches but does not decide. A lever whose ON arm cannot
/// be distinguished from its OFF arm by any public observable has no in-process
/// test, and its A/B cannot be self-checked; `quantifier_positive_path.rs` reads
/// this and would otherwise be asserting nothing.
///
/// It runs the same extraction the loop runs, so it reports the registrations
/// the loop would actually hold, not a re-derivation of them.
#[must_use]
pub fn positive_context_registrations(arena: &mut TermArena, assertions: &[TermId]) -> usize {
    extract_nested_universals(arena, assertions)
        .nested
        .iter()
        .filter(|registration| registration.context.is_some())
        .count()
}

/// Conjunctive descent; returns `false` if the arena refused a rebuild, in which
/// case the caller keeps the original assertion.
fn extract_entailed(
    arena: &mut TermArena,
    term: TermId,
    prefix: &mut Vec<SymbolId>,
    out: &mut UniversalExtraction,
) -> bool {
    if let Some((var, body)) = as_forall(arena, term) {
        prefix.push(var);
        let ok = extract_entailed(arena, body, prefix, out);
        prefix.pop();
        return ok;
    }
    if let TermNode::App {
        op: Op::BoolAnd,
        args,
    } = arena.node(term)
    {
        let args = args.clone();
        return args
            .into_iter()
            .all(|arg| extract_entailed(arena, arg, prefix, out));
    }
    // A leaf of the conjunctive skeleton. Universals inside it (necessarily under
    // a disjunction or another non-conjunctive connective) are registered, not
    // asserted.
    let used = used_prefix(arena, term, prefix);
    let Some(wrapped) = wrap_foralls(arena, term, &used) else {
        return false;
    };
    // The owner of every registration below is the emitted leaf assertion, so
    // the positive-replacement certificate names a formula the checker already
    // trusts. `used` is exactly the prefix `wrapped` re-attaches, and `term` is
    // its matrix — so paths are rooted at `term`.
    collect_nested_registrations(
        arena,
        term,
        &mut prefix.clone(),
        wrapped,
        &mut Vec::new(),
        Some(true),
        &mut out.nested,
    );
    out.assertions.push(wrapped);
    true
}

/// Registers every universal reachable inside a non-conjunctive leaf.
///
/// `path` accumulates the argument indices walked from `owner`'s matrix, and
/// `polarity` is the position it has reached: `Some(true)` positive (the
/// positive replacement of [`PositiveContext`] applies), `Some(false)` negative,
/// `None` untracked. `None` is sticky, and entering a `forall` body forces it
/// for that whole subtree -- the deeper registrations are recorded without a
/// context, inert as in slice 2. Which steps keep tracking is
/// [`positive_path_step`], and how far it tracks is [`POSITIVE_PATH_LEVEL`].
fn collect_nested_registrations(
    arena: &mut TermArena,
    term: TermId,
    prefix: &mut Vec<SymbolId>,
    owner: TermId,
    path: &mut Vec<u32>,
    polarity: Option<bool>,
    out: &mut Vec<NestedRegistration>,
) {
    let mut scan = NestedRegistrationScan {
        owner,
        out,
        has_forall: HashMap::new(),
    };
    // A caller passing `None` starts the walk already untracked; that is a
    // connective-class loss (no binder has been crossed yet), so it lands in
    // `Untracked` rather than in the crossed-binder split.
    let tracking = polarity.map_or(
        PathTracking::Lost(InertReason::Untracked),
        PathTracking::Polarity,
    );
    collect_nested_registrations_rec(arena, term, prefix, path, tracking, &mut scan);
}

/// The parts of a [`collect_nested_registrations`] walk that do not change as it
/// descends: the owner every registration is rooted at, the registration sink,
/// and the quantifier-reachability memo that keeps the walk affordable.
struct NestedRegistrationScan<'a> {
    owner: TermId,
    out: &'a mut Vec<NestedRegistration>,
    /// `term` → does its subterm contain a `Forall` node at all?
    has_forall: HashMap<TermId, bool>,
}

/// Does `term`'s subterm contain a `Forall` node anywhere?
///
/// Memoized over the arena DAG, so this costs one visit per *node* rather than
/// one per *path*. The memo cannot go stale: an interned term's node and
/// arguments are fixed at creation, so growing the arena (which the caller does,
/// through `wrap_foralls`) adds new terms without changing the answer for any
/// term already recorded.
fn subterm_has_forall(arena: &TermArena, term: TermId, memo: &mut HashMap<TermId, bool>) -> bool {
    if let Some(&known) = memo.get(&term) {
        return known;
    }
    let value = match arena.node(term) {
        TermNode::App { op, args } => {
            matches!(op, Op::Forall(_))
                || args.iter().any(|&arg| subterm_has_forall(arena, arg, memo))
        }
        _ => false,
    };
    memo.insert(term, value);
    value
}

fn collect_nested_registrations_rec(
    arena: &mut TermArena,
    term: TermId,
    prefix: &mut Vec<SymbolId>,
    path: &mut Vec<u32>,
    tracking: PathTracking,
    scan: &mut NestedRegistrationScan<'_>,
) {
    // The arena is a shared DAG, and this walk is indexed by *position* (`path`),
    // so it must visit each occurrence — it cannot be memoized on `term` alone.
    // What it can do is refuse to enter a subterm that has no `Forall` in it:
    // every effect below (the `out.push`, and the `wrap_foralls` arena write) is
    // reached only through the `Forall` arm, so such a subterm is walked purely
    // to produce nothing. Without this guard the tree unfolding of a shared DAG
    // is exponential — measured on the QF_BVFP file
    // `bitwuzla-regress-clean/solver__fp__Float-no-simp3-main.smt2`, a quantifier-
    // FREE query whose ~3,000-node arena kept `produce_evidence` here for 300 s
    // without returning, at flat RSS and a flat 136 kB stack: the signature of
    // re-walking shared subterms, not of deep recursion or allocation. This is
    // the same defect as `contains_quantifier` and `lower_derived_bv` (both fixed
    // in `e14a13b5d`) and as `certify::collect_enumerable_symbols_rec`.
    if !subterm_has_forall(arena, term, &mut scan.has_forall) {
        return;
    }
    let node = arena.node(term).clone();
    let TermNode::App { op, args } = node else {
        return;
    };
    if matches!(op, Op::Forall(_)) {
        let (inner_vars, inner_body) = peel_foralls(arena, term);
        // The enclosing binders this body actually uses, then its own — the
        // smallest prefix under which the body is closed with respect to the
        // universals above it.
        let mut vars = used_prefix(arena, inner_body, prefix);
        vars.extend(inner_vars.iter().copied());
        if let Some(quantifier) = wrap_foralls(arena, inner_body, &vars) {
            // A context exists exactly at a tracked POSITIVE position.
            // `Polarity(false)` — a tracked NEGATIVE one — is not a context:
            // the universal there is effectively existential and replacing it
            // by an instance would strengthen, not weaken, the owner. The
            // `inert` half records WHICH refusal applied (ADR-2149).
            let (context, inert) = tracking.registration_context(scan.owner, path);
            scan.out.push(NestedRegistration {
                quantifier,
                vars,
                body: inner_body,
                context,
                inert,
            });
        }
        // Keep descending: a universal may nest further universals, and those
        // see this chain's binders too. The path would now cross this binder, so
        // tracking is dropped (see `PositiveContext`) -- attributed to the
        // binder only if nothing above it had already dropped it.
        let depth = prefix.len();
        prefix.extend(inner_vars);
        let below = match tracking {
            PathTracking::Polarity(_) => PathTracking::Lost(InertReason::CrossedBinder),
            lost @ PathTracking::Lost(_) => lost,
        };
        collect_nested_registrations_rec(arena, inner_body, prefix, path, below, scan);
        prefix.truncate(depth);
        return;
    }
    let level = positive_path_level();
    let arity = args.len();
    for (index, arg) in args.into_iter().enumerate() {
        let step = tracking.step(&op, arity, index, level);
        path.push(u32::try_from(index).unwrap_or(u32::MAX));
        collect_nested_registrations_rec(arena, arg, prefix, path, step, scan);
        path.pop();
    }
}

/// The trusted constructor **and** checker for **positive-position universal
/// instantiation**, the one inference slice 3 adds.
///
/// Read the arguments as a certificate: from `owner` (already trusted), the
/// universal at `owner`'s positive position `path` is replaced by its instance
/// under `vars ↦ bindings`, and any `owner` binder named in `vars` is
/// instantiated with the same substitution. The returned term is the conclusion.
///
/// It re-derives the conclusion from nothing but `(owner, path, vars, bindings)`
/// and enforces every side condition, returning `None` on any violation:
///
/// * the path reaches the universal at a tracked POSITIVE position, through
///   the steps [`positive_path_step`] admits at its widest — `and`/`or` in any
///   argument, `not` flipping, `=>` flipping its antecedent, an `ite` BRANCH
///   keeping — arriving positive, and crossing no binder (crossing one is
///   genuinely unsound, see [`PositiveContext`]). **This checker is not gated by
///   [`POSITIVE_PATH_LEVEL`]**: the rule it enforces is a soundness statement,
///   and the level decides only what the producer offers. A certificate is
///   rejected here on its own merits, never on a configuration;
/// * every binder of the reached universal is instantiated (a partially
///   instantiated universal leaves free symbols, which is *not* entailed);
/// * every named variable is actually in scope, sorts match, and no binding
///   mentions any bound symbol (no capture);
/// * only `owner`'s own binders are substituted outside the replaced position —
///   an inner binder's name occurring elsewhere in the matrix is a free symbol
///   there and keeps its identity;
/// * `owner` binders left uninstantiated stay universally quantified.
///
/// Producer and admission both call this; admission additionally requires
/// `owner` to be in the trusted set and the recomputed conclusion to equal the
/// recorded one.
fn positive_instance_formula(
    arena: &mut TermArena,
    owner: TermId,
    path: &[u32],
    vars: &[SymbolId],
    bindings: &[TermId],
) -> Option<TermId> {
    if vars.is_empty() || vars.len() != bindings.len() {
        return None;
    }
    let (outer, matrix) = peel_foralls(arena, owner);
    let mut node = matrix;
    let mut polarity = true;
    let mut spine: Vec<(Op, Vec<TermId>, usize)> = Vec::new();
    for &step in path {
        let TermNode::App { op, args } = arena.node(node).clone() else {
            return None;
        };
        let index = usize::try_from(step).ok()?;
        // The widest rule, deliberately: this is the checker, so it decides
        // soundness rather than reachability. `CHECKER_POSITIVE_PATH_LEVEL` is a
        // named constant and not `positive_path_level()` — reading the lever here
        // would make a certificate's validity depend on an environment variable,
        // which is the one thing a checker must never do.
        polarity = positive_path_step(
            &op,
            args.len(),
            index,
            polarity,
            CHECKER_POSITIVE_PATH_LEVEL,
        )?;
        let next = *args.get(index)?;
        spine.push((op, args.to_vec(), index));
        node = next;
    }
    // Arriving NEGATIVE is not an error in the walk, it is a refusal: at a
    // negative position `∀y.B` may not be replaced by `B(t)` — that would
    // strengthen the owner, not weaken it.
    if !polarity {
        return None;
    }
    let (inner, inner_body) = peel_foralls(arena, node);
    if inner.is_empty() {
        return None;
    }
    let outer_set: HashSet<SymbolId> = outer.iter().copied().collect();
    let named: HashSet<SymbolId> = vars.iter().copied().collect();
    if named.len() != vars.len() || !inner.iter().all(|var| named.contains(var)) {
        return None;
    }
    let mut bound = outer_set.clone();
    bound.extend(inner.iter().copied());
    if !vars.iter().all(|var| bound.contains(var)) {
        return None;
    }
    let mut full: HashMap<TermId, TermId> = HashMap::new();
    let mut outer_only: HashMap<TermId, TermId> = HashMap::new();
    for (&var, &binding) in vars.iter().zip(bindings) {
        if arena.symbol(var).1 != arena.sort_of(binding)
            || contains_any_symbol(arena, binding, &bound)
        {
            return None;
        }
        let var_term = arena.var(var);
        full.insert(var_term, binding);
        if outer_set.contains(&var) {
            outer_only.insert(var_term, binding);
        }
    }
    // `replace_subterms` is binder-blind: it rewrites a variable term wherever it
    // occurs, including under a `forall` that re-binds the same symbol. The
    // skolemizer renames apart so shadowing should never reach here, but a
    // shadowed name would make the substitution capture, so refuse it outright
    // rather than rely on an upstream invariant.
    if binds_any_symbol(arena, inner_body, &named) {
        return None;
    }
    let mut memo = HashMap::new();
    let mut rebuilt = replace_subterms(arena, inner_body, &full, &mut memo).ok()?;
    for (op, mut args, index) in spine.into_iter().rev() {
        args[index] = rebuilt;
        rebuilt = axeyum_rewrite::build_app(arena, op, &args).ok()?;
    }
    let outer_named: HashSet<SymbolId> = outer_set.intersection(&named).copied().collect();
    if binds_any_symbol(arena, rebuilt, &outer_named) {
        return None;
    }
    let mut memo = HashMap::new();
    let instantiated = replace_subterms(arena, rebuilt, &outer_only, &mut memo).ok()?;
    let remaining: Vec<SymbolId> = outer
        .into_iter()
        .filter(|var| !named.contains(var))
        .collect();
    let used = used_prefix(arena, instantiated, &remaining);
    wrap_foralls(arena, instantiated, &used)
}

/// Slice-3 lazy discovery: the staging state that makes a nested registration
/// productive, and that finds the quantifiers an *instantiation* exposes.
///
/// Two mechanisms, one trust discipline:
///
/// * **Positive replacement.** Every registration's matched tuple is turned into
///   `owner[∀y⃗.B := B(t⃗)]` by [`positive_instance_formula`], which re-derives the
///   conclusion from the certificate fields alone and refuses anything outside
///   the entailed shape. A binder-free conclusion is admitted to the ground set;
///   a conclusion that kept binders is *promoted* to a full universal.
/// * **Lazy discovery.** Every formula that becomes trusted — an admitted
///   instance, an admitted replacement, a promoted universal — is scanned for
///   universals at its own positive positions, which become new registrations.
///   This is the staging a flat prefix cannot express: the inner quantifier of
///   `∀x.(¬P(x) ∨ ∀y.Q(x,y))` only becomes reachable *after* `x := a` is
///   instantiated, and only then does `¬P(a) ∨ Q(a,b)` exist to be admitted.
///
/// `trusted` is the induction hypothesis: it starts as the assertion list and
/// only ever gains formulas that were checked at the moment they were added, so
/// every owner named by a replacement is a consequence of the input.
#[derive(Debug, Default)]
struct NestedDiscovery {
    /// Formulas already scanned for positive-position universals.
    scanned: HashSet<TermId>,
    /// Formulas usable as a replacement `owner`. Grows only via checked steps.
    trusted: HashSet<TermId>,
    /// Conclusions already produced, so a re-fired trigger is not re-derived.
    produced: HashSet<TermId>,
    /// How each formula this discovery made trusted was derived, so a later
    /// replacement whose OWNER is one of them can name its provenance instead of
    /// forfeiting the certificate (ADR-2120). Keyed by conclusion; original
    /// assertions are absent, which is what `None` in a
    /// [`QuantifierPositiveReplacementCertificate`] means.
    derivations: HashMap<TermId, QuantifierGroundDerivation>,
    pending_registrations: Vec<NestedRegistration>,
    positive_instances: usize,
    discovered_registrations: usize,
    promoted: usize,
    admitted_ground: usize,
    rebuilds: usize,
    /// Replacements the checker refused. Non-zero is a defect signal, not a
    /// soundness one — a refusal is always fail-closed.
    rejected: usize,
    /// The `rejected` subset [`positive_instance_formula`] itself refused (as
    /// opposed to an untrusted owner or an arity mismatch) -- ADR-2149.
    rejected_by_checker: usize,
}

impl NestedDiscovery {
    fn new(assertions: &[TermId]) -> Self {
        Self {
            // The extraction already registered every assertion-level nested
            // universal, so the assertions are trusted but not re-scanned.
            scanned: assertions.iter().copied().collect(),
            trusted: assertions.iter().copied().collect(),
            ..Self::default()
        }
    }

    fn is_trusted(
        &self,
        term: TermId,
        retained: &HashMap<TermId, QuantifierGroundDerivation>,
    ) -> bool {
        // `retained` holds only terms whose derivation passed
        // `check_quantifier_ground_derivation` at admission.
        self.trusted.contains(&term) || retained.contains_key(&term)
    }

    /// Registers the universals sitting at positive positions of each trusted
    /// formula not yet scanned. Returns how many registrations were added.
    ///
    /// Every newly trusted formula is scanned whole at every
    /// `NESTED_ACTIVATION_LEVEL`. ADR-2149 tried skipping the universals a
    /// plain instance exposes when the static registration of the same
    /// position already yields a ground conclusion, on the argument that the
    /// two produce the same interned formula for the same match — and lost
    /// `simplify_javafe.parser.TokenQueue.576` (decided in 4 s at level 0,
    /// `unknown` with the skip) on two sweep runs. The argument is wrong at
    /// the TRIGGER: selection over the instantiated body has fewer variables
    /// to cover and picks a different, often more permissive, pattern, so the
    /// instance's registration fires on ground terms the static one cannot.
    /// An instance-exposed registration is not a duplicate; it is the
    /// reference solvers' handle, and it stays.
    fn scan(
        &mut self,
        arena: &mut TermArena,
        formulas: &[TermId],
        retained: &HashMap<TermId, QuantifierGroundDerivation>,
    ) -> usize {
        let mut added = 0;
        for &formula in formulas {
            if self.discovered_registrations >= MAX_DISCOVERED_REGISTRATIONS {
                break;
            }
            if !self.is_trusted(formula, retained) || !self.scanned.insert(formula) {
                continue;
            }
            let (prefix, matrix) = peel_foralls(arena, formula);
            let mut found = Vec::new();
            collect_nested_registrations(
                arena,
                matrix,
                &mut prefix.clone(),
                formula,
                &mut Vec::new(),
                Some(true),
                &mut found,
            );
            for registration in found {
                if registration.context.is_none()
                    || self.discovered_registrations >= MAX_DISCOVERED_REGISTRATIONS
                {
                    continue;
                }
                self.discovered_registrations += 1;
                added += 1;
                self.pending_registrations.push(registration);
            }
        }
        added
    }

    /// Turns every registration tuple the matcher produced this round into its
    /// entailed positive replacement. Binder-free conclusions land in `ground`;
    /// conclusions that kept binders are queued for promotion to universals.
    /// Returns `(newly admitted ground formulas, newly promoted universals)`.
    #[allow(
        clippy::too_many_arguments,
        reason = "one staging step over the loop's admission state"
    )]
    fn stage(
        &mut self,
        arena: &mut TermArena,
        matcher: &mut IncrementalEmatchSession,
        retained: &mut HashMap<TermId, QuantifierGroundDerivation>,
        seen: &mut HashSet<TermId>,
        ground: &mut Vec<TermId>,
        generations: &mut TermGenerations,
    ) -> (Vec<TermId>, Vec<TermId>) {
        let pending = std::mem::take(&mut matcher.pending_positive);
        let mut admitted = Vec::new();
        let mut promoted = Vec::new();
        for (index, tuple) in pending {
            if self.positive_instances >= MAX_POSITIVE_INSTANCES {
                break;
            }
            let Some(quantifier) = matcher.quantifiers.get(index) else {
                continue;
            };
            let Some(context) = quantifier.context.clone() else {
                continue;
            };
            let vars = quantifier.vars.clone();
            if vars.len() != tuple.len() || !self.is_trusted(context.owner, retained) {
                self.rejected += 1;
                continue;
            }
            let Some(formula) =
                positive_instance_formula(arena, context.owner, &context.path, &vars, &tuple)
            else {
                self.rejected += 1;
                self.rejected_by_checker += 1;
                continue;
            };
            // ADR-2149: at level 0 a re-derived conclusion spends a slot of
            // `MAX_POSITIVE_INSTANCES` every time the matcher re-emits its
            // tuple (every round after a rebuild, since the fresh session
            // re-ingests the ground set), which is how a fixture with 248
            // distinct replacements reached the 4,096 cap. At level 1 only a
            // conclusion produced for the FIRST time counts, which is what the
            // cap's own doc says it bounds.
            let fresh = self.produced.insert(formula);
            if fresh || nested_activation_level() == 0 {
                self.positive_instances += 1;
            }
            if !fresh {
                continue;
            }
            // ADR-2120: record HOW this conclusion was derived, at the moment it
            // becomes trusted. Before this the conclusion was pushed into the
            // ground set with no derivation, so `collect_ground_derivations`
            // declined at its `derivations.get(&term)?` and every `unsat`
            // downstream of one shipped uncertified.
            //
            // `owner_derivation` is `None` exactly when the owner is an original
            // assertion. `self.derivations` and `retained` are the two places an
            // owner's provenance can live -- a replacement's own, and an
            // admitted instance's -- and an owner in NEITHER, while
            // `is_trusted` said yes, means it came from the assertion list.
            let owner_derivation = self
                .derivations
                .get(&context.owner)
                .or_else(|| retained.get(&context.owner))
                .cloned()
                .map(Box::new);
            let replacement = QuantifierGroundDerivation::PositiveReplacement(Box::new(
                QuantifierPositiveReplacementCertificate {
                    owner: context.owner,
                    path: context.path.clone(),
                    vars: vars.clone(),
                    bindings: tuple.clone(),
                    conclusion: formula,
                    owner_derivation,
                },
            ));
            // The conclusion is a checked consequence either way, so it is a
            // legitimate owner for further replacements from here on.
            self.trusted.insert(formula);
            self.derivations.insert(formula, replacement.clone());
            let generation = tuple
                .iter()
                .map(|&binding| generations.generation(binding))
                .max()
                .unwrap_or(0)
                .saturating_add(1);
            if peel_foralls(arena, formula).0.is_empty() {
                if ground.len() < ground_budget().ceiling && seen.insert(formula) {
                    generations.record_admitted(arena, formula, generation);
                    ground.push(formula);
                    // First writer wins, as everywhere else in `retained`: an
                    // earlier derivation for the same conclusion is already
                    // checked, and replacing it would change which certificate a
                    // later replay names for no gain.
                    retained.entry(formula).or_insert(replacement);
                    self.admitted_ground += 1;
                    admitted.push(formula);
                }
            } else if self.promoted < MAX_PROMOTED_UNIVERSALS {
                self.promoted += 1;
                generations.record_admitted(arena, formula, generation);
                promoted.push(formula);
            }
        }
        (admitted, promoted)
    }
}

/// What one [`nested_discovery_step`] contributed to the round.
struct DiscoveryOutcome {
    /// Ground formulas admitted by positive replacement this round.
    admitted: Vec<TermId>,
    /// Whether the matcher was rebuilt over a grown universal/registration set.
    rebuilt: bool,
}

/// One lazy-discovery step: stage the registrations' tuples, scan everything
/// newly trusted for further nested universals, and — when the compiled set
/// actually grew — rebuild the matcher over it.
///
/// Rebuilding is the coarse but honest way to add a universal mid-attempt: the
/// pattern set, the index, and the join plans are all derived from the compiled
/// set at construction. `ground`, `seen`, `retained`, and the generation table
/// all survive, and the fresh session re-ingests the ground set on its next
/// round, so no admitted work is lost — only matching state is recomputed.
#[allow(
    clippy::too_many_arguments,
    reason = "the discovery step reads and extends the loop's whole admission state"
)]
fn nested_discovery_step(
    arena: &mut TermArena,
    discovery: &mut NestedDiscovery,
    matcher: &mut IncrementalEmatchSession,
    assertions: &mut Vec<TermId>,
    foralls: &mut Vec<TermId>,
    nested: &mut Vec<NestedRegistration>,
    admitted: &[TermId],
    retained: &mut HashMap<TermId, QuantifierGroundDerivation>,
    seen: &mut HashSet<TermId>,
    ground: &mut Vec<TermId>,
    generations: &mut TermGenerations,
) -> DiscoveryOutcome {
    let (staged, promoted) = discovery.stage(arena, matcher, retained, seen, ground, generations);
    // ADR-2149, level 1: the staged replacements are scanned FIRST. A universal
    // a staged replacement exposes sat under the binder the replacement
    // instantiated (the crossed-binder class), and nothing but this scan
    // produces a registration for it; a universal a plain instance exposes
    // has a static near-equivalent at the same position of the assertion's
    // matrix. Under `MAX_DISCOVERED_REGISTRATIONS` the order decides which
    // class the budget goes to, and at level 0 the instances went first: on a
    // fixture with 300 instance exposures and one crossed-binder refutation,
    // the one registration that refutes it was the 301st and was refused.
    // Nothing is skipped at either level -- an instance-exposed registration
    // is a handle, not a duplicate (see `NestedDiscovery::scan`) -- only the
    // order under the cap changes.
    let mut found = if nested_activation_level() >= 1 {
        let found = discovery.scan(arena, &staged, retained);
        found + discovery.scan(arena, admitted, retained)
    } else {
        let found = discovery.scan(arena, admitted, retained);
        found + discovery.scan(arena, &staged, retained)
    };
    // A promoted universal joins the trust anchor *before* it is scanned or
    // compiled, so its own instances take the ordinary certificate route. Past
    // the rebuild budget it is never compiled and is simply inert: it is a
    // checked consequence, so its presence in the anchor is sound either way.
    for &universal in &promoted {
        assertions.push(universal);
        foralls.push(universal);
    }
    found += discovery.scan(arena, &promoted, retained);
    let grew = !discovery.pending_registrations.is_empty() || !promoted.is_empty();
    let mut rebuilt = false;
    if grew && discovery.rebuilds < MAX_DISCOVERY_REBUILDS {
        nested.append(&mut discovery.pending_registrations);
        // The census and the join counters survive the rebuild (ADR-2149),
        // re-keyed by each universal's assertion term: a promotion inserts
        // into the `foralls` half, which shifts every registration's index, so
        // carrying the vectors by position would misattribute. Before this a
        // rebuild started both from zero and the fixpoint table reported only
        // the LAST matcher's counts — on a core with eight rebuilds, a small
        // fraction of what the loop had actually done.
        let previous = std::mem::replace(
            matcher,
            IncrementalEmatchSession::new_with_nested(arena, foralls, nested),
        );
        matcher.carry_counters_from(&previous);
        discovery.rebuilds += 1;
        rebuilt = true;
    }
    if !staged.is_empty() || found > 0 || !promoted.is_empty() {
        crate::auto::qtrace(
            "nested-quant",
            Instant::now(),
            &format!(
                "discovery staged={} promoted={} registered={found} rebuilds={} \
                 totals: positive={} ground={} regs={} rejected={}",
                staged.len(),
                promoted.len(),
                discovery.rebuilds,
                discovery.positive_instances,
                discovery.admitted_ground,
                discovery.discovered_registrations,
                discovery.rejected,
            ),
        );
    }
    DiscoveryOutcome {
        admitted: staged,
        rebuilt,
    }
}

/// Whether any `forall`/`exists` inside `term` binds a symbol in `symbols` —
/// i.e. whether substituting for that symbol would capture.
fn binds_any_symbol(arena: &TermArena, term: TermId, symbols: &HashSet<SymbolId>) -> bool {
    if symbols.is_empty() {
        return false;
    }
    let mut seen = HashSet::new();
    let mut stack = vec![term];
    while let Some(term) = stack.pop() {
        if !seen.insert(term) {
            continue;
        }
        if let TermNode::App { op, args } = arena.node(term) {
            if let Op::Forall(var) | Op::Exists(var) = op
                && symbols.contains(var)
            {
                return true;
            }
            stack.extend(args.iter().copied());
        }
    }
    false
}

/// The members of `prefix` that occur free in `term`, in prefix order.
fn used_prefix(arena: &TermArena, term: TermId, prefix: &[SymbolId]) -> Vec<SymbolId> {
    if prefix.is_empty() {
        return Vec::new();
    }
    let index: HashMap<SymbolId, u32> = prefix
        .iter()
        .enumerate()
        .map(|(position, &var)| (var, u32::try_from(position).unwrap_or(u32::MAX)))
        .collect();
    let mut used = HashSet::new();
    collect_vars(arena, term, &index, &mut used);
    prefix
        .iter()
        .copied()
        .filter(|var| used.contains(var))
        .collect()
}

/// Re-attaches `vars` over `body`, outermost first. `None` on an arena failure.
fn wrap_foralls(arena: &mut TermArena, body: TermId, vars: &[SymbolId]) -> Option<TermId> {
    let mut wrapped = body;
    for &var in vars.iter().rev() {
        wrapped = arena.forall(var, wrapped).ok()?;
    }
    Some(wrapped)
}

/// Applies the shrinking `forall`-over-`and` distribution to every top-level
/// universal; assertions it cannot improve are passed through untouched. A
/// universal is split only when at least one conjunct of its (flattened)
/// conjunction body uses a proper subset of the binder prefix, so files
/// outside the glued-prefix shape keep byte-identical behavior.
fn split_universal_conjunctions(arena: &mut TermArena, assertions: &[TermId]) -> Vec<TermId> {
    let mut out = Vec::with_capacity(assertions.len());
    for &assertion in assertions {
        let (vars, body) = peel_foralls(arena, assertion);
        if vars.is_empty() {
            out.push(assertion);
            continue;
        }
        let mut conjuncts = Vec::new();
        flatten_conjunction(arena, body, &mut conjuncts);
        if conjuncts.len() < 2 {
            out.push(assertion);
            continue;
        }
        let var_index: HashMap<SymbolId, u32> = vars
            .iter()
            .enumerate()
            .map(|(index, &var)| (var, u32::try_from(index).unwrap_or(u32::MAX)))
            .collect();
        let used_per_conjunct: Vec<HashSet<SymbolId>> = conjuncts
            .iter()
            .map(|&conjunct| {
                let mut used = HashSet::new();
                collect_vars(arena, conjunct, &var_index, &mut used);
                used
            })
            .collect();
        if used_per_conjunct
            .iter()
            .all(|used| used.len() == vars.len())
        {
            out.push(assertion);
            continue;
        }
        let mut split_ok = true;
        let mut split_terms = Vec::with_capacity(conjuncts.len());
        for (&conjunct, used) in conjuncts.iter().zip(&used_per_conjunct) {
            let mut rebuilt = conjunct;
            for &var in vars.iter().rev() {
                if used.contains(&var) {
                    if let Ok(term) = arena.forall(var, rebuilt) {
                        rebuilt = term;
                    } else {
                        split_ok = false;
                        break;
                    }
                }
            }
            if !split_ok {
                break;
            }
            split_terms.push(rebuilt);
        }
        if split_ok {
            out.extend(split_terms);
        } else {
            out.push(assertion);
        }
    }
    out
}

/// Flattens a `BoolAnd` spine into its conjuncts (a non-conjunction is its
/// own single conjunct).
fn flatten_conjunction(arena: &TermArena, term: TermId, out: &mut Vec<TermId>) {
    match arena.node(term) {
        TermNode::App {
            op: Op::BoolAnd,
            args,
        } => {
            let args = args.clone();
            for arg in args {
                flatten_conjunction(arena, arg, out);
            }
        }
        _ => out.push(term),
    }
}

#[derive(Debug, Default, Clone, Copy)]
struct QuantifierLoopStats {
    qf_checks: usize,
    online_solves: usize,
    online_clauses: usize,
    candidate_checks: usize,
    candidate_equalities: usize,
    candidate_instances: usize,
    candidate_pattern_executions: usize,
    candidate_applications_scanned: usize,
    /// ADR-2133: how many generation layers actually ran a refutation check.
    /// `0` when the ladder is off, when the ground set is all one generation,
    /// or when every layer was a duplicate of the one below it.
    ladder_layers_checked: usize,
    /// The layer whose subset refuted, if one did. `None` after a ladder that
    /// ran and refuted nothing — which is NOT a verdict, and the caller must
    /// still run the full check.
    ladder_refuted_at: Option<u32>,
    /// Total conjuncts examined across every layer the ladder checked. Pins
    /// that the layers are proper subsets and that they ascend.
    ladder_subset_terms: usize,
}

/// Memoized "contains a quantifier" test over the shared term DAG. The
/// instantiation loop's accumulated set is *not* always quantifier-free: an
/// original non-top-level assertion (`(or … (forall …))`) or an instance of a
/// universal whose matrix nests another quantifier keeps `Forall`/`Exists`
/// nodes, and one such conjunct makes every QF backend decline the whole set.
/// The refutation checks filter those conjuncts out (sound: the conjuncts are
/// all asserted, so an `unsat` subset refutes the full conjunction).
#[derive(Default)]
struct QuantifierTermCache {
    known: HashMap<TermId, bool>,
}

impl QuantifierTermCache {
    fn contains_quantifier(&mut self, arena: &TermArena, root: TermId) -> bool {
        let mut stack = vec![(root, false)];
        while let Some((term, expanded)) = stack.pop() {
            if !expanded && self.known.contains_key(&term) {
                continue;
            }
            match arena.node(term) {
                TermNode::App { op, args } => {
                    if matches!(op, Op::Forall(_) | Op::Exists(_)) {
                        self.known.insert(term, true);
                        continue;
                    }
                    if expanded {
                        let any = args
                            .iter()
                            .any(|arg| self.known.get(arg).copied().unwrap_or(false));
                        self.known.insert(term, any);
                    } else {
                        let args = args.clone();
                        stack.push((term, true));
                        for arg in args {
                            if !self.known.contains_key(&arg) {
                                stack.push((arg, false));
                            }
                        }
                    }
                }
                _ => {
                    self.known.insert(term, false);
                }
            }
        }
        self.known[&root]
    }

    /// The quantifier-free conjuncts of `ground`, or `None` when every conjunct
    /// is already quantifier-free (the caller then uses `ground` unchanged).
    fn quantifier_free_subset(
        &mut self,
        arena: &TermArena,
        ground: &[TermId],
    ) -> Option<Vec<TermId>> {
        let subset: Vec<TermId> = ground
            .iter()
            .copied()
            .filter(|&term| !self.contains_quantifier(arena, term))
            .collect();
        (subset.len() != ground.len()).then_some(subset)
    }
}

/// The loop's ground refutation check. It first runs the established check on
/// the full accumulated set (byte-identical to the historical behavior); when
/// that does not refute *and* the set carries quantified conjuncts — which the
/// QF backends decline wholesale — it re-checks the quantifier-free subset.
/// Subset `unsat` is sound: every conjunct is asserted, so refuting a subset
/// refutes the conjunction. This is strictly additive: it can only turn an
/// `unknown` round into `unsat`.
fn quantifier_qf_refutation_check(
    arena: &mut TermArena,
    ground: &[TermId],
    config: &SolverConfig,
    deadline: Option<Instant>,
    stats: &mut QuantifierLoopStats,
    cache: &mut QuantifierTermCache,
) -> Result<CheckResult, SolverError> {
    let probe_started = floodprobe_enabled().then(Instant::now);
    let result = quantifier_qf_refutation_check_impl(arena, ground, config, deadline, stats, cache);
    if let Some(started) = probe_started {
        let detail = match &result {
            Ok(CheckResult::Unknown(reason)) => format!(" unknown_detail={:?}", reason.detail),
            _ => String::new(),
        };
        eprintln!(
            "FLOODPROBE qf-check ground={} result={:?} ms={}{detail}",
            ground.len(),
            result.as_ref().map(|r| match r {
                CheckResult::Unsat => "unsat",
                CheckResult::Sat(_) => "sat",
                CheckResult::Unknown(_) => "unknown",
            }),
            started.elapsed().as_millis(),
        );
    }
    result
}

fn quantifier_qf_refutation_check_impl(
    arena: &mut TermArena,
    ground: &[TermId],
    config: &SolverConfig,
    deadline: Option<Instant>,
    stats: &mut QuantifierLoopStats,
    cache: &mut QuantifierTermCache,
) -> Result<CheckResult, SolverError> {
    let subset = cache.quantifier_free_subset(arena, ground);
    let full = ground_check_or_fragment_decline(
        quantifier_qf_check(arena, ground, config, deadline, stats),
        subset.is_some(),
    )?;
    if matches!(full, CheckResult::Unsat) {
        return Ok(full);
    }
    let Some(subset) = subset else {
        return Ok(full);
    };
    if deadline.is_some_and(|d| Instant::now() >= d) {
        return Ok(full);
    }
    quantifier_qf_check(arena, &subset, config, deadline, stats)
}

fn ground_check_or_fragment_decline(
    result: Result<CheckResult, SolverError>,
    has_quantifier_free_subset: bool,
) -> Result<CheckResult, SolverError> {
    match result {
        Err(SolverError::Unsupported(detail)) if has_quantifier_free_subset => {
            Ok(CheckResult::Unknown(UnknownReason {
                kind: UnknownKind::Incomplete,
                detail: format!("ground check declined a quantified conjunct: {detail}"),
            }))
        }
        result => result,
    }
}

/// A tighter deadline reserving `1/divisor` of the remaining budget: mid-loop
/// interleaved checks run under this so no single check (whose inner routes
/// spend their whole remaining budget on a large skeleton) can starve the
/// remaining rounds and the final ground check. `divisor <= 1` or no deadline
/// keeps the shared deadline unchanged.
fn fractional_deadline(deadline: Option<Instant>, divisor: u32) -> Option<Instant> {
    let d = deadline?;
    if divisor <= 1 {
        return Some(d);
    }
    let now = Instant::now();
    // An already-expired deadline stays expired (never unbounded).
    let Some(remaining) = d.checked_duration_since(now) else {
        return Some(d);
    };
    Some(now.checked_add(remaining / divisor).unwrap_or(d))
}

#[allow(clippy::too_many_lines)]
#[allow(clippy::too_many_arguments)]
fn prove_quantified_unsat_via_egraph_impl(
    arena: &mut TermArena,
    assertions: &[TermId],
    nested: &[NestedRegistration],
    config: &SolverConfig,
    deadline: Option<Instant>,
    enable_online_clauses: bool,
    enable_candidate_equalities: bool,
    stats: &mut QuantifierLoopStats,
    // The caller's own assertion list, and where to put a certificate for a
    // ground refutation. `anchor` is NOT `assertions`: the latter is this
    // driver's working copy, which may already be a split/extraction of the
    // caller's and may grow by promotion. A certificate is offered only when the
    // two coincide -- see `quant_instance_set_cert`.
    anchor: &[TermId],
    certificate: &mut Option<Vec<QuantifierGroundDerivation>>,
) -> Result<CheckResult, SolverError> {
    if deadline.is_some_and(|deadline| Instant::now() >= deadline) {
        return Ok(egraph_timeout(InstantiationTimeoutSite::Admission));
    }
    let trace_start = Instant::now();
    // Slice 3 grows this list: a universal *promoted* from a positive-position
    // replacement is a checked consequence of the input, so it joins the trust
    // anchor and its instances take the ordinary certificate route unchanged.
    // Discovery is ON in the shipped configuration, so this list does grow.
    // (`AXEYUM_NESTED_QUANT` unset means ENABLED -- this comment asserted the
    // inverse until 2026-09-10. Only `AXEYUM_NESTED_QUANT=0` leaves the input
    // list verbatim.)
    let mut assertions: Vec<TermId> = assertions.to_vec();
    let (mut ground, mut foralls) = partition_top_level_foralls(arena, &assertions);
    // ADR-2120. A query whose universals are ALL nested has no top-level
    // `forall` to instantiate, and the arm below refuses outright: the
    // registrations are compiled by nobody, matched by nobody, and the positive
    // replacement never gets a chance to run. That refusal is what the shipped
    // arm does and it is kept byte for byte at level 0.
    //
    // At level 1 the loop runs on registrations alone when at least one of them
    // carries a context. It is not a weaker check: a registration WITH a context
    // is exactly a universal whose instances are admissible as the entailed
    // replacement `owner[∀y⃗.B := B(t⃗)]`, which is a checked consequence of an
    // assertion -- the same inference the loop already performs beside an
    // asserted universal, with the asserted universal absent. What changes is
    // only that the loop is allowed to start.
    let registrations_are_usable = nested
        .iter()
        .any(|registration| registration.context.is_some());
    let run_on_registrations_alone =
        positive_path_level() >= 1 && foralls.is_empty() && registrations_are_usable;
    if foralls.is_empty() && !run_on_registrations_alone {
        if nested.is_empty() {
            return quantifier_qf_check(arena, &ground, config, deadline, stats);
        }
        // A registration always comes from an assertion that still carries a
        // quantifier, so the "ground" set here is not quantifier-free and its
        // verdict is not the query's. Refute on the quantifier-free subset only:
        // dropping a conjunct weakens, so `unsat` transfers back and nothing
        // else does.
        let mut cache = QuantifierTermCache::default();
        let result =
            quantifier_qf_refutation_check(arena, &ground, config, deadline, stats, &mut cache)?;
        return Ok(match result {
            CheckResult::Unsat => CheckResult::Unsat,
            _ => CheckResult::Unknown(UnknownReason {
                kind: UnknownKind::Incomplete,
                detail: "e-matching: no universal is asserted; the nested \
                         quantifiers present are registered, not instantiated"
                    .to_owned(),
            }),
        });
    }

    if try_closed_universal_refutations(arena, &foralls, config, deadline)? {
        return Ok(CheckResult::Unsat);
    }
    crate::auto::qtrace("egraph-seg", trace_start, "closed-universal done");

    if try_targeted_quantifier_refutations(arena, &ground, &foralls, config, deadline, stats)? {
        return Ok(CheckResult::Unsat);
    }
    crate::auto::qtrace("egraph-seg", trace_start, "targeted done");

    // Share the wall clock and cap ground growth so explosion declines cleanly.
    let mut seen: HashSet<TermId> = ground.iter().copied().collect();
    let mut ground_derivations: HashMap<TermId, QuantifierGroundDerivation> = HashMap::new();
    // Slice 3 grows the registration set as instantiation exposes quantifiers.
    let mut nested: Vec<NestedRegistration> = nested.to_vec();
    // Discovery is exactly as live as registration is. A registration can only
    // exist under the nested layout, and a substitution instance cannot *create*
    // a `forall` that the assertion set did not already carry in a non-entailed
    // position — so an empty registration set means there is nothing to discover,
    // and the default (prenexed) path never allocates this at all.
    let mut discovery = (!nested.is_empty()).then(|| NestedDiscovery::new(&assertions));
    open_nested_activation_invocation();
    let mut matcher = IncrementalEmatchSession::new_with_nested(arena, &foralls, &nested);
    if !nested.is_empty() {
        let detail: Vec<String> = matcher
            .quantifiers
            .iter()
            .filter(|quantifier| !quantifier.active)
            .map(|quantifier| {
                format!(
                    "vars={} triggers={}",
                    quantifier.vars.len(),
                    quantifier.pattern_indices.len()
                )
            })
            .collect();
        crate::auto::qtrace(
            "nested-quant",
            trace_start,
            &format!(
                "registered active={} nested={} patterns={} | {}",
                foralls.len(),
                nested.len(),
                matcher.patterns.len(),
                detail.join(" | ")
            ),
        );
    }
    let mut quantifier_cache = QuantifierTermCache::default();
    let mut online_clauses = None;
    let mut online_attempted = !enable_online_clauses;
    let mut candidate_equalities_enabled = enable_candidate_equalities;
    let mut invention = TermInventionState::default();
    // Seed from the full assertion list (not just the ground partition): a
    // constant that first occurs under a binder is still a source-vocabulary
    // term, and its appearance inside an instance must not inflate that
    // instance's subterm generations.
    let mut generations = TermGenerations::seed_sources(arena, &assertions);
    let mut last_round_duration = std::time::Duration::ZERO;
    // The selection policy is resolved once per attempt, not per round: an arm
    // that changed mid-loop would make a funnel reading unattributable.
    let policy = relevance_policy();
    let mut funnel = RelevanceFunnel::for_policy(policy);
    // SKOLEM-APPLICATION PRIMING, once, before any matching round. The terms
    // this class of refutation needs are Skolem-function applications that do
    // not exist until the universal carrying them is instantiated, so nothing
    // downstream can match or rank them into existence. Placed here and not in
    // the loop's starvation arm because that arm is behind
    // `if admitted.is_empty()` — on the flood class matching admits thousands
    // of instances every round, so the arm is never evaluated at all.
    {
        let (eligible, primed) = matcher.prime_skolem_application_instances(
            arena,
            &assertions,
            &mut invention,
            &mut seen,
            &mut ground,
            &mut ground_derivations,
            &mut generations,
        );
        if qprobe_enabled() && (eligible > 0 || !primed.is_empty()) {
            eprintln!(
                "QPROBE skolem-prime eligible={eligible} admitted={} ground={}",
                primed.len(),
                ground.len(),
            );
        }
    }
    // The loop's stopping condition is recorded, not inferred: three
    // different exits used to fall through to one give-up string naming only
    // one of them (`InstantiationLoopExit`). `RoundCeiling` is the initial
    // value because it is what the `for` running to completion means, and the
    // two `break`s below each overwrite it.
    let mut loop_exit = InstantiationLoopExit::RoundCeiling;
    let mut rounds_entered = 0usize;
    for round in 0..instantiation_round_ceiling() {
        let round_started = Instant::now();
        rounds_entered = round + 1;
        if deadline.is_some_and(|d| round_started >= d) {
            let site = InstantiationTimeoutSite::RoundHead;
            qgrounddump(arena, &ground, &generations, site.census_kind());
            timeout_exit_probe(site, rounds_entered, ground.len());
            matcher.qprobe_universal_census("timeout");
            qprobe_discovery_census(discovery.as_ref(), "timeout");
            record_nested_activation_stats(&matcher, discovery.as_ref());
            held_set_replay_probe(
                arena,
                &ground,
                config,
                &mut quantifier_cache,
                rounds_entered,
                site.census_kind(),
            );
            return Ok(egraph_timeout(site));
        }
        // One matching/admission round is the loop's largest deadline-blind
        // unit: the e-matcher has no internal deadline, and per-round work has
        // grown 10x+ round-over-round on real corpora (a 4s round forecasting
        // a 40s+ successor). Do not start a round the remaining budget cannot
        // plausibly fit with growth headroom — break to the final ground
        // check instead, which both bounds the overshoot and keeps the
        // refutation-completing step inside the budget.
        if let Some(d) = deadline
            && d.checked_duration_since(round_started)
                .is_none_or(|remaining| remaining < last_round_duration * round_growth_headroom())
        {
            // A CLOCK exit. Recorded as one so the give-up detail does not
            // report it as a round budget, which is the confusion ADR-1950
            // measured at 45 % of a six-division winnable set.
            loop_exit = InstantiationLoopExit::GrowthHeadroom;
            break;
        }
        // Free ceiling slots held by instances the congruence has since
        // entailed. Runs before the ceiling test, because the whole point is
        // that the test may then not fire.
        if policy.evict_entailed && ground.len() >= RELEVANCE_EVICT_MIN_GROUND {
            matcher.extend_ground_with_derivations(arena, &ground, &ground_derivations);
            evict_entailed_instances(
                arena,
                &matcher,
                &mut ground,
                &mut ground_derivations,
                &mut funnel,
            );
        }
        if ground.len() > ground_budget().ceiling {
            if floodprobe_enabled() {
                eprintln!("FLOODPROBE cap-hit round={round} ground={}", ground.len());
                floodprobe_cap_census(arena, &matcher, &ground_derivations, &assertions);
            }
            funnel.record(ground.len(), crate::live_instruments::Sampled::Complete);
            if matches!(
                quantifier_qf_refutation_check(
                    arena,
                    &ground,
                    config,
                    deadline,
                    stats,
                    &mut quantifier_cache
                )?,
                CheckResult::Unsat
            ) {
                *certificate =
                    collect_ground_derivations(arena, anchor, &ground, &ground_derivations);
                return Ok(CheckResult::Unsat);
            }
            qgrounddump(arena, &ground, &generations, "ground-ceiling");
            if qprobe_enabled() {
                eprintln!(
                    "QPROBE loop-exit kind=ground-ceiling exit=GroundCeiling rounds={rounds_entered} ground={}",
                    ground.len(),
                );
                matcher.qprobe_universal_census("ground-ceiling");
                qprobe_discovery_census(discovery.as_ref(), "ground-ceiling");
            }
            record_nested_activation_stats(&matcher, discovery.as_ref());
            return Ok(egraph_ground_limit());
        }
        // The first round and accelerator fallbacks use the full QF route. The
        // historical 8-round window keeps its per-round check; the extended
        // rounds throttle to the exponential cadence so re-deciding a large,
        // barely-grown ground set does not dominate the added rounds.
        if online_clauses.is_none() {
            // Historical rounds keep the full shared deadline; the extended
            // cadence runs under a fractional budget so one large mid-loop
            // check cannot starve later rounds and the final ground check.
            let check_deadline = if round < instantiation_cadence() {
                deadline
            } else {
                fractional_deadline(deadline, MID_LOOP_CHECK_BUDGET_DIVISOR)
            };
            if interleaved_check_due(round) {
                let seg = Instant::now();
                let check = quantifier_qf_refutation_check(
                    arena,
                    &ground,
                    config,
                    check_deadline,
                    stats,
                    &mut quantifier_cache,
                )?;
                crate::auto::qtrace(
                    "egraph-seg",
                    seg,
                    &format!("qf-check round={round} ground={}", ground.len()),
                );
                if matches!(check, CheckResult::Unsat) {
                    *certificate =
                        collect_ground_derivations(arena, anchor, &ground, &ground_derivations);
                    return Ok(CheckResult::Unsat);
                }
            }
            if deadline.is_some_and(|deadline| Instant::now() >= deadline) {
                let site = InstantiationTimeoutSite::MidRound;
                qgrounddump(arena, &ground, &generations, site.census_kind());
                timeout_exit_probe(site, rounds_entered, ground.len());
                matcher.qprobe_universal_census("timeout");
                qprobe_discovery_census(discovery.as_ref(), "timeout");
                record_nested_activation_stats(&matcher, discovery.as_ref());
                held_set_replay_probe(
                    arena,
                    &ground,
                    config,
                    &mut quantifier_cache,
                    rounds_entered,
                    site.census_kind(),
                );
                return Ok(egraph_timeout(site));
            }
            if !online_attempted {
                // The retained CDCL(T) accelerator abstracts equality clauses;
                // quantified conjuncts make its encoder decline outright, so it
                // sees only the quantifier-free subset (its refutations are
                // re-validated by the full QF route either way).
                let session_ground = quantifier_cache
                    .quantifier_free_subset(arena, &ground)
                    .unwrap_or_else(|| ground.clone());
                let session_start = Instant::now();
                online_clauses =
                    OnlineQuantifierClauseSession::new(arena, &session_ground, deadline);
                online_attempted = true;
                // ADR-2130. Emitted UNCONDITIONALLY, including on a decline: a core
                // that prints no line printed an ABSENCE, which is not a zero, and
                // "the session declined" and "the session was never attempted" would
                // otherwise be the same observation.
                //
                // THE TWO COUNTS ARE DIFFERENT NUMBERS AND WERE CONFLATED ONCE.
                // `abstracted` is the encoder's own count of terms it replaced by a
                // free propositional variable -- the number this lane is trying to
                // drive down. `gates` is `opaque_variables.len()`, which is
                // `term_var` minus the theory atoms and therefore ALSO holds every
                // Tseitin gate. Measured on the first real UFLIA core this was
                // pointed at, `gates` was 18 -- `BoolAnd:9, BoolNot:5, BoolOr:3,
                // BoolConst:1` -- while `abstracted` was 0. Reading the map size as
                // the abstraction count would have reported a lever engaging on a
                // file where it does nothing.
                let (built, atoms, hosted, abstracted, gates, shapes) =
                    match online_clauses.as_mut() {
                        Some(session) => {
                            let mut keys: Vec<TermId> =
                                session.opaque_variables.keys().copied().collect();
                            // Sorted before the histogram reads them:
                            // `opaque_variables` is a `HashMap` and its iteration
                            // order must never reach a trace line -- determinism is
                            // a public promise.
                            keys.sort_unstable();
                            let shapes =
                                crate::qinst_session_theory::abstracted_op_histogram(arena, &keys);
                            (
                                1,
                                session.solver.theory().atom_count(),
                                usize::from(session.solver.theory().hosts_arithmetic()),
                                session.abstracted_atoms,
                                keys.len(),
                                shapes,
                            )
                        }
                        None => (0, 0, 0, 0, 0, String::new()),
                    };
                let level = ground_session_level();
                let ground_len = session_ground.len();
                let shapes = if shapes.is_empty() {
                    "-"
                } else {
                    shapes.as_str()
                };
                crate::auto::qtrace(
                    "ground-session",
                    session_start,
                    &format!(
                        "built={built} level={level} round={round} ground={ground_len} \
                         atoms={atoms} hosted={hosted} abstracted={abstracted} \
                         gates={gates} shapes={shapes}"
                    ),
                );
            }
        }
        // Schedule conflict/unit-like instances globally before noisier clauses.
        let work_started = Instant::now();
        let mut admitted = admit_next_source_batch(
            arena,
            &assertions,
            &mut matcher,
            &mut seen,
            &mut ground,
            &mut ground_derivations,
            &mut generations,
            deadline,
            policy,
            &mut funnel,
        );
        crate::auto::qtrace(
            "egraph-seg",
            work_started,
            &format!("admit-batch round={round} ground={}", ground.len()),
        );
        // Republished every round rather than at the exits only: the files this
        // policy exists for are the ones that never reach an exit.
        if crate::live_instruments::installed() {
            crate::live_instruments::publish_live(
                crate::live_instruments::instrument::QINST_RELEVANCE,
                funnel,
                crate::live_instruments::Sampled::InFlight,
            );
        }
        if let Some(discovery) = discovery.as_mut() {
            let outcome = nested_discovery_step(
                arena,
                discovery,
                &mut matcher,
                &mut assertions,
                &mut foralls,
                &mut nested,
                &admitted,
                &mut ground_derivations,
                &mut seen,
                &mut ground,
                &mut generations,
            );
            // Staged replacements are ordinary ground facts from here on: they
            // feed the e-graph, the online session, and the interleaved checks
            // exactly as matched instances do. A rebuild alone is progress too —
            // the fresh triggers have not run yet, so the round must not be
            // read as a fixpoint.
            let rebuilt = outcome.rebuilt;
            admitted.extend(outcome.admitted);
            record_nested_activation_stats(&matcher, Some(&*discovery));
            admitted.sort_by_key(|term| term.index());
            admitted.dedup();
            if admitted.is_empty() && rebuilt {
                last_round_duration = work_started.elapsed();
                continue;
            }
        }
        if admitted.is_empty() && candidate_equalities_enabled {
            match scoped_candidate_fixpoint_step(
                arena,
                &assertions,
                &mut ground,
                config,
                &mut matcher,
                &mut online_clauses,
                &mut seen,
                &mut ground_derivations,
                &mut generations,
                deadline,
                stats,
                &mut quantifier_cache,
            )? {
                CandidateFixpointStep::Refuted => {
                    // ADR-2124. THIS EXIT USED TO RETURN `Unsat` WITH NO
                    // CERTIFICATE, and it is one of a MATCHED PAIR whose other
                    // half was already right.
                    //
                    // The session has two refutation exits. The batch path
                    // (`add_checked_batch` -> `Some(CdcltOutcome::Unsat)` ->
                    // `replay_online_refutation`) collects the certificate and
                    // carries a comment saying why: "the online CDCL(T) session
                    // found the conflict, but `replay_online_refutation`
                    // re-established it against `ground` -- so this is a ground
                    // refutation by the same instances as every other exit, and
                    // is certifiable." This path reaches `Refuted` through the
                    // IDENTICAL `replay_online_refutation` over the IDENTICAL
                    // `ground`, and collected nothing. The two cold-check exits
                    // make it four sites, three of which were right.
                    //
                    // So the session's verdict is never the evidence; the replay
                    // is, exactly as at the other three.
                    //
                    // Before this lane the gap was nearly invisible, because the
                    // session declined every ground set with an arithmetic atom
                    // and this exit was reachable only on `EUF`-only files. At
                    // level 1 the session exists on UFLIA,
                    // which is why the gap had to close with it.
                    *certificate =
                        collect_ground_derivations(arena, anchor, &ground, &ground_derivations);
                    return Ok(CheckResult::Unsat);
                }
                CandidateFixpointStep::Added(terms) => admitted = terms,
                CandidateFixpointStep::Disable => candidate_equalities_enabled = false,
                CandidateFixpointStep::NoProgress => {}
            }
        }
        if admitted.is_empty() {
            // TERM INVENTION for the starved fixpoint: the schedules above
            // only *match* existing terms, so a file whose applications all
            // sit under binders reaches this point with a near-empty e-graph
            // and no way forward (measured class: fixpoint in microseconds
            // with ground=2). Seed ground trigger instances over the free
            // constants (Skolems included) into the matcher's e-graph — no
            // asserted fact, no merge, no new trust surface — and give the
            // matching schedules another round over them. Bounded by the
            // invention caps and gated away from the flood class by the
            // ground ceiling.
            // The ceiling is a hard gate, both on starting and on continuing:
            // a file that floods ground without help must not get extra term
            // traffic, and — measured on `QEpres/smtlib.678332` — an active
            // route allowed past the ceiling turns a ground=2 starved file
            // into a self-inflicted 8192-term flood (150+ invention steps
            // seeding joins that admit thousands of irrelevant instances
            // while the budget drains). The refutations this route wins are
            // small-ground refutations; past the ceiling the final ground
            // check is the better spend.
            if ground.len() <= ground_budget().invention_ceiling
                && deadline.is_none_or(|d| Instant::now() < d)
            {
                let seeded =
                    matcher.invent_starved_trigger_terms(arena, &assertions, &mut invention);
                let direct = matcher.invent_starved_universal_instances(
                    arena,
                    &assertions,
                    &mut invention,
                    &mut seen,
                    &mut ground,
                    &mut ground_derivations,
                    &mut generations,
                );
                if qprobe_enabled() && (seeded > 0 || !direct.is_empty()) {
                    eprintln!(
                        "QPROBE term-invention round={round} seeded={seeded} direct={} \
                         totals={}/{} ground={}",
                        direct.len(),
                        invention.invented_total,
                        invention.direct_total,
                        ground.len(),
                    );
                }
                if !direct.is_empty() {
                    // Direct instances flow through the same downstream path
                    // as matched ones (online session insertion, interleaved
                    // ground checks).
                    admitted = direct;
                } else if seeded > 0 {
                    last_round_duration = work_started.elapsed();
                    continue;
                }
            }
            if admitted.is_empty() {
                if qprobe_enabled() {
                    let triggerless = matcher
                        .quantifiers
                        .iter()
                        .filter(|q| q.pattern_indices.is_empty() && !q.vars.is_empty())
                        .count();
                    eprintln!(
                        "QPROBE egraph-fixpoint round={round} ground={} foralls={} \
                         patterns={} triggerless={triggerless} \
                         shared_assertions={} unattributed={} \
                         releases={} releases_at_throttle={} flood_slices={} \
                         flood_eager_kept={} flood_deep_seen={}",
                        ground.len(),
                        matcher.quantifiers.len(),
                        matcher.patterns.len(),
                        matcher.admission_census.shared_assertion_universals,
                        matcher.admission_census.unattributed,
                        matcher.admission_census.releases,
                        matcher.admission_census.releases_at_throttle,
                        matcher.admission_census.flood_slices,
                        matcher.admission_census.flood_eager_kept,
                        matcher.admission_census.flood_deep_seen,
                    );
                    matcher.qprobe_universal_census("fixpoint");
                    qprobe_discovery_census(discovery.as_ref(), "fixpoint");
                }
                record_nested_activation_stats(&matcher, discovery.as_ref());
                if floodprobe_enabled() {
                    eprintln!("FLOODPROBE fixpoint round={round} ground={}", ground.len());
                    floodprobe_cap_census(arena, &matcher, &ground_derivations, &assertions);
                }
                funnel.record(ground.len(), crate::live_instruments::Sampled::Complete);
                // A SHAPE exit only when the admission ceiling is NOT in
                // force. With the ground set at the cap, "nothing was admitted"
                // has a sufficient explanation that is not a fixpoint, and
                // `Fixpoint`'s detail would assert a conclusion this break
                // cannot support.
                loop_exit = if ground.len() >= ground_budget().join_ceiling {
                    InstantiationLoopExit::GroundSaturated
                } else {
                    InstantiationLoopExit::Fixpoint
                };
                break; // source, scoped-candidate, and invention fixpoint
            }
        }
        let online_outcome = online_clauses.as_mut().and_then(|session| {
            let outcome =
                session.add_checked_batch(arena, &assertions, &admitted, &ground_derivations);
            if outcome.is_some() {
                stats.online_solves += 1;
                stats.online_clauses = session.inserted_clauses;
            }
            outcome
        });
        match online_outcome {
            Some(CdcltOutcome::Unsat) => {
                if replay_online_refutation(
                    arena,
                    &ground,
                    config,
                    deadline,
                    stats,
                    &mut quantifier_cache,
                )? {
                    // The online CDCL(T) session found the conflict, but
                    // `replay_online_refutation` re-established it against
                    // `ground` -- so this is a ground refutation by the same
                    // instances as every other exit, and is certifiable.
                    *certificate =
                        collect_ground_derivations(arena, anchor, &ground, &ground_derivations);
                    return Ok(CheckResult::Unsat);
                }
                online_clauses = None;
            }
            Some(CdcltOutcome::Sat) => {}
            Some(CdcltOutcome::Unknown) | None => online_clauses = None,
        }
        // Record the matching/admission/session work only — the ground checks
        // run under their own (fractional) budgets, and counting them here
        // would make the headroom guard forecast check cost as round cost and
        // cut the extended rounds off after their first check.
        last_round_duration = work_started.elapsed();
        // Interleaved ground refutation checks at exponentially spaced rounds
        // (8, 16, 32, …): the retained CDCL(T) session skips the per-round QF
        // check while it stays satisfiable, so without these the extended
        // rounds would defer the only refutation-completing step to the final
        // check — which a deadline exit skips. The first check fires exactly
        // where the historical 8-round loop exited, preserving its reach.
        if online_clauses.is_some()
            && GroundCheckSchedule::for_session(true).due(round)
            && deadline.is_none_or(|d| Instant::now() < d)
            && matches!(
                quantifier_qf_refutation_check(
                    arena,
                    &ground,
                    config,
                    fractional_deadline(deadline, MID_LOOP_CHECK_BUDGET_DIVISOR),
                    stats,
                    &mut quantifier_cache
                )?,
                CheckResult::Unsat
            )
        {
            *certificate = collect_ground_derivations(arena, anchor, &ground, &ground_derivations);
            return Ok(CheckResult::Unsat);
        }
    }
    if !nested.is_empty() {
        let detail: Vec<String> = matcher
            .quantifiers
            .iter()
            .enumerate()
            .filter(|(_, quantifier)| !quantifier.active)
            .map(|(index, quantifier)| {
                let (emitted, starved) = matcher.join_stats.get(index).copied().unwrap_or((0, 0));
                format!(
                    "vars={} triggers={} tuples={emitted} starved={starved}",
                    quantifier.vars.len(),
                    quantifier.pattern_indices.len(),
                )
            })
            .collect();
        crate::auto::qtrace(
            "nested-quant",
            trace_start,
            &format!("nested-activity | {}", detail.join(" | ")),
        );
    }
    // The dump label was `"fixpoint-or-break"` -- an accurate name for a merged
    // bucket. It is now the exit that actually fired.
    qgrounddump(arena, &ground, &generations, loop_exit.census_kind());
    if qprobe_enabled() {
        eprintln!(
            "QPROBE loop-exit kind={} exit={loop_exit:?} rounds={rounds_entered} ground={}",
            loop_exit.census_kind(),
            ground.len(),
        );
        // The fixpoint exit prints its own table before `break`ing here; the
        // other two breaks (`GrowthHeadroom`, the round ceiling) used to print
        // none, which is why ADR-2120 §7a found 35 of 53 cores with no
        // per-universal row at all. One table per loop exit, never two.
        if !matches!(
            loop_exit,
            InstantiationLoopExit::Fixpoint | InstantiationLoopExit::GroundSaturated
        ) {
            matcher.qprobe_universal_census(loop_exit.census_kind());
            qprobe_discovery_census(discovery.as_ref(), loop_exit.census_kind());
        }
    }
    if !matches!(
        loop_exit,
        InstantiationLoopExit::Fixpoint | InstantiationLoopExit::GroundSaturated
    ) {
        record_nested_activation_stats(&matcher, discovery.as_ref());
    }
    let finished = finish_quantified_ground_check(
        arena,
        &ground,
        config,
        deadline,
        stats,
        &mut quantifier_cache,
        &generations,
        loop_exit,
        rounds_entered,
    )?;
    if matches!(finished, CheckResult::Unsat) {
        *certificate = collect_ground_derivations(arena, anchor, &ground, &ground_derivations);
    } else {
        // The break exits DO reach the final check -- but they hand it the
        // shared `deadline`, which by this point can be expired, in which case
        // the check returns `egraph_timeout` without looking at anything. So
        // "the finish ran" and "the set was examined" are different claims, and
        // the give-up string cannot tell them apart. Replay here on a fresh
        // budget so the instrument covers all of the loop's exits rather than
        // only the ones that return early.
        held_set_replay_probe(
            arena,
            &ground,
            config,
            &mut quantifier_cache,
            rounds_entered,
            loop_exit.census_kind(),
        );
    }
    Ok(finished)
}

/// Which schedule the interleaved ground check runs on (ADR-2130).
///
/// # Why this is a named type and not two inline conditions
///
/// It was two inline conditions, seven hundred lines apart, selected by
/// `online_clauses.is_none()` — and what that selection actually does was
/// stated WRONGLY in this file, in its config-registry entry, and in the first
/// draft of [ADR-2124], all at once. The claim was that a live session
/// suppresses the cold check. It does not; it moves the check to a different
/// schedule, and the two schedules agree from round
/// [`GROUND_CHECK_SCHEDULE_SPLIT_ROUNDS`] onward. The measurement that exposed
/// it is that **38 of 53 cores ran an IDENTICAL number of cold checks in both
/// arms**, which suppression cannot produce.
///
/// A difference that three documents described wrongly while the code was two
/// correct conditions is a difference that should not be spelled out at its use
/// sites. Naming it puts the two schedules side by side, where the seven-round
/// gap between them is visible without holding both call sites in mind, and
/// gives the config registry something to attach the measurement to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum GroundCheckSchedule {
    /// No live session: every round of the historical window, then the
    /// exponential tail. Rounds 0,1,2,3,4,5,6, then 7, 15, 31, 63, …
    PerRoundThenExponential,
    /// A live session: the exponential tail alone. Rounds 7, 15, 31, 63, …
    ///
    /// The session is what licenses dropping the per-round checks — it is
    /// carrying the accumulated ground set warm, so a refutation that the cold
    /// check would have found on round 3 is one the session can find itself.
    ExponentialOnly,
}

/// The round at which the two schedules stop differing: one below
/// `instantiation_cadence()`, which is `7` at the shipped
/// [`MAX_INSTANTIATION_ROUNDS`].
///
/// Not a tunable of its own. It is DERIVED from the cadence so an override
/// moves both schedules together, and it is a named function rather than an
/// inline `- 1` because it is the one number the two schedules differ by and
/// the number the config registry's entry is about.
///
/// Both arms of [`GroundCheckSchedule::due`] are written in terms of it, which
/// is what makes the seven-round gap structural rather than a coincidence of
/// two conditions that happen to line up: below it the session-less schedule
/// fires and the live-session one does not; at and above it they are the same
/// exponential test.
fn ground_check_split_round() -> usize {
    instantiation_cadence().saturating_sub(1)
}

impl GroundCheckSchedule {
    /// The schedule a loop with (or without) a live retained session runs on.
    ///
    /// This is the whole of what `online_clauses.is_none()` selected.
    fn for_session(has_live_session: bool) -> Self {
        if has_live_session {
            Self::ExponentialOnly
        } else {
            Self::PerRoundThenExponential
        }
    }

    /// Whether the interleaved ground check is due on `round` (0-based).
    fn due(self, round: usize) -> bool {
        let exponential = (round + 1).is_power_of_two();
        let split = ground_check_split_round();
        match self {
            // `round <= split` is `round < instantiation_cadence()`.
            Self::PerRoundThenExponential => round <= split || exponential,
            // `round >= split` is `round + 1 >= instantiation_cadence()`.
            Self::ExponentialOnly => round >= split && exponential,
        }
    }
}

/// Whether the encoded session fits inside [`ONLINE_QUANTIFIER_LIMITS`], and
/// records the crossing under the registry key when it does not.
///
/// The record is required by `config_registry`'s coverage ratchet: the entry is
/// `Signal::None`, so declining here is invisible to the caller — which sees
/// only the (correct) fresh quantifier-free route — and without a record the
/// crossing is unattributable. A `--trace` run then says which of the three
/// ceilings disabled the retained accelerator and by how much. The three share
/// one key because they share one constant and one decline.
fn within_online_quantifier_limits(
    var_count: usize,
    clauses: &[Vec<crate::euf_egraph::Lit>],
    limits: OnlineQuantifierLimits,
) -> bool {
    let literal_count = clauses.iter().map(Vec::len).sum::<usize>();
    let (observed, bound) = if var_count > limits.variables {
        (var_count, limits.variables)
    } else if clauses.len() > limits.clauses {
        (clauses.len(), limits.clauses)
    } else if literal_count > limits.literals {
        (literal_count, limits.literals)
    } else {
        return true;
    };
    crate::config_registry::note_crossed(
        "crates/axeyum-solver/src/qinst_egraph.rs::ONLINE_QUANTIFIER_LIMITS",
        observed as u64,
        bound as u64,
    );
    false
}

/// Appends the ground set's arithmetic ORDER atoms to `atom_terms` (ADR-2130).
///
/// This is what makes `Encoder::encode` hand those terms their reserved theory
/// variable instead of reaching its abstraction arm. Without it the arithmetic
/// sub-theory never sees a comparison that was in the ORIGINAL assertions, no
/// matter what later instances do — and per
/// `bench-results/quant-session-arith-20260916/SIZING-ledger.txt` that is 53 of
/// the 77 arithmetic-bearing files, the larger half.
///
/// A SECOND pass with its own `seen` set, run AFTER the `EUF` atoms, so the
/// existing atom indices are byte for byte what they were at levels 0 and 1 and
/// only the tail is new. A level that renumbered the existing atoms would not be
/// comparable to the levels below it, and the whole A/B rests on that
/// comparability.
///
/// Returns `false` when the caller's deadline passed mid-walk, which the caller
/// turns into a declined session rather than a partial atom list.
fn append_session_lia_atoms(
    arena: &TermArena,
    ground: &[TermId],
    deadline: Option<Instant>,
    atom_terms: &mut Vec<TermId>,
) -> bool {
    let mut seen = HashSet::new();
    let mut found = Vec::new();
    for &assertion in ground {
        if deadline.is_some_and(|deadline| Instant::now() >= deadline) {
            return false;
        }
        crate::qinst_session_theory::collect_session_lia_atoms(
            arena, assertion, &mut found, &mut seen,
        );
    }
    let already: HashSet<TermId> = atom_terms.iter().copied().collect();
    for atom in found {
        if !already.contains(&atom) {
            atom_terms.push(atom);
        }
    }
    true
}

/// Whether the session-less per-round ground check is due: every round inside
/// the historical [`MAX_INSTANTIATION_ROUNDS`] window, then rounds whose
/// 1-based index is a power of two (the same cadence as the retained-session
/// interleaved checks).
fn interleaved_check_due(round: usize) -> bool {
    GroundCheckSchedule::PerRoundThenExponential.due(round)
}

/// Which of the three deadline exits that shared one give-up string fired.
///
/// # Why this exists
///
/// [`InstantiationLoopExit`] split the loop's *break* exits because one string
/// covered three of them and only one was a round budget. It did not go far
/// enough: the loop has more exits than that enum has variants, and the ones it
/// does not cover **return early instead of breaking**, so they never reach
/// `finish_quantified_ground_check` and never appear as an
/// `InstantiationLoopExit` at all. All three emitted the identical string
/// `"e-matching: instantiation time budget exhausted"`, which is precisely the
/// merged-label shape ADR-1956 was written about — ADR-1956's own "other"
/// bucket reported four rows under this string without splitting it.
///
/// The three have different readings, and two of them have a remedy the third
/// does not:
///
/// - [`RoundHead`](Self::RoundHead) — the deadline had already passed when a
///   round was about to start. The accumulated ground set is **discarded
///   without a final check**: `finish_quantified_ground_check`, including its
///   strictly-additive shallow-generation subset pass, never runs on it.
/// - [`MidRound`](Self::MidRound) — the deadline passed at an interleaved
///   check inside a round. **This exit does NOT mean the set went unexamined**,
///   and the wording here was wrong until it was measured: the exit sits
///   immediately after `quantifier_qf_refutation_check` over the same `ground`
///   and fires only when that check has just returned non-`Unsat` -- on the
///   full shared deadline for rounds inside the cadence window. So the set was
///   CHECKED and NOT DECIDED, the check having consumed the remainder of the
///   budget. "Examined but undecided" and "never looked at" have opposite
///   remedies, which is the whole reason these exits are named separately.
/// - [`GroundCheck`](Self::GroundCheck) — a quantifier-free check was reached
///   with no remaining budget to give it. Nothing was discarded; there was
///   simply no clock. This one is a genuine clock exit and has no round in it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum InstantiationTimeoutSite {
    /// The clock expired before instantiation admission completed.
    Admission,
    /// Deadline already passed at the top of a round; ground set discarded.
    RoundHead,
    /// Deadline passed inside a round, at an interleaved check; set discarded.
    MidRound,
    /// A quantifier-free check was invoked with no remaining budget.
    GroundCheck,
}

impl InstantiationTimeoutSite {
    /// The `unknown` detail this site gives up with.
    ///
    /// Each detail is a suffix on the historical string rather than
    /// a replacement, so a census keyed on the old text still matches and a
    /// census keyed on the new text can tell them apart.
    #[must_use]
    fn detail(self) -> &'static str {
        match self {
            Self::Admission => "e-matching: instantiation time budget exhausted during admission",
            Self::RoundHead => {
                "e-matching: instantiation time budget exhausted at a round head \
                 (no final ground check ran on the accumulated set)"
            }
            Self::MidRound => {
                "e-matching: instantiation time budget exhausted mid-round \
                 (the interleaved ground check did not decide the set inside the deadline)"
            }
            Self::GroundCheck => {
                "e-matching: instantiation time budget exhausted before a ground check"
            }
        }
    }

    /// The short label used by the `qgrounddump` reason and the census.
    #[must_use]
    fn census_kind(self) -> &'static str {
        match self {
            Self::Admission => "timeout-admission",
            Self::RoundHead => "timeout-round-head",
            Self::MidRound => "timeout-mid-round",
            Self::GroundCheck => "timeout-ground-check",
        }
    }
}

/// Prints the deadline exits under plain `AXEYUM_QPROBE`, in the same shape as
/// the `break`-exit line further down.
///
/// # Why this exists
///
/// The `break` exits already printed a `QPROBE loop-exit` line and the deadline
/// exits printed nothing, so a census reading that line could only ever see
/// three of the loop's seven exits and would report the deadline exits as
/// "did not reach an exit". An instrument blind to four of seven exits names
/// whichever cause it can see rather than the binding one.
/// The `AXEYUM_QPROBE` line for the lazy-discovery driver at a loop exit
/// (ADR-2149): how many registrations instantiation exposed, how many of them
/// were never compiled because the rebuild budget was spent first, and what
/// the staged replacements amounted to. `none` when the loop held no
/// registrations and so allocated no driver.
fn qprobe_discovery_census(discovery: Option<&NestedDiscovery>, exit: &str) {
    if !qprobe_enabled() {
        return;
    }
    match discovery {
        Some(discovery) => eprintln!(
            "QPROBE nested-discovery exit={exit} registered={} uncompiled={} rebuilds={} \
             positive={} staged={} promoted={} rejected={} rejected_checker={}",
            discovery.discovered_registrations,
            discovery.pending_registrations.len(),
            discovery.rebuilds,
            discovery.positive_instances,
            discovery.admitted_ground,
            discovery.promoted,
            discovery.rejected,
            discovery.rejected_by_checker,
        ),
        None => eprintln!("QPROBE nested-discovery exit={exit} none"),
    }
}

fn timeout_exit_probe(site: InstantiationTimeoutSite, rounds_entered: usize, ground: usize) {
    if qprobe_enabled() {
        eprintln!(
            "QPROBE loop-exit kind={} exit={site:?} rounds={rounds_entered} ground={ground}",
            site.census_kind(),
        );
    }
}

/// The fresh budget, in milliseconds, for the held-set replay probe, or `None`
/// when the probe is off.
///
/// Off by default and costing one environment lookup when off. An unparseable
/// or zero value resolves to off, so a typo cannot silently turn a measurement
/// arm into a no-op that still prints nothing and looks the same.
#[must_use]
fn held_set_replay_budget_ms() -> Option<u64> {
    let raw = std::env::var("AXEYUM_QPROBE_HELD_SET_REPLAY").ok()?;
    let parsed: u64 = raw.trim().parse().ok()?;
    (parsed > 0).then_some(parsed)
}

/// The smallest discarded ground set the replay probe will spend its budget on.
///
/// # Why this exists
///
/// The probe is **not free**: it burns real wall clock inside a solve whose rung
/// deadline has already passed, so every replay it performs takes the root
/// budget away from whatever would have run next. Measured on
/// `UFNIA/2019-Preiner`, a query reaches this exit twice — once early holding
/// **11** ground terms and once late holding **1,643** — and an ungated probe
/// spends its whole allowance on the 11-term set and then never reaches the
/// 1,643-term one at all. An instrument that systematically samples the least
/// interesting member of a population is worse than none, because its zero
/// reads like a finding.
///
/// Unset is `0` — replay every exit, the ungated behaviour.
#[must_use]
fn held_set_replay_min_ground() -> usize {
    std::env::var("AXEYUM_QPROBE_HELD_SET_REPLAY_MIN_GROUND")
        .ok()
        .and_then(|raw| raw.trim().parse().ok())
        .unwrap_or(0)
}

/// Diagnostic: at a deadline exit that **discards** the accumulated ground set,
/// ask whether that set was already unsatisfiable — then throw the answer away.
///
/// # Why this exists
///
/// [`InstantiationTimeoutSite::RoundHead`] and
/// [`InstantiationTimeoutSite::MidRound`] return before
/// `finish_quantified_ground_check`, so the set they are holding has never been
/// checked. "We hold an unsat set and never looked" and "we hold an
/// insufficient set" produce the **identical** `unknown`, and no aggregate
/// count can separate them. This probe separates them, on a budget unrelated to
/// the rung deadline (which has by definition already passed).
///
/// Its verdict is **printed, never acted on** — the same discipline as the
/// clause-shape probe further down this file. The caller returns the original
/// `egraph_timeout` regardless, so an arm with this variable set measures the
/// shipped verdict plus some extra wall time, and never a different verdict.
fn held_set_replay_probe(
    arena: &mut TermArena,
    ground: &[TermId],
    config: &SolverConfig,
    cache: &mut QuantifierTermCache,
    rounds_entered: usize,
    exit_label: &str,
) {
    let Some(budget_ms) = held_set_replay_budget_ms() else {
        return;
    };
    let min_ground = held_set_replay_min_ground();
    if ground.len() < min_ground {
        // Reported, not silently skipped: a probe that omits rather than
        // refuses turns its output into a measurement of the accepted subset
        // while still reading as a measurement of the set.
        eprintln!(
            "QPROBE held-set-replay-skipped exit={exit_label} ground={} rounds={rounds_entered} min_ground={min_ground}",
            ground.len(),
        );
        return;
    }
    let started = Instant::now();
    let replay_deadline = started.checked_add(std::time::Duration::from_millis(budget_ms));
    // A separate stats sink: the probe must not move the shipped counters, or
    // an arm with it on would differ from the shipped arm in the artifacts as
    // well as the wall clock.
    let mut probe_stats = QuantifierLoopStats::default();
    // `unknown` is ambiguous exactly where this measurement needs precision: a
    // ground checker that RAN OUT OF TIME on the set and one that DECLINED the
    // fragment are different findings with opposite remedies, and both print
    // `unknown`. The kind and detail are carried through so the census can tell
    // them apart instead of naming whichever it guesses.
    let (verdict, why) = match quantifier_qf_refutation_check(
        arena,
        ground,
        config,
        replay_deadline,
        &mut probe_stats,
        cache,
    ) {
        Ok(CheckResult::Unsat) => ("unsat", String::new()),
        Ok(CheckResult::Sat(_)) => ("sat", String::new()),
        Ok(CheckResult::Unknown(reason)) => (
            "unknown",
            format!(" why={:?}|{}", reason.kind, reason.detail.replace(' ', "_")),
        ),
        Err(error) => ("error", format!(" why=Error|{error}").replace(' ', "_")),
    };
    eprintln!(
        "QPROBE held-set-replay exit={exit_label} ground={} rounds={rounds_entered} verdict={verdict} ms={} budget_ms={budget_ms}{why}",
        ground.len(),
        started.elapsed().as_millis(),
    );
}

fn egraph_timeout(site: InstantiationTimeoutSite) -> CheckResult {
    CheckResult::Unknown(UnknownReason {
        kind: UnknownKind::Timeout,
        detail: site.detail().to_owned(),
    })
}

fn egraph_ground_limit() -> CheckResult {
    CheckResult::Unknown(UnknownReason {
        kind: UnknownKind::ResourceLimit,
        detail: "e-matching: ground-term count budget exhausted".to_owned(),
    })
}

enum CandidateFixpointStep {
    Refuted,
    Added(Vec<TermId>),
    Disable,
    NoProgress,
}

#[allow(clippy::too_many_arguments)]
fn scoped_candidate_fixpoint_step(
    arena: &mut TermArena,
    assertions: &[TermId],
    ground: &mut Vec<TermId>,
    config: &SolverConfig,
    matcher: &mut IncrementalEmatchSession,
    online_clauses: &mut Option<OnlineQuantifierClauseSession>,
    seen: &mut HashSet<TermId>,
    ground_derivations: &mut HashMap<TermId, QuantifierGroundDerivation>,
    generations: &mut TermGenerations,
    deadline: Option<Instant>,
    stats: &mut QuantifierLoopStats,
    cache: &mut QuantifierTermCache,
) -> Result<CandidateFixpointStep, SolverError> {
    let Some(session) = online_clauses.as_mut() else {
        return Ok(CandidateFixpointStep::NoProgress);
    };
    let outcome = if let Some(outcome) = session.last_outcome {
        outcome
    } else {
        stats.online_solves += 1;
        let outcome = session.solve_current();
        stats.online_clauses = session.inserted_clauses;
        outcome
    };
    match outcome {
        CdcltOutcome::Unsat => {
            if replay_online_refutation(arena, ground, config, deadline, stats, cache)? {
                return Ok(CandidateFixpointStep::Refuted);
            }
            *online_clauses = None;
            Ok(CandidateFixpointStep::NoProgress)
        }
        CdcltOutcome::Unknown => {
            *online_clauses = None;
            Ok(CandidateFixpointStep::NoProgress)
        }
        CdcltOutcome::Sat => {
            let candidate_equalities = session.true_equality_terms(arena);
            stats.candidate_checks += 1;
            stats.candidate_equalities += candidate_equalities.len();
            let Some(candidate) =
                matcher.scoped_candidate_instances(arena, &candidate_equalities, deadline)
            else {
                return Ok(CandidateFixpointStep::Disable);
            };
            stats.candidate_instances += candidate.batch.urgent.len();
            stats.candidate_pattern_executions += candidate.pattern_executions;
            stats.candidate_applications_scanned += candidate.applications_scanned;
            let GeneratedGroundBatch {
                urgent,
                derivations,
                ..
            } = candidate.batch;
            let mut census = std::mem::take(&mut matcher.admission_census);
            let added = admit_generated_ground(
                arena,
                assertions,
                &urgent,
                seen,
                ground,
                ground_derivations,
                &derivations,
                generations,
                &mut census,
            );
            matcher.admission_census = census;
            Ok(CandidateFixpointStep::Added(added))
        }
    }
}

fn replay_online_refutation(
    arena: &mut TermArena,
    ground: &[TermId],
    config: &SolverConfig,
    deadline: Option<Instant>,
    stats: &mut QuantifierLoopStats,
    cache: &mut QuantifierTermCache,
) -> Result<bool, SolverError> {
    Ok(matches!(
        quantifier_qf_refutation_check(arena, ground, config, deadline, stats, cache)?,
        CheckResult::Unsat
    ))
}

fn partition_top_level_foralls(
    arena: &TermArena,
    assertions: &[TermId],
) -> (Vec<TermId>, Vec<TermId>) {
    assertions.iter().copied().partition(|&assertion| {
        !matches!(arena.node(assertion), TermNode::App { op, .. } if matches!(op, Op::Forall(_)))
    })
}

/// Refutes a closed universal sentence by solving its existentially witnessed
/// negated body once. A satisfiable negation makes the top-level universal false;
/// every other outcome declines to ordinary instantiation. The valid direction
/// is handled by `quant_valid_universal` before this route.
fn try_closed_universal_refutations(
    arena: &mut TermArena,
    foralls: &[TermId],
    config: &SolverConfig,
    deadline: Option<Instant>,
) -> Result<bool, SolverError> {
    for &quantifier in foralls {
        let Some(remaining) = config_with_remaining_timeout(config, deadline) else {
            return Ok(false);
        };
        if let Some(CheckResult::Unsat) = refute_closed_universal(arena, quantifier, &remaining)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Runs narrow checked refuters and ADR-0095/0097/0099 instance proposers. The
/// predecessor-recurrence route proves its sign result directly from exact
/// original-IR structure; the remaining routes require an independent theorem
/// checker to recognize the source universal before the ordinary QF solver tests
/// a proposed instance. No untrusted match is itself a verdict.
fn try_targeted_quantifier_refutations(
    arena: &mut TermArena,
    ground: &[TermId],
    foralls: &[TermId],
    config: &SolverConfig,
    deadline: Option<Instant>,
    stats: &mut QuantifierLoopStats,
) -> Result<bool, SolverError> {
    for &quantifier in foralls {
        if predecessor_recurrence_sign_refutation(arena, ground, quantifier) {
            return Ok(true);
        }
    }
    for &quantifier in foralls {
        if crate::quant_nested_xor_cert::int_nested_xor_refutation(arena, &[quantifier]).is_some()
            && let Some(instance) = nested_xor_discriminator_instance(arena, quantifier)?
        {
            let mut probe = ground.to_vec();
            probe.push(instance);
            if matches!(
                quantifier_qf_check(arena, &probe, config, deadline, stats)?,
                CheckResult::Unsat
            ) {
                return Ok(true);
            }
        }
    }
    for &quantifier in foralls {
        if crate::quant_residue_cert::int_euclidean_residue_refutation(arena, &[quantifier])
            .is_some()
            && let Some(instance) = euclidean_residue_instance(arena, quantifier)?
        {
            let mut probe = ground.to_vec();
            probe.push(instance);
            if matches!(
                quantifier_qf_check(arena, &probe, config, deadline, stats)?,
                CheckResult::Unsat
            ) {
                return Ok(true);
            }
        }
    }
    for &quantifier in foralls {
        if crate::quant_affine_growth_cert::int_affine_growth_refutation(arena, &[quantifier])
            .is_some()
            && let Some(instances) = affine_growth_instances(arena, quantifier)?
        {
            let mut probe = ground.to_vec();
            probe.extend(instances);
            if matches!(
                quantifier_qf_check(arena, &probe, config, deadline, stats)?,
                CheckResult::Unsat
            ) {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

const MAX_PREDECESSOR_RECURRENCE_INDEX: i128 = 64;

axeyum_ir::cap_lever! {
    /// The effective value of [`MAX_PREDECESSOR_RECURRENCE_INDEX`]: the compiled default, or
    /// `AXEYUM_MAX_PREDECESSOR_RECURRENCE_INDEX` when that variable is set.
    ///
    /// A measurement lever, not a tuning knob. With the variable unset this is
    /// exactly `MAX_PREDECESSOR_RECURRENCE_INDEX`, so the shipped binary is unchanged; a malformed
    /// value is refused rather than silently defaulted. See
    /// [`axeyum_ir::config_lever`] for the contract.
    fn max_predecessor_recurrence_index() -> i128 = "AXEYUM_MAX_PREDECESSOR_RECURRENCE_INDEX" or MAX_PREDECESSOR_RECURRENCE_INDEX;
}

/// Proves a bounded sign contradiction for
/// `f(0)=b ∧ ∀x>0. f(x)=c*f(x-1)`. Integer induction gives
/// `sign(f(n)) = sign(b) * sign(c)^n` (with zero absorbing), so a contrary
/// strict sign assertion is impossible. Every source term is matched exactly;
/// no expanded `c^n` value is computed, avoiding overflow on bignumber rows.
fn predecessor_recurrence_sign_refutation(
    arena: &TermArena,
    ground: &[TermId],
    quantifier: TermId,
) -> bool {
    let (binders, body) = peel_foralls(arena, quantifier);
    let [binder] = binders.as_slice() else {
        return false;
    };
    if arena.symbol(*binder).1 != Sort::Int {
        return false;
    }
    let Some((function, coefficient)) = match_predecessor_recurrence(arena, body, *binder) else {
        return false;
    };

    let mut bases = Vec::new();
    let mut sign_targets = Vec::new();
    for &assertion in ground {
        if let Some(base) = match_recurrence_base(arena, assertion, function) {
            bases.push(base);
        }
        if let Some(target) = match_recurrence_sign_target(arena, assertion, function) {
            sign_targets.push(target);
        }
    }
    for base in bases {
        for &(index, requires_positive) in &sign_targets {
            let sign = if coefficient == 0 {
                0
            } else if coefficient < 0 && index % 2 != 0 {
                -base.signum()
            } else {
                base.signum()
            };
            if (requires_positive && sign <= 0) || (!requires_positive && sign >= 0) {
                return true;
            }
        }
    }
    false
}

fn is_binder_predecessor(arena: &TermArena, term: TermId, binder: SymbolId) -> bool {
    let TermNode::App { op, args } = arena.node(term) else {
        return false;
    };
    match op {
        Op::IntSub if args.len() == 2 => {
            matches!(arena.node(args[0]), TermNode::Symbol(symbol) if *symbol == binder)
                && search_int_constant(arena, args[1]) == Some(1)
        }
        Op::IntAdd if args.len() == 2 => {
            (matches!(arena.node(args[0]), TermNode::Symbol(symbol) if *symbol == binder)
                && search_int_constant(arena, args[1]) == Some(-1))
                || (matches!(arena.node(args[1]), TermNode::Symbol(symbol) if *symbol == binder)
                    && search_int_constant(arena, args[0]) == Some(-1))
        }
        _ => false,
    }
}

fn match_predecessor_recurrence(
    arena: &TermArena,
    body: TermId,
    binder: SymbolId,
) -> Option<(FuncId, i128)> {
    let TermNode::App {
        op: Op::BoolImplies,
        args,
    } = arena.node(body)
    else {
        return None;
    };
    let [guard, equation] = &**args else {
        return None;
    };
    if !is_positive_binder_guard(arena, *guard, binder) {
        return None;
    }
    let TermNode::App { op: Op::Eq, args } = arena.node(*equation) else {
        return None;
    };
    let [left, right] = &**args else {
        return None;
    };
    match_recurrence_equation_sides(arena, *left, *right, binder)
        .or_else(|| match_recurrence_equation_sides(arena, *right, *left, binder))
}

fn match_recurrence_equation_sides(
    arena: &TermArena,
    direct: TermId,
    product: TermId,
    binder: SymbolId,
) -> Option<(FuncId, i128)> {
    let (function, argument) = as_unary_apply(arena, direct)?;
    if !matches!(arena.node(argument), TermNode::Symbol(symbol) if *symbol == binder) {
        return None;
    }
    let TermNode::App {
        op: Op::IntMul,
        args,
    } = arena.node(product)
    else {
        return None;
    };
    let [left, right] = &**args else {
        return None;
    };
    for (constant, recurrence) in [(*left, *right), (*right, *left)] {
        let Some(coefficient) = search_int_constant(arena, constant) else {
            continue;
        };
        let Some((found, predecessor)) = as_unary_apply(arena, recurrence) else {
            continue;
        };
        if found == function && is_binder_predecessor(arena, predecessor, binder) {
            return Some((function, coefficient));
        }
    }
    None
}

fn is_positive_binder_guard(arena: &TermArena, term: TermId, binder: SymbolId) -> bool {
    let TermNode::App { op, args } = arena.node(term) else {
        return false;
    };
    let [left, right] = &**args else {
        return false;
    };
    match op {
        Op::IntGt => {
            matches!(arena.node(*left), TermNode::Symbol(symbol) if *symbol == binder)
                && search_int_constant(arena, *right) == Some(0)
        }
        Op::IntLt => {
            search_int_constant(arena, *left) == Some(0)
                && matches!(arena.node(*right), TermNode::Symbol(symbol) if *symbol == binder)
        }
        _ => false,
    }
}

fn match_recurrence_base(arena: &TermArena, term: TermId, function: FuncId) -> Option<i128> {
    let TermNode::App { op: Op::Eq, args } = arena.node(term) else {
        return None;
    };
    let [left, right] = &**args else {
        return None;
    };
    for (application, value) in [(*left, *right), (*right, *left)] {
        let Some((found, argument)) = as_unary_apply(arena, application) else {
            continue;
        };
        if found == function && search_int_constant(arena, argument) == Some(0) {
            return search_int_constant(arena, value);
        }
    }
    None
}

fn match_recurrence_sign_target(
    arena: &TermArena,
    term: TermId,
    function: FuncId,
) -> Option<(i128, bool)> {
    let TermNode::App { op, args } = arena.node(term) else {
        return None;
    };
    let [left, right] = &**args else {
        return None;
    };
    let (application, requires_positive) = match op {
        Op::IntLt if search_int_constant(arena, *right) == Some(0) => (*left, false),
        Op::IntLt if search_int_constant(arena, *left) == Some(0) => (*right, true),
        Op::IntGt if search_int_constant(arena, *right) == Some(0) => (*left, true),
        Op::IntGt if search_int_constant(arena, *left) == Some(0) => (*right, false),
        _ => return None,
    };
    let (found, argument) = as_unary_apply(arena, application)?;
    let index = search_int_constant(arena, argument)?;
    (found == function && (1..=max_predecessor_recurrence_index()).contains(&index))
        .then_some((index, requires_positive))
}

fn as_unary_apply(arena: &TermArena, term: TermId) -> Option<(FuncId, TermId)> {
    let TermNode::App {
        op: Op::Apply(function),
        args,
    } = arena.node(term)
    else {
        return None;
    };
    let [argument] = &**args else {
        return None;
    };
    Some((*function, *argument))
}

fn quantifier_qf_check(
    arena: &mut TermArena,
    ground: &[TermId],
    config: &SolverConfig,
    deadline: Option<Instant>,
    stats: &mut QuantifierLoopStats,
) -> Result<CheckResult, SolverError> {
    stats.qf_checks += 1;
    let Some(remaining) = config_with_remaining_timeout(config, deadline) else {
        return Ok(egraph_timeout(InstantiationTimeoutSite::GroundCheck));
    };
    check_auto(arena, ground, &remaining)
}

#[allow(clippy::too_many_arguments)]
fn admit_next_source_batch(
    arena: &mut TermArena,
    assertions: &[TermId],
    matcher: &mut IncrementalEmatchSession,
    seen: &mut HashSet<TermId>,
    ground: &mut Vec<TermId>,
    retained: &mut HashMap<TermId, QuantifierGroundDerivation>,
    generations: &mut TermGenerations,
    deadline: Option<Instant>,
    policy: RelevancePolicy,
    funnel: &mut RelevanceFunnel,
) -> Vec<TermId> {
    matcher.extend_ground_with_derivations(arena, ground, retained);
    let GeneratedGroundBatch {
        mut urgent,
        units,
        mut deferred,
        derivations,
        redundant,
    } = collect_generated_ground(matcher, arena, assertions, deadline);
    funnel.redundant_at_generation += redundant;
    urgent.sort_by_key(|term| term.index());
    urgent.dedup();
    deferred.sort_by_key(|term| term.index());
    deferred.dedup();

    let urgent_candidates = urgent.len();
    let unit_candidates = units.len();
    let deferred_candidates = deferred.len();
    // Conflict AND unit/propagation traffic is admitted eagerly and
    // unbudgeted, exactly as the historical single urgent pool (index-sorted
    // merge). A measured attempt to budget the unit pool shallow-first
    // regressed three unit-heavy refuters that main solves in ~3s by dumping
    // units fast (uf.590503, uf.651233, x2015..1276224 all went
    // unsat -> unknown) while flipping none of the unit-flood files — the
    // unit budget was net-negative, so only the deferred pool is budgeted.
    urgent.extend(units);
    urgent.sort_by_key(|term| term.index());
    urgent.dedup();
    // The census is taken out for the round: the pools below need `&mut` on it
    // while `budget_flood_slice` reads the matcher.
    let mut census = std::mem::take(&mut matcher.admission_census);
    let mut admitted = admit_generated_ground(
        arena,
        assertions,
        &urgent,
        seen,
        ground,
        retained,
        &derivations,
        generations,
        &mut census,
    );
    let mut pool = "urgent";
    // Once urgent traffic is exhausted, release unresolved clauses so mutually
    // constraining instances preserve the legacy loop's reach.
    if admitted.is_empty() || release_deferred_with_urgent() {
        if ground.len() >= policy.throttle_min_ground {
            let bools = BooleanUnitValuation::new(policy.criterion, arena, matcher, ground);
            deferred = budget_flood_slice(
                arena,
                matcher,
                &bools,
                deferred,
                seen,
                &derivations,
                generations,
                policy,
                funnel,
                &mut census,
            );
        }
        let released = admit_generated_ground(
            arena,
            assertions,
            &deferred,
            seen,
            ground,
            retained,
            &derivations,
            generations,
            &mut census,
        );
        if admitted.is_empty() {
            // Shipped path, byte-identical: `admitted` was empty, so this is
            // the historical assignment and the historical ORDER. The loop is
            // perturbation-sensitive; the merge below is the experiment arm's
            // and must not reach the shipped one.
            admitted = released;
            pool = "deferred";
        } else {
            admitted.extend(released);
            admitted.sort_by_key(|term| term.index());
            admitted.dedup();
            pool = "urgent+deferred";
        }
        census.releases += usize::from(census.enabled);
        if ground.len() >= policy.throttle_min_ground {
            census.releases_at_throttle += usize::from(census.enabled);
        }
    } else {
        // The deferred pool was NEVER OFFERED this round: urgent/unit traffic
        // admitted first and the gate above is `admitted.is_empty()`. These
        // candidates are re-materialized next round, so this counts round-tuples,
        // not distinct lost instances -- but a universal whose entire output is
        // deferred and whose file always has urgent traffic never gets a turn.
        census.charge(&deferred, &derivations, |rejects| {
            &mut rejects.pool_unreleased
        });
    }
    matcher.admission_census = census;
    if floodprobe_enabled() {
        eprintln!(
            "FLOODPROBE round-admit urgent_cand={urgent_candidates} unit_cand={unit_candidates} \
             deferred_cand={deferred_candidates} admitted={} pool={pool} ground={}",
            admitted.len(),
            ground.len(),
        );
    }
    admitted
}

/// Flood-regime slicing for the deferred admission pool, and the loop's one
/// instance-SELECTION point: everything [`RelevancePolicy`] can act on, it acts
/// on here.
///
/// Pools at or under `policy.round_admission_cap` pass through untouched
/// (byte-identical historical admission). Larger pools keep every candidate at
/// or under `policy.eager_generation_max` eagerly, in the historical index order
/// (Z3's `qi.eager_threshold`: shallow-derivation instances are never
/// delayed — delaying them was measured to lose ~3-4s refuters that win off
/// the dump itself), and narrow only the deeper-derived remainder to the
/// shallowest-generation slice of the candidates NOT yet admitted (the pool
/// re-materializes already-admitted instances every round; without the `seen`
/// filter the deep prefix is all stale and the loop reaches a false fixpoint
/// with thousands of unseen candidates waiting). The deep remainder is never
/// dropped — the retained matcher re-materializes and re-classifies it
/// (possibly as a conflict by then) on every later round.
///
/// Under [`RelevancePolicy::SHIPPED`] that is the whole function: the early
/// return below is the historical body verbatim, and no candidate is scored.
/// Under a selecting arm the deep remainder is additionally scored by
/// [`clause_residual_width`], and the counts of what was seen and what was
/// declined land in `funnel` — which is the only thing that distinguishes an
/// arm that ran and agreed from an arm that never reached a candidate.
#[allow(clippy::too_many_arguments)]
fn budget_flood_slice(
    arena: &TermArena,
    matcher: &IncrementalEmatchSession,
    bools: &BooleanUnitValuation,
    pool: Vec<TermId>,
    seen: &HashSet<TermId>,
    derivations: &HashMap<TermId, QuantifierGroundDerivation>,
    generations: &TermGenerations,
    policy: RelevancePolicy,
    funnel: &mut RelevanceFunnel,
    census: &mut AdmissionCensus,
) -> Vec<TermId> {
    if pool.len() <= policy.round_admission_cap {
        return pool;
    }
    census.flood_slices += usize::from(census.enabled);
    let mut eager = Vec::new();
    let mut deep: Vec<(u32, TermId)> = Vec::new();
    for term in pool {
        let generation = derivations.get(&term).map_or(u32::MAX, |derivation| {
            generations.derivation_generation(derivation)
        });
        if generation <= policy.eager_generation_max {
            eager.push(term);
        } else if !seen.contains(&term) {
            deep.push((generation, term));
        }
    }
    if census.enabled {
        census.flood_eager_kept += eager.len();
        census.flood_deep_seen += deep.len();
    }
    // The eager prefix is never rescored. Delaying shallow-generation
    // candidates was measured net-negative (see the constant's own docs), and a
    // selection experiment that also changed that is not measuring selection.
    if !policy.rank_by_residual && policy.max_residual_width == usize::MAX {
        deep.sort_by_key(|&(generation, term)| (generation, term.index()));
        if census.enabled && deep.len() > policy.round_admission_cap {
            let dropped: Vec<TermId> = deep[policy.round_admission_cap..]
                .iter()
                .map(|&(_, term)| term)
                .collect();
            census.charge(&dropped, derivations, |rejects| {
                &mut rejects.flood_truncated
            });
        }
        deep.truncate(policy.round_admission_cap);
        eager.extend(deep.into_iter().map(|(_, term)| term));
        return eager;
    }
    // The shipped slice, always computed under a selecting arm: it is the
    // baseline `reordered_rounds` is measured against, so the funnel can
    // distinguish "the policy ran and agreed" from "the policy never ran".
    let mut baseline: Vec<(u32, TermId)> = deep.clone();
    baseline.sort_by_key(|&(generation, term)| (generation, term.index()));
    baseline.truncate(policy.round_admission_cap);

    let mut scored: Vec<(usize, u32, TermId)> = Vec::with_capacity(deep.len());
    for (generation, term) in deep {
        let Some(width) = clause_residual_width(
            arena,
            term,
            &mut |lhs, rhs| matcher.equality(lhs, rhs),
            &mut |atom| bools.value(matcher, atom),
        ) else {
            funnel.declined_tautology += 1;
            continue;
        };
        funnel.observe_residual(width);
        // Counted under the POLICY's criterion, not the shipped one, so the two
        // arms' blindness numbers are a comparison rather than a constant.
        if clause_is_unvaluable(arena, term, &mut |atom| bools.value(matcher, atom)) {
            funnel.scored_unclassifiable += 1;
        }
        if width > policy.max_residual_width {
            funnel.declined_wide += 1;
            continue;
        }
        scored.push((width, generation, term));
    }
    if policy.rank_by_residual {
        scored.sort_by_key(|&(width, generation, term)| (width, generation, term.index()));
    } else {
        scored.sort_by_key(|&(_, generation, term)| (generation, term.index()));
    }
    if census.enabled && scored.len() > policy.round_admission_cap {
        let dropped: Vec<TermId> = scored[policy.round_admission_cap..]
            .iter()
            .map(|&(_, _, term)| term)
            .collect();
        census.charge(&dropped, derivations, |rejects| {
            &mut rejects.flood_truncated
        });
    }
    scored.truncate(policy.round_admission_cap);
    let chosen: Vec<TermId> = scored.into_iter().map(|(_, _, term)| term).collect();
    if chosen
        != baseline
            .into_iter()
            .map(|(_, term)| term)
            .collect::<Vec<TermId>>()
    {
        funnel.reordered_rounds += 1;
    }
    eager.extend(chosen);
    eager
}

fn floodprobe_enabled() -> bool {
    std::env::var_os("AXEYUM_FLOODPROBE").is_some()
}

/// Whether the opt-in `AXEYUM_QPROBE` instrumentation is on. Reading the
/// environment costs nothing measurable next to a round of e-matching, and the
/// probes are clock-free, so this is checked at the exits rather than cached.
fn qprobe_enabled() -> bool {
    std::env::var_os("AXEYUM_QPROBE").is_some()
}

/// Opt-in structural dump of the accumulated ground set at every point the
/// e-matching fixpoint gives up, written to the path in `AXEYUM_QGROUNDDUMP`.
///
/// This exists to answer one question that no aggregate count can:
/// **does the ground term z3's refutation instantiates on ever enter our
/// e-graph at all?** "We never build it" and "we build it and rank it 1000th"
/// need completely different fixes and are otherwise indistinguishable — see
/// `docs/research/03-measurements/does-the-required-instance-enter-our-egraph-2026-09-10.md`.
///
/// Rows are emitted in `ground` insertion order, which is deterministic, and
/// carry the term's generation so a reader can tell a source subterm
/// (generation 0) from one an admitted instance introduced. Off by default and
/// costing one environment lookup when off.
fn qgrounddump(arena: &TermArena, ground: &[TermId], generations: &TermGenerations, reason: &str) {
    use std::io::Write as _;

    let Some(path) = std::env::var_os("AXEYUM_QGROUNDDUMP") else {
        return;
    };
    let Ok(file) = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(&path)
    else {
        return;
    };
    let mut out = std::io::BufWriter::new(file);
    let _ = writeln!(
        out,
        "GROUNDDUMP begin reason={reason} count={}",
        ground.len()
    );
    for (index, term) in ground.iter().enumerate() {
        let _ = writeln!(
            out,
            "GROUND {index} gen={} {}",
            generations.generation(*term),
            axeyum_ir::render(arena, *term)
        );
    }
    let _ = writeln!(out, "GROUNDDUMP end reason={reason}");
    let _ = out.flush();
}

/// Whether the per-universal admission attribution
/// ([`AdmissionCensus`]) is on, on top of `AXEYUM_QPROBE`.
///
/// A SECOND variable rather than a field of the first, because the census is
/// not free: it does a `HashMap` lookup per pool term per round, and this loop
/// is perturbation-sensitive by its own comments. Running `AXEYUM_QPROBE=1`
/// alone reproduces the historical probe EXACTLY, so the census arm can be
/// differenced against it and the perturbation reported as a number instead of
/// assumed away.
fn census_enabled() -> bool {
    std::env::var_os("AXEYUM_QPROBE_CENSUS").is_some()
}

/// SHIPPED as of 2026-09-10: release the deferred admission pool in the SAME
/// round as urgent/unit traffic, instead of only once urgent traffic runs dry.
///
/// The previous gate in [`admit_next_source_batch`] was `if admitted.is_empty()`,
/// a strict priority — conflicts and units first, unresolved clauses only when
/// there are none. Its comment called that a delay. On a file whose urgent
/// traffic never runs dry inside the budget it is not a delay but a permanent
/// exclusion: on the large UF files the pool was offered ONCE in the entire run,
/// at the terminal fixpoint, by which point [`MAX_GROUND_TERMS`] was already
/// spent. That is why `rej_ceiling` appeared as a *secondary* count in 369 of
/// 655 `joined>0 admitted=0` rows while dominating only 22 — the ground ceiling
/// was being blamed for a starvation the release schedule caused.
///
/// Measured across **358 UF files, +6 decided, −0**, before flipping:
///
/// | population | before | after |
/// |---|---:|---:|
/// | 302-file stride sample of the `UF` division | 109 | **113** |
/// | 32-file parity-loss slice | 1 | **3** |
/// | 24-file axeyum-only win list | 24 | 24 |
///
/// Zero losses, zero verdict flips, and **zero wrong verdicts against declared
/// `:status` over 155 graded files**. All six gains are `declared=unsat` files
/// we now return `unsat` for — correct, not merely different. The two on the
/// parity slice reproduced 4/4 on isolated runs at load ~4.
///
/// Gates with this on: `corpus_regression`, `quant_skolem_egraph_routing`, and
/// `progress_frontier` 12/12 with all five families reporting
/// `comparable/ratchetable/enforced = true` — the ratchet is the gate that
/// matters here, because `corpus/regression/` SKIPS `unknown` and structurally
/// cannot see a `sat`/`unsat` → `unknown` regression.
///
/// `AXEYUM_QINST_RELEASE_DEFERRED=0` restores the old strict priority, so the
/// A/B stays runnable.
///
/// NOT measured: quantified logics other than `UF`. The loop runs on those too.
///
/// See `docs/research/03-measurements/what-the-admission-filter-rejects-2026-09-10.md`.
fn release_deferred_with_urgent() -> bool {
    // Absent means ENABLED. Only an explicit `0` or empty value opts out — the
    // same convention as `AXEYUM_NESTED_QUANT`, whose default flipped the same
    // way and then had five comments describing it backwards for five weeks.
    std::env::var_os("AXEYUM_QINST_RELEASE_DEFERRED")
        .is_none_or(|value| !value.is_empty() && value != "0")
}

/// Z3-style instantiation generations (T2.6.4; `qi_queue.cpp` cost
/// `(+ weight generation)`): subterms of the original assertions are
/// generation 0, and every term first introduced by an admitted instance
/// carries `1 + max(generation of the instance's binding tuple)`. Generations
/// only ORDER and BUDGET deferred admission in the flood regime and select the
/// subset-first final check — they never drop an instance outright, so the
/// admission fixpoint's reach on sub-flood files is unchanged.
struct TermGenerations {
    by_term: HashMap<TermId, u32>,
}

impl TermGenerations {
    fn seed_sources(arena: &TermArena, assertions: &[TermId]) -> Self {
        let mut by_term = HashMap::new();
        let mut stack: Vec<TermId> = assertions.to_vec();
        while let Some(term) = stack.pop() {
            if by_term.insert(term, 0).is_some() {
                continue;
            }
            if let TermNode::App { args, .. } = arena.node(term) {
                stack.extend(args.iter().copied());
            }
        }
        Self { by_term }
    }

    fn generation(&self, term: TermId) -> u32 {
        self.by_term.get(&term).copied().unwrap_or(0)
    }

    /// The generation an admitted term derived by `derivation` carries:
    /// one past the deepest binding in its witness tuple.
    fn derivation_generation(&self, derivation: &QuantifierGroundDerivation) -> u32 {
        let bindings = match derivation {
            QuantifierGroundDerivation::Instance(certificate) => &certificate.bindings,
            QuantifierGroundDerivation::Propagation(propagation) => &propagation.bindings,
            QuantifierGroundDerivation::PositiveReplacement(replacement) => &replacement.bindings,
        };
        bindings
            .iter()
            .map(|&binding| self.generation(binding))
            .max()
            .unwrap_or(0)
            .saturating_add(1)
    }

    /// Records `generation` for every subterm of an admitted term that has no
    /// generation yet (earlier-assigned subterms keep their shallower value).
    fn record_admitted(&mut self, arena: &TermArena, term: TermId, generation: u32) {
        let mut stack = vec![term];
        while let Some(term) = stack.pop() {
            if self.by_term.contains_key(&term) {
                continue;
            }
            self.by_term.insert(term, generation);
            if let TermNode::App { args, .. } = arena.node(term) {
                stack.extend(args.iter().copied());
            }
        }
    }
}

/// `AXEYUM_FLOODPROBE` diagnostics at the ground-cap exit: how much of the
/// admitted instance traffic was ever *determined* by the equality reasoning
/// (an instance whose clause value is still `Undetermined` against the final
/// e-graph never interacted with any refutation attempt's equality core), and
/// how deep the derivation chain ran (`gen1` = every binding is a subterm of
/// the original assertions; `deeper` = at least one binding was itself created
/// by instantiation — Z3's "generation" axis).
fn floodprobe_cap_census(
    arena: &TermArena,
    matcher: &IncrementalEmatchSession,
    retained: &HashMap<TermId, QuantifierGroundDerivation>,
    assertions: &[TermId],
) {
    let mut source_subterms: HashSet<TermId> = HashSet::new();
    let mut stack: Vec<TermId> = assertions.to_vec();
    while let Some(term) = stack.pop() {
        if !source_subterms.insert(term) {
            continue;
        }
        if let TermNode::App { args, .. } = arena.node(term) {
            stack.extend(args.iter().copied());
        }
    }
    let (mut instances, mut propagations) = (0usize, 0usize);
    let (mut val_true, mut val_false, mut val_unit, mut val_undet) =
        (0usize, 0usize, 0usize, 0usize);
    // How much of the TRUE bucket is an artifact of the census itself. The
    // matcher's e-graph merges every top-level positive equality in the ground
    // set, so an admitted instance that IS such an equality is made true by its
    // own admission and would be counted TRUE no matter what the rest of the
    // congruence knows. Only `true_by_others` is a population any selection
    // policy could have declined.
    let (mut true_self_merged, mut true_by_others) = (0usize, 0usize);
    let (mut gen1, mut deeper) = (0usize, 0usize);
    let mut per_universal: HashMap<TermId, usize> = HashMap::new();
    for derivation in retained.values() {
        let QuantifierGroundDerivation::Instance(certificate) = derivation else {
            propagations += 1;
            continue;
        };
        instances += 1;
        *per_universal.entry(certificate.assertion).or_default() += 1;
        if certificate
            .bindings
            .iter()
            .all(|binding| source_subterms.contains(binding))
        {
            gen1 += 1;
        } else {
            deeper += 1;
        }
        match evaluate_equality_clause_with(arena, certificate.instance, &mut |lhs, rhs| {
            matcher.equality(lhs, rhs)
        }) {
            Some(ClauseValue::True) => {
                val_true += 1;
                if matches!(
                    equality_literal(arena, certificate.instance),
                    Some((true, _, _))
                ) {
                    true_self_merged += 1;
                } else {
                    true_by_others += 1;
                }
            }
            Some(ClauseValue::False) => val_false += 1,
            Some(ClauseValue::Unit) => val_unit += 1,
            Some(ClauseValue::Undetermined) | None => val_undet += 1,
        }
    }
    eprintln!(
        "FLOODPROBE cap-census instances={instances} propagations={propagations} \
         clause_true={val_true} clause_true_self_merged={true_self_merged} \
         clause_true_by_others={true_by_others} clause_false={val_false} \
         clause_unit={val_unit} clause_undet={val_undet} gen1={gen1} deeper={deeper}"
    );
    let mut per: Vec<(TermId, usize)> = per_universal.into_iter().collect();
    per.sort_by_key(|(term, _)| term.index());
    for (assertion, count) in per {
        eprintln!(
            "FLOODPROBE   universal assertion_term={} instances={count}",
            assertion.index()
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn admit_generated_ground(
    arena: &mut TermArena,
    assertions: &[TermId],
    terms: &[TermId],
    seen: &mut HashSet<TermId>,
    ground: &mut Vec<TermId>,
    retained: &mut HashMap<TermId, QuantifierGroundDerivation>,
    candidates: &HashMap<TermId, QuantifierGroundDerivation>,
    generations: &mut TermGenerations,
    census: &mut AdmissionCensus,
) -> Vec<TermId> {
    let mut added = Vec::new();
    for (position, term) in terms.iter().copied().enumerate() {
        if ground.len() >= ground_budget().ceiling {
            census.charge(&terms[position..], candidates, |rejects| {
                &mut rejects.ground_ceiling
            });
            break;
        }
        let Some(derivation) = candidates.get(&term) else {
            census.unattributed += usize::from(census.enabled);
            continue;
        };
        if !check_quantifier_ground_derivation(arena, assertions, derivation) {
            if let Some(slot) = census.for_derivation(derivation) {
                slot.check_failed += 1;
            }
            continue;
        }
        if seen.insert(term) {
            let generation = generations.derivation_generation(derivation);
            generations.record_admitted(arena, term, generation);
            retained.insert(term, derivation.clone());
            ground.push(term);
            added.push(term);
            if let Some(slot) = census.for_derivation(derivation) {
                slot.admitted += 1;
            }
        } else if let Some(slot) = census.for_derivation(derivation) {
            slot.already_seen += 1;
        }
    }
    added
}

struct GeneratedGroundBatch {
    urgent: Vec<TermId>,
    /// Unit-clause instances and checked propagation literals: e-graph-driving
    /// equality traffic, budgeted shallow-first in the flood regime.
    units: Vec<TermId>,
    deferred: Vec<TermId>,
    derivations: HashMap<TermId, QuantifierGroundDerivation>,
    /// Candidates the generator declined because the round's congruence already
    /// makes their clause `ClauseValue::True`. Summed out of the per-universal
    /// `LazyClauseBatch::redundant` counters so the loop can report the size of
    /// the shipped entailment filter next to the newer selection levers.
    redundant: usize,
}

struct ScopedCandidateBatch {
    batch: GeneratedGroundBatch,
    pattern_executions: usize,
    applications_scanned: usize,
}

/// Retained equality-abstraction CDCL(T) state for checked generated clauses
/// (ADR-0119). It can prove refutations early but never produces product SAT.
struct OnlineQuantifierClauseSession {
    /// The **warm native** CDCL(T) session (Phase B3, ADR-1908). It owns the
    /// `EufTheory`, which is why there is no sibling `theory` field any more:
    /// `axeyum_cnf::NativeIncrementalCdcl` owns its theory, and a session
    /// holding both as siblings would be a self-referential struct.
    solver: WarmNativeCdclT<EufLiaSessionTheory>,
    atom_terms: Vec<TermId>,
    atom_variables: HashMap<TermId, usize>,
    /// ADR-2124. Boolean-position terms the `EUF` encoder has no arm for — an
    /// arithmetic comparison, a datatype tester, a `distinct` — mapped to the
    /// **free propositional** variable that abstracts them.
    ///
    /// Separate from `atom_variables` on purpose, and the separation is
    /// load-bearing twice. (1) [`Self::ensure_atom`] must not hand one of these
    /// to `EufTheory::add_atom_at_root`, which would reject it and disable the
    /// session — they get [`WarmNativeCdclT::add_variable`] instead, which
    /// allocates no theory atom index. (2) [`Self::true_equality_terms`] reads
    /// `atom_terms` to propose candidate equalities to the matcher; an
    /// abstracted comparison is not an equality the e-graph may merge, and a map
    /// that could not tell the two apart would feed it one.
    ///
    /// Keyed on the hash-consed [`TermId`], so a repeated or negated occurrence
    /// of the same term reuses the same variable. Consistency is not what makes
    /// this sound — a *fresh* variable per occurrence is also a weakening — but
    /// it is what makes the abstraction useful rather than vacuous.
    ///
    /// Empty unless [`ground_session_abstracts`].
    opaque_variables: HashMap<TermId, usize>,
    /// How many terms the encoder actually ABSTRACTED at construction
    /// (ADR-2130), read off `EufEncoder::opaque_atoms`.
    ///
    /// Separate from `opaque_variables.len()` because that map is not the
    /// abstraction count: it is `encoder.term_var` minus the theory atoms, so
    /// it also holds every Tseitin gate. On the first real UFLIA core this was
    /// measured against, the map held 18 entries and every one of them was a
    /// gate. Reporting the map size as "atoms abstracted" would have made this
    /// lane's engagement metric read 18 on a file where it is 0.
    abstracted_atoms: usize,
    inserted_clauses: usize,
    inserted_literals: usize,
    solve_calls: usize,
    last_outcome: Option<CdcltOutcome>,
    limits: OnlineQuantifierLimits,
    /// The loop's wall-clock bound. Batch admission re-checks thousands of
    /// derivations per round; without a per-term deadline check that single
    /// unit can overrun the whole budget on predicate-heavy files.
    deadline: Option<Instant>,
}

#[derive(Debug, Clone, Copy)]
struct OnlineQuantifierLimits {
    variables: usize,
    clauses: usize,
    literals: usize,
}

impl OnlineQuantifierClauseSession {
    fn new(arena: &TermArena, ground: &[TermId], deadline: Option<Instant>) -> Option<Self> {
        Self::new_with_limits(arena, ground, deadline, ONLINE_QUANTIFIER_LIMITS)
    }

    fn new_with_limits(
        arena: &TermArena,
        ground: &[TermId],
        deadline: Option<Instant>,
        limits: OnlineQuantifierLimits,
    ) -> Option<Self> {
        if deadline.is_some_and(|deadline| Instant::now() >= deadline) {
            return None;
        }
        let mut atom_terms = Vec::new();
        let mut seen = HashSet::new();
        for &assertion in ground {
            if deadline.is_some_and(|deadline| Instant::now() >= deadline) {
                return None;
            }
            collect_euf_atoms(arena, assertion, &mut atom_terms, &mut seen);
        }
        if ground_session_hosts_arithmetic()
            && !append_session_lia_atoms(arena, ground, deadline, &mut atom_terms)
        {
            return None;
        }
        let atom_variables: HashMap<TermId, usize> = atom_terms
            .iter()
            .copied()
            .enumerate()
            .map(|(variable, term)| (term, variable))
            .collect();
        // ADR-2124. At level 0 the encoder REFUSES a Boolean-position term it has
        // no arm for and this constructor returns `None` — which is why a UFLIA
        // ground set could never reach the warm path, and why the loop took the
        // cold branch of the interleaved check (its first seven rounds
        // per-round, see `GROUND_SESSION_LEVEL`) for its whole run. At level 1
        // the same term becomes a free propositional variable.
        let abstracts = ground_session_abstracts();
        let hosts_arithmetic = ground_session_hosts_arithmetic();
        let mut encoder = EufEncoder::new(&atom_terms)
            .with_bool_apply_atoms()
            .with_opaque_bool_atoms(abstracts);
        let mut clauses = Vec::new();
        for &assertion in ground {
            if deadline.is_some_and(|deadline| Instant::now() >= deadline) {
                return None;
            }
            let top = encoder.encode(arena, assertion, &mut clauses)?;
            clauses.push(vec![crate::euf_egraph::Lit {
                var: top,
                positive: true,
            }]);
        }
        // A session with NO theory atom at all is a pure Boolean skeleton: it can
        // refute nothing the cold route's own skeleton would not, and because its
        // existence SUPPRESSES the interleaved cold check (the loop's gate is
        // `online_clauses.is_none()`), keeping it would trade a real check for a
        // vacuous one. Decline instead, so the cold cadence stays live. Level 0
        // cannot reach this: without abstraction an atom-free ground set has no
        // encodable Boolean structure and the encoder has already refused.
        if abstracts && atom_terms.is_empty() {
            return None;
        }
        if !within_online_quantifier_limits(encoder.var_count, &clauses, limits) {
            return None;
        }
        let clauses: Vec<Vec<CdcltLit>> = clauses
            .into_iter()
            .map(|clause| {
                clause
                    .into_iter()
                    .map(|literal| CdcltLit {
                        var: literal.var,
                        positive: literal.positive,
                    })
                    .collect()
            })
            .collect();
        // ADR-2124. Carry the encoder's variable for every term it abstracted, so
        // a later instance naming the SAME comparison reuses the SAME variable
        // rather than abstracting it a second time. `term_var` also holds the
        // theory atoms and the Tseitin gates; the atoms are filtered out (they
        // belong to `atom_variables`) and a gate is keyed on a term that is not
        // an online clause atom, so it is never looked up here.
        let opaque_variables: HashMap<TermId, usize> = if abstracts {
            encoder
                .term_var
                .iter()
                .filter(|(term, _)| !atom_variables.contains_key(*term))
                .map(|(&term, &variable)| (term, variable))
                .collect()
        } else {
            HashMap::new()
        };
        // ADR-2130. At levels 0 and 1 this is the historical `EufTheory`, wrapped
        // in a type whose every method forwards to it. At level 2 a `LIA`
        // sub-theory is built beside it over the SAME atom index space, so the
        // session's `unsat` can be a Farkas conflict rather than only a
        // congruence one.
        // The encoder's own count of terms it ABSTRACTED, captured before the
        // encoder is dropped. NOT `opaque_variables.len()`: that map is built
        // from `encoder.term_var` minus the theory atoms, so it also holds every
        // TSEITIN GATE. Measured 2026-09-16 on a real UFLIA core, the map held
        // 18 entries -- `BoolAnd:9, BoolNot:5, BoolOr:3, BoolConst:1` -- and
        // NONE of them was an abstraction. ADR-2124's unit test pinned the map
        // size at 1 on a fixture with no connectives in it, so the conflation
        // never surfaced there.
        let abstracted_atoms = encoder.opaque_atoms;
        let euf = EufTheory::new(arena, &atom_terms).with_deadline(deadline);
        let theory = if hosts_arithmetic {
            EufLiaSessionTheory::euf_with_lia(arena, euf, atom_terms.clone(), deadline)
        } else {
            EufLiaSessionTheory::euf_only(euf, atom_terms.clone())
        };
        let solver = WarmNativeCdclT::new(
            encoder.var_count,
            atom_terms.len(),
            &clauses,
            theory,
            deadline,
        );
        Some(Self {
            solver,
            atom_terms,
            atom_variables,
            opaque_variables,
            abstracted_atoms,
            inserted_clauses: 0,
            inserted_literals: 0,
            solve_calls: 0,
            last_outcome: None,
            limits,
            deadline,
        })
    }

    /// Rechecks and inserts one batch at level zero, then resumes the retained
    /// search. `None` disables the accelerator and leaves fresh-QF fallback live.
    fn add_checked_batch(
        &mut self,
        arena: &mut TermArena,
        assertions: &[TermId],
        terms: &[TermId],
        derivations: &HashMap<TermId, QuantifierGroundDerivation>,
    ) -> Option<CdcltOutcome> {
        // The native counterpart of `CdclT::backtrack_to_root`, and it has a
        // second job here: it closes the previous solve's theory epoch, which
        // `EufTheory::add_atom_at_root` (reached from `ensure_atom` below)
        // refuses to run inside.
        self.solver.unwind_to_root();
        for &term in terms {
            // Deadline-bound the per-term derivation re-checks: a multi-
            // thousand-instance batch is otherwise a deadline-blind unit that
            // can overrun the whole budget. Expiry only disables the
            // accelerator; the fresh-QF fallback stays live.
            if self
                .deadline
                .is_some_and(|deadline| Instant::now() >= deadline)
            {
                return None;
            }
            let derivation = derivations.get(&term)?;
            if !check_quantifier_ground_derivation(arena, assertions, derivation) {
                return None;
            }
            self.add_equality_clause(arena, term)?;
        }
        // ADR-2130. One arithmetic-theory rebuild per BATCH, not per atom: the
        // batch has just registered every instance atom of this round, and the
        // rebuild is O(atoms) with an arena clone in it. A no-op at levels 0
        // and 1, and a no-op at level 2 on a batch that added no atom.
        self.solver.theory_mut().flush_pending_atoms(arena);
        Some(self.solve_current())
    }

    fn solve_current(&mut self) -> CdcltOutcome {
        self.solve_calls += 1;
        let outcome = match self.solver.solve() {
            NativeSolveOutcome::Sat(_) => CdcltOutcome::Sat,
            NativeSolveOutcome::Unsat => CdcltOutcome::Unsat,
            NativeSolveOutcome::Unknown => CdcltOutcome::Unknown,
        };
        self.last_outcome = Some(outcome);
        outcome
    }

    /// Equality atoms true in the current complete SAT candidate, in stable
    /// theory-atom order. Predicate atoms are excluded — the scoped candidate
    /// matcher merges equality endpoints only. Non-SAT states expose no
    /// candidate facts.
    fn true_equality_terms(&self, arena: &TermArena) -> Vec<TermId> {
        if self.last_outcome != Some(CdcltOutcome::Sat) {
            return Vec::new();
        }
        self.atom_terms
            .iter()
            .copied()
            .enumerate()
            .filter_map(|(atom, term)| {
                if !matches!(arena.node(term), TermNode::App { op: Op::Eq, args } if args.len() == 2)
                {
                    return None;
                }
                let variable = self.solver.theory_variable(atom)?;
                (self.solver.value(variable) == Some(true)).then_some(term)
            })
            .collect()
    }

    fn add_equality_clause(&mut self, arena: &TermArena, term: TermId) -> Option<()> {
        let atoms = match equality_clause_atoms(arena, term) {
            OnlineClauseShape::Unsupported => return None,
            OnlineClauseShape::Tautology => return Some(()),
            OnlineClauseShape::Atoms(atoms) => atoms,
        };
        if self.solver.clause_count() >= self.limits.clauses
            || self.inserted_literals.saturating_add(atoms.len()) > self.limits.literals
        {
            return None;
        }
        let mut clause = Vec::with_capacity(atoms.len());
        for (atom_term, positive) in atoms {
            let variable = self.ensure_atom(arena, atom_term)?;
            clause.push(CdcltLit {
                var: variable,
                positive,
            });
        }
        clause.sort_by_key(|literal| (literal.var, literal.positive));
        if clause
            .windows(2)
            .any(|pair| pair[0].var == pair[1].var && pair[0].positive != pair[1].positive)
        {
            return Some(()); // complementary literals make the clause true
        }
        clause.dedup();
        self.inserted_literals += clause.len();
        self.inserted_clauses += 1;
        self.solver.add_permanent_clause(&clause);
        Some(())
    }

    fn ensure_atom(&mut self, arena: &TermArena, atom_term: TermId) -> Option<usize> {
        if let Some(&variable) = self.atom_variables.get(&atom_term) {
            return Some(variable);
        }
        // ADR-2124. A term the theory cannot represent gets a FREE propositional
        // variable and no atom index. This branch is before the theory branch
        // because `EufTheory::add_atom_at_root` would reject the term and the
        // rejection disables the whole session — the exact refusal this lane
        // exists to remove.
        if online_opaque_clause_atom(arena, atom_term) {
            return self.ensure_opaque_variable(atom_term);
        }
        if self.solver.variable_count() >= self.limits.variables {
            return None;
        }
        let (variable, solver_atom) = self.solver.add_theory_variable();
        // ADR-2130. `add_atom_or_inert_at_root` under the hood, so an arithmetic
        // comparison that reached here (because `online_opaque_clause_atom`
        // declined it at level 2) takes a dense slot on the `EUF` side and a
        // real constraint row on the `LIA` side.
        let theory_atom = self
            .solver
            .theory_mut()
            .add_atom_at_root(arena, atom_term)
            .ok()?;
        if solver_atom != theory_atom {
            return None;
        }
        self.atom_terms.push(atom_term);
        self.atom_variables.insert(atom_term, variable);
        Some(variable)
    }

    /// The free propositional variable abstracting `atom_term`, allocating one
    /// on first sight (ADR-2124).
    ///
    /// `atom_terms` is deliberately NOT extended: it is the theory's atom list
    /// and is read by [`Self::true_equality_terms`] to propose merges to the
    /// e-matcher. An abstracted comparison is not an equality and must never
    /// reach that proposal.
    fn ensure_opaque_variable(&mut self, atom_term: TermId) -> Option<usize> {
        if let Some(&variable) = self.opaque_variables.get(&atom_term) {
            return Some(variable);
        }
        if self.solver.variable_count() >= self.limits.variables {
            return None;
        }
        let variable = self.solver.add_variable();
        self.opaque_variables.insert(atom_term, variable);
        Some(variable)
    }
}

enum OnlineClauseShape {
    Unsupported,
    Tautology,
    Atoms(Vec<(TermId, bool)>),
}

/// Classifies a generated term as an unsupported shape, a tautology, or an
/// equality/predicate clause represented by underlying atom terms and
/// polarities. Atoms are data-sorted equalities and Boolean predicate
/// applications — exactly the shapes [`EufTheory`] registers.
fn equality_clause_atoms(arena: &TermArena, term: TermId) -> OnlineClauseShape {
    let mut literals = Vec::new();
    collect_clause_literals(arena, term, &mut literals);
    let mut atoms = Vec::new();
    for literal in literals {
        match arena.node(literal) {
            TermNode::BoolConst(true) => return OnlineClauseShape::Tautology,
            TermNode::BoolConst(false) => {}
            TermNode::App {
                op: Op::BoolNot,
                args,
            } if args.len() == 1
                && (online_clause_atom(arena, args[0])
                    || online_opaque_clause_atom(arena, args[0])) =>
            {
                atoms.push((args[0], false));
            }
            _ if online_clause_atom(arena, literal)
                || online_opaque_clause_atom(arena, literal) =>
            {
                atoms.push((literal, true));
            }
            _ => return OnlineClauseShape::Unsupported,
        }
    }
    OnlineClauseShape::Atoms(atoms)
}

/// Whether `term` is an atom shape the online session's [`EufTheory`] registers:
/// a binary equality (Boolean equality merges its sides, which is sound: `iff`
/// is Boolean equality and congruence respects it — the historical session
/// behavior) or a Boolean-sorted predicate application.
fn online_clause_atom(arena: &TermArena, term: TermId) -> bool {
    match arena.node(term) {
        TermNode::App { op: Op::Eq, args } => args.len() == 2,
        TermNode::App {
            op: Op::Apply(_), ..
        } => arena.sort_of(term) == Sort::Bool,
        _ => false,
    }
}

/// Whether `term` is a Boolean-position shape the session may ABSTRACT to a free
/// propositional variable at ground-session level 1 (ADR-2124).
///
/// Exactly the complement of what the session can do better: an
/// [`online_clause_atom`] belongs to the `EUF` theory and must not be abstracted
/// (that would throw away the congruence reasoning the session exists for), and
/// a Boolean **connective** has a Tseitin arm in [`EufEncoder`] and must not be
/// abstracted either (that would throw away the clause structure). What is left
/// is the set this predicate names: an arithmetic comparison, a `distinct`, a
/// datatype tester, an `is_int` — Boolean-sorted applications the encoder has no
/// arm for and the theory cannot represent.
///
/// # Why the connective exclusion is not merely tidiness
///
/// `collect_clause_literals` splits a generated term on `or` and `not` only, so
/// an `and`, an `=>`, an `ite` or an `xor` still arrives here as a literal.
/// Admitting one would map a *compound* to a free variable while its own
/// subterms stay separately constrained, which is sound (weaker is always sound)
/// but silently drops the strongest thing the session knew about that clause.
/// Refusing keeps the historical `Unsupported` → session-disabled → cold-route
/// behaviour for those shapes, which is the conservative arm.
///
/// **The list is exactly `EufEncoder::encode_app`'s connective arms**, and it
/// has to be read off that function rather than recalled: `BoolXor` and `Ite`
/// were missing from the first version of this predicate, so a generated `xor`
/// or Boolean `ite` would have been abstracted even though the encoder has a
/// Tseitin arm for it. That is sound — every abstraction is — which is exactly
/// why nothing would have failed and the loss would have been silent.
fn online_opaque_clause_atom(arena: &TermArena, term: TermId) -> bool {
    if !ground_session_abstracts() || arena.sort_of(term) != Sort::Bool {
        return false;
    }
    // ADR-2130. At level 2 an arithmetic ORDER atom is hosted by the session's
    // `LIA` sub-theory, so abstracting it here would throw away exactly the
    // reasoning that level exists to add. Every other unencodable shape -- a
    // datatype tester, a `distinct` -- is still abstracted, because no theory in
    // this session can host one.
    if ground_session_hosts_arithmetic() && session_lia_hostable_atom(arena, term) {
        return false;
    }
    match arena.node(term) {
        TermNode::App { op, .. } => !matches!(
            op,
            Op::Eq
                | Op::Apply(_)
                | Op::BoolNot
                | Op::BoolAnd
                | Op::BoolOr
                | Op::BoolImplies
                | Op::BoolXor
                | Op::Ite
        ),
        _ => false,
    }
}

fn collect_generated_ground(
    matcher: &mut IncrementalEmatchSession,
    arena: &mut TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
) -> GeneratedGroundBatch {
    let mut urgent = Vec::new();
    let mut units = Vec::new();
    let mut deferred = Vec::new();
    let mut propagations = Vec::new();
    let mut derivations = HashMap::new();
    let mut redundant = 0usize;
    let census_on = matcher.admission_census.enabled;
    for batch in matcher.lazy_clause_batches(arena, deadline) {
        redundant += batch.redundant;
        urgent.extend(batch.urgent);
        units.extend(batch.units);
        propagations.extend(batch.propagations);
        deferred.extend(batch.deferred);
        for (instance, certificate) in batch.instance_certificates {
            let owner = certificate.assertion;
            match derivations.entry(instance) {
                std::collections::hash_map::Entry::Vacant(slot) => {
                    slot.insert(QuantifierGroundDerivation::Instance(certificate));
                }
                std::collections::hash_map::Entry::Occupied(existing) => {
                    // First-writer-wins is the shipped behaviour; the census
                    // just stops the loser reading as an unexplained drop.
                    if census_on {
                        let held = match existing.get() {
                            QuantifierGroundDerivation::Instance(other) => other.assertion,
                            QuantifierGroundDerivation::Propagation(other) => other.assertion,
                            QuantifierGroundDerivation::PositiveReplacement(other) => other.owner,
                        };
                        if held != owner
                            && let Some(slot) = matcher.admission_census.for_assertion(owner)
                        {
                            slot.duplicate_of_other_universal += 1;
                        }
                    }
                }
            }
        }
    }
    for (term, derivation) in checked_propagation_additions(arena, assertions, &propagations) {
        units.push(term);
        derivations.entry(term).or_insert(derivation);
    }
    GeneratedGroundBatch {
        urgent,
        units,
        deferred,
        derivations,
        redundant,
    }
}

/// The ADR-2133 generation ladder: try the accumulated ground set restricted to
/// generation `<= 0`, then `<= 1`, … stopping at the first layer that refutes.
///
/// Returns `Some(CheckResult::Unsat)` when a layer refuted, and `None`
/// otherwise — `None` means "no layer refuted", NOT "the conjunction is
/// satisfiable", and the caller must go on to the full check. That is the whole
/// soundness contract of this function and it is what
/// `tests/quant_generation_ladder.rs` mutates.
///
/// Determinism: layers ascend, and each subset preserves `ground`'s own order
/// (no hash iteration), so the sequence of checks is a function of the input.
#[allow(clippy::too_many_arguments)]
fn generation_ladder_check(
    arena: &mut TermArena,
    ground: &[TermId],
    config: &SolverConfig,
    deadline: Option<Instant>,
    stats: &mut QuantifierLoopStats,
    cache: &mut QuantifierTermCache,
    generations: &TermGenerations,
) -> Result<Option<CheckResult>, SolverError> {
    let deepest = ground
        .iter()
        .map(|&term| generations.generation(term))
        .max()
        .unwrap_or(0)
        .min(GENERATION_LADDER_MAX_GENERATION);
    // A set that is all one generation has no proper layer, so the ladder has
    // nothing to add over the full check and must not spend budget pretending
    // otherwise.
    if deepest == 0 {
        return Ok(None);
    }
    let ladder_deadline = fractional_deadline(deadline, GENERATION_LADDER_BUDGET_DIVISOR);
    let mut previous = 0usize;
    for layer in 0..deepest {
        let subset: Vec<TermId> = ground
            .iter()
            .copied()
            .filter(|&term| generations.generation(term) <= layer)
            .collect();
        // Skip a layer that adds nothing over the previous one, and never run
        // the full set here — that is the caller's unchanged check.
        if subset.len() == previous || subset.len() >= ground.len() {
            previous = subset.len();
            continue;
        }
        previous = subset.len();
        if ladder_deadline.is_some_and(|end| Instant::now() >= end) {
            break;
        }
        // Each layer gets an equal share of what is left of the ladder's own
        // budget, so one expensive shallow layer cannot consume the ladder.
        let layers_left = (deepest - layer).max(1);
        let layer_deadline = fractional_deadline(ladder_deadline, layers_left);
        stats.ladder_layers_checked += 1;
        stats.ladder_subset_terms += subset.len();
        if matches!(
            quantifier_qf_refutation_check(arena, &subset, config, layer_deadline, stats, cache)?,
            CheckResult::Unsat
        ) {
            stats.ladder_refuted_at = Some(layer);
            return Ok(Some(CheckResult::Unsat));
        }
    }
    Ok(None)
}

#[allow(clippy::too_many_arguments)]
fn finish_quantified_ground_check(
    arena: &mut TermArena,
    ground: &[TermId],
    config: &SolverConfig,
    deadline: Option<Instant>,
    stats: &mut QuantifierLoopStats,
    cache: &mut QuantifierTermCache,
    generations: &TermGenerations,
    loop_exit: InstantiationLoopExit,
    rounds_entered: usize,
) -> Result<CheckResult, SolverError> {
    // ADR-2133 lever, OFF by default: the same subset argument, run as a
    // LADDER over generations instead of at one fixed depth and one fixed
    // ground-set floor. Ascending order, first `unsat` wins, and no layer can
    // stop the full check below from running.
    if generation_ladder_enabled() {
        let outcome =
            generation_ladder_check(arena, ground, config, deadline, stats, cache, generations)?;
        // The A/B's non-vacuity instrument. Without it, "the ladder changed no
        // verdict" and "the ladder never ran" are the same observation, and
        // the first is a result while the second is a coverage hole.
        if qprobe_enabled() {
            eprintln!(
                "QPROBE gen-ladder ground={} layers_checked={} subset_terms={} refuted_at={}",
                ground.len(),
                stats.ladder_layers_checked,
                stats.ladder_subset_terms,
                stats
                    .ladder_refuted_at
                    .map_or_else(|| "none".to_string(), |layer| layer.to_string()),
            );
        }
        if let Some(result) = outcome {
            return Ok(result);
        }
    }
    // Flood regime: the full-set final check over a near-cap conjunction is
    // itself a wall (measured 26.7s-then-unknown over 8192 conjuncts on
    // `uf.1158058`). First try the shallow-generation subset — sources plus
    // instances derived purely from source terms — under a fractional budget;
    // subset unsat refutes the conjunction (every conjunct is asserted or an
    // admitted instance of an asserted universal), so this is strictly
    // additive: it can only turn an unknown into unsat.
    if !generation_ladder_enabled() && ground.len() >= FLOOD_FINAL_SUBSET_CHECK_MIN_GROUND {
        let subset: Vec<TermId> = ground
            .iter()
            .copied()
            .filter(|&term| generations.generation(term) <= FLOOD_FINAL_SUBSET_MAX_GENERATION)
            .collect();
        if subset.len() < ground.len()
            && deadline.is_none_or(|d| Instant::now() < d)
            && matches!(
                quantifier_qf_refutation_check(
                    arena,
                    &subset,
                    config,
                    fractional_deadline(deadline, MID_LOOP_CHECK_BUDGET_DIVISOR),
                    stats,
                    cache,
                )?,
                CheckResult::Unsat
            )
        {
            return Ok(CheckResult::Unsat);
        }
    }
    match quantifier_qf_refutation_check(arena, ground, config, deadline, stats, cache)? {
        CheckResult::Unsat => Ok(CheckResult::Unsat),
        CheckResult::Unknown(reason) if reason.kind == UnknownKind::Timeout => {
            Ok(CheckResult::Unknown(UnknownReason {
                kind: UnknownKind::Timeout,
                detail: format!(
                    "{}; final ground check: {}",
                    loop_exit.detail(rounds_entered),
                    reason.detail
                ),
            }))
        }
        // The detail names WHICH of the loop's three stopping conditions
        // fired. Before this it named the round budget whichever one fired,
        // and a census can only read the string.
        _ => Ok(CheckResult::Unknown(UnknownReason {
            kind: UnknownKind::Incomplete,
            detail: loop_exit.detail(rounds_entered),
        })),
    }
}

fn checked_propagation_additions(
    arena: &mut TermArena,
    assertions: &[TermId],
    propagations: &[QuantifierClausePropagationCertificate],
) -> Vec<(TermId, QuantifierGroundDerivation)> {
    let checked = check_quantifier_clause_propagations(arena, assertions, propagations);
    propagations
        .iter()
        .map(|propagation| {
            if checked {
                (
                    propagation.propagated_literal,
                    QuantifierGroundDerivation::Propagation(Box::new(propagation.clone())),
                )
            } else {
                (
                    propagation.source_instance,
                    QuantifierGroundDerivation::Instance(QuantifierInstanceCertificate {
                        assertion: propagation.assertion,
                        bindings: propagation.bindings.clone(),
                        instance: propagation.source_instance,
                    }),
                )
            }
        })
        .collect()
}

/// Instantiates the universal `forall_term` by e-matching a trigger against the
/// `ground` terms, returning the ground instances of its body. Returns an empty
/// vector when `forall_term` is not a universal, has no trigger covering all bound
/// variables, or the trigger's symbols do not occur in the ground terms.
///
/// # Panics
///
/// Panics only if the quantifier binds more than `u32::MAX` variables (which no
/// real input does).
#[must_use]
pub fn instantiate_forall_via_egraph(
    arena: &mut TermArena,
    ground: &[TermId],
    forall_term: TermId,
) -> Vec<TermId> {
    let Some((vars, body, tuples)) = witness_tuples_via_egraph(arena, ground, forall_term) else {
        return Vec::new();
    };
    let var_terms: Vec<TermId> = vars.iter().map(|&v| arena.var(v)).collect();
    let mut instances = Vec::new();
    for tuple in &tuples {
        let replacements: HashMap<TermId, TermId> = var_terms
            .iter()
            .copied()
            .zip(tuple.iter().copied())
            .collect();
        let mut memo = HashMap::new();
        if let Ok(instance) = replace_subterms(arena, body, &replacements, &mut memo) {
            instances.push(instance);
        }
    }
    instances.sort_by_key(|t| t.index());
    instances.dedup();
    instances
}

/// One round of conservative lazy clause evaluation (ADR-0110).
///
/// `urgent` contains complete source instances whose equality clause is
/// already false (conflicts). `units` contains instances with exactly one
/// undetermined literal whose detached propagation could not be certified.
/// `deferred` contains multi-undetermined clauses and every shape outside the
/// supported clause fragment. Clauses already true in the recorded ground
/// equality context are omitted.
#[derive(Debug, Default)]
struct LazyClauseBatch {
    urgent: Vec<TermId>,
    units: Vec<TermId>,
    propagations: Vec<QuantifierClausePropagationCertificate>,
    deferred: Vec<TermId>,
    instance_certificates: BTreeMap<TermId, QuantifierInstanceCertificate>,
    redundant: usize,
    /// `AXEYUM_QPROBE` attribution for this round's tuples of this universal.
    /// Folded into [`IncrementalEmatchSession::admission_census`] by
    /// `lazy_clause_batches` before the batch leaves the matcher.
    rejects: AdmissionRejects,
}

/// What happened to each joined witness tuple of one universal on its way to
/// admission, as **tuple counts summed over every round** (not rounds).
///
/// `AXEYUM_QPROBE` only — every increment is behind
/// [`AdmissionCensus::enabled`], so with the probe off this costs one
/// already-resolved bool per rejection site. The buckets partition the path
/// from a tuple that `match_witness_tuples` joined to a term in `ground`:
/// matcher-side (`inactive` … `redundant_true`) are decided in
/// [`IncrementalEmatchSession::lazy_clause_batches`], the rest in
/// [`admit_next_source_batch`] and below.
#[derive(Debug, Default, Clone, Copy)]
struct AdmissionRejects {
    /// The universal is a non-asserted registration (`!active`) WITH a
    /// positive-replacement context: its tuples are handed to the Slice-3
    /// discovery driver, which admits the owner formula with the universal
    /// replaced. Not a loss — the instance simply lands under another
    /// universal's name.
    inactive_handed_off: usize,
    /// A registration's tuples past `MAX_POSITIVE_TUPLES_PER_ROUND`: joined,
    /// contextful, and dropped by the per-round discovery cap.
    inactive_positive_capped: usize,
    /// The universal is a non-asserted registration with NO context. Its tuples
    /// are joined and then discarded outright — nothing downstream sees them.
    inactive_dropped: usize,
    /// The `inactive_dropped` subset whose registration sits under another
    /// universal's binder ([`InertReason::CrossedBinder`], ADR-2149). These are
    /// the tuples no level of ADR-2120's lever can hand off, because the walk
    /// dropped tracking at the binder before any level was consulted.
    inactive_dropped_crossed: usize,
    /// The `inactive_dropped` subset at a tracked NEGATIVE position
    /// ([`InertReason::Negative`]) — effectively existential, correctly inert.
    inactive_dropped_negative: usize,
    /// The `inactive_dropped` subset whose path took a connective the level in
    /// force refuses ([`InertReason::Untracked`]) — ADR-2120's target class.
    inactive_dropped_untracked: usize,
    /// The round's deadline expired before this universal's tuples were
    /// materialized (`match_witness_tuples` had already joined them).
    expired: usize,
    /// `replace_subterms` refused the substitution into the body.
    subst_failed: usize,
    /// The round's congruence already makes the instance clause
    /// `ClauseValue::True` — the shipped entailment filter.
    redundant_true: usize,
    /// The `redundant_true` subset whose instance contains at least one term
    /// the e-graph has NEVER SEEN.
    ///
    /// This is the distinction that decides whether the entailment filter is
    /// correct. `IncrementalEmatchSession::equality` returns `Undetermined` for
    /// any term it has not registered, so a clause can only be `True` on
    /// registered terms — EXCEPT through its two term-blind routes: a
    /// syntactic `t = t`, and a disjunction one of whose other literals is
    /// already true, which says nothing about the remaining literals' terms.
    /// A drop in this subset is entailed (so it cannot help the final
    /// refutation check) but still costs the loop a term it could have matched
    /// a trigger against on a later round. A drop outside it costs nothing at
    /// all.
    redundant_true_term_introducing: usize,
    /// Classified into the deferred pool, but the pool was never released this
    /// round because urgent/unit traffic admitted first
    /// (`admit_next_source_batch`'s `if admitted.is_empty()` gate).
    pool_unreleased: usize,
    /// Dropped by [`budget_flood_slice`]: deep-generation remainder past
    /// `policy.round_admission_cap`.
    flood_truncated: usize,
    /// The admission walk hit `ground_budget().ceiling` and stopped.
    ground_ceiling: usize,
    /// `check_quantifier_ground_derivation` refused the certificate.
    check_failed: usize,
    /// The identical instance term is already in `seen` — admitted on an
    /// earlier round, or produced first by another universal (the derivation
    /// map is first-writer-wins, so the admission is credited there).
    already_seen: usize,
    /// Another universal produced this exact instance term first THIS round, so
    /// `collect_generated_ground`'s `derivations` map kept its certificate and
    /// every downstream count for the term lands on that universal.
    ///
    /// NOT a lost instance — it is the same term, admitted under another name.
    /// This bucket exists because without it such a universal reads
    /// `joined>0 admitted=0` with every rejection counter at zero, which looks
    /// like an unexplained drop and is not one.
    duplicate_of_other_universal: usize,
    /// Reached `ground`.
    admitted: usize,
}

impl AdmissionRejects {
    fn merge(&mut self, other: &Self) {
        self.inactive_handed_off += other.inactive_handed_off;
        self.inactive_positive_capped += other.inactive_positive_capped;
        self.inactive_dropped += other.inactive_dropped;
        self.inactive_dropped_crossed += other.inactive_dropped_crossed;
        self.inactive_dropped_negative += other.inactive_dropped_negative;
        self.inactive_dropped_untracked += other.inactive_dropped_untracked;
        self.expired += other.expired;
        self.subst_failed += other.subst_failed;
        self.redundant_true += other.redundant_true;
        self.redundant_true_term_introducing += other.redundant_true_term_introducing;
        self.pool_unreleased += other.pool_unreleased;
        self.flood_truncated += other.flood_truncated;
        self.ground_ceiling += other.ground_ceiling;
        self.check_failed += other.check_failed;
        self.already_seen += other.already_seen;
        self.duplicate_of_other_universal += other.duplicate_of_other_universal;
        self.admitted += other.admitted;
    }
}

/// Per-universal [`AdmissionRejects`], plus the attribution map the downstream
/// pools need (they carry terms, not universal indices).
#[derive(Debug, Default)]
struct AdmissionCensus {
    enabled: bool,
    per_universal: Vec<AdmissionRejects>,
    /// First universal index for each distinct assertion term. This is the
    /// same first-wins attribution the fixpoint report itself uses, so the
    /// table and the `admitted=` column agree by construction.
    index_by_assertion: HashMap<TermId, usize>,
    /// Universals whose assertion term is shared with an earlier universal.
    /// Their downstream counts land on the earlier one, so a nonzero value
    /// here is a caveat on the whole table and is printed with it.
    shared_assertion_universals: usize,
    /// Pool terms with no derivation to attribute them to.
    unattributed: usize,
    /// Rounds in which the deferred pool was released at all.
    releases: usize,
    /// Releases in which `ground.len() >= FLOOD_THROTTLE_MIN_GROUND`, so
    /// [`budget_flood_slice`] was consulted. The difference from `releases` is
    /// how much of this population the throttle never sees.
    releases_at_throttle: usize,
    /// Consultations in which the pool also exceeded
    /// `FLOOD_ROUND_ADMISSION_CAP`, so the slice did something.
    flood_slices: usize,
    /// Candidates the slice kept unconditionally because their generation is
    /// at or under `FLOOD_EAGER_GENERATION_MAX`.
    flood_eager_kept: usize,
    /// Deeper-generation candidates the slice ranked.
    flood_deep_seen: usize,
}

impl AdmissionCensus {
    /// Sizes the table to the current universal population (nested discovery
    /// adds universals mid-run) and resolves the probe flag once.
    fn ensure(&mut self, quantifiers: &[CompiledUniversal]) {
        if self.per_universal.is_empty() && !quantifiers.is_empty() {
            self.enabled =
                (qprobe_enabled() && census_enabled()) || nested_activation_stats_collecting();
        }
        while self.per_universal.len() < quantifiers.len() {
            let index = self.per_universal.len();
            self.per_universal.push(AdmissionRejects::default());
            // First-wins, matching the fixpoint report's `position(...)`.
            match self.index_by_assertion.entry(quantifiers[index].assertion) {
                std::collections::hash_map::Entry::Occupied(_) => {
                    self.shared_assertion_universals += 1;
                }
                std::collections::hash_map::Entry::Vacant(slot) => {
                    slot.insert(index);
                }
            }
        }
    }

    fn for_assertion(&mut self, assertion: TermId) -> Option<&mut AdmissionRejects> {
        if !self.enabled {
            return None;
        }
        let index = *self.index_by_assertion.get(&assertion)?;
        self.per_universal.get_mut(index)
    }

    fn for_derivation(
        &mut self,
        derivation: &QuantifierGroundDerivation,
    ) -> Option<&mut AdmissionRejects> {
        let assertion = match derivation {
            QuantifierGroundDerivation::Instance(certificate) => certificate.assertion,
            QuantifierGroundDerivation::Propagation(propagation) => propagation.assertion,
            // A replacement is attributed to the formula it rewrote, which is
            // the nearest thing it has to a producing assertion.
            QuantifierGroundDerivation::PositiveReplacement(replacement) => replacement.owner,
        };
        self.for_assertion(assertion)
    }

    /// Attributes every term in `terms` to one bucket, selected by `pick`.
    fn charge(
        &mut self,
        terms: &[TermId],
        candidates: &HashMap<TermId, QuantifierGroundDerivation>,
        pick: fn(&mut AdmissionRejects) -> &mut usize,
    ) {
        if !self.enabled {
            return;
        }
        for term in terms {
            match candidates.get(term) {
                Some(derivation) => {
                    if let Some(slot) = self.for_derivation(derivation) {
                        *pick(slot) += 1;
                    } else {
                        self.unattributed += 1;
                    }
                }
                None => self.unattributed += 1,
            }
        }
    }
}

struct CompiledUniversal {
    assertion: TermId,
    vars: Vec<SymbolId>,
    var_terms: Vec<TermId>,
    body: TermId,
    /// Every compiled pattern this universal can fire on, deduplicated — the
    /// flat union of [`Self::pattern_groups`]. Scheduling, indexing and the
    /// diagnostics read this; the JOIN does not.
    pattern_indices: Vec<usize>,
    /// The alternatives. Each inner vector is one **multi-pattern**: its
    /// patterns' substitutions are joined (all must match together), and the
    /// alternatives' tuple sets are unioned (any one firing is enough). Auto
    /// trigger selection produces exactly one alternative; a user `:pattern`
    /// annotation may produce several, which is the whole reason this is not
    /// just [`Self::pattern_indices`].
    pattern_groups: Vec<Vec<usize>>,
    /// Whether instances of this universal may be **asserted**. `true` for every
    /// universal that is itself an assertion (the historical case, and the only
    /// case when the nested layout is off). `false` for a [`NestedRegistration`]:
    /// its triggers are compiled and matched so the driver holds first-class
    /// state for it, but `A ∨ (∀y. B(y))` does not entail `B(t)`, so nothing it
    /// produces may enter the ground set or a certificate.
    active: bool,
    /// For a registration (`active == false`), where it sits inside its trusted
    /// owner. Present exactly when the positive replacement `owner ⊨
    /// owner[∀y.B := B(t)]` applies; the driver turns each matched tuple into
    /// that replacement instead of the (unentailed) bare instance.
    context: Option<PositiveContext>,
    /// For a registration without a `context`, the first refusal on its path
    /// (ADR-2149); read at the join so a dropped tuple is charged to its cause.
    inert: Option<InertReason>,
}

/// The source trigger a compiled [`Pattern`] came from, kept so term invention
/// can build ground trigger instances by substitution. `var_terms` are the
/// owning universal's bound-variable terms occurring in `trigger`, in
/// first-occurrence order.
#[derive(Debug, Clone)]
struct PatternTrigger {
    trigger: TermId,
    var_terms: Vec<TermId>,
}

/// Named facts that replay one false sibling of a detached quantified clause.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QuantifierFalseSiblingJustification {
    /// The exact false equality/disequality literal from the source instance.
    pub literal: TermId,
    /// Sorted source or recursively derived equality/disequality terms sufficient
    /// to make `literal` false in a fresh congruence closure.
    pub reasons: Vec<TermId>,
}

/// Exact provenance for one complete ground universal instance.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QuantifierInstanceCertificate {
    /// The untouched original universal assertion.
    pub assertion: TermId,
    /// Ground terms substituted for the universal prefix, outermost first.
    pub bindings: Vec<TermId>,
    /// The exact reconstructed ground instance.
    pub instance: TermId,
}

/// Exact provenance for one POSITIVE-POSITION replacement: a universal sitting
/// at a positive position of an already-trusted formula, replaced in place by
/// its own instance (ADR-2120).
///
/// This is the same clause both reference solvers emit for a nested universal,
/// reached from the other side. z3 mints a boolean variable for the quantifier
/// and adds `¬q ∨ body[x:=t]` (`qi_queue.cpp`), cvc5 adds `(=> q body)` and lets
/// its CNF stream produce that clause (`instantiate.cpp`); we rewrite the owner
/// in place, so for `owner = A ∨ ∀y.B(y)` the conclusion is `A ∨ B(t)` — the
/// residual context `A` IS the activation literal, carried inside the term, and
/// the ground solver's own search is the assignment that discharges it.
///
/// **Why it needs its own certificate rather than riding on
/// [`QuantifierInstanceCertificate`].** That one says "this ground term is the
/// instance of an ASSERTION". A replacement's conclusion is not an instance of
/// anything; it is the owner with one subformula swapped. Before ADR-2120 the
/// conclusion was pushed into the ground set with no derivation recorded at all,
/// so `collect_ground_derivations` declined at its `derivations.get(&term)?` and
/// every `unsat` downstream of one shipped UNCERTIFIED — sound, because
/// [`positive_instance_formula`] checked it in line, but with the evidence path
/// severed. This variant is what closes that.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QuantifierPositiveReplacementCertificate {
    /// The formula the universal was replaced inside. Either an original
    /// assertion or the conclusion of `owner_derivation`.
    pub owner: TermId,
    /// Argument indices from `owner`'s matrix down to the replaced universal.
    pub path: Vec<u32>,
    /// The replaced universal's binders, plus any of `owner`'s own binders the
    /// substitution instantiates, in substitution order.
    pub vars: Vec<SymbolId>,
    /// Ground terms substituted, in `vars` order.
    pub bindings: Vec<TermId>,
    /// The reconstructed conclusion `owner[∀y⃗.B := B(t⃗)]`.
    pub conclusion: TermId,
    /// How `owner` itself became trusted, when it is not an original assertion.
    /// `None` means "`owner` must be in the assertion set", and the checker
    /// enforces exactly that rather than taking the `None` as permission.
    pub owner_derivation: Option<Box<QuantifierGroundDerivation>>,
}

/// A generated ground equality/disequality derivation used by a later
/// false-sibling justification (ADR-0118).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum QuantifierGroundDerivation {
    /// A complete exact universal instance.
    Instance(QuantifierInstanceCertificate),
    /// An earlier independently checked detached propagation.
    Propagation(Box<QuantifierClausePropagationCertificate>),
    /// A universal replaced by its instance at a positive position of a trusted
    /// owner (ADR-2120).
    PositiveReplacement(Box<QuantifierPositiveReplacementCertificate>),
}

impl QuantifierGroundDerivation {
    fn conclusion(&self) -> TermId {
        match self {
            Self::Instance(certificate) => certificate.instance,
            Self::Propagation(certificate) => certificate.propagated_literal,
            Self::PositiveReplacement(certificate) => certificate.conclusion,
        }
    }
}

/// Replayable implication from one universal instance plus checked ground facts
/// to a detached equality/disequality literal (ADR-0117/0118).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QuantifierClausePropagationCertificate {
    /// The untouched original universal assertion.
    pub assertion: TermId,
    /// Ground terms substituted for the universal prefix, outermost first.
    pub bindings: Vec<TermId>,
    /// The exact complete source instance reconstructed from `assertion`.
    pub source_instance: TermId,
    /// The sole non-false equality/disequality literal propagated to QF search.
    pub propagated_literal: TermId,
    /// Every other source-instance literal, in clause order.
    pub false_siblings: Vec<QuantifierFalseSiblingJustification>,
    /// Sorted derivations for every named false-sibling reason that is not an
    /// original assertion. Source-only ADR-0117 certificates leave this empty.
    pub derived_reasons: Vec<QuantifierGroundDerivation>,
}

/// Independently checks a detached quantifier-clause propagation.
///
/// The checker reconstructs the complete universal instance and evaluates every
/// false sibling in a fresh e-graph containing only its named source or checked
/// derived reasons. It does not consult retained matching/search state.
#[must_use]
pub fn check_quantifier_clause_propagation(
    arena: &mut TermArena,
    assertions: &[TermId],
    certificate: &QuantifierClausePropagationCertificate,
) -> bool {
    check_quantifier_clause_propagations(arena, assertions, std::slice::from_ref(certificate))
}

/// Independently checks a batch of detached propagations under one shared
/// recursive replay budget.
#[must_use]
pub fn check_quantifier_clause_propagations(
    arena: &mut TermArena,
    assertions: &[TermId],
    certificates: &[QuantifierClausePropagationCertificate],
) -> bool {
    if certificates.is_empty() {
        return true;
    }
    let mut checker = QuantifierProvenanceChecker {
        assertions: assertions.iter().copied().collect(),
        remaining_nodes: max_quantifier_provenance_nodes(),
    };
    certificates
        .iter()
        .all(|certificate| checker.check_propagation(arena, certificate, 0))
}

/// Independently checks one generated ground derivation against the untouched
/// assertion set. This is the admission gate for retained online clauses.
#[must_use]
pub fn check_quantifier_ground_derivation(
    arena: &mut TermArena,
    assertions: &[TermId],
    derivation: &QuantifierGroundDerivation,
) -> bool {
    let mut checker = QuantifierProvenanceChecker {
        assertions: assertions.iter().copied().collect(),
        remaining_nodes: max_quantifier_provenance_nodes(),
    };
    checker.check_derivation(arena, derivation, 0)
}

/// Collect the checked derivations behind a ground refutation, or `None` to
/// decline.
///
/// `anchor` is the assertion list the driver was handed. Every derivation is
/// replayed against it here, at build time, by the same public checker the
/// evidence layer will later use.
///
/// Replaying rather than comparing lists is what makes the scope rules in
/// [`crate::quant_instance_set_cert`]'s module note enforced instead of merely
/// stated. An earlier version tried to detect rewriting by testing the
/// driver's working list against the caller's for equality; that is both too
/// strict (an identical list can be rebuilt) and too weak (it says nothing
/// about what the derivations actually cite). If a split, extraction or
/// promotion moved the anchor, the derivations cite terms the anchor does not
/// contain, [`check_quantifier_ground_derivation`] fails, and nothing is
/// collected — which is the intended outcome, reached by checking rather than
/// by guessing.
///
/// These derivations are **not yet a certificate**: they carry the producing
/// arena's ids. `crate::quant_instance_set_cert::portable_certificate` turns
/// them into one, or declines.
///
/// Lives here rather than in `quant_instance_set_cert` because it operates
/// purely on this module's own [`QuantifierGroundDerivation`] and
/// [`check_quantifier_ground_derivation`]; `quant_instance_set_cert` was this
/// function's only caller, so hosting it there made the two modules depend on
/// each other and closed a cycle across the crate's two largest files
/// (`docs/refactor-2026-08/03-solver-decomposition.md`, 2026-08-29).
#[must_use]
pub fn collect_ground_derivations(
    arena: &mut TermArena,
    anchor: &[TermId],
    ground: &[TermId],
    derivations: &HashMap<TermId, QuantifierGroundDerivation>,
) -> Option<Vec<QuantifierGroundDerivation>> {
    let asserted: HashSet<TermId> = anchor.iter().copied().collect();
    let mut used = Vec::new();
    for &term in ground {
        if asserted.contains(&term) {
            continue;
        }
        // A ground term that is neither asserted nor derived would make the
        // certificate unreplayable. Decline rather than emit a partial one.
        let derivation = derivations.get(&term)?;
        if !check_quantifier_ground_derivation(arena, anchor, derivation) {
            return None;
        }
        used.push(derivation.clone());
    }
    Some(used)
}

const MAX_QUANTIFIER_PROVENANCE_DEPTH: usize = 16;

axeyum_ir::cap_lever! {
    /// The effective value of [`MAX_QUANTIFIER_PROVENANCE_DEPTH`]: the compiled default, or
    /// `AXEYUM_MAX_QUANTIFIER_PROVENANCE_DEPTH` when that variable is set.
    ///
    /// A measurement lever, not a tuning knob. With the variable unset this is
    /// exactly `MAX_QUANTIFIER_PROVENANCE_DEPTH`, so the shipped binary is unchanged; a malformed
    /// value is refused rather than silently defaulted. See
    /// [`axeyum_ir::config_lever`] for the contract.
    fn max_quantifier_provenance_depth() -> usize = "AXEYUM_MAX_QUANTIFIER_PROVENANCE_DEPTH" or MAX_QUANTIFIER_PROVENANCE_DEPTH;
}

const MAX_QUANTIFIER_PROVENANCE_NODES: usize = 4096;

axeyum_ir::cap_lever! {
    /// The effective value of [`MAX_QUANTIFIER_PROVENANCE_NODES`]: the compiled default, or
    /// `AXEYUM_MAX_QUANTIFIER_PROVENANCE_NODES` when that variable is set.
    ///
    /// A measurement lever, not a tuning knob. With the variable unset this is
    /// exactly `MAX_QUANTIFIER_PROVENANCE_NODES`, so the shipped binary is unchanged; a malformed
    /// value is refused rather than silently defaulted. See
    /// [`axeyum_ir::config_lever`] for the contract.
    fn max_quantifier_provenance_nodes() -> usize = "AXEYUM_MAX_QUANTIFIER_PROVENANCE_NODES" or MAX_QUANTIFIER_PROVENANCE_NODES;
}

struct QuantifierProvenanceChecker {
    assertions: HashSet<TermId>,
    remaining_nodes: usize,
}

impl QuantifierProvenanceChecker {
    fn check_propagation(
        &mut self,
        arena: &mut TermArena,
        certificate: &QuantifierClausePropagationCertificate,
        depth: usize,
    ) -> bool {
        if depth > max_quantifier_provenance_depth() || !self.take_node() {
            return false;
        }
        let instance = QuantifierInstanceCertificate {
            assertion: certificate.assertion,
            bindings: certificate.bindings.clone(),
            instance: certificate.source_instance,
        };
        if equality_literal(arena, certificate.propagated_literal).is_none()
            || !self.check_instance(arena, &instance)
            || !Self::derivation_table_is_canonical(certificate)
        {
            return false;
        }

        let mut literals = Vec::new();
        collect_clause_literals(arena, certificate.source_instance, &mut literals);
        let Some(propagated_index) = literals
            .iter()
            .position(|&literal| literal == certificate.propagated_literal)
        else {
            return false;
        };
        if literals
            .iter()
            .skip(propagated_index + 1)
            .any(|&literal| literal == certificate.propagated_literal)
            || literals.len() != certificate.false_siblings.len() + 1
        {
            return false;
        }

        let required_derived: BTreeSet<TermId> = certificate
            .false_siblings
            .iter()
            .flat_map(|sibling| sibling.reasons.iter().copied())
            .filter(|reason| !self.assertions.contains(reason))
            .collect();
        let supplied_derived: BTreeSet<TermId> = certificate
            .derived_reasons
            .iter()
            .map(QuantifierGroundDerivation::conclusion)
            .collect();
        if required_derived != supplied_derived {
            return false;
        }
        for derivation in &certificate.derived_reasons {
            if !self.check_derivation(arena, derivation, depth + 1) {
                return false;
            }
        }

        let expected_siblings = literals
            .into_iter()
            .enumerate()
            .filter_map(|(index, literal)| (index != propagated_index).then_some(literal));
        let mut all_reasons = BTreeSet::new();
        for (expected, sibling) in expected_siblings.zip(&certificate.false_siblings) {
            if sibling.literal != expected
                || sibling
                    .reasons
                    .windows(2)
                    .any(|pair| pair[0].index() >= pair[1].index())
                || sibling
                    .reasons
                    .iter()
                    .any(|reason| !self.reason_is_available(certificate, *reason))
            {
                return false;
            }
            if matches!(arena.node(sibling.literal), TermNode::BoolConst(false)) {
                if !sibling.reasons.is_empty() {
                    return false;
                }
            } else {
                let mut facts = GroundEqualityContext::new(arena, &sibling.reasons);
                if evaluate_equality_clause(arena, sibling.literal, &mut facts)
                    != Some(ClauseValue::False)
                {
                    return false;
                }
            }
            all_reasons.extend(sibling.reasons.iter().copied());
        }
        let mut facts =
            GroundEqualityContext::new(arena, &all_reasons.into_iter().collect::<Vec<_>>());
        evaluate_equality_clause(arena, certificate.source_instance, &mut facts)
            == Some(ClauseValue::Unit)
    }

    fn check_derivation(
        &mut self,
        arena: &mut TermArena,
        derivation: &QuantifierGroundDerivation,
        depth: usize,
    ) -> bool {
        if depth > max_quantifier_provenance_depth() {
            return false;
        }
        match derivation {
            QuantifierGroundDerivation::Instance(certificate) => {
                self.take_node() && self.check_instance(arena, certificate)
            }
            QuantifierGroundDerivation::Propagation(certificate) => {
                self.check_propagation(arena, certificate, depth)
            }
            QuantifierGroundDerivation::PositiveReplacement(certificate) => {
                self.check_positive_replacement(arena, certificate, depth)
            }
        }
    }

    /// Independently checks one positive-position replacement (ADR-2120).
    ///
    /// Two obligations, and the certificate is refused unless BOTH hold:
    ///
    /// * **the owner is trusted** — it is an original assertion, or
    ///   `owner_derivation` checks here and concludes exactly `owner`. A missing
    ///   `owner_derivation` on a non-asserted owner is a refusal, never a pass;
    /// * **the conclusion is the one the owner licenses** —
    ///   [`positive_instance_formula`] re-derives it from
    ///   `(owner, path, vars, bindings)` alone and it must equal
    ///   `certificate.conclusion`. Every side condition (positive arrival, no
    ///   binder crossed, sorts, capture, complete instantiation) lives there and
    ///   is enforced by re-running it, not by trusting that the producer ran it.
    ///
    /// The recursion is bounded by the shared depth and node budgets, so an
    /// owner chain cannot make a check unbounded.
    fn check_positive_replacement(
        &mut self,
        arena: &mut TermArena,
        certificate: &QuantifierPositiveReplacementCertificate,
        depth: usize,
    ) -> bool {
        if !self.take_node() {
            return false;
        }
        match &certificate.owner_derivation {
            None => {
                if !self.assertions.contains(&certificate.owner) {
                    return false;
                }
            }
            Some(owner_derivation) => {
                if owner_derivation.conclusion() != certificate.owner
                    || !self.check_derivation(arena, owner_derivation, depth + 1)
                {
                    return false;
                }
            }
        }
        positive_instance_formula(
            arena,
            certificate.owner,
            &certificate.path,
            &certificate.vars,
            &certificate.bindings,
        ) == Some(certificate.conclusion)
    }

    fn check_instance(
        &self,
        arena: &mut TermArena,
        certificate: &QuantifierInstanceCertificate,
    ) -> bool {
        if !self.assertions.contains(&certificate.assertion) {
            return false;
        }
        let (vars, body) = peel_foralls(arena, certificate.assertion);
        if vars.is_empty() || vars.len() != certificate.bindings.len() {
            return false;
        }
        let bound: HashSet<SymbolId> = vars.iter().copied().collect();
        if vars
            .iter()
            .zip(&certificate.bindings)
            .any(|(&var, &binding)| {
                arena.symbol(var).1 != arena.sort_of(binding)
                    || contains_any_symbol(arena, binding, &bound)
            })
        {
            return false;
        }
        let replacements: HashMap<TermId, TermId> = vars
            .iter()
            .map(|&var| arena.var(var))
            .zip(certificate.bindings.iter().copied())
            .collect();
        let mut memo = HashMap::new();
        replace_subterms(arena, body, &replacements, &mut memo)
            .is_ok_and(|instance| instance == certificate.instance)
    }

    fn derivation_table_is_canonical(certificate: &QuantifierClausePropagationCertificate) -> bool {
        certificate
            .derived_reasons
            .windows(2)
            .all(|pair| pair[0].conclusion().index() < pair[1].conclusion().index())
    }

    fn reason_is_available(
        &self,
        certificate: &QuantifierClausePropagationCertificate,
        reason: TermId,
    ) -> bool {
        equality_literal_reason_shape(reason, &self.assertions, certificate)
    }

    fn take_node(&mut self) -> bool {
        let Some(remaining) = self.remaining_nodes.checked_sub(1) else {
            return false;
        };
        self.remaining_nodes = remaining;
        true
    }
}

fn equality_literal_reason_shape(
    reason: TermId,
    assertions: &HashSet<TermId>,
    certificate: &QuantifierClausePropagationCertificate,
) -> bool {
    assertions.contains(&reason)
        || certificate
            .derived_reasons
            .binary_search_by_key(&reason.index(), |derivation| {
                derivation.conclusion().index()
            })
            .is_ok()
}

#[derive(Debug, Default)]
struct PatternPathNode {
    children: BTreeMap<PatternPathStep, usize>,
    terminals: Vec<PatternPathTerminal>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct GroundArgumentFilter {
    argument_index: usize,
    declaration: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct PatternPathStep {
    declaration: u32,
    argument_index: usize,
    ground_argument: Option<GroundArgumentFilter>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct PatternPathTerminal {
    pattern_index: usize,
    start_declaration: Option<u32>,
}

#[derive(Debug, Clone, Copy)]
enum PatternFilterMode {
    ClassAndGround,
    #[cfg(test)]
    Unfiltered,
    #[cfg(test)]
    ClassOnly,
    #[cfg(test)]
    GroundOnly,
}

impl PatternFilterMode {
    fn use_class_labels(self) -> bool {
        match self {
            Self::ClassAndGround => true,
            #[cfg(test)]
            Self::ClassOnly => true,
            #[cfg(test)]
            Self::Unfiltered | Self::GroundOnly => false,
        }
    }

    fn use_ground_arguments(self) -> bool {
        match self {
            Self::ClassAndGround => true,
            #[cfg(test)]
            Self::GroundOnly => true,
            #[cfg(test)]
            Self::Unfiltered | Self::ClassOnly => false,
        }
    }
}

/// Shared child-to-root `(declaration, argument-index)` paths (ADR-0114).
#[derive(Debug)]
struct PatternPathIndex {
    nodes: Vec<PatternPathNode>,
}

impl Default for PatternPathIndex {
    fn default() -> Self {
        Self {
            nodes: vec![PatternPathNode::default()],
        }
    }
}

impl PatternPathIndex {
    fn add_pattern(&mut self, pattern: &Pattern, pattern_index: usize) {
        self.add_subpattern_paths(pattern, &[], pattern_index);
    }

    fn add_subpattern_paths(
        &mut self,
        pattern: &Pattern,
        outer_path: &[PatternPathStep],
        pattern_index: usize,
    ) {
        let Pattern::App(declaration, arguments) = pattern else {
            return;
        };
        let ground_argument =
            arguments
                .iter()
                .enumerate()
                .find_map(|(argument_index, argument)| match argument {
                    Pattern::App(declaration, children) if children.is_empty() => {
                        Some(GroundArgumentFilter {
                            argument_index,
                            declaration: *declaration,
                        })
                    }
                    Pattern::Var(_) | Pattern::App(_, _) => None,
                });
        for (argument_index, child) in arguments.iter().enumerate() {
            let mut path = Vec::with_capacity(outer_path.len() + 1);
            path.push(PatternPathStep {
                declaration: *declaration,
                argument_index,
                ground_argument,
            });
            path.extend_from_slice(outer_path);
            let start_declaration = match child {
                Pattern::App(declaration, _) => Some(*declaration),
                Pattern::Var(_) => None,
            };
            self.insert(
                &path,
                PatternPathTerminal {
                    pattern_index,
                    start_declaration,
                },
            );
            self.add_subpattern_paths(child, &path, pattern_index);
        }
    }

    fn insert(&mut self, path: &[PatternPathStep], terminal: PatternPathTerminal) {
        let mut node_index = 0;
        for &step in path {
            let next = if let Some(&next) = self.nodes[node_index].children.get(&step) {
                next
            } else {
                let next = self.nodes.len();
                self.nodes.push(PatternPathNode::default());
                self.nodes[node_index].children.insert(step, next);
                next
            };
            node_index = next;
        }
        self.nodes[node_index].terminals.push(terminal);
    }

    fn finish(&mut self) {
        for node in &mut self.nodes {
            node.terminals.sort_unstable();
            node.terminals.dedup();
        }
    }

    #[cfg(test)]
    fn affected_patterns(&self, egraph: &EGraph, starts: &[ENodeId]) -> BTreeSet<usize> {
        self.affected_patterns_with_filters(egraph, starts, PatternFilterMode::ClassAndGround)
    }

    fn affected_candidates(
        &self,
        egraph: &EGraph,
        starts: &[ENodeId],
    ) -> BTreeMap<usize, BTreeSet<ENodeId>> {
        self.affected_candidates_with_filters(egraph, starts, PatternFilterMode::ClassAndGround)
    }

    #[cfg(test)]
    fn affected_patterns_with_filters(
        &self,
        egraph: &EGraph,
        starts: &[ENodeId],
        filters: PatternFilterMode,
    ) -> BTreeSet<usize> {
        self.affected_candidates_with_filters(egraph, starts, filters)
            .into_keys()
            .collect()
    }

    fn affected_candidates_with_filters(
        &self,
        egraph: &EGraph,
        starts: &[ENodeId],
        filters: PatternFilterMode,
    ) -> BTreeMap<usize, BTreeSet<ENodeId>> {
        let mut pending = Vec::new();
        let mut seen = HashSet::new();
        for &start in starts {
            let start = egraph.root(start);
            let state = (start, 0, start);
            if seen.insert(state) {
                pending.push(state);
            }
        }

        let mut candidates: BTreeMap<usize, BTreeSet<ENodeId>> = BTreeMap::new();
        while let Some((class, path_node, start_class)) = pending.pop() {
            for &parent in egraph.parents(class) {
                let declaration = egraph.decl(parent);
                for (argument_index, &argument) in egraph.args(parent).iter().enumerate() {
                    if egraph.root(argument) != class {
                        continue;
                    }
                    for (step, &next_path_node) in &self.nodes[path_node].children {
                        if step.declaration != declaration
                            || step.argument_index != argument_index
                            || (filters.use_ground_arguments()
                                && !Self::ground_argument_matches(egraph, parent, *step))
                        {
                            continue;
                        }
                        for terminal in &self.nodes[next_path_node].terminals {
                            if !filters.use_class_labels()
                                || terminal.start_declaration.is_none_or(|required| {
                                    egraph.class_has_declaration(start_class, required)
                                })
                            {
                                candidates
                                    .entry(terminal.pattern_index)
                                    .or_default()
                                    .insert(parent);
                            }
                        }
                        let state = (egraph.root(parent), next_path_node, start_class);
                        if seen.insert(state) {
                            pending.push(state);
                        }
                    }
                }
            }
        }
        candidates
    }

    fn ground_argument_matches(egraph: &EGraph, parent: ENodeId, step: PatternPathStep) -> bool {
        let Some(filter) = step.ground_argument else {
            return true;
        };
        egraph
            .args(parent)
            .get(filter.argument_index)
            .is_some_and(|&argument| egraph.class_has_declaration(argument, filter.declaration))
    }
}

#[derive(Debug, Clone, Copy)]
enum MergeInvalidationMode {
    ExactPaths,
    #[cfg(test)]
    ExactPathsFullPatterns,
    #[cfg(test)]
    ExactPathsUnfiltered,
    #[cfg(test)]
    ExactPathsClassOnly,
    #[cfg(test)]
    ExactPathsGroundOnly,
    #[cfg(test)]
    Declarations,
    #[cfg(test)]
    All,
}

/// Retained matching state for one quantified refutation attempt (ADR-0111/0112).
///
/// Patterns and bridge declaration ids are stable for the complete attempt.
/// Ground terms and equalities grow monotonically between rounds. Add-only
/// rounds extend a revision-checked e-graph index and rematch only patterns whose
/// root declaration gained an application. Merge rounds additionally rematch
/// roots reached through transitive e-graph parent paths. Generated top-level
/// terms retain exact-instance or checked-propagation derivations for later
/// false-sibling explanations.
/// `(assertion, binder prefix, body, admissible, positive-replacement context)`
/// — the per-universal input [`IncrementalEmatchSession::new_with_nested`]
/// compiles, before triggers are selected.
type CompiledUniversalSpec = (
    TermId,
    Vec<SymbolId>,
    TermId,
    bool,
    Option<PositiveContext>,
    Option<InertReason>,
);

struct IncrementalEmatchSession {
    bridge: InstBridge,
    patterns: Vec<Pattern>,
    /// Source trigger per pattern index (the first universal that compiled the
    /// pattern), for term invention. `None` only if a pattern was registered
    /// without a source trigger.
    pattern_triggers: Vec<Option<PatternTrigger>>,
    patterns_by_root: HashMap<u32, Vec<usize>>,
    quantifiers_by_pattern: HashMap<usize, Vec<usize>>,
    merge_paths: PatternPathIndex,
    /// Patterns requiring a complete root-declaration scan (initialization and
    /// test-only conservative baselines).
    dirty_patterns: BTreeSet<usize>,
    /// Exact top applications added or reached since each pattern's last scan.
    candidate_patterns: BTreeMap<usize, BTreeSet<ENodeId>>,
    pattern_matches: Vec<Vec<Substitution>>,
    match_index: EMatchIndex,
    quantifiers: Vec<CompiledUniversal>,
    processed_ground: HashSet<TermId>,
    source_ground: HashSet<TermId>,
    ground_derivations: HashMap<TermId, QuantifierGroundDerivation>,
    equality_reason_terms: HashMap<u32, TermId>,
    disequality_nodes: Vec<(TermId, ENodeId, ENodeId)>,
    disequalities: HashSet<(ENodeId, ENodeId)>,
    match_rounds: usize,
    pattern_executions: usize,
    candidate_applications_scanned: usize,
    merge_invalidations: usize,
    merge_affected_patterns: usize,
    extensions: usize,
    /// Per-universal `(emitted joined tuples, starved joins)` — diagnostics
    /// for the `AXEYUM_QPROBE` fixpoint report only.
    join_stats: Vec<(usize, usize)>,
    /// Per-universal admission attribution for the `AXEYUM_QPROBE` fixpoint
    /// report only. Taken out by [`admit_next_source_batch`] for the duration
    /// of a round (the pools below it need `&mut` while the matcher is read).
    admission_census: AdmissionCensus,
    /// Slice 3: `(quantifier index, witness tuple)` for every registration whose
    /// triggers fired this round. The driver drains these and turns each into the
    /// entailed positive replacement of the owner formula; the matcher itself
    /// never asserts anything for a registration.
    pending_positive: Vec<(usize, Vec<TermId>)>,
}

impl IncrementalEmatchSession {
    #[allow(
        dead_code,
        reason = "the no-registration shorthand; the loop now always passes a \
                  (usually empty) registration slice, the unit tests use this"
    )]
    fn new(arena: &mut TermArena, foralls: &[TermId]) -> Self {
        Self::new_with_nested(arena, foralls, &[])
    }

    /// [`Self::new`] plus first-class registration of universals that occur in
    /// non-entailed positions. Each registration is compiled exactly like an
    /// asserted universal — own binder prefix, own body, triggers selected from
    /// that body — but carries `active: false`, so no instance of it is ever
    /// admitted or certified. With an empty `nested` slice this is byte-identical
    /// to the historical constructor.
    #[allow(
        clippy::too_many_lines,
        reason = "one constructor: compile universals, intern patterns, build indices"
    )]
    fn new_with_nested(
        arena: &mut TermArena,
        foralls: &[TermId],
        nested: &[NestedRegistration],
    ) -> Self {
        let mut bridge = InstBridge::new();
        let mut patterns = Vec::new();
        let mut pattern_triggers: Vec<Option<PatternTrigger>> = Vec::new();
        let mut pattern_ids: HashMap<Pattern, usize> = HashMap::new();
        let mut quantifiers = Vec::with_capacity(foralls.len() + nested.len());

        let compiled: Vec<CompiledUniversalSpec> = foralls
            .iter()
            .map(|&forall_term| {
                let (vars, body) = peel_foralls(arena, forall_term);
                (forall_term, vars, body, true, None, None)
            })
            .chain(nested.iter().map(|registration| {
                (
                    registration.quantifier,
                    registration.vars.clone(),
                    registration.body,
                    false,
                    registration.context.clone(),
                    registration.inert,
                )
            }))
            .collect();

        // Every symbol bound by ANY binder in the compiled set. A user trigger
        // naming one of these that this universal does not itself bind is a
        // trigger over a variable frozen to a constant that no ground term can
        // equal — it would compile and then never fire, starving the universal
        // where auto-selection would have worked.
        let mut binders: HashSet<SymbolId> = HashSet::new();
        for (assertion, _, body, _, _, _) in &compiled {
            collect_binder_symbols(arena, *assertion, &mut binders);
            collect_binder_symbols(arena, *body, &mut binders);
        }

        for (assertion, vars, body, active, context, inert) in compiled {
            let var_terms = vars.iter().map(|&var| arena.var(var)).collect();
            let var_index: HashMap<SymbolId, u32> = vars
                .iter()
                .enumerate()
                .map(|(index, &var)| (var, u32::try_from(index).expect("variable count fits u32")))
                .collect();
            let mut pattern_indices: Vec<usize> = Vec::new();
            let mut pattern_groups: Vec<Vec<usize>> = Vec::new();
            if !vars.is_empty() {
                // A user `:pattern` annotation REPLACES trigger selection for
                // this universal; auto-selection is the fallback when there is
                // none, or when none of the alternatives survives
                // [`usable_trigger_groups`]. Replacing rather than adding is
                // what makes the annotation mean what the author wrote — and it
                // is also the only direction that can cost anything, so it costs
                // *completeness*: fewer proposed tuples, never a wrong verdict.
                // See [`usable_trigger_groups`] for why that asymmetry holds.
                let annotation = user_trigger_groups(arena, assertion);
                let user_groups = annotation
                    .as_ref()
                    .map(|groups| usable_trigger_groups(arena, groups, &var_index, &binders))
                    .filter(|groups| !groups.is_empty());
                // Whether an annotation reached this loop at all is not
                // otherwise observable — the verdict is not a reliable witness,
                // because term invention can reach an instance the trigger
                // excludes. `AXEYUM_QPROBE=1` says so directly, including the
                // declined case, which is the one that looks like success.
                if qprobe_enabled()
                    && let Some(annotation) = &annotation
                {
                    eprintln!(
                        "QPROBE user-triggers vars={} written={} used={}",
                        vars.len(),
                        annotation.len(),
                        user_groups.as_ref().map_or(0, Vec::len)
                    );
                }
                let annotated = user_groups.is_some();
                let source_groups =
                    user_groups.unwrap_or_else(|| select_trigger_groups(arena, body, &var_index));
                // The AUTO-selection counterpart of the `user-triggers` line
                // above, and the only observable that says whether
                // `AXEYUM_QINST_TRIGGER_ALTERNATIVES` reached the solve at all.
                // Without it an A/B in which the variable never arrives prints a
                // perfect zero that looks exactly like agreement, and nothing
                // distinguishes the two.
                if qprobe_enabled() && !annotated {
                    eprintln!(
                        "QPROBE auto-triggers vars={} alternatives={} cap={}",
                        vars.len(),
                        source_groups.len(),
                        trigger_alternative_cap(),
                    );
                }
                for group in source_groups {
                    let mut group_indices = Vec::with_capacity(group.len());
                    for trigger in group {
                        let pattern = bridge.trigger_to_pattern(arena, trigger, &var_index);
                        let index = if let Some(&index) = pattern_ids.get(&pattern) {
                            index
                        } else {
                            let index = patterns.len();
                            patterns.push(pattern.clone());
                            let mut trigger_vars = std::collections::HashSet::new();
                            collect_vars(arena, trigger, &var_index, &mut trigger_vars);
                            let mut ordered: Vec<SymbolId> = trigger_vars.into_iter().collect();
                            ordered.sort_by_key(|symbol| var_index[symbol]);
                            pattern_triggers.push(Some(PatternTrigger {
                                trigger,
                                var_terms: ordered.iter().map(|&var| arena.var(var)).collect(),
                            }));
                            pattern_ids.insert(pattern, index);
                            index
                        };
                        group_indices.push(index);
                        if !pattern_indices.contains(&index) {
                            pattern_indices.push(index);
                        }
                    }
                    if !group_indices.is_empty() {
                        pattern_groups.push(group_indices);
                    }
                }
            }
            if qprobe_enabled() && pattern_indices.is_empty() && !vars.is_empty() {
                let diagnosis = diagnose_triggerless(arena, body, &var_index);
                let parents: Vec<String> = diagnosis
                    .parents
                    .iter()
                    .map(|(op, count)| format!("{op}:{count}"))
                    .collect();
                eprintln!(
                    "QPROBE triggerless universal[{}] vars={} candidates={} absent={} \
                     under_binder={} interpreted={} eq_ground={} eq_covered={} eq_none={} \
                     active={active} context={} parents=[{}]",
                    quantifiers.len(),
                    vars.len(),
                    diagnosis.candidates,
                    diagnosis.absent,
                    diagnosis.under_binder_only,
                    diagnosis.interpreted_only,
                    diagnosis.eq_ground,
                    diagnosis.eq_covered,
                    diagnosis.eq_none,
                    context.is_some(),
                    parents.join(","),
                );
            }
            quantifiers.push(CompiledUniversal {
                assertion,
                vars,
                var_terms,
                body,
                pattern_indices,
                pattern_groups,
                active,
                context,
                inert,
            });
        }

        let mut patterns_by_root: HashMap<u32, Vec<usize>> = HashMap::new();
        for (index, pattern) in patterns.iter().enumerate() {
            if let Pattern::App(decl, _) = pattern {
                patterns_by_root.entry(*decl).or_default().push(index);
            }
        }
        let dirty_patterns = (0..patterns.len()).collect();
        let mut quantifiers_by_pattern: HashMap<usize, Vec<usize>> = HashMap::new();
        for (quantifier_index, quantifier) in quantifiers.iter().enumerate() {
            let unique_patterns: BTreeSet<usize> =
                quantifier.pattern_indices.iter().copied().collect();
            for pattern in unique_patterns {
                quantifiers_by_pattern
                    .entry(pattern)
                    .or_default()
                    .push(quantifier_index);
            }
        }
        let pattern_matches = vec![Vec::new(); patterns.len()];
        let match_index = bridge.egraph.new_match_index();
        let mut merge_paths = PatternPathIndex::default();
        for (index, pattern) in patterns.iter().enumerate() {
            merge_paths.add_pattern(pattern, index);
        }
        merge_paths.finish();

        Self {
            bridge,
            patterns,
            pattern_triggers,
            patterns_by_root,
            quantifiers_by_pattern,
            merge_paths,
            dirty_patterns,
            candidate_patterns: BTreeMap::new(),
            pattern_matches,
            match_index,
            quantifiers,
            processed_ground: HashSet::new(),
            source_ground: HashSet::new(),
            ground_derivations: HashMap::new(),
            equality_reason_terms: HashMap::new(),
            disequality_nodes: Vec::new(),
            disequalities: HashSet::new(),
            match_rounds: 0,
            pattern_executions: 0,
            candidate_applications_scanned: 0,
            merge_invalidations: 0,
            merge_affected_patterns: 0,
            extensions: 0,
            join_stats: Vec::new(),
            admission_census: AdmissionCensus::default(),
            pending_positive: Vec::new(),
        }
    }

    /// Registers only top-level ground terms not seen in an earlier round. All
    /// term nodes are added before positive equalities are merged, matching the
    /// monotone add-node/merge notification order used by a retained MAM.
    #[cfg(test)]
    fn extend_ground(&mut self, arena: &TermArena, ground: &[TermId]) {
        self.extend_ground_impl(
            arena,
            ground,
            &HashMap::new(),
            MergeInvalidationMode::ExactPaths,
        );
    }

    fn extend_ground_with_derivations(
        &mut self,
        arena: &TermArena,
        ground: &[TermId],
        derivations: &HashMap<TermId, QuantifierGroundDerivation>,
    ) {
        self.extend_ground_impl(
            arena,
            ground,
            derivations,
            MergeInvalidationMode::ExactPaths,
        );
    }

    #[cfg(test)]
    fn extend_ground_with_full_merge_invalidation(&mut self, arena: &TermArena, ground: &[TermId]) {
        self.extend_ground_impl(arena, ground, &HashMap::new(), MergeInvalidationMode::All);
    }

    #[cfg(test)]
    fn extend_ground_with_declaration_merge_invalidation(
        &mut self,
        arena: &TermArena,
        ground: &[TermId],
    ) {
        self.extend_ground_impl(
            arena,
            ground,
            &HashMap::new(),
            MergeInvalidationMode::Declarations,
        );
    }

    #[cfg(test)]
    fn extend_ground_with_path_filters(
        &mut self,
        arena: &TermArena,
        ground: &[TermId],
        filters: PatternFilterMode,
    ) {
        let mode = match filters {
            PatternFilterMode::ClassAndGround => MergeInvalidationMode::ExactPaths,
            PatternFilterMode::Unfiltered => MergeInvalidationMode::ExactPathsUnfiltered,
            PatternFilterMode::ClassOnly => MergeInvalidationMode::ExactPathsClassOnly,
            PatternFilterMode::GroundOnly => MergeInvalidationMode::ExactPathsGroundOnly,
        };
        self.extend_ground_impl(arena, ground, &HashMap::new(), mode);
    }

    #[cfg(test)]
    fn extend_ground_with_full_pattern_path_invalidation(
        &mut self,
        arena: &TermArena,
        ground: &[TermId],
    ) {
        self.extend_ground_impl(
            arena,
            ground,
            &HashMap::new(),
            MergeInvalidationMode::ExactPathsFullPatterns,
        );
    }

    fn extend_ground_impl(
        &mut self,
        arena: &TermArena,
        ground: &[TermId],
        derivations: &HashMap<TermId, QuantifierGroundDerivation>,
        merge_invalidation: MergeInvalidationMode,
    ) {
        let new_terms: Vec<TermId> = ground
            .iter()
            .copied()
            .filter(|term| self.processed_ground.insert(*term))
            .collect();
        if new_terms.is_empty() {
            return;
        }
        if self.extensions == 0 {
            self.source_ground.extend(new_terms.iter().copied());
        } else {
            for &term in &new_terms {
                if let Some(derivation) = derivations.get(&term) {
                    self.ground_derivations.insert(term, derivation.clone());
                }
            }
        }
        self.extensions += 1;
        let node_start = self.bridge.egraph.len();

        for &term in &new_terms {
            self.bridge.add_term(arena, term);
        }
        let added_applications = self.bridge.egraph.application_nodes_since(node_start);
        let mut merge_starts = Vec::new();
        for &term in &new_terms {
            if let Some((true, lhs, rhs)) = equality_literal(arena, term) {
                self.equality_reason_terms
                    .insert(u32::try_from(term.index()).unwrap_or(u32::MAX), term);
                let lhs = self.bridge.add_term(arena, lhs);
                let rhs = self.bridge.add_term(arena, rhs);
                if !self.bridge.egraph.equal(lhs, rhs) {
                    merge_starts.extend([lhs, rhs]);
                }
                self.bridge
                    .egraph
                    .merge(lhs, rhs, u32::try_from(term.index()).unwrap_or(u32::MAX));
            }
        }

        for application in added_applications {
            if let Some(patterns) = self
                .patterns_by_root
                .get(&self.bridge.egraph.decl(application))
            {
                for &pattern in patterns {
                    self.candidate_patterns
                        .entry(pattern)
                        .or_default()
                        .insert(application);
                }
            }
        }
        if !merge_starts.is_empty() {
            let affected_count = self.queue_merge_invalidation(&merge_starts, merge_invalidation);
            self.merge_invalidations += 1;
            self.merge_affected_patterns += affected_count;
        }
        for &term in &new_terms {
            if let Some((false, lhs, rhs)) = equality_literal(arena, term) {
                let lhs = self.bridge.add_term(arena, lhs);
                let rhs = self.bridge.add_term(arena, rhs);
                self.disequality_nodes.push((term, lhs, rhs));
            }
        }
        self.refresh_disequalities();
    }

    fn queue_merge_invalidation(
        &mut self,
        merge_starts: &[ENodeId],
        mode: MergeInvalidationMode,
    ) -> usize {
        match mode {
            MergeInvalidationMode::ExactPaths => {
                let affected = self
                    .merge_paths
                    .affected_candidates(&self.bridge.egraph, merge_starts);
                self.queue_candidate_map(affected)
            }
            #[cfg(test)]
            MergeInvalidationMode::ExactPathsFullPatterns => {
                let affected = self
                    .merge_paths
                    .affected_patterns(&self.bridge.egraph, merge_starts);
                let count = affected.len();
                self.dirty_patterns.extend(affected);
                count
            }
            #[cfg(test)]
            MergeInvalidationMode::ExactPathsUnfiltered => {
                let affected = self.merge_paths.affected_candidates_with_filters(
                    &self.bridge.egraph,
                    merge_starts,
                    PatternFilterMode::Unfiltered,
                );
                self.queue_candidate_map(affected)
            }
            #[cfg(test)]
            MergeInvalidationMode::ExactPathsClassOnly => {
                let affected = self.merge_paths.affected_candidates_with_filters(
                    &self.bridge.egraph,
                    merge_starts,
                    PatternFilterMode::ClassOnly,
                );
                self.queue_candidate_map(affected)
            }
            #[cfg(test)]
            MergeInvalidationMode::ExactPathsGroundOnly => {
                let affected = self.merge_paths.affected_candidates_with_filters(
                    &self.bridge.egraph,
                    merge_starts,
                    PatternFilterMode::GroundOnly,
                );
                self.queue_candidate_map(affected)
            }
            #[cfg(test)]
            MergeInvalidationMode::Declarations => {
                let mut affected = BTreeSet::new();
                for declaration in self
                    .bridge
                    .egraph
                    .inverted_parent_declarations(merge_starts)
                {
                    if let Some(patterns) = self.patterns_by_root.get(&declaration) {
                        affected.extend(patterns.iter().copied());
                    }
                }
                let count = affected.len();
                self.dirty_patterns.extend(affected);
                count
            }
            #[cfg(test)]
            MergeInvalidationMode::All => {
                self.dirty_patterns.extend(0..self.patterns.len());
                self.patterns.len()
            }
        }
    }

    fn queue_candidate_map(&mut self, affected: BTreeMap<usize, BTreeSet<ENodeId>>) -> usize {
        let count = affected.len();
        for (pattern, candidates) in affected {
            self.candidate_patterns
                .entry(pattern)
                .or_default()
                .extend(candidates);
        }
        count
    }

    fn refresh_disequalities(&mut self) {
        self.disequalities.clear();
        for &(_, lhs, rhs) in &self.disequality_nodes {
            let lhs = self.bridge.egraph.root(lhs);
            let rhs = self.bridge.egraph.root(rhs);
            self.disequalities.insert(ordered_node_pair(lhs, rhs));
        }
    }

    /// Finds source instances enabled only modulo the retained SAT candidate's
    /// true equalities (ADR-0120). Candidate merges live in one e-graph scope;
    /// concrete tuples are materialized before pop, and only complete exact
    /// instances leave this method. Candidate facts never enter explanation maps.
    fn scoped_candidate_instances(
        &mut self,
        arena: &mut TermArena,
        equality_terms: &[TermId],
        deadline: Option<Instant>,
    ) -> Option<ScopedCandidateBatch> {
        self.scoped_candidate_instances_with_limits(
            arena,
            equality_terms,
            MAX_CANDIDATE_EQUALITIES,
            MAX_CANDIDATE_APPLICATIONS,
            deadline,
        )
    }

    fn scoped_candidate_instances_with_limits(
        &mut self,
        arena: &mut TermArena,
        equality_terms: &[TermId],
        equality_limit: usize,
        application_limit: usize,
        deadline: Option<Instant>,
    ) -> Option<ScopedCandidateBatch> {
        if equality_terms.len() > equality_limit {
            return None;
        }
        let mut endpoints = Vec::new();
        for &term in equality_terms {
            let (true, lhs, rhs) = equality_literal(arena, term)? else {
                return None;
            };
            let (&lhs, &rhs) = (
                self.bridge.term_to_node.get(&lhs)?,
                self.bridge.term_to_node.get(&rhs)?,
            );
            if !self.bridge.egraph.equal(lhs, rhs) {
                endpoints.push((lhs, rhs));
            }
        }
        if endpoints.is_empty() {
            return Some(ScopedCandidateBatch {
                batch: GeneratedGroundBatch {
                    urgent: Vec::new(),
                    units: Vec::new(),
                    deferred: Vec::new(),
                    derivations: HashMap::new(),
                    redundant: 0,
                },
                pattern_executions: 0,
                applications_scanned: 0,
            });
        }

        self.bridge.egraph.push();
        let mut merge_starts = Vec::with_capacity(endpoints.len() * 2);
        for (lhs, rhs) in endpoints {
            merge_starts.extend([lhs, rhs]);
            self.bridge.egraph.merge(lhs, rhs, u32::MAX);
        }
        let affected = self
            .merge_paths
            .affected_candidates(&self.bridge.egraph, &merge_starts);
        let applications_scanned = affected.values().map(BTreeSet::len).sum::<usize>();
        if applications_scanned > application_limit {
            self.bridge.egraph.pop();
            return None;
        }

        let dirty: Vec<usize> = affected.keys().copied().collect();
        let patterns: Vec<Pattern> = dirty
            .iter()
            .map(|&index| self.patterns[index].clone())
            .collect();
        let candidates: Vec<Vec<ENodeId>> = affected
            .into_values()
            .map(|nodes| nodes.into_iter().collect())
            .collect();
        let mut scoped_matches: BTreeMap<usize, Vec<Substitution>> = BTreeMap::new();
        let mut impacted_quantifiers = BTreeSet::new();
        if !dirty.is_empty() {
            let mut scoped_index = self.bridge.egraph.new_match_index();
            let matches = self.bridge.egraph.ematch_many_candidates_indexed(
                &patterns,
                &candidates,
                &mut scoped_index,
            );
            for (index, matches) in dirty.iter().copied().zip(matches) {
                let mut combined = self.pattern_matches[index].clone();
                combined.extend(matches);
                combined.sort_unstable();
                combined.dedup();
                scoped_matches.insert(index, combined);
                if let Some(quantifiers) = self.quantifiers_by_pattern.get(&index) {
                    impacted_quantifiers.extend(quantifiers.iter().copied());
                }
            }
        }
        let mut remaining = ground_budget().join_ceiling;
        let mut tuple_batches = Vec::with_capacity(impacted_quantifiers.len());
        for index in impacted_quantifiers {
            let joined = self.witness_tuples_with_overrides(
                &self.quantifiers[index],
                &self.pattern_matches,
                Some(&scoped_matches),
                remaining,
                deadline,
            );
            let tuples = joined.map(|(tuples, consumed)| {
                remaining = remaining.saturating_sub(consumed);
                tuples
            });
            tuple_batches.push((index, tuples));
        }
        self.bridge.egraph.pop();
        Some(ScopedCandidateBatch {
            batch: self.materialize_candidate_instances(arena, tuple_batches),
            pattern_executions: dirty.len(),
            applications_scanned,
        })
    }

    fn materialize_candidate_instances(
        &self,
        arena: &mut TermArena,
        tuple_batches: Vec<(usize, Option<Vec<Vec<TermId>>>)>,
    ) -> GeneratedGroundBatch {
        let mut urgent = Vec::new();
        let mut derivations = HashMap::new();
        for (quantifier_index, tuples) in tuple_batches {
            let Some(tuples) = tuples else {
                continue;
            };
            let quantifier = &self.quantifiers[quantifier_index];
            // Registrations are matched, never asserted (see `active`).
            if !quantifier.active {
                continue;
            }
            for tuple in tuples {
                let replacements: HashMap<TermId, TermId> = quantifier
                    .var_terms
                    .iter()
                    .copied()
                    .zip(tuple.iter().copied())
                    .collect();
                let mut memo = HashMap::new();
                let Ok(instance) =
                    replace_subterms(arena, quantifier.body, &replacements, &mut memo)
                else {
                    continue;
                };
                derivations.entry(instance).or_insert_with(|| {
                    QuantifierGroundDerivation::Instance(QuantifierInstanceCertificate {
                        assertion: quantifier.assertion,
                        bindings: tuple,
                        instance,
                    })
                });
                urgent.push(instance);
            }
        }
        urgent.sort_by_key(|term| term.index());
        urgent.dedup();
        GeneratedGroundBatch {
            urgent,
            units: Vec::new(),
            deferred: Vec::new(),
            derivations,
            redundant: 0,
        }
    }

    /// Carries `previous`'s per-universal admission census and join counters
    /// into this freshly rebuilt session, matched by assertion term rather
    /// than by index (ADR-2149). A universal `previous` did not compile starts
    /// at zero; a universal it compiled keeps its counts. The census's
    /// population-wide totals (`unattributed`, `releases`, …) are copied over,
    /// and its `enabled` flag with them, so a rebuild neither re-resolves the
    /// probe environment nor loses the arm it was running under.
    fn carry_counters_from(&mut self, previous: &Self) {
        let mut previous_index: HashMap<TermId, usize> = HashMap::new();
        for (index, quantifier) in previous.quantifiers.iter().enumerate() {
            previous_index.entry(quantifier.assertion).or_insert(index);
        }
        let old = &previous.admission_census;
        if !old.per_universal.is_empty() {
            let mut census = AdmissionCensus {
                enabled: old.enabled,
                per_universal: Vec::with_capacity(self.quantifiers.len()),
                index_by_assertion: HashMap::new(),
                shared_assertion_universals: 0,
                unattributed: old.unattributed,
                releases: old.releases,
                releases_at_throttle: old.releases_at_throttle,
                flood_slices: old.flood_slices,
                flood_eager_kept: old.flood_eager_kept,
                flood_deep_seen: old.flood_deep_seen,
            };
            for (index, quantifier) in self.quantifiers.iter().enumerate() {
                let carried = previous_index
                    .get(&quantifier.assertion)
                    .and_then(|&old_index| old.per_universal.get(old_index))
                    .copied()
                    .unwrap_or_default();
                census.per_universal.push(carried);
                match census.index_by_assertion.entry(quantifier.assertion) {
                    std::collections::hash_map::Entry::Occupied(_) => {
                        census.shared_assertion_universals += 1;
                    }
                    std::collections::hash_map::Entry::Vacant(slot) => {
                        slot.insert(index);
                    }
                }
            }
            self.admission_census = census;
        }
        if !previous.join_stats.is_empty() {
            self.join_stats = self
                .quantifiers
                .iter()
                .map(|quantifier| {
                    previous_index
                        .get(&quantifier.assertion)
                        .and_then(|&old_index| previous.join_stats.get(old_index))
                        .copied()
                        .unwrap_or((0, 0))
                })
                .collect();
        }
    }

    /// The `AXEYUM_QPROBE` per-universal admission table, one line per
    /// compiled universal, labelled with the loop exit that printed it.
    ///
    /// Printed at EVERY loop exit rather than at the fixpoint alone (ADR-2149):
    /// ADR-2120 §7a found the table missing on 35 of 53 reference-minimal
    /// cores because every one of them left the loop on a clock or a ceiling.
    /// The `rej_nocontext_*` columns split `rej_nocontext` by the first
    /// refusal on the registration's path ([`InertReason`]); the three sum to
    /// it.
    fn qprobe_universal_census(&self, exit: &str) {
        if !qprobe_enabled() {
            return;
        }
        let mut admitted_per_universal: Vec<usize> = vec![0; self.quantifiers.len()];
        for derivation in self.ground_derivations.values() {
            if let QuantifierGroundDerivation::Instance(certificate) = derivation
                && let Some(index) = self
                    .quantifiers
                    .iter()
                    .position(|q| q.assertion == certificate.assertion)
            {
                admitted_per_universal[index] += 1;
            }
        }
        for (index, quantifier) in self.quantifiers.iter().enumerate() {
            let (emitted, starved) = self.join_stats.get(index).copied().unwrap_or((0, 0));
            let rejects = self
                .admission_census
                .per_universal
                .get(index)
                .copied()
                .unwrap_or_default();
            let inert = match (
                quantifier.active,
                quantifier.context.is_some(),
                quantifier.inert,
            ) {
                (true, _, _) => "asserted",
                (false, true, _) => "context",
                (false, false, Some(InertReason::CrossedBinder)) => "crossed-binder",
                (false, false, Some(InertReason::Negative)) => "negative",
                (false, false, Some(InertReason::Untracked) | None) => "untracked",
            };
            eprintln!(
                "QPROBE   universal[{index}] vars={} patterns={} joined={emitted} \
                 starved_joins={starved} admitted={} \
                 rej_handoff={} rej_poscap={} rej_nocontext={} \
                 rej_expired={} rej_subst={} rej_true={} \
                 rej_unreleased={} rej_flood={} rej_ceiling={} rej_check={} \
                 rej_seen={} rej_dupother={} rej_true_newterm={} \
                 census_admitted={} exit={exit} kind={inert} \
                 rej_nocontext_crossed={} rej_nocontext_negative={} \
                 rej_nocontext_untracked={}",
                quantifier.vars.len(),
                quantifier.pattern_indices.len(),
                admitted_per_universal[index],
                rejects.inactive_handed_off,
                rejects.inactive_positive_capped,
                rejects.inactive_dropped,
                rejects.expired,
                rejects.subst_failed,
                rejects.redundant_true,
                rejects.pool_unreleased,
                rejects.flood_truncated,
                rejects.ground_ceiling,
                rejects.check_failed,
                rejects.already_seen,
                rejects.duplicate_of_other_universal,
                rejects.redundant_true_term_introducing,
                rejects.admitted,
                rejects.inactive_dropped_crossed,
                rejects.inactive_dropped_negative,
                rejects.inactive_dropped_untracked,
            );
        }
    }

    #[allow(
        clippy::too_many_lines,
        reason = "one tuple-materialization loop; the added lines are the \
                  AXEYUM_QPROBE admission census's rejection arms, which have \
                  to sit exactly where the rejection happens"
    )]
    fn lazy_clause_batches(
        &mut self,
        arena: &mut TermArena,
        deadline: Option<Instant>,
    ) -> Vec<LazyClauseBatch> {
        let tuple_batches = self.match_witness_tuples(deadline);
        {
            let quantifiers = &self.quantifiers;
            let census = &mut self.admission_census;
            census.ensure(quantifiers);
        }
        let census_on = self.admission_census.enabled;
        // Deadline discipline: instance materialization below is O(tuples ×
        // body size), so consult the clock at coarse tuple granularity. An
        // expired clock truncates to the batches built so far — instances are
        // monotone hints (never a verdict by themselves), so truncation is
        // sound, and the caller's round-top deadline check exits cleanly.
        let mut tuples_since_clock_check = 0usize;
        let mut expired = deadline.is_some_and(|deadline| Instant::now() >= deadline);
        let mut batches = Vec::with_capacity(self.quantifiers.len());
        let mut pending_positive: Vec<(usize, Vec<TermId>)> = Vec::new();
        for (index, (quantifier, tuples)) in self.quantifiers.iter().zip(tuple_batches).enumerate()
        {
            let joined_count = tuples.as_ref().map_or(0, Vec::len);
            let (Some(tuples), false) = (tuples, expired) else {
                let mut batch = LazyClauseBatch::default();
                if census_on && expired {
                    // `match_witness_tuples` joined these; the clock, not a
                    // filter, is why they were never materialized.
                    batch.rejects.expired += joined_count;
                }
                batches.push(batch);
                continue;
            };
            // Registrations are matched, never asserted (see `active`). The
            // tuples were still joined, and `join_stats` recorded them, so the
            // trace shows the nested trigger firing. Slice 3: a registration
            // with a positive-replacement context hands its tuples to the
            // driver, which admits the *owner with the universal replaced* —
            // entailed — rather than the bare instance, which is not.
            if !quantifier.active {
                let mut batch = LazyClauseBatch::default();
                if quantifier.context.is_some() {
                    let joined = tuples.len();
                    let mut handed_off = 0usize;
                    for tuple in tuples {
                        if pending_positive.len() >= MAX_POSITIVE_TUPLES_PER_ROUND {
                            break;
                        }
                        pending_positive.push((index, tuple));
                        handed_off += 1;
                    }
                    if census_on {
                        batch.rejects.inactive_handed_off += handed_off;
                        batch.rejects.inactive_positive_capped += joined - handed_off;
                    }
                } else if census_on {
                    batch.rejects.inactive_dropped += tuples.len();
                    // ADR-2149: charge the drop to the first refusal on the
                    // registration's path, so a census can say how much of
                    // this bucket sits under a crossed binder (which no level
                    // of ADR-2120's lever reaches) versus a refused connective.
                    let slot = match quantifier.inert {
                        Some(InertReason::CrossedBinder) => {
                            &mut batch.rejects.inactive_dropped_crossed
                        }
                        Some(InertReason::Negative) => &mut batch.rejects.inactive_dropped_negative,
                        // A registration without a context always carries a
                        // reason; `None` here would be a construction defect
                        // and is counted with the connective class rather than
                        // silently omitted.
                        Some(InertReason::Untracked) | None => {
                            &mut batch.rejects.inactive_dropped_untracked
                        }
                    };
                    *slot += tuples.len();
                }
                batches.push(batch);
                continue;
            }
            {
                let mut batch = LazyClauseBatch::default();
                for (position, tuple) in tuples.iter().enumerate() {
                    tuples_since_clock_check += 1;
                    if tuples_since_clock_check >= 64 {
                        tuples_since_clock_check = 0;
                        if deadline.is_some_and(|deadline| Instant::now() >= deadline) {
                            expired = true;
                            if census_on {
                                batch.rejects.expired += tuples.len() - position;
                            }
                            break;
                        }
                    }
                    let replacements: HashMap<TermId, TermId> = quantifier
                        .var_terms
                        .iter()
                        .copied()
                        .zip(tuple.iter().copied())
                        .collect();
                    let mut memo = HashMap::new();
                    let Ok(instance) =
                        replace_subterms(arena, quantifier.body, &replacements, &mut memo)
                    else {
                        if census_on {
                            batch.rejects.subst_failed += 1;
                        }
                        continue;
                    };
                    batch
                        .instance_certificates
                        .entry(instance)
                        .or_insert_with(|| QuantifierInstanceCertificate {
                            assertion: quantifier.assertion,
                            bindings: tuple.clone(),
                            instance,
                        });
                    match evaluate_equality_clause_with(arena, instance, &mut |lhs, rhs| {
                        self.equality(lhs, rhs)
                    }) {
                        Some(ClauseValue::True) => {
                            batch.redundant += 1;
                            if census_on {
                                batch.rejects.redundant_true += 1;
                                if !self.all_terms_registered(arena, instance) {
                                    batch.rejects.redundant_true_term_introducing += 1;
                                }
                            }
                        }
                        Some(ClauseValue::False) => batch.urgent.push(instance),
                        Some(ClauseValue::Unit) => {
                            match self.detached_propagation(arena, quantifier, tuple, instance) {
                                Some(propagation) => batch.propagations.push(propagation),
                                None => batch.units.push(instance),
                            }
                        }
                        Some(ClauseValue::Undetermined) | None => batch.deferred.push(instance),
                    }
                }
                batch.urgent.sort_by_key(|term| term.index());
                batch.urgent.dedup();
                batch.units.sort_by_key(|term| term.index());
                batch.units.dedup();
                batch.propagations.sort_by_key(|propagation| {
                    (
                        propagation.propagated_literal.index(),
                        propagation.source_instance.index(),
                    )
                });
                batch.propagations.dedup_by_key(|propagation| {
                    (propagation.propagated_literal, propagation.source_instance)
                });
                batch.deferred.sort_by_key(|term| term.index());
                batch.deferred.dedup();
                batches.push(batch);
            }
        }
        self.pending_positive.extend(pending_positive);
        if census_on {
            for (index, batch) in batches.iter().enumerate() {
                if let Some(slot) = self.admission_census.per_universal.get_mut(index) {
                    slot.merge(&batch.rejects);
                }
            }
        }
        batches
    }

    fn detached_propagation(
        &self,
        arena: &TermArena,
        quantifier: &CompiledUniversal,
        tuple: &[TermId],
        source_instance: TermId,
    ) -> Option<QuantifierClausePropagationCertificate> {
        let mut literals = Vec::new();
        collect_clause_literals(arena, source_instance, &mut literals);
        let mut propagated_literal = None;
        let mut false_siblings = Vec::new();
        for literal in literals {
            match self.literal_value(arena, literal)? {
                LiteralValue::True => return None,
                LiteralValue::Undetermined => {
                    if propagated_literal.replace(literal).is_some() {
                        return None;
                    }
                }
                LiteralValue::False => {
                    false_siblings.push(self.false_sibling_justification(arena, literal)?);
                }
            }
        }
        let propagated_literal = propagated_literal?;
        if false_siblings.is_empty() {
            return None;
        }
        equality_literal(arena, propagated_literal)?;
        let mut derived_reason_terms: Vec<TermId> = false_siblings
            .iter()
            .flat_map(|sibling| sibling.reasons.iter().copied())
            .filter(|reason| !self.source_ground.contains(reason))
            .collect();
        derived_reason_terms.sort_by_key(|term| term.index());
        derived_reason_terms.dedup();
        let derived_reasons = derived_reason_terms
            .into_iter()
            .map(|reason| self.ground_derivations.get(&reason).cloned())
            .collect::<Option<Vec<_>>>()?;
        Some(QuantifierClausePropagationCertificate {
            assertion: quantifier.assertion,
            bindings: tuple.to_vec(),
            source_instance,
            propagated_literal,
            false_siblings,
            derived_reasons,
        })
    }

    fn literal_value(&self, arena: &TermArena, literal: TermId) -> Option<LiteralValue> {
        if let TermNode::BoolConst(value) = arena.node(literal) {
            return Some(if *value {
                LiteralValue::True
            } else {
                LiteralValue::False
            });
        }
        let (positive, lhs, rhs) = equality_literal(arena, literal)?;
        let value = self.equality(lhs, rhs);
        Some(if positive { value } else { value.negate() })
    }

    fn false_sibling_justification(
        &self,
        arena: &TermArena,
        literal: TermId,
    ) -> Option<QuantifierFalseSiblingJustification> {
        if matches!(arena.node(literal), TermNode::BoolConst(false)) {
            return Some(QuantifierFalseSiblingJustification {
                literal,
                reasons: Vec::new(),
            });
        }
        let (positive, lhs, rhs) = equality_literal(arena, literal)?;
        let reasons = if positive {
            self.disequality_reasons(lhs, rhs)?
        } else {
            self.equality_reasons(lhs, rhs)?
        };
        Some(QuantifierFalseSiblingJustification { literal, reasons })
    }

    fn equality_reasons(&self, lhs: TermId, rhs: TermId) -> Option<Vec<TermId>> {
        let (&lhs, &rhs) = (
            self.bridge.term_to_node.get(&lhs)?,
            self.bridge.term_to_node.get(&rhs)?,
        );
        if !self.bridge.egraph.equal(lhs, rhs) {
            return None;
        }
        self.explanation_terms(lhs, rhs)
    }

    fn disequality_reasons(&self, lhs: TermId, rhs: TermId) -> Option<Vec<TermId>> {
        let (&lhs, &rhs) = (
            self.bridge.term_to_node.get(&lhs)?,
            self.bridge.term_to_node.get(&rhs)?,
        );
        let pair = ordered_node_pair(self.bridge.egraph.root(lhs), self.bridge.egraph.root(rhs));
        for &(reason, disequal_lhs, disequal_rhs) in &self.disequality_nodes {
            if !self.reason_has_provenance(reason)
                || ordered_node_pair(
                    self.bridge.egraph.root(disequal_lhs),
                    self.bridge.egraph.root(disequal_rhs),
                ) != pair
            {
                continue;
            }
            for (left, right) in [(disequal_lhs, disequal_rhs), (disequal_rhs, disequal_lhs)] {
                let (Some(mut lhs_reasons), Some(rhs_reasons)) = (
                    self.explanation_terms(lhs, left),
                    self.explanation_terms(rhs, right),
                ) else {
                    continue;
                };
                lhs_reasons.extend(rhs_reasons);
                lhs_reasons.push(reason);
                lhs_reasons.sort_by_key(|term| term.index());
                lhs_reasons.dedup();
                return Some(lhs_reasons);
            }
        }
        None
    }

    fn explanation_terms(&self, lhs: ENodeId, rhs: ENodeId) -> Option<Vec<TermId>> {
        if !self.bridge.egraph.equal(lhs, rhs) {
            return None;
        }
        let mut terms = Vec::new();
        for reason in self.bridge.egraph.explain(lhs, rhs) {
            let &term = self.equality_reason_terms.get(&reason)?;
            if !self.reason_has_provenance(term) {
                return None;
            }
            terms.push(term);
        }
        terms.sort_by_key(|term| term.index());
        terms.dedup();
        Some(terms)
    }

    fn reason_has_provenance(&self, term: TermId) -> bool {
        self.source_ground.contains(&term) || self.ground_derivations.contains_key(&term)
    }

    fn match_witness_tuples(&mut self, deadline: Option<Instant>) -> Vec<Option<Vec<Vec<TermId>>>> {
        // Deadline discipline: pattern execution and substitution joining are
        // the dominant per-round costs (measured: one deadline-blind matching
        // round overran a 500 ms budget by more than a minute), so the clock
        // is consulted between the two batched match phases, per quantifier in
        // the join loop, and — via `witness_tuples_with_overrides` — between
        // bounded merge-attempt blocks. The batched `ematch_many_*` calls are
        // kept intact deliberately: a per-pattern split measurably perturbed
        // the loop's admission schedule and cost a scored refutation, so the
        // batch itself stays a single unit and the growth-forecast round gate
        // bounds it. An expired clock skips the candidate phase and the
        // remaining joins; the truncation only defers instances, which are
        // monotone hints, never a verdict by themselves.
        let expired = |deadline: Option<Instant>| -> bool {
            deadline.is_some_and(|deadline| Instant::now() >= deadline)
        };
        if !self.dirty_patterns.is_empty() {
            let seg = Instant::now();
            let dirty: Vec<usize> = self.dirty_patterns.iter().copied().collect();
            let patterns: Vec<Pattern> = dirty
                .iter()
                .map(|&index| self.patterns[index].clone())
                .collect();
            let matches = self
                .bridge
                .egraph
                .ematch_many_indexed(&patterns, &mut self.match_index);
            for (index, matches) in dirty.iter().copied().zip(matches) {
                self.pattern_matches[index] = matches;
            }
            self.pattern_executions += dirty.len();
            for index in &dirty {
                self.candidate_patterns.remove(index);
            }
            self.dirty_patterns.clear();
            crate::auto::qtrace("match-seg", seg, &format!("dirty n={}", dirty.len()));
        }
        if !self.candidate_patterns.is_empty() && !expired(deadline) {
            let seg = Instant::now();
            let pending = std::mem::take(&mut self.candidate_patterns);
            let dirty: Vec<usize> = pending.keys().copied().collect();
            let patterns: Vec<Pattern> = dirty
                .iter()
                .map(|&index| self.patterns[index].clone())
                .collect();
            let candidates: Vec<Vec<ENodeId>> = pending
                .into_values()
                .map(|candidates| candidates.into_iter().collect())
                .collect();
            let matches = self.bridge.egraph.ematch_many_candidates_indexed(
                &patterns,
                &candidates,
                &mut self.match_index,
            );
            for (index, matches) in dirty.iter().copied().zip(matches) {
                self.pattern_matches[index].extend(matches);
                self.pattern_matches[index].sort_unstable();
                self.pattern_matches[index].dedup();
            }
            self.pattern_executions += dirty.len();
            self.candidate_applications_scanned += candidates.iter().map(Vec::len).sum::<usize>();
            crate::auto::qtrace("match-seg", seg, &format!("candidates n={}", dirty.len()));
        }
        self.match_rounds += 1;
        let join_seg = Instant::now();
        let mut remaining = ground_budget().join_ceiling;
        let mut batches = Vec::with_capacity(self.quantifiers.len());
        if self.join_stats.is_empty() {
            self.join_stats = vec![(0usize, 0usize); self.quantifiers.len()];
        }
        for (index, quantifier) in self.quantifiers.iter().enumerate() {
            if expired(deadline) {
                batches.push(None);
                continue;
            }
            let before = remaining;
            let joined = self.witness_tuples_with_overrides(
                quantifier,
                &self.pattern_matches,
                None,
                remaining,
                deadline,
            );
            let tuples = joined.map(|(tuples, consumed)| {
                remaining = remaining.saturating_sub(consumed);
                tuples
            });
            let matchable = !quantifier.pattern_indices.is_empty()
                && quantifier.pattern_indices.iter().all(|&pattern| {
                    self.pattern_matches
                        .get(pattern)
                        .is_some_and(|matches| !matches.is_empty())
                });
            if let Some(stats) = self.join_stats.get_mut(index) {
                match &tuples {
                    Some(emitted) => stats.0 += emitted.len(),
                    // Every pattern has matches yet the join produced nothing:
                    // the shared per-round budget (or a merge conflict wipe)
                    // starved this universal. `before` disambiguates the
                    // fully-starved case.
                    None if matchable || before == 0 => stats.1 += 1,
                    None => {}
                }
            }
            batches.push(tuples);
        }
        crate::auto::qtrace("match-seg", join_seg, "join done");
        batches
    }

    #[cfg(test)]
    fn witness_tuples(
        &self,
        quantifier: &CompiledUniversal,
        pattern_matches: &[Vec<Vec<Option<ENodeId>>>],
    ) -> Option<Vec<Vec<TermId>>> {
        self.witness_tuples_with_overrides(
            quantifier,
            pattern_matches,
            None,
            ground_budget().join_ceiling,
            None,
        )
        .map(|(tuples, _)| tuples)
    }

    /// Joins each trigger **alternative** and unions the resulting tuples.
    ///
    /// Auto-selected triggers give exactly one alternative, in which case this
    /// is the historical single join with the historical budget. A user
    /// `:pattern` annotation may give several; they are disjunctive (any one
    /// firing is enough), so the tuple sets are unioned, while the terms
    /// *within* one alternative stay conjunctive. The shared `join_budget` is
    /// threaded across alternatives rather than reset per alternative, so N
    /// alternatives cannot buy N times the work.
    fn witness_tuples_with_overrides(
        &self,
        quantifier: &CompiledUniversal,
        pattern_matches: &[Vec<Substitution>],
        overrides: Option<&BTreeMap<usize, Vec<Substitution>>>,
        join_budget: usize,
        deadline: Option<Instant>,
    ) -> Option<(Vec<Vec<TermId>>, usize)> {
        if quantifier.pattern_groups.len() <= 1 {
            return self.witness_tuples_for_group(
                quantifier,
                quantifier.pattern_indices.as_slice(),
                pattern_matches,
                overrides,
                join_budget,
                deadline,
            );
        }
        let mut all: Vec<Vec<TermId>> = Vec::new();
        let mut remaining = join_budget;
        let mut any = false;
        for group in &quantifier.pattern_groups {
            let Some((tuples, consumed)) = self.witness_tuples_for_group(
                quantifier,
                group.as_slice(),
                pattern_matches,
                overrides,
                remaining,
                deadline,
            ) else {
                continue;
            };
            any = true;
            remaining = remaining.saturating_sub(consumed);
            all.extend(tuples);
        }
        if !any {
            return None;
        }
        all.sort_by(|left, right| {
            left.iter()
                .map(|term| term.index())
                .cmp(right.iter().map(|term| term.index()))
        });
        all.dedup();
        Some((all, join_budget - remaining))
    }

    /// One alternative's conjunctive join: merge the substitutions of every
    /// pattern in `group` and keep the tuples that bind all variables.
    fn witness_tuples_for_group(
        &self,
        quantifier: &CompiledUniversal,
        group: &[usize],
        pattern_matches: &[Vec<Substitution>],
        overrides: Option<&BTreeMap<usize, Vec<Substitution>>>,
        join_budget: usize,
        deadline: Option<Instant>,
    ) -> Option<(Vec<Vec<TermId>>, usize)> {
        if join_budget == 0 || quantifier.vars.is_empty() || group.is_empty() {
            return None;
        }
        let nvars = quantifier.vars.len();
        let mut joined: Vec<Vec<Option<ENodeId>>> = vec![vec![None; nvars]];
        let mut remaining = join_budget;
        // The `join_budget` counts only *successful* merges, so a sparse join
        // can scan |joined| × |matches| pairs without consuming it. Count
        // attempts and consult the wall clock at a coarse block size so this
        // loop cannot silently overrun the shared query deadline.
        let mut attempts_since_clock_check = 0usize;
        for &pattern_index in group {
            let matches = overrides
                .and_then(|matches| matches.get(&pattern_index))
                .or_else(|| pattern_matches.get(pattern_index))?;
            let mut next = Vec::new();
            for partial in &joined {
                for matched in matches {
                    attempts_since_clock_check += 1;
                    if attempts_since_clock_check >= 8192 {
                        attempts_since_clock_check = 0;
                        if deadline.is_some_and(|deadline| Instant::now() >= deadline) {
                            return None;
                        }
                    }
                    if let Some(merged) =
                        merge_substitutions_modulo(&self.bridge.egraph, partial, matched)
                    {
                        let updated = remaining.checked_sub(1)?;
                        remaining = updated;
                        next.push(merged);
                    }
                }
            }
            joined = next;
            if joined.is_empty() {
                return None;
            }
        }

        let mut tuples = Vec::new();
        for substitution in joined {
            let mut tuple = Vec::with_capacity(nvars);
            let complete = (0..nvars).all(|index| {
                if let Some(term) = substitution
                    .get(index)
                    .copied()
                    .flatten()
                    .and_then(|class| self.bridge.witness(class))
                {
                    tuple.push(term);
                    true
                } else {
                    false
                }
            });
            if complete {
                tuples.push(tuple);
            }
        }
        tuples.sort_by(|left, right| {
            left.iter()
                .map(|term| term.index())
                .cmp(right.iter().map(|term| term.index()))
        });
        tuples.dedup();
        Some((tuples, join_budget - remaining))
    }

    /// Per-sort seed lists for term invention: the prepared constant seeds
    /// (Skolem-first) extended with ground application terms the e-graph
    /// already holds (admitted-instance subterms and earlier inventions), in
    /// deterministic term order, capped per sort.
    fn build_invention_seed_lists(
        &self,
        arena: &TermArena,
        state: &mut TermInventionState,
        needed: &HashSet<Sort>,
    ) -> HashMap<Sort, Vec<TermId>> {
        let mut known_terms: Vec<TermId> = self.bridge.term_to_node.keys().copied().collect();
        known_terms.sort_by_key(|term| term.index());
        let mut seed_lists: HashMap<Sort, Vec<TermId>> = HashMap::new();
        for sort in needed {
            let mut seeds = state.constant_seeds.get(sort).cloned().unwrap_or_default();
            for &term in &known_terms {
                if seeds.len() >= MAX_INVENTION_SEEDS_PER_SORT {
                    break;
                }
                if matches!(
                    arena.node(term),
                    TermNode::App {
                        op: Op::Apply(_),
                        ..
                    }
                ) && arena.sort_of(term) == *sort
                    && !seeds.contains(&term)
                    && state.is_binder_free(arena, term)
                {
                    seeds.push(term);
                }
            }
            seeds.truncate(MAX_INVENTION_SEEDS_PER_SORT);
            seed_lists.insert(*sort, seeds);
        }
        seed_lists
    }

    /// Direct staged instances for universals the matching/join schedules have
    /// starved completely (no admitted instance at this fixpoint): enumerates
    /// binder tuples over the invention seed lists by digit sum, builds each
    /// instance, and admits it through the standard
    /// [`QuantifierInstanceCertificate`] gate — the same checked, entailed
    /// instances matching would have produced had the joins reached them.
    /// Returns the admitted instance terms.
    #[allow(clippy::too_many_arguments)]
    #[allow(
        clippy::too_many_lines,
        reason = "one staged enumeration with its eligibility gate"
    )]
    #[allow(clippy::too_many_arguments)]
    fn invent_starved_universal_instances(
        &mut self,
        arena: &mut TermArena,
        assertions: &[TermId],
        state: &mut TermInventionState,
        seen: &mut HashSet<TermId>,
        ground: &mut Vec<TermId>,
        retained: &mut HashMap<TermId, QuantifierGroundDerivation>,
        generations: &mut TermGenerations,
    ) -> Vec<TermId> {
        if state.direct_total >= MAX_DIRECT_INSTANCES_TOTAL {
            return Vec::new();
        }
        // Universals whose retained instances exceed what this route fed them
        // are being served by the ordinary matching schedules; only starved
        // ones (matching has produced nothing of their own) get direct tuples.
        let mut retained_counts = vec![0usize; self.quantifiers.len()];
        for derivation in retained.values() {
            if let QuantifierGroundDerivation::Instance(certificate) = derivation
                && let Some(index) = self
                    .quantifiers
                    .iter()
                    .position(|q| q.assertion == certificate.assertion)
            {
                retained_counts[index] += 1;
            }
        }
        let served: Vec<bool> = self
            .quantifiers
            .iter()
            .enumerate()
            .map(|(index, quantifier)| {
                // Registrations never receive direct instances either: an
                // instance of one is not a consequence of the assertions.
                if !quantifier.active {
                    return true;
                }
                let direct = state
                    .direct_per_universal
                    .get(&quantifier.assertion)
                    .copied()
                    .unwrap_or(0);
                retained_counts[index] > direct
            })
            .collect();
        let mut needed: HashSet<Sort> = HashSet::new();
        for (index, quantifier) in self.quantifiers.iter().enumerate() {
            if served[index] || quantifier.vars.is_empty() {
                continue;
            }
            for &var in &quantifier.var_terms {
                needed.insert(arena.sort_of(var));
            }
        }
        if needed.is_empty() {
            return Vec::new();
        }
        let seed_lists = self.build_invention_seed_lists(arena, state, &needed);
        let universals: Vec<(TermId, Vec<TermId>, TermId)> = self
            .quantifiers
            .iter()
            .enumerate()
            .filter(|(index, quantifier)| !served[*index] && !quantifier.vars.is_empty())
            .map(|(_, quantifier)| {
                (
                    quantifier.assertion,
                    quantifier.var_terms.clone(),
                    quantifier.body,
                )
            })
            .collect();

        let mut order: Vec<TermId> = Vec::new();
        let mut candidates: HashMap<TermId, QuantifierGroundDerivation> = HashMap::new();
        for (assertion, var_terms, body) in universals {
            if state.direct_total >= MAX_DIRECT_INSTANCES_TOTAL {
                break;
            }
            let lists: Vec<Vec<TermId>> = var_terms
                .iter()
                .map(|&var| {
                    seed_lists
                        .get(&arena.sort_of(var))
                        .cloned()
                        .unwrap_or_default()
                })
                .collect();
            if lists.iter().any(Vec::is_empty) {
                continue;
            }
            let lens: Vec<usize> = lists.iter().map(Vec::len).collect();
            let max_sum: usize = lens.iter().map(|&len| len - 1).sum();
            let mut visits = 0usize;
            let mut created = 0usize;
            'stages: for stage in 0..=max_sum {
                let mut done = false;
                for_each_tuple_with_sum(&lens, stage, &mut Vec::new(), &mut |digits| {
                    visits += 1;
                    let bindings: Vec<TermId> = digits
                        .iter()
                        .enumerate()
                        .map(|(slot, &digit)| lists[slot][digit])
                        .collect();
                    let replacements: HashMap<TermId, TermId> = var_terms
                        .iter()
                        .copied()
                        .zip(bindings.iter().copied())
                        .collect();
                    let mut memo = HashMap::new();
                    if let Ok(instance) = replace_subterms(arena, body, &replacements, &mut memo)
                        && !seen.contains(&instance)
                        && !candidates.contains_key(&instance)
                    {
                        candidates.insert(
                            instance,
                            QuantifierGroundDerivation::Instance(QuantifierInstanceCertificate {
                                assertion,
                                bindings,
                                instance,
                            }),
                        );
                        order.push(instance);
                        created += 1;
                        state.direct_total += 1;
                        *state.direct_per_universal.entry(assertion).or_default() += 1;
                    }
                    let stop = visits >= MAX_DIRECT_TUPLE_VISITS_PER_UNIVERSAL_STEP
                        || created >= MAX_DIRECT_INSTANCES_PER_UNIVERSAL_STEP
                        || state.direct_total >= MAX_DIRECT_INSTANCES_TOTAL;
                    done = stop;
                    !stop
                });
                if done {
                    break 'stages;
                }
            }
        }
        let mut census = std::mem::take(&mut self.admission_census);
        let added = admit_generated_ground(
            arena,
            assertions,
            &order,
            seen,
            ground,
            retained,
            &candidates,
            generations,
            &mut census,
        );
        self.admission_census = census;
        added
    }

    /// One bounded **Skolem-application priming** pass, run once before the
    /// instantiation loop's first round (see
    /// [`SKOLEM_PRIME_SHIPPED`] for why it is placed there, why the shipped
    /// budget is `0`, and what the A/B measured).
    ///
    /// Eligible universals are the active ones whose body applies a Skolem
    /// function to their own bound variables — the applications that cannot
    /// exist as ground terms until the universal is instantiated. Each gets up
    /// to [`SKOLEM_PRIME_INSTANCES_PER_UNIVERSAL`] instances over the invention
    /// seed lists, staged by digit sum so the all-Skolem-first tuple comes
    /// first, and every instance passes the unchanged certificate gate.
    ///
    /// Returns `(eligible universals, admitted instances)`.
    #[allow(clippy::too_many_arguments)]
    #[allow(
        clippy::too_many_lines,
        reason = "one staged enumeration with its eligibility gate"
    )]
    fn prime_skolem_application_instances(
        &mut self,
        arena: &mut TermArena,
        assertions: &[TermId],
        state: &mut TermInventionState,
        seen: &mut HashSet<TermId>,
        ground: &mut Vec<TermId>,
        retained: &mut HashMap<TermId, QuantifierGroundDerivation>,
        generations: &mut TermGenerations,
    ) -> (usize, Vec<TermId>) {
        let budget = skolem_prime_budget();
        if budget == 0 {
            return (0, Vec::new());
        }
        if !state.prepared {
            state.prepare(arena, assertions, &self.pattern_triggers);
        }
        // Registrations (`active == false`) are excluded for the same reason
        // the direct route excludes them: `A ∨ (∀y. B(y))` does not entail
        // `B(t)`, so an instance of one is not a consequence of the assertions.
        let eligible: Vec<(TermId, Vec<TermId>, TermId)> = self
            .quantifiers
            .iter()
            .filter(|quantifier| quantifier.active && !quantifier.vars.is_empty())
            .map(|quantifier| {
                (
                    quantifier.assertion,
                    quantifier.var_terms.clone(),
                    quantifier.body,
                )
            })
            .filter(|(_, var_terms, body)| {
                body_applies_skolem_function_to_own_vars(arena, *body, var_terms)
            })
            .collect();
        if eligible.is_empty() {
            return (0, Vec::new());
        }
        let mut needed: HashSet<Sort> = HashSet::new();
        for (_, var_terms, _) in &eligible {
            for &var in var_terms {
                needed.insert(arena.sort_of(var));
            }
        }
        let seed_lists = self.build_invention_seed_lists(arena, state, &needed);

        let mut order: Vec<TermId> = Vec::new();
        let mut candidates: HashMap<TermId, QuantifierGroundDerivation> = HashMap::new();
        let mut total = 0usize;
        for (assertion, var_terms, body) in &eligible {
            if total >= budget {
                break;
            }
            let lists: Vec<Vec<TermId>> = var_terms
                .iter()
                .map(|&var| {
                    seed_lists
                        .get(&arena.sort_of(var))
                        .cloned()
                        .unwrap_or_default()
                })
                .collect();
            if lists.iter().any(Vec::is_empty) {
                continue;
            }
            let lens: Vec<usize> = lists.iter().map(Vec::len).collect();
            let max_sum: usize = lens.iter().map(|&len| len - 1).sum();
            let mut visits = 0usize;
            let mut created = 0usize;
            'stages: for stage in 0..=max_sum {
                let mut done = false;
                for_each_tuple_with_sum(&lens, stage, &mut Vec::new(), &mut |digits| {
                    visits += 1;
                    let bindings: Vec<TermId> = digits
                        .iter()
                        .enumerate()
                        .map(|(slot, &digit)| lists[slot][digit])
                        .collect();
                    let replacements: HashMap<TermId, TermId> = var_terms
                        .iter()
                        .copied()
                        .zip(bindings.iter().copied())
                        .collect();
                    let mut memo = HashMap::new();
                    if let Ok(instance) = replace_subterms(arena, *body, &replacements, &mut memo)
                        && !seen.contains(&instance)
                        && !candidates.contains_key(&instance)
                    {
                        candidates.insert(
                            instance,
                            QuantifierGroundDerivation::Instance(QuantifierInstanceCertificate {
                                assertion: *assertion,
                                bindings,
                                instance,
                            }),
                        );
                        order.push(instance);
                        created += 1;
                        total += 1;
                    }
                    let stop = visits >= SKOLEM_PRIME_TUPLE_VISITS_PER_UNIVERSAL
                        || created >= SKOLEM_PRIME_INSTANCES_PER_UNIVERSAL
                        || total >= budget;
                    done = stop;
                    !stop
                });
                if done {
                    break 'stages;
                }
            }
        }
        // The priming pass gets its OWN census, discarded. `AdmissionCensus`
        // attributes the per-round rejections of the instantiation LOOP, and
        // its "zero unexplained" result is a statement about that population;
        // folding a one-shot pre-loop pass into the same counters would
        // silently change what the census is a census OF. Priming is inert at
        // `SKOLEM_PRIME_SHIPPED = 0` in any case.
        let mut priming_census = AdmissionCensus::default();
        let admitted = admit_generated_ground(
            arena,
            assertions,
            &order,
            seen,
            ground,
            retained,
            &candidates,
            generations,
            &mut priming_census,
        );
        (eligible.len(), admitted)
    }

    /// Adds one invented ground term to the matcher's e-graph (nodes only —
    /// no assertion, no merge) and registers its new applications as match
    /// candidates for the affected patterns. Returns `false` when the term is
    /// already known to the e-graph.
    fn seed_invented_term(&mut self, arena: &TermArena, term: TermId) -> bool {
        if self.bridge.term_to_node.contains_key(&term) {
            return false;
        }
        let node_start = self.bridge.egraph.len();
        self.bridge.add_term(arena, term);
        for application in self.bridge.egraph.application_nodes_since(node_start) {
            if let Some(patterns) = self
                .patterns_by_root
                .get(&self.bridge.egraph.decl(application))
            {
                for &pattern in patterns {
                    self.candidate_patterns
                        .entry(pattern)
                        .or_default()
                        .insert(application);
                }
            }
        }
        true
    }

    /// One term-invention step for the starved fixpoint (see the
    /// `MAX_INVENTED_TERMS_*` constants): substitutes per-sort seed terms into
    /// each usable compiled trigger, staged by digit-sum over the seed
    /// indices, and seeds every NEW ground trigger instance into the matcher's
    /// e-graph so the next matching round can produce certified universal
    /// instances over it. Returns the number of freshly seeded terms; `0`
    /// means the route is exhausted and the caller should stop.
    fn invent_starved_trigger_terms(
        &mut self,
        arena: &mut TermArena,
        assertions: &[TermId],
        state: &mut TermInventionState,
    ) -> usize {
        if !state.prepared {
            state.prepare(arena, assertions, &self.pattern_triggers);
        }
        if state.invented_total >= MAX_INVENTED_TERMS_TOTAL {
            return 0;
        }
        // Sorts any usable pattern actually binds; nothing else needs seeds.
        let mut needed: HashSet<Sort> = HashSet::new();
        for (index, usable) in state.pattern_usable.iter().enumerate() {
            if !usable {
                continue;
            }
            if let Some(trigger) = &self.pattern_triggers[index] {
                for &var in &trigger.var_terms {
                    needed.insert(arena.sort_of(var));
                }
            }
        }
        if needed.is_empty() {
            return 0;
        }
        let seed_lists = self.build_invention_seed_lists(arena, state, &needed);

        let mut invented_this_step = 0usize;
        for pattern_index in 0..self.patterns.len() {
            if invented_this_step >= MAX_INVENTED_TERMS_PER_STEP
                || state.invented_total >= MAX_INVENTED_TERMS_TOTAL
            {
                break;
            }
            if !state
                .pattern_usable
                .get(pattern_index)
                .copied()
                .unwrap_or(false)
            {
                continue;
            }
            let Some(trigger) = self.pattern_triggers[pattern_index].clone() else {
                continue;
            };
            if trigger.var_terms.is_empty() {
                continue;
            }
            let lists: Vec<Vec<TermId>> = trigger
                .var_terms
                .iter()
                .map(|&var| {
                    seed_lists
                        .get(&arena.sort_of(var))
                        .cloned()
                        .unwrap_or_default()
                })
                .collect();
            if lists.iter().any(Vec::is_empty) {
                continue;
            }
            let lens: Vec<usize> = lists.iter().map(Vec::len).collect();
            let max_sum: usize = lens.iter().map(|&len| len - 1).sum();
            let mut visits = 0usize;
            let mut created = 0usize;
            'stages: for stage in 0..=max_sum {
                let mut done = false;
                for_each_tuple_with_sum(&lens, stage, &mut Vec::new(), &mut |digits| {
                    visits += 1;
                    let replacements: HashMap<TermId, TermId> = trigger
                        .var_terms
                        .iter()
                        .copied()
                        .enumerate()
                        .map(|(slot, var)| (var, lists[slot][digits[slot]]))
                        .collect();
                    let mut memo = HashMap::new();
                    if let Ok(instance) =
                        replace_subterms(arena, trigger.trigger, &replacements, &mut memo)
                        && self.seed_invented_term(arena, instance)
                    {
                        created += 1;
                        invented_this_step += 1;
                        state.invented_total += 1;
                    }
                    let stop = visits >= MAX_INVENTION_TUPLE_VISITS_PER_PATTERN_STEP
                        || created >= MAX_INVENTED_TERMS_PER_PATTERN_STEP
                        || invented_this_step >= MAX_INVENTED_TERMS_PER_STEP
                        || state.invented_total >= MAX_INVENTED_TERMS_TOTAL;
                    done = stop;
                    !stop
                });
                if done {
                    break 'stages;
                }
            }
        }
        invented_this_step
    }

    /// Whether every subterm of `term` is already registered in the matching
    /// e-graph. `AXEYUM_QPROBE` census only — it decides whether an entailed
    /// instance the loop declined would ALSO have introduced a term.
    fn all_terms_registered(&self, arena: &TermArena, term: TermId) -> bool {
        let mut stack = vec![term];
        let mut visited = HashSet::new();
        while let Some(term) = stack.pop() {
            if !visited.insert(term) {
                continue;
            }
            if !self.bridge.term_to_node.contains_key(&term) {
                return false;
            }
            if let TermNode::App { args, .. } = arena.node(term) {
                stack.extend(args.iter().copied());
            }
        }
        true
    }

    /// Conservative equality lookup over terms already registered from the
    /// active ground context. Missing body terms remain undetermined instead of
    /// mutating retained matching state before their source instance is asserted.
    fn equality(&self, lhs: TermId, rhs: TermId) -> LiteralValue {
        if lhs == rhs {
            return LiteralValue::True;
        }
        let (Some(&lhs), Some(&rhs)) = (
            self.bridge.term_to_node.get(&lhs),
            self.bridge.term_to_node.get(&rhs),
        ) else {
            return LiteralValue::Undetermined;
        };
        if self.bridge.egraph.equal(lhs, rhs) {
            return LiteralValue::True;
        }
        let pair = ordered_node_pair(self.bridge.egraph.root(lhs), self.bridge.egraph.root(rhs));
        if self.disequalities.contains(&pair) {
            LiteralValue::False
        } else {
            LiteralValue::Undetermined
        }
    }
}

#[cfg(test)]
fn lazy_clause_instances(
    arena: &mut TermArena,
    ground: &[TermId],
    forall_term: TermId,
) -> LazyClauseBatch {
    let Some(matches) = witness_matches_via_egraph(arena, ground, forall_term) else {
        return LazyClauseBatch::default();
    };
    let WitnessMatches {
        vars,
        body,
        tuples,
        bridge,
    } = matches;
    let var_terms: Vec<TermId> = vars.iter().map(|&v| arena.var(v)).collect();
    let mut facts = GroundEqualityContext::from_matching_bridge(arena, ground, bridge);
    let mut batch = LazyClauseBatch::default();
    for tuple in &tuples {
        let replacements: HashMap<TermId, TermId> = var_terms
            .iter()
            .copied()
            .zip(tuple.iter().copied())
            .collect();
        let mut memo = HashMap::new();
        let Ok(instance) = replace_subterms(arena, body, &replacements, &mut memo) else {
            continue;
        };
        match evaluate_equality_clause(arena, instance, &mut facts) {
            Some(ClauseValue::True) => batch.redundant += 1,
            Some(ClauseValue::False | ClauseValue::Unit) => batch.urgent.push(instance),
            Some(ClauseValue::Undetermined) | None => batch.deferred.push(instance),
        }
    }
    batch.urgent.sort_by_key(|t| t.index());
    batch.urgent.dedup();
    batch.deferred.sort_by_key(|t| t.index());
    batch.deferred.dedup();
    batch
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ClauseValue {
    True,
    False,
    Unit,
    Undetermined,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LiteralValue {
    True,
    False,
    Undetermined,
}

impl LiteralValue {
    fn negate(self) -> Self {
        match self {
            Self::True => Self::False,
            Self::False => Self::True,
            Self::Undetermined => Self::Undetermined,
        }
    }
}

/// Equality/disequality unit facts used to justify clause classification.
///
/// This deliberately ignores non-unit Boolean structure. Missing information is
/// `Undetermined`, so classification can lose pruning but cannot invent truth.
struct GroundEqualityContext {
    bridge: InstBridge,
    disequalities: HashSet<(ENodeId, ENodeId)>,
}

impl GroundEqualityContext {
    fn new(arena: &TermArena, ground: &[TermId]) -> Self {
        let mut bridge = InstBridge::new();
        for &term in ground {
            bridge.add_term(arena, term);
        }
        Self::from_bridge(arena, ground, bridge)
    }

    fn from_bridge(arena: &TermArena, ground: &[TermId], mut bridge: InstBridge) -> Self {
        for &term in ground {
            if let Some((true, lhs, rhs)) = equality_literal(arena, term) {
                let lhs = bridge.add_term(arena, lhs);
                let rhs = bridge.add_term(arena, rhs);
                bridge
                    .egraph
                    .merge(lhs, rhs, u32::try_from(term.index()).unwrap_or(u32::MAX));
            }
        }
        Self::from_matching_bridge(arena, ground, bridge)
    }

    /// Reuses the bridge built by `witness_matches_via_egraph`, which has already
    /// merged every positive top-level equality for congruence-aware matching.
    fn from_matching_bridge(arena: &TermArena, ground: &[TermId], mut bridge: InstBridge) -> Self {
        let mut disequalities = HashSet::new();
        for &term in ground {
            if let Some((false, lhs, rhs)) = equality_literal(arena, term) {
                let lhs = bridge.add_term(arena, lhs);
                let rhs = bridge.add_term(arena, rhs);
                let lhs = bridge.egraph.root(lhs);
                let rhs = bridge.egraph.root(rhs);
                disequalities.insert(ordered_node_pair(lhs, rhs));
            }
        }
        Self {
            bridge,
            disequalities,
        }
    }

    fn equality(&mut self, arena: &TermArena, lhs: TermId, rhs: TermId) -> LiteralValue {
        let lhs = self.bridge.add_term(arena, lhs);
        let rhs = self.bridge.add_term(arena, rhs);
        if self.bridge.egraph.equal(lhs, rhs) {
            return LiteralValue::True;
        }
        let lhs_root = self.bridge.egraph.root(lhs);
        let rhs_root = self.bridge.egraph.root(rhs);
        if self
            .disequalities
            .contains(&ordered_node_pair(lhs_root, rhs_root))
        {
            LiteralValue::False
        } else {
            LiteralValue::Undetermined
        }
    }
}

fn ordered_node_pair(a: ENodeId, b: ENodeId) -> (ENodeId, ENodeId) {
    if a <= b { (a, b) } else { (b, a) }
}

fn equality_literal(arena: &TermArena, term: TermId) -> Option<(bool, TermId, TermId)> {
    match arena.node(term) {
        TermNode::App { op: Op::Eq, args } if args.len() == 2 => Some((true, args[0], args[1])),
        TermNode::App {
            op: Op::BoolNot,
            args,
        } if args.len() == 1 => match arena.node(args[0]) {
            TermNode::App { op: Op::Eq, args } if args.len() == 2 => {
                Some((false, args[0], args[1]))
            }
            _ => None,
        },
        _ => None,
    }
}

/// Ground Boolean units, closed under the matcher's congruence: the evidence
/// [`RelevanceCriterion::BooleanUnits`] adds over the shipped criterion.
///
/// Built from the ground set, not from the instance pool, so nothing an
/// instance asserts about itself can enter it circularly — the same hazard the
/// census's `clause_true_self_merged` split exposed for equalities.
struct BooleanUnitValuation {
    /// Congruence-class root of a Boolean application, to the value the ground
    /// set asserts for it.
    by_root: HashMap<ENodeId, bool>,
}

impl BooleanUnitValuation {
    /// Empty under [`RelevanceCriterion::EqualityOnly`], so a caller can build
    /// one unconditionally and the criterion decides whether it says anything.
    fn new(
        criterion: RelevanceCriterion,
        arena: &TermArena,
        matcher: &IncrementalEmatchSession,
        ground: &[TermId],
    ) -> Self {
        let mut by_root = HashMap::new();
        if criterion == RelevanceCriterion::BooleanUnits {
            for &term in ground {
                let (atom, value) = match arena.node(term) {
                    TermNode::App {
                        op: Op::BoolNot,
                        args,
                    } if args.len() == 1 => (args[0], false),
                    _ => (term, true),
                };
                if !is_opaque_boolean_atom(arena, atom) {
                    continue;
                }
                if let Some(root) = class_root(matcher, atom) {
                    // A ground set asserting both polarities is already unsat and
                    // the ground check will say so; keeping the first reading
                    // makes this deterministic rather than order-dependent.
                    by_root.entry(root).or_insert(value);
                }
            }
        }
        Self { by_root }
    }

    fn value(&self, matcher: &IncrementalEmatchSession, literal: TermId) -> LiteralValue {
        match class_root(matcher, literal).and_then(|root| self.by_root.get(&root)) {
            Some(true) => LiteralValue::True,
            Some(false) => LiteralValue::False,
            None => LiteralValue::Undetermined,
        }
    }
}

/// The congruence-class root of `term` in the matcher's e-graph, or `None` when
/// the matcher has never seen the term.
fn class_root(matcher: &IncrementalEmatchSession, term: TermId) -> Option<ENodeId> {
    matcher
        .bridge
        .term_to_node
        .get(&term)
        .map(|&node| matcher.bridge.egraph.root(node))
}

/// Whether `term` is a Boolean atom the equality criterion cannot speak about:
/// a `Bool`-sorted application that is neither an equality nor a Boolean
/// connective. Exactly the literals [`evaluate_equality_clause_with`] returns
/// `None` on.
fn is_opaque_boolean_atom(arena: &TermArena, term: TermId) -> bool {
    arena.sort_of(term) == Sort::Bool
        && matches!(
            arena.node(term),
            TermNode::App { op, .. }
                if !matches!(
                    op,
                    Op::Eq | Op::BoolNot | Op::BoolOr | Op::BoolAnd | Op::BoolXor | Op::BoolImplies
                )
        )
}

/// How many of `clause`'s literals the equality oracle has **not** already
/// falsified: how many more facts must arrive before the clause can conflict.
/// `None` means some literal is already true, so the clause is a tautology
/// against this congruence and can never contribute to a refutation.
///
/// This is an ORDERING score and never a clause value, which is exactly why it
/// is a separate function from [`evaluate_equality_clause_with`]. That one
/// returns `None` at the first literal it cannot classify, because concluding
/// `ClauseValue::False` from "no literal is determined true" would be wrong
/// when a literal is not an equality at all. Here such a literal is simply one
/// more fact the clause is waiting for, so the count is total and every
/// candidate is comparable — including on the predicate-carrying files where
/// the classifier declines to speak about any instance at all.
///
/// The `None` case is the practical consequence of that difference: a clause
/// whose first literal is an uninterpreted predicate application and whose
/// third literal the congruence has already made true is `None` here, and
/// `None` (unclassifiable, hence *deferred and admitted*) to the classifier.
fn clause_residual_width(
    arena: &TermArena,
    clause: TermId,
    equality: &mut impl FnMut(TermId, TermId) -> LiteralValue,
    atom: &mut impl FnMut(TermId) -> LiteralValue,
) -> Option<usize> {
    let mut literals = Vec::new();
    collect_clause_literals(arena, clause, &mut literals);
    let mut open = 0usize;
    for literal in literals {
        let value = if let TermNode::BoolConst(value) = arena.node(literal) {
            if *value {
                LiteralValue::True
            } else {
                LiteralValue::False
            }
        } else if let Some((positive, lhs, rhs)) = equality_literal(arena, literal) {
            let value = equality(lhs, rhs);
            if positive { value } else { value.negate() }
        } else if let TermNode::App {
            op: Op::BoolNot,
            args,
        } = arena.node(literal)
            && args.len() == 1
        {
            atom(args[0]).negate()
        } else {
            atom(literal)
        };
        match value {
            LiteralValue::True => return None,
            LiteralValue::False => {}
            LiteralValue::Undetermined => open += 1,
        }
    }
    Some(open)
}

/// Whether the policy's criterion has **no opinion at all** about at least one
/// of `clause`'s literals — the population no relevance ranking can order,
/// because the numbers it would compare are not about anything.
///
/// Under [`RelevanceCriterion::EqualityOnly`] this is exactly
/// "[`evaluate_equality_clause_with`] returns `None`". Under
/// [`RelevanceCriterion::BooleanUnits`] a predicate atom the ground units value
/// no longer counts, which is the whole point of the wider criterion and the
/// number an A/B between the two arms reads.
fn clause_is_unvaluable(
    arena: &TermArena,
    clause: TermId,
    atom: &mut impl FnMut(TermId) -> LiteralValue,
) -> bool {
    let mut literals = Vec::new();
    collect_clause_literals(arena, clause, &mut literals);
    literals.into_iter().any(|literal| {
        if matches!(arena.node(literal), TermNode::BoolConst(_)) {
            return false;
        }
        // An equality is inside every criterion's vocabulary: `Undetermined`
        // there is a judgement ("the congruence does not know yet"), not an
        // absence of one.
        if equality_literal(arena, literal).is_some() {
            return false;
        }
        let inner = match arena.node(literal) {
            TermNode::App {
                op: Op::BoolNot,
                args,
            } if args.len() == 1 => args[0],
            _ => literal,
        };
        atom(inner) == LiteralValue::Undetermined
    })
}

/// Drops retained instances the current congruence already entails, freeing
/// accumulated-ground slots. Returns nothing; the counts land in `funnel`.
///
/// Sound and completeness-preserving for the reason spelled out on
/// [`RelevancePolicy::evict_entailed`]: an instance that is itself a top-level
/// positive equality is skipped, so every merge that justifies a dropped clause
/// is generated by a clause that stays, and `ground \ dropped` entails every
/// member of `dropped`.
///
/// Dropped terms stay in the loop's `seen` set deliberately. The matcher's
/// congruence only ever grows, so an entailed clause stays entailed and can
/// never be needed again; re-admitting it would be pure churn.
fn evict_entailed_instances(
    arena: &TermArena,
    matcher: &IncrementalEmatchSession,
    ground: &mut Vec<TermId>,
    retained: &mut HashMap<TermId, QuantifierGroundDerivation>,
    funnel: &mut RelevanceFunnel,
) {
    let mut dropped: HashSet<TermId> = HashSet::new();
    for (&term, derivation) in retained.iter() {
        if !matches!(derivation, QuantifierGroundDerivation::Instance(_))
            || matches!(equality_literal(arena, term), Some((true, _, _)))
        {
            continue;
        }
        funnel.evict_scanned += 1;
        if evaluate_equality_clause_with(arena, term, &mut |lhs, rhs| matcher.equality(lhs, rhs))
            == Some(ClauseValue::True)
        {
            dropped.insert(term);
        }
    }
    if dropped.is_empty() {
        return;
    }
    funnel.evicted += dropped.len();
    ground.retain(|term| !dropped.contains(term));
    retained.retain(|term, _| !dropped.contains(term));
}

fn evaluate_equality_clause(
    arena: &TermArena,
    clause: TermId,
    facts: &mut GroundEqualityContext,
) -> Option<ClauseValue> {
    evaluate_equality_clause_with(arena, clause, &mut |lhs, rhs| {
        facts.equality(arena, lhs, rhs)
    })
}

fn evaluate_equality_clause_with(
    arena: &TermArena,
    clause: TermId,
    equality: &mut impl FnMut(TermId, TermId) -> LiteralValue,
) -> Option<ClauseValue> {
    let mut literals = Vec::new();
    collect_clause_literals(arena, clause, &mut literals);
    let mut undetermined = 0usize;
    for literal in literals {
        let value = if let TermNode::BoolConst(value) = arena.node(literal) {
            if *value {
                LiteralValue::True
            } else {
                LiteralValue::False
            }
        } else {
            let (positive, lhs, rhs) = equality_literal(arena, literal)?;
            let value = equality(lhs, rhs);
            if positive { value } else { value.negate() }
        };
        match value {
            LiteralValue::True => return Some(ClauseValue::True),
            LiteralValue::False => {}
            LiteralValue::Undetermined => undetermined += 1,
        }
    }
    Some(match undetermined {
        0 => ClauseValue::False,
        1 => ClauseValue::Unit,
        _ => ClauseValue::Undetermined,
    })
}

fn collect_clause_literals(arena: &TermArena, term: TermId, out: &mut Vec<TermId>) {
    match arena.node(term) {
        TermNode::App {
            op: Op::BoolOr,
            args,
        } if args.len() == 2 => {
            collect_clause_literals(arena, args[0], out);
            collect_clause_literals(arena, args[1], out);
        }
        _ => out.push(term),
    }
}

/// E-matches the universal `forall_term`'s trigger(s) against the `ground` terms
/// and returns, in addition to the bound variables and quantifier-free body, the
/// **witness tuples** — one ground term per bound variable, in binder order
/// (outermost first) — that the e-matching selects. Tuples are deterministically
/// ordered and de-duplicated.
///
/// This is the witness-tuple source the Alethe quantifier emitter
/// ([`crate::prove_quant_unsat_alethe`]) consumes when the brute-force cartesian
/// search would blow its candidate cap: e-matching is trigger-driven, so it scales
/// to many ground terms / multiple binders where the cartesian product does not.
/// The returned tuples are *candidates* — the caller validates that some subset
/// actually refutes the ground set before emitting a proof, so an unhelpful match
/// set is rejected cleanly, never turned into a bad proof.
///
/// Returns `None` when `forall_term` is not a universal, has no trigger covering
/// all bound variables, or no complete witness tuple is found (the trigger's
/// symbols do not occur in the ground terms).
///
/// # Panics
///
/// Panics only if the quantifier binds more than `u32::MAX` variables (which no
/// real input does).
#[must_use]
pub fn witness_tuples_via_egraph(
    arena: &mut TermArena,
    ground: &[TermId],
    forall_term: TermId,
) -> Option<(Vec<SymbolId>, TermId, Vec<Vec<TermId>>)> {
    let matches = witness_matches_via_egraph(arena, ground, forall_term)?;
    Some((matches.vars, matches.body, matches.tuples))
}

struct WitnessMatches {
    vars: Vec<SymbolId>,
    body: TermId,
    tuples: Vec<Vec<TermId>>,
    #[cfg(test)]
    bridge: InstBridge,
}

fn witness_matches_via_egraph(
    arena: &mut TermArena,
    ground: &[TermId],
    forall_term: TermId,
) -> Option<WitnessMatches> {
    // Peel the (possibly nested) universal prefix `∀x. ∀y. … body`.
    let (vars, body) = peel_foralls(arena, forall_term);
    if vars.is_empty() {
        return None;
    }
    let var_index: HashMap<SymbolId, u32> = vars
        .iter()
        .enumerate()
        .map(|(i, &v)| (v, u32::try_from(i).expect("variable count fits u32")))
        .collect();

    // A user `:pattern` annotation, if the quantifier carries a usable one;
    // otherwise infer a (possibly multi-pattern) trigger: a set of
    // function-application subterms whose bound variables together cover all of
    // them. A single term is used when one covers all variables; otherwise a
    // greedy set cover (matched and joined below) handles patterns like
    // `∀x,y. f(x) = g(y)`. Each group is one alternative — conjunctive within,
    // disjunctive across — so the tuple sets are unioned at the end.
    let mut binders: HashSet<SymbolId> = HashSet::new();
    collect_binder_symbols(arena, forall_term, &mut binders);
    let trigger_groups = user_trigger_groups(arena, forall_term)
        .map(|groups| usable_trigger_groups(arena, &groups, &var_index, &binders))
        .filter(|groups| !groups.is_empty())
        .unwrap_or_else(|| vec![select_triggers(arena, body, &var_index)]);
    if trigger_groups.iter().all(Vec::is_empty) {
        return None;
    }

    let mut bridge = InstBridge::new();
    for &g in ground {
        bridge.add_term(arena, g);
        // A top-level ground equality `(= s t)` asserts s = t — merge it so matching
        // is genuinely modulo the ground congruence.
        if let TermNode::App { op, args } = arena.node(g)
            && matches!(op, Op::Eq)
            && args.len() == 2
        {
            let (s, t) = (args[0], args[1]);
            let ns = bridge.add_term(arena, s);
            let nt = bridge.add_term(arena, t);
            bridge.egraph.merge(ns, nt, 0);
        }
    }

    // Match each trigger and join the per-trigger substitutions into full
    // substitutions consistent on shared variables.
    let nvars = vars.len();
    let mut all_joined: Vec<Vec<Option<ENodeId>>> = Vec::new();
    for triggers in trigger_groups {
        if triggers.is_empty() {
            continue;
        }
        let mut joined: Vec<Vec<Option<ENodeId>>> = vec![vec![None; nvars]];
        for trigger in triggers {
            let pattern = bridge.trigger_to_pattern(arena, trigger, &var_index);
            let matches = bridge.egraph.ematch(&pattern);
            let mut next = Vec::new();
            for partial in &joined {
                for m in &matches {
                    if let Some(merged) = merge_substitutions(partial, m) {
                        next.push(merged);
                    }
                }
            }
            joined = next;
            if joined.is_empty() {
                break;
            }
        }
        all_joined.extend(joined);
    }
    if all_joined.is_empty() {
        return None;
    }

    let mut tuples: Vec<Vec<TermId>> = Vec::new();
    for subst in all_joined {
        // Build the witness tuple from every bound variable's matched class
        // representative; skip incomplete matches.
        let mut tuple: Vec<TermId> = Vec::with_capacity(nvars);
        let complete = (0..nvars).all(|i| {
            if let Some(repr) = subst
                .get(i)
                .copied()
                .flatten()
                .and_then(|class| bridge.witness(class))
            {
                tuple.push(repr);
                true
            } else {
                false
            }
        });
        if complete {
            tuples.push(tuple);
        }
    }
    // Deterministic order and de-dup (tuples compare lexicographically by index).
    tuples.sort_by(|x, y| x.iter().map(|t| t.index()).cmp(y.iter().map(|t| t.index())));
    tuples.dedup();
    Some(WitnessMatches {
        vars,
        body,
        tuples,
        #[cfg(test)]
        bridge,
    })
}

/// Peels the universal prefix `∀v1. ∀v2. … body`, returning the bound variables
/// (outer first) and the innermost non-quantified body.
fn peel_foralls(arena: &TermArena, mut term: TermId) -> (Vec<SymbolId>, TermId) {
    let mut vars = Vec::new();
    while let Some((var, body)) = as_forall(arena, term) {
        vars.push(var);
        term = body;
    }
    (vars, term)
}

/// Decomposes a `(forall x body)` term into its bound variable and body.
fn as_forall(arena: &TermArena, term: TermId) -> Option<(SymbolId, TermId)> {
    match arena.node(term) {
        TermNode::App { op, args } if matches!(op, Op::Forall(_)) && args.len() == 1 => {
            let Op::Forall(var) = op else {
                unreachable!("matched Forall above")
            };
            Some((*var, args[0]))
        }
        _ => None,
    }
}

/// Refutes a **closed** top-level universal `∀x⃗. body` by falsifying its body.
///
/// Returns `Ok(Some(Unsat))` when `forall_term` is a closed universal (a
/// quantifier-free body mentioning no symbol outside its own bound variables) and
/// `¬body[x⃗ := c⃗]` is satisfiable for fresh constants `c⃗` — a witness that the
/// closed sentence `∀x⃗. body` is *false*, hence the whole query is `unsat`.
/// Returns `Ok(None)` when the shape does not apply (not a universal, an open or
/// still-quantified body) or the falsification sub-check is not a definite `Sat`
/// (`unsat` ⇒ the universal is valid, already handled upstream; `unknown` ⇒ decline
/// so the e-matching loop still runs). Never returns a non-`Unsat` `CheckResult`.
///
/// # Errors
///
/// Propagates any [`SolverError`] from the ground [`check_auto`] sub-check.
fn refute_closed_universal(
    arena: &mut TermArena,
    forall_term: TermId,
    config: &SolverConfig,
) -> Result<Option<CheckResult>, SolverError> {
    let (vars, body) = peel_foralls(arena, forall_term);
    if vars.is_empty() {
        return Ok(None);
    }
    let bound: HashSet<SymbolId> = vars.iter().copied().collect();
    // Only a *closed* quantifier-free body is a sentence we can falsify exactly.
    if !body_is_closed_qf(arena, body, &bound) {
        return Ok(None);
    }
    // Substitute each bound variable with a fresh Herbrand constant of its sort, so
    // the ground solver is free to pick the falsifying witness.
    let mut map: HashMap<TermId, TermId> = HashMap::new();
    for &v in &vars {
        let sort = arena.symbol(v).1;
        let fresh = arena
            .declare_internal(&format!("!cu_{}", v.index()), sort)
            .map_err(|e| SolverError::Backend(e.to_string()))?;
        let var = arena.var(v);
        let fresh_term = arena.var(fresh);
        map.insert(var, fresh_term);
    }
    let mut memo: HashMap<TermId, TermId> = HashMap::new();
    let instance = replace_subterms(arena, body, &map, &mut memo)
        .map_err(|e| SolverError::Backend(e.to_string()))?;
    let negated = arena
        .not(instance)
        .map_err(|e| SolverError::Backend(e.to_string()))?;
    // `¬body[c⃗]` satisfiable ⇒ `∃x⃗. ¬body` ⇒ `∀x⃗. body` is false ⇒ query unsat.
    match check_auto(arena, &[negated], config)? {
        CheckResult::Sat(_) => Ok(Some(CheckResult::Unsat)),
        _ => Ok(None),
    }
}

/// Whether `term` is quantifier-free and every symbol it mentions is in `bound`
/// (so the universal it bodies is a closed sentence over exactly `bound`).
fn body_is_closed_qf(arena: &TermArena, term: TermId, bound: &HashSet<SymbolId>) -> bool {
    let mut seen: HashSet<TermId> = HashSet::new();
    let mut stack = vec![term];
    while let Some(t) = stack.pop() {
        if !seen.insert(t) {
            continue;
        }
        match arena.node(t) {
            TermNode::Symbol(s) if !bound.contains(s) => {
                return false; // a free symbol: not a closed sentence
            }
            TermNode::App { op, args } => {
                // Reject anything carrying a *free* symbol the substitution cannot
                // reach: an inner quantifier (not quantifier-free) or an
                // uninterpreted-function application (its `FuncId` is a free symbol
                // — `∀x. f(x)=c` is satisfiable, not a refutable closed sentence).
                if matches!(op, Op::Forall(_) | Op::Exists(_) | Op::Apply(_)) {
                    return false;
                }
                for &a in args {
                    stack.push(a);
                }
            }
            _ => {}
        }
    }
    true
}

#[derive(Clone, Copy)]
struct EuclideanResiduePattern {
    remainder: SymbolId,
    quotient: SymbolId,
    dividend: TermId,
    modulus: i128,
}

#[derive(Clone, Copy)]
struct AffineGrowthPattern {
    variable: SymbolId,
    coefficient: i128,
    else_value: TermId,
    threshold: TermId,
}

#[derive(Clone, Copy)]
struct NestedXorSearchPattern {
    outer_bindings: [(SymbolId, i128); 2],
    nested: SymbolId,
    nested_pivot: i128,
    nested_body: TermId,
}

/// Builds the final hierarchical universal instance from ADR-0099.
///
/// This search matcher is intentionally separate from the original-IR evidence
/// checker in `quant_nested_xor_cert`.
fn nested_xor_discriminator_instance(
    arena: &mut TermArena,
    forall_term: TermId,
) -> Result<Option<TermId>, SolverError> {
    let (outer, body) = peel_foralls(arena, forall_term);
    if outer.len() != 2
        || outer[0] == outer[1]
        || outer.iter().any(|&var| arena.symbol(var).1 != Sort::Int)
    {
        return Ok(None);
    }
    let Some(pattern) = search_nested_xor_pattern(arena, body, &outer) else {
        return Ok(None);
    };
    let nested_witness = pattern
        .nested_pivot
        .checked_add(1)
        .or_else(|| pattern.nested_pivot.checked_sub(1))
        .expect("every i128 value has an adjacent representable integer");

    let mut replacements = HashMap::new();
    for (var, value) in pattern.outer_bindings {
        let value = arena.int_const(value);
        replacements.insert(arena.var(var), value);
    }
    let nested_value = arena.int_const(nested_witness);
    replacements.insert(arena.var(pattern.nested), nested_value);
    let mut memo = HashMap::new();
    replace_subterms(arena, pattern.nested_body, &replacements, &mut memo)
        .map(Some)
        .map_err(|error| SolverError::Backend(error.to_string()))
}

fn search_nested_xor_pattern(
    arena: &TermArena,
    body: TermId,
    outer: &[SymbolId],
) -> Option<NestedXorSearchPattern> {
    let (selector, nested_quantifier) = search_outer_xor_children(arena, body)?;
    let outer_bindings = search_selector_bindings(arena, selector, outer)?;
    let (nested, nested_body) = as_forall(arena, nested_quantifier)?;
    if outer.contains(&nested) || arena.symbol(nested).1 != Sort::Int {
        return None;
    }
    let (active, active_pivot, nested_pivot) =
        search_nested_discriminator(arena, nested_body, outer, nested)?;
    if !outer_bindings
        .iter()
        .any(|&(var, pivot)| var == active && pivot == active_pivot)
    {
        return None;
    }
    Some(NestedXorSearchPattern {
        outer_bindings,
        nested,
        nested_pivot,
        nested_body,
    })
}

fn search_outer_xor_children(arena: &TermArena, term: TermId) -> Option<(TermId, TermId)> {
    let TermNode::App {
        op: Op::BoolXor,
        args,
    } = arena.node(term)
    else {
        return None;
    };
    let [left, right] = &**args else {
        return None;
    };
    match (as_forall(arena, *left), as_forall(arena, *right)) {
        (None, Some(_)) => Some((*left, *right)),
        (Some(_), None) => Some((*right, *left)),
        _ => None,
    }
}

fn search_selector_bindings(
    arena: &TermArena,
    term: TermId,
    outer: &[SymbolId],
) -> Option<[(SymbolId, i128); 2]> {
    let TermNode::App {
        op: Op::BoolXor,
        args,
    } = arena.node(term)
    else {
        return None;
    };
    let [left, right] = &**args else {
        return None;
    };
    let first = search_symbol_constant_equality(arena, *left)?;
    let second = search_symbol_constant_equality(arena, *right)?;
    if first.0 == second.0 || !outer.contains(&first.0) || !outer.contains(&second.0) {
        return None;
    }
    Some([first, second])
}

fn search_nested_discriminator(
    arena: &TermArena,
    term: TermId,
    outer: &[SymbolId],
    nested: SymbolId,
) -> Option<(SymbolId, i128, i128)> {
    let TermNode::App { op: Op::Eq, args } = arena.node(term) else {
        return None;
    };
    let [left, right] = &**args else {
        return None;
    };
    search_discriminator_ites(arena, *left, *right, outer, nested)
        .or_else(|| search_discriminator_ites(arena, *right, *left, outer, nested))
}

fn search_discriminator_ites(
    arena: &TermArena,
    active_ite: TermId,
    nested_ite: TermId,
    outer: &[SymbolId],
    nested: SymbolId,
) -> Option<(SymbolId, i128, i128)> {
    let (active_guard, active_then, active_else) = search_ite(arena, active_ite)?;
    let (nested_guard, nested_then, nested_else) = search_ite(arena, nested_ite)?;
    let (active, active_pivot) = search_symbol_constant_equality(arena, active_guard)?;
    let (found_nested, nested_pivot) = search_symbol_constant_equality(arena, nested_guard)?;
    if !outer.contains(&active) || found_nested != nested {
        return None;
    }
    let then_value = search_int_constant(arena, active_then)?;
    let else_value = search_int_constant(arena, active_else)?;
    if then_value == else_value
        || search_int_constant(arena, nested_then) != Some(then_value)
        || search_int_constant(arena, nested_else) != Some(else_value)
    {
        return None;
    }
    Some((active, active_pivot, nested_pivot))
}

fn search_symbol_constant_equality(arena: &TermArena, term: TermId) -> Option<(SymbolId, i128)> {
    let TermNode::App { op: Op::Eq, args } = arena.node(term) else {
        return None;
    };
    let [left, right] = &**args else {
        return None;
    };
    match (arena.node(*left), arena.node(*right)) {
        (TermNode::Symbol(symbol), _) => Some((*symbol, search_int_constant(arena, *right)?)),
        (_, TermNode::Symbol(symbol)) => Some((*symbol, search_int_constant(arena, *left)?)),
        _ => None,
    }
}

fn search_ite(arena: &TermArena, term: TermId) -> Option<(TermId, TermId, TermId)> {
    let TermNode::App { op: Op::Ite, args } = arena.node(term) else {
        return None;
    };
    let [condition, then_value, else_value] = &**args else {
        return None;
    };
    Some((*condition, *then_value, *else_value))
}

fn search_int_constant(arena: &TermArena, term: TermId) -> Option<i128> {
    match arena.node(term) {
        TermNode::IntConst(value) => Some(*value),
        TermNode::App {
            op: Op::IntNeg,
            args,
        } => {
            let [inner] = &**args else {
                return None;
            };
            match arena.node(*inner) {
                TermNode::IntConst(value) => value.checked_neg(),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Builds the two consecutive symbolic counterexample instances from
/// ADR-0097. A non-matching universal declines.
fn affine_growth_instances(
    arena: &mut TermArena,
    forall_term: TermId,
) -> Result<Option<Vec<TermId>>, SolverError> {
    let (vars, body) = peel_foralls(arena, forall_term);
    let bound: HashSet<_> = vars.iter().copied().collect();
    if vars.is_empty()
        || bound.len() != vars.len()
        || vars.iter().any(|&var| arena.symbol(var).1 != Sort::Int)
    {
        return Ok(None);
    }
    let Some(pattern) = match_affine_growth_body(arena, body, &bound) else {
        return Ok(None);
    };

    let coefficient = arena.int_const(pattern.coefficient);
    let numerator = arena
        .int_add(pattern.else_value, pattern.threshold)
        .map_err(|error| SolverError::Backend(error.to_string()))?;
    let quotient = arena
        .int_div(numerator, coefficient)
        .map_err(|error| SolverError::Backend(error.to_string()))?;
    let one = arena.int_const(1);
    let first = arena
        .int_add(quotient, one)
        .map_err(|error| SolverError::Backend(error.to_string()))?;
    let second = arena
        .int_add(first, one)
        .map_err(|error| SolverError::Backend(error.to_string()))?;

    let variable = arena.var(pattern.variable);
    let mut instances = Vec::with_capacity(2);
    for candidate in [first, second] {
        let replacements = HashMap::from([(variable, candidate)]);
        let mut memo = HashMap::new();
        instances.push(
            replace_subterms(arena, body, &replacements, &mut memo)
                .map_err(|error| SolverError::Backend(error.to_string()))?,
        );
    }
    Ok(Some(instances))
}

fn match_affine_growth_body(
    arena: &TermArena,
    body: TermId,
    bound: &HashSet<SymbolId>,
) -> Option<AffineGrowthPattern> {
    let TermNode::App {
        op: Op::BoolNot,
        args,
    } = arena.node(body)
    else {
        return None;
    };
    let [comparison] = &**args else {
        return None;
    };
    let TermNode::App {
        op: Op::IntGe,
        args,
    } = arena.node(*comparison)
    else {
        return None;
    };
    let [difference, threshold] = &**args else {
        return None;
    };
    if contains_any_symbol(arena, *threshold, bound) {
        return None;
    }

    let (variable, coefficient, piecewise) = match_growth_difference(arena, *difference)?;
    if coefficient <= 0 || !bound.contains(&variable) {
        return None;
    }
    let (pivot, then_value, else_value) = match_growth_piecewise(arena, piecewise, variable)?;
    if [pivot, then_value, else_value]
        .into_iter()
        .any(|term| contains_any_symbol(arena, term, bound))
    {
        return None;
    }

    Some(AffineGrowthPattern {
        variable,
        coefficient,
        else_value,
        threshold: *threshold,
    })
}

fn match_growth_difference(arena: &TermArena, term: TermId) -> Option<(SymbolId, i128, TermId)> {
    match arena.node(term) {
        TermNode::App {
            op: Op::IntSub,
            args,
        } => {
            let [scaled, piecewise] = &**args else {
                return None;
            };
            let (variable, coefficient) = match_growth_scaled(arena, *scaled)?;
            Some((variable, coefficient, *piecewise))
        }
        TermNode::App {
            op: Op::IntAdd,
            args,
        } => {
            let [left, right] = &**args else {
                return None;
            };
            match_growth_scaled_plus_negated(arena, *left, *right)
                .or_else(|| match_growth_scaled_plus_negated(arena, *right, *left))
        }
        _ => None,
    }
}

fn match_growth_scaled_plus_negated(
    arena: &TermArena,
    scaled: TermId,
    negated: TermId,
) -> Option<(SymbolId, i128, TermId)> {
    let (variable, coefficient) = match_growth_scaled(arena, scaled)?;
    let TermNode::App {
        op: Op::IntMul,
        args,
    } = arena.node(negated)
    else {
        return None;
    };
    let [left, right] = &**args else {
        return None;
    };
    let piecewise = if growth_is_minus_one(arena, *left) {
        *right
    } else if growth_is_minus_one(arena, *right) {
        *left
    } else {
        return None;
    };
    Some((variable, coefficient, piecewise))
}

fn match_growth_scaled(arena: &TermArena, term: TermId) -> Option<(SymbolId, i128)> {
    let TermNode::App {
        op: Op::IntMul,
        args,
    } = arena.node(term)
    else {
        return None;
    };
    let [left, right] = &**args else {
        return None;
    };
    match (arena.node(*left), arena.node(*right)) {
        (TermNode::IntConst(coefficient), TermNode::Symbol(variable))
        | (TermNode::Symbol(variable), TermNode::IntConst(coefficient)) => {
            Some((*variable, *coefficient))
        }
        _ => None,
    }
}

fn growth_is_minus_one(arena: &TermArena, term: TermId) -> bool {
    match arena.node(term) {
        TermNode::IntConst(-1) => true,
        TermNode::App {
            op: Op::IntNeg,
            args,
        } => matches!(&**args, [one] if matches!(arena.node(*one), TermNode::IntConst(1))),
        _ => false,
    }
}

fn match_growth_piecewise(
    arena: &TermArena,
    term: TermId,
    variable: SymbolId,
) -> Option<(TermId, TermId, TermId)> {
    let TermNode::App { op: Op::Ite, args } = arena.node(term) else {
        return None;
    };
    let [condition, then_value, else_value] = &**args else {
        return None;
    };
    let TermNode::App { op: Op::Eq, args } = arena.node(*condition) else {
        return None;
    };
    let [left, right] = &**args else {
        return None;
    };
    let pivot = match (arena.node(*left), arena.node(*right)) {
        (TermNode::Symbol(found), _) if *found == variable => *right,
        (_, TermNode::Symbol(found)) if *found == variable => *left,
        _ => return None,
    };
    Some((pivot, *then_value, *else_value))
}

/// Builds the symbolic counterexample instance for the exact Euclidean residue
/// partition described at the call site. A non-matching universal declines.
fn euclidean_residue_instance(
    arena: &mut TermArena,
    forall_term: TermId,
) -> Result<Option<TermId>, SolverError> {
    let (vars, body) = peel_foralls(arena, forall_term);
    if vars.len() != 2 || vars.iter().any(|&v| arena.symbol(v).1 != Sort::Int) {
        return Ok(None);
    }
    let bound: HashSet<SymbolId> = vars.iter().copied().collect();
    let Some(pattern) = match_euclidean_residue_body(arena, body, &bound) else {
        return Ok(None);
    };
    if !bound.contains(&pattern.remainder)
        || !bound.contains(&pattern.quotient)
        || pattern.remainder == pattern.quotient
    {
        return Ok(None);
    }

    let modulus = arena.int_const(pattern.modulus);
    let quotient = arena
        .int_div(pattern.dividend, modulus)
        .map_err(|e| SolverError::Backend(e.to_string()))?;
    let remainder = arena
        .int_mod(pattern.dividend, modulus)
        .map_err(|e| SolverError::Backend(e.to_string()))?;
    let mut replacements = HashMap::new();
    replacements.insert(arena.var(pattern.remainder), remainder);
    replacements.insert(arena.var(pattern.quotient), quotient);
    let mut memo = HashMap::new();
    replace_subterms(arena, body, &replacements, &mut memo)
        .map(Some)
        .map_err(|e| SolverError::Backend(e.to_string()))
}

fn match_euclidean_residue_body(
    arena: &TermArena,
    body: TermId,
    bound: &HashSet<SymbolId>,
) -> Option<EuclideanResiduePattern> {
    let mut disjuncts = Vec::new();
    flatten_or(arena, body, &mut disjuncts);
    if disjuncts.len() != 3 {
        return None;
    }

    let pattern = disjuncts
        .iter()
        .find_map(|&d| match_negated_recomposition(arena, d, bound))?;
    let mut lower = false;
    let mut upper = false;
    for &d in &disjuncts {
        if match_negated_recomposition(arena, d, bound).is_some() {
            continue;
        }
        if is_remainder_lower_guard(arena, d, pattern.remainder) {
            if lower {
                return None;
            }
            lower = true;
        } else if is_remainder_upper_guard(arena, d, pattern.remainder, pattern.modulus) {
            if upper {
                return None;
            }
            upper = true;
        } else {
            return None;
        }
    }
    (lower && upper).then_some(pattern)
}

fn flatten_or(arena: &TermArena, term: TermId, out: &mut Vec<TermId>) {
    if let TermNode::App {
        op: Op::BoolOr,
        args,
    } = arena.node(term)
    {
        let args = args.clone();
        for arg in args {
            flatten_or(arena, arg, out);
        }
    } else {
        out.push(term);
    }
}

fn match_negated_recomposition(
    arena: &TermArena,
    term: TermId,
    bound: &HashSet<SymbolId>,
) -> Option<EuclideanResiduePattern> {
    let TermNode::App {
        op: Op::BoolNot,
        args,
    } = arena.node(term)
    else {
        return None;
    };
    let TermNode::App { op: Op::Eq, args } = arena.node(args[0]) else {
        return None;
    };
    match_recomposition_equality(arena, args[0], args[1], bound)
        .or_else(|| match_recomposition_equality(arena, args[1], args[0], bound))
}

fn match_recomposition_equality(
    arena: &TermArena,
    sum: TermId,
    dividend: TermId,
    bound: &HashSet<SymbolId>,
) -> Option<EuclideanResiduePattern> {
    if contains_any_symbol(arena, dividend, bound) {
        return None;
    }
    let TermNode::App {
        op: Op::IntAdd,
        args,
    } = arena.node(sum)
    else {
        return None;
    };
    let (quotient, modulus, remainder) = match_scaled_plus_remainder(arena, args[0], args[1])
        .or_else(|| match_scaled_plus_remainder(arena, args[1], args[0]))?;
    if modulus <= 0 || !bound.contains(&quotient) || !bound.contains(&remainder) {
        return None;
    }
    Some(EuclideanResiduePattern {
        remainder,
        quotient,
        dividend,
        modulus,
    })
}

fn match_scaled_plus_remainder(
    arena: &TermArena,
    scaled: TermId,
    remainder: TermId,
) -> Option<(SymbolId, i128, SymbolId)> {
    let TermNode::Symbol(remainder) = arena.node(remainder) else {
        return None;
    };
    let TermNode::App {
        op: Op::IntMul,
        args,
    } = arena.node(scaled)
    else {
        return None;
    };
    let (modulus, quotient) = match (arena.node(args[0]), arena.node(args[1])) {
        (TermNode::IntConst(k), TermNode::Symbol(q))
        | (TermNode::Symbol(q), TermNode::IntConst(k)) => (*k, *q),
        _ => return None,
    };
    Some((quotient, modulus, *remainder))
}

fn is_remainder_lower_guard(arena: &TermArena, term: TermId, remainder: SymbolId) -> bool {
    matches!(
        arena.node(term),
        TermNode::App { op: Op::IntLt, args }
            if matches!(arena.node(args[0]), TermNode::Symbol(s) if *s == remainder)
                && matches!(arena.node(args[1]), TermNode::IntConst(0))
    )
}

fn is_remainder_upper_guard(
    arena: &TermArena,
    term: TermId,
    remainder: SymbolId,
    modulus: i128,
) -> bool {
    matches!(
        arena.node(term),
        TermNode::App { op: Op::IntGe, args }
            if matches!(arena.node(args[0]), TermNode::Symbol(s) if *s == remainder)
                && matches!(arena.node(args[1]), TermNode::IntConst(k) if *k == modulus)
    )
}

fn contains_any_symbol(arena: &TermArena, term: TermId, symbols: &HashSet<SymbolId>) -> bool {
    let mut seen = HashSet::new();
    let mut stack = vec![term];
    while let Some(t) = stack.pop() {
        if !seen.insert(t) {
            continue;
        }
        match arena.node(t) {
            TermNode::Symbol(s) if symbols.contains(s) => return true,
            TermNode::App { op, args } => {
                if matches!(op, Op::Forall(_) | Op::Exists(_)) {
                    return true;
                }
                stack.extend(args.iter().copied());
            }
            _ => {}
        }
    }
    false
}

/// The user-supplied trigger alternatives (SMT-LIB `:pattern`) for a universal,
/// or `None` when it carries no annotation.
///
/// The annotation is recorded against the binder *in whose scope it was
/// written*. For the ordinary spelling `(forall ((x U) (y U)) (! B :pattern (…)))`
/// that is the outermost link of the chain; for a genuinely nested
/// `(forall ((x U)) (forall ((y U)) (! B :pattern (…))))` it is the inner one.
/// [`peel_foralls`] collapses both spellings to the same `(vars, body)` pair, so
/// the lookup has to walk the chain rather than read only its head — reading only
/// the head silently loses the second spelling, which is the shape a hand-written
/// trigger most often appears in.
fn user_trigger_groups(arena: &TermArena, forall_term: TermId) -> Option<Vec<Vec<TermId>>> {
    let mut term = forall_term;
    loop {
        if let Some(groups) = arena.quantifier_patterns(term) {
            return Some(groups.to_vec());
        }
        match arena.node(term) {
            TermNode::App {
                op: Op::Forall(_) | Op::Exists(_),
                args,
            } => term = args[0],
            _ => return None,
        }
    }
}

/// Filters user trigger alternatives down to the ones this matcher can fire.
///
/// **A trigger proposes; it never justifies.** Every instance this loop admits is
/// `replace_subterms(body, x ↦ t)`, and `∀x. B ⊨ B[x := t]` holds for *every*
/// ground `t` — it does not depend on where `t` came from. So a trigger only
/// chooses which `t` to try. That is why dropping an alternative here can cost a
/// decision and can never cost soundness, and why nothing downstream is allowed
/// to read "a trigger matched" as a reason an instance is entailed: the two are
/// separated by construction, because the trigger's only output is a
/// substitution and the entailment is a property of `body` alone.
///
/// An alternative survives only if
/// 1. every term is an uninterpreted application — [`Pattern::Var`] carries no
///    root declaration, so `patterns_by_root` can never schedule it;
/// 2. its terms *jointly* bind every variable of this universal — a tuple with an
///    unbound slot is discarded by the join, so a partial alternative fires
///    forever and produces nothing;
/// 3. it names no binder variable this universal does not bind — that symbol is
///    frozen to a constant no ground term equals.
///
/// Failing any of these declines the alternative whole. If no alternative
/// survives, the caller falls back to [`select_triggers`], so an annotation the
/// matcher cannot use leaves it exactly where it was before the annotation
/// existed.
fn usable_trigger_groups(
    arena: &TermArena,
    groups: &[Vec<TermId>],
    var_index: &HashMap<SymbolId, u32>,
    binders: &HashSet<SymbolId>,
) -> Vec<Vec<TermId>> {
    groups
        .iter()
        .filter(|group| {
            let mut covered: HashSet<SymbolId> = HashSet::new();
            for &term in *group {
                if !matches!(
                    arena.node(term),
                    TermNode::App {
                        op: Op::Apply(_),
                        ..
                    }
                ) {
                    return false;
                }
                if mentions_foreign_binder(arena, term, var_index, binders) {
                    return false;
                }
                collect_vars(arena, term, var_index, &mut covered);
            }
            covered.len() == var_index.len()
        })
        .cloned()
        .collect()
}

/// Whether `term` mentions a symbol bound by some binder other than the one
/// whose variables are `var_index`.
fn mentions_foreign_binder(
    arena: &TermArena,
    term: TermId,
    var_index: &HashMap<SymbolId, u32>,
    binders: &HashSet<SymbolId>,
) -> bool {
    let mut stack = vec![term];
    while let Some(current) = stack.pop() {
        match arena.node(current) {
            TermNode::Symbol(symbol)
                if binders.contains(symbol) && !var_index.contains_key(symbol) =>
            {
                return true;
            }
            TermNode::App { args, .. } => stack.extend(args.iter().copied()),
            _ => {}
        }
    }
    false
}

/// Collects every symbol bound by a `forall`/`exists` anywhere in `term`.
fn collect_binder_symbols(arena: &TermArena, term: TermId, out: &mut HashSet<SymbolId>) {
    let mut stack = vec![term];
    let mut seen: HashSet<TermId> = HashSet::new();
    while let Some(current) = stack.pop() {
        if !seen.insert(current) {
            continue;
        }
        if let TermNode::App { op, args } = arena.node(current) {
            if let Op::Forall(symbol) | Op::Exists(symbol) = op {
                out.insert(*symbol);
            }
            stack.extend(args.iter().copied());
        }
    }
}

/// Infers a trigger: a set of function-application subterms whose bound variables
/// together cover all of them. Prefers a single term that covers everything (e.g.
/// `f(x)`, `g(x, y)`); otherwise a greedy set cover yields a multi-pattern (e.g.
/// `{f(x), g(y)}` for `∀x,y. f(x) = g(y)`). Returns empty when the variables cannot
/// be covered by function applications.
fn select_triggers(arena: &TermArena, body: TermId, vars: &HashMap<SymbolId, u32>) -> Vec<TermId> {
    // Candidate function-application subterms with the variable-index set each one
    // covers.
    let mut candidates: Vec<(TermId, HashSet<u32>)> = Vec::new();
    collect_app_candidates(arena, body, vars, &mut candidates);

    let all: HashSet<u32> = (0..u32::try_from(vars.len()).expect("var count fits u32")).collect();
    // A single covering term is the best trigger.
    if let Some((t, _)) = candidates.iter().find(|(_, c)| *c == all) {
        return vec![*t];
    }
    // Greedy set cover otherwise.
    let mut uncovered = all;
    let mut chosen = Vec::new();
    while !uncovered.is_empty() {
        let best = candidates
            .iter()
            .max_by_key(|(_, c)| c.intersection(&uncovered).count());
        match best {
            Some((t, c)) if c.intersection(&uncovered).next().is_some() => {
                for v in c {
                    uncovered.remove(v);
                }
                chosen.push(*t);
            }
            _ => return Vec::new(), // some variable is in no function application
        }
    }
    chosen
}

/// The trigger ALTERNATIVES auto-selection proposes for one universal.
///
/// Each returned inner vector is one alternative: [`CompiledUniversal`]'s join
/// unions the alternatives' tuple sets, so any one of them firing is enough.
/// That machinery already exists and is already exercised — by user `:pattern`
/// annotations, whose whole point is that there may be several — and its own
/// doc comment names this gap: *"Auto trigger selection produces exactly one
/// alternative."* This function is what removes that sentence, under a lever.
///
/// # What it does at a cap above one
///
/// 1. Every candidate application that covers **all** bound variables becomes a
///    single-pattern alternative of its own, which is z3's
///    `candidates2unary_patterns` (`pattern_inference.cpp:458-467`) and cvc5's
///    *"add all considered single triggers"* loop
///    (`inst_strategy_e_matching.cpp:277-302`).
/// 2. A candidate that PROPERLY CONTAINS another full-cover candidate is
///    dropped. Terms are hash-consed here, so containment is an exact
///    structural test, and the drop is not a heuristic: if `b` is a subterm of
///    `a` and both cover every variable, every ground match of `a` carries a
///    match of `b`, so `a` proposes a subset of what `b` proposes and costs
///    strictly more to match. This is z3's `filter_bigger_patterns`
///    (`pattern_inference.cpp:391-396`) reached by a different argument.
/// 3. The survivors are ordered by [`witness_size`] ascending, ties broken by
///    `TermId`. **Determinism is a public API promise and this is where an
///    alternative set could have broken it**: `collect_app_candidates` walks a
///    cloned argument list in a fixed order and `TermId`s are assigned densely
///    in insertion order, so the sort is total and identical runs order the
///    alternatives identically. Smallest-first is both references' preference
///    (z3 `pattern_weight_lt`, `pattern_inference.cpp:399-408`; cvc5's default
///    `triggerSelMode=MIN`), and it is the right one for a matcher: a smaller
///    pattern matches at least as often.
/// 4. The list is truncated to the cap, and an empty result falls back to
///    [`select_triggers`] — which is also the multi-pattern route, since a
///    universal no single application covers has no full-cover candidate here.
///
/// # Soundness
///
/// Unconditional, and not a property of this ordering. A trigger's only output
/// is a substitution; every instance the loop admits is
/// `replace_subterms(body, x ↦ t)` and `∀x. B ⊨ B[x := t]` for **every** ground
/// `t`, whatever proposed it. So adding alternatives can only add entailed
/// conjuncts. It can cost time, and it can change which refutation is found
/// first; it cannot produce a wrong `unsat`. See [`usable_trigger_groups`],
/// which states the same asymmetry from the declining side.
fn select_trigger_groups(
    arena: &TermArena,
    body: TermId,
    vars: &HashMap<SymbolId, u32>,
) -> Vec<Vec<TermId>> {
    select_trigger_groups_with_cap(arena, body, vars, trigger_alternative_cap())
}

/// [`select_trigger_groups`] at an explicit cap.
///
/// Split out for the same reason `parse_ground_budget` is: the cap resolves
/// through a `OnceLock`, so a test going through the resolver could only ever
/// exercise the arm its process started with, and the arm that is NOT shipped
/// is the one that needs the tests.
fn select_trigger_groups_with_cap(
    arena: &TermArena,
    body: TermId,
    vars: &HashMap<SymbolId, u32>,
    cap: usize,
) -> Vec<Vec<TermId>> {
    if cap <= 1 {
        // The shipped path, byte for byte the expression the compile loop
        // inlined before this function existed.
        return vec![select_triggers(arena, body, vars)];
    }

    let mut candidates: Vec<(TermId, HashSet<u32>)> = Vec::new();
    collect_app_candidates(arena, body, vars, &mut candidates);
    let all: HashSet<u32> = (0..u32::try_from(vars.len()).expect("var count fits u32")).collect();

    let mut full: Vec<TermId> = Vec::new();
    for (term, covered) in &candidates {
        if *covered == all && !full.contains(term) {
            full.push(*term);
        }
    }
    if full.is_empty() {
        return vec![select_triggers(arena, body, vars)];
    }

    let minimal: Vec<TermId> = full
        .iter()
        .copied()
        .filter(|&candidate| {
            // Drop the CONTAINER, keep the contained: `candidate` goes when it
            // has another full-cover candidate strictly inside it. Written the
            // other way round this silently keeps the deepest pattern, which
            // matches least often -- the exact opposite of both references, and
            // the inversion `trigger_alt_container_candidate_is_dropped`
            // caught on its first honest run.
            !full
                .iter()
                .any(|&other| other != candidate && is_proper_subterm(arena, candidate, other))
        })
        .collect();
    // `minimal` cannot be empty -- proper containment is a strict partial order
    // on a finite set, so at least one element is minimal -- but an empty vector
    // here would silently starve the universal, and a structural argument is not
    // a guard. Falling back costs nothing and cannot be wrong.
    let mut ranked = if minimal.is_empty() { full } else { minimal };
    ranked.sort_by_key(|&term| (witness_size(arena, term), term));
    ranked.truncate(cap);
    ranked.into_iter().map(|term| vec![term]).collect()
}

/// Whether `needle` occurs as a PROPER subterm of `haystack`.
///
/// Exact, not approximate: the arena hash-conses, so structural equality is
/// `TermId` equality. `needle == haystack` is false by construction, which is
/// what "proper" means and what keeps [`select_trigger_groups`]'s containment
/// filter from deleting every candidate.
fn is_proper_subterm(arena: &TermArena, haystack: TermId, needle: TermId) -> bool {
    if haystack == needle {
        return false;
    }
    let mut stack = vec![haystack];
    let mut seen: HashSet<TermId> = HashSet::new();
    while let Some(current) = stack.pop() {
        if !seen.insert(current) {
            continue;
        }
        if current == needle {
            return true;
        }
        if let TermNode::App { args, .. } = arena.node(current) {
            stack.extend(args.iter().copied());
        }
    }
    false
}

/// Probe-only classification of a universal that [`select_triggers`] could not
/// give a trigger to. Counting triggerless universals says how many there are;
/// this says WHY, which is the only thing that decides whether a fallback
/// exists. Each bound variable that no candidate application covers is placed
/// in exactly one bucket, so the buckets partition the uncovered set.
#[derive(Default, Debug)]
struct TriggerlessDiagnosis {
    /// Function-application subterms outside any nested binder that mention at
    /// least one bound variable — the raw material [`select_triggers`] works
    /// from.
    candidates: usize,
    /// Bound variables occurring nowhere in the body. The universal does not
    /// depend on them, so any ground term of the sort instantiates them.
    absent: usize,
    /// Bound variables occurring only inside a nested binder's subterm, which
    /// [`collect_app_candidates`] deliberately refuses to mine.
    under_binder_only: usize,
    /// Bound variables occurring outside every function application: only under
    /// interpreted operators (`=`, boolean connectives, `ite`, arithmetic).
    interpreted_only: usize,
    /// The interpreted operators those variables sit directly under, as a
    /// deterministic sorted `op:count` list.
    parents: Vec<(String, usize)>,
    /// Of the interpreted-only variables, how many occur as one side of an
    /// equality whose other side is **ground** for this universal — mentions
    /// none of its bound variables. Such a variable has a binding available
    /// with no substitution at all: the equality's other side, a fixed term.
    eq_ground: usize,
    /// How many occur as one side of an equality whose other side mentions
    /// only bound variables the trigger cover already binds. The binding is
    /// available, but only after substituting the tuple into that term.
    eq_covered: usize,
    /// How many have no usable equality partner at all.
    eq_none: usize,
}

/// Probe-only: does `symbol` sit on one side of an equality whose other side
/// could supply a binding for it? `Some(true)` when that side mentions none of
/// the universal's bound variables (a fixed term, usable with no substitution);
/// `Some(false)` when it mentions only variables in `covered` (usable after the
/// tuple is substituted); `None` when no equality partner qualifies. Ground
/// partners are preferred, so a variable with both reports `Some(true)`.
fn equality_partner_kind(
    arena: &TermArena,
    body: TermId,
    symbol: SymbolId,
    vars: &HashMap<SymbolId, u32>,
    covered: &HashSet<u32>,
) -> Option<bool> {
    let mut best: Option<bool> = None;
    let mut stack = vec![body];
    let mut seen: HashSet<TermId> = HashSet::new();
    while let Some(term) = stack.pop() {
        if !seen.insert(term) {
            continue;
        }
        let TermNode::App { op, args } = arena.node(term) else {
            continue;
        };
        if matches!(op, Op::Eq) && args.len() == 2 {
            for (near, far) in [(args[0], args[1]), (args[1], args[0])] {
                if !matches!(arena.node(near), TermNode::Symbol(s) if *s == symbol) {
                    continue;
                }
                let mut mentioned = HashSet::new();
                collect_vars(arena, far, vars, &mut mentioned);
                if mentioned.is_empty() {
                    return Some(true);
                }
                if mentioned
                    .iter()
                    .all(|other| *other != symbol && covered.contains(&vars[other]))
                {
                    best = Some(false);
                }
            }
        }
        let args = args.clone();
        stack.extend(args);
    }
    best
}

/// Diagnoses one triggerless universal. Probe-only: never called unless
/// `AXEYUM_QPROBE` is set, and its result is printed, never acted on.
fn diagnose_triggerless(
    arena: &TermArena,
    body: TermId,
    vars: &HashMap<SymbolId, u32>,
) -> TriggerlessDiagnosis {
    let mut candidates: Vec<(TermId, HashSet<u32>)> = Vec::new();
    collect_app_candidates(arena, body, vars, &mut candidates);
    let mut diagnosis = TriggerlessDiagnosis {
        candidates: candidates.len(),
        ..TriggerlessDiagnosis::default()
    };
    let covered: HashSet<u32> = candidates
        .iter()
        .flat_map(|(_, cover)| cover.iter().copied())
        .collect();

    // One walk recording, per bound symbol, whether it occurs at all, whether
    // every occurrence is under a nested binder, and the operators it sits
    // directly under outside one.
    let mut occurs: HashSet<SymbolId> = HashSet::new();
    let mut occurs_outside_binder: HashSet<SymbolId> = HashSet::new();
    let mut parents: HashMap<SymbolId, Vec<String>> = HashMap::new();
    let mut stack: Vec<(TermId, bool)> = vec![(body, false)];
    let mut seen: HashSet<(TermId, bool)> = HashSet::new();
    while let Some((term, under_binder)) = stack.pop() {
        if !seen.insert((term, under_binder)) {
            continue;
        }
        if let TermNode::App { op, args } = arena.node(term) {
            let nested = under_binder || matches!(op, Op::Forall(_) | Op::Exists(_));
            let label = format!("{op:?}");
            let args = args.clone();
            for arg in args {
                if let TermNode::Symbol(symbol) = arena.node(arg)
                    && vars.contains_key(symbol)
                {
                    occurs.insert(*symbol);
                    if !nested {
                        occurs_outside_binder.insert(*symbol);
                        parents.entry(*symbol).or_default().push(label.clone());
                    }
                }
                stack.push((arg, nested));
            }
        }
    }

    let mut parent_counts: HashMap<String, usize> = HashMap::new();
    for (symbol, index) in vars {
        if covered.contains(index) {
            continue;
        }
        if occurs.contains(symbol) {
            if occurs_outside_binder.contains(symbol) {
                diagnosis.interpreted_only += 1;
                for label in parents.get(symbol).into_iter().flatten() {
                    *parent_counts.entry(label.clone()).or_default() += 1;
                }
                match equality_partner_kind(arena, body, *symbol, vars, &covered) {
                    Some(true) => diagnosis.eq_ground += 1,
                    Some(false) => diagnosis.eq_covered += 1,
                    None => diagnosis.eq_none += 1,
                }
            } else {
                diagnosis.under_binder_only += 1;
            }
        } else {
            diagnosis.absent += 1;
        }
    }
    let mut parents: Vec<(String, usize)> = parent_counts.into_iter().collect();
    parents.sort();
    diagnosis.parents = parents;
    diagnosis
}

/// Collects every function-application subterm of `body`, with the set of bound
/// variable indices it mentions (only those covering ≥1 bound variable are kept).
fn collect_app_candidates(
    arena: &TermArena,
    term: TermId,
    vars: &HashMap<SymbolId, u32>,
    out: &mut Vec<(TermId, HashSet<u32>)>,
) {
    if let TermNode::App { op, args } = arena.node(term) {
        // With the nesting-preserving layout a body can still contain binders.
        // An application under one mentions variables this universal does not
        // bind, so compiling it as a trigger would freeze those into ground
        // constants that never match — a trigger that covers a variable on paper
        // and matches nothing in practice, which starves the universal entirely.
        // Each nested binder is registered separately with its own triggers.
        if matches!(op, Op::Forall(_) | Op::Exists(_))
            && crate::quant_skolemize::nested_quantifiers_enabled()
        {
            return;
        }
        if matches!(op, Op::Apply(_)) {
            let mut seen = HashSet::new();
            collect_vars(arena, term, vars, &mut seen);
            if !seen.is_empty() {
                let indices: HashSet<u32> = seen.iter().map(|s| vars[s]).collect();
                out.push((term, indices));
            }
        }
        let args = args.clone();
        for a in args {
            collect_app_candidates(arena, a, vars, out);
        }
    }
}

/// Merges two partial substitutions, returning `None` on a variable conflict.
fn merge_substitutions(
    a: &[Option<ENodeId>],
    b: &[Option<ENodeId>],
) -> Option<Vec<Option<ENodeId>>> {
    let mut out = a.to_vec();
    for (slot, &bi) in out.iter_mut().zip(b) {
        if let Some(bv) = bi {
            match *slot {
                Some(av) if av != bv => return None,
                _ => *slot = Some(bv),
            }
        }
    }
    Some(out)
}

/// Combines retained substitutions against the e-graph's current roots.
/// Cached class ids may predate one or more ADR-0113 merge notifications.
fn merge_substitutions_modulo(
    egraph: &EGraph,
    a: &[Option<ENodeId>],
    b: &[Option<ENodeId>],
) -> Option<Vec<Option<ENodeId>>> {
    let mut out: Vec<Option<ENodeId>> = a
        .iter()
        .map(|value| value.map(|node| egraph.root(node)))
        .collect();
    for (slot, &bi) in out.iter_mut().zip(b) {
        if let Some(bv) = bi.map(|node| egraph.root(node)) {
            match *slot {
                Some(av) if av != bv => return None,
                _ => *slot = Some(bv),
            }
        }
    }
    Some(out)
}

/// Records which `vars` occur in `term`.
fn collect_vars(
    arena: &TermArena,
    term: TermId,
    vars: &HashMap<SymbolId, u32>,
    seen: &mut std::collections::HashSet<SymbolId>,
) {
    // `seen` is a set of SYMBOLS, and a symbol set is not a visited set: it
    // stops a variable being recorded twice and does nothing about the term
    // structure above it, which is where the sharing lives. So this walk enters
    // every node once per PATH -- `2^depth` on a `let`-shared DAG (ADR-1940).
    // The same confusion has now appeared three times: `dpll_lia`'s `atom_of`
    // (`8860e2a60`) and `abv::RowCtx::memo` are the other two.
    //
    // The visited set is per CALL, not shared with the caller's `seen`: several
    // call sites accumulate many terms into one `seen`, but others pass a fresh
    // one, and a visited set that outlived the call would be a claim about
    // which `seen` it was filling.
    //
    // Denotation-free: `seen` is a union, so a second visit to a node can only
    // re-insert symbols already inserted.
    let mut visited = std::collections::HashSet::new();
    collect_vars_rec(arena, term, vars, seen, &mut visited);
}

fn collect_vars_rec(
    arena: &TermArena,
    term: TermId,
    vars: &HashMap<SymbolId, u32>,
    seen: &mut std::collections::HashSet<SymbolId>,
    visited: &mut std::collections::HashSet<TermId>,
) {
    if !visited.insert(term) {
        return;
    }
    match arena.node(term) {
        TermNode::Symbol(s) if vars.contains_key(s) => {
            seen.insert(*s);
        }
        TermNode::App { args, .. } => {
            let args = args.clone();
            for a in args {
                collect_vars_rec(arena, a, vars, seen, visited);
            }
        }
        _ => {}
    }
}

/// Retained term-invention state for one e-graph refutation attempt. Prepared
/// lazily at the first starved fixpoint; all fields are bookkeeping for a
/// bounded, deterministic enumeration — none of them carries proof content.
#[derive(Default)]
struct TermInventionState {
    prepared: bool,
    /// Every symbol bound by a `forall`/`exists` anywhere in the assertions.
    /// An occurrence of one of these is not ground and never usable as a seed.
    binders: HashSet<SymbolId>,
    /// Free constant symbols per sort, in symbol order — deliberately
    /// collected from the WHOLE assertion DAG including universal bodies, so
    /// Skolem constants that occur only under a binder become seeds.
    constant_seeds: HashMap<Sort, Vec<TermId>>,
    /// Whether each pattern's source trigger is usable for invention:
    /// quantifier-free and mentioning no binder symbol beyond its own
    /// variables (a foreign bound variable would make the "ground" instance
    /// spurious).
    pattern_usable: Vec<bool>,
    /// Total terms this attempt has invented, against
    /// [`MAX_INVENTED_TERMS_TOTAL`].
    invented_total: usize,
    /// Total direct instances generated for starved universals, against
    /// [`MAX_DIRECT_INSTANCES_TOTAL`].
    direct_total: usize,
    /// Direct instances generated per universal assertion, so a universal fed
    /// only by this route stays eligible (its retained count never exceeding
    /// its direct count means matching has produced nothing for it).
    direct_per_universal: HashMap<TermId, usize>,
    /// Memoized binder-free / quantifier-free classification per term.
    ground_cache: HashMap<TermId, bool>,
}

impl TermInventionState {
    fn prepare(
        &mut self,
        arena: &mut TermArena,
        assertions: &[TermId],
        pattern_triggers: &[Option<PatternTrigger>],
    ) {
        self.prepared = true;
        // One DFS over the assertion DAG: binder symbols and symbol
        // occurrences (first-visit order; the sort grouping below re-sorts by
        // symbol index for determinism).
        let mut seen: HashSet<TermId> = HashSet::new();
        let mut stack: Vec<TermId> = assertions.to_vec();
        let mut symbols: Vec<SymbolId> = Vec::new();
        while let Some(term) = stack.pop() {
            if !seen.insert(term) {
                continue;
            }
            match arena.node(term) {
                TermNode::Symbol(symbol) => symbols.push(*symbol),
                TermNode::App { op, args } => {
                    if let Op::Forall(binder) | Op::Exists(binder) = op {
                        self.binders.insert(*binder);
                    }
                    stack.extend(args.iter().copied());
                }
                _ => {}
            }
        }
        // Skolem/internal witnesses (reserved `!…` names) FIRST: the
        // refutations this class needs bind mostly to the negated-conclusion
        // Skolem constants, and the digit-sum staging reaches early seeds
        // exponentially sooner than late ones.
        symbols.sort_by_key(|symbol| (!arena.symbol(*symbol).0.starts_with('!'), symbol.index()));
        symbols.dedup();
        for symbol in symbols {
            if self.binders.contains(&symbol) {
                continue;
            }
            let sort = arena.symbol(symbol).1;
            let seeds = self.constant_seeds.entry(sort).or_default();
            if seeds.len() < MAX_INVENTION_SEEDS_PER_SORT {
                seeds.push(arena.var(symbol));
            }
        }
        self.pattern_usable = pattern_triggers
            .iter()
            .map(|entry| {
                entry.as_ref().is_some_and(|trigger| {
                    let own: HashSet<TermId> = trigger.var_terms.iter().copied().collect();
                    self.trigger_usable(arena, trigger.trigger, &own)
                })
            })
            .collect();
    }

    /// A trigger is usable when it contains no quantifier and every symbol in
    /// it is either one of its own bound variables or not a binder at all.
    fn trigger_usable(
        &self,
        arena: &TermArena,
        trigger: TermId,
        own_vars: &HashSet<TermId>,
    ) -> bool {
        let mut seen: HashSet<TermId> = HashSet::new();
        let mut stack = vec![trigger];
        while let Some(term) = stack.pop() {
            if !seen.insert(term) {
                continue;
            }
            match arena.node(term) {
                TermNode::Symbol(symbol)
                    if self.binders.contains(symbol) && !own_vars.contains(&term) =>
                {
                    return false;
                }
                TermNode::App { op, args } => {
                    if matches!(op, Op::Forall(_) | Op::Exists(_)) {
                        return false;
                    }
                    stack.extend(args.iter().copied());
                }
                _ => {}
            }
        }
        true
    }

    /// Memoized: `term` mentions no binder symbol and no quantifier, so it is
    /// a genuinely ground seed candidate.
    fn is_binder_free(&mut self, arena: &TermArena, term: TermId) -> bool {
        if let Some(&known) = self.ground_cache.get(&term) {
            return known;
        }
        let free = match arena.node(term) {
            TermNode::Symbol(symbol) => !self.binders.contains(symbol),
            TermNode::App { op, args } => {
                if matches!(op, Op::Forall(_) | Op::Exists(_)) {
                    false
                } else {
                    let args = args.clone();
                    args.iter().all(|&arg| self.is_binder_free(arena, arg))
                }
            }
            _ => true,
        };
        self.ground_cache.insert(term, free);
        free
    }
}

/// Whether `term`'s subterm closure contains any member of `targets`.
///
/// `memo` is keyed on the term and is only valid for one `targets` set; callers
/// build a fresh map per universal.
fn term_mentions_any(
    arena: &TermArena,
    term: TermId,
    targets: &HashSet<TermId>,
    memo: &mut HashMap<TermId, bool>,
) -> bool {
    if targets.contains(&term) {
        return true;
    }
    if let Some(&known) = memo.get(&term) {
        return known;
    }
    let args: Vec<TermId> = match arena.node(term) {
        TermNode::App { args, .. } => args.to_vec(),
        _ => Vec::new(),
    };
    let hit = args
        .iter()
        .any(|&arg| term_mentions_any(arena, arg, targets, memo));
    memo.insert(term, hit);
    hit
}

/// Whether `body` applies a **Skolem function** ([`SKOLEM_FUNCTION_PREFIX`]) to
/// an argument mentioning one of `var_terms` — the universal's own bound
/// variables.
///
/// This is the eligibility test for [`SkolemPrimeGuard`]'s pass, and it is
/// exactly the shape the 2026-09-10 ground-set measurement isolated: an
/// application that **cannot** exist as a ground term until this universal is
/// instantiated, so no trigger can match it and no selection policy can rank
/// it. A Skolem function applied only to *other* universals' variables or to
/// terms already ground is not eligible: instantiating this universal would not
/// create it.
fn body_applies_skolem_function_to_own_vars(
    arena: &TermArena,
    body: TermId,
    var_terms: &[TermId],
) -> bool {
    if var_terms.is_empty() {
        return false;
    }
    let targets: HashSet<TermId> = var_terms.iter().copied().collect();
    let mut mentions: HashMap<TermId, bool> = HashMap::new();
    let mut seen: HashSet<TermId> = HashSet::new();
    let mut stack = vec![body];
    while let Some(term) = stack.pop() {
        if !seen.insert(term) {
            continue;
        }
        let (head, args) = match arena.node(term) {
            TermNode::App { op, args } => {
                let head = match op {
                    Op::Apply(func) => Some(*func),
                    _ => None,
                };
                (head, args.to_vec())
            }
            _ => continue,
        };
        if let Some(func) = head
            && arena.function(func).0.starts_with(SKOLEM_FUNCTION_PREFIX)
            && args
                .iter()
                .any(|&arg| term_mentions_any(arena, arg, &targets, &mut mentions))
        {
            return true;
        }
        stack.extend(args);
    }
    false
}

/// Enumerates every index tuple over `lens` whose digit sum equals
/// `remaining`, in lexicographic order; the visitor returns `false` to stop
/// the whole enumeration. Staging tuples by digit sum yields the
/// smallest-seed combinations first (all-zeros, then single steps, …), the
/// same cheap relevance order cvc5's enumerative modes use.
fn for_each_tuple_with_sum(
    lens: &[usize],
    remaining: usize,
    prefix: &mut Vec<usize>,
    visit: &mut impl FnMut(&[usize]) -> bool,
) -> bool {
    let position = prefix.len();
    if position == lens.len() {
        if remaining == 0 {
            return visit(prefix);
        }
        return true;
    }
    let suffix_capacity: usize = lens[position..]
        .iter()
        .map(|&len| len.saturating_sub(1))
        .sum();
    if remaining > suffix_capacity {
        return true;
    }
    let max_digit = lens[position].saturating_sub(1).min(remaining);
    for digit in 0..=max_digit {
        prefix.push(digit);
        let keep_going = for_each_tuple_with_sum(lens, remaining - digit, prefix, visit);
        prefix.pop();
        if !keep_going {
            return false;
        }
    }
    true
}

/// Bridges ground IR terms to the e-graph for instantiation: it builds e-nodes,
/// assigns each symbol/function/constant a `decl`, and remembers a representative
/// ground term per class (to substitute back on a match).
struct InstBridge {
    egraph: EGraph,
    term_to_node: HashMap<TermId, ENodeId>,
    func_decls: HashMap<FuncId, u32>,
    symbol_decls: HashMap<usize, u32>,
    op_decls: HashMap<String, u32>,
    /// First ground term seen per class root — the instantiation witness.
    repr_term: HashMap<ENodeId, TermId>,
    /// Every `(node, ground term)` pair ever inserted, in insertion order.
    ///
    /// [`repr_term`](Self::repr_term) is keyed on the class root **as it was at
    /// insertion time** and filled with `or_insert`, so it is "first term seen"
    /// and it is not repaired when a later `merge` re-roots the class. Both
    /// facts cost decisions, and the mechanism is measured rather than argued —
    /// see [`smallest_witness_enabled`]. This keeps the raw pairs so the
    /// smallest member of each *current* class can be recovered.
    ///
    /// Only populated when the lever is on, so the shipped path pays nothing
    /// but the `Vec` header.
    witness_pool: Vec<(ENodeId, TermId, usize)>,
    /// Resolved ONCE at construction, not per lookup.
    ///
    /// `witness` is called per bound variable per joined substitution, and
    /// `add_term` per ground term, so reading the environment inside either put
    /// a `getenv` in the hot loop of a perturbation-sensitive routine. Caching
    /// it also makes the selector testable without an ambient variable -- a test
    /// that only passes under one is a gate on one shell.
    smallest_witness: bool,
    /// ADR-2149 level 2: a `Forall`/`Exists` node is added as an OPAQUE LEAF
    /// keyed by its term, and its body is never walked. A term under a binder
    /// carries a bound variable and is not ground; ingesting it lets a
    /// registration's trigger match its OWN body inside an admitted
    /// instance, and every such tuple binds a variable to itself and is
    /// refused by `positive_instance_formula` -- after spending a handoff
    /// slot, every round (`rejected_by_checker`). z3 internalizes a nested
    /// quantifier as one Boolean variable (`smt_internalizer.cpp:656`) and
    /// its body not at all until it is instantiated. Resolved once at
    /// construction, like `smallest_witness`, for the same reason.
    opaque_binders: bool,
    next_decl: u32,
}

/// Whether to substitute the SMALLEST ground term of a matched class rather than
/// the first one that happened to be inserted. **Ships OFF**; `off`/`0`/empty/
/// unparseable/absent all resolve to the shipped behaviour.
///
/// **This cannot affect soundness, and the reason is structural rather than
/// empirical.** Every instance this loop admits is `body[x := t]`, and
/// `∀x. B ⊨ B[x := t]` holds for *every* ground `t` — it does not depend on
/// where `t` came from. A class member is ground and equal to every other
/// member, so choosing a different one changes which entailed instance is
/// admitted, never whether it is entailed. That is the same separation the
/// trigger machinery already documents: a trigger proposes, it never justifies.
///
/// **Why it might matter.** On `UFNIA/2019-Preiner/combined/f2_rw160.smt2` the
/// base equations `(= (pow2 0) 1)`, `(= (pow2 1) 2)` … merge each numeral with a
/// `pow2` application. Where the application is the first-inserted member, every
/// instantiation through that class substitutes `(pow2 0)` where `1` would do,
/// so the multi-pattern `{(pow2 i), (pow2 j)}` yields `(pow2 (pow2 0))` instead
/// of `(pow2 1)`. Measured in that file's ground dump: **1,128 rows carrying a
/// nested `(pow2 (pow2 …))` against 4 instances of the lemma at bare numerals**.
/// The useful instances are built and then diluted ~280:1 by term growth the
/// class representative introduced.
fn smallest_witness_enabled() -> bool {
    smallest_witness_from(
        std::env::var("AXEYUM_QINST_SMALLEST_WITNESS")
            .ok()
            .as_deref(),
    )
}

/// The lever's polarity as a PURE function of the raw value, so the default arm
/// is testable without touching the environment.
///
/// Rust 2024 makes `set_var` `unsafe`, and `unsafe_code` is denied
/// workspace-wide, so a test that flips the real variable cannot be written
/// here at all. It should not be: an env-mutating test is order-dependent
/// inside one process, and "a test passing only under an ambient variable is a
/// gate on one shell". This is the part worth pinning — `None` (absent) and
/// every spelling of off must resolve to the SHIPPED arm.
fn smallest_witness_from(value: Option<&str>) -> bool {
    match value {
        Some(v) => {
            let v = v.trim().to_ascii_lowercase();
            !(v.is_empty() || v == "0" || v == "off" || v == "false")
        }
        None => false,
    }
}

/// Structural size of a ground term, used only to order candidate witnesses.
///
/// Iterative: these terms are corpus-sized and a recursive walk overflows.
fn witness_size(arena: &TermArena, term: TermId) -> usize {
    let mut n = 0usize;
    let mut stack = vec![term];
    let mut seen: HashSet<TermId> = HashSet::new();
    while let Some(current) = stack.pop() {
        if !seen.insert(current) {
            continue;
        }
        n += 1;
        if let TermNode::App { args, .. } = arena.node(current) {
            stack.extend(args.iter().copied());
        }
    }
    n
}

impl InstBridge {
    fn new() -> Self {
        Self {
            egraph: EGraph::new(),
            term_to_node: HashMap::new(),
            func_decls: HashMap::new(),
            symbol_decls: HashMap::new(),
            op_decls: HashMap::new(),
            repr_term: HashMap::new(),
            witness_pool: Vec::new(),
            smallest_witness: smallest_witness_enabled(),
            opaque_binders: nested_activation_level() >= 2,
            next_decl: 0,
        }
    }

    /// The witness term for a matched class: the smallest ground member of the
    /// class **as it stands now** when the lever is on, otherwise exactly the
    /// shipped `repr_term` lookup.
    ///
    /// Ties break on the earlier insertion, so the choice is deterministic and
    /// independent of hash iteration order — a public API promise here.
    fn witness(&self, class: ENodeId) -> Option<TermId> {
        let root = self.egraph.root(class);
        if !self.smallest_witness {
            return self.repr_term.get(&root).copied();
        }
        let mut best: Option<(usize, TermId)> = None;
        for &(node, term, size) in &self.witness_pool {
            if self.egraph.root(node) != root {
                continue;
            }
            if best.is_none_or(|(b, _)| size < b) {
                best = Some((size, term));
            }
        }
        best.map(|(_, t)| t)
            .or_else(|| self.repr_term.get(&root).copied())
    }

    fn fresh_decl(&mut self) -> u32 {
        let d = self.next_decl;
        self.next_decl += 1;
        d
    }

    fn add_term(&mut self, arena: &TermArena, term: TermId) -> ENodeId {
        if let Some(&n) = self.term_to_node.get(&term) {
            return n;
        }
        let node = match arena.node(term) {
            TermNode::Symbol(s) => {
                let decl = self.symbol_decl(s.index());
                self.egraph.add(decl, &[])
            }
            TermNode::App {
                op: Op::Apply(func),
                args,
            } => {
                let func = *func;
                let args = args.clone();
                let children: Vec<ENodeId> =
                    args.iter().map(|&a| self.add_term(arena, a)).collect();
                let decl = self.func_decl(func);
                self.egraph.add(decl, &children)
            }
            TermNode::App {
                op: Op::Forall(_) | Op::Exists(_),
                ..
            } if self.opaque_binders => {
                // ADR-2149 level 2: the quantifier is one leaf, its body is not
                // ground and is not walked. Keyed by the term so two occurrences
                // of the same (interned) quantifier share a class.
                let key = format!("q:{}", term.index());
                let decl = self.op_decl(&key);
                self.egraph.add(decl, &[])
            }
            TermNode::App { op, args } => {
                // Other interpreted operators are treated as uninterpreted for the
                // purposes of matching (sound: matching only fires on real terms).
                let op = format!("{op:?}");
                let args = args.clone();
                let children: Vec<ENodeId> =
                    args.iter().map(|&a| self.add_term(arena, a)).collect();
                let decl = self.op_decl(&op);
                self.egraph.add(decl, &children)
            }
            _ => {
                // A literal constant: each distinct value is its own leaf.
                let key = format!("c:{:?}", arena.node(term));
                let decl = self.op_decl(&key);
                self.egraph.add(decl, &[])
            }
        };
        let root = self.egraph.root(node);
        self.repr_term.entry(root).or_insert(term);
        if self.smallest_witness {
            let size = witness_size(arena, term);
            self.witness_pool.push((node, term, size));
        }
        self.term_to_node.insert(term, node);
        node
    }

    fn symbol_decl(&mut self, sym: usize) -> u32 {
        if let Some(&d) = self.symbol_decls.get(&sym) {
            return d;
        }
        let d = self.fresh_decl();
        self.symbol_decls.insert(sym, d);
        d
    }

    fn func_decl(&mut self, func: FuncId) -> u32 {
        if let Some(&d) = self.func_decls.get(&func) {
            return d;
        }
        let d = self.fresh_decl();
        self.func_decls.insert(func, d);
        d
    }

    fn op_decl(&mut self, key: &str) -> u32 {
        if let Some(&d) = self.op_decls.get(key) {
            return d;
        }
        let d = self.fresh_decl();
        self.op_decls.insert(key.to_owned(), d);
        d
    }

    /// Converts a trigger term to an e-matching [`Pattern`] under this bridge's
    /// decl assignment: the bound `var` becomes `Var(0)`, and every other subterm
    /// (symbols, applications, constants, interpreted ops) becomes an application
    /// keyed by the same decl the ground terms use — so a ground subterm in the
    /// trigger matches its own class, while only `var` is free.
    fn trigger_to_pattern(
        &mut self,
        arena: &TermArena,
        term: TermId,
        vars: &HashMap<SymbolId, u32>,
    ) -> Pattern {
        match arena.node(term) {
            TermNode::Symbol(s) if vars.contains_key(s) => Pattern::Var(vars[s]),
            TermNode::Symbol(s) => Pattern::App(self.symbol_decl(s.index()), Vec::new()),
            TermNode::App {
                op: Op::Apply(func),
                args,
            } => {
                let func = *func;
                let args = args.clone();
                let subs = args
                    .iter()
                    .map(|&a| self.trigger_to_pattern(arena, a, vars))
                    .collect();
                Pattern::App(self.func_decl(func), subs)
            }
            TermNode::App { op, args } => {
                let key = format!("{op:?}");
                let args = args.clone();
                let subs = args
                    .iter()
                    .map(|&a| self.trigger_to_pattern(arena, a, vars))
                    .collect();
                Pattern::App(self.op_decl(&key), subs)
            }
            _ => Pattern::App(
                self.op_decl(&format!("c:{:?}", arena.node(term))),
                Vec::new(),
            ),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::time::Duration;

    use super::*;
    use axeyum_ir::Sort;

    /// The three round levers are byte-identical to the shipped constants when
    /// nothing is set.
    ///
    /// This is the whole claim a lever makes, and it is the one a lever can
    /// break silently: a wrong `or` operand, or a variable that some other test
    /// in this process set, moves the default arm and every A/B afterwards
    /// measures the wrong pair. The numbers are pinned as LITERALS as well as
    /// against the constants, because asserting `instantiation_cadence() ==
    /// MAX_INSTANTIATION_ROUNDS` alone still passes if both are edited to 4 —
    /// which is exactly the edit an A/B is tempted to make permanent.
    #[test]
    fn ground_check_only_retries_a_fragment_decline() {
        let unsupported =
            SolverError::Unsupported("quantifier outside the ground backend".to_owned());
        assert!(matches!(
            ground_check_or_fragment_decline(Err(unsupported.clone()), true).unwrap(),
            CheckResult::Unknown(reason) if reason.kind == UnknownKind::Incomplete
                && reason.detail.ends_with("quantifier outside the ground backend")
        ));
        assert_eq!(
            ground_check_or_fragment_decline(Err(unsupported.clone()), false).unwrap_err(),
            unsupported
        );

        let backend = SolverError::Backend("solver did not return its model".to_owned());
        let parse = SolverError::Parse("unexpected text in backend response".to_owned());
        let mut arena = TermArena::new();
        let term = arena.int_const(0);
        for error in [backend, parse, SolverError::NonBooleanAssertion(term)] {
            assert_eq!(
                ground_check_or_fragment_decline(Err(error.clone()), true).unwrap_err(),
                error
            );
        }
    }

    #[test]
    fn expired_instantiation_budget_is_reported_during_admission() {
        let mut arena = TermArena::new();
        let assertions = [arena.bool_const(false)];
        let result = prove_quantified_unsat_via_egraph(
            &mut arena,
            &assertions,
            &SolverConfig::default().with_timeout(std::time::Duration::ZERO),
        )
        .unwrap();
        assert_eq!(result, egraph_timeout(InstantiationTimeoutSite::Admission));
        assert_eq!(
            prove_quantified_unsat_via_egraph(&mut arena, &assertions, &SolverConfig::default())
                .unwrap(),
            CheckResult::Unsat
        );
    }

    #[test]
    fn final_ground_timeout_remains_visible_after_a_fixpoint() {
        let mut arena = TermArena::new();
        let generations = TermGenerations::seed_sources(&arena, &[]);
        let mut stats = QuantifierLoopStats::default();
        let result = finish_quantified_ground_check(
            &mut arena,
            &[],
            &SolverConfig::default(),
            Some(Instant::now()),
            &mut stats,
            &mut QuantifierTermCache::default(),
            &generations,
            InstantiationLoopExit::Fixpoint,
            3,
        )
        .unwrap();
        let CheckResult::Unknown(reason) = result else {
            panic!("expired final check must be unknown");
        };
        assert_eq!(reason.kind, UnknownKind::Timeout);
        assert!(reason.detail.contains("reached fixpoint"));
        assert!(reason.detail.contains("exhausted before a ground check"));
        assert_eq!(stats.qf_checks, 1);

        let CheckResult::Unknown(limit) = egraph_ground_limit() else {
            panic!("ground ceiling must be unknown");
        };
        assert_eq!(limit.kind, UnknownKind::ResourceLimit);
    }

    #[test]
    fn the_round_levers_default_to_the_shipped_constants() {
        assert_eq!(instantiation_cadence(), MAX_INSTANTIATION_ROUNDS);
        assert_eq!(instantiation_cadence(), 8, "the shipped cadence anchor");
        assert_eq!(process_round_ceiling(), MAX_EXTENDED_INSTANTIATION_ROUNDS);
        assert_eq!(
            process_round_ceiling(),
            512,
            "the shipped instantiation-round ceiling"
        );
        // Read through the accessor the loop calls, too: a guard that leaked
        // from another test on this thread would move the loop without moving
        // the process arm, and only this line would see it.
        assert_eq!(instantiation_round_ceiling(), 512);
        assert_eq!(round_growth_headroom(), ROUND_GROWTH_HEADROOM);
        assert_eq!(round_growth_headroom(), 8, "the shipped growth headroom");
    }

    /// The give-up detail must DISTINGUISH the loop's three stopping
    /// conditions, and only the round-ceiling exit may claim a round budget.
    ///
    /// ADR-1950 classified 177 of 390 winnable files as `ROUND` from this
    /// string, and the string was emitted by all three exits. A census can read
    /// nothing but the string, so a test that only checked "a detail is
    /// non-empty" would have passed throughout the period the classification
    /// was wrong.
    #[test]
    fn only_the_round_ceiling_exit_claims_a_round_budget() {
        let round = InstantiationLoopExit::RoundCeiling.detail(512);
        assert_eq!(
            round, "e-matching instantiation did not refute within the round budget",
            "the historical string belongs to the round-ceiling exit and to nothing else"
        );

        let fixpoint = InstantiationLoopExit::Fixpoint.detail(1);
        let saturated = InstantiationLoopExit::GroundSaturated.detail(5);
        let headroom = InstantiationLoopExit::GrowthHeadroom.detail(3);
        for (exit, detail) in [
            (InstantiationLoopExit::Fixpoint, &fixpoint),
            (InstantiationLoopExit::GroundSaturated, &saturated),
            (InstantiationLoopExit::GrowthHeadroom, &headroom),
        ] {
            assert!(
                !detail.contains("within the round budget"),
                "{exit:?} must not report itself as a round budget: {detail}"
            );
        }
        // The rounds actually entered are IN the string, because "gave up at
        // round 1" and "gave up at round 512" are opposite findings and the
        // census has no other column that carries it.
        assert!(fixpoint.contains(" 1 rounds"), "{fixpoint}");
        assert!(saturated.contains(" 5 rounds"), "{saturated}");
        assert!(headroom.contains(" 3 rounds"), "{headroom}");
        // A saturation must not borrow the fixpoint's claim either. `Fixpoint`
        // says "no further instance to admit", and at the admission ceiling
        // that is a conclusion the exit cannot support -- which is the whole
        // reason the variant exists, so it is the property under test.
        assert!(
            !saturated.contains("no further instance to admit"),
            "a saturation must not claim a fixpoint's conclusion: {saturated}"
        );
        assert!(
            saturated.contains("ceiling"),
            "a saturation must say the ceiling was in force: {saturated}"
        );
        // Four exits, four distinct strings -- checked as a PROPERTY over the
        // set rather than as pairs, so adding a fifth variant that duplicates
        // an existing wording cannot slip past a pair list nobody extended.
        let details = [&fixpoint, &saturated, &headroom, &round];
        let mut seen: Vec<&String> = details.to_vec();
        seen.sort();
        seen.dedup();
        assert_eq!(
            seen.len(),
            details.len(),
            "two loop exits give up with the same string"
        );
    }

    /// The ADR-1950 `kind` vocabulary is assigned from what stopped the loop,
    /// and the three exits do not share a kind.
    ///
    /// `Fixpoint` is `SHAPE` and not `ROUND`: nothing is left to admit, so
    /// neither budget is the constraint. That single mapping is the finding
    /// this lane measured, so it is pinned rather than left to the doc comment.
    #[test]
    fn the_exit_kinds_follow_adr_1950_and_are_distinct() {
        assert_eq!(InstantiationLoopExit::Fixpoint.census_kind(), "SHAPE");
        assert_eq!(
            InstantiationLoopExit::GroundSaturated.census_kind(),
            "SATURATED"
        );
        assert_eq!(InstantiationLoopExit::GrowthHeadroom.census_kind(), "CLOCK");
        assert_eq!(InstantiationLoopExit::RoundCeiling.census_kind(), "ROUND");
        // Every kind is DISTINCT. A merged label is the defect this enum exists
        // to prevent, and it was merged twice before anyone measured it, so the
        // guard is on the property rather than on the four strings.
        let kinds = [
            InstantiationLoopExit::Fixpoint.census_kind(),
            InstantiationLoopExit::GroundSaturated.census_kind(),
            InstantiationLoopExit::GrowthHeadroom.census_kind(),
            InstantiationLoopExit::RoundCeiling.census_kind(),
        ];
        let mut seen: Vec<&str> = kinds.to_vec();
        seen.sort_unstable();
        seen.dedup();
        assert_eq!(seen.len(), kinds.len(), "two exits share one census kind");
    }

    /// The shipped [`GroundBudget`] arm must reproduce the three constants the
    /// loop used before it became a policy — otherwise "shipped" names a
    /// configuration nobody shipped.
    ///
    /// This is the guard that dies if either side drifts. The constants are
    /// otherwise unreferenced outside this test, which is deliberate: they are
    /// now the DEFINITION of the shipped arm rather than the values the loop
    /// reads, so the only thing that may consult them is the check that they
    /// still agree with it.
    #[test]
    fn shipped_ground_budget_is_the_scaled_shipped_ceiling() {
        let shipped = GroundBudget::SHIPPED;
        assert_eq!(shipped.name, "shipped");
        assert_eq!(shipped.ceiling, MAX_GROUND_TERMS);
        assert_eq!(shipped.join_ceiling, MAX_JOINED_SUBSTITUTIONS_PER_ROUND);
        assert_eq!(shipped.invention_ceiling, INVENTION_GROUND_CEILING);
        // The ratios `from_ceiling` scales by must be the shipped ones. Without
        // this an override arm would silently change the join or invention
        // ratio as well as the ceiling, so an A/B on the ceiling would not be
        // an A/B on the ceiling.
        assert_eq!(
            GroundBudget::from_ceiling("shipped", MAX_GROUND_TERMS),
            shipped,
            "from_ceiling at the shipped ceiling must reproduce the shipped arm"
        );
    }

    /// With no override in force, the loop runs the shipped arm. A guard
    /// restores it on drop, so an A/B in one process cannot leak into the next
    /// query.
    #[test]
    fn ground_budget_override_is_scoped_to_the_guard() {
        // The arm is compared WHOLE against the value that was set, not
        // re-derived field by field: what the ratios are is
        // `shipped_ground_budget_is_the_scaled_shipped_ceiling`'s question, and
        // duplicating it here would make two tests die for one defect and
        // neither of them die for a scoping one.
        let wide = GroundBudget::from_ceiling("test-wide", 4 * MAX_GROUND_TERMS);
        let outside = ground_budget();
        assert_ne!(wide, outside, "the override must differ from the default");
        {
            let _guard = GroundBudgetGuard::set(wide);
            assert_eq!(ground_budget(), wide, "the guard's arm must be in force");
        }
        assert_eq!(ground_budget(), outside, "the guard must restore on drop");
    }

    /// Nested guards restore the ENCLOSING arm, not the process default — the
    /// property that makes a per-file A/B inside a suite honest.
    /// Every way of writing the override badly resolves to the shipped arm,
    /// and `0` in particular cannot switch off the "never hang" ceiling.
    #[test]
    fn a_bad_ground_budget_override_degrades_to_the_shipped_arm() {
        for raw in [
            None,
            Some(""),
            Some("  "),
            Some("nope"),
            Some("-1"),
            Some("0"),
            Some("8192"),
        ] {
            assert_eq!(
                parse_ground_budget(raw),
                GroundBudget::SHIPPED,
                "AXEYUM_QINST_GROUND={raw:?} must resolve to the shipped arm"
            );
        }
        let wide = parse_ground_budget(Some(" 32768 "));
        assert_eq!(wide.name, "env");
        assert_eq!(wide, GroundBudget::from_ceiling("env", 32_768));
    }

    /// The shipped selection arm must have every lever off and every threshold
    /// equal to the constant it stands in for. Without this an A/B could move a
    /// threshold while claiming to measure a lever.
    #[test]
    fn shipped_relevance_policy_is_the_shipped_selection() {
        let shipped = RelevancePolicy::SHIPPED;
        assert_eq!(shipped.name, "shipped");
        assert!(!shipped.rank_by_residual);
        assert!(!shipped.evict_entailed);
        assert_eq!(shipped.criterion, RelevanceCriterion::EqualityOnly);
        assert_eq!(shipped.max_residual_width, usize::MAX);
        assert_eq!(shipped.throttle_min_ground, FLOOD_THROTTLE_MIN_GROUND);
        assert_eq!(shipped.round_admission_cap, FLOOD_ROUND_ADMISSION_CAP);
        assert_eq!(shipped.eager_generation_max, FLOOD_EAGER_GENERATION_MAX);
        // Every other arm differs from shipped in its levers ONLY. A lane that
        // added an arm and quietly moved a threshold with it would make its own
        // A/B unreadable, and this is the assertion that dies.
        for arm in RelevancePolicy::ARMS {
            assert_eq!(
                (
                    arm.throttle_min_ground,
                    arm.round_admission_cap,
                    arm.eager_generation_max
                ),
                (
                    shipped.throttle_min_ground,
                    shipped.round_admission_cap,
                    shipped.eager_generation_max
                ),
                "arm {} moved a threshold, not a lever",
                arm.name
            );
            // Exactly the two `entail*` arms widen the criterion. An arm that
            // widened it silently would make its own A/B unattributable: a file
            // it moved could be the criterion or the lever, and nothing in the
            // funnel separates them.
            assert_eq!(
                arm.criterion == RelevanceCriterion::BooleanUnits,
                arm.name.starts_with("entail"),
                "arm {} disagrees with its name about the criterion",
                arm.name
            );
        }
    }

    /// Every arm is reachable by name, no two arms are the same policy, and no
    /// two names collide.
    #[test]
    fn relevance_policy_arms_are_distinct_and_named() {
        let arms = RelevancePolicy::ARMS;
        for (index, arm) in arms.iter().enumerate() {
            assert_eq!(
                parse_relevance_policy(Some(arm.name)),
                *arm,
                "AXEYUM_QINST_RELEVANCE={} must select its own arm",
                arm.name
            );
            assert_eq!(
                parse_relevance_policy(Some(&arm.name.to_uppercase())),
                *arm,
                "arm selection is case-insensitive"
            );
            for other in &arms[index + 1..] {
                assert_ne!(arm.name, other.name, "two arms share a name");
                assert_ne!(arm, other, "two arms are the same policy");
            }
        }
        // The levers each arm claims in its own docs, as one comparison per arm
        // so a failure names the arm rather than a bare `false`.
        assert_eq!(
            (
                RelevancePolicy::RANKED.rank_by_residual,
                RelevancePolicy::RANKED.max_residual_width,
                RelevancePolicy::RANKED.evict_entailed,
            ),
            (true, usize::MAX, false),
            "`ranked` is ordering alone"
        );
        assert_eq!(
            (
                RelevancePolicy::NARROW.rank_by_residual,
                RelevancePolicy::NARROW.max_residual_width,
                RelevancePolicy::NARROW.evict_entailed,
            ),
            (true, RELEVANCE_NARROW_RESIDUAL_WIDTH, false),
            "`narrow` adds the width filter and nothing else"
        );
        assert_eq!(
            (
                RelevancePolicy::EVICT.rank_by_residual,
                RelevancePolicy::EVICT.max_residual_width,
                RelevancePolicy::EVICT.evict_entailed,
            ),
            (true, usize::MAX, true),
            "`evict` adds the sweep and nothing else"
        );
        assert_eq!(
            (
                RelevancePolicy::FULL.rank_by_residual,
                RelevancePolicy::FULL.max_residual_width,
                RelevancePolicy::FULL.evict_entailed,
            ),
            (true, RELEVANCE_NARROW_RESIDUAL_WIDTH, true),
            "`full` is every lever at once"
        );
    }

    /// Every way of writing the override badly resolves to the shipped arm.
    #[test]
    fn a_bad_relevance_override_degrades_to_the_shipped_arm() {
        for raw in [
            None,
            Some(""),
            Some("  "),
            Some("nope"),
            Some("1"),
            Some("-"),
        ] {
            assert_eq!(
                parse_relevance_policy(raw),
                RelevancePolicy::SHIPPED,
                "AXEYUM_QINST_RELEVANCE={raw:?} must resolve to the shipped arm"
            );
        }
        assert_eq!(
            parse_relevance_policy(Some(" ranked ")),
            RelevancePolicy::RANKED,
            "surrounding whitespace must not change the arm"
        );
    }

    /// A guard's arm is in force for its lifetime and the enclosing arm — not
    /// the process default — comes back on drop.
    #[test]
    fn relevance_policy_guards_nest_and_restore() {
        let outside = relevance_policy();
        assert_eq!(
            outside,
            RelevancePolicy::SHIPPED,
            "the suite must run under the shipped arm unless a guard says otherwise"
        );
        {
            let _outer = RelevancePolicyGuard::set(RelevancePolicy::NARROW);
            assert_eq!(relevance_policy(), RelevancePolicy::NARROW);
            {
                let _inner = RelevancePolicyGuard::set(RelevancePolicy::FULL);
                assert_eq!(relevance_policy(), RelevancePolicy::FULL);
            }
            assert_eq!(
                relevance_policy(),
                RelevancePolicy::NARROW,
                "the inner guard must restore the ENCLOSING arm"
            );
        }
        assert_eq!(relevance_policy(), outside);
    }

    /// The residual score against a stub oracle, including the one case that is
    /// the whole reason it exists: a clause the shipped classifier declines to
    /// value at all (`None`, hence *deferred and admitted*) but which the
    /// congruence has already made true.
    #[test]
    fn clause_residual_width_counts_open_literals_and_finds_tautologies() {
        let mut arena = TermArena::new();
        let carrier = arena.declare_uninterpreted_sort("ResS");
        let sort = Sort::Uninterpreted(carrier);
        let a_symbol = arena.declare("res_a", sort).unwrap();
        let a = arena.var(a_symbol);
        let b_symbol = arena.declare("res_b", sort).unwrap();
        let b = arena.var(b_symbol);
        let c_symbol = arena.declare("res_c", sort).unwrap();
        let c = arena.var(c_symbol);
        let predicate = arena.declare_fun("res_p", &[sort], Sort::Bool).unwrap();
        let p_a = arena.apply(predicate, &[a]).unwrap();
        let a_eq_b = arena.eq(a, b).unwrap();
        let a_eq_c = arena.eq(a, c).unwrap();

        // An oracle that knows only `a = b`, exactly as a congruence that has
        // merged those two classes and nothing else.
        // The `EqualityOnly` criterion, as an oracle: no opinion about any atom.
        let mut blind_to_atoms = |_: TermId| LiteralValue::Undetermined;
        let mut knows_a_eq_b = |lhs: TermId, rhs: TermId| {
            if (lhs, rhs) == (a, b) || (lhs, rhs) == (b, a) {
                LiteralValue::True
            } else {
                LiteralValue::Undetermined
            }
        };

        let two_open = arena.or(a_eq_c, p_a).unwrap();
        assert_eq!(
            clause_residual_width(&arena, two_open, &mut knows_a_eq_b, &mut blind_to_atoms),
            Some(2),
            "an undetermined equality and an atom the oracle cannot speak about \
             are both open literals"
        );
        assert_eq!(
            clause_residual_width(&arena, p_a, &mut knows_a_eq_b, &mut blind_to_atoms),
            Some(1),
            "a bare unclassifiable atom is one open literal, not a refusal"
        );

        // THE CASE. The classifier walks literals in order and returns `None` at
        // `p_a`, so it never reaches the true one and the clause is deferred and
        // admitted. The width score reaches it and reports a tautology.
        let hidden_tautology = arena.or(p_a, a_eq_b).unwrap();
        assert_eq!(
            evaluate_equality_clause_with(&arena, hidden_tautology, &mut knows_a_eq_b),
            None,
            "the shipped classifier cannot value this clause"
        );
        assert_eq!(
            clause_residual_width(
                &arena,
                hidden_tautology,
                &mut knows_a_eq_b,
                &mut blind_to_atoms
            ),
            None,
            "but it is already true, so no selection policy should admit it"
        );
    }

    /// A ground set whose universals generate a deferred pool the policy can
    /// act on: `f(c_i)` applications for the triggers to fire on, one universal
    /// producing two-literal undetermined clauses, and one producing clauses the
    /// shipped classifier cannot value at all.
    #[allow(clippy::many_single_char_names)]
    fn relevance_fixture(arena: &mut TermArena) -> Vec<TermId> {
        let carrier = arena.declare_uninterpreted_sort("FunnelS");
        let sort = Sort::Uninterpreted(carrier);
        let f = arena.declare_fun("funnel_f", &[sort], sort).unwrap();
        // A free Boolean CONSTANT, deliberately not a predicate applied to the
        // bound variable: the only trigger the second universal may have is
        // `f(y)`, the same one the first universal fires on. A `p(y)` here would
        // be selected as the trigger, find no ground application, and the
        // universal would silently never instantiate — which is exactly the
        // "the route was never reached" reading a funnel exists to expose.
        let q_symbol = arena.declare("funnel_q", Sort::Bool).unwrap();
        let q = arena.var(q_symbol);
        let a_symbol = arena.declare("funnel_a", sort).unwrap();
        let a = arena.var(a_symbol);
        let b_symbol = arena.declare("funnel_b", sort).unwrap();
        let b = arena.var(b_symbol);
        let e_symbol = arena.declare("funnel_e", sort).unwrap();
        let e = arena.var(e_symbol);
        let d_symbol = arena.declare("funnel_d", sort).unwrap();
        let d = arena.var(d_symbol);

        let mut assertions = Vec::new();
        let mut first = None;
        for index in 0..6 {
            let symbol = arena.declare(&format!("funnel_c{index}"), sort).unwrap();
            let constant = arena.var(symbol);
            let f_c = arena.apply(f, &[constant]).unwrap();
            if first.is_none() {
                first = Some(f_c);
            }
            let equal = arena.eq(f_c, d).unwrap();
            assertions.push(arena.not(equal).unwrap());
        }
        // Merges `f(c0)` with `e`, which is what makes the second universal's
        // instance at `c0` a tautology the classifier cannot see.
        assertions.push(arena.eq(first.unwrap(), e).unwrap());

        let x = arena.declare("funnel_x", sort).unwrap();
        let xv = arena.var(x);
        let f_x = arena.apply(f, &[xv]).unwrap();
        let f_x_eq_a = arena.eq(f_x, a).unwrap();
        let f_x_eq_b = arena.eq(f_x, b).unwrap();
        let open_body = arena.or(f_x_eq_a, f_x_eq_b).unwrap();
        assertions.push(arena.forall(x, open_body).unwrap());

        let y = arena.declare("funnel_y", sort).unwrap();
        let yv = arena.var(y);
        let f_y = arena.apply(f, &[yv]).unwrap();
        let f_y_eq_e = arena.eq(f_y, e).unwrap();
        // `q` FIRST: the shipped classifier walks literals in order and returns
        // `None` at the first one it cannot value, so it never reaches the
        // equality that the congruence has already made true at `c0`.
        let opaque_body = arena.or(q, f_y_eq_e).unwrap();
        assertions.push(arena.forall(y, opaque_body).unwrap());
        assertions
    }

    /// THE FUNNEL GATE. A selection policy that never reaches a candidate and a
    /// selection policy that reaches every candidate and changes nothing produce
    /// the same verdict, so a verdict cannot tell them apart. `scored` can, and
    /// this test requires it to be non-zero AND requires the policy to have
    /// actually rejected something — on a query whose verdict does not move.
    ///
    /// The shipped arm is the negative control in the same test: it must score
    /// nothing at all, which is what makes a non-zero count under the test arm
    /// evidence that the filter ran rather than evidence that the counter is
    /// nailed high.
    #[test]
    fn relevance_funnel_counts_what_the_policy_saw() {
        use crate::live_instruments::{LiveInstruments, Sampled, install, instrument};

        // A test arm, not a shipped one: the shipped thresholds require a
        // two-thousand-term ground set and a generation-2 pool before the
        // selection point is reached at all.
        let reaching = RelevancePolicy {
            name: "test-reaching",
            rank_by_residual: true,
            max_residual_width: 1,
            evict_entailed: false,
            criterion: RelevanceCriterion::EqualityOnly,
            throttle_min_ground: 0,
            round_admission_cap: 1,
            eager_generation_max: 0,
        };

        let read = |policy: RelevancePolicy| {
            let board = LiveInstruments::new();
            let _board_guard = install(&board);
            let _policy_guard = RelevancePolicyGuard::set(policy);
            let mut arena = TermArena::new();
            let assertions = relevance_fixture(&mut arena);
            let result = prove_quantified_unsat_via_egraph(
                &mut arena,
                &assertions,
                &SolverConfig::default(),
            )
            .expect("the fixture is a well-formed quantified query");
            let sample = board
                .sample::<RelevanceFunnel>(instrument::QINST_RELEVANCE)
                .expect("the loop publishes its funnel on every round and at every exit");
            assert_eq!(sample.value.policy, policy.name);
            assert!(matches!(
                sample.sampled,
                Sampled::InFlight | Sampled::Complete
            ));
            (result, sample.value)
        };

        let (shipped_result, shipped_funnel) = read(RelevancePolicy::SHIPPED);
        let (reaching_result, reaching_funnel) = read(reaching);

        // The verdict is the control, not the finding: this query is
        // satisfiable, so no arm may refute it and the counters are the only
        // thing that moves.
        assert!(
            !matches!(shipped_result, CheckResult::Unsat),
            "the fixture is satisfiable"
        );
        assert!(
            !matches!(reaching_result, CheckResult::Unsat),
            "a selection policy must not manufacture a refutation"
        );

        assert_eq!(
            shipped_funnel.scored, 0,
            "the shipped arm has no selection point to reach on a six-term ground set"
        );
        assert_eq!(shipped_funnel.declined_wide, 0);
        assert_eq!(shipped_funnel.declined_tautology, 0);

        assert!(
            reaching_funnel.scored > 0,
            "the policy must have SEEN candidates: {reaching_funnel:?}"
        );
        assert!(
            reaching_funnel.declined_wide > 0,
            "the policy must have REJECTED candidates it saw: {reaching_funnel:?}"
        );
        assert!(
            reaching_funnel.residual_min >= 2,
            "every scored candidate here is two facts from a conflict: {reaching_funnel:?}"
        );
        assert!(
            reaching_funnel.declined_tautology > 0,
            "the fixture's second universal instantiates to a clause the shipped \
             classifier cannot value but the congruence already makes true; the \
             width score is what finds it: {reaching_funnel:?}"
        );
        assert!(
            reaching_funnel.reordered_rounds > 0,
            "declining candidates must change the admitted slice: {reaching_funnel:?}"
        );
    }

    /// The criterion axis, measured on the one thing it is supposed to change:
    /// a predicate atom. `EqualityOnly` has no opinion about `p(b)` even when
    /// the ground set asserts `p(a)` and `a = b`; `BooleanUnits` values it
    /// `True` by congruence, which is what makes the clause carrying it
    /// judgeable at all.
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn boolean_units_value_the_atoms_the_equality_criterion_cannot() {
        let mut arena = TermArena::new();
        let carrier = arena.declare_uninterpreted_sort("UnitS");
        let sort = Sort::Uninterpreted(carrier);
        let predicate = arena.declare_fun("unit_p", &[sort], Sort::Bool).unwrap();
        let other = arena.declare_fun("unit_q", &[sort], Sort::Bool).unwrap();
        let a_symbol = arena.declare("unit_a", sort).unwrap();
        let a = arena.var(a_symbol);
        let b_symbol = arena.declare("unit_b", sort).unwrap();
        let b = arena.var(b_symbol);
        let c_symbol = arena.declare("unit_c", sort).unwrap();
        let c = arena.var(c_symbol);
        let p_a = arena.apply(predicate, &[a]).unwrap();
        let p_b = arena.apply(predicate, &[b]).unwrap();
        let q_c = arena.apply(other, &[c]).unwrap();
        let not_q_c = arena.not(q_c).unwrap();
        let a_eq_b = arena.eq(a, b).unwrap();

        let x = arena.declare("unit_x", sort).unwrap();
        let xv = arena.var(x);
        let body = arena.apply(predicate, &[xv]).unwrap();
        let universal = arena.forall(x, body).unwrap();

        // `p(a)` asserted, `a = b` asserted, `q(c)` asserted FALSE, and one
        // non-unit conjunct whose only job is to put `p(b)` in the e-graph.
        // That last part is not decoration: this valuation reads a congruence
        // CLASS, so like `IncrementalEmatchSession::equality` it has nothing to
        // say about a term the matcher has never seen — a limitation the two
        // criteria share and which is asserted below.
        let carrier_clause = arena.or(p_b, q_c).unwrap();
        let ground = vec![p_a, a_eq_b, not_q_c, carrier_clause];
        let mut matcher = IncrementalEmatchSession::new(&mut arena, &[universal]);
        matcher.extend_ground_with_derivations(&arena, &ground, &HashMap::new());

        let blind =
            BooleanUnitValuation::new(RelevanceCriterion::EqualityOnly, &arena, &matcher, &ground);
        let units =
            BooleanUnitValuation::new(RelevanceCriterion::BooleanUnits, &arena, &matcher, &ground);

        assert_eq!(
            blind.value(&matcher, p_a),
            LiteralValue::Undetermined,
            "the shipped criterion has no opinion about an atom the ground set ASSERTS"
        );
        assert_eq!(blind.value(&matcher, q_c), LiteralValue::Undetermined);
        assert_eq!(units.value(&matcher, p_a), LiteralValue::True);
        assert_eq!(
            units.value(&matcher, p_b),
            LiteralValue::True,
            "closed under congruence: `a = b` carries the value to `p(b)`"
        );
        assert_eq!(
            units.value(&matcher, q_c),
            LiteralValue::False,
            "a negated ground unit gives its atom the false value"
        );
        // The shared limitation, stated rather than assumed: a term outside the
        // matcher's e-graph has no class, so neither criterion can value it.
        let unseen_symbol = arena.declare("unit_unseen", sort).unwrap();
        let unseen = arena.var(unseen_symbol);
        let p_unseen = arena.apply(predicate, &[unseen]).unwrap();
        assert_eq!(
            units.value(&matcher, p_unseen),
            LiteralValue::Undetermined,
            "widening the criterion does not conjure a class for a term the \
             matcher has never seen"
        );

        // And the consequence for selection: a clause carrying `p(b)` is
        // unvaluable to one criterion and a tautology to the other.
        let a_eq_c = arena.eq(a, c).unwrap();
        let clause = arena.or(p_b, a_eq_c).unwrap();
        assert!(
            clause_is_unvaluable(&arena, clause, &mut |atom| blind.value(&matcher, atom)),
            "the shipped criterion cannot judge this clause at all"
        );
        assert!(
            !clause_is_unvaluable(&arena, clause, &mut |atom| units.value(&matcher, atom)),
            "the wider criterion can"
        );
        assert_eq!(
            clause_residual_width(
                &arena,
                clause,
                &mut |lhs, rhs| matcher.equality(lhs, rhs),
                &mut |atom| units.value(&matcher, atom)
            ),
            None,
            "and having judged it, declines it: `p(b)` is already true"
        );
    }

    /// The eviction sweep drops a retained instance the congruence has come to
    /// entail, and — the load-bearing half — leaves alone the one whose only
    /// justification is its own merge. Without the second restriction the sweep
    /// would delete real facts from the ground check.
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn eviction_drops_entailed_clauses_and_never_self_justified_equalities() {
        let mut arena = TermArena::new();
        let carrier = arena.declare_uninterpreted_sort("EvictS");
        let sort = Sort::Uninterpreted(carrier);
        let f = arena.declare_fun("evict_f", &[sort], sort).unwrap();
        let a_symbol = arena.declare("evict_a", sort).unwrap();
        let a = arena.var(a_symbol);
        let b_symbol = arena.declare("evict_b", sort).unwrap();
        let b = arena.var(b_symbol);
        let c_symbol = arena.declare("evict_c", sort).unwrap();
        let c = arena.var(c_symbol);
        let f_a = arena.apply(f, &[a]).unwrap();
        let f_b = arena.apply(f, &[b]).unwrap();
        let a_eq_b = arena.eq(a, b).unwrap();
        let f_a_eq_f_b = arena.eq(f_a, f_b).unwrap();
        let a_eq_c = arena.eq(a, c).unwrap();

        let x = arena.declare("evict_x", sort).unwrap();
        let xv = arena.var(x);
        let reflexive = arena.eq(xv, xv).unwrap();
        let universal = arena.forall(x, reflexive).unwrap();

        // `a = b` is a source fact, so the congruence merges it; `f(a) = f(b)`
        // then follows by congruence.
        let mut ground = vec![a_eq_b, f_a_eq_f_b, a_eq_c];
        let mut retained: HashMap<TermId, QuantifierGroundDerivation> = HashMap::new();
        for instance in [f_a_eq_f_b, a_eq_c] {
            retained.insert(
                instance,
                QuantifierGroundDerivation::Instance(QuantifierInstanceCertificate {
                    assertion: universal,
                    bindings: vec![a],
                    instance,
                }),
            );
        }
        let mut matcher = IncrementalEmatchSession::new(&mut arena, &[universal]);
        matcher.extend_ground_with_derivations(&arena, &ground, &retained);

        let mut funnel = RelevanceFunnel::default();
        evict_entailed_instances(&arena, &matcher, &mut ground, &mut retained, &mut funnel);

        // Both retained instances ARE top-level positive equalities, so both are
        // ineligible and the sweep must not have looked at either.
        assert_eq!(
            funnel.evict_scanned, 0,
            "a top-level positive equality merges itself and can never be judged \
             entailed by the rest"
        );
        assert_eq!(funnel.evicted, 0);
        assert_eq!(
            ground,
            vec![a_eq_b, f_a_eq_f_b, a_eq_c],
            "nothing may be dropped"
        );

        // A clause that contributes no merge and that the congruence entails: it
        // is eligible, and it goes.
        let disjunct = arena.or(f_a_eq_f_b, a_eq_c).unwrap();
        ground.push(disjunct);
        retained.insert(
            disjunct,
            QuantifierGroundDerivation::Instance(QuantifierInstanceCertificate {
                assertion: universal,
                bindings: vec![a],
                instance: disjunct,
            }),
        );
        matcher.extend_ground_with_derivations(&arena, &ground, &retained);
        evict_entailed_instances(&arena, &matcher, &mut ground, &mut retained, &mut funnel);
        assert_eq!(
            funnel.evict_scanned, 1,
            "exactly the one eligible clause is examined"
        );
        assert_eq!(funnel.evicted, 1, "and it is entailed, so it goes");
        assert!(!ground.contains(&disjunct));
        assert!(!retained.contains_key(&disjunct));
        assert!(
            ground.contains(&a_eq_b) && ground.contains(&f_a_eq_f_b) && ground.contains(&a_eq_c),
            "the facts that justified the eviction must all still be asserted"
        );
    }

    #[test]
    fn nested_ground_budget_guards_restore_the_enclosing_arm() {
        let outer = GroundBudget::from_ceiling("outer", 512);
        let _outer_guard = GroundBudgetGuard::set(outer);
        {
            let _inner = GroundBudgetGuard::set(GroundBudget::from_ceiling("inner", 64));
            assert_eq!(ground_budget().ceiling, 64);
        }
        assert_eq!(ground_budget(), outer);
    }

    /// A quantifier-free formula whose arena representation is a *shared chain*:
    /// each level is `or(prev, prev)`, so the DAG has `depth + 1` nodes while its
    /// tree unfolding has `2^depth` leaves.
    ///
    /// `collect_nested_registrations` is indexed by argument *position*, so it
    /// cannot memoize on the term alone — it walks occurrences. Its guard is that
    /// it refuses to enter a subterm containing no `Forall`, which is what keeps
    /// this shape linear. Delete the guard and this walk makes 2^60 calls.
    fn shared_boolean_chain(arena: &mut TermArena, depth: usize) -> TermId {
        let flag = arena.declare("shared_chain_flag", Sort::Bool).unwrap();
        let mut term = arena.var(flag);
        for _ in 0..depth {
            term = arena.or(term, term).unwrap();
        }
        term
    }

    /// Runs `body` on a worker thread and fails — rather than hanging the suite —
    /// if it has not returned within `cap`. A blowup here is a non-terminating
    /// walk at flat memory, so the abandoned thread costs a core, not the box.
    fn returns_within<T: Send + 'static>(
        cap: Duration,
        body: impl FnOnce() -> T + Send + 'static,
    ) -> T {
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let _ = tx.send(body());
        });
        rx.recv_timeout(cap)
            .expect("walk did not return within the cap (exponential DAG unfolding?)")
    }

    /// The DAG-sharing guard in `collect_nested_registrations`: a quantifier-free
    /// leaf must cost one visit per *node*, not one per *path*.
    #[test]
    fn nested_registration_scan_does_not_unfold_a_shared_dag() {
        let found = returns_within(Duration::from_secs(30), || {
            let mut arena = TermArena::new();
            // 2^60 tree leaves over 61 DAG nodes: unreachable without the guard,
            // instant with it.
            let term = shared_boolean_chain(&mut arena, 60);
            let mut found = Vec::new();
            collect_nested_registrations(
                &mut arena,
                term,
                &mut Vec::new(),
                term,
                &mut Vec::new(),
                Some(true),
                &mut found,
            );
            found.len()
        });
        assert_eq!(found, 0, "a quantifier-free leaf registers nothing");
    }

    /// The guard must not cost the registrations it is guarding: a universal
    /// under a disjunction is still registered, with its positive context.
    #[test]
    fn nested_registration_scan_still_registers_a_disjunctive_universal() {
        let mut arena = TermArena::new();
        let carrier = arena.declare_uninterpreted_sort("NrsS");
        let sort = Sort::Uninterpreted(carrier);
        let predicate = arena.declare_fun("nrs_p", &[sort], Sort::Bool).unwrap();
        let binder = arena.declare("nrs_x", sort).unwrap();
        let xv = arena.var(binder);
        let p_x = arena.apply(predicate, &[xv]).unwrap();
        let universal = arena.forall(binder, p_x).unwrap();
        let side = arena.declare("nrs_a", Sort::Bool).unwrap();
        let side_var = arena.var(side);
        let leaf = arena.or(side_var, universal).unwrap();

        let mut found = Vec::new();
        collect_nested_registrations(
            &mut arena,
            leaf,
            &mut Vec::new(),
            leaf,
            &mut Vec::new(),
            Some(true),
            &mut found,
        );
        assert_eq!(found.len(), 1, "the disjunctive universal is registered");
        let context = found[0]
            .context
            .as_ref()
            .expect("a universal under `or` sits at a positive position");
        assert_eq!(context.owner, leaf);
        assert_eq!(context.path, vec![1], "second argument of the `or`");
    }

    /// The term-starved class in miniature: `∀x:S. p(f(x))` against
    /// `∀y:T. ¬p(y)` with the only S-sorted constants living in a ground
    /// disequality. No application term exists anywhere in the ground set, so
    /// matching alone reaches an immediate fixpoint; term invention must
    /// build `f(d)` (and the trigger instance over it) for the refutation.
    #[test]
    fn term_invention_refutes_a_term_starved_contradiction() {
        let mut arena = TermArena::new();
        let carrier_s = arena.declare_uninterpreted_sort("TiS");
        let carrier_t = arena.declare_uninterpreted_sort("TiT");
        let sort_s = Sort::Uninterpreted(carrier_s);
        let sort_t = Sort::Uninterpreted(carrier_t);
        let image_fn = arena.declare_fun("ti_f", &[sort_s], sort_t).unwrap();
        let predicate = arena.declare_fun("ti_p", &[sort_t], Sort::Bool).unwrap();
        let left_const = arena.declare("ti_d", sort_s).unwrap();
        let right_const = arena.declare("ti_e", sort_s).unwrap();

        let binder_x = arena.declare("ti_x", sort_s).unwrap();
        let xv = arena.var(binder_x);
        let f_x = arena.apply(image_fn, &[xv]).unwrap();
        let p_f_x = arena.apply(predicate, &[f_x]).unwrap();
        let all_imaged = arena.forall(binder_x, p_f_x).unwrap();

        let binder_y = arena.declare("ti_y", sort_t).unwrap();
        let yv = arena.var(binder_y);
        let p_y = arena.apply(predicate, &[yv]).unwrap();
        let not_p_y = arena.not(p_y).unwrap();
        let none_p = arena.forall(binder_y, not_p_y).unwrap();

        let dv = arena.var(left_const);
        let ev = arena.var(right_const);
        let d_eq_e = arena.eq(dv, ev).unwrap();
        let ground = arena.not(d_eq_e).unwrap();

        let assertions = vec![all_imaged, none_p, ground];
        let config = SolverConfig::new().with_timeout(Duration::from_secs(10));
        assert!(matches!(
            prove_quantified_unsat_via_egraph(&mut arena, &assertions, &config).unwrap(),
            CheckResult::Unsat
        ));
    }

    /// Skolem-seeded variant: the only constant of the binder sort occurs
    /// INSIDE a universal body (the position a Skolem constant lands in after
    /// skolemization), never in any ground assertion. Invention must collect
    /// it from the body and still build the refuting terms.
    #[test]
    fn term_invention_seeds_constants_from_universal_bodies() {
        let mut arena = TermArena::new();
        let carrier_s = arena.declare_uninterpreted_sort("TiBodyS");
        let carrier_t = arena.declare_uninterpreted_sort("TiBodyT");
        let sort_s = Sort::Uninterpreted(carrier_s);
        let sort_t = Sort::Uninterpreted(carrier_t);
        let image_fn = arena.declare_fun("tib_f", &[sort_s], sort_t).unwrap();
        let predicate = arena.declare_fun("tib_p", &[sort_t], Sort::Bool).unwrap();
        let skolem = arena.declare("tib_sk", sort_s).unwrap();

        let binder_x = arena.declare("tib_x", sort_s).unwrap();
        let xv = arena.var(binder_x);
        let f_x = arena.apply(image_fn, &[xv]).unwrap();
        let p_f_x = arena.apply(predicate, &[f_x]).unwrap();
        let all_imaged = arena.forall(binder_x, p_f_x).unwrap();

        // `∀y:T. ¬p(y) ∨ ¬(y = f(sk))` — unsat against the first universal at
        // y := f(sk); the constant `sk` occurs only here, under the binder.
        let binder_y = arena.declare("tib_y", sort_t).unwrap();
        let yv = arena.var(binder_y);
        let p_y = arena.apply(predicate, &[yv]).unwrap();
        let not_p_y = arena.not(p_y).unwrap();
        let sk = arena.var(skolem);
        let f_sk = arena.apply(image_fn, &[sk]).unwrap();
        let y_is_witness = arena.eq(yv, f_sk).unwrap();
        let y_not_witness = arena.not(y_is_witness).unwrap();
        let clause = arena.or(not_p_y, y_not_witness).unwrap();
        let none_witnessed = arena.forall(binder_y, clause).unwrap();

        let assertions = vec![all_imaged, none_witnessed];
        let config = SolverConfig::new().with_timeout(Duration::from_secs(10));
        assert!(matches!(
            prove_quantified_unsat_via_egraph(&mut arena, &assertions, &config).unwrap(),
            CheckResult::Unsat
        ));
    }

    /// Soundness control: invention on a satisfiable query must never
    /// manufacture a refutation — the invented terms are nodes, not facts.
    #[test]
    fn term_invention_never_refutes_a_satisfiable_query() {
        let mut arena = TermArena::new();
        let carrier_s = arena.declare_uninterpreted_sort("TiSatS");
        let carrier_t = arena.declare_uninterpreted_sort("TiSatT");
        let sort_s = Sort::Uninterpreted(carrier_s);
        let sort_t = Sort::Uninterpreted(carrier_t);
        let image_fn = arena.declare_fun("tis_f", &[sort_s], sort_t).unwrap();
        let predicate = arena.declare_fun("tis_p", &[sort_t], Sort::Bool).unwrap();
        let control_pred = arena.declare_fun("tis_q", &[sort_s], Sort::Bool).unwrap();
        let left_const = arena.declare("tis_d", sort_s).unwrap();

        let binder_x = arena.declare("tis_x", sort_s).unwrap();
        let xv = arena.var(binder_x);
        let f_x = arena.apply(image_fn, &[xv]).unwrap();
        let p_f_x = arena.apply(predicate, &[f_x]).unwrap();
        let all_imaged = arena.forall(binder_x, p_f_x).unwrap();

        let dv = arena.var(left_const);
        let q_d = arena.apply(control_pred, &[dv]).unwrap();
        let ground = arena.not(q_d).unwrap();

        let assertions = vec![all_imaged, ground];
        let config = SolverConfig::new().with_timeout(Duration::from_secs(10));
        assert!(!matches!(
            prove_quantified_unsat_via_egraph(&mut arena, &assertions, &config).unwrap(),
            CheckResult::Unsat
        ));
    }

    #[test]
    fn chained_integer_recurrence_reaches_its_ground_base() {
        let mut arena = TermArena::new();
        let function = arena.declare_fun("f", &[Sort::Int], Sort::Int).unwrap();
        let zero = arena.int_const(0);
        let one = arena.int_const(1);
        let twenty = arena.int_const(20);
        let minus_thousand = arena.int_const(-1000);

        let f_zero = arena.apply(function, &[zero]).unwrap();
        let base = arena.eq(f_zero, one).unwrap();
        let x = arena.declare("x", Sort::Int).unwrap();
        let xv = arena.var(x);
        let positive = arena.int_gt(xv, zero).unwrap();
        let predecessor = arena.int_sub(xv, one).unwrap();
        let f_predecessor = arena.apply(function, &[predecessor]).unwrap();
        let recurrence_value = arena.int_mul(minus_thousand, f_predecessor).unwrap();
        let f_x = arena.apply(function, &[xv]).unwrap();
        let recurrence = arena.eq(f_x, recurrence_value).unwrap();
        let guarded = arena.implies(positive, recurrence).unwrap();
        let universal = arena.forall(x, guarded).unwrap();
        let f_twenty = arena.apply(function, &[twenty]).unwrap();
        let negative_twentieth = arena.int_lt(f_twenty, zero).unwrap();

        assert!(predecessor_recurrence_sign_refutation(
            &arena,
            &[base, negative_twentieth],
            universal,
        ));
        let positive_twentieth = arena.int_gt(f_twenty, zero).unwrap();
        assert!(
            !predecessor_recurrence_sign_refutation(&arena, &[base, positive_twentieth], universal,),
            "the expected positive sign is satisfiable and must not be refuted"
        );
        let nineteen = arena.int_const(19);
        let f_nineteen = arena.apply(function, &[nineteen]).unwrap();
        let negative_nineteenth = arena.int_lt(f_nineteen, zero).unwrap();
        assert!(
            !predecessor_recurrence_sign_refutation(
                &arena,
                &[base, negative_nineteenth],
                universal,
            ),
            "the expected negative sign at an odd index must remain satisfiable"
        );
        let sixty_five = arena.int_const(65);
        let f_sixty_five = arena.apply(function, &[sixty_five]).unwrap();
        let positive_sixty_fifth = arena.int_gt(f_sixty_five, zero).unwrap();
        assert!(
            !predecessor_recurrence_sign_refutation(
                &arena,
                &[base, positive_sixty_fifth],
                universal,
            ),
            "indices beyond the deterministic checker cap must decline"
        );
        let config = SolverConfig::new().with_timeout(Duration::from_secs(10));
        let result = prove_quantified_unsat_via_egraph(
            &mut arena,
            &[base, universal, negative_twentieth],
            &config,
        )
        .unwrap();
        assert_eq!(
            result,
            CheckResult::Unsat,
            "twenty deterministic predecessor instances reach f(0) and refute the sign"
        );
    }

    /// Builds a `k`-step successor chain over an uninterpreted sort:
    /// `p(a)`, `∀x. p(x) → p(g(x))`, and a claim about `p(gᵏ(a))`.
    ///
    /// Each e-matching round can extend the chain by exactly one link — round 1
    /// matches `p(a)` and admits `p(a) → p(g(a))`, round 2 matches the `p(g(a))`
    /// that produced, and so on — so `k` is literally the number of rounds the
    /// loop needs, and the ROUND ceiling is what decides whether it gets them.
    ///
    /// It is uninterpreted on purpose. The predecessor-recurrence fixture in
    /// this module looks like the same shape and is **not** usable here: it is
    /// refuted by `predecessor_recurrence_sign_refutation`, a deterministic
    /// arithmetic fast path that runs BEFORE the loop, so a 2-round ceiling
    /// still returns `Unsat` on it and a test built on it would have pinned the
    /// fast path while claiming to pin the ceiling. Measured, not assumed — it
    /// is how the first version of the test below failed.
    ///
    /// `refutable` selects the `unsat` claim (`¬p(gᵏ(a))`, which the chain
    /// contradicts) or a satisfiable one over a second, unconstrained predicate.
    fn successor_chain_assertions(
        arena: &mut TermArena,
        prefix: &str,
        k: usize,
        refutable: bool,
    ) -> Vec<TermId> {
        let carrier = arena.declare_uninterpreted_sort(&format!("{prefix}S"));
        let sort = Sort::Uninterpreted(carrier);
        let step = arena
            .declare_fun(&format!("{prefix}_g"), &[sort], sort)
            .unwrap();
        let holds = arena
            .declare_fun(&format!("{prefix}_p"), &[sort], Sort::Bool)
            .unwrap();
        let seed = arena.declare(&format!("{prefix}_a"), sort).unwrap();
        let seed_term = arena.var(seed);

        let base = arena.apply(holds, &[seed_term]).unwrap();

        let binder = arena.declare(&format!("{prefix}_x"), sort).unwrap();
        let bound = arena.var(binder);
        let p_x = arena.apply(holds, &[bound]).unwrap();
        let g_x = arena.apply(step, &[bound]).unwrap();
        let p_g_x = arena.apply(holds, &[g_x]).unwrap();
        let body = arena.implies(p_x, p_g_x).unwrap();
        let universal = arena.forall(binder, body).unwrap();

        let mut tip = seed_term;
        for _ in 0..k {
            tip = arena.apply(step, &[tip]).unwrap();
        }
        let claim = if refutable {
            let p_tip = arena.apply(holds, &[tip]).unwrap();
            arena.not(p_tip).unwrap()
        } else {
            // Satisfiable: a SECOND predicate nothing constrains, applied to
            // the same chain tip. The chain still drives the loop for k rounds,
            // so the arms below exercise the same work -- a satisfiable fixture
            // the loop finishes in one round would make the test vacuous.
            let other = arena
                .declare_fun(&format!("{prefix}_q"), &[sort], Sort::Bool)
                .unwrap();
            let q_tip = arena.apply(other, &[tip]).unwrap();
            arena.not(q_tip).unwrap()
        };
        vec![base, universal, claim]
    }

    /// SOUNDNESS-NEGATIVE. No round-ceiling arm may refute a SATISFIABLE
    /// quantified query.
    ///
    /// This is the failure mode a round lever owns: an instantiation loop that
    /// admitted an instance it had not checked would produce a wrong `unsat`,
    /// and more rounds is exactly the condition under which it would surface.
    /// The arms bracket the shipped ceiling on BOTH sides — a truncating `1`
    /// and `2`, the shipped `512`, and an `8192` eight times past it — because
    /// a soundness test that only raises the bound cannot see a defect that
    /// needs the loop to stop early, and one that only lowers it cannot see the
    /// one that needs it to run long.
    ///
    /// The ceiling is moved through [`RoundCeilingGuard`] rather than the
    /// environment: the process arm resolves once in a `OnceLock`, so an
    /// environment-based version of this test would measure whichever arm the
    /// suite's process started with and pass for the wrong reason.
    #[test]
    fn no_round_ceiling_arm_refutes_a_satisfiable_query() {
        for ceiling in [1usize, 2, 8, 512, 8_192] {
            let mut arena = TermArena::new();
            let assertions = successor_chain_assertions(&mut arena, "rcsat", 6, false);
            let config = SolverConfig::new().with_timeout(Duration::from_secs(10));
            let _guard = RoundCeilingGuard::set(ceiling);
            let result =
                prove_quantified_unsat_via_egraph(&mut arena, &assertions, &config).unwrap();
            assert!(
                !matches!(result, CheckResult::Unsat),
                "round ceiling {ceiling} refuted a satisfiable query: {result:?}"
            );
        }
    }

    /// The round ceiling is a REAL bound, and the exit it produces is reported
    /// as a round budget and as nothing else.
    ///
    /// Without this the whole lever could be inert — an accessor nothing reads
    /// would leave the loop on the compiled `512` and every arm would agree,
    /// which is indistinguishable from "the ceiling does not matter". A
    /// six-link chain needs six rounds, so a ceiling of 2 must NOT refute it
    /// and the shipped ceiling must.
    ///
    /// It is also the only test that pins the ROUND wording to the exit that
    /// earns it, from BEHAVIOUR rather than from the enum: a loop truncated by
    /// the ceiling says `round budget`, and the same query at the shipped
    /// ceiling does not say it at all — it decides.
    #[test]
    fn a_truncating_round_ceiling_declines_and_says_round_budget() {
        let config = SolverConfig::new().with_timeout(Duration::from_secs(10));

        // The CONTROL runs FIRST, before any guard is constructed: without it
        // the assertion below passes for a loop that declines everything, and
        // running it after the guarded block would make a guard whose `Drop`
        // failed to restore break this test too — two tests dying for one
        // defect, and neither of them for the scoping one.
        let mut arena = TermArena::new();
        let assertions = successor_chain_assertions(&mut arena, "rcfull", 6, true);
        let full = prove_quantified_unsat_via_egraph(&mut arena, &assertions, &config).unwrap();
        assert_eq!(
            full,
            CheckResult::Unsat,
            "the shipped ceiling walks the whole chain and refutes it"
        );

        let mut arena = TermArena::new();
        let assertions = successor_chain_assertions(&mut arena, "rctrunc", 6, true);
        let truncated = {
            let _guard = RoundCeilingGuard::set(2);
            prove_quantified_unsat_via_egraph(&mut arena, &assertions, &config).unwrap()
        };
        let CheckResult::Unknown(reason) = &truncated else {
            panic!("a 2-round ceiling cannot walk a 6-link chain, got {truncated:?}");
        };
        assert_eq!(
            reason.detail,
            InstantiationLoopExit::RoundCeiling.detail(2),
            "a loop the ceiling truncated must report the round budget"
        );
    }

    /// END TO END: a query whose e-graph is EMPTY reports a FIXPOINT, not a
    /// round budget.
    ///
    /// This is the shape the whole 177-file family turned out to have. 103 of
    /// the 117 pinned LRA rows fixpoint at round 0 with `ground=0` — a
    /// quantifier prefix over Reals with no free constant, so there is not one
    /// ground term for a trigger to match. Under the merged give-up string
    /// those rows read as "did not refute within the round budget" while the
    /// ceiling of 512 was never approached.
    ///
    /// It is the only test that reaches the `Fixpoint` arm through the LOOP
    /// rather than through `InstantiationLoopExit::detail` directly, so it is
    /// what dies if the break stops recording its exit.
    #[test]
    fn an_empty_egraph_reports_fixpoint_not_a_round_budget() {
        let mut arena = TermArena::new();
        // `∀x. x < x + 1` over the reals, asserted alone: valid, nothing
        // ground, nothing to match. The loop must say so rather than blame a
        // round count.
        let binder = arena.declare("fpx", Sort::Real).unwrap();
        let bound = arena.var(binder);
        let one = arena.real_const(axeyum_ir::Rational::integer(1));
        let successor = arena.real_add(bound, one).unwrap();
        let body = arena.real_lt(bound, successor).unwrap();
        let universal = arena.forall(binder, body).unwrap();

        let config = SolverConfig::new().with_timeout(Duration::from_secs(10));
        let result = prove_quantified_unsat_via_egraph(&mut arena, &[universal], &config).unwrap();
        let CheckResult::Unknown(reason) = &result else {
            panic!("a satisfiable term-starved universal must not be refuted: {result:?}");
        };
        // The expectation is DERIVED from the authority, not written as a
        // literal: this test's job is that the loop RECORDED a fixpoint, and
        // `only_the_round_ceiling_exit_claims_a_round_budget` is what owns the
        // wording. Spelling the string here would make both tests die for
        // either defect and neither of them die for only one — measured, in the
        // mutation control: with a literal, the wording mutation killed two.
        //
        // The round count is not pinned because it is not this test's subject;
        // the plausible band is small and derived the same way.
        let expected: Vec<String> = (0..=8)
            .map(|rounds| InstantiationLoopExit::Fixpoint.detail(rounds))
            .collect();
        assert!(
            expected.contains(&reason.detail),
            "the loop must record a FIXPOINT exit on an empty e-graph; it said: {}",
            reason.detail
        );
    }

    /// The guard is scoped: an arm set inside a block does not leak past it.
    ///
    /// A leak would silently re-arm every later query in the process, which is
    /// how an A/B measures arm B twice.
    #[test]
    fn round_ceiling_guard_is_scoped_and_nests() {
        let outside = instantiation_round_ceiling();
        {
            let _outer = RoundCeilingGuard::set(4);
            assert_eq!(instantiation_round_ceiling(), 4);
            {
                let _inner = RoundCeilingGuard::set(9);
                assert_eq!(instantiation_round_ceiling(), 9);
            }
            assert_eq!(
                instantiation_round_ceiling(),
                4,
                "a nested guard must restore the ENCLOSING arm, not the process default"
            );
        }
        assert_eq!(instantiation_round_ceiling(), outside);
    }

    #[test]
    fn expired_online_deadline_declines_before_encoding() {
        let mut arena = TermArena::new();
        let value = arena.int_var("expired_online_value").unwrap();
        let zero = arena.int_const(0);
        let equality = arena.eq(value, zero).unwrap();
        let deadline = Instant::now()
            .checked_sub(std::time::Duration::from_millis(1))
            .unwrap();

        assert!(OnlineQuantifierClauseSession::new(&arena, &[equality], Some(deadline)).is_none());
    }

    /// Builds `∀x. (= (f x) c)` and ground terms mentioning `f(a)`, `f(b)`.
    #[allow(clippy::many_single_char_names, clippy::too_many_lines)]
    fn setup() -> (
        TermArena,
        TermId,
        [TermId; 2],
        TermId,
        TermId,
        FuncId,
        SymbolId,
    ) {
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let f = arena.declare_fun("f", &[sort], sort).unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let fb = arena.apply(f, &[b]).unwrap();
        let c = arena.bv_const(8, 5).unwrap();
        // A ground assertion that contains f(a) and f(b).
        let sum = arena.bv_add(fa, fb).unwrap();
        let zero = arena.bv_const(8, 0).unwrap();
        let ground0 = arena.eq(sum, zero).unwrap();

        // Body referencing the bound variable: (= (f x) c).
        let x = arena.declare("x", sort).unwrap();
        let xv = arena.var(x);
        let fx = arena.apply(f, &[xv]).unwrap();
        let body = arena.eq(fx, c).unwrap();
        let forall = arena.forall(x, body).unwrap();

        (arena, forall, [a, b], c, ground0, f, x)
    }

    fn shared_match_stress(
        ground_terms: usize,
        quantifier_count: usize,
    ) -> (TermArena, Vec<TermId>, Vec<TermId>) {
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(16);
        let function = arena.declare_fun("shared_f", &[sort], sort).unwrap();
        let zero = arena.bv_const(16, 0).unwrap();
        let mut ground = Vec::with_capacity(ground_terms);
        for index in 0..ground_terms {
            let argument = arena.bv_var(&format!("shared_a_{index}"), 16).unwrap();
            let application = arena.apply(function, &[argument]).unwrap();
            let equality = arena.eq(application, zero).unwrap();
            ground.push(arena.not(equality).unwrap());
        }

        let mut foralls = Vec::with_capacity(quantifier_count);
        for index in 0..quantifier_count {
            let variable = arena.declare(&format!("shared_x_{index}"), sort).unwrap();
            let variable_term = arena.var(variable);
            let application = arena.apply(function, &[variable_term]).unwrap();
            let value = arena.bv_const(16, index as u128).unwrap();
            let body = arena.eq(application, value).unwrap();
            foralls.push(arena.forall(variable, body).unwrap());
        }
        (arena, ground, foralls)
    }

    fn unrelated_root_stress(
        pattern_count: usize,
        terms_per_pattern: usize,
    ) -> (TermArena, Vec<TermId>, Vec<TermId>, TermId) {
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(16);
        let zero = arena.bv_const(16, 0).unwrap();
        let mut ground = Vec::with_capacity(pattern_count * terms_per_pattern);
        let mut foralls = Vec::with_capacity(pattern_count);
        let mut appended = None;

        for pattern_index in 0..pattern_count {
            let function = arena
                .declare_fun(&format!("queued_f_{pattern_index}"), &[sort], sort)
                .unwrap();
            for term_index in 0..=terms_per_pattern {
                let argument = arena
                    .bv_var(&format!("queued_a_{pattern_index}_{term_index}"), 16)
                    .unwrap();
                let application = arena.apply(function, &[argument]).unwrap();
                let equality = arena.eq(application, zero).unwrap();
                let disequality = arena.not(equality).unwrap();
                if pattern_index == 0 && term_index == terms_per_pattern {
                    appended = Some(disequality);
                } else if term_index < terms_per_pattern {
                    ground.push(disequality);
                }
            }

            let variable = arena
                .declare(&format!("queued_x_{pattern_index}"), sort)
                .unwrap();
            let variable_term = arena.var(variable);
            let application = arena.apply(function, &[variable_term]).unwrap();
            let body = arena.eq(application, zero).unwrap();
            foralls.push(arena.forall(variable, body).unwrap());
        }

        (
            arena,
            ground,
            foralls,
            appended.expect("the first root has one append-only term"),
        )
    }

    fn merge_root_stress(
        pattern_count: usize,
        terms_per_pattern: usize,
    ) -> (TermArena, Vec<TermId>, Vec<TermId>, TermId) {
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(16);
        let zero = arena.bv_const(16, 0).unwrap();
        let mut ground = Vec::with_capacity(pattern_count * terms_per_pattern);
        let mut foralls = Vec::with_capacity(pattern_count);
        let mut merge_equality = None;

        for pattern_index in 0..pattern_count {
            let function = arena
                .declare_fun(&format!("merge_f_{pattern_index}"), &[sort, sort], sort)
                .unwrap();
            for term_index in 0..terms_per_pattern {
                let left = arena
                    .bv_var(&format!("merge_a_{pattern_index}_{term_index}"), 16)
                    .unwrap();
                let right = arena
                    .bv_var(&format!("merge_b_{pattern_index}_{term_index}"), 16)
                    .unwrap();
                let application = arena.apply(function, &[left, right]).unwrap();
                let equality = arena.eq(application, zero).unwrap();
                ground.push(arena.not(equality).unwrap());
                if pattern_index == 0 && term_index == 0 {
                    merge_equality = Some(arena.eq(left, right).unwrap());
                }
            }

            let variable = arena
                .declare(&format!("merge_x_{pattern_index}"), sort)
                .unwrap();
            let variable_term = arena.var(variable);
            let application = arena
                .apply(function, &[variable_term, variable_term])
                .unwrap();
            let body = arena.eq(application, zero).unwrap();
            foralls.push(arena.forall(variable, body).unwrap());
        }

        (
            arena,
            ground,
            foralls,
            merge_equality.expect("the first root has one merge equality"),
        )
    }

    fn shared_root_path_stress(
        pattern_count: usize,
        terms_per_pattern: usize,
    ) -> (TermArena, Vec<TermId>, Vec<TermId>, TermId) {
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(16);
        let zero = arena.bv_const(16, 0).unwrap();
        let outer = arena.declare_fun("path_outer", &[sort], sort).unwrap();
        let mut ground = Vec::with_capacity(pattern_count * terms_per_pattern);
        let mut foralls = Vec::with_capacity(pattern_count);
        let mut merge_equality = None;

        for pattern_index in 0..pattern_count {
            let inner = arena
                .declare_fun(&format!("path_inner_{pattern_index}"), &[sort, sort], sort)
                .unwrap();
            for term_index in 0..terms_per_pattern {
                let left = arena
                    .bv_var(&format!("path_a_{pattern_index}_{term_index}"), 16)
                    .unwrap();
                let right = arena
                    .bv_var(&format!("path_b_{pattern_index}_{term_index}"), 16)
                    .unwrap();
                let inner_application = arena.apply(inner, &[left, right]).unwrap();
                let outer_application = arena.apply(outer, &[inner_application]).unwrap();
                let equality = arena.eq(outer_application, zero).unwrap();
                ground.push(arena.not(equality).unwrap());
                if pattern_index == 0 && term_index == 0 {
                    merge_equality = Some(arena.eq(left, right).unwrap());
                }
            }

            let variable = arena
                .declare(&format!("path_x_{pattern_index}"), sort)
                .unwrap();
            let variable_term = arena.var(variable);
            let inner_application = arena.apply(inner, &[variable_term, variable_term]).unwrap();
            let outer_application = arena.apply(outer, &[inner_application]).unwrap();
            let body = arena.eq(outer_application, zero).unwrap();
            foralls.push(arena.forall(variable, body).unwrap());
        }

        (
            arena,
            ground,
            foralls,
            merge_equality.expect("the first nested path has one merge equality"),
        )
    }

    fn path_filter_matrix_stress(
        label_count: usize,
        constant_count: usize,
        terms_per_pattern: usize,
    ) -> (TermArena, Vec<TermId>, Vec<TermId>, TermId) {
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(16);
        let zero = arena.bv_const(16, 0).unwrap();
        let outer = arena
            .declare_fun("filter_outer", &[sort, sort], sort)
            .unwrap();
        let constants: Vec<TermId> = (0..constant_count)
            .map(|index| arena.bv_var(&format!("filter_c_{index}"), 16).unwrap())
            .collect();
        let inner_functions: Vec<FuncId> = (0..label_count)
            .map(|index| {
                arena
                    .declare_fun(&format!("filter_inner_{index}"), &[sort], sort)
                    .unwrap()
            })
            .collect();

        let pattern_count = label_count * constant_count;
        let mut ground = Vec::with_capacity(pattern_count * terms_per_pattern + label_count);
        let mut merge_left = None;
        for label_index in 0..label_count {
            for (constant_index, &constant) in constants.iter().enumerate() {
                for term_index in 0..terms_per_pattern {
                    let argument = arena
                        .bv_var(
                            &format!("filter_b_{label_index}_{constant_index}_{term_index}"),
                            16,
                        )
                        .unwrap();
                    let application = arena.apply(outer, &[argument, constant]).unwrap();
                    let equality = arena.eq(application, zero).unwrap();
                    ground.push(arena.not(equality).unwrap());
                    if label_index == 0 && constant_index == 0 && term_index == 0 {
                        merge_left = Some(argument);
                    }
                }
            }
        }

        let mut merge_right = None;
        for (label_index, &inner) in inner_functions.iter().enumerate() {
            let argument = arena
                .bv_var(&format!("filter_anchor_{label_index}"), 16)
                .unwrap();
            let application = arena.apply(inner, &[argument]).unwrap();
            let equality = arena.eq(application, zero).unwrap();
            ground.push(arena.not(equality).unwrap());
            if label_index == 0 {
                merge_right = Some(application);
            }
        }

        let mut foralls = Vec::with_capacity(pattern_count);
        for (label_index, &inner) in inner_functions.iter().enumerate() {
            for (constant_index, &constant) in constants.iter().enumerate() {
                let variable = arena
                    .declare(&format!("filter_x_{label_index}_{constant_index}"), sort)
                    .unwrap();
                let variable_term = arena.var(variable);
                let inner_application = arena.apply(inner, &[variable_term]).unwrap();
                let outer_application = arena.apply(outer, &[inner_application, constant]).unwrap();
                let body = arena.eq(outer_application, zero).unwrap();
                foralls.push(arena.forall(variable, body).unwrap());
            }
        }

        let merge_equality = arena
            .eq(
                merge_left.expect("matrix has one outer argument"),
                merge_right.expect("matrix has one nested anchor"),
            )
            .unwrap();
        (arena, ground, foralls, merge_equality)
    }

    fn generation_delta_stress(applications: usize) -> (TermArena, Vec<TermId>, TermId, TermId) {
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(16);
        let zero = arena.bv_const(16, 0).unwrap();
        let constant = arena.bv_var("delta_constant", 16).unwrap();
        let inner = arena.declare_fun("delta_inner", &[sort], sort).unwrap();
        let outer = arena
            .declare_fun("delta_outer", &[sort, sort], sort)
            .unwrap();

        let mut ground = Vec::with_capacity(applications + 1);
        let mut merge_left = None;
        for index in 0..applications {
            let argument = arena
                .bv_var(&format!("delta_argument_{index}"), 16)
                .unwrap();
            let application = arena.apply(outer, &[argument, constant]).unwrap();
            let equality = arena.eq(application, zero).unwrap();
            ground.push(arena.not(equality).unwrap());
            if index == 0 {
                merge_left = Some(argument);
            }
        }
        let anchor = arena.bv_var("delta_anchor", 16).unwrap();
        let inner_anchor = arena.apply(inner, &[anchor]).unwrap();
        let inner_equality = arena.eq(inner_anchor, zero).unwrap();
        ground.push(arena.not(inner_equality).unwrap());

        let variable = arena.declare("delta_x", sort).unwrap();
        let variable_term = arena.var(variable);
        let inner_application = arena.apply(inner, &[variable_term]).unwrap();
        let outer_application = arena.apply(outer, &[inner_application, constant]).unwrap();
        let body = arena.eq(outer_application, zero).unwrap();
        let forall = arena.forall(variable, body).unwrap();
        let merge_equality = arena
            .eq(
                merge_left.expect("stress target has one outer argument"),
                inner_anchor,
            )
            .unwrap();
        (arena, ground, forall, merge_equality)
    }

    #[test]
    fn shared_session_interns_patterns_and_matches_complete_legacy_tuples() {
        const GROUND_TERMS: usize = 256;
        const QUANTIFIERS: usize = 32;

        let (mut legacy_arena, legacy_ground, legacy_foralls) =
            shared_match_stress(GROUND_TERMS, QUANTIFIERS);
        let legacy_started = Instant::now();
        let legacy_tuples: Vec<Vec<Vec<TermId>>> = legacy_foralls
            .iter()
            .map(|&quantifier| {
                witness_tuples_via_egraph(&mut legacy_arena, &legacy_ground, quantifier)
                    .expect("every shared pattern matches")
                    .2
            })
            .collect();
        let legacy_elapsed = legacy_started.elapsed();
        assert!(
            legacy_tuples
                .iter()
                .all(|tuples| tuples.len() == GROUND_TERMS)
        );

        let (mut shared_arena, shared_ground, shared_foralls) =
            shared_match_stress(GROUND_TERMS, QUANTIFIERS);
        let shared_started = Instant::now();
        let mut session = IncrementalEmatchSession::new(&mut shared_arena, &shared_foralls);
        assert_eq!(
            session.patterns.len(),
            1,
            "identical triggers across quantifiers must share one compiled pattern"
        );
        session.extend_ground(&shared_arena, &shared_ground);
        let shared_tuples: Vec<Vec<Vec<TermId>>> = session
            .match_witness_tuples(None)
            .into_iter()
            .map(|tuples| tuples.expect("every shared pattern matches"))
            .collect();
        let shared_elapsed = shared_started.elapsed();

        assert_eq!(shared_tuples, legacy_tuples);
        assert_eq!(session.extensions, 1);
        assert_eq!(session.match_rounds, 1);
        assert_eq!(session.processed_ground.len(), GROUND_TERMS);
        eprintln!(
            "shared MAM target: ground_terms={GROUND_TERMS} quantifiers={QUANTIFIERS} unique_patterns=1 legacy_match_us={} shared_match_us={}",
            legacy_elapsed.as_micros(),
            shared_elapsed.as_micros()
        );
    }

    #[test]
    fn internal_session_declines_tuple_join_above_ground_budget() {
        let matches = MAX_JOINED_SUBSTITUTIONS_PER_ROUND + 1;
        let (mut arena, ground, foralls) = shared_match_stress(matches, 1);
        assert_eq!(
            witness_tuples_via_egraph(&mut arena, &ground, foralls[0])
                .expect("the public complete matcher must still return its witnesses")
                .2
                .len(),
            matches
        );

        let mut session = IncrementalEmatchSession::new(&mut arena, &foralls);
        session.extend_ground(&arena, &ground);
        assert_eq!(session.match_witness_tuples(None), vec![None]);
    }

    #[test]
    fn add_only_candidate_queue_matches_full_rebuild_and_executes_one_root() {
        const PATTERNS: usize = 64;
        const TERMS_PER_PATTERN: usize = 64;

        let (mut arena, ground, foralls, appended) =
            unrelated_root_stress(PATTERNS, TERMS_PER_PATTERN);
        let mut queued = IncrementalEmatchSession::new(&mut arena, &foralls);
        let mut full = IncrementalEmatchSession::new(&mut arena, &foralls);
        assert_eq!(queued.patterns.len(), PATTERNS);
        assert_eq!(full.patterns, queued.patterns);

        queued.extend_ground(&arena, &ground);
        full.extend_ground(&arena, &ground);
        assert_eq!(
            queued.match_witness_tuples(None),
            full.match_witness_tuples(None)
        );
        assert_eq!(queued.pattern_executions, PATTERNS);

        let mut extended_ground = ground;
        extended_ground.push(appended);
        queued.extend_ground(&arena, &extended_ground);
        full.extend_ground(&arena, &extended_ground);

        let queued_before = queued.pattern_executions;
        let queued_candidates_before = queued.candidate_applications_scanned;
        let queued_started = Instant::now();
        let queued_tuples = queued.match_witness_tuples(None);
        let queued_elapsed = queued_started.elapsed();
        assert_eq!(queued.pattern_executions - queued_before, 1);
        assert_eq!(
            queued.candidate_applications_scanned - queued_candidates_before,
            1
        );
        assert_eq!(queued.dirty_patterns.len(), 0);

        // Recreate ADR-0111's complete per-round index construction and pattern
        // execution while retaining the same bridge and complete tuple join.
        full.match_index = full.bridge.egraph.new_match_index();
        full.dirty_patterns.extend(0..full.patterns.len());
        let full_before = full.pattern_executions;
        let full_started = Instant::now();
        let full_tuples = full.match_witness_tuples(None);
        let full_elapsed = full_started.elapsed();

        assert_eq!(full.pattern_executions - full_before, PATTERNS);
        assert_eq!(queued_tuples, full_tuples);
        assert!(queued_tuples.iter().all(Option::is_some));
        assert_eq!(
            queued_tuples[0].as_ref().unwrap().len(),
            TERMS_PER_PATTERN + 1
        );
        assert!(
            queued_tuples[1..]
                .iter()
                .all(|tuples| tuples.as_ref().unwrap().len() == TERMS_PER_PATTERN)
        );
        eprintln!(
            "candidate queue target: patterns={PATTERNS} retained_terms={} appended_roots=1 full_rematch_us={} queued_update_us={} full_pattern_executions={PATTERNS} queued_pattern_executions=1",
            PATTERNS * TERMS_PER_PATTERN,
            full_elapsed.as_micros(),
            queued_elapsed.as_micros()
        );
    }

    #[test]
    fn merge_candidate_queue_matches_full_rebuild_and_executes_one_root() {
        const PATTERNS: usize = 64;
        const TERMS_PER_PATTERN: usize = 64;

        let (mut arena, ground, foralls, merge_equality) =
            merge_root_stress(PATTERNS, TERMS_PER_PATTERN);
        let mut queued = IncrementalEmatchSession::new(&mut arena, &foralls);
        let mut full = IncrementalEmatchSession::new(&mut arena, &foralls);
        assert_eq!(queued.patterns.len(), PATTERNS);
        assert_eq!(full.patterns, queued.patterns);

        queued.extend_ground(&arena, &ground);
        full.extend_ground(&arena, &ground);
        assert_eq!(
            queued.match_witness_tuples(None),
            full.match_witness_tuples(None)
        );
        assert_eq!(queued.pattern_executions, PATTERNS);

        let mut extended_ground = ground;
        extended_ground.push(merge_equality);
        let queued_before = queued.pattern_executions;
        let queued_candidates_before = queued.candidate_applications_scanned;
        let queued_started = Instant::now();
        queued.extend_ground(&arena, &extended_ground);
        let queued_tuples = queued.match_witness_tuples(None);
        let queued_elapsed = queued_started.elapsed();
        assert_eq!(queued.merge_invalidations, 1);
        assert_eq!(queued.merge_affected_patterns, 1);
        assert_eq!(queued.pattern_executions - queued_before, 1);
        assert_eq!(
            queued.candidate_applications_scanned - queued_candidates_before,
            1
        );

        let full_before = full.pattern_executions;
        let full_started = Instant::now();
        full.extend_ground_with_full_merge_invalidation(&arena, &extended_ground);
        // ADR-0112 rebuilt its root-keyed index after every merge.
        full.match_index = full.bridge.egraph.new_match_index();
        let full_tuples = full.match_witness_tuples(None);
        let full_elapsed = full_started.elapsed();

        assert_eq!(full.pattern_executions - full_before, PATTERNS);
        assert_eq!(queued_tuples, full_tuples);
        assert_eq!(queued_tuples[0].as_ref().unwrap().len(), 1);
        assert!(queued_tuples[1..].iter().all(Option::is_none));
        eprintln!(
            "merge queue target: patterns={PATTERNS} retained_terms={} affected_roots=1 full_round_us={} queued_round_us={} full_pattern_executions={PATTERNS} queued_pattern_executions=1",
            PATTERNS * TERMS_PER_PATTERN,
            full_elapsed.as_micros(),
            queued_elapsed.as_micros()
        );
    }

    #[test]
    fn compiled_parent_paths_beat_shared_root_declaration_invalidation() {
        const PATTERNS: usize = 64;
        const TERMS_PER_PATTERN: usize = 64;

        let (mut arena, ground, foralls, merge_equality) =
            shared_root_path_stress(PATTERNS, TERMS_PER_PATTERN);
        let mut exact = IncrementalEmatchSession::new(&mut arena, &foralls);
        let mut declarations = IncrementalEmatchSession::new(&mut arena, &foralls);
        assert_eq!(exact.patterns.len(), PATTERNS);
        assert_eq!(declarations.patterns, exact.patterns);
        let root_declarations: BTreeSet<u32> = exact
            .patterns
            .iter()
            .filter_map(|pattern| match pattern {
                Pattern::App(declaration, _) => Some(*declaration),
                Pattern::Var(_) => None,
            })
            .collect();
        assert_eq!(root_declarations.len(), 1, "every trigger shares one root");

        exact.extend_ground(&arena, &ground);
        declarations.extend_ground(&arena, &ground);
        assert_eq!(
            exact.match_witness_tuples(None),
            declarations.match_witness_tuples(None)
        );

        let mut extended_ground = ground;
        extended_ground.push(merge_equality);
        let exact_before = exact.pattern_executions;
        let exact_started = Instant::now();
        exact.extend_ground(&arena, &extended_ground);
        let exact_tuples = exact.match_witness_tuples(None);
        let exact_elapsed = exact_started.elapsed();

        let declaration_before = declarations.pattern_executions;
        let declaration_started = Instant::now();
        declarations.extend_ground_with_declaration_merge_invalidation(&arena, &extended_ground);
        let declaration_tuples = declarations.match_witness_tuples(None);
        let declaration_elapsed = declaration_started.elapsed();

        assert_eq!(exact.pattern_executions - exact_before, 1);
        assert_eq!(
            declarations.pattern_executions - declaration_before,
            PATTERNS
        );
        assert_eq!(exact.merge_affected_patterns, 1);
        assert_eq!(declarations.merge_affected_patterns, PATTERNS);
        assert_eq!(exact_tuples, declaration_tuples);
        assert_eq!(exact_tuples[0].as_ref().unwrap().len(), 1);
        assert!(exact_tuples[1..].iter().all(Option::is_none));
        eprintln!(
            "parent path target: patterns={PATTERNS} shared_roots=1 retained_terms={} affected_paths=1 declaration_round_us={} exact_path_round_us={} declaration_pattern_executions={PATTERNS} exact_pattern_executions=1",
            PATTERNS * TERMS_PER_PATTERN,
            declaration_elapsed.as_micros(),
            exact_elapsed.as_micros()
        );
    }

    #[test]
    fn compiled_parent_paths_distinguish_declarations_and_terminate_on_cycles() {
        let pattern_g = Pattern::App(30, vec![Pattern::App(20, vec![Pattern::Var(0)])]);
        let pattern_h = Pattern::App(30, vec![Pattern::App(21, vec![Pattern::Var(0)])]);
        let cyclic = Pattern::App(40, vec![Pattern::App(40, vec![Pattern::Var(0)])]);
        let mut paths = PatternPathIndex::default();
        paths.add_pattern(&pattern_g, 0);
        paths.add_pattern(&pattern_h, 1);
        paths.add_pattern(&cyclic, 2);
        paths.add_pattern(&pattern_g, 0);
        paths.finish();

        let mut egraph = EGraph::new();
        let left = egraph.add(0, &[]);
        let right = egraph.add(1, &[]);
        let unrelated = egraph.add(2, &[]);
        let g_left = egraph.add(20, &[left]);
        egraph.add(20, &[right]);
        egraph.add(30, &[g_left]);
        let h_unrelated = egraph.add(21, &[unrelated]);
        egraph.add(30, &[h_unrelated]);
        egraph.merge(left, right, 1);
        assert_eq!(paths.affected_patterns(&egraph, &[left, right]), [0].into());

        let recursive = egraph.add(40, &[unrelated]);
        egraph.merge(unrelated, recursive, 2);
        assert_eq!(
            paths.affected_patterns(&egraph, &[unrelated]),
            [1, 2].into()
        );
    }

    #[test]
    fn compiled_parent_paths_distinguish_argument_positions_after_shared_prefix() {
        let left_path = Pattern::App(
            30,
            vec![Pattern::App(20, vec![Pattern::Var(0)]), Pattern::Var(1)],
        );
        let right_path = Pattern::App(
            30,
            vec![Pattern::Var(1), Pattern::App(20, vec![Pattern::Var(0)])],
        );
        let mut paths = PatternPathIndex::default();
        paths.add_pattern(&left_path, 0);
        paths.add_pattern(&right_path, 1);
        paths.finish();

        let mut egraph = EGraph::new();
        let left = egraph.add(0, &[]);
        let right = egraph.add(1, &[]);
        let other = egraph.add(2, &[]);
        let g_left = egraph.add(20, &[left]);
        egraph.add(20, &[right]);
        egraph.add(30, &[g_left, other]);
        egraph.merge(left, right, 1);

        assert_eq!(paths.affected_patterns(&egraph, &[left, right]), [0].into());
    }

    #[test]
    fn class_and_ground_filters_reduce_same_shape_path_terminals_independently() {
        const LABELS: usize = 8;
        const CONSTANTS: usize = 8;
        const TERMS_PER_PATTERN: usize = 64;
        const PATTERNS: usize = LABELS * CONSTANTS;

        let (mut arena, ground, foralls, merge_equality) =
            path_filter_matrix_stress(LABELS, CONSTANTS, TERMS_PER_PATTERN);
        let mut unfiltered = IncrementalEmatchSession::new(&mut arena, &foralls);
        let mut class_only = IncrementalEmatchSession::new(&mut arena, &foralls);
        let mut ground_only = IncrementalEmatchSession::new(&mut arena, &foralls);
        let mut combined = IncrementalEmatchSession::new(&mut arena, &foralls);
        assert_eq!(combined.patterns.len(), PATTERNS);

        for session in [
            &mut unfiltered,
            &mut class_only,
            &mut ground_only,
            &mut combined,
        ] {
            session.extend_ground(&arena, &ground);
            assert!(
                session
                    .match_witness_tuples(None)
                    .into_iter()
                    .all(|tuples| tuples.is_none())
            );
        }

        let mut extended_ground = ground;
        extended_ground.push(merge_equality);

        let unfiltered_before = unfiltered.pattern_executions;
        let unfiltered_started = Instant::now();
        unfiltered.extend_ground_with_path_filters(
            &arena,
            &extended_ground,
            PatternFilterMode::Unfiltered,
        );
        let unfiltered_tuples = unfiltered.match_witness_tuples(None);
        let unfiltered_elapsed = unfiltered_started.elapsed();

        let class_before = class_only.pattern_executions;
        let class_started = Instant::now();
        class_only.extend_ground_with_path_filters(
            &arena,
            &extended_ground,
            PatternFilterMode::ClassOnly,
        );
        let class_tuples = class_only.match_witness_tuples(None);
        let class_elapsed = class_started.elapsed();

        let ground_before = ground_only.pattern_executions;
        let ground_started = Instant::now();
        ground_only.extend_ground_with_path_filters(
            &arena,
            &extended_ground,
            PatternFilterMode::GroundOnly,
        );
        let ground_tuples = ground_only.match_witness_tuples(None);
        let ground_elapsed = ground_started.elapsed();

        let combined_before = combined.pattern_executions;
        let combined_started = Instant::now();
        combined.extend_ground(&arena, &extended_ground);
        let combined_tuples = combined.match_witness_tuples(None);
        let combined_elapsed = combined_started.elapsed();

        assert_eq!(unfiltered.pattern_executions - unfiltered_before, PATTERNS);
        assert_eq!(class_only.pattern_executions - class_before, CONSTANTS);
        assert_eq!(ground_only.pattern_executions - ground_before, LABELS);
        assert_eq!(combined.pattern_executions - combined_before, 1);
        assert_eq!(unfiltered.merge_affected_patterns, PATTERNS);
        assert_eq!(class_only.merge_affected_patterns, CONSTANTS);
        assert_eq!(ground_only.merge_affected_patterns, LABELS);
        assert_eq!(combined.merge_affected_patterns, 1);
        assert_eq!(combined_tuples, unfiltered_tuples);
        assert_eq!(combined_tuples, class_tuples);
        assert_eq!(combined_tuples, ground_tuples);
        assert_eq!(combined_tuples[0].as_ref().unwrap().len(), 1);
        assert!(combined_tuples[1..].iter().all(Option::is_none));
        eprintln!(
            "path filter target: patterns={PATTERNS} labels={LABELS} constants={CONSTANTS} retained_terms={} affected_unfiltered={PATTERNS} affected_class={CONSTANTS} affected_ground={LABELS} affected_combined=1 unfiltered_round_us={} class_round_us={} ground_round_us={} combined_round_us={}",
            PATTERNS * TERMS_PER_PATTERN + LABELS,
            unfiltered_elapsed.as_micros(),
            class_elapsed.as_micros(),
            ground_elapsed.as_micros(),
            combined_elapsed.as_micros()
        );
    }

    #[test]
    fn generation_delta_candidates_avoid_full_affected_pattern_rescan() {
        const APPLICATIONS: usize = 4096;

        let (mut arena, ground, forall, merge_equality) = generation_delta_stress(APPLICATIONS);
        let mut full = IncrementalEmatchSession::new(&mut arena, &[forall]);
        let mut delta = IncrementalEmatchSession::new(&mut arena, &[forall]);
        full.extend_ground(&arena, &ground);
        delta.extend_ground(&arena, &ground);
        assert_eq!(
            full.match_witness_tuples(None),
            delta.match_witness_tuples(None)
        );

        let mut extended_ground = ground;
        extended_ground.push(merge_equality);

        let full_before = full.pattern_executions;
        let full_started = Instant::now();
        full.extend_ground_with_full_pattern_path_invalidation(&arena, &extended_ground);
        let full_tuples = full.match_witness_tuples(None);
        let full_elapsed = full_started.elapsed();

        let delta_before = delta.pattern_executions;
        let candidate_before = delta.candidate_applications_scanned;
        let delta_started = Instant::now();
        delta.extend_ground(&arena, &extended_ground);
        let delta_tuples = delta.match_witness_tuples(None);
        let delta_elapsed = delta_started.elapsed();

        assert_eq!(full_tuples, delta_tuples);
        assert_eq!(full.pattern_executions - full_before, 1);
        assert_eq!(delta.pattern_executions - delta_before, 1);
        assert_eq!(delta.candidate_applications_scanned - candidate_before, 1);
        assert_eq!(delta_tuples[0].as_ref().unwrap().len(), 1);
        eprintln!(
            "generation delta target: retained_outer_apps={APPLICATIONS} full_pattern_executions=1 delta_pattern_executions=1 full_top_applications_scanned={APPLICATIONS} delta_top_applications_scanned=1 full_round_us={} delta_round_us={}",
            full_elapsed.as_micros(),
            delta_elapsed.as_micros()
        );
    }

    #[test]
    fn selective_merge_queue_enables_nested_trigger_match() {
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let zero = arena.bv_const(8, 0).unwrap();
        let argument = arena.bv_var("nested_merge_a", 8).unwrap();
        let outer_argument = arena.bv_var("nested_merge_b", 8).unwrap();
        let inner_function = arena.declare_fun("nested_merge_g", &[sort], sort).unwrap();
        let outer_function = arena.declare_fun("nested_merge_f", &[sort], sort).unwrap();
        let ga = arena.apply(inner_function, &[argument]).unwrap();
        let fb = arena.apply(outer_function, &[outer_argument]).unwrap();
        let ga_eq_zero = arena.eq(ga, zero).unwrap();
        let fb_eq_zero = arena.eq(fb, zero).unwrap();
        let mut ground = vec![
            arena.not(ga_eq_zero).unwrap(),
            arena.not(fb_eq_zero).unwrap(),
        ];

        let variable = arena.declare("nested_merge_x", sort).unwrap();
        let variable_term = arena.var(variable);
        let gx = arena.apply(inner_function, &[variable_term]).unwrap();
        let fgx = arena.apply(outer_function, &[gx]).unwrap();
        let body = arena.eq(fgx, zero).unwrap();
        let forall = arena.forall(variable, body).unwrap();

        let mut session = IncrementalEmatchSession::new(&mut arena, &[forall]);
        session.extend_ground(&arena, &ground);
        assert_eq!(session.match_witness_tuples(None), vec![None]);
        ground.push(arena.eq(outer_argument, ga).unwrap());
        session.extend_ground(&arena, &ground);
        assert_eq!(session.dirty_patterns.len(), 0);
        assert_eq!(session.candidate_patterns.len(), 1);
        assert_eq!(session.candidate_patterns.values().next().unwrap().len(), 1);
        assert_eq!(session.merge_affected_patterns, 1);
        let tuples = session.match_witness_tuples(None);
        let fresh = witness_tuples_via_egraph(&mut arena, &ground, forall)
            .expect("the merge enables the nested trigger")
            .2;
        assert_eq!(tuples, vec![Some(fresh)]);
    }

    #[test]
    fn selective_merge_queue_enables_ground_subpattern_match() {
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let zero = arena.bv_const(8, 0).unwrap();
        let argument = arena.bv_var("ground_merge_a", 8).unwrap();
        let pattern_constant = arena.bv_var("ground_merge_c", 8).unwrap();
        let ground_constant = arena.bv_var("ground_merge_d", 8).unwrap();
        let function = arena
            .declare_fun("ground_merge_h", &[sort, sort], sort)
            .unwrap();
        let had = arena.apply(function, &[argument, ground_constant]).unwrap();
        let had_eq_zero = arena.eq(had, zero).unwrap();
        let mut ground = vec![arena.not(had_eq_zero).unwrap()];

        let variable = arena.declare("ground_merge_x", sort).unwrap();
        let variable_term = arena.var(variable);
        let hxc = arena
            .apply(function, &[variable_term, pattern_constant])
            .unwrap();
        let body = arena.eq(hxc, zero).unwrap();
        let forall = arena.forall(variable, body).unwrap();

        let mut session = IncrementalEmatchSession::new(&mut arena, &[forall]);
        session.extend_ground(&arena, &ground);
        assert_eq!(session.match_witness_tuples(None), vec![None]);
        ground.push(arena.eq(pattern_constant, ground_constant).unwrap());
        session.extend_ground(&arena, &ground);
        assert_eq!(session.dirty_patterns.len(), 0);
        assert_eq!(session.candidate_patterns.len(), 1);
        assert_eq!(session.candidate_patterns.values().next().unwrap().len(), 1);
        let tuples = session.match_witness_tuples(None);
        let fresh = witness_tuples_via_egraph(&mut arena, &ground, forall)
            .expect("the merge enables the ground subpattern")
            .2;
        assert_eq!(tuples, vec![Some(fresh)]);
    }

    #[test]
    fn add_and_merge_round_dirties_the_union_of_affected_roots() {
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let zero = arena.bv_const(8, 0).unwrap();
        let merge_left = arena.bv_var("union_round_a", 8).unwrap();
        let merge_right = arena.bv_var("union_round_b", 8).unwrap();
        let added_argument = arena.bv_var("union_round_c", 8).unwrap();
        let merge_function = arena
            .declare_fun("union_round_f", &[sort, sort], sort)
            .unwrap();
        let added_function = arena.declare_fun("union_round_u", &[sort], sort).unwrap();
        let fab = arena
            .apply(merge_function, &[merge_left, merge_right])
            .unwrap();
        let fab_eq_zero = arena.eq(fab, zero).unwrap();
        let mut ground = vec![arena.not(fab_eq_zero).unwrap()];

        let variable = arena.declare("union_round_x", sort).unwrap();
        let variable_term = arena.var(variable);
        let fxx = arena
            .apply(merge_function, &[variable_term, variable_term])
            .unwrap();
        let fbody = arena.eq(fxx, zero).unwrap();
        let forall_f = arena.forall(variable, fbody).unwrap();
        let ux = arena.apply(added_function, &[variable_term]).unwrap();
        let ubody = arena.eq(ux, zero).unwrap();
        let forall_u = arena.forall(variable, ubody).unwrap();

        let mut session = IncrementalEmatchSession::new(&mut arena, &[forall_f, forall_u]);
        session.extend_ground(&arena, &ground);
        session.match_witness_tuples(None);

        let uc = arena.apply(added_function, &[added_argument]).unwrap();
        let uc_eq_zero = arena.eq(uc, zero).unwrap();
        ground.push(arena.not(uc_eq_zero).unwrap());
        ground.push(arena.eq(merge_left, merge_right).unwrap());
        session.extend_ground(&arena, &ground);
        assert_eq!(session.dirty_patterns.len(), 0);
        assert_eq!(session.candidate_patterns.len(), 2);
        assert!(
            session
                .candidate_patterns
                .values()
                .all(|candidates| candidates.len() == 1)
        );
        assert_eq!(session.merge_affected_patterns, 1);
        let tuples = session.match_witness_tuples(None);
        assert_eq!(tuples[0].as_ref().unwrap().len(), 1);
        assert_eq!(tuples[1].as_ref().unwrap().len(), 1);
    }

    #[test]
    fn retained_substitution_join_uses_current_eclass_roots() {
        let mut egraph = EGraph::new();
        let a = egraph.add(0, &[]);
        let b = egraph.add(1, &[]);
        let left = vec![Some(a)];
        let right = vec![Some(b)];
        assert!(merge_substitutions(&left, &right).is_none());

        egraph.merge(a, b, 1);
        assert_eq!(
            merge_substitutions_modulo(&egraph, &left, &right),
            Some(vec![Some(egraph.root(a))])
        );
    }

    #[test]
    fn equal_top_applications_preserve_cached_distinct_bindings_without_rematch() {
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let zero = arena.bv_const(8, 0).unwrap();
        let left = arena.bv_var("equal_apps_left", 8).unwrap();
        let right = arena.bv_var("equal_apps_right", 8).unwrap();
        let function = arena.declare_fun("equal_apps_f", &[sort], sort).unwrap();
        let left_app = arena.apply(function, &[left]).unwrap();
        let right_app = arena.apply(function, &[right]).unwrap();
        let left_eq_zero = arena.eq(left_app, zero).unwrap();
        let right_eq_zero = arena.eq(right_app, zero).unwrap();
        let mut ground = vec![
            arena.not(left_eq_zero).unwrap(),
            arena.not(right_eq_zero).unwrap(),
        ];

        let variable = arena.declare("equal_apps_x", sort).unwrap();
        let variable_term = arena.var(variable);
        let pattern_app = arena.apply(function, &[variable_term]).unwrap();
        let body = arena.eq(pattern_app, zero).unwrap();
        let forall = arena.forall(variable, body).unwrap();

        let mut session = IncrementalEmatchSession::new(&mut arena, &[forall]);
        session.extend_ground(&arena, &ground);
        let before = session.match_witness_tuples(None);
        assert_eq!(before[0].as_ref().unwrap().len(), 2);
        let executions = session.pattern_executions;

        ground.push(arena.eq(left_app, right_app).unwrap());
        session.extend_ground(&arena, &ground);
        assert!(session.dirty_patterns.is_empty());
        let cached = session.match_witness_tuples(None);
        assert_eq!(session.pattern_executions, executions);
        let fresh = witness_tuples_via_egraph(&mut arena, &ground, forall)
            .expect("both unequal arguments remain valid trigger bindings")
            .2;
        assert_eq!(cached, vec![Some(fresh)]);
        assert_eq!(cached[0].as_ref().unwrap().len(), 2);
    }

    #[test]
    fn lazy_clause_batch_prioritizes_one_conflict_among_256_matches() {
        const MATCHES: usize = 256;

        let mut arena = TermArena::new();
        let sort = Sort::BitVec(16);
        let f = arena.declare_fun("f", &[sort], sort).unwrap();
        let g = arena.declare_fun("g", &[sort], sort).unwrap();
        let zero = arena.bv_const(16, 0).unwrap();
        let one = arena.bv_const(16, 1).unwrap();
        let mut ground = Vec::with_capacity(MATCHES * 2);
        let mut conflict_instance = None;
        for i in 0..MATCHES {
            let a = arena.bv_var(&format!("a{i}"), 16).unwrap();
            let fa = arena.apply(f, &[a]).unwrap();
            let ga = arena.apply(g, &[a]).unwrap();
            let fa_eq_zero = arena.eq(fa, zero).unwrap();
            ground.push(arena.not(fa_eq_zero).unwrap());
            let ga_eq_one = arena.eq(ga, one).unwrap();
            if i + 1 == MATCHES {
                ground.push(arena.not(ga_eq_one).unwrap());
                conflict_instance = Some(arena.or(fa_eq_zero, ga_eq_one).unwrap());
            } else {
                ground.push(ga_eq_one);
            }
        }

        let x = arena.declare("x", sort).unwrap();
        let xv = arena.var(x);
        let fx = arena.apply(f, &[xv]).unwrap();
        let gx = arena.apply(g, &[xv]).unwrap();
        let fx_eq_zero = arena.eq(fx, zero).unwrap();
        let gx_eq_one = arena.eq(gx, one).unwrap();
        let body = arena.or(fx_eq_zero, gx_eq_one).unwrap();
        let forall = arena.forall(x, body).unwrap();

        let eager_total_started = Instant::now();
        let eager = instantiate_forall_via_egraph(&mut arena, &ground, forall);
        assert_eq!(eager.len(), MATCHES, "every distinct f(a_i) must match");
        let mut eager_replay = ground.clone();
        eager_replay.extend(eager.iter().copied());
        let eager_started = Instant::now();
        assert_eq!(
            check_auto(&mut arena, &eager_replay, &SolverConfig::default()).unwrap(),
            CheckResult::Unsat
        );
        let eager_elapsed = eager_started.elapsed();
        let eager_total_elapsed = eager_total_started.elapsed();

        let lazy_total_started = Instant::now();
        let batch = lazy_clause_instances(&mut arena, &ground, forall);
        assert_eq!(batch.redundant, MATCHES - 1);
        assert!(batch.deferred.is_empty());
        assert_eq!(batch.urgent, vec![conflict_instance.unwrap()]);
        assert!(
            eager.contains(&batch.urgent[0]),
            "the scheduler must retain a genuine complete source instance"
        );
        let mut retained = IncrementalEmatchSession::new(&mut arena, &[forall]);
        retained.extend_ground(&arena, &ground);
        let retained_batch = retained.lazy_clause_batches(&mut arena, None).remove(0);
        assert_eq!(retained_batch.redundant, batch.redundant);
        assert_eq!(retained_batch.urgent, batch.urgent);
        assert_eq!(retained_batch.deferred, batch.deferred);

        let mut replay = ground.clone();
        replay.extend(batch.urgent);
        let lazy_started = Instant::now();
        assert_eq!(
            check_auto(&mut arena, &replay, &SolverConfig::default()).unwrap(),
            CheckResult::Unsat,
            "the original ground context plus the selected source instance refutes"
        );
        let lazy_elapsed = lazy_started.elapsed();
        let lazy_total_elapsed = lazy_total_started.elapsed();
        eprintln!(
            "lazy quantifier clause target: eager_instances={MATCHES} eager_qf_us={} eager_total_us={} lazy_instances=1 lazy_qf_us={} lazy_total_us={}",
            eager_elapsed.as_micros(),
            eager_total_elapsed.as_micros(),
            lazy_elapsed.as_micros(),
            lazy_total_elapsed.as_micros()
        );
        let mut assertions = ground;
        assertions.push(forall);
        assert_eq!(
            prove_quantified_unsat_via_egraph(&mut arena, &assertions, &SolverConfig::default(),)
                .unwrap(),
            CheckResult::Unsat
        );
    }

    #[test]
    #[allow(
        clippy::many_single_char_names,
        clippy::similar_names,
        clippy::too_many_lines
    )]
    fn detached_clause_certificate_replays_and_rejects_tampering() {
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let zero = arena.bv_const(8, 0).unwrap();
        let one = arena.bv_const(8, 1).unwrap();
        let a = arena.bv_var("detach_a", 8).unwrap();
        let b = arena.bv_var("detach_b", 8).unwrap();
        let f = arena.declare_fun("detach_f", &[sort], sort).unwrap();
        let h = arena.declare_fun("detach_h", &[sort], sort).unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let ha = arena.apply(h, &[a]).unwrap();
        let fa_eq_zero = arena.eq(fa, zero).unwrap();
        let ha_eq_zero = arena.eq(ha, zero).unwrap();
        let ha_ne_zero = arena.not(ha_eq_zero).unwrap();

        let x = arena.declare("detach_x", sort).unwrap();
        let xv = arena.var(x);
        let fx = arena.apply(f, &[xv]).unwrap();
        let hx = arena.apply(h, &[xv]).unwrap();
        let fx_eq_zero = arena.eq(fx, zero).unwrap();
        let false_sibling = arena.not(fx_eq_zero).unwrap();
        let propagated = arena.eq(hx, one).unwrap();
        let body = arena.or(false_sibling, propagated).unwrap();
        let forall = arena.forall(x, body).unwrap();
        let ground = vec![fa_eq_zero, ha_ne_zero];
        let assertions = vec![fa_eq_zero, ha_ne_zero, forall];

        let mut session = IncrementalEmatchSession::new(&mut arena, &[forall]);
        session.extend_ground(&arena, &ground);
        let batch = session.lazy_clause_batches(&mut arena, None).remove(0);
        assert!(batch.urgent.is_empty());
        assert!(batch.deferred.is_empty());
        assert_eq!(batch.propagations.len(), 1);
        let certificate = batch.propagations[0].clone();
        assert_eq!(certificate.bindings, vec![a]);
        assert_eq!(certificate.false_siblings.len(), 1);
        assert_eq!(certificate.false_siblings[0].reasons, vec![fa_eq_zero]);
        assert!(check_quantifier_clause_propagation(
            &mut arena,
            &assertions,
            &certificate
        ));

        let wrong_var = arena.declare("detach_wrong_x", sort).unwrap();
        let wrong_forall = arena.forall(wrong_var, body).unwrap();
        let mut tampered = certificate.clone();
        tampered.assertion = wrong_forall;
        assert!(!check_quantifier_clause_propagation(
            &mut arena,
            &assertions,
            &tampered
        ));
        let mut tampered = certificate.clone();
        tampered.bindings[0] = b;
        assert!(!check_quantifier_clause_propagation(
            &mut arena,
            &assertions,
            &tampered
        ));
        let mut tampered = certificate.clone();
        tampered.source_instance = certificate.propagated_literal;
        assert!(!check_quantifier_clause_propagation(
            &mut arena,
            &assertions,
            &tampered
        ));
        let mut tampered = certificate.clone();
        tampered.propagated_literal = certificate.false_siblings[0].literal;
        assert!(!check_quantifier_clause_propagation(
            &mut arena,
            &assertions,
            &tampered
        ));
        let mut tampered = certificate.clone();
        tampered.false_siblings[0].literal = certificate.propagated_literal;
        assert!(!check_quantifier_clause_propagation(
            &mut arena,
            &assertions,
            &tampered
        ));
        let mut tampered = certificate.clone();
        tampered
            .false_siblings
            .push(certificate.false_siblings[0].clone());
        assert!(!check_quantifier_clause_propagation(
            &mut arena,
            &assertions,
            &tampered
        ));
        let mut tampered = certificate.clone();
        tampered.false_siblings[0].reasons.clear();
        assert!(!check_quantifier_clause_propagation(
            &mut arena,
            &assertions,
            &tampered
        ));
        let mut tampered = certificate.clone();
        tampered.false_siblings[0].reasons = vec![ha_ne_zero];
        assert!(!check_quantifier_clause_propagation(
            &mut arena,
            &assertions,
            &tampered
        ));
        let generated_reason = arena.eq(a, a).unwrap();
        let mut tampered = certificate.clone();
        tampered.false_siblings[0].reasons = vec![generated_reason];
        assert!(!check_quantifier_clause_propagation(
            &mut arena,
            &assertions,
            &tampered
        ));
        let mut tampered = certificate;
        tampered.false_siblings[0].reasons = vec![fa_eq_zero, fa_eq_zero];
        assert!(!check_quantifier_clause_propagation(
            &mut arena,
            &assertions,
            &tampered
        ));
    }

    #[test]
    #[allow(clippy::many_single_char_names)]
    fn detached_clause_reasons_cover_congruence_and_transported_disequality() {
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let zero = arena.bv_const(8, 0).unwrap();
        let one = arena.bv_const(8, 1).unwrap();
        let two = arena.bv_const(8, 2).unwrap();
        let a = arena.bv_var("detach_transport_a", 8).unwrap();
        let b = arena.bv_var("detach_transport_b", 8).unwrap();
        let f = arena
            .declare_fun("detach_transport_f", &[sort], sort)
            .unwrap();
        let h = arena
            .declare_fun("detach_transport_h", &[sort], sort)
            .unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let fb = arena.apply(f, &[b]).unwrap();
        let ha = arena.apply(h, &[a]).unwrap();
        let fa_eq_zero = arena.eq(fa, zero).unwrap();
        let fa_ne_zero = arena.not(fa_eq_zero).unwrap();
        let a_eq_b = arena.eq(a, b).unwrap();
        let fb_eq_two = arena.eq(fb, two).unwrap();
        let fb_ne_two = arena.not(fb_eq_two).unwrap();
        let ha_eq_zero = arena.eq(ha, zero).unwrap();
        let ha_ne_zero = arena.not(ha_eq_zero).unwrap();
        let ground = vec![fa_ne_zero, a_eq_b, fb_ne_two, ha_ne_zero];

        let x = arena.declare("detach_transport_x", sort).unwrap();
        let xv = arena.var(x);
        let fx = arena.apply(f, &[xv]).unwrap();
        let hx = arena.apply(h, &[xv]).unwrap();
        let positive_false = arena.eq(fx, two).unwrap();
        let hx_eq_one = arena.eq(hx, one).unwrap();
        let body = arena.or(positive_false, hx_eq_one).unwrap();
        let forall = arena.forall(x, body).unwrap();
        let mut assertions = ground.clone();
        assertions.push(forall);

        let mut session = IncrementalEmatchSession::new(&mut arena, &[forall]);
        session.extend_ground(&arena, &ground);
        let batch = session.lazy_clause_batches(&mut arena, None).remove(0);
        assert_eq!(batch.propagations.len(), 1);
        let certificate = &batch.propagations[0];
        assert!(certificate.false_siblings[0].reasons.contains(&a_eq_b));
        assert!(certificate.false_siblings[0].reasons.contains(&fb_ne_two));
        assert!(check_quantifier_clause_propagation(
            &mut arena,
            &assertions,
            certificate
        ));

        let fx_eq_fb = arena.eq(fx, fb).unwrap();
        let negative_false = arena.not(fx_eq_fb).unwrap();
        let body = arena.or(negative_false, hx_eq_one).unwrap();
        let congruent_forall = arena.forall(x, body).unwrap();
        let mut congruent_assertions = ground.clone();
        congruent_assertions.push(congruent_forall);
        let mut congruent = IncrementalEmatchSession::new(&mut arena, &[congruent_forall]);
        congruent.extend_ground(&arena, &ground);
        let batch = congruent.lazy_clause_batches(&mut arena, None).remove(0);
        assert_eq!(batch.propagations.len(), 1);
        assert_eq!(
            batch.propagations[0].false_siblings[0].reasons,
            vec![a_eq_b]
        );
        assert!(check_quantifier_clause_propagation(
            &mut arena,
            &congruent_assertions,
            &batch.propagations[0]
        ));
    }

    #[test]
    fn detached_clause_checker_accepts_reflexive_and_false_constant_siblings() {
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let zero = arena.bv_const(8, 0).unwrap();
        let a = arena.bv_var("detach_reflexive_a", 8).unwrap();
        let f = arena
            .declare_fun("detach_reflexive_f", &[sort], sort)
            .unwrap();
        let x = arena.declare("detach_reflexive_x", sort).unwrap();
        let xv = arena.var(x);
        let reflexive = arena.eq(xv, xv).unwrap();
        let false_reflexive = arena.not(reflexive).unwrap();
        let fx = arena.apply(f, &[xv]).unwrap();
        let target = arena.eq(fx, zero).unwrap();
        let body = arena.or(false_reflexive, target).unwrap();
        let forall = arena.forall(x, body).unwrap();
        let a_eq_a = arena.eq(a, a).unwrap();
        let false_a_eq_a = arena.not(a_eq_a).unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let propagated = arena.eq(fa, zero).unwrap();
        let source_instance = arena.or(false_a_eq_a, propagated).unwrap();
        let certificate = QuantifierClausePropagationCertificate {
            assertion: forall,
            bindings: vec![a],
            source_instance,
            propagated_literal: propagated,
            false_siblings: vec![QuantifierFalseSiblingJustification {
                literal: false_a_eq_a,
                reasons: Vec::new(),
            }],
            derived_reasons: Vec::new(),
        };
        assert!(check_quantifier_clause_propagation(
            &mut arena,
            &[forall],
            &certificate
        ));

        let false_term = arena.bool_const(false);
        let body = arena.or(false_term, target).unwrap();
        let forall_false = arena.forall(x, body).unwrap();
        let source_instance = arena.or(false_term, propagated).unwrap();
        let false_certificate = QuantifierClausePropagationCertificate {
            assertion: forall_false,
            bindings: vec![a],
            source_instance,
            propagated_literal: propagated,
            false_siblings: vec![QuantifierFalseSiblingJustification {
                literal: false_term,
                reasons: Vec::new(),
            }],
            derived_reasons: Vec::new(),
        };
        assert!(check_quantifier_clause_propagation(
            &mut arena,
            &[forall_false],
            &false_certificate
        ));
    }

    #[test]
    fn generated_equality_reason_falls_back_to_complete_source_instance() {
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let zero = arena.bv_const(8, 0).unwrap();
        let one = arena.bv_const(8, 1).unwrap();
        let a = arena.bv_var("detach_generated_a", 8).unwrap();
        let f = arena
            .declare_fun("detach_generated_f", &[sort], sort)
            .unwrap();
        let h = arena
            .declare_fun("detach_generated_h", &[sort], sort)
            .unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let ha = arena.apply(h, &[a]).unwrap();
        let fa_eq_zero = arena.eq(fa, zero).unwrap();
        let fa_ne_zero = arena.not(fa_eq_zero).unwrap();
        let ha_eq_zero = arena.eq(ha, zero).unwrap();
        let ha_ne_zero = arena.not(ha_eq_zero).unwrap();
        let mut ground = vec![fa_ne_zero, ha_ne_zero];

        let x = arena.declare("detach_generated_x", sort).unwrap();
        let xv = arena.var(x);
        let fx = arena.apply(f, &[xv]).unwrap();
        let hx = arena.apply(h, &[xv]).unwrap();
        let generated_body = arena.eq(fx, one).unwrap();
        let generator = arena.forall(x, generated_body).unwrap();
        let false_sibling = arena.not(generated_body).unwrap();
        let target = arena.eq(hx, one).unwrap();
        let consumer_body = arena.or(false_sibling, target).unwrap();
        let consumer = arena.forall(x, consumer_body).unwrap();

        let mut session = IncrementalEmatchSession::new(&mut arena, &[generator, consumer]);
        session.extend_ground(&arena, &ground);
        let first = session.lazy_clause_batches(&mut arena, None);
        assert_eq!(first[0].units.len(), 1);
        assert!(first[1].propagations.is_empty());
        assert_eq!(first[1].deferred.len(), 1);
        ground.push(first[0].units[0]);

        session.extend_ground(&arena, &ground);
        let second = session.lazy_clause_batches(&mut arena, None);
        assert!(second[1].propagations.is_empty());
        assert_eq!(second[1].units.len(), 1);
        let fa_eq_one = arena.eq(fa, one).unwrap();
        let fa_ne_one = arena.not(fa_eq_one).unwrap();
        let ha_eq_one = arena.eq(ha, one).unwrap();
        let expected = arena.or(fa_ne_one, ha_eq_one).unwrap();
        assert_eq!(second[1].units[0], expected);
    }

    #[test]
    #[allow(clippy::many_single_char_names, clippy::too_many_lines)]
    fn exact_instance_provenance_justifies_later_detached_literal() {
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let zero = arena.bv_const(8, 0).unwrap();
        let one = arena.bv_const(8, 1).unwrap();
        let a = arena.bv_var("instance_provenance_a", 8).unwrap();
        let f = arena
            .declare_fun("instance_provenance_f", &[sort], sort)
            .unwrap();
        let h = arena
            .declare_fun("instance_provenance_h", &[sort], sort)
            .unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let ha = arena.apply(h, &[a]).unwrap();
        let fa_eq_zero = arena.eq(fa, zero).unwrap();
        let source_f_disequality = arena.not(fa_eq_zero).unwrap();
        let ha_eq_one = arena.eq(ha, one).unwrap();
        let p = arena.bool_var("instance_provenance_p").unwrap();
        let not_ha_eq_one = arena.not(ha_eq_one).unwrap();
        let target_implies_p = arena.or(not_ha_eq_one, p).unwrap();
        let not_p = arena.not(p).unwrap();

        let x = arena.declare("instance_provenance_x", sort).unwrap();
        let xv = arena.var(x);
        let fx = arena.apply(f, &[xv]).unwrap();
        let hx = arena.apply(h, &[xv]).unwrap();
        let generated_body = arena.eq(fx, one).unwrap();
        let generator = arena.forall(x, generated_body).unwrap();
        let false_sibling = arena.not(generated_body).unwrap();
        let target = arena.eq(hx, one).unwrap();
        let consumer_body = arena.or(false_sibling, target).unwrap();
        let consumer = arena.forall(x, consumer_body).unwrap();
        let assertions = vec![
            source_f_disequality,
            target_implies_p,
            not_p,
            generator,
            consumer,
        ];

        let source_ground = vec![source_f_disequality, target_implies_p, not_p];
        let mut ground = source_ground.clone();
        let mut session = IncrementalEmatchSession::new(&mut arena, &[generator, consumer]);
        let derivations = HashMap::new();
        session.extend_ground_with_derivations(&arena, &ground, &derivations);
        let first = session.lazy_clause_batches(&mut arena, None);
        let instance = first[0].units[0];
        let instance_certificate = first[0].instance_certificates[&instance].clone();
        assert_eq!(
            instance_certificate,
            QuantifierInstanceCertificate {
                assertion: generator,
                bindings: vec![a],
                instance,
            }
        );

        ground.push(instance);
        let mut derivations = HashMap::new();
        derivations.insert(
            instance,
            QuantifierGroundDerivation::Instance(instance_certificate.clone()),
        );
        session.extend_ground_with_derivations(&arena, &ground, &derivations);
        let second = session.lazy_clause_batches(&mut arena, None);
        assert_eq!(second[1].propagations.len(), 1);
        let propagation = &second[1].propagations[0];
        assert_eq!(
            propagation.derived_reasons,
            vec![QuantifierGroundDerivation::Instance(
                instance_certificate.clone()
            )]
        );
        assert!(check_quantifier_clause_propagation(
            &mut arena,
            &assertions,
            propagation
        ));

        let mut online = OnlineQuantifierClauseSession::new(&arena, &source_ground, None).unwrap();
        assert_eq!(
            online.add_checked_batch(&mut arena, &assertions, &[instance], &derivations),
            Some(CdcltOutcome::Sat)
        );
        let propagated = propagation.propagated_literal;
        let propagation_derivation =
            QuantifierGroundDerivation::Propagation(Box::new(propagation.clone()));
        assert!(check_quantifier_ground_derivation(
            &mut arena,
            &assertions,
            &propagation_derivation
        ));
        let propagation_derivations = HashMap::from([(propagated, propagation_derivation)]);
        assert_eq!(
            online.add_checked_batch(
                &mut arena,
                &assertions,
                &[propagated],
                &propagation_derivations,
            ),
            Some(CdcltOutcome::Unsat)
        );
        assert_eq!(online.inserted_clauses, 2);
        assert_eq!(online.solve_calls, 2);
        ground.push(propagated);
        assert_eq!(
            check_auto(&mut arena, &ground, &SolverConfig::default()).unwrap(),
            CheckResult::Unsat,
            "the retained refutation candidate must independently replay in QF"
        );

        let mut wrong = instance_certificate;
        wrong.bindings[0] = one;
        let wrong_derivations =
            HashMap::from([(instance, QuantifierGroundDerivation::Instance(wrong))]);
        let mut rejecting =
            OnlineQuantifierClauseSession::new(&arena, &source_ground, None).unwrap();
        assert_eq!(
            rejecting.add_checked_batch(&mut arena, &assertions, &[instance], &wrong_derivations,),
            None
        );
        assert_eq!(rejecting.inserted_clauses, 0);
        assert_eq!(
            prove_quantified_unsat_via_egraph(&mut arena, &assertions, &SolverConfig::default(),)
                .unwrap(),
            CheckResult::Unsat
        );
    }

    #[test]
    fn generated_ground_admission_requires_checked_source_provenance() {
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let zero = arena.bv_const(8, 0).unwrap();
        let one = arena.bv_const(8, 1).unwrap();
        let two = arena.bv_const(8, 2).unwrap();
        let three = arena.bv_const(8, 3).unwrap();
        let x = arena.declare("checked_admission_x", sort).unwrap();
        let x_term = arena.var(x);
        let body = arena.eq(x_term, zero).unwrap();
        let forall = arena.forall(x, body).unwrap();
        let assertions = vec![forall];

        let instance_one = arena.eq(one, zero).unwrap();
        let instance_two = arena.eq(two, zero).unwrap();
        let instance_three = arena.eq(three, zero).unwrap();
        let valid = QuantifierGroundDerivation::Instance(QuantifierInstanceCertificate {
            assertion: forall,
            bindings: vec![one],
            instance: instance_one,
        });
        let tampered = QuantifierGroundDerivation::Instance(QuantifierInstanceCertificate {
            assertion: forall,
            bindings: vec![two],
            instance: instance_one,
        });
        let candidates = HashMap::from([(instance_one, valid), (instance_two, tampered)]);
        let mut seen = HashSet::new();
        let mut ground = Vec::new();
        let mut retained = HashMap::new();
        let mut generations = TermGenerations::seed_sources(&arena, &assertions);

        assert_eq!(
            admit_generated_ground(
                &mut arena,
                &assertions,
                &[instance_one, instance_two, instance_three],
                &mut seen,
                &mut ground,
                &mut retained,
                &candidates,
                &mut generations,
                &mut AdmissionCensus::default(),
            ),
            vec![instance_one]
        );
        assert_eq!(ground, vec![instance_one]);
        assert_eq!(seen, HashSet::from([instance_one]));
        assert_eq!(retained.len(), 1);
        assert!(retained.contains_key(&instance_one));
    }

    /// Builds a ground set whose members sit at three distinct generations,
    /// returning `(arena, ground, generations)` with `ground[i]` at generation
    /// `i`. The shape is the same in every ladder test so the tests differ only
    /// in what they assert.
    fn ladder_fixture(
        conjuncts: &dyn Fn(&mut TermArena, TermId, TermId, TermId) -> Vec<TermId>,
    ) -> (TermArena, Vec<TermId>, TermGenerations) {
        let mut arena = TermArena::new();
        let carrier = arena.declare_uninterpreted_sort("LadS");
        let sort = Sort::Uninterpreted(carrier);
        let sym_a = arena.declare("lad_a", sort).unwrap();
        let sym_b = arena.declare("lad_b", sort).unwrap();
        let sym_c = arena.declare("lad_c", sort).unwrap();
        let a = arena.var(sym_a);
        let b = arena.var(sym_b);
        let c = arena.var(sym_c);
        let terms = conjuncts(&mut arena, a, b, c);
        assert_eq!(
            terms.len(),
            3,
            "the fixture is three conjuncts, one per generation"
        );
        // Generation 0 is seeded from the first conjunct alone, so the other
        // two are genuinely deeper rather than incidentally source vocabulary.
        let mut generations = TermGenerations::seed_sources(&arena, &terms[..1]);
        generations.record_admitted(&arena, terms[1], 1);
        generations.record_admitted(&arena, terms[2], 2);
        assert_eq!(generations.generation(terms[0]), 0);
        assert_eq!(generations.generation(terms[1]), 1);
        assert_eq!(generations.generation(terms[2]), 2);
        (arena, terms, generations)
    }

    /// ADR-2133. The ladder ascends and stops at the FIRST layer that refutes:
    /// here generation 0 alone is satisfiable and generation <= 1 is not, so
    /// exactly two layers run and the second one wins.
    ///
    /// A mutant that filters on the deepest generation instead of the layer
    /// (`<= deepest` for `<= layer`) refutes at layer 0 and dies here.
    #[test]
    fn the_generation_ladder_refutes_at_the_shallowest_layer_that_can() {
        let (mut arena, ground, generations) = ladder_fixture(&|arena, a, b, c| {
            let a_eq_b = arena.eq(a, b).unwrap();
            let not_a_eq_b = arena.not(a_eq_b).unwrap();
            let c_eq_c = arena.eq(c, c).unwrap();
            vec![a_eq_b, not_a_eq_b, c_eq_c]
        });
        let mut stats = QuantifierLoopStats::default();
        let mut cache = QuantifierTermCache::default();
        let outcome = generation_ladder_check(
            &mut arena,
            &ground,
            &SolverConfig::default(),
            None,
            &mut stats,
            &mut cache,
            &generations,
        )
        .unwrap();
        assert_eq!(outcome, Some(CheckResult::Unsat));
        assert_eq!(
            stats.ladder_refuted_at,
            Some(1),
            "generation 0 alone is satisfiable"
        );
        assert_eq!(
            stats.ladder_layers_checked, 2,
            "layers 0 and 1, and no more"
        );
        // Layer 0 is one conjunct, layer 1 is two: proper, ascending subsets.
        assert_eq!(stats.ladder_subset_terms, 3);
    }

    /// ADR-2133's soundness contract, and the reason it is not the brief's
    /// "a `sat` claimed with a non-empty lazy queue": this ladder never claims
    /// `sat` at all. What it must never do is let a layer's NON-refutation
    /// stand in for the full check. Here no proper layer refutes and the whole
    /// set does, so the ladder must report "nothing refuted" and
    /// `finish_quantified_ground_check` must still return `Unsat`.
    ///
    /// A mutant that returns `Some(CheckResult::Unknown(..))` instead of `None`
    /// when no layer refutes — i.e. swallows the full check — dies here.
    #[test]
    fn a_generation_ladder_that_refutes_nothing_must_not_swallow_the_full_check() {
        let (mut arena, ground, generations) = ladder_fixture(&|arena, a, b, c| {
            let a_eq_b = arena.eq(a, b).unwrap();
            let b_eq_c = arena.eq(b, c).unwrap();
            let a_eq_c = arena.eq(a, c).unwrap();
            let not_a_eq_c = arena.not(a_eq_c).unwrap();
            vec![a_eq_b, b_eq_c, not_a_eq_c]
        });
        let mut stats = QuantifierLoopStats::default();
        let mut cache = QuantifierTermCache::default();
        let outcome = generation_ladder_check(
            &mut arena,
            &ground,
            &SolverConfig::default(),
            None,
            &mut stats,
            &mut cache,
            &generations,
        )
        .unwrap();
        assert_eq!(outcome, None, "no proper layer refutes this set");
        assert_eq!(stats.ladder_refuted_at, None);
        assert_eq!(
            stats.ladder_layers_checked, 2,
            "both proper layers were tried"
        );

        // The whole point: the caller still reaches the full check and the
        // verdict is the one the full set licenses.
        let _guard = GenerationLadderGuard::set(1);
        let mut stats = QuantifierLoopStats::default();
        let mut cache = QuantifierTermCache::default();
        assert_eq!(
            finish_quantified_ground_check(
                &mut arena,
                &ground,
                &SolverConfig::default(),
                None,
                &mut stats,
                &mut cache,
                &generations,
                InstantiationLoopExit::Fixpoint,
                1,
            )
            .unwrap(),
            CheckResult::Unsat,
        );
    }

    /// ADR-2133 is OFF by default: with no guard and no environment override
    /// the ladder does not run, so the shipped path is unchanged.
    #[test]
    fn the_generation_ladder_is_off_in_the_shipped_configuration() {
        assert_eq!(GENERATION_LADDER_LEVEL, 0);
        let _guard = GenerationLadderGuard::set(0);
        assert!(!generation_ladder_enabled());
        let (mut arena, ground, generations) = ladder_fixture(&|arena, a, b, c| {
            let a_eq_b = arena.eq(a, b).unwrap();
            let not_a_eq_b = arena.not(a_eq_b).unwrap();
            let c_eq_c = arena.eq(c, c).unwrap();
            vec![a_eq_b, not_a_eq_b, c_eq_c]
        });
        let mut stats = QuantifierLoopStats::default();
        let mut cache = QuantifierTermCache::default();
        assert_eq!(
            finish_quantified_ground_check(
                &mut arena,
                &ground,
                &SolverConfig::default(),
                None,
                &mut stats,
                &mut cache,
                &generations,
                InstantiationLoopExit::Fixpoint,
                1,
            )
            .unwrap(),
            CheckResult::Unsat,
        );
        assert_eq!(
            stats.ladder_layers_checked, 0,
            "the ladder must not have run"
        );
        assert_eq!(stats.ladder_refuted_at, None);
    }

    /// Z3-style instantiation generations (T2.6.4, `qi_queue.cpp` cost
    /// `(+ weight generation)`): source-assertion subterms are generation 0 —
    /// including constants that only occur under a binder — an instance bound
    /// over source terms is generation 1, and an instance bound over a term
    /// first introduced by a generation-1 instance is generation 2. This is
    /// the ordering key that keeps flood-regime deferred admission
    /// shallow-first (see [`FLOOD_ROUND_ADMISSION_CAP`]).
    #[test]
    fn term_generations_stage_derived_instances_behind_source_instances() {
        let mut arena = TermArena::new();
        let carrier = arena.declare_uninterpreted_sort("GenS");
        let sort = Sort::Uninterpreted(carrier);
        let map_fn = arena.declare_fun("gen_f", &[sort], sort).unwrap();
        let left = arena.declare("gen_c", sort).unwrap();
        let right = arena.declare("gen_d", sort).unwrap();
        let binder = arena.declare("gen_x", sort).unwrap();
        let xv = arena.var(binder);
        let f_x = arena.apply(map_fn, &[xv]).unwrap();
        let body = arena.eq(f_x, xv).unwrap();
        let forall = arena.forall(binder, body).unwrap();
        let cv = arena.var(left);
        let dv = arena.var(right);
        let c_eq_d = arena.eq(cv, dv).unwrap();
        let ground = arena.not(c_eq_d).unwrap();

        let assertions = vec![forall, ground];
        let mut generations = TermGenerations::seed_sources(&arena, &assertions);
        assert_eq!(generations.generation(cv), 0);
        // A constant living only under the binder is still source vocabulary.
        assert_eq!(generations.generation(f_x), 0);

        let f_c = arena.apply(map_fn, &[cv]).unwrap();
        let instance_one = arena.eq(f_c, cv).unwrap();
        let first = QuantifierGroundDerivation::Instance(QuantifierInstanceCertificate {
            assertion: forall,
            bindings: vec![cv],
            instance: instance_one,
        });
        assert_eq!(generations.derivation_generation(&first), 1);
        generations.record_admitted(&arena, instance_one, 1);
        assert_eq!(generations.generation(f_c), 1);
        // Source subterms keep their shallower generation on re-encounter.
        assert_eq!(generations.generation(cv), 0);

        let f_f_c = arena.apply(map_fn, &[f_c]).unwrap();
        let instance_two = arena.eq(f_f_c, f_c).unwrap();
        let second = QuantifierGroundDerivation::Instance(QuantifierInstanceCertificate {
            assertion: forall,
            bindings: vec![f_c],
            instance: instance_two,
        });
        assert_eq!(generations.derivation_generation(&second), 2);
    }

    #[test]
    #[allow(clippy::many_single_char_names, clippy::similar_names)]
    fn online_quantifier_session_mixes_full_clause_and_dynamic_disequality() {
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let a = arena.bv_var("online_clause_a", 8).unwrap();
        let b = arena.bv_var("online_clause_b", 8).unwrap();
        let f = arena.declare_fun("online_clause_f", &[sort], sort).unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let fb = arena.apply(f, &[b]).unwrap();
        let a_eq_b = arena.eq(a, b).unwrap();

        let x = arena.declare("online_clause_x", sort).unwrap();
        let xv = arena.var(x);
        let x_eq_a = arena.eq(xv, a).unwrap();
        let not_x_eq_a = arena.not(x_eq_a).unwrap();
        let fx = arena.apply(f, &[xv]).unwrap();
        let fx_eq_fa = arena.eq(fx, fa).unwrap();
        let congruence_body = arena.or(not_x_eq_a, fx_eq_fa).unwrap();
        let congruence_universal = arena.forall(x, congruence_body).unwrap();
        let disequality_body = arena.not(fx_eq_fa).unwrap();
        let disequality_universal = arena.forall(x, disequality_body).unwrap();
        let b_eq_a = arena.eq(b, a).unwrap();
        let not_b_eq_a = arena.not(b_eq_a).unwrap();
        let fb_eq_fa = arena.eq(fb, fa).unwrap();
        let full_instance = arena.or(not_b_eq_a, fb_eq_fa).unwrap();
        let disequality_instance = arena.not(fb_eq_fa).unwrap();
        let assertions = vec![a_eq_b, congruence_universal, disequality_universal];
        let full_derivation = QuantifierGroundDerivation::Instance(QuantifierInstanceCertificate {
            assertion: congruence_universal,
            bindings: vec![b],
            instance: full_instance,
        });
        let disequality_derivation =
            QuantifierGroundDerivation::Instance(QuantifierInstanceCertificate {
                assertion: disequality_universal,
                bindings: vec![b],
                instance: disequality_instance,
            });
        let mut online = OnlineQuantifierClauseSession::new(&arena, &[a_eq_b], None).unwrap();
        assert_eq!(
            online.add_checked_batch(
                &mut arena,
                &assertions,
                &[full_instance],
                &HashMap::from([(full_instance, full_derivation.clone())]),
            ),
            Some(CdcltOutcome::Sat)
        );
        assert_eq!(
            online.add_checked_batch(
                &mut arena,
                &assertions,
                &[disequality_instance],
                &HashMap::from([(disequality_instance, disequality_derivation)]),
            ),
            Some(CdcltOutcome::Unsat)
        );
        assert_eq!(online.inserted_clauses, 2);
        assert_eq!(online.atom_variables.len(), 3);

        let mut limited = OnlineQuantifierClauseSession::new(&arena, &[a_eq_b], None).unwrap();
        limited.limits.variables = limited.solver.variable_count();
        assert_eq!(
            limited.add_checked_batch(
                &mut arena,
                &assertions,
                &[full_instance],
                &HashMap::from([(full_instance, full_derivation)]),
            ),
            None
        );
        assert_eq!(limited.inserted_clauses, 0);

        let ground = [a_eq_b, full_instance, disequality_instance];
        assert_eq!(
            check_auto(&mut arena, &ground, &SolverConfig::default()).unwrap(),
            CheckResult::Unsat
        );
        let mut replay_stats = QuantifierLoopStats::default();
        let mut replay_cache = QuantifierTermCache::default();
        assert!(
            replay_online_refutation(
                &mut arena,
                &ground,
                &SolverConfig::default(),
                None,
                &mut replay_stats,
                &mut replay_cache,
            )
            .unwrap()
        );
        assert!(
            !replay_online_refutation(
                &mut arena,
                &[a_eq_b],
                &SolverConfig::default(),
                None,
                &mut replay_stats,
                &mut replay_cache,
            )
            .unwrap(),
            "an online outcome cannot bypass a non-refuting final QF query"
        );
    }

    /// A ground set holding ONE `EUF` equality and ONE integer comparison — the
    /// UFLIA shape ADR-2113's 53 cores are made of, in miniature.
    fn ground_session_arithmetic_fixture(arena: &mut TermArena) -> (Vec<TermId>, TermId, TermId) {
        let sort = Sort::Int;
        let f = arena.declare_fun("qgs_f", &[sort], sort).unwrap();
        let a = arena.declare("qgs_a", sort).unwrap();
        let av = arena.var(a);
        let fa = arena.apply(f, &[av]).unwrap();
        let one = arena.int_const(1);
        let fa_eq_a = arena.eq(fa, av).unwrap();
        let a_lt_one = arena.int_lt(av, one).unwrap();
        (vec![fa_eq_a, a_lt_one], fa_eq_a, a_lt_one)
    }

    /// ADR-2124, the whole point of the lane in one assertion.
    ///
    /// The shipped level declines a ground set the moment an integer comparison
    /// appears in it, which is why `online_clauses` stays `None` on every UFLIA
    /// file and the loop takes the COLD branch of the interleaved check for its
    /// whole run — re-solving the accumulated set on each of its first seven
    /// rounds and then on 7, 15, 31, … Level 1 abstracts the comparison, the
    /// session exists, and the first seven per-round re-solves go away.
    ///
    /// Both halves are asserted here on purpose: a test that only showed level 1
    /// working would pass just as well if level 0 had silently started working
    /// too, and then the A/B's OFF arm would not be the shipped behaviour.
    #[test]
    fn ground_session_level_1_hosts_an_arithmetic_ground_set_level_0_refuses() {
        let mut arena = TermArena::new();
        let (ground, _, _) = ground_session_arithmetic_fixture(&mut arena);

        assert_eq!(ground_session_level(), 0, "the shipped level must be 0");
        assert!(
            OnlineQuantifierClauseSession::new(&arena, &ground, None).is_none(),
            "level 0 must keep refusing an arithmetic ground set, byte for byte"
        );

        let _guard = GroundSessionLevelGuard::set(1);
        let session = OnlineQuantifierClauseSession::new(&arena, &ground, None);
        assert!(
            session.is_some(),
            "level 1 must host an arithmetic ground set -- otherwise the loop \
             re-solves the accumulated set from scratch on each of its first \
             seven rounds"
        );
        let session = session.unwrap();
        assert_eq!(
            session.opaque_variables.len(),
            1,
            "exactly the one integer comparison should have been abstracted"
        );
    }

    /// ADR-2130: the two ground-check schedules differ by exactly the leading
    /// rounds, and agree forever after.
    ///
    /// The differing set is DERIVED by running both schedules, not written down
    /// as a list. A test that asserted the literal `{0,1,2,3,4,5,6}` would be
    /// measuring the maintainer's memory of `MAX_INSTANTIATION_ROUNDS`, and
    /// that memory is exactly what was wrong: this file, the config-registry
    /// entry and ADR-2124's first draft all claimed a live session SUPPRESSES
    /// the check, which would make the differing set infinite.
    ///
    /// The second assertion is the one that refutes the suppression reading
    /// directly: past the split the two schedules fire on the SAME rounds, so a
    /// live session pays every check the session-less loop pays from there on.
    #[test]
    fn the_two_ground_check_schedules_differ_by_exactly_the_leading_rounds() {
        let with_session = GroundCheckSchedule::for_session(true);
        let without = GroundCheckSchedule::for_session(false);
        assert_eq!(with_session, GroundCheckSchedule::ExponentialOnly);
        assert_eq!(without, GroundCheckSchedule::PerRoundThenExponential);

        let differ: Vec<usize> = (0..256)
            .filter(|&round| with_session.due(round) != without.due(round))
            .collect();
        let expected: Vec<usize> = (0..ground_check_split_round()).collect();
        assert_eq!(
            differ, expected,
            "the schedules must differ on exactly the leading rounds; a longer \
             list means a live session suppresses checks it does not suppress"
        );
        assert!(
            !differ.is_empty(),
            "an EMPTY differing set would make this test vacuous -- the two \
             schedules would be the same schedule and the lever would be inert"
        );

        for round in ground_check_split_round()..256 {
            assert_eq!(
                with_session.due(round),
                without.due(round),
                "past the split the schedules must AGREE on round {round}"
            );
        }
    }

    /// The session-less helper is the named schedule, not a second copy of it.
    ///
    /// `interleaved_check_due` is the historical entry point and is still
    /// called; if it ever stops agreeing with the schedule it claims to be, the
    /// two conditions have drifted apart again -- which is the state this type
    /// was introduced to end.
    #[test]
    fn the_historical_helper_agrees_with_the_named_schedule() {
        for round in 0..256 {
            assert_eq!(
                interleaved_check_due(round),
                GroundCheckSchedule::PerRoundThenExponential.due(round),
                "round {round}"
            );
        }
    }

    /// ADR-2130: level 2 HOSTS the comparison level 1 abstracts.
    ///
    /// Three arms, because two would not separate the three behaviours this
    /// lever sits between. Level 0 must still refuse the ground set outright
    /// (the shipped arm, byte for byte). Level 1 must build the session with
    /// the comparison ABSTRACTED — one opaque variable, no theory atom for it.
    /// Level 2 must build the session with the comparison HOSTED — zero opaque
    /// variables, and the arithmetic sub-theory present.
    ///
    /// The opaque count is the discriminating observation and is asserted at
    /// both levels rather than only at 2: a level-2 session that had silently
    /// kept abstracting would still exist, still be `Some`, and still pass
    /// every liveness check, while doing exactly what level 1 does.
    #[test]
    fn ground_session_level_2_hosts_the_comparison_level_1_abstracts() {
        let mut arena = TermArena::new();
        let (ground, _, _) = ground_session_arithmetic_fixture(&mut arena);

        assert_eq!(ground_session_level(), 0, "the shipped level must be 0");
        assert!(
            OnlineQuantifierClauseSession::new(&arena, &ground, None).is_none(),
            "level 0 must keep refusing an arithmetic ground set, byte for byte"
        );

        {
            let _guard = GroundSessionLevelGuard::set(1);
            let mut session = OnlineQuantifierClauseSession::new(&arena, &ground, None)
                .expect("level 1 builds the session by abstracting");
            assert_eq!(
                session.opaque_variables.len(),
                1,
                "level 1 abstracts the one integer comparison"
            );
            assert!(
                !session.solver.theory().hosts_arithmetic(),
                "level 1 must NOT build an arithmetic sub-theory -- if it does, \
                 ADR-2124's measured arm is no longer what it measured"
            );
        }

        let _guard = GroundSessionLevelGuard::set(2);
        let mut session = OnlineQuantifierClauseSession::new(&arena, &ground, None)
            .expect("level 2 builds the session by hosting");
        assert_eq!(
            session.opaque_variables.len(),
            0,
            "level 2 must abstract NOTHING here -- the comparison is hosted, and \
             an abstracted atom is one the session can never refute through"
        );
        assert!(
            session.solver.theory().hosts_arithmetic(),
            "level 2 must build the arithmetic sub-theory"
        );
    }

    /// The capability difference, measured through the SESSION rather than the
    /// theory: a ground set whose only refutation is arithmetic.
    ///
    /// `a < 1 ∧ a > 5` alongside an `EUF` equality. Level 1 abstracts both
    /// comparisons to free propositional variables, so its skeleton is
    /// satisfiable and the session reports `Sat`. Level 2 hosts them and the
    /// session reports `Unsat`.
    ///
    /// **Both arms are asserted.** A test that only showed level 2 refuting
    /// would pass against a session that refutes everything, which is the
    /// failure mode that matters here.
    #[test]
    fn ground_session_level_2_refutes_an_arithmetic_ground_set_level_1_cannot() {
        let mut arena = TermArena::new();
        let a = arena.declare("qsa2_a", Sort::Int).unwrap();
        let av = arena.var(a);
        let b = arena.declare("qsa2_b", Sort::Int).unwrap();
        let bv = arena.var(b);
        let one = arena.int_const(1);
        let five = arena.int_const(5);
        let ground = vec![
            arena.eq(av, bv).unwrap(),
            arena.int_lt(av, one).unwrap(),
            arena.int_gt(av, five).unwrap(),
        ];

        {
            let _guard = GroundSessionLevelGuard::set(1);
            let mut session = OnlineQuantifierClauseSession::new(&arena, &ground, None)
                .expect("level 1 builds the session");
            assert_eq!(
                session.solve_current(),
                CdcltOutcome::Sat,
                "an abstracted comparison carries no arithmetic, so the level-1 \
                 skeleton is satisfiable -- this is the weakness being removed"
            );
        }

        let _guard = GroundSessionLevelGuard::set(2);
        let mut session = OnlineQuantifierClauseSession::new(&arena, &ground, None)
            .expect("level 2 builds the session");
        assert_eq!(
            session.solve_current(),
            CdcltOutcome::Unsat,
            "level 2 hosts the comparisons and must refute through them"
        );
    }

    /// The abstraction is a WEAKENING and must never manufacture a refutation.
    ///
    /// The ground set below is satisfiable, and it stays satisfiable as checked
    /// instances arrive across three separate batches, each after the previous
    /// solve has left a trail behind it.
    ///
    /// **THE STALE-CLAUSE HAZARD HAS NO MECHANISM HERE, AND THAT IS A MEASURED
    /// RESULT RATHER THAN AN ASSUMPTION.** Removing `add_checked_batch`'s
    /// `unwind_to_root()` — the call that looks like the guard against
    /// inserting a permanent clause under a live trail — kills nothing in this
    /// module (ADR-2124, mutation `qinst-ground-session`, SURVIVED).
    /// `NativeIncrementalCdcl::add_clause`
    /// (`crates/axeyum-cnf/src/proof_sat/incremental.rs:486`) calls
    /// `between_solves()` itself, unconditionally, so a clause is always
    /// registered into an unassigned solver whether or not the caller asked.
    /// What the session's own call buys is LIVENESS: it closes the previous
    /// solve's theory epoch so `EufTheory::add_atom_at_root`, reached from
    /// `ensure_atom` before the batch's first `add_clause`, accepts a
    /// registration instead of refusing it. The mutation that measures THAT is
    /// `qinst-online-session-epoch`, against a fixture whose batch registers a
    /// real EUF atom — which this one cannot, because its instances abstract to
    /// opaque variables and those need no epoch.
    ///
    /// The independent `check_auto` at the end is the control: it says the set
    /// really is satisfiable, so an `Unsat` from the session would be a
    /// manufactured one and not a correct verdict on a set the fixture got
    /// wrong.
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn ground_session_level_1_never_manufactures_an_unsat_on_a_satisfiable_set() {
        let _guard = GroundSessionLevelGuard::set(1);
        let mut arena = TermArena::new();
        let sort = Sort::Int;
        let f = arena.declare_fun("qgs_sat_f", &[sort], sort).unwrap();
        let a = arena.declare("qgs_sat_a", sort).unwrap();
        let b = arena.declare("qgs_sat_b", sort).unwrap();
        let c = arena.declare("qgs_sat_c", sort).unwrap();
        let (av, bv, cv) = (arena.var(a), arena.var(b), arena.var(c));
        let ten = arena.int_const(10);
        let fa = arena.apply(f, &[av]).unwrap();
        let fb = arena.apply(f, &[bv]).unwrap();
        let fc = arena.apply(f, &[cv]).unwrap();
        // The seed: one EUF equality and one comparison, both satisfiable.
        let fa_eq_fb = arena.eq(fa, fb).unwrap();
        let a_lt_ten = arena.int_lt(av, ten).unwrap();
        let ground = vec![fa_eq_fb, a_lt_ten];
        let mut session = OnlineQuantifierClauseSession::new(&arena, &ground, None)
            .expect("level 1 hosts the arithmetic seed");

        // Three batches of checked instances of ONE asserted universal, each
        // arriving after the previous solve has put decisions on the trail.
        let x = arena.declare("qgs_sat_x", sort).unwrap();
        let xv = arena.var(x);
        let fx = arena.apply(f, &[xv]).unwrap();
        let body = arena.int_lt(fx, ten).unwrap();
        let universal = arena.forall(x, body).unwrap();
        let assertions = vec![fa_eq_fb, a_lt_ten, universal];

        for (round, &argument) in [av, bv, cv].iter().enumerate() {
            let fx_at = arena.apply(f, &[argument]).unwrap();
            let instance = arena.int_lt(fx_at, ten).unwrap();
            let certificate = QuantifierInstanceCertificate {
                assertion: universal,
                bindings: vec![argument],
                instance,
            };
            let derivation = QuantifierGroundDerivation::Instance(certificate);
            assert!(
                check_quantifier_ground_derivation(&mut arena, &assertions, &derivation),
                "round {round}: the fixture's own instance must be a checked consequence"
            );
            let derivations = HashMap::from([(instance, derivation)]);
            let outcome =
                session.add_checked_batch(&mut arena, &assertions, &[instance], &derivations);
            assert_eq!(
                outcome,
                Some(CdcltOutcome::Sat),
                "round {round}: the abstraction may only WEAKEN, so a satisfiable \
                 accumulated set must never come back refuted"
            );
        }
        assert_eq!(session.solve_calls, 3);

        // Independent control: the set really is satisfiable, so the `Sat`
        // above is the right answer and not a coincidence of a vacuous session.
        let mut full = ground.clone();
        full.push(arena.int_lt(fc, ten).unwrap());
        assert_ne!(
            check_auto(&mut arena, &full, &SolverConfig::default()).unwrap(),
            CheckResult::Unsat,
            "the fixture's ground set must be satisfiable for the assertion above \
             to mean anything"
        );
    }

    /// One abstracted term, one variable — across the construction boundary.
    ///
    /// The comparison in the SEED is abstracted by `EufEncoder`; the same
    /// comparison arriving later inside an instance is abstracted by
    /// `ensure_opaque_variable`. Those are two different code paths, and if they
    /// disagreed the session would hold two unrelated variables for one term:
    /// still sound (two free variables are weaker than one), but it would lose
    /// every refutation that needs the two occurrences to agree.
    #[test]
    fn ground_session_level_1_reuses_one_variable_per_abstracted_term() {
        let _guard = GroundSessionLevelGuard::set(1);
        let mut arena = TermArena::new();
        let (ground, _, a_lt_one) = ground_session_arithmetic_fixture(&mut arena);
        let session = OnlineQuantifierClauseSession::new(&arena, &ground, None).unwrap();
        let seeded = *session
            .opaque_variables
            .get(&a_lt_one)
            .expect("the seed's comparison is abstracted at construction");

        let mut session = session;
        assert_eq!(
            session.ensure_opaque_variable(a_lt_one),
            Some(seeded),
            "the later path must reuse the variable the encoder already allocated"
        );
        assert_eq!(
            session.opaque_variables.len(),
            1,
            "reuse must not allocate a second variable for one term"
        );
        // And it is NOT a theory atom: handing it to `EufTheory` is the failure
        // this routing exists to avoid.
        assert!(
            !session.atom_variables.contains_key(&a_lt_one),
            "an abstracted comparison must never enter the theory's atom map"
        );
        assert!(
            !session.atom_terms.contains(&a_lt_one),
            "an abstracted comparison must never be proposed as a candidate equality"
        );
    }

    /// A ground set with NO `EUF` atom is declined even at level 1.
    ///
    /// Such a session is a pure Boolean skeleton: it can refute nothing the cold
    /// route's own skeleton would not, and because its mere EXISTENCE suppresses
    /// the interleaved cold check (`online_clauses.is_none()` is the loop's
    /// gate), keeping it would trade a real check for a vacuous one.
    #[test]
    fn ground_session_level_1_declines_a_ground_set_with_no_theory_atom() {
        let _guard = GroundSessionLevelGuard::set(1);
        let mut arena = TermArena::new();
        let a = arena.int_var("qgs_bare_a").unwrap();
        let one = arena.int_const(1);
        let comparison = arena.int_lt(a, one).unwrap();
        assert!(
            OnlineQuantifierClauseSession::new(&arena, &[comparison], None).is_none(),
            "a purely propositional session must not displace the cold check"
        );
    }

    #[test]
    fn online_quantifier_session_declines_unsupported_boolean_skeleton() {
        let mut arena = TermArena::new();
        let left = arena.bv_var("online_decline_left", 8).unwrap();
        let right = arena.bv_var("online_decline_right", 8).unwrap();
        let comparison = arena.bv_ult(left, right).unwrap();
        assert!(OnlineQuantifierClauseSession::new(&arena, &[comparison], None).is_none());
        assert_ne!(
            check_auto(&mut arena, &[comparison], &SolverConfig::default()).unwrap(),
            CheckResult::Unsat,
            "declining the accelerator must leave the ordinary QF result intact"
        );

        let equality = arena.eq(left, right).unwrap();
        for limits in [
            OnlineQuantifierLimits {
                variables: 0,
                clauses: usize::MAX,
                literals: usize::MAX,
            },
            OnlineQuantifierLimits {
                variables: usize::MAX,
                clauses: 0,
                literals: usize::MAX,
            },
            OnlineQuantifierLimits {
                variables: usize::MAX,
                clauses: usize::MAX,
                literals: 0,
            },
        ] {
            assert!(
                OnlineQuantifierClauseSession::new_with_limits(&arena, &[equality], None, limits,)
                    .is_none()
            );
        }
    }

    #[test]
    fn ground_count_limit_replays_an_available_qf_refutation() {
        let mut arena = TermArena::new();
        let false_term = arena.bool_const(false);
        let sort = Sort::BitVec(8);
        let function = arena.declare_fun("ground_limit_f", &[sort], sort).unwrap();
        let x = arena.declare("ground_limit_x", sort).unwrap();
        let xv = arena.var(x);
        let fx = arena.apply(function, &[xv]).unwrap();
        let reflexive = arena.eq(fx, fx).unwrap();
        let universal = arena.forall(x, reflexive).unwrap();
        let mut assertions = vec![false_term; MAX_GROUND_TERMS + 1];
        assertions.push(universal);

        let mut stats = QuantifierLoopStats::default();
        assert_eq!(
            prove_quantified_unsat_via_egraph_impl(
                &mut arena,
                &assertions,
                &[],
                &SolverConfig::default(),
                None,
                true,
                true,
                &mut stats,
                // tests exercise the verdict, not certification: an empty
                // anchor never matches the working list, so no certificate
                // is built and none is claimed.
                &[],
                &mut None,
            )
            .unwrap(),
            CheckResult::Unsat
        );
        assert_eq!(stats.qf_checks, 1);
    }

    #[test]
    #[allow(clippy::many_single_char_names, clippy::too_many_lines)]
    fn scoped_sat_candidate_equality_unlocks_nested_trigger_and_then_pops() {
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let a = arena.bv_var("candidate_match_a", 8).unwrap();
        let b = arena.bv_var("candidate_match_b", 8).unwrap();
        let c = arena.bv_var("candidate_match_c", 8).unwrap();
        let p = arena.bool_var("candidate_match_p").unwrap();
        let f = arena
            .declare_fun("candidate_match_f", &[sort], sort)
            .unwrap();
        let g = arena
            .declare_fun("candidate_match_g", &[sort], sort)
            .unwrap();
        let gb = arena.apply(g, &[b]).unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let a_eq_gb = arena.eq(a, gb).unwrap();
        let branch = arena.or(a_eq_gb, p).unwrap();
        let not_p = arena.not(p).unwrap();
        let fa_eq_c = arena.eq(fa, c).unwrap();

        let x = arena.declare("candidate_match_x", sort).unwrap();
        let xv = arena.var(x);
        let gx = arena.apply(g, &[xv]).unwrap();
        let fgx = arena.apply(f, &[gx]).unwrap();
        let fgx_eq_c = arena.eq(fgx, c).unwrap();
        let body = arena.not(fgx_eq_c).unwrap();
        let universal = arena.forall(x, body).unwrap();
        let assertions = vec![branch, not_p, fa_eq_c, universal];

        let mut baseline_arena = arena.clone();
        let mut baseline_stats = QuantifierLoopStats::default();
        let baseline_started = Instant::now();
        let baseline = prove_quantified_unsat_via_egraph_impl(
            &mut baseline_arena,
            &assertions,
            &[],
            &SolverConfig::default(),
            None,
            true,
            false,
            &mut baseline_stats,
            // tests exercise the verdict, not certification: an empty
            // anchor never matches the working list, so no certificate
            // is built and none is claimed.
            &[],
            &mut None,
        )
        .unwrap();
        let baseline_elapsed = baseline_started.elapsed();
        // Historically the baseline (scoped candidate equalities disabled)
        // stayed `Unknown`: the nested trigger `f(g(x))` had no ground
        // application to match. Term invention now seeds `f(g(b))` from the
        // free constants at the fixpoint, so the baseline refutes too — the
        // candidate arm below still verifies the scoped-candidate machinery
        // (its stats prove the candidate schedule ran and admitted the
        // instance before invention was ever consulted).
        assert_eq!(baseline, CheckResult::Unsat);

        let mut candidate_arena = arena.clone();
        let mut candidate_stats = QuantifierLoopStats::default();
        let candidate_started = Instant::now();
        let candidate = prove_quantified_unsat_via_egraph_impl(
            &mut candidate_arena,
            &assertions,
            &[],
            &SolverConfig::default(),
            None,
            true,
            true,
            &mut candidate_stats,
            // tests exercise the verdict, not certification: an empty
            // anchor never matches the working list, so no certificate
            // is built and none is claimed.
            &[],
            &mut None,
        )
        .unwrap();
        let candidate_elapsed = candidate_started.elapsed();
        assert_eq!(candidate, CheckResult::Unsat);
        assert_eq!(candidate_stats.candidate_checks, 1);
        assert!(candidate_stats.candidate_equalities >= 2);
        assert_eq!(candidate_stats.candidate_instances, 1);
        assert_eq!(candidate_stats.candidate_pattern_executions, 1);
        assert_eq!(candidate_stats.candidate_applications_scanned, 1);
        eprintln!(
            "SAT-candidate decision target: baseline={baseline:?} candidate={candidate:?} baseline_qf_checks={} candidate_qf_checks={} online_solves={} candidate_checks={} candidate_instances={} baseline_us={} candidate_us={}",
            baseline_stats.qf_checks,
            candidate_stats.qf_checks,
            candidate_stats.online_solves,
            candidate_stats.candidate_checks,
            candidate_stats.candidate_instances,
            baseline_elapsed.as_micros(),
            candidate_elapsed.as_micros(),
        );

        let ground = [branch, not_p, fa_eq_c];
        let mut matcher = IncrementalEmatchSession::new(&mut arena, &[universal]);
        matcher.extend_ground(&arena, &ground);
        assert!(
            matcher.lazy_clause_batches(&mut arena, None)[0]
                .instance_certificates
                .is_empty()
        );
        let scoped = matcher
            .scoped_candidate_instances(&mut arena, &[a_eq_gb, fa_eq_c], None)
            .unwrap();
        assert_eq!(scoped.batch.urgent.len(), 1);
        let a_node = matcher.bridge.term_to_node[&a];
        let gb_node = matcher.bridge.term_to_node[&gb];
        assert!(
            !matcher.bridge.egraph.equal(a_node, gb_node),
            "candidate equality must be popped before an instance leaves the matcher"
        );
        assert!(
            matcher.lazy_clause_batches(&mut arena, None)[0]
                .instance_certificates
                .is_empty()
        );
        assert!(
            matcher
                .scoped_candidate_instances_with_limits(
                    &mut arena,
                    &[a_eq_gb],
                    MAX_CANDIDATE_EQUALITIES,
                    0,
                    None,
                )
                .is_none()
        );
        assert!(
            matcher
                .scoped_candidate_instances_with_limits(
                    &mut arena,
                    &[a_eq_gb],
                    0,
                    MAX_CANDIDATE_APPLICATIONS,
                    None,
                )
                .is_none()
        );

        let optional_branch_assertions = [branch, fa_eq_c, universal];
        assert!(
            !matches!(
                prove_quantified_unsat_via_egraph(
                    &mut arena,
                    &optional_branch_assertions,
                    &SolverConfig::default(),
                )
                .unwrap(),
                CheckResult::Unsat
            ),
            "a candidate from one optional equality branch cannot refute another branch"
        );
        let not_a_eq_gb = arena.not(a_eq_gb).unwrap();
        let disequality_branch = arena.or(not_a_eq_gb, p).unwrap();
        let disequality_assertions = [disequality_branch, not_p, fa_eq_c, universal];
        assert!(
            !matches!(
                prove_quantified_unsat_via_egraph(
                    &mut arena,
                    &disequality_assertions,
                    &SolverConfig::default(),
                )
                .unwrap(),
                CheckResult::Unsat
            ),
            "a false equality atom must not appear in the true-candidate snapshot"
        );
        let positive_universal = arena.forall(x, fgx_eq_c).unwrap();
        let positive_assertions = [branch, not_p, fa_eq_c, positive_universal];
        assert!(
            !matches!(
                prove_quantified_unsat_via_egraph(
                    &mut arena,
                    &positive_assertions,
                    &SolverConfig::default(),
                )
                .unwrap(),
                CheckResult::Unsat
            ),
            "candidate matching a satisfiable positive universal must remain non-UNSAT"
        );
    }

    #[test]
    #[allow(clippy::many_single_char_names, clippy::too_many_lines)]
    fn scoped_candidate_paths_match_full_scan_with_one_of_many_patterns() {
        const PATTERNS: usize = 64;
        const REPEATS: usize = 128;

        let mut arena = TermArena::new();
        let sort = Sort::BitVec(16);
        let c = arena.bv_var("candidate_paths_c", 16).unwrap();
        let mut ground = Vec::new();
        let mut universals = Vec::new();
        let mut candidate_equality = None;
        let mut candidate_binding = None;

        for index in 0..PATTERNS {
            let a = arena
                .bv_var(&format!("candidate_paths_a_{index}"), 16)
                .unwrap();
            let b = arena
                .bv_var(&format!("candidate_paths_b_{index}"), 16)
                .unwrap();
            let p = arena
                .bool_var(&format!("candidate_paths_p_{index}"))
                .unwrap();
            let f = arena
                .declare_fun(&format!("candidate_paths_f_{index}"), &[sort], sort)
                .unwrap();
            let g = arena
                .declare_fun(&format!("candidate_paths_g_{index}"), &[sort], sort)
                .unwrap();
            let gb = arena.apply(g, &[b]).unwrap();
            let fa = arena.apply(f, &[a]).unwrap();
            let equality = arena.eq(a, gb).unwrap();
            ground.push(arena.or(equality, p).unwrap());
            ground.push(arena.eq(fa, c).unwrap());

            let x = arena
                .declare(&format!("candidate_paths_x_{index}"), sort)
                .unwrap();
            let xv = arena.var(x);
            let gx = arena.apply(g, &[xv]).unwrap();
            let fgx = arena.apply(f, &[gx]).unwrap();
            let body_equality = arena.eq(fgx, c).unwrap();
            let body = arena.not(body_equality).unwrap();
            universals.push(arena.forall(x, body).unwrap());
            if index == 0 {
                candidate_equality = Some(equality);
                candidate_binding = Some(b);
            }
        }

        let candidate_equality = candidate_equality.unwrap();
        let candidate_binding = candidate_binding.unwrap();
        let mut matcher = IncrementalEmatchSession::new(&mut arena, &universals);
        matcher.extend_ground(&arena, &ground);
        let initial = matcher.lazy_clause_batches(&mut arena, None);
        assert!(
            initial
                .iter()
                .all(|batch| batch.instance_certificates.is_empty())
        );

        let scoped = matcher
            .scoped_candidate_instances(&mut arena, &[candidate_equality], None)
            .unwrap();
        assert_eq!(scoped.pattern_executions, 1);
        assert_eq!(scoped.applications_scanned, 1);
        assert_eq!(scoped.batch.urgent.len(), 1);
        let instance = scoped.batch.urgent[0];
        let QuantifierGroundDerivation::Instance(certificate) =
            &scoped.batch.derivations[&instance]
        else {
            unreachable!();
        };
        assert_eq!(certificate.bindings, vec![candidate_binding]);

        let (_, lhs, rhs) = equality_literal(&arena, candidate_equality).unwrap();
        let lhs = matcher.bridge.term_to_node[&lhs];
        let rhs = matcher.bridge.term_to_node[&rhs];
        matcher.bridge.egraph.push();
        matcher.bridge.egraph.merge(lhs, rhs, u32::MAX);
        let patterns = matcher.patterns.clone();
        let mut full_index = matcher.bridge.egraph.new_match_index();
        let full_matches = matcher
            .bridge
            .egraph
            .ematch_many_indexed(&patterns, &mut full_index);
        let full_tuples: Vec<Option<Vec<Vec<TermId>>>> = matcher
            .quantifiers
            .iter()
            .map(|quantifier| matcher.witness_tuples(quantifier, &full_matches))
            .collect();
        matcher.bridge.egraph.pop();
        let nonempty: Vec<&Vec<Vec<TermId>>> = full_tuples.iter().flatten().collect();
        assert_eq!(nonempty.len(), 1);
        assert_eq!(nonempty[0], &vec![vec![candidate_binding]]);
        assert!(scoped.pattern_executions < PATTERNS);

        let exact_started = Instant::now();
        for _ in 0..REPEATS {
            let result = matcher
                .scoped_candidate_instances(&mut arena, &[candidate_equality], None)
                .unwrap();
            std::hint::black_box(result.batch.urgent.len());
        }
        let exact_elapsed = exact_started.elapsed();
        let full_started = Instant::now();
        for _ in 0..REPEATS {
            matcher.bridge.egraph.push();
            matcher.bridge.egraph.merge(lhs, rhs, u32::MAX);
            let mut full_index = matcher.bridge.egraph.new_match_index();
            let full_matches = matcher
                .bridge
                .egraph
                .ematch_many_indexed(&patterns, &mut full_index);
            let tuple_count = matcher
                .quantifiers
                .iter()
                .filter_map(|quantifier| matcher.witness_tuples(quantifier, &full_matches))
                .map(|tuples| tuples.len())
                .sum::<usize>();
            std::hint::black_box(tuple_count);
            matcher.bridge.egraph.pop();
        }
        let full_elapsed = full_started.elapsed();
        eprintln!(
            "SAT-candidate path target: patterns={PATTERNS} repeats={REPEATS} exact_pattern_executions={} exact_applications={} full_pattern_executions={PATTERNS} exact_us={} full_us={}",
            scoped.pattern_executions,
            scoped.applications_scanned,
            exact_elapsed.as_micros(),
            full_elapsed.as_micros(),
        );
    }

    #[test]
    #[allow(
        clippy::many_single_char_names,
        clippy::similar_names,
        clippy::too_many_lines
    )]
    fn recursive_provenance_table_is_exact_and_canonical() {
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let zero = arena.bv_const(8, 0).unwrap();
        let one = arena.bv_const(8, 1).unwrap();
        let a = arena.bv_var("provenance_table_a", 8).unwrap();
        let f = arena
            .declare_fun("provenance_table_f", &[sort], sort)
            .unwrap();
        let g = arena
            .declare_fun("provenance_table_g", &[sort], sort)
            .unwrap();
        let h = arena
            .declare_fun("provenance_table_h", &[sort], sort)
            .unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let ga = arena.apply(g, &[a]).unwrap();
        let ha = arena.apply(h, &[a]).unwrap();
        let fa_eq_zero = arena.eq(fa, zero).unwrap();
        let source_f_disequality = arena.not(fa_eq_zero).unwrap();
        let ga_eq_zero = arena.eq(ga, zero).unwrap();
        let q = arena.bool_var("provenance_table_q").unwrap();
        let source_g_trigger = arena.or(ga_eq_zero, q).unwrap();
        let ha_eq_zero = arena.eq(ha, zero).unwrap();
        let p = arena.bool_var("provenance_table_p").unwrap();
        let source_h_trigger = arena.or(ha_eq_zero, p).unwrap();

        let x = arena.declare("provenance_table_x", sort).unwrap();
        let xv = arena.var(x);
        let fx = arena.apply(f, &[xv]).unwrap();
        let gx = arena.apply(g, &[xv]).unwrap();
        let hx = arena.apply(h, &[xv]).unwrap();
        let generated_equality = arena.eq(fx, one).unwrap();
        let equality_generator = arena.forall(x, generated_equality).unwrap();
        let gx_eq_one = arena.eq(gx, one).unwrap();
        let generated_disequality = arena.not(gx_eq_one).unwrap();
        let disequality_generator = arena.forall(x, generated_disequality).unwrap();
        let first_false_sibling = arena.not(generated_equality).unwrap();
        let target = arena.eq(hx, one).unwrap();
        let partial_clause = arena.or(first_false_sibling, gx_eq_one).unwrap();
        let consumer_body = arena.or(partial_clause, target).unwrap();
        let consumer = arena.forall(x, consumer_body).unwrap();
        let universals = [equality_generator, disequality_generator, consumer];
        let mut assertions = vec![source_f_disequality, source_g_trigger, source_h_trigger];
        assertions.extend(universals);

        let mut ground = vec![source_f_disequality, source_g_trigger, source_h_trigger];
        let mut session = IncrementalEmatchSession::new(&mut arena, &universals);
        let no_derivations = HashMap::new();
        session.extend_ground_with_derivations(&arena, &ground, &no_derivations);
        let first = session.lazy_clause_batches(&mut arena, None);
        let equality_instance = first[0].units[0];
        let disequality_instance = first[1].units[0];
        let equality_certificate = first[0].instance_certificates[&equality_instance].clone();
        let disequality_certificate = first[1].instance_certificates[&disequality_instance].clone();
        let mut derivations = HashMap::new();
        derivations.insert(
            equality_instance,
            QuantifierGroundDerivation::Instance(equality_certificate),
        );
        derivations.insert(
            disequality_instance,
            QuantifierGroundDerivation::Instance(disequality_certificate),
        );
        ground.extend([equality_instance, disequality_instance]);
        session.extend_ground_with_derivations(&arena, &ground, &derivations);
        let second = session.lazy_clause_batches(&mut arena, None);
        let certificate = second[2].propagations[0].clone();
        assert_eq!(certificate.derived_reasons.len(), 2);
        assert!(matches!(
            certificate.derived_reasons.as_slice(),
            [
                QuantifierGroundDerivation::Instance(_),
                QuantifierGroundDerivation::Instance(_)
            ]
        ));
        assert!(check_quantifier_clause_propagation(
            &mut arena,
            &assertions,
            &certificate
        ));

        let mut reordered = certificate.clone();
        reordered.derived_reasons.reverse();
        assert!(!check_quantifier_clause_propagation(
            &mut arena,
            &assertions,
            &reordered
        ));

        let mut missing = certificate.clone();
        missing.derived_reasons.pop();
        assert!(!check_quantifier_clause_propagation(
            &mut arena,
            &assertions,
            &missing
        ));

        let mut duplicate = certificate.clone();
        duplicate
            .derived_reasons
            .push(duplicate.derived_reasons[1].clone());
        duplicate
            .derived_reasons
            .sort_by_key(QuantifierGroundDerivation::conclusion);
        assert!(!check_quantifier_clause_propagation(
            &mut arena,
            &assertions,
            &duplicate
        ));

        let mut unused = certificate.clone();
        unused
            .derived_reasons
            .push(QuantifierGroundDerivation::Instance(
                QuantifierInstanceCertificate {
                    assertion: consumer,
                    bindings: vec![a],
                    instance: certificate.source_instance,
                },
            ));
        unused
            .derived_reasons
            .sort_by_key(QuantifierGroundDerivation::conclusion);
        assert!(!check_quantifier_clause_propagation(
            &mut arena,
            &assertions,
            &unused
        ));

        let mut wrong_conclusion = certificate.clone();
        let QuantifierGroundDerivation::Instance(instance) =
            &mut wrong_conclusion.derived_reasons[0]
        else {
            unreachable!();
        };
        instance.instance = certificate.propagated_literal;
        assert!(!check_quantifier_clause_propagation(
            &mut arena,
            &assertions,
            &wrong_conclusion
        ));

        let mut wrong_variant = certificate.clone();
        wrong_variant.derived_reasons[0] =
            QuantifierGroundDerivation::Propagation(Box::new(certificate.clone()));
        wrong_variant
            .derived_reasons
            .sort_by_key(QuantifierGroundDerivation::conclusion);
        assert!(!check_quantifier_clause_propagation(
            &mut arena,
            &assertions,
            &wrong_variant
        ));
    }

    #[test]
    #[allow(clippy::too_many_lines)]
    fn recursive_generated_provenance_checks_three_stage_propagation() {
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let zero = arena.bv_const(8, 0).unwrap();
        let a = arena.bv_var("recursive_provenance_a", 8).unwrap();
        let b = arena.bv_var("recursive_provenance_b", 8).unwrap();
        let functions: Vec<FuncId> = (0..=3)
            .map(|index| {
                arena
                    .declare_fun(&format!("recursive_provenance_f_{index}"), &[sort], sort)
                    .unwrap()
            })
            .collect();
        let applications: Vec<TermId> = functions
            .iter()
            .map(|&function| arena.apply(function, &[a]).unwrap())
            .collect();
        let equalities: Vec<TermId> = applications
            .iter()
            .map(|&application| arena.eq(application, zero).unwrap())
            .collect();
        let final_disequality = arena.not(equalities[3]).unwrap();

        let x = arena.declare("recursive_provenance_x", sort).unwrap();
        let xv = arena.var(x);
        let mut universals = Vec::new();
        for pair in functions.windows(2) {
            let current = arena.apply(pair[0], &[xv]).unwrap();
            let next = arena.apply(pair[1], &[xv]).unwrap();
            let current_equality = arena.eq(current, zero).unwrap();
            let false_sibling = arena.not(current_equality).unwrap();
            let propagated = arena.eq(next, zero).unwrap();
            let body = arena.or(false_sibling, propagated).unwrap();
            universals.push(arena.forall(x, body).unwrap());
        }
        let mut assertions = vec![equalities[0], final_disequality];
        assertions.extend(universals.iter().copied());

        let mut ground = vec![equalities[0]];
        let mut derivations = HashMap::new();
        let mut session = IncrementalEmatchSession::new(&mut arena, &universals);
        let mut certificates = Vec::new();
        for stage in 0..3 {
            session.extend_ground_with_derivations(&arena, &ground, &derivations);
            let batches = session.lazy_clause_batches(&mut arena, None);
            let certificate = batches[stage].propagations[0].clone();
            assert_eq!(certificate.propagated_literal, equalities[stage + 1]);
            assert_eq!(certificate.derived_reasons.len(), usize::from(stage > 0));
            assert!(check_quantifier_clause_propagation(
                &mut arena,
                &assertions,
                &certificate
            ));
            let propagated = certificate.propagated_literal;
            derivations.insert(
                propagated,
                QuantifierGroundDerivation::Propagation(Box::new(certificate.clone())),
            );
            ground.push(propagated);
            certificates.push(certificate);
        }

        let second = &certificates[1];
        assert!(matches!(
            second.derived_reasons.as_slice(),
            [QuantifierGroundDerivation::Propagation(_)]
        ));
        let third = &certificates[2];
        let QuantifierGroundDerivation::Propagation(second_derivation) = &third.derived_reasons[0]
        else {
            panic!("the third stage must retain the checked second-stage implication");
        };
        assert!(matches!(
            second_derivation.derived_reasons.as_slice(),
            [QuantifierGroundDerivation::Propagation(_)]
        ));
        let mut node_limited_checker = QuantifierProvenanceChecker {
            assertions: assertions.iter().copied().collect(),
            remaining_nodes: 2,
        };
        assert!(
            !node_limited_checker.check_propagation(&mut arena, third, 0),
            "three propagation nodes must not fit a two-node replay budget"
        );

        let mut tampered = third.clone();
        tampered.derived_reasons.clear();
        assert!(!check_quantifier_clause_propagation(
            &mut arena,
            &assertions,
            &tampered
        ));

        let mut tampered = second.clone();
        tampered
            .derived_reasons
            .push(tampered.derived_reasons[0].clone());
        assert!(!check_quantifier_clause_propagation(
            &mut arena,
            &assertions,
            &tampered
        ));

        let mut tampered = third.clone();
        let QuantifierGroundDerivation::Propagation(second_derivation) =
            &mut tampered.derived_reasons[0]
        else {
            unreachable!();
        };
        let QuantifierGroundDerivation::Propagation(first_derivation) =
            &mut second_derivation.derived_reasons[0]
        else {
            unreachable!();
        };
        first_derivation.bindings[0] = b;
        assert!(!check_quantifier_clause_propagation(
            &mut arena,
            &assertions,
            &tampered
        ));

        ground.push(final_disequality);
        assert_eq!(
            check_auto(&mut arena, &ground, &SolverConfig::default()).unwrap(),
            CheckResult::Unsat
        );
        assert_eq!(
            prove_quantified_unsat_via_egraph(&mut arena, &assertions, &SolverConfig::default(),)
                .unwrap(),
            CheckResult::Unsat
        );
    }

    #[test]
    #[allow(clippy::too_many_lines)]
    fn recursive_provenance_chain_reduces_complete_instance_volume() {
        const STAGES: usize = 6;
        const FALSE_CONSTANTS: usize = 4;

        let mut arena = TermArena::new();
        let sort = Sort::BitVec(16);
        let zero = arena.bv_const(16, 0).unwrap();
        let false_term = arena.bool_const(false);
        let a = arena.bv_var("recursive_volume_a", 16).unwrap();
        let functions: Vec<FuncId> = (0..=STAGES)
            .map(|index| {
                arena
                    .declare_fun(&format!("recursive_volume_f_{index}"), &[sort], sort)
                    .unwrap()
            })
            .collect();
        let applications: Vec<TermId> = functions
            .iter()
            .map(|&function| arena.apply(function, &[a]).unwrap())
            .collect();
        let equalities: Vec<TermId> = applications
            .iter()
            .map(|&application| arena.eq(application, zero).unwrap())
            .collect();

        let x = arena.declare("recursive_volume_x", sort).unwrap();
        let xv = arena.var(x);
        let mut universals = Vec::new();
        for pair in functions.windows(2) {
            let current = arena.apply(pair[0], &[xv]).unwrap();
            let next = arena.apply(pair[1], &[xv]).unwrap();
            let current_equality = arena.eq(current, zero).unwrap();
            let mut body = arena.not(current_equality).unwrap();
            for _ in 0..FALSE_CONSTANTS {
                body = arena.or(body, false_term).unwrap();
            }
            let propagated = arena.eq(next, zero).unwrap();
            body = arena.or(body, propagated).unwrap();
            universals.push(arena.forall(x, body).unwrap());
        }
        let final_disequality = arena.not(equalities[STAGES]).unwrap();
        let mut assertions = vec![equalities[0], final_disequality];
        assertions.extend(universals.iter().copied());

        let mut retained_ground = vec![equalities[0]];
        let mut retained_derivations = HashMap::new();
        let mut complete_instances = Vec::new();
        let mut detached_literals = Vec::new();
        let mut session = IncrementalEmatchSession::new(&mut arena, &universals);
        for stage in 0..STAGES {
            session.extend_ground_with_derivations(&arena, &retained_ground, &retained_derivations);
            let batches = session.lazy_clause_batches(&mut arena, None);
            let certificate = batches[stage].propagations[0].clone();
            assert!(check_quantifier_clause_propagation(
                &mut arena,
                &assertions,
                &certificate
            ));
            complete_instances.push(certificate.source_instance);
            detached_literals.push(certificate.propagated_literal);
            retained_derivations.insert(
                certificate.propagated_literal,
                QuantifierGroundDerivation::Propagation(Box::new(certificate.clone())),
            );
            retained_ground.push(certificate.propagated_literal);
        }

        let mut complete_query = vec![equalities[0], final_disequality];
        complete_query.extend(complete_instances);
        let mut detached_query = vec![equalities[0], final_disequality];
        detached_query.extend(detached_literals);
        assert_eq!(
            check_auto(&mut arena, &complete_query, &SolverConfig::default()).unwrap(),
            CheckResult::Unsat
        );
        assert_eq!(
            check_auto(&mut arena, &detached_query, &SolverConfig::default()).unwrap(),
            CheckResult::Unsat
        );
        let complete_stats = axeyum_ir::TermStats::compute(&arena, &complete_query);
        let detached_stats = axeyum_ir::TermStats::compute(&arena, &detached_query);
        assert!(complete_stats.dag_nodes > detached_stats.dag_nodes);
        assert!(complete_stats.tree_nodes > detached_stats.tree_nodes * 2);
        eprintln!(
            "recursive provenance target: stages={STAGES} false_constants={FALSE_CONSTANTS} complete_dag_nodes={} detached_dag_nodes={} complete_tree_nodes={} detached_tree_nodes={}",
            complete_stats.dag_nodes,
            detached_stats.dag_nodes,
            complete_stats.tree_nodes,
            detached_stats.tree_nodes,
        );

        let mut fresh_arena = arena.clone();
        let mut fresh_loop_stats = QuantifierLoopStats::default();
        let fresh_started = Instant::now();
        let fresh_result = prove_quantified_unsat_via_egraph_impl(
            &mut fresh_arena,
            &assertions,
            &[],
            &SolverConfig::default(),
            None,
            false,
            false,
            &mut fresh_loop_stats,
            // tests exercise the verdict, not certification: an empty
            // anchor never matches the working list, so no certificate
            // is built and none is claimed.
            &[],
            &mut None,
        )
        .unwrap();
        let fresh_elapsed = fresh_started.elapsed();
        let mut online_arena = arena.clone();
        let mut online_loop_stats = QuantifierLoopStats::default();
        let online_started = Instant::now();
        let online_result = prove_quantified_unsat_via_egraph_impl(
            &mut online_arena,
            &assertions,
            &[],
            &SolverConfig::default(),
            None,
            true,
            true,
            &mut online_loop_stats,
            // tests exercise the verdict, not certification: an empty
            // anchor never matches the working list, so no certificate
            // is built and none is claimed.
            &[],
            &mut None,
        )
        .unwrap();
        let online_elapsed = online_started.elapsed();
        assert_eq!(fresh_result, CheckResult::Unsat);
        assert_eq!(online_result, fresh_result);
        assert!(online_loop_stats.online_solves > 0);
        assert!(online_loop_stats.online_clauses > 0);
        assert!(
            online_loop_stats.qf_checks < fresh_loop_stats.qf_checks,
            "retained clauses must eliminate at least one complete QF rebuild"
        );
        eprintln!(
            "online quantifier target: fresh_qf_checks={} online_qf_checks={} online_solves={} online_clauses={} fresh_us={} online_us={}",
            fresh_loop_stats.qf_checks,
            online_loop_stats.qf_checks,
            online_loop_stats.online_solves,
            online_loop_stats.online_clauses,
            fresh_elapsed.as_micros(),
            online_elapsed.as_micros(),
        );
        assert_eq!(
            prove_quantified_unsat_via_egraph(&mut arena, &assertions, &SolverConfig::default(),)
                .unwrap(),
            CheckResult::Unsat
        );
    }

    #[test]
    fn recursive_provenance_rejects_over_depth_chain() {
        const STAGES: usize = MAX_QUANTIFIER_PROVENANCE_DEPTH + 2;

        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let zero = arena.bv_const(8, 0).unwrap();
        let a = arena.bv_var("recursive_depth_a", 8).unwrap();
        let functions: Vec<FuncId> = (0..=STAGES)
            .map(|index| {
                arena
                    .declare_fun(&format!("recursive_depth_f_{index}"), &[sort], sort)
                    .unwrap()
            })
            .collect();
        let initial_application = arena.apply(functions[0], &[a]).unwrap();
        let initial = arena.eq(initial_application, zero).unwrap();
        let x = arena.declare("recursive_depth_x", sort).unwrap();
        let xv = arena.var(x);
        let mut universals = Vec::new();
        for pair in functions.windows(2) {
            let current = arena.apply(pair[0], &[xv]).unwrap();
            let next = arena.apply(pair[1], &[xv]).unwrap();
            let current_equality = arena.eq(current, zero).unwrap();
            let false_sibling = arena.not(current_equality).unwrap();
            let propagated = arena.eq(next, zero).unwrap();
            let body = arena.or(false_sibling, propagated).unwrap();
            universals.push(arena.forall(x, body).unwrap());
        }
        let mut assertions = vec![initial];
        assertions.extend(universals.iter().copied());
        let mut ground = vec![initial];
        let mut derivations = HashMap::new();
        let mut session = IncrementalEmatchSession::new(&mut arena, &universals);

        for stage in 0..STAGES {
            session.extend_ground_with_derivations(&arena, &ground, &derivations);
            let batches = session.lazy_clause_batches(&mut arena, None);
            let certificate = batches[stage].propagations[0].clone();
            assert_eq!(
                check_quantifier_clause_propagation(&mut arena, &assertions, &certificate),
                stage <= MAX_QUANTIFIER_PROVENANCE_DEPTH,
                "the first rejected certificate must exceed the documented depth cap"
            );
            derivations.insert(
                certificate.propagated_literal,
                QuantifierGroundDerivation::Propagation(Box::new(certificate.clone())),
            );
            ground.push(certificate.propagated_literal);
        }
    }

    #[test]
    #[allow(clippy::too_many_lines)]
    fn checked_detached_units_reduce_qf_term_volume() {
        const MATCHES: usize = 128;
        const FALSE_SIBLINGS: usize = 6;

        let mut arena = TermArena::new();
        let sort = Sort::BitVec(16);
        let zero = arena.bv_const(16, 0).unwrap();
        let one = arena.bv_const(16, 1).unwrap();
        let f = arena.declare_fun("detach_bench_f", &[sort], sort).unwrap();
        let h = arena.declare_fun("detach_bench_h", &[sort], sort).unwrap();
        let siblings: Vec<FuncId> = (0..FALSE_SIBLINGS)
            .map(|index| {
                arena
                    .declare_fun(&format!("detach_bench_g_{index}"), &[sort], sort)
                    .unwrap()
            })
            .collect();
        let p = arena.bool_var("detach_bench_p").unwrap();
        let mut ground = Vec::new();
        let mut first_target = None;
        for index in 0..MATCHES {
            let argument = arena
                .bv_var(&format!("detach_bench_a_{index}"), 16)
                .unwrap();
            let fa = arena.apply(f, &[argument]).unwrap();
            let fa_eq_zero = arena.eq(fa, zero).unwrap();
            ground.push(fa_eq_zero);
            for &sibling in &siblings {
                let application = arena.apply(sibling, &[argument]).unwrap();
                ground.push(arena.eq(application, zero).unwrap());
            }
            let ha = arena.apply(h, &[argument]).unwrap();
            let ha_eq_zero = arena.eq(ha, zero).unwrap();
            ground.push(arena.not(ha_eq_zero).unwrap());
            if index == 0 {
                let target = arena.eq(ha, one).unwrap();
                first_target = Some(target);
                let not_target = arena.not(target).unwrap();
                ground.push(arena.or(not_target, p).unwrap());
                ground.push(arena.not(p).unwrap());
            }
        }

        let x = arena.declare("detach_bench_x", sort).unwrap();
        let xv = arena.var(x);
        let fx = arena.apply(f, &[xv]).unwrap();
        let fx_eq_zero = arena.eq(fx, zero).unwrap();
        let mut body = arena.not(fx_eq_zero).unwrap();
        for &sibling in &siblings {
            let application = arena.apply(sibling, &[xv]).unwrap();
            let equality = arena.eq(application, zero).unwrap();
            let false_literal = arena.not(equality).unwrap();
            body = arena.or(body, false_literal).unwrap();
        }
        let hx = arena.apply(h, &[xv]).unwrap();
        let target = arena.eq(hx, one).unwrap();
        body = arena.or(body, target).unwrap();
        let forall = arena.forall(x, body).unwrap();
        let mut assertions = ground.clone();
        assertions.push(forall);

        let eager_total_started = Instant::now();
        let eager = instantiate_forall_via_egraph(&mut arena, &ground, forall);
        assert_eq!(eager.len(), MATCHES);
        let mut eager_query = ground.clone();
        eager_query.extend(eager.iter().copied());
        let eager_stats = axeyum_ir::TermStats::compute(&arena, &eager_query);
        let eager_qf_started = Instant::now();
        assert_eq!(
            check_auto(&mut arena, &eager_query, &SolverConfig::default()).unwrap(),
            CheckResult::Unsat
        );
        let eager_qf_elapsed = eager_qf_started.elapsed();
        let eager_total_elapsed = eager_total_started.elapsed();

        let detached_total_started = Instant::now();
        let mut session = IncrementalEmatchSession::new(&mut arena, &[forall]);
        session.extend_ground(&arena, &ground);
        let batch = session.lazy_clause_batches(&mut arena, None).remove(0);
        assert!(batch.urgent.is_empty());
        assert!(batch.deferred.is_empty());
        assert_eq!(batch.propagations.len(), MATCHES);
        assert!(check_quantifier_clause_propagations(
            &mut arena,
            &assertions,
            &batch.propagations
        ));
        let detached: Vec<TermId> = batch
            .propagations
            .iter()
            .map(|certificate| certificate.propagated_literal)
            .collect();
        assert!(detached.contains(&first_target.unwrap()));
        let mut detached_query = ground;
        detached_query.extend(detached);
        let detached_stats = axeyum_ir::TermStats::compute(&arena, &detached_query);
        let detached_qf_started = Instant::now();
        assert_eq!(
            check_auto(&mut arena, &detached_query, &SolverConfig::default()).unwrap(),
            CheckResult::Unsat
        );
        let detached_qf_elapsed = detached_qf_started.elapsed();
        let detached_total_elapsed = detached_total_started.elapsed();

        assert!(eager_stats.tree_nodes > detached_stats.tree_nodes * 2);
        assert!(eager_stats.dag_nodes > detached_stats.dag_nodes);
        eprintln!(
            "detached quantifier target: matches={MATCHES} false_siblings={FALSE_SIBLINGS} eager_dag_nodes={} detached_dag_nodes={} eager_tree_nodes={} detached_tree_nodes={} eager_qf_us={} detached_qf_us={} eager_total_us={} detached_total_us={}",
            eager_stats.dag_nodes,
            detached_stats.dag_nodes,
            eager_stats.tree_nodes,
            detached_stats.tree_nodes,
            eager_qf_elapsed.as_micros(),
            detached_qf_elapsed.as_micros(),
            eager_total_elapsed.as_micros(),
            detached_total_elapsed.as_micros()
        );
        assert_eq!(
            prove_quantified_unsat_via_egraph(&mut arena, &assertions, &SolverConfig::default())
                .unwrap(),
            CheckResult::Unsat
        );
    }

    #[test]
    fn lazy_clause_classification_is_conservative() {
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let a = arena.bv_var("a", 8).unwrap();
        let f = arena.declare_fun("f", &[sort], sort).unwrap();
        let g = arena.declare_fun("g", &[sort], sort).unwrap();
        let zero = arena.bv_const(8, 0).unwrap();
        let one = arena.bv_const(8, 1).unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let ground_f_is_zero = arena.eq(fa, zero).unwrap();
        let ground_f_not_zero = arena.not(ground_f_is_zero).unwrap();

        let x = arena.declare("x", sort).unwrap();
        let xv = arena.var(x);
        let fx = arena.apply(f, &[xv]).unwrap();
        let gx = arena.apply(g, &[xv]).unwrap();
        let quantified_f_is_zero = arena.eq(fx, zero).unwrap();
        let quantified_g_is_one = arena.eq(gx, one).unwrap();
        let clause = arena.or(quantified_f_is_zero, quantified_g_is_one).unwrap();
        let forall_clause = arena.forall(x, clause).unwrap();

        let unit = lazy_clause_instances(&mut arena, &[ground_f_not_zero], forall_clause);
        assert_eq!(unit.urgent.len(), 1, "false or unknown is unit-like");
        assert!(unit.deferred.is_empty());

        let fa_plus_one = arena.bv_add(fa, one).unwrap();
        let mention = arena.eq(fa_plus_one, zero).unwrap();
        let unresolved = lazy_clause_instances(&mut arena, &[mention], forall_clause);
        assert!(unresolved.urgent.is_empty());
        assert_eq!(unresolved.deferred.len(), 1, "two unknown literals defer");

        let conjunction = arena
            .and(quantified_f_is_zero, quantified_g_is_one)
            .unwrap();
        let forall_non_clause = arena.forall(x, conjunction).unwrap();
        let non_clause = lazy_clause_instances(&mut arena, &[mention], forall_non_clause);
        assert!(non_clause.urgent.is_empty());
        assert_eq!(
            non_clause.deferred.len(),
            1,
            "unsupported shapes retain legacy reach"
        );
    }

    #[test]
    fn lazy_clause_truth_uses_ground_congruence() {
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let f = arena.declare_fun("f", &[sort], sort).unwrap();
        let zero = arena.bv_const(8, 0).unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let fb = arena.apply(f, &[b]).unwrap();
        let a_eq_b = arena.eq(a, b).unwrap();
        let asserted_value = arena.eq(fa, zero).unwrap();
        let congruent_value = arena.eq(fb, zero).unwrap();
        let mut facts = GroundEqualityContext::new(&arena, &[a_eq_b, asserted_value]);
        assert_eq!(
            evaluate_equality_clause(&arena, congruent_value, &mut facts),
            Some(ClauseValue::True),
            "f(a)=0 and a=b must justify f(b)=0 by congruence"
        );
    }

    #[test]
    fn instantiates_over_ground_applications() {
        let (mut arena, forall, [a, b], c, ground0, f, _x) = setup();
        let instances = instantiate_forall_via_egraph(&mut arena, &[ground0], forall);

        // Expect (= (f a) c) and (= (f b) c).
        let fa = arena.apply(f, &[a]).unwrap();
        let fb = arena.apply(f, &[b]).unwrap();
        let want_a = arena.eq(fa, c).unwrap();
        let want_b = arena.eq(fb, c).unwrap();
        assert!(instances.contains(&want_a), "instance for a missing");
        assert!(instances.contains(&want_b), "instance for b missing");
        assert_eq!(instances.len(), 2);
    }

    #[test]
    fn witness_tuples_expose_the_matched_witnesses() {
        // The witness-tuple variant returns the binder→ground-term tuples (in
        // binder order) the e-matching selects: here `[a]` and `[b]` for the two
        // f-applications. This is what the Alethe quantifier emitter consumes.
        let (mut arena, forall, [a, b], _c, ground0, _f, _x) = setup();
        let (vars, _body, tuples) =
            witness_tuples_via_egraph(&mut arena, &[ground0], forall).expect("matches");
        assert_eq!(vars.len(), 1, "one binder");
        assert!(tuples.contains(&vec![a]), "witness a missing: {tuples:?}");
        assert!(tuples.contains(&vec![b]), "witness b missing: {tuples:?}");
        assert_eq!(tuples.len(), 2);
    }

    #[test]
    fn instantiation_is_modulo_congruence() {
        // Add a = b to the ground: f(a) and f(b) become one class, so the trigger
        // fires once and there is a single instance.
        let (mut arena, forall, [a, b], _c, ground0, _f, _x) = setup();
        let a_eq_b = arena.eq(a, b).unwrap();
        let instances = instantiate_forall_via_egraph(&mut arena, &[ground0, a_eq_b], forall);
        assert_eq!(
            instances.len(),
            1,
            "congruent f-applications instantiate once, got {instances:?}"
        );
    }

    #[test]
    #[allow(clippy::many_single_char_names)]
    fn instantiates_over_a_nested_trigger() {
        // ∀x. (= (f (g x)) c), ground containing f(g(a)): instance (= (f (g a)) c).
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let a = arena.bv_var("a", 8).unwrap();
        let f = arena.declare_fun("f", &[sort], sort).unwrap();
        let g = arena.declare_fun("g", &[sort], sort).unwrap();
        let c = arena.bv_const(8, 5).unwrap();
        let ga = arena.apply(g, &[a]).unwrap();
        let fga = arena.apply(f, &[ga]).unwrap();
        let zero = arena.bv_const(8, 0).unwrap();
        let ground0 = arena.eq(fga, zero).unwrap();

        let x = arena.declare("x", sort).unwrap();
        let xv = arena.var(x);
        let gx = arena.apply(g, &[xv]).unwrap();
        let fgx = arena.apply(f, &[gx]).unwrap();
        let body = arena.eq(fgx, c).unwrap();
        let forall = arena.forall(x, body).unwrap();

        let instances = instantiate_forall_via_egraph(&mut arena, &[ground0], forall);
        let want = arena.eq(fga, c).unwrap();
        assert_eq!(instances, vec![want], "nested trigger f(g(x)) → x = a");
    }

    #[test]
    #[allow(clippy::many_single_char_names)]
    fn instantiates_over_a_binary_trigger_with_a_ground_argument() {
        // ∀x. (= (h x a) c), ground containing h(b, a) and h(d, a): two instances;
        // the ground argument `a` in the trigger is matched by its class.
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let d = arena.bv_var("d", 8).unwrap();
        let h = arena.declare_fun("h", &[sort, sort], sort).unwrap();
        let c = arena.bv_const(8, 5).unwrap();
        let hba = arena.apply(h, &[b, a]).unwrap();
        let hda = arena.apply(h, &[d, a]).unwrap();
        // A decoy h(a, b) whose ground argument is b, not a — must NOT match h(x, a).
        let hab = arena.apply(h, &[a, b]).unwrap();
        let hba_hda = arena.bv_add(hba, hda).unwrap();
        let sum = arena.bv_add(hba_hda, hab).unwrap();
        let zero = arena.bv_const(8, 0).unwrap();
        let ground0 = arena.eq(sum, zero).unwrap();

        let x = arena.declare("x", sort).unwrap();
        let xv = arena.var(x);
        let hxa = arena.apply(h, &[xv, a]).unwrap();
        let body = arena.eq(hxa, c).unwrap();
        let forall = arena.forall(x, body).unwrap();

        let instances = instantiate_forall_via_egraph(&mut arena, &[ground0], forall);
        let want_b = arena.eq(hba, c).unwrap();
        let want_d = arena.eq(hda, c).unwrap();
        assert!(instances.contains(&want_b));
        assert!(instances.contains(&want_d));
        assert_eq!(
            instances.len(),
            2,
            "only h(_, a) matches, got {instances:?}"
        );
    }

    #[test]
    #[allow(clippy::many_single_char_names, clippy::similar_names)]
    fn instantiates_a_multi_pattern_trigger() {
        // ∀x. ∀y. (= (f x) (g y)): no single subterm covers both x and y, so the
        // multi-pattern {f(x), g(y)} is inferred and the matches joined.
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let f = arena.declare_fun("f", &[sort], sort).unwrap();
        let g = arena.declare_fun("g", &[sort], sort).unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let gb = arena.apply(g, &[b]).unwrap();
        let zero = arena.bv_const(8, 0).unwrap();
        let g0 = arena.eq(fa, zero).unwrap();
        let g1 = arena.eq(gb, zero).unwrap();

        let x = arena.declare("x", sort).unwrap();
        let y = arena.declare("y", sort).unwrap();
        let xv = arena.var(x);
        let yv = arena.var(y);
        let fx = arena.apply(f, &[xv]).unwrap();
        let gy = arena.apply(g, &[yv]).unwrap();
        let inner_body = arena.eq(fx, gy).unwrap();
        let inner = arena.forall(y, inner_body).unwrap();
        let forall = arena.forall(x, inner).unwrap();

        let instances = instantiate_forall_via_egraph(&mut arena, &[g0, g1], forall);
        let want = arena.eq(fa, gb).unwrap();
        assert_eq!(instances, vec![want], "x↦a, y↦b joined from {{f(x), g(y)}}");
    }

    #[test]
    #[allow(clippy::similar_names, clippy::many_single_char_names)]
    fn nested_trigger_fires_through_congruence_involution() {
        // The canonical congruence-only test: ∀x. f(f(x)) = x with ground
        //   f(a) = b,  f(b) = c,  a ≠ c.
        // The trigger f(f(x)) has NO syntactic match — there is no literal
        // `f(f(·))` ground term. It fires only because f(a)=b puts f(a) inside b's
        // class, so the outer ground f(b) has an inner f-application (f(a)) in its
        // argument class ⇒ x ↦ a. The instance f(f(a)) = a forces c = a ⨯ a ≠ c.
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let c = arena.bv_var("c", 8).unwrap();
        let f = arena.declare_fun("f", &[sort], sort).unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let fb = arena.apply(f, &[b]).unwrap();
        let fa_eq_b = arena.eq(fa, b).unwrap();
        let fb_eq_c = arena.eq(fb, c).unwrap();
        let a_ne_c = {
            let e = arena.eq(a, c).unwrap();
            arena.not(e).unwrap()
        };

        let x = arena.declare("x", sort).unwrap();
        let xv = arena.var(x);
        let fx = arena.apply(f, &[xv]).unwrap();
        let ffx = arena.apply(f, &[fx]).unwrap();
        let body = arena.eq(ffx, xv).unwrap();
        let forall = arena.forall(x, body).unwrap();

        let result = prove_quantified_unsat_via_egraph(
            &mut arena,
            &[fa_eq_b, fb_eq_c, a_ne_c, forall],
            &SolverConfig::default(),
        )
        .unwrap();
        assert_eq!(
            result,
            CheckResult::Unsat,
            "nested trigger must fire via congruence and refute"
        );
    }

    #[test]
    #[allow(clippy::similar_names)]
    fn instantiation_loop_refutes_a_quantified_contradiction() {
        // f(a) ≠ 0  ∧  ∀x. (= (f x) 0): instantiating x = a gives f(a) = 0,
        // contradicting the ground disequality → UNSAT.
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let a = arena.bv_var("a", 8).unwrap();
        let f = arena.declare_fun("f", &[sort], sort).unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let zero = arena.bv_const(8, 0).unwrap();
        let fa_eq_0 = arena.eq(fa, zero).unwrap();
        let fa_ne_0 = arena.not(fa_eq_0).unwrap();

        let x = arena.declare("x", sort).unwrap();
        let xv = arena.var(x);
        let fx = arena.apply(f, &[xv]).unwrap();
        let fx_eq_0 = arena.eq(fx, zero).unwrap();
        let forall = arena.forall(x, fx_eq_0).unwrap();

        let result = prove_quantified_unsat_via_egraph(
            &mut arena,
            &[fa_ne_0, forall],
            &SolverConfig::default(),
        )
        .unwrap();
        assert_eq!(result, CheckResult::Unsat);
    }

    #[test]
    #[allow(clippy::similar_names, clippy::many_single_char_names)]
    fn instantiation_loop_refutes_across_multiple_rounds() {
        // A genuinely multi-round refutation: the g(x) trigger can only fire after
        // the f(x) instantiation has introduced g(a) into the ground set.
        //   ground:    f(a) ≠ 0
        //   ∀x. f(x) = g(x)   → round 1: f(a) = g(a)  (introduces ground g(a))
        //   ∀x. g(x) = 0      → round 2: g(a) = 0     (now g(a) exists to match)
        //   ⇒ f(a) = g(a) = 0 contradicts f(a) ≠ 0   → UNSAT (round 3 check)
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let a = arena.bv_var("a", 8).unwrap();
        let f = arena.declare_fun("f", &[sort], sort).unwrap();
        let g = arena.declare_fun("g", &[sort], sort).unwrap();
        let zero = arena.bv_const(8, 0).unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let fa_ne_0 = {
            let e = arena.eq(fa, zero).unwrap();
            arena.not(e).unwrap()
        };

        let x = arena.declare("x", sort).unwrap();
        let xv = arena.var(x);
        let fx = arena.apply(f, &[xv]).unwrap();
        let gx = arena.apply(g, &[xv]).unwrap();
        let fx_eq_gx = arena.eq(fx, gx).unwrap();
        let forall_fg = arena.forall(x, fx_eq_gx).unwrap();
        let gx_eq_0 = arena.eq(gx, zero).unwrap();
        let forall_g0 = arena.forall(x, gx_eq_0).unwrap();

        let mut retained_ground = vec![fa_ne_0];
        let mut session = IncrementalEmatchSession::new(&mut arena, &[forall_fg, forall_g0]);
        session.extend_ground(&arena, &retained_ground);
        let first_round = session.lazy_clause_batches(&mut arena, None);
        assert_eq!(first_round[0].units.len(), 1);
        assert!(first_round[1].urgent.is_empty() && first_round[1].units.is_empty());
        let first_pattern_executions = session.pattern_executions;
        assert_eq!(first_pattern_executions, session.patterns.len());
        let first_instance = first_round[0].units[0];
        retained_ground.push(first_instance);
        let first_node_count = session.bridge.egraph.len();

        session.extend_ground(&arena, &retained_ground);
        assert_eq!(session.merge_invalidations, 1);
        assert_eq!(session.dirty_patterns.len(), 0);
        assert_eq!(
            session.candidate_patterns.len(),
            1,
            "only the newly added g-root pattern needs delta matching"
        );
        let second_round = session.lazy_clause_batches(&mut arena, None);
        assert_eq!(
            session.pattern_executions - first_pattern_executions,
            1,
            "the unrelated retained f-root cache remains valid modulo roots"
        );
        assert_eq!(second_round[1].urgent.len(), 1);
        let second_instance = second_round[1].urgent[0];
        retained_ground.push(second_instance);
        assert_eq!(
            session.extensions, 2,
            "only appended ground extends the bridge"
        );
        assert_eq!(session.match_rounds, 2);
        assert!(
            session.bridge.egraph.len() > first_node_count,
            "the retained bridge must gain the newly introduced g(a) term"
        );
        assert_eq!(
            check_auto(&mut arena, &retained_ground, &SolverConfig::default()).unwrap(),
            CheckResult::Unsat,
            "retained-round source instances must independently replay"
        );

        let result = prove_quantified_unsat_via_egraph(
            &mut arena,
            &[fa_ne_0, forall_fg, forall_g0],
            &SolverConfig::default(),
        )
        .unwrap();
        assert_eq!(
            result,
            CheckResult::Unsat,
            "multi-round chaining should refute"
        );
    }

    #[test]
    fn instantiation_loop_passes_through_quantifier_free() {
        // No universals: routes straight to check_auto (here, sat).
        let mut arena = TermArena::new();
        let a = arena.bv_var("a", 8).unwrap();
        let one = arena.bv_const(8, 1).unwrap();
        let a_eq_1 = arena.eq(a, one).unwrap();
        let result =
            prove_quantified_unsat_via_egraph(&mut arena, &[a_eq_1], &SolverConfig::default())
                .unwrap();
        assert!(matches!(result, CheckResult::Sat(_)));
    }

    #[test]
    #[allow(clippy::many_single_char_names)]
    fn instantiates_a_two_variable_quantifier() {
        // ∀x. ∀y. (= (g x y) c), ground containing g(a, b): instance (= (g a b) c).
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let g = arena.declare_fun("g", &[sort, sort], sort).unwrap();
        let c = arena.bv_const(8, 5).unwrap();
        let gab = arena.apply(g, &[a, b]).unwrap();
        let zero = arena.bv_const(8, 0).unwrap();
        let ground0 = arena.eq(gab, zero).unwrap();

        let x = arena.declare("x", sort).unwrap();
        let y = arena.declare("y", sort).unwrap();
        let xv = arena.var(x);
        let yv = arena.var(y);
        let gxy = arena.apply(g, &[xv, yv]).unwrap();
        let inner_body = arena.eq(gxy, c).unwrap();
        let inner = arena.forall(y, inner_body).unwrap();
        let forall = arena.forall(x, inner).unwrap();

        let instances = instantiate_forall_via_egraph(&mut arena, &[ground0], forall);
        let want = arena.eq(gab, c).unwrap();
        assert_eq!(instances, vec![want], "x↦a, y↦b from the g(x,y) trigger");
    }

    fn euclidean_clock_universal(
        arena: &mut TermArena,
        modulus: i128,
        upper: i128,
        extra_disjunct: bool,
    ) -> TermId {
        let t = arena.int_var("t").unwrap();
        let s = arena.declare("s", Sort::Int).unwrap();
        let m = arena.declare("m", Sort::Int).unwrap();
        let sv = arena.var(s);
        let mv = arena.var(m);
        let k = arena.int_const(modulus);
        let km = arena.int_mul(k, mv).unwrap();
        let sum = arena.int_add(km, sv).unwrap();
        let recomposes = arena.eq(sum, t).unwrap();
        let not_recomposes = arena.not(recomposes).unwrap();
        let zero = arena.int_const(0);
        let below_range = arena.int_lt(sv, zero).unwrap();
        let upper = arena.int_const(upper);
        let above_range = arena.int_ge(sv, upper).unwrap();
        let bounds = arena.or(below_range, above_range).unwrap();
        let mut body = arena.or(not_recomposes, bounds).unwrap();
        if extra_disjunct {
            let truth = arena.bool_const(true);
            body = arena.or(body, truth).unwrap();
        }
        let inner = arena.forall(m, body).unwrap();
        arena.forall(s, inner).unwrap()
    }

    #[test]
    fn euclidean_residue_instantiation_refutes_clock_rows() {
        for modulus in [3, 10] {
            let mut arena = TermArena::new();
            let forall = euclidean_clock_universal(&mut arena, modulus, modulus, false);
            assert!(
                euclidean_residue_instance(&mut arena, forall)
                    .unwrap()
                    .is_some(),
                "the exact modulus-{modulus} residue partition must instantiate"
            );
            let result =
                prove_quantified_unsat_via_egraph(&mut arena, &[forall], &SolverConfig::default())
                    .unwrap();
            assert_eq!(
                result,
                CheckResult::Unsat,
                "div/mod symbolic counterexample must refute the modulus-{modulus} row"
            );
        }
    }

    #[test]
    fn euclidean_residue_instantiation_declines_non_partition_shapes() {
        let mut arena = TermArena::new();
        let narrowed = euclidean_clock_universal(&mut arena, 3, 2, false);
        assert!(
            euclidean_residue_instance(&mut arena, narrowed)
                .unwrap()
                .is_none(),
            "a different upper guard is not the exact Euclidean residue partition"
        );
        assert_ne!(
            prove_quantified_unsat_via_egraph(&mut arena, &[narrowed], &SolverConfig::default(),)
                .unwrap(),
            CheckResult::Unsat,
            "a satisfiable narrowed-residue universal must not be refuted"
        );

        let mut arena = TermArena::new();
        let weakened = euclidean_clock_universal(&mut arena, 3, 3, true);
        assert!(
            euclidean_residue_instance(&mut arena, weakened)
                .unwrap()
                .is_none(),
            "an extra disjunct must decline instead of changing the theorem"
        );
        assert_ne!(
            prove_quantified_unsat_via_egraph(&mut arena, &[weakened], &SolverConfig::default(),)
                .unwrap(),
            CheckResult::Unsat,
            "the valid extra-true-disjunct universal must not be refuted"
        );
    }

    #[test]
    fn nested_xor_instantiation_refutes_issue4433() {
        let mut script = axeyum_smtlib::parse_script(include_str!(
            "../../../corpus/public-curated/quantified/LIA/cvc5-regress-clean/cli__regress1__quantifiers__issue4433-nqe.smt2"
        ))
        .unwrap();
        let assertion = script.assertions[0];
        let instance = nested_xor_discriminator_instance(&mut script.arena, assertion)
            .unwrap()
            .expect("exact nested-XOR shape must produce a hierarchical instance");
        assert_eq!(
            check_auto(&mut script.arena, &[instance], &SolverConfig::default()).unwrap(),
            CheckResult::Unsat,
            "the derived off-pivot selector equality must be contradictory"
        );
        assert_eq!(
            prove_quantified_unsat_via_egraph(
                &mut script.arena,
                &[assertion],
                &SolverConfig::default(),
            )
            .unwrap(),
            CheckResult::Unsat
        );
    }

    #[test]
    fn nested_xor_instantiation_declines_near_misses() {
        let shapes = [
            "(set-logic LIA) (assert (forall ((a Int) (b Int)) \
             (xor (xor (= a 0) (= b 0)) (forall ((c Int)) \
             (= (ite (= a 0) 0 0) (ite (= c 0) 0 0)))))) (check-sat)",
            "(set-logic LIA) (assert (forall ((a Int) (b Int)) \
             (xor (or (= a 0) (= b 0)) (forall ((c Int)) \
             (= (ite (= a 0) 0 1) (ite (= c 0) 0 1)))))) (check-sat)",
            "(set-logic LIA) (assert (forall ((a Int) (b Int)) \
             (xor (xor (= a 0) (= b 0)) (forall ((c Int)) \
             (and (= (ite (= a 0) 0 1) (ite (= c 0) 0 1)) true))))) (check-sat)",
        ];
        for text in shapes {
            let mut script = axeyum_smtlib::parse_script(text).unwrap();
            let assertion = script.assertions[0];
            assert!(
                nested_xor_discriminator_instance(&mut script.arena, assertion)
                    .unwrap()
                    .is_none(),
                "near-miss structure must not use ADR-0099: {text}"
            );
        }

        for text in [
            "(set-logic LIA) (assert (not (forall ((a Int) (b Int)) \
             (xor (xor (= a 0) (= b 0)) (forall ((c Int)) \
             (= (ite (= a 0) 0 1) (ite (= c 0) 0 1))))))) (check-sat)",
            "(set-logic LIA) (assert (forall ((a Int) (b Int)) \
             (or true (xor (xor (= a 0) (= b 0)) (forall ((c Int)) \
             (= (ite (= a 0) 0 1) (ite (= c 0) 0 1))))))) (check-sat)",
        ] {
            let mut script = axeyum_smtlib::parse_script(text).unwrap();
            let assertions = script.assertions.clone();
            let result = crate::solve(&mut script.arena, &assertions, &SolverConfig::default());
            assert!(
                !matches!(result, Ok(CheckResult::Unsat)),
                "satisfiable polarity/context near miss must not be refuted: {text}"
            );
        }
    }

    #[test]
    fn affine_growth_instantiation_refutes_repair_const_nterm() {
        let mut script = axeyum_smtlib::parse_script(include_str!(
            "../../../corpus/public-curated/quantified/LIA/cvc5-regress-clean/cli__regress1__quantifiers__repair-const-nterm.smt2"
        ))
        .unwrap();
        let assertion = script.assertions[0];
        let instances = affine_growth_instances(&mut script.arena, assertion)
            .unwrap()
            .expect("exact affine-growth shape must instantiate");
        assert_eq!(instances.len(), 2);
        assert_eq!(
            prove_quantified_unsat_via_egraph(
                &mut script.arena,
                &[assertion],
                &SolverConfig::default(),
            )
            .unwrap(),
            CheckResult::Unsat,
            "two consecutive symbolic counterexamples must refute the target"
        );
    }

    #[test]
    fn affine_growth_instantiation_declines_near_misses() {
        for text in [
            "(set-logic LIA) (declare-fun p () Int) (declare-fun a () Int) \
             (declare-fun b () Int) (assert (forall ((x Int)) \
             (not (>= (- (* 0 x) (ite (= x p) a b)) 1)))) (check-sat)",
            "(set-logic LIA) (declare-fun p () Int) (declare-fun a () Int) \
             (assert (forall ((x Int)) \
             (not (>= (- (* 3 x) (ite (= x p) a x)) 1)))) (check-sat)",
            "(set-logic LIA) (declare-fun p () Int) (declare-fun a () Int) \
             (declare-fun b () Int) (assert (forall ((x Int)) \
             (or (not (>= (- (* 3 x) (ite (= x p) a b)) 1)) true))) (check-sat)",
        ] {
            let mut script = axeyum_smtlib::parse_script(text).unwrap();
            let assertion = script.assertions[0];
            assert!(
                affine_growth_instances(&mut script.arena, assertion)
                    .unwrap()
                    .is_none()
            );
        }
    }

    #[test]
    #[allow(clippy::many_single_char_names)]
    fn closed_universal_with_no_trigger_is_refuted() {
        // The measured qbv-simp shape: ∀A B C D. (A=B ∧ C=D) ∨ (A=C ∧ B=D).
        // status unsat — the universal is *false* (A=0,B=1,C=0,D=0 falsifies it),
        // but its body has no function-application trigger, so the e-matching loop
        // alone returns `unknown`. Closed-universal falsification decides it.
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let mk = |arena: &mut TermArena, n: &str| {
            let s = arena.declare(n, sort).unwrap();
            (s, arena.var(s))
        };
        let (a, av) = mk(&mut arena, "A");
        let (b, bv) = mk(&mut arena, "B");
        let (c, cv) = mk(&mut arena, "C");
        let (d, dv) = mk(&mut arena, "D");
        let ab = arena.eq(av, bv).unwrap();
        let cd = arena.eq(cv, dv).unwrap();
        let ac = arena.eq(av, cv).unwrap();
        let bd = arena.eq(bv, dv).unwrap();
        let left = arena.and(ab, cd).unwrap();
        let right = arena.and(ac, bd).unwrap();
        let body = arena.or(left, right).unwrap();
        // Bind innermost-first so the peeled prefix is [A, B, C, D].
        let mut forall = arena.forall(d, body).unwrap();
        forall = arena.forall(c, forall).unwrap();
        forall = arena.forall(b, forall).unwrap();
        forall = arena.forall(a, forall).unwrap();

        let result =
            prove_quantified_unsat_via_egraph(&mut arena, &[forall], &SolverConfig::default())
                .unwrap();
        assert_eq!(
            result,
            CheckResult::Unsat,
            "a false closed universal with no trigger must be refuted"
        );
    }

    #[test]
    fn valid_closed_universal_is_not_refuted() {
        // ∀x. (x = x): valid (true), must NOT be reported unsat. The falsification
        // sub-check `¬(x=x)` is unsat, so the lever declines and the loop reaches
        // its own (non-unsat) verdict.
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let x = arena.declare("x", sort).unwrap();
        let xv = arena.var(x);
        let body = arena.eq(xv, xv).unwrap();
        let forall = arena.forall(x, body).unwrap();
        let result =
            prove_quantified_unsat_via_egraph(&mut arena, &[forall], &SolverConfig::default())
                .unwrap();
        assert_ne!(
            result,
            CheckResult::Unsat,
            "a valid closed universal must never be refuted"
        );
    }

    /// Builds the census `∀A B C D. (A=B ∧ C=D) ∨ (A=C ∧ B=D)` closed universal —
    /// a **false** sentence (A=0,B=1,C=0,D=0 falsifies it) that the closed-universal
    /// lever refutes when it is *positively* asserted. Returns the arena and the
    /// forall term, so the polarity tests can embed it in a Boolean context where
    /// refuting it would be **unsound**.
    #[allow(clippy::many_single_char_names)]
    fn false_closed_universal() -> (TermArena, TermId) {
        let mut arena = TermArena::new();
        // A narrow width so the front door's finite-domain expansion
        // (`check_with_quantifiers`, complete for `BitVec`) decides the nested-
        // polarity shapes end-to-end rather than falling through to the e-matching
        // fallback (which cannot bit-blast a residual quantifier).
        let sort = Sort::BitVec(4);
        let mk = |arena: &mut TermArena, n: &str| {
            let s = arena.declare(n, sort).unwrap();
            (s, arena.var(s))
        };
        let (a, av) = mk(&mut arena, "A");
        let (b, bv) = mk(&mut arena, "B");
        let (c, cv) = mk(&mut arena, "C");
        let (d, dv) = mk(&mut arena, "D");
        let ab = arena.eq(av, bv).unwrap();
        let cd = arena.eq(cv, dv).unwrap();
        let ac = arena.eq(av, cv).unwrap();
        let bd = arena.eq(bv, dv).unwrap();
        let left = arena.and(ab, cd).unwrap();
        let right = arena.and(ac, bd).unwrap();
        let body = arena.or(left, right).unwrap();
        // Innermost-first, so the peeled prefix is [A, B, C, D].
        let mut forall = arena.forall(d, body).unwrap();
        forall = arena.forall(c, forall).unwrap();
        forall = arena.forall(b, forall).unwrap();
        forall = arena.forall(a, forall).unwrap();
        (arena, forall)
    }

    /// DEBT 3 polarity guard — the closed-universal falsification lever must fire
    /// ONLY on a **top-level positively-asserted** universal. Here the lever's owner
    /// [`prove_quantified_unsat_via_egraph`] is handed a false `∀` buried under a
    /// top-level `or` (an `Op::Or` node, never in the `foralls` bucket): it must
    /// never forge an `unsat`, whatever the ground solver makes of the disjunction.
    /// (`(or (false ∀) …)` is TRUE, so an `unsat` would be unsound.)
    fn lever_never_forges_unsat(assertion: TermId, arena: &mut TermArena) {
        // The lever's owner: proves the lever itself never fires on the wrong
        // polarity. A ground solver that declines the embedded quantifier surfaces as
        // `Err(Unsupported)` — which is NOT an `unsat`, so the property holds.
        let via_lever =
            prove_quantified_unsat_via_egraph(arena, &[assertion], &SolverConfig::default());
        assert!(
            !matches!(via_lever, Ok(CheckResult::Unsat)),
            "closed-universal lever forged an unsat on a non-top-level universal: {via_lever:?}",
        );
    }

    #[test]
    fn forall_under_or_with_true_branch_is_not_refuted() {
        let (mut arena, forall) = false_closed_universal();
        let tru = arena.bool_const(true);
        let disj = arena.or(forall, tru).unwrap();
        // The lever must not forge an unsat.
        lever_never_forges_unsat(disj, &mut arena);
        // End-to-end: the real front door decides it correctly — `(or ∀ true)` is
        // TRUE, so `sat` (via finite BV expansion), never `unsat`.
        let end_to_end = crate::solve(&mut arena, &[disj], &SolverConfig::default()).unwrap();
        assert!(
            matches!(end_to_end, CheckResult::Sat(_)),
            "(or (false ∀) true) is TRUE — solve must return sat, got {end_to_end:?}",
        );
    }

    #[test]
    fn forall_under_or_with_sat_ground_branch_is_not_refuted() {
        let (mut arena, forall) = false_closed_universal();
        let p = arena.bool_var("p_free").unwrap(); // a free Boolean: can be true
        let disj = arena.or(forall, p).unwrap();
        lever_never_forges_unsat(disj, &mut arena);
        let end_to_end = crate::solve(&mut arena, &[disj], &SolverConfig::default()).unwrap();
        assert!(
            matches!(end_to_end, CheckResult::Sat(_)),
            "(or (false ∀) p) is satisfiable (p=true) — got {end_to_end:?}",
        );
    }

    /// DEBT 3 polarity guard: `¬(∀x⃗. body)` with a **false** body-universal is
    /// `∃x⃗. ¬body`, which is TRUE — so the assertion is satisfiable and must NOT be
    /// `unsat`. Refuting the *inner* positive `∀` (the wrong polarity) would forge an
    /// unsat here; the `not` node is not an `Op::Forall`, so the lever never fires.
    #[test]
    fn negated_false_universal_is_not_refuted() {
        let (mut arena, forall) = false_closed_universal();
        let neg = arena.not(forall).unwrap();
        lever_never_forges_unsat(neg, &mut arena);
        let end_to_end = crate::solve(&mut arena, &[neg], &SolverConfig::default()).unwrap();
        assert!(
            matches!(end_to_end, CheckResult::Sat(_)),
            "¬(false ∀) = ∃¬body is TRUE — solve must return sat, got {end_to_end:?}",
        );
    }

    /// DEBT 3 polarity guard: a false closed `∀` in the **then** branch of an `ite`
    /// whose condition can select the (true) **else** branch must NOT be `unsat`.
    #[test]
    fn forall_inside_ite_then_branch_is_not_refuted() {
        let (mut arena, forall) = false_closed_universal();
        let cond = arena.bool_var("c_free").unwrap();
        let tru = arena.bool_const(true);
        // (ite c (false ∀) true): choosing c=false yields the true else branch.
        let ite = arena.ite(cond, forall, tru).unwrap();
        lever_never_forges_unsat(ite, &mut arena);
        let end_to_end = crate::solve(&mut arena, &[ite], &SolverConfig::default()).unwrap();
        assert!(
            matches!(end_to_end, CheckResult::Sat(_)),
            "(ite c (false ∀) true) is satisfiable (c=false) — got {end_to_end:?}",
        );
    }

    /// Control: the same false closed universal asserted **positively** at top level
    /// IS refuted (by the lever), confirming the polarity tests above are non-vacuous
    /// — the universal really is false, so only its *positive* top-level assertion is
    /// unsat.
    #[test]
    fn positive_false_universal_control_is_refuted() {
        let (mut arena, forall) = false_closed_universal();
        let end_to_end = crate::solve(&mut arena, &[forall], &SolverConfig::default()).unwrap();
        assert_eq!(
            end_to_end,
            CheckResult::Unsat,
            "the positively-asserted false closed universal must be unsat (control)",
        );
    }

    #[test]
    fn open_universal_is_not_treated_as_closed() {
        // ∀x. (f x) = c has a free function symbol `f` — it is NOT a closed
        // sentence, so `body_is_closed_qf` rejects it and the falsification lever
        // does not fire (the e-matching path owns it).
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let f = arena.declare_fun("f", &[sort], sort).unwrap();
        let c = arena.bv_const(8, 5).unwrap();
        let x = arena.declare("x", sort).unwrap();
        let xv = arena.var(x);
        let fx = arena.apply(f, &[xv]).unwrap();
        let body = arena.eq(fx, c).unwrap();
        let bound: HashSet<SymbolId> = std::iter::once(x).collect();
        assert!(
            !body_is_closed_qf(&arena, body, &bound),
            "a body mentioning a free function symbol is not closed"
        );
    }

    #[test]
    fn non_forall_or_no_trigger_yields_nothing() {
        let mut arena = TermArena::new();
        let p = arena.bool_var("p").unwrap();
        // Not a forall.
        assert!(instantiate_forall_via_egraph(&mut arena, &[p], p).is_empty());
        // A forall whose body has no unary trigger over the bound variable.
        let x = arena.declare("x", Sort::Bool).unwrap();
        let xv = arena.var(x);
        let body = arena.or(xv, p).unwrap();
        let forall = arena.forall(x, body).unwrap();
        assert!(instantiate_forall_via_egraph(&mut arena, &[p], forall).is_empty());
    }

    // --- Nested quantifier registration (slice 2) --------------------------

    #[test]
    fn conjunctive_nesting_is_extracted_into_independent_universals() {
        // `∀x. (p(x) ∧ ∀y. q(x, y))` — the conjunctive skeleton is entailed all
        // the way down, so both universals become assertions with their own
        // (minimized) prefixes and therefore their own body-derived triggers.
        // Nothing lands in the non-entailed registration bucket.
        let mut arena = TermArena::new();
        let p = arena.declare_fun("p", &[Sort::Int], Sort::Bool).unwrap();
        let q = arena
            .declare_fun("q", &[Sort::Int, Sort::Int], Sort::Bool)
            .unwrap();
        let x = arena.declare("x", Sort::Int).unwrap();
        let y = arena.declare("y", Sort::Int).unwrap();
        let (xv, yv) = (arena.var(x), arena.var(y));
        let px = arena.apply(p, &[xv]).unwrap();
        let qxy = arena.apply(q, &[xv, yv]).unwrap();
        let inner = arena.forall(y, qxy).unwrap();
        let conjunction = arena.and(px, inner).unwrap();
        let assertion = arena.forall(x, conjunction).unwrap();

        let extraction = extract_nested_universals(&mut arena, &[assertion]);

        assert!(
            extraction.nested.is_empty(),
            "a conjunctive position is entailed, so nothing is merely registered"
        );
        assert_eq!(extraction.assertions.len(), 2);
        let prefixes: Vec<usize> = extraction
            .assertions
            .iter()
            .map(|&term| peel_foralls(&arena, term).0.len())
            .collect();
        assert_eq!(
            prefixes,
            vec![1, 2],
            "`p(x)` keeps one binder; `q(x, y)` gets both -- neither is glued to \
             the other's variables"
        );
    }

    #[test]
    fn a_universal_under_a_disjunction_is_registered_but_not_asserted() {
        // `∀x. (p(x) ∨ ∀y. q(x, y))` — `∀x∀y. q(x, y)` is NOT a consequence, so
        // the inner universal must land in the registration bucket, keeping its
        // own binder prefix and its own body.
        let mut arena = TermArena::new();
        let p = arena.declare_fun("p", &[Sort::Int], Sort::Bool).unwrap();
        let q = arena
            .declare_fun("q", &[Sort::Int, Sort::Int], Sort::Bool)
            .unwrap();
        let x = arena.declare("x", Sort::Int).unwrap();
        let y = arena.declare("y", Sort::Int).unwrap();
        let (xv, yv) = (arena.var(x), arena.var(y));
        let px = arena.apply(p, &[xv]).unwrap();
        let qxy = arena.apply(q, &[xv, yv]).unwrap();
        let inner = arena.forall(y, qxy).unwrap();
        let disjunction = arena.or(px, inner).unwrap();
        let assertion = arena.forall(x, disjunction).unwrap();

        let extraction = extract_nested_universals(&mut arena, &[assertion]);

        assert_eq!(extraction.assertions, vec![assertion]);
        assert_eq!(extraction.nested.len(), 1);
        assert_eq!(extraction.nested[0].vars, vec![x, y]);
        assert_eq!(extraction.nested[0].body, qxy);

        // The registration is first class in the driver: it is compiled with a
        // trigger taken from `q(x, y)` -- its own body -- not from the
        // disjunction it sits in.
        let session =
            IncrementalEmatchSession::new_with_nested(&mut arena, &[assertion], &extraction.nested);
        let registered = session
            .quantifiers
            .iter()
            .find(|quantifier| !quantifier.active)
            .expect("the nested universal is registered");
        assert_eq!(registered.body, qxy);
        assert_eq!(
            registered.pattern_indices.len(),
            1,
            "one trigger, `q(x, y)`, covering both of its variables"
        );
    }

    #[test]
    fn a_registered_universal_matches_but_produces_no_instance() {
        // The registration is *triggered* (its pattern joins a tuple over the
        // ground terms) yet contributes nothing to the ground set, which is the
        // exact soundness contract of slice 2.
        let mut arena = TermArena::new();
        let q_fun = arena
            .declare_fun("q", &[Sort::Int, Sort::Int], Sort::Bool)
            .unwrap();
        let a_sym = arena.declare("a", Sort::Int).unwrap();
        let b_sym = arena.declare("b", Sort::Int).unwrap();
        let x_sym = arena.declare("x", Sort::Int).unwrap();
        let y_sym = arena.declare("y", Sort::Int).unwrap();
        let (av, bv, xv, yv) = (
            arena.var(a_sym),
            arena.var(b_sym),
            arena.var(x_sym),
            arena.var(y_sym),
        );
        let qxy = arena.apply(q_fun, &[xv, yv]).unwrap();
        let qab = arena.apply(q_fun, &[av, bv]).unwrap();
        let registration = NestedRegistration {
            quantifier: {
                let inner = arena.forall(y_sym, qxy).unwrap();
                arena.forall(x_sym, inner).unwrap()
            },
            vars: vec![x_sym, y_sym],
            body: qxy,
            context: None,
            inert: Some(InertReason::Untracked),
        };
        let ground = vec![qab];

        let mut session =
            IncrementalEmatchSession::new_with_nested(&mut arena, &[], &[registration]);
        session.extend_ground(&arena, &ground);
        let tuples = session.match_witness_tuples(None);

        assert_eq!(tuples.len(), 1);
        assert_eq!(
            tuples[0].as_deref(),
            Some([vec![av, bv]].as_slice()),
            "the registration's own trigger fires on the ground application"
        );
        let batches = session.lazy_clause_batches(&mut arena, None);
        assert_eq!(batches.len(), 1);
        assert!(
            batches[0].urgent.is_empty()
                && batches[0].units.is_empty()
                && batches[0].deferred.is_empty()
                && batches[0].instance_certificates.is_empty(),
            "a registration must never yield an instance or a certificate"
        );
    }

    #[test]
    fn registered_instances_must_not_refute_a_satisfiable_query() {
        // SOUNDNESS-NEGATIVE. `f(a) = 1` together with `g = 1 ∨ ∀y. f(y) = 0` is
        // satisfiable (take the left disjunct). Were the registration's instance
        // `f(a) = 0` asserted, the ground set would be `unsat` -- so this returns
        // anything BUT `unsat`.
        let mut arena = TermArena::new();
        let f = arena.declare_fun("f", &[Sort::Int], Sort::Int).unwrap();
        let a = arena.declare("a", Sort::Int).unwrap();
        let g = arena.declare("g", Sort::Int).unwrap();
        let y = arena.declare("y", Sort::Int).unwrap();
        let (av, gv, yv) = (arena.var(a), arena.var(g), arena.var(y));
        let zero = arena.int_const(0);
        let one = arena.int_const(1);
        let fa = arena.apply(f, &[av]).unwrap();
        let fa_is_one = arena.eq(fa, one).unwrap();
        let fy = arena.apply(f, &[yv]).unwrap();
        let fy_is_zero = arena.eq(fy, zero).unwrap();
        let inner = arena.forall(y, fy_is_zero).unwrap();
        let g_is_one = arena.eq(gv, one).unwrap();
        let disjunction = arena.or(g_is_one, inner).unwrap();
        let assertions = vec![fa_is_one, disjunction];

        let extraction = extract_nested_universals(&mut arena, &assertions);
        assert_eq!(
            extraction.nested.len(),
            1,
            "the disjunct universal is registered, never asserted"
        );

        let mut stats = QuantifierLoopStats::default();
        let result = prove_quantified_unsat_via_egraph_impl(
            &mut arena,
            &extraction.assertions,
            &extraction.nested,
            &SolverConfig::default(),
            None,
            true,
            true,
            &mut stats,
            // tests exercise the verdict, not certification: an empty
            // anchor never matches the working list, so no certificate
            // is built and none is claimed.
            &[],
            &mut None,
        )
        .unwrap();

        assert!(
            !matches!(result, CheckResult::Unsat),
            "a registration's instances are not consequences; refuting here would \
             be a wrong `unsat`, got {result:?}"
        );
    }

    #[test]
    fn extraction_keeps_a_genuine_top_level_refutation() {
        // The decomposition must not lose reach: `f(a) = 1 ∧ ∀y. f(y) = 0` is
        // still refuted after extraction (the universal is in a conjunctive,
        // hence entailed, position).
        let mut arena = TermArena::new();
        let f = arena.declare_fun("f", &[Sort::Int], Sort::Int).unwrap();
        let a = arena.declare("a", Sort::Int).unwrap();
        let y = arena.declare("y", Sort::Int).unwrap();
        let (av, yv) = (arena.var(a), arena.var(y));
        let zero = arena.int_const(0);
        let one = arena.int_const(1);
        let fa = arena.apply(f, &[av]).unwrap();
        let fa_is_one = arena.eq(fa, one).unwrap();
        let fy = arena.apply(f, &[yv]).unwrap();
        let fy_is_zero = arena.eq(fy, zero).unwrap();
        let universal = arena.forall(y, fy_is_zero).unwrap();
        let conjunction = arena.and(fa_is_one, universal).unwrap();

        let extraction = extract_nested_universals(&mut arena, &[conjunction]);
        assert!(extraction.nested.is_empty());

        let mut stats = QuantifierLoopStats::default();
        let result = prove_quantified_unsat_via_egraph_impl(
            &mut arena,
            &extraction.assertions,
            &extraction.nested,
            &SolverConfig::default(),
            None,
            true,
            true,
            &mut stats,
            // tests exercise the verdict, not certification: an empty
            // anchor never matches the working list, so no certificate
            // is built and none is claimed.
            &[],
            &mut None,
        )
        .unwrap();

        assert!(matches!(result, CheckResult::Unsat), "got {result:?}");
    }

    #[test]
    fn nested_layout_and_registration_compose_without_refuting_a_satisfiable_query() {
        // SOUNDNESS-NEGATIVE, slice 1 + slice 2 together.
        //
        //   p(a),  ¬q(a, c),  ∀x. (p(x) ∨ ∃z. ∀y. r(x, z, y) ∧ q(x, y))
        //
        // is satisfiable: interpret `p` as true everywhere and the disjunction
        // never needs its right side. The registered `∀y` is exactly the binder
        // whose instance `q(a, c)` would contradict `¬q(a, c)`, so any leak from
        // registration into the asserted ground set shows up here as a wrong
        // `unsat`. It also exercises the layout's Skolem dependency: `z` becomes
        // a function of `x`, under the preserved nesting.
        let mut arena = TermArena::new();
        let p_fun = arena.declare_fun("p", &[Sort::Int], Sort::Bool).unwrap();
        let q_fun = arena
            .declare_fun("q", &[Sort::Int, Sort::Int], Sort::Bool)
            .unwrap();
        let r_fun = arena
            .declare_fun("r", &[Sort::Int, Sort::Int, Sort::Int], Sort::Bool)
            .unwrap();
        let a_sym = arena.declare("a", Sort::Int).unwrap();
        let c_sym = arena.declare("c", Sort::Int).unwrap();
        let x_sym = arena.declare("x", Sort::Int).unwrap();
        let y_sym = arena.declare("y", Sort::Int).unwrap();
        let z_sym = arena.declare("z", Sort::Int).unwrap();
        let (av, cv, xv, yv, zv) = (
            arena.var(a_sym),
            arena.var(c_sym),
            arena.var(x_sym),
            arena.var(y_sym),
            arena.var(z_sym),
        );
        let pa = arena.apply(p_fun, &[av]).unwrap();
        let qac = arena.apply(q_fun, &[av, cv]).unwrap();
        let not_qac = arena.not(qac).unwrap();
        let px = arena.apply(p_fun, &[xv]).unwrap();
        let rxzy = arena.apply(r_fun, &[xv, zv, yv]).unwrap();
        let qxy = arena.apply(q_fun, &[xv, yv]).unwrap();
        let inner_body = arena.and(rxzy, qxy).unwrap();
        let all_y = arena.forall(y_sym, inner_body).unwrap();
        let some_z = arena.exists(z_sym, all_y).unwrap();
        let disjunction = arena.or(px, some_z).unwrap();
        let all_x = arena.forall(x_sym, disjunction).unwrap();

        let skolemized = crate::quant_skolemize::skolemize_assertions_with_layout(
            &mut arena,
            &[all_x],
            crate::quant_skolemize::QuantifierLayout::Nested,
        )
        .unwrap();
        assert!(skolemized.changed);

        let mut assertions = vec![pa, not_qac];
        assertions.extend(skolemized.assertions.iter().copied());
        let extraction = extract_nested_universals(&mut arena, &assertions);
        assert_eq!(
            extraction.nested.len(),
            1,
            "the `∀y` under the disjunction is registered, not asserted"
        );

        let mut stats = QuantifierLoopStats::default();
        let result = prove_quantified_unsat_via_egraph_impl(
            &mut arena,
            &extraction.assertions,
            &extraction.nested,
            &SolverConfig::default(),
            None,
            true,
            true,
            &mut stats,
            // tests exercise the verdict, not certification: an empty
            // anchor never matches the working list, so no certificate
            // is built and none is claimed.
            &[],
            &mut None,
        )
        .unwrap();

        assert!(
            !matches!(result, CheckResult::Unsat),
            "the query is satisfiable; got {result:?}"
        );
    }

    /// `(∀x. ¬p(x) ∨ ∀y. q(x, y))`, `p(a)`, `¬q(a, b)` — plus the symbols the
    /// caller asks for. The refutation exists only through the inner `∀y`, which
    /// no top-level prefix reaches: it is exposed by instantiating `x := a`.
    fn staged_nested_shape() -> (TermArena, TermId, TermId, TermId, SymbolId, SymbolId) {
        let mut arena = TermArena::new();
        let p_fun = arena.declare_fun("p", &[Sort::Int], Sort::Bool).unwrap();
        let q_fun = arena
            .declare_fun("q", &[Sort::Int, Sort::Int], Sort::Bool)
            .unwrap();
        let a_sym = arena.declare("a", Sort::Int).unwrap();
        let b_sym = arena.declare("b", Sort::Int).unwrap();
        let x_sym = arena.declare("x", Sort::Int).unwrap();
        let y_sym = arena.declare("y", Sort::Int).unwrap();
        let (av, bv, xv, yv) = (
            arena.var(a_sym),
            arena.var(b_sym),
            arena.var(x_sym),
            arena.var(y_sym),
        );
        let pa = arena.apply(p_fun, &[av]).unwrap();
        let qab = arena.apply(q_fun, &[av, bv]).unwrap();
        let not_qab = arena.not(qab).unwrap();
        let px = arena.apply(p_fun, &[xv]).unwrap();
        let not_px = arena.not(px).unwrap();
        let qxy = arena.apply(q_fun, &[xv, yv]).unwrap();
        let all_y = arena.forall(y_sym, qxy).unwrap();
        let disjunction = arena.or(not_px, all_y).unwrap();
        let all_x = arena.forall(x_sym, disjunction).unwrap();
        (arena, all_x, pa, not_qab, x_sym, y_sym)
    }

    #[test]
    fn positive_replacement_builds_the_entailed_clause_not_the_bare_instance() {
        // `∀x. (¬p(x) ∨ ∀y. q(x, y))` with `x := a, y := b` yields the clause
        // `¬p(a) ∨ q(a, b)` — entailed. The bare instance `q(a, b)` is NOT, and
        // the constructor must never produce it.
        let (mut arena, owner, _, _, x_sym, y_sym) = staged_nested_shape();
        let a_sym = arena.declare("a", Sort::Int).unwrap();
        let b_sym = arena.declare("b", Sort::Int).unwrap();
        let (av, bv) = (arena.var(a_sym), arena.var(b_sym));

        let formula =
            positive_instance_formula(&mut arena, owner, &[1], &[x_sym, y_sym], &[av, bv])
                .expect("the disjunctive position is positive");

        let p_fun = arena.find_function("p").unwrap();
        let q_fun = arena.find_function("q").unwrap();
        let pa = arena.apply(p_fun, &[av]).unwrap();
        let not_pa = arena.not(pa).unwrap();
        let qab = arena.apply(q_fun, &[av, bv]).unwrap();
        let expected = arena.or(not_pa, qab).unwrap();
        assert_eq!(formula, expected);
        assert_ne!(formula, qab, "the bare instance is not a consequence");
    }

    #[test]
    fn positive_replacement_keeps_uninstantiated_owner_binders_quantified() {
        // `∀x∀z. (¬p(x) ∨ ¬p(z) ∨ ∀y. q(x, y))` instantiated at `x := a, y := b`
        // must keep `z` universally quantified: dropping it would assert a
        // stronger formula than the owner entails.
        let mut arena = TermArena::new();
        let p_fun = arena.declare_fun("p", &[Sort::Int], Sort::Bool).unwrap();
        let q_fun = arena
            .declare_fun("q", &[Sort::Int, Sort::Int], Sort::Bool)
            .unwrap();
        let a_sym = arena.declare("a", Sort::Int).unwrap();
        let b_sym = arena.declare("b", Sort::Int).unwrap();
        let x_sym = arena.declare("x", Sort::Int).unwrap();
        let y_sym = arena.declare("y", Sort::Int).unwrap();
        let z_sym = arena.declare("z", Sort::Int).unwrap();
        let (av, bv, xv, yv, zv) = (
            arena.var(a_sym),
            arena.var(b_sym),
            arena.var(x_sym),
            arena.var(y_sym),
            arena.var(z_sym),
        );
        let not_px = {
            let px = arena.apply(p_fun, &[xv]).unwrap();
            arena.not(px).unwrap()
        };
        let z_disjunct = {
            let pz = arena.apply(p_fun, &[zv]).unwrap();
            arena.not(pz).unwrap()
        };
        let qxy = arena.apply(q_fun, &[xv, yv]).unwrap();
        let all_y = arena.forall(y_sym, qxy).unwrap();
        let inner_or = arena.or(z_disjunct, all_y).unwrap();
        let body = arena.or(not_px, inner_or).unwrap();
        let owner = {
            let inner = arena.forall(z_sym, body).unwrap();
            arena.forall(x_sym, inner).unwrap()
        };

        let formula =
            positive_instance_formula(&mut arena, owner, &[1, 1], &[x_sym, y_sym], &[av, bv])
                .expect("the doubly nested disjunction is still positive");
        let (remaining, _) = peel_foralls(&arena, formula);
        assert_eq!(remaining, vec![z_sym], "z must stay universally quantified");
    }

    #[test]
    fn positive_replacement_refuses_a_path_that_crosses_a_binder() {
        // SOUNDNESS-NEGATIVE. `A ∨ ∀u. (¬p(u) ∨ ∀y. q(u, y))` does NOT entail
        // `A ∨ ∀u. (¬p(u) ∨ q(c, d))`: substituting the path binder `u` is only
        // licensed for the `u := c` instance of that disjunct. The walk therefore
        // refuses any step through a `forall`.
        let mut arena = TermArena::new();
        let p_fun = arena.declare_fun("p", &[Sort::Int], Sort::Bool).unwrap();
        let q_fun = arena
            .declare_fun("q", &[Sort::Int, Sort::Int], Sort::Bool)
            .unwrap();
        let flag = arena.declare("flag", Sort::Bool).unwrap();
        let c_sym = arena.declare("c", Sort::Int).unwrap();
        let d_sym = arena.declare("d", Sort::Int).unwrap();
        let u_sym = arena.declare("u", Sort::Int).unwrap();
        let y_sym = arena.declare("y", Sort::Int).unwrap();
        let (flagv, cv, dv, uv, yv) = (
            arena.var(flag),
            arena.var(c_sym),
            arena.var(d_sym),
            arena.var(u_sym),
            arena.var(y_sym),
        );
        let not_pu = {
            let pu = arena.apply(p_fun, &[uv]).unwrap();
            arena.not(pu).unwrap()
        };
        let quy = arena.apply(q_fun, &[uv, yv]).unwrap();
        let all_y = arena.forall(y_sym, quy).unwrap();
        let inner_or = arena.or(not_pu, all_y).unwrap();
        let all_u = arena.forall(u_sym, inner_or).unwrap();
        let owner = arena.or(flagv, all_u).unwrap();

        // The `∀y` sits at owner argument 1, then *through the `∀u` binder*, then
        // at argument 1 again — a path the constructor must not walk.
        assert!(
            positive_instance_formula(&mut arena, owner, &[1, 0, 1], &[u_sym, y_sym], &[cv, dv])
                .is_none(),
            "a replacement under a path binder is not entailed",
        );
    }

    #[test]
    fn positive_replacement_refuses_partial_and_capturing_substitutions() {
        // SOUNDNESS-NEGATIVE. `∀x∀y. q(x, y)` at a positive position entails an
        // instance only when EVERY inner binder is instantiated (otherwise the
        // remaining name becomes a free symbol, which is not a consequence), and
        // never when a binding mentions a symbol still bound at that position.
        let (mut arena, owner, _, _, x_sym, y_sym) = staged_nested_shape();
        let a_sym = arena.find_symbol("a").unwrap();
        let av = arena.var(a_sym);
        let xv = arena.var(x_sym);

        assert!(
            positive_instance_formula(&mut arena, owner, &[1], &[x_sym], &[av]).is_none(),
            "the inner binder y was left free",
        );
        assert!(
            positive_instance_formula(&mut arena, owner, &[1], &[x_sym, y_sym], &[av, xv])
                .is_none(),
            "binding y to the still-bound x captures",
        );
        assert!(
            positive_instance_formula(&mut arena, owner, &[0], &[x_sym, y_sym], &[av, av])
                .is_none(),
            "argument 0 of the disjunction is not a universal",
        );
        let true_term = arena.bool_const(true);
        assert!(
            positive_instance_formula(&mut arena, owner, &[1], &[x_sym, y_sym], &[av, true_term])
                .is_none(),
            "a Bool binding for an Int binder is a sort violation",
        );
    }

    #[test]
    fn positive_replacement_refuses_a_shadowed_binder() {
        // SOUNDNESS-NEGATIVE. Substitution here is binder-blind, so a name that
        // is re-bound *inside* the region being substituted would capture:
        // `∀x. (¬p(x) ∨ ∀y. (q(x, y) ∧ ∀x. r(x)))` at `x := a` must not rewrite
        // the inner `∀x`'s occurrences. The constructor refuses the shape.
        let mut arena = TermArena::new();
        let p_fun = arena.declare_fun("p", &[Sort::Int], Sort::Bool).unwrap();
        let q_fun = arena
            .declare_fun("q", &[Sort::Int, Sort::Int], Sort::Bool)
            .unwrap();
        let r_fun = arena.declare_fun("r", &[Sort::Int], Sort::Bool).unwrap();
        let a_sym = arena.declare("a", Sort::Int).unwrap();
        let b_sym = arena.declare("b", Sort::Int).unwrap();
        let x_sym = arena.declare("x", Sort::Int).unwrap();
        let y_sym = arena.declare("y", Sort::Int).unwrap();
        let (av, bv, xv, yv) = (
            arena.var(a_sym),
            arena.var(b_sym),
            arena.var(x_sym),
            arena.var(y_sym),
        );
        let not_px = {
            let px = arena.apply(p_fun, &[xv]).unwrap();
            arena.not(px).unwrap()
        };
        let qxy = arena.apply(q_fun, &[xv, yv]).unwrap();
        let rx = arena.apply(r_fun, &[xv]).unwrap();
        let shadowed = arena.forall(x_sym, rx).unwrap();
        let inner_body = arena.and(qxy, shadowed).unwrap();
        let all_y = arena.forall(y_sym, inner_body).unwrap();
        let disjunction = arena.or(not_px, all_y).unwrap();
        let owner = arena.forall(x_sym, disjunction).unwrap();

        assert!(
            positive_instance_formula(&mut arena, owner, &[1], &[x_sym, y_sym], &[av, bv])
                .is_none(),
            "the inner `∀x` shadows the binder being substituted",
        );
    }

    #[test]
    fn lazy_discovery_refutes_through_a_quantifier_exposed_by_an_instantiation() {
        // The keystone shape. `∀x. (¬p(x) ∨ ∀y. q(x, y))`, `p(a)`, `¬q(a, b)` is
        // unsat, and the only route runs through the inner `∀y` — which is not a
        // consequence on its own and is not reachable until `x := a` is
        // instantiated. Slice 2 registered it and produced nothing; slice 3
        // stages `¬p(a) ∨ q(a, b)` and closes it.
        let (mut arena, all_x, pa, not_qab, _, _) = staged_nested_shape();
        let extraction = extract_nested_universals(&mut arena, &[all_x, pa, not_qab]);
        assert_eq!(extraction.nested.len(), 1);
        assert!(
            extraction.nested[0].context.is_some(),
            "the `∀y` sits under an `or`, a positive position",
        );

        let mut stats = QuantifierLoopStats::default();
        let result = prove_quantified_unsat_via_egraph_impl(
            &mut arena,
            &extraction.assertions,
            &extraction.nested,
            &SolverConfig::default(),
            None,
            true,
            true,
            &mut stats,
            // tests exercise the verdict, not certification: an empty
            // anchor never matches the working list, so no certificate
            // is built and none is claimed.
            &[],
            &mut None,
        )
        .unwrap();
        assert!(matches!(result, CheckResult::Unsat), "got {result:?}");
    }

    #[test]
    fn lazy_discovery_registers_the_universal_an_instantiation_exposes() {
        // The registration `∀y. q(a, y)` does not exist in the assertion set: it
        // appears only inside the instance `¬p(a) ∨ ∀y. q(a, y)`. Scanning that
        // admitted instance is what registers it — the staging a flat prefix
        // cannot express.
        let (mut arena, all_x, pa, not_qab, _, _) = staged_nested_shape();
        let assertions = vec![all_x, pa, not_qab];
        let extraction = extract_nested_universals(&mut arena, &assertions);

        // The instance the active universal produces at `x := a`.
        let instance =
            instantiate_forall_via_egraph(&mut arena, &[pa, not_qab], extraction.assertions[0])
                .into_iter()
                .find(|&term| matches!(arena.node(term), TermNode::App { op: Op::BoolOr, .. }))
                .expect("x := a is matched by p(a)");

        let mut discovery = NestedDiscovery::new(&extraction.assertions);
        let mut retained = HashMap::new();
        retained.insert(
            instance,
            QuantifierGroundDerivation::Instance(QuantifierInstanceCertificate {
                assertion: extraction.assertions[0],
                bindings: vec![arena.var(arena.find_symbol("a").unwrap())],
                instance,
            }),
        );
        let found = discovery.scan(&mut arena, &[instance], &retained);

        assert_eq!(found, 1, "the exposed `∀y. q(a, y)` is registered");
        let registration = &discovery.pending_registrations[0];
        assert_eq!(
            registration.context.as_ref().map(|context| context.owner),
            Some(instance),
            "its owner is the instance that exposed it, not an original assertion",
        );
        assert_eq!(peel_foralls(&arena, registration.quantifier).0.len(), 1);
    }

    #[test]
    fn discovery_never_refutes_a_satisfiable_query_through_a_lazily_found_universal() {
        // SOUNDNESS-NEGATIVE for lazy discovery specifically.
        //
        //   ∀x. (¬p(x) ∨ ∀y. q(x, y)),  ¬p(a),  ¬q(a, b)
        //
        // is satisfiable (nothing forces `q`, because `p` is false at `a`). The
        // lazily discovered `∀y. q(a, y)` sits inside the instance
        // `¬p(a) ∨ ∀y. q(a, y)` and its BARE instance `q(a, b)` would contradict
        // `¬q(a, b)`. Only the clause `¬p(a) ∨ q(a, b)` is entailed, and it is
        // satisfied by `¬p(a)` — so any leak of the bare instance out of
        // discovery shows up right here as a wrong `unsat`.
        let (mut arena, all_x, pa, not_qab, _, _) = staged_nested_shape();
        let not_pa = arena.not(pa).unwrap();
        let extraction = extract_nested_universals(&mut arena, &[all_x, not_pa, not_qab]);

        let mut stats = QuantifierLoopStats::default();
        let result = prove_quantified_unsat_via_egraph_impl(
            &mut arena,
            &extraction.assertions,
            &extraction.nested,
            &SolverConfig::default(),
            None,
            true,
            true,
            &mut stats,
            // tests exercise the verdict, not certification: an empty
            // anchor never matches the working list, so no certificate
            // is built and none is claimed.
            &[],
            &mut None,
        )
        .unwrap();
        assert!(
            !matches!(result, CheckResult::Unsat),
            "the query is satisfiable; got {result:?}"
        );
    }

    #[test]
    fn discovery_refuses_an_owner_outside_the_trusted_set() {
        // SOUNDNESS-NEGATIVE. Staging is only ever licensed from a formula the
        // loop already checked. An owner that is neither an assertion nor a
        // retained derivation must be refused outright — fail-closed, counted.
        let (mut arena, all_x, pa, not_qab, x_sym, y_sym) = staged_nested_shape();
        let extraction = extract_nested_universals(&mut arena, &[all_x, pa, not_qab]);
        let mut matcher =
            IncrementalEmatchSession::new_with_nested(&mut arena, &[], &extraction.nested);
        // A forged tuple attributed to the registration, with the owner removed
        // from every trust source.
        matcher.pending_positive.push((
            0,
            vec![
                arena.var(arena.find_symbol("a").unwrap()),
                arena.var(arena.find_symbol("b").unwrap()),
            ],
        ));
        assert_eq!(matcher.quantifiers[0].vars, vec![x_sym, y_sym]);

        let mut discovery = NestedDiscovery::new(&[]);
        let mut seen = HashSet::new();
        let mut ground = Vec::new();
        let mut generations = TermGenerations::seed_sources(&arena, &[]);
        let mut retained = HashMap::new();
        let (admitted, promoted) = discovery.stage(
            &mut arena,
            &mut matcher,
            &mut retained,
            &mut seen,
            &mut ground,
            &mut generations,
        );
        assert!(admitted.is_empty() && promoted.is_empty());
        assert_eq!(discovery.rejected, 1, "the untrusted owner was refused");
        assert!(ground.is_empty());
        // ADR-2120: a refused replacement must leave no derivation behind
        // either. Recording provenance for something the trust check rejected
        // would put an unchecked conclusion in reach of a later owner.
        assert!(
            retained.is_empty(),
            "a refused replacement still recorded a derivation"
        );
    }

    // -----------------------------------------------------------------------
    // User trigger admission (`usable_trigger_groups`).
    //
    // These are unit tests rather than end-to-end ones because two of the three
    // guards are unreachable from a plain SMT-LIB file: the driver peels a whole
    // `∀x. ∀y.` chain into ONE universal, so a pattern spanning the chain is not
    // foreign, and the foreign case arises only for a nested REGISTRATION whose
    // binder prefix is a strict suffix. A guard tested only where it cannot fire
    // is a guard that cannot fail.
    // -----------------------------------------------------------------------

    /// `∀x. f(x) = a` over an uninterpreted sort, with `g`, `h` and a constant
    /// `a` also declared. Returns the arena, the variable index, and a builder
    /// for application terms over the bound variable.
    fn trigger_fixture() -> (TermArena, HashMap<SymbolId, u32>, SymbolId) {
        let mut arena = TermArena::new();
        let u = Sort::Uninterpreted(arena.declare_uninterpreted_sort("U"));
        arena.declare_fun("f", &[u], u).expect("f");
        arena.declare_fun("g", &[u], u).expect("g");
        let x = arena.declare("x", u).expect("x");
        let var_index: HashMap<SymbolId, u32> = [(x, 0)].into_iter().collect();
        (arena, var_index, x)
    }

    #[test]
    fn trigger_alt_shipped_cap_proposes_exactly_one() {
        // The OFF arm, pinned against the function it replaced.
        //
        // THE FIXTURE HAS TO DISCRIMINATE, and the first one did not. On
        // `f(x) = g(x)` both paths return one group and the same term, so a
        // mutation moving the short-circuit from `cap <= 1` to `cap <= 0`
        // SURVIVED: cap 1 fell through to the alternatives path and truncated
        // back to the same answer. `g(h(x)) = f(x)` separates them --
        // `select_triggers` takes the FIRST full-cover candidate in pre-order,
        // which is `g(h x)`, while the alternatives path drops `g(h x)` for
        // containing the full-cover `h x` and then ranks by size. The two paths
        // therefore disagree at cap 1, which is what makes the equality below a
        // measurement rather than a tautology.
        let (mut arena, var_index, x) = trigger_fixture();
        let xt = arena.var(x);
        let sort = arena.sort_of(xt);
        arena.declare_fun("h", &[sort], sort).expect("h");
        let f = arena.find_function("f").expect("f");
        let g = arena.find_function("g").expect("g");
        let h = arena.find_function("h").expect("h");
        let hx = arena.apply(h, &[xt]).expect("h x");
        let ghx = arena.apply(g, &[hx]).expect("g (h x)");
        let fx = arena.apply(f, &[xt]).expect("f x");
        let body = arena.eq(ghx, fx).expect("g (h x) = f x");
        let shipped = vec![select_triggers(&arena, body, &var_index)];
        assert_eq!(shipped, vec![vec![ghx]], "the fixture's pre-order first");
        assert_ne!(
            select_trigger_groups_with_cap(&arena, body, &var_index, 2),
            shipped,
            "the fixture does not discriminate, so the two assertions below hold \
             for any short-circuit and pin nothing"
        );
        assert_eq!(
            select_trigger_groups_with_cap(&arena, body, &var_index, 1),
            shipped,
        );
        assert_eq!(
            select_trigger_groups_with_cap(&arena, body, &var_index, 0),
            shipped,
            "a cap of 0 is the shipped arm, not an empty trigger set"
        );
    }

    #[test]
    fn trigger_alt_proper_subterm_is_irreflexive_and_finds_nesting() {
        // `is_proper_subterm` is tested DIRECTLY because the caller hides it: a
        // reflexive version makes every candidate contain itself, `minimal`
        // comes back empty, and `select_trigger_groups_with_cap`'s defensive
        // fallback to `full` then returns the same answer -- so that mutation
        // SURVIVED every test that went through the caller. A guard whose only
        // coverage runs through code that repairs it is not covered.
        let (mut arena, _var_index, x) = trigger_fixture();
        let f = arena.find_function("f").expect("f");
        let g = arena.find_function("g").expect("g");
        let xt = arena.var(x);
        let gx = arena.apply(g, &[xt]).expect("g x");
        let fgx = arena.apply(f, &[gx]).expect("f (g x)");
        assert!(is_proper_subterm(&arena, fgx, gx), "g x is inside f (g x)");
        assert!(is_proper_subterm(&arena, fgx, xt), "x is inside f (g x)");
        assert!(
            !is_proper_subterm(&arena, fgx, fgx),
            "PROPER excludes itself"
        );
        assert!(!is_proper_subterm(&arena, gx, gx));
        assert!(
            !is_proper_subterm(&arena, gx, fgx),
            "and it is not symmetric"
        );
    }

    #[test]
    fn trigger_alt_raised_cap_proposes_both_incomparable() {
        // NON-VACUITY CONTROL for every soundness test of this lever. `f(x)` and
        // `g(x)` both cover `x` and neither contains the other, so the cap has
        // something to select; if this returned one group, every "a raised cap
        // did not refute the satisfiable query" assertion elsewhere would be
        // measuring the SHIPPED arm twice.
        let (mut arena, var_index, x) = trigger_fixture();
        let f = arena.find_function("f").expect("f");
        let g = arena.find_function("g").expect("g");
        let xt = arena.var(x);
        let fx = arena.apply(f, &[xt]).expect("f x");
        let gx = arena.apply(g, &[xt]).expect("g x");
        let body = arena.eq(fx, gx).expect("f x = g x");
        let groups = select_trigger_groups_with_cap(&arena, body, &var_index, 4);
        assert_eq!(groups.len(), 2, "both candidates should survive");
        let flat: Vec<TermId> = groups.iter().flatten().copied().collect();
        assert!(flat.contains(&fx) && flat.contains(&gx));
        assert_eq!(
            select_trigger_groups_with_cap(&arena, body, &var_index, 1).len(),
            1,
            "and the shipped cap still proposes one, so the two arms differ"
        );
    }

    #[test]
    fn trigger_alt_container_candidate_is_dropped() {
        // `g(x)` is a proper subterm of `f(g(x))` and both cover `x`. Every
        // ground match of the outer term carries a match of the inner one, so
        // the outer proposes a subset at strictly higher matching cost. z3
        // reaches the same conclusion in `filter_bigger_patterns`.
        let (mut arena, var_index, x) = trigger_fixture();
        let f = arena.find_function("f").expect("f");
        let g = arena.find_function("g").expect("g");
        let xt = arena.var(x);
        let sort = arena.sort_of(xt);
        let a = arena.declare("a", sort).expect("a");
        let at = arena.var(a);
        let gx = arena.apply(g, &[xt]).expect("g x");
        let fgx = arena.apply(f, &[gx]).expect("f (g x)");
        let body = arena.eq(fgx, at).expect("f (g x) = a");
        let groups = select_trigger_groups_with_cap(&arena, body, &var_index, 8);
        assert_eq!(
            groups,
            vec![vec![gx]],
            "the containing candidate must not survive"
        );
    }

    #[test]
    fn trigger_alt_order_is_smallest_first_and_total() {
        // Determinism is a public API promise, and SMALLEST-FIRST is the
        // reference order (z3's `pattern_weight_lt`, cvc5's default
        // `triggerSelMode = MIN`).
        //
        // THE FIRST FIXTURE COULD NOT SEE THE DIFFERENCE. It compared `f(x)`
        // against `h(x)`, both of size 2, so the tie-break on `TermId` decided
        // and a mutation replacing the size key with a constant SURVIVED --
        // the test measured determinism and nothing else.
        //
        // Two bound variables fix that. `p(x, y)` has 3 distinct subterms and
        // `q(f(x), y)` has 4, and NEITHER contains the other, so the minimality
        // filter leaves both and size alone decides. `q(f(x), y)` is built
        // FIRST, so arena order and size order are OPPOSITE: only a size key
        // puts `p(x, y)` in front.
        // Names are spelled out rather than single letters: six one-character
        // bindings in one scope trips `clippy::many_single_char_names`, which is
        // `-D warnings` here.
        let mut arena = TermArena::new();
        let sort_u = Sort::Uninterpreted(arena.declare_uninterpreted_sort("U"));
        arena.declare_fun("f", &[sort_u], sort_u).expect("f");
        arena
            .declare_fun("p", &[sort_u, sort_u], sort_u)
            .expect("p");
        arena
            .declare_fun("q", &[sort_u, sort_u], sort_u)
            .expect("q");
        let var_x = arena.declare("x", sort_u).expect("x");
        let var_y = arena.declare("y", sort_u).expect("y");
        let var_index: HashMap<SymbolId, u32> = [(var_x, 0), (var_y, 1)].into_iter().collect();
        let fun_f = arena.find_function("f").expect("f");
        let fun_p = arena.find_function("p").expect("p");
        let fun_q = arena.find_function("q").expect("q");
        let xt = arena.var(var_x);
        let yt = arena.var(var_y);
        let fx = arena.apply(fun_f, &[xt]).expect("f x");
        let qfxy = arena.apply(fun_q, &[fx, yt]).expect("q (f x) y");
        let pxy = arena.apply(fun_p, &[xt, yt]).expect("p x y");
        assert!(qfxy < pxy, "the fixture needs arena order OPPOSITE to size");
        assert!(
            witness_size(&arena, pxy) < witness_size(&arena, qfxy),
            "and the two candidates must differ in SIZE, or this test cannot \
             distinguish a size key from a constant one"
        );
        let body = arena.eq(pxy, qfxy).expect("p x y = q (f x) y");
        let groups = select_trigger_groups_with_cap(&arena, body, &var_index, 8);
        assert_eq!(
            groups,
            vec![vec![pxy], vec![qfxy]],
            "smallest first, not arena order"
        );
        for _ in 0..4 {
            assert_eq!(
                select_trigger_groups_with_cap(&arena, body, &var_index, 8),
                groups,
                "two identical calls ordered the alternatives differently"
            );
        }
        assert_eq!(
            select_trigger_groups_with_cap(&arena, body, &var_index, 1).len(),
            1,
            "the cap truncates"
        );
    }

    #[test]
    fn trigger_alt_no_full_cover_falls_back() {
        // `x` occurs only under interpreted operators, so no application covers
        // it and the raised cap must behave exactly like the shipped one --
        // including when `select_triggers` itself returns empty.
        let (mut arena, var_index, x) = trigger_fixture();
        let xt = arena.var(x);
        let body = arena.eq(xt, xt).expect("x = x");
        assert_eq!(
            select_trigger_groups_with_cap(&arena, body, &var_index, 8),
            vec![select_triggers(&arena, body, &var_index)],
        );
    }

    #[test]
    fn a_usable_user_trigger_survives_admission() {
        let (mut arena, var_index, x) = trigger_fixture();
        let g = arena.find_function("g").expect("g");
        let xt = arena.var(x);
        let gx = arena.apply(g, &[xt]).expect("g x");
        let kept = usable_trigger_groups(&arena, &[vec![gx]], &var_index, &HashSet::new());
        assert_eq!(kept, vec![vec![gx]]);
    }

    #[test]
    fn a_non_application_trigger_is_refused() {
        let (mut arena, var_index, x) = trigger_fixture();
        let xt = arena.var(x);
        assert!(
            usable_trigger_groups(&arena, &[vec![xt]], &var_index, &HashSet::new()).is_empty(),
            "a bare variable has no root declaration to index by"
        );
    }

    #[test]
    fn a_trigger_that_leaves_a_variable_unbound_is_refused() {
        let mut arena = TermArena::new();
        let u = Sort::Uninterpreted(arena.declare_uninterpreted_sort("U"));
        arena.declare_fun("g", &[u], u).expect("g");
        let x = arena.declare("x", u).expect("x");
        let y = arena.declare("y", u).expect("y");
        let var_index: HashMap<SymbolId, u32> = [(x, 0), (y, 1)].into_iter().collect();
        let g = arena.find_function("g").expect("g");
        let xt = arena.var(x);
        let gx = arena.apply(g, &[xt]).expect("g x");
        assert!(
            usable_trigger_groups(&arena, &[vec![gx]], &var_index, &HashSet::new()).is_empty(),
            "every tuple this could produce leaves y unbound, and the join \
             discards those — the universal would be starved, not triggered"
        );
    }

    #[test]
    fn a_trigger_naming_a_foreign_binder_is_refused() {
        let (mut arena, var_index, x) = trigger_fixture();
        let u = Sort::Uninterpreted(arena.find_uninterpreted_sort("U").expect("U"));
        let outer = arena.declare("outer", u).expect("outer");
        let f = arena.find_function("f").expect("f");
        let g = arena.find_function("g").expect("g");
        let xt = arena.var(x);
        let outer_t = arena.var(outer);
        // `g(x)` alone is fine; `f(outer)` names a variable this universal does
        // not bind, so the multi-pattern must be refused whole.
        let gx = arena.apply(g, &[xt]).expect("g x");
        let f_outer = arena.apply(f, &[outer_t]).expect("f outer");
        let binders: HashSet<SymbolId> = [outer].into_iter().collect();
        assert!(
            usable_trigger_groups(&arena, &[vec![gx, f_outer]], &var_index, &binders).is_empty(),
            "`outer` freezes into a constant no ground term equals, so this \
             trigger would compile and never fire"
        );
        assert_eq!(
            usable_trigger_groups(&arena, &[vec![gx, f_outer]], &var_index, &HashSet::new()).len(),
            1,
            "the SAME group is admitted when `outer` is not a binder — the \
             refusal is about binder identity, not about the extra term"
        );
    }

    #[test]
    fn admission_keeps_the_usable_alternatives_and_drops_the_rest() {
        let (mut arena, var_index, x) = trigger_fixture();
        let g = arena.find_function("g").expect("g");
        let xt = arena.var(x);
        let gx = arena.apply(g, &[xt]).expect("g x");
        let kept = usable_trigger_groups(
            &arena,
            &[vec![xt], vec![gx], vec![xt, gx]],
            &var_index,
            &HashSet::new(),
        );
        assert_eq!(
            kept,
            vec![vec![gx]],
            "alternatives are independent: a bad one must not take a good one with it"
        );
    }

    #[test]
    fn the_session_unions_alternatives_instead_of_intersecting_them() {
        // The `pattern_groups` join is a SEPARATE code path from the one-shot
        // `instantiate_forall_via_egraph`, and it is the one the shipped loop
        // runs. Flattening the alternatives into the historical single
        // conjunctive join here produced NO test failure at all until this test
        // existed — the union was live and unguarded.
        //
        // `h a` and `f b` are the only ground applications. `(h x)` binds
        // `x := a`, `(f x)` binds `x := b`. Unioned that is two tuples;
        // intersected it is none.
        let mut arena = TermArena::new();
        let sort = Sort::Uninterpreted(arena.declare_uninterpreted_sort("U"));
        let func_f = arena.declare_fun("f", &[sort], sort).expect("f");
        let func_h = arena.declare_fun("h", &[sort], sort).expect("h");
        let sym_a = arena.declare("a", sort).expect("a");
        let sym_b = arena.declare("b", sort).expect("b");
        let sym_x = arena.declare("x", sort).expect("x");
        let (at, bt, xt) = (arena.var(sym_a), arena.var(sym_b), arena.var(sym_x));
        let fx = arena.apply(func_f, &[xt]).expect("f x");
        let hx = arena.apply(func_h, &[xt]).expect("h x");
        let body = arena.eq(fx, at).expect("body");
        let forall = arena.forall(sym_x, body).expect("forall");
        arena.set_quantifier_patterns(forall, vec![vec![hx], vec![fx]]);

        let ha = arena.apply(func_h, &[at]).expect("h a");
        let fb = arena.apply(func_f, &[bt]).expect("f b");

        let mut session = IncrementalEmatchSession::new(&mut arena, &[forall]);
        assert_eq!(
            session.quantifiers[0].pattern_groups.len(),
            2,
            "two `:pattern` attributes are two alternatives"
        );
        session.extend_ground(&arena, &[ha, fb]);
        let tuples = session.match_witness_tuples(None).remove(0);
        assert_eq!(
            tuples,
            Some(vec![vec![at], vec![bt]]),
            "alternatives must be unioned; intersecting them yields nothing here"
        );
    }

    #[test]
    fn quantifier_patterns_are_a_hint_and_not_part_of_the_term() {
        // The interner does not key on the annotation, and it must not: two
        // quantifiers differing only in their triggers ARE the same formula.
        // What makes the side table safe is that the parser mints a fresh
        // binder symbol per occurrence, so distinct source quantifiers are
        // distinct terms. This pins the half that lives in the IR.
        let (mut arena, _, x) = trigger_fixture();
        let f = arena.find_function("f").expect("f");
        let g = arena.find_function("g").expect("g");
        let xt = arena.var(x);
        let fx = arena.apply(f, &[xt]).expect("f x");
        let gx = arena.apply(g, &[xt]).expect("g x");
        let body = arena.eq(fx, gx).expect("body");
        let forall = arena.forall(x, body).expect("forall");
        assert!(arena.quantifier_patterns(forall).is_none());
        arena.set_quantifier_patterns(forall, vec![vec![gx]]);
        assert_eq!(
            arena.quantifier_patterns(forall),
            Some([vec![gx]].as_slice())
        );
        // Rebuilding the identical term returns the identical id, annotation
        // and all — the annotation is not part of the key.
        assert_eq!(arena.forall(x, body).expect("forall again"), forall);
        // An empty annotation is the same state as no annotation, so a consumer
        // cannot be narrowed by something it could not use.
        arena.set_quantifier_patterns(forall, vec![vec![]]);
        assert!(arena.quantifier_patterns(forall).is_none());
    }

    #[test]
    #[should_panic(expected = "forall/exists")]
    fn triggers_cannot_be_recorded_against_a_non_binder() {
        let (mut arena, _, x) = trigger_fixture();
        let f = arena.find_function("f").expect("f");
        let xt = arena.var(x);
        let fx = arena.apply(f, &[xt]).expect("f x");
        arena.set_quantifier_patterns(fx, vec![vec![fx]]);
    }

    /// Every way of writing the priming override badly resolves to the shipped
    /// budget, which is `0` — so a typo cannot silently turn on a route
    /// measured to cost `Arrow_Order/uf.558544`.
    #[test]
    fn a_bad_skolem_prime_override_degrades_to_the_shipped_budget() {
        assert_eq!(
            SKOLEM_PRIME_SHIPPED, 0,
            "the shipped arm is OFF; see the constant's own measurement"
        );
        for raw in [None, Some(""), Some("  "), Some("nope"), Some("-1")] {
            assert_eq!(
                parse_skolem_prime_budget(raw),
                SKOLEM_PRIME_SHIPPED,
                "AXEYUM_QINST_SKOLEM_PRIME={raw:?} must resolve to the shipped budget"
            );
        }
        // The measured arm must still be reachable by name, or the constant
        // recording it would be decoration.
        assert_eq!(
            parse_skolem_prime_budget(Some(" 512 ")),
            SKOLEM_PRIME_MEASURED_ARM,
            "the 2026-09-10 arm must be selectable in one environment variable"
        );
        assert_eq!(parse_skolem_prime_budget(Some("64")), 64);
    }

    /// The guard is scoped, so an A/B inside one process cannot leak.
    #[test]
    fn skolem_prime_override_is_scoped_to_the_guard() {
        let outside = skolem_prime_budget();
        let arm = outside.wrapping_add(7);
        {
            let _guard = SkolemPrimeGuard::set(arm);
            assert_eq!(
                skolem_prime_budget(),
                arm,
                "the guard's arm must be in force"
            );
        }
        assert_eq!(
            skolem_prime_budget(),
            outside,
            "the guard must restore on drop"
        );
    }

    /// Fixture for the priming tests: an uninterpreted carrier with a constant,
    /// a Skolem FUNCTION (`!qskf_`-prefixed, exactly as `quant_skolemize`
    /// names one), an ordinary function of the same shape, and a predicate.
    fn skolem_prime_fixture() -> (TermArena, Sort, TermId, FuncId, FuncId, FuncId) {
        let mut arena = TermArena::new();
        let carrier = arena.declare_uninterpreted_sort("SkpS");
        let sort = Sort::Uninterpreted(carrier);
        let c_symbol = arena.declare("skp_c", sort).unwrap();
        let c = arena.var(c_symbol);
        let skolem = arena.declare_fun("!qskf_0", &[sort], sort).unwrap();
        let ordinary = arena.declare_fun("skp_f", &[sort], sort).unwrap();
        let predicate = arena.declare_fun("skp_p", &[sort], Sort::Bool).unwrap();
        (arena, sort, c, skolem, ordinary, predicate)
    }

    /// The eligibility predicate, with the negatives that make it a predicate
    /// rather than a rubber stamp.
    ///
    /// Each negative is a distinct way the pass could waste its budget on a
    /// universal whose instantiation creates no new Skolem application, which
    /// is the only thing the 2026-09-10 measurement says is missing.
    #[test]
    fn skolem_priming_selects_only_applications_of_a_universal_s_own_vars() {
        let (mut arena, sort, c, skolem, ordinary, predicate) = skolem_prime_fixture();
        let x_symbol = arena.declare("skp_x", sort).unwrap();
        let x = arena.var(x_symbol);
        let y_symbol = arena.declare("skp_y", sort).unwrap();
        let y = arena.var(y_symbol);

        let sk_x = arena.apply(skolem, &[x]).unwrap();
        let body_direct = arena.apply(predicate, &[sk_x]).unwrap();
        assert!(
            body_applies_skolem_function_to_own_vars(&arena, body_direct, &[x]),
            "a Skolem function applied to this universal's own variable is the subject"
        );

        // Deeper than one level: the application the refutation needs is a
        // subterm of a subterm on most of the measured files.
        let nested = arena.apply(ordinary, &[sk_x]).unwrap();
        let body_nested = arena.apply(predicate, &[nested]).unwrap();
        assert!(
            body_applies_skolem_function_to_own_vars(&arena, body_nested, &[x]),
            "the application may sit anywhere in the body"
        );

        // NEGATIVE 1 — the argument is already ground, so instantiating this
        // universal creates no application that did not exist.
        let sk_c = arena.apply(skolem, &[c]).unwrap();
        let body_ground = arena.apply(predicate, &[sk_c]).unwrap();
        assert!(
            !body_applies_skolem_function_to_own_vars(&arena, body_ground, &[x]),
            "a Skolem function at a ground argument is already buildable by matching"
        );

        // NEGATIVE 2 — an ordinary function symbol. Every absent required term
        // in the measurement contained a Skolem symbol; an ordinary head is a
        // shape e-matching already reaches.
        let f_x = arena.apply(ordinary, &[x]).unwrap();
        let body_ordinary = arena.apply(predicate, &[f_x]).unwrap();
        assert!(
            !body_applies_skolem_function_to_own_vars(&arena, body_ordinary, &[x]),
            "an ordinary application is not this pass's subject"
        );

        // NEGATIVE 3 — another universal's variable. Instantiating THIS
        // universal leaves the application open, so priming it builds nothing.
        let sk_y = arena.apply(skolem, &[y]).unwrap();
        let body_foreign = arena.apply(predicate, &[sk_y]).unwrap();
        assert!(
            !body_applies_skolem_function_to_own_vars(&arena, body_foreign, &[x]),
            "a foreign bound variable leaves the application open after substitution"
        );

        // NEGATIVE 4 — no variables at all.
        assert!(
            !body_applies_skolem_function_to_own_vars(&arena, body_direct, &[]),
            "a universal with no binders has nothing to substitute"
        );
    }

    /// The pass builds the application, at the arguments it claims, and does
    /// nothing at all when its budget is `0`.
    ///
    /// This is a test of the PASS, not of a verdict, and deliberately so: a
    /// query small enough to write here is decided by the loop's other rungs
    /// with priming OFF — an earlier end-to-end form of this test failed on its
    /// own vacuity guard, which is the measurement that put this form here — so
    /// no toy can discriminate the two arms on a verdict. What discriminates
    /// them is the corpus A/B in
    /// `docs/research/03-measurements/building-the-skolem-application-2026-09-10.md`.
    /// What this pins is that the pass produces the term that measurement went
    /// looking for, and that the shipped `0` budget produces nothing.
    ///
    /// Delete the eligibility filter, the substitution, or the budget check and
    /// one of these assertions dies.
    /// The witness selector picks the SMALLEST member of a matched class when
    /// the lever is on, and the FIRST-INSERTED one when it is off.
    ///
    /// Driven through the cached `smallest_witness` field rather than the
    /// environment, deliberately: a test that only passes under an ambient
    /// variable is a gate on one shell, and this one must hold in every process
    /// that runs the suite.
    ///
    /// The fixture is the shape measured on
    /// `UFNIA/2019-Preiner/combined/f2_rw160.smt2`: a base equation merges an
    /// application `(pow2 c)` with a much smaller constant, and the application
    /// is inserted FIRST -- so the shipped arm substitutes the application and
    /// grows the term, which is the dilution this lever exists to test.
    #[test]
    fn the_witness_selector_prefers_the_smallest_member_only_when_enabled() {
        let mut arena = TermArena::new();
        let sort = Sort::Int;
        let pow2 = arena.declare_fun("wsel_pow2", &[sort], sort).unwrap();
        let c = arena.declare("wsel_c", sort).unwrap();
        let c_term = arena.var(c);
        let small = arena.declare("wsel_small", sort).unwrap();
        let small_term = arena.var(small);
        // `(pow2 c)` is strictly larger than `small`, and is inserted FIRST.
        let app = arena.apply(pow2, &[c_term]).unwrap();
        assert!(
            witness_size(&arena, app) > witness_size(&arena, small_term),
            "fixture must have a strictly larger application, else the test is vacuous"
        );

        let build = |smallest: bool| -> Option<TermId> {
            let mut bridge = InstBridge::new();
            bridge.smallest_witness = smallest;
            let app_node = bridge.add_term(&arena, app);
            let small_node = bridge.add_term(&arena, small_term);
            // The base equation: the two are the same value.
            bridge.egraph.merge(app_node, small_node, u32::MAX);
            bridge.witness(app_node)
        };

        assert_eq!(
            build(false),
            Some(app),
            "SHIPPED arm: the first-inserted member is the witness"
        );
        assert_eq!(
            build(true),
            Some(small_term),
            "lever on: the smallest member is the witness"
        );
    }

    /// The lever is OFF unless deliberately set, and every spelling of "off"
    /// resolves to the shipped arm.
    ///
    /// Pinned on the PURE parser rather than on the real variable: `set_var` is
    /// `unsafe` in Rust 2024 and `unsafe_code` is denied workspace-wide, and an
    /// env-mutating test would be order-dependent inside one process anyway.
    /// `None` is the case that matters -- it is what an A/B's base arm gets.
    #[test]
    fn the_smallest_witness_lever_ships_off() {
        assert!(
            !smallest_witness_from(None),
            "ABSENT must resolve to the SHIPPED arm -- this is the base arm of every A/B"
        );
        for value in ["", "0", "off", "false", "OFF", "  0  ", " FaLsE "] {
            assert!(
                !smallest_witness_from(Some(value)),
                "{value:?} must resolve to the SHIPPED arm"
            );
        }
        for value in ["1", "on", "yes", "banana"] {
            assert!(
                smallest_witness_from(Some(value)),
                "{value:?} must select the arm under test"
            );
        }
    }

    #[test]
    fn skolem_priming_builds_the_application_at_the_arguments_it_claims() {
        let (mut arena, sort, c, skolem, _ordinary, predicate) = skolem_prime_fixture();
        let x_symbol = arena.declare("skp_x", sort).unwrap();
        let x = arena.var(x_symbol);
        let sk_x = arena.apply(skolem, &[x]).unwrap();
        let body = arena.apply(predicate, &[sk_x]).unwrap();
        let universal = arena.forall(x_symbol, body).unwrap();
        // A ground fact naming `c`, so `c` is a source-vocabulary constant the
        // pass can substitute.
        let p_c = arena.apply(predicate, &[c]).unwrap();
        let assertions = vec![p_c, universal];

        // What the pass must produce: `skp_p(!qskf_0(skp_c))`.
        let sk_c = arena.apply(skolem, &[c]).unwrap();
        let wanted = arena.apply(predicate, &[sk_c]).unwrap();

        let run = |arena: &mut TermArena, budget: usize| -> Vec<TermId> {
            let foralls = vec![universal];
            let mut matcher = IncrementalEmatchSession::new_with_nested(arena, &foralls, &[]);
            let mut state = TermInventionState::default();
            let mut seen: HashSet<TermId> = HashSet::new();
            let mut ground: Vec<TermId> = vec![p_c];
            let mut retained: HashMap<TermId, QuantifierGroundDerivation> = HashMap::new();
            let mut generations = TermGenerations::seed_sources(arena, &assertions);
            let _guard = SkolemPrimeGuard::set(budget);
            let (_eligible, admitted) = matcher.prime_skolem_application_instances(
                arena,
                &assertions,
                &mut state,
                &mut seen,
                &mut ground,
                &mut retained,
                &mut generations,
            );
            admitted
        };

        let off = run(&mut arena, 0);
        assert!(
            off.is_empty(),
            "a `0` budget is the SHIPPED arm and must admit nothing, got {off:?}"
        );

        let on = run(&mut arena, SKOLEM_PRIME_MEASURED_ARM);
        assert!(
            on.contains(&wanted),
            "the pass must build `skp_p(!qskf_0(skp_c))` — the Skolem application at \
             a constant already in the assertions — got {on:?}"
        );

        // The instance is a CONSEQUENCE, not a guess: it must pass the same
        // certificate gate a matched instance passes. Without this the pass
        // could admit anything of the right shape.
        let certificate = QuantifierInstanceCertificate {
            assertion: universal,
            bindings: vec![c],
            instance: wanted,
        };
        assert!(
            check_quantifier_ground_derivation(
                &mut arena,
                &assertions,
                &QuantifierGroundDerivation::Instance(certificate),
            ),
            "the primed instance must be checkable against its universal"
        );
    }
}
