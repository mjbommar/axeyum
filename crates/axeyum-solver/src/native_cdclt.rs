//! Driving the **native** CDCL(T) core from a [`TheorySolver`] (plan slice
//! S7b step 2).
//!
//! S7a taught `axeyum_cnf`'s proof-producing core to decide under a theory and
//! to hand back the ADR-1704 two-stream artifact. Nothing reached it: every
//! shipping route builds `crate::cdclt::CdclT`, which is a second CDCL(T)
//! driver with the same watch scheme, the same order heap and the same clause
//! minimizer (S1, S1b ported all three verbatim) and **no proof output at all**.
//! A refutation from it arrives at the front door as `Evidence::Unsat(None)`
//! with no trusted step: the theory reasoning is trusted and uncounted.
//!
//! This module is the bridge. It is deliberately only the *one-shot* half of
//! the protocol:
//!
//! | route | protocol | engine |
//! |---|---|---|
//! | `dl_online`, `lra_theory`, `lia_theory`, `euf_egraph`, `string_theory`, `uflra_online`, `uflia_online` | `CdclT::new` then **one** `solve` | **migrated** |
//! | `qinst_egraph` | incremental, but **root-only**: `backtrack_to_root` → insert → resume | still `CdclT` |
//! | `ufbv_online` | incremental, **mid-search**: `with_inactive_variables`, `add_theory_variable`, `add_permanent_clause` with a full trail, resumed `solve` | still `CdclT` |
//!
//! **This table was wrong when it was written and is corrected here.** It (and
//! the scoping commit `24cb85901`) named `ufbv_online` as the *sole* client of
//! the incremental protocol; `qinst_egraph` was a second one from the same
//! commit and appeared in neither. The two are not one migration: `qinst_egraph`
//! inserts at level zero, which is already `NativeIncrementalCdcl`'s
//! between-solves discipline, while `ufbv_online` inserts with a full trail,
//! which `add_input_clause`'s `debug_assert!(self.trail.is_empty())` forbids.
//! Both are blocked on the same missing feature — a public constructor pairing
//! a `NativeTheory` with a persistent `Cdcl` — and `ufbv_online` additionally
//! on two the core has no counterpart for. ADR-1908 decides the order.
//!
//! # The two literal conventions, negated once here
//!
//! [`TheorySolver`] carries **asserted literals**: an `assert` conflict is the
//! refuted conjunction (`¬⋀lits` is the lemma), and a propagation reason is the
//! antecedents that force the implied literal.
//! [`axeyum_cnf::theory::NativeTheory`] carries **clauses**: every literal is
//! false under the current assignment, and a propagation reason additionally
//! contains the implied literal itself.
//!
//! [`NativeTheoryAdapter`] is the single place that translation happens, and it
//! happens once per literal. Nothing downstream of it sees the asserted form
//! and nothing upstream of it sees the clause form.

use crate::MonotonicInstant as Instant;
use std::cell::RefCell;
use std::sync::{Arc, Mutex, PoisonError};

use axeyum_cnf::theory::{
    ExplanationId as NativeExplanationId, FinalCheckOutcome as NativeFinalCheck, NativeTheory,
    PropagationQueue as NativeQueue, TheoryExplanation as NativeExplanation,
};
use axeyum_cnf::{
    CnfAssignment, CnfClause, CnfFormula, CnfLit, CnfVar, IncrementalSolveOutcome,
    NativeIncrementalCdcl, NativeLayerStatsMirror, SearchProfile, TheoryRefutation,
    TheorySolveOptions, TheorySolveOutcome, solve_with_theory_and_drat_proof_mirrored,
};

use crate::cdclt::Lit;
use crate::theory_interface::{ExplanationId, FinalCheckOutcome, PropagationQueue, TheoryEngineCounters, TheoryExplanation, TheoryLit, TheorySolver};
use crate::layers::TheoryLayerStats;
use crate::live_instruments::{LiveInstruments, LiveSample, Sampled, instrument, publish_live};

thread_local! {
    /// The ADR-1704 artifact of the most recent native CDCL(T) refutation on
    /// this thread, for a caller that reaches the verdict through an API with
    /// nowhere to put it.
    ///
    /// `CheckResult::Unsat` is a unit variant and every route in this crate
    /// returns one, so a refutation's artifact has no channel to the evidence
    /// layer. Rather than widen `CheckResult` (which every backend, every
    /// dispatcher arm and every test would have to move with it), the artifact
    /// is published here and taken there — the same shape
    /// `cdclt_diagnostics::last_theory_layer_stats` already uses for the same
    /// reason.
    ///
    /// **Taken, not read.** [`take_last_theory_refutation`] clears the slot, so
    /// a later `unsat` from a route that produces no artifact cannot pick up
    /// the previous route's, which would attach a trust step to a refutation
    /// that did not produce it.
    static LAST_THEORY_REFUTATION: RefCell<Option<TheoryRefutation>> =
        const { RefCell::new(None) };
}

thread_local! {
    /// How many native CDCL(T) refutations have happened on this thread since
    /// the last [`reset_theory_refutation_channel`].
    ///
    /// **The channel publishes the LAST refutation, so more than one makes it
    /// ambiguous.** A route calls `solve_native` once and returns its verdict,
    /// but `crate::auto` does not: `check_auto` enumerates case-split branches
    /// (`auto.rs:1298`, `auto.rs:1458`) and reports `unsat` only when EVERY
    /// branch was refuted, discarding each branch's `CheckResult::Unsat` on the
    /// way. The artifact left in the slot then refutes the last branch, not the
    /// query, and attaching it to the query's `unsat` would be a fabricated
    /// claim -- the exact shape this repository's evidence discipline exists to
    /// prevent.
    ///
    /// So the counter is not a statistic. It is the guard:
    /// [`take_last_theory_refutation`] hands back an artifact only when exactly
    /// one refutation happened, and declines otherwise. Under-reporting (no
    /// trust step) is safe; over-reporting is not.
    static THEORY_REFUTATIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Removes and returns the artifact of the last native CDCL(T) refutation on
/// this thread, leaving the slot empty.
///
/// Returns `None` -- even with an artifact present -- when more than one
/// refutation has happened since the channel was reset, because the slot then
/// names the last of several sub-solves and not the caller's query. See
/// [`THEORY_REFUTATIONS`].
pub(crate) fn take_last_theory_refutation() -> Option<TheoryRefutation> {
    let artifact = LAST_THEORY_REFUTATION.with(|slot| slot.borrow_mut().take());
    if THEORY_REFUTATIONS.with(std::cell::Cell::get) == 1 {
        artifact
    } else {
        None
    }
}

/// Clears the slot without reading it. A route that is about to solve calls
/// this so a verdict it does not reach cannot inherit an older artifact.
pub(crate) fn clear_last_theory_refutation() {
    LAST_THEORY_REFUTATION.with(|slot| *slot.borrow_mut() = None);
}

/// Clears the slot **and** the refutation counter, so the next
/// [`take_last_theory_refutation`] speaks about this solve alone.
///
/// A route clears only the slot ([`clear_last_theory_refutation`], which
/// `solve_native` calls on entry). A caller that spans a whole DISPATCH -- the
/// evidence layer around `crate::auto::solve` -- resets the counter too, which
/// is what makes "exactly one refutation" mean "exactly one inside this
/// dispatch".
pub(crate) fn reset_theory_refutation_channel() {
    clear_last_theory_refutation();
    THEORY_REFUTATIONS.with(|count| count.set(0));
}

thread_local! {
    /// Whether a native CDCL(T) solve on this thread should record its DRAT
    /// stream, i.e. whether an `unsat` should come with the ADR-1704 artifact.
    ///
    /// **Off by default, and that is a measured decision, not caution.** The
    /// stream is every learned clause of the whole search held in memory; on a
    /// long CDCL(T) search that is gigabytes, and `CdclT` -- which emits no
    /// proof at all -- never paid it. Recording unconditionally took the
    /// solver's own unit sweep from 209 s to over 1,800 s. The dispatcher wants
    /// a verdict and pays nothing; the evidence layer, the only consumer of the
    /// artifact, asks for it through [`with_artifact_recording`].
    static RECORD_ARTIFACTS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// How many DRAT literals a route may hold before the recording is abandoned
/// and the refutation reports no artifact.
///
/// Eight million literals is on the order of 64 MB of `CnfLit` plus the `Vec`
/// per step -- enough for every refutation the committed corpora produce
/// through this route, and small enough that a runaway search gives up
/// recording instead of the machine giving up. It bounds the RECORDING only:
/// the search is unaffected either way, so no verdict depends on it.
const PROOF_LITERAL_BUDGET: usize = 8_000_000;

/// Whether the current call should record a proof.
fn recording_artifacts() -> bool {
    RECORD_ARTIFACTS.with(std::cell::Cell::get)
}

/// Runs `f` with artifact recording on, restoring the previous setting after —
/// including on an unwind, since the guard is dropped either way.
pub(crate) fn with_artifact_recording<R>(f: impl FnOnce() -> R) -> R {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            RECORD_ARTIFACTS.with(|flag| flag.set(self.0));
        }
    }
    let _restore = Restore(RECORD_ARTIFACTS.with(|flag| flag.replace(true)));
    f()
}

/// What a native CDCL(T) solve produced.
#[derive(Debug, Clone)]
pub(crate) enum NativeSolveOutcome {
    /// A Boolean- and theory-consistent total assignment. The theory is left in
    /// that state, exactly as `CdclT::solve` leaves it, so the caller builds its
    /// model from the theory plus [`NativeModel`] for the Boolean leaves.
    Sat(NativeModel),
    /// Unsatisfiable modulo the enumerated theory lemmas.
    ///
    /// The artifact itself is **not** a payload here. It travels through
    /// [`take_last_theory_refutation`], because that is the channel the
    /// evidence layer can reach: a route returns a `CheckResult`, whose `Unsat`
    /// is a unit variant, so a payload on this enum would have to be dropped by
    /// every caller anyway. One channel, not two.
    Unsat,
    /// Undecided: the deadline passed, the theory step budget was exhausted, or
    /// the theory could not substantiate an answer. Never a verdict.
    Unknown,
}

/// The Boolean assignment behind a native `sat`, in the shape the routes'
/// model-assembly code already expects (`CdclT::value`).
#[derive(Debug, Clone)]
pub(crate) struct NativeModel {
    assignment: CnfAssignment,
    /// Variables that occur in no clause and were therefore never decided.
    /// `CdclT::value` reports `None` for these; the native core defaults them
    /// `false` in a total assignment. Reporting `None` keeps the routes'
    /// model-injection behaviour identical rather than adding bindings for
    /// symbols the skeleton never constrained.
    occurring: Vec<bool>,
}

impl NativeModel {
    /// The value of `var`, or `None` when the search never assigned it — the
    /// same contract as `CdclT::value`.
    ///
    /// A variable beyond the initial count was appended for a dynamically
    /// registered atom, and the core marks every one of those branchable, so it
    /// is assigned in any total assignment: the `occurring` filter applies only
    /// to the variables the formula was built with.
    pub(crate) fn value(&self, var: usize) -> Option<bool> {
        if var < self.occurring.len() && !self.occurring[var] {
            return None;
        }
        self.assignment.values().get(var).copied()
    }
}

/// Wraps a [`TheorySolver`] so the native CDCL core can drive it.
///
/// Owns the atom↔variable map the native core does not keep: there, atoms *are*
/// variable indices; here atom `a` is variable `var_for_atom[a]`, seeded as the
/// identity over the first `theory_atom_count` variables (exactly what
/// `CdclT::new` builds) and extended on each registration.
///
/// # Owning or borrowing, decided by the caller
///
/// `T` is the theory **by value**, and `TheorySolver` is implemented for
/// `&mut T`, so a caller picks:
///
/// * the ONE-SHOT route instantiates `NativeTheoryAdapter<&mut Theory>` — it
///   keeps the theory on its own stack and reads it back after the solve to
///   assemble a model;
/// * a WARM route instantiates `NativeTheoryAdapter<Theory>`, because
///   `axeyum_cnf::NativeIncrementalCdcl` owns its theory and a session holding
///   the solver and the theory as sibling fields would be a self-referential
///   struct.
///
/// One adapter, no lifetime parameter, and the warm route reaches the theory
/// through [`NativeTheoryAdapter::inner_mut`].
struct NativeTheoryAdapter<T: TheorySolver> {
    theory: T,
    /// Where this adapter copies `TheorySolver::engine_counters` while the
    /// search runs, so a watchdog on another thread reads real simplex numbers
    /// instead of `na`.
    ///
    /// The native core cannot do this itself: at its own flush point the theory
    /// is mutably borrowed by the search, so the driver-side counters
    /// (`axeyum_cnf::NativeLayerStatsMirror`) are all it can reach. The adapter
    /// is the one place that holds both. `None` on every solve that did not ask
    /// for a mirror, which is all of them but a `--trace` run under a watchdog.
    engine_mirror: Option<Arc<EngineCountersMirror>>,
    /// `push` calls since the last engine-counter mirror; see
    /// [`ENGINE_MIRROR_PUSHES`].
    engine_pushes: usize,
    /// The atom a SAT variable stands for, `None` for a pure Tseitin variable.
    atom_for_var: Vec<Option<usize>>,
    /// The SAT variable an atom stands for.
    var_for_atom: Vec<usize>,
    /// The solver-side queue, kept for its allocation across rounds exactly as
    /// the native core keeps its own.
    queue: PropagationQueue,
}

impl<T: TheorySolver> NativeTheoryAdapter<T> {
    fn new(
        theory: T,
        var_count: usize,
        theory_atom_count: usize,
        engine_mirror: Option<Arc<EngineCountersMirror>>,
    ) -> Self {
        assert!(
            theory_atom_count <= var_count,
            "every theory atom needs a SAT variable"
        );
        let mut atom_for_var = vec![None; var_count];
        for (atom, slot) in atom_for_var.iter_mut().take(theory_atom_count).enumerate() {
            *slot = Some(atom);
        }
        // A theory either keeps a feasibility engine or does not — `TheorySolver`
        // has a default `engine_counters` returning `None`, and an implementor
        // that overrides it returns a struct on every call. Deciding once here
        // means a theory with no engine (`lia_theory`, `euf_egraph`, the string
        // theory) never takes the mirror's lock at all, instead of locking on
        // every complete check to store the same `None`. Measured on a
        // `QF_LIA` pigeonhole through `--trace`: this is the difference between
        // roughly 1% and nothing.
        let engine_mirror = engine_mirror.filter(|_| theory.engine_counters().is_some());
        Self {
            theory,
            engine_mirror,
            engine_pushes: 0,
            atom_for_var,
            var_for_atom: (0..theory_atom_count).collect(),
            queue: PropagationQueue::new(),
        }
    }

    /// The wrapped theory, mutably — the warm route's only way to reach a
    /// theory the solver owns.
    ///
    /// Unused on the one-shot route, which keeps its own `&mut` and never asks.
    #[cfg_attr(
        not(feature = "full"),
        expect(dead_code, reason = "warm-route accessor")
    )]
    fn inner_mut(&mut self) -> &mut T {
        &mut self.theory
    }

    /// The SAT variable `atom` stands for, or `None` when no such atom is
    /// registered. The counterpart of `CdclT::theory_variable`.
    #[cfg_attr(
        not(feature = "full"),
        expect(dead_code, reason = "warm-route accessor")
    )]
    fn theory_variable(&self, atom: usize) -> Option<usize> {
        self.var_for_atom.get(atom).copied()
    }

    /// Records that the driver has appended SAT variable `var` **for a theory
    /// atom it registered itself**, and returns that atom's index.
    ///
    /// This is the DRIVER-side registration channel, and it exists because the
    /// theory-side one cannot serve a warm route that inserts clauses at root:
    /// [`NativeTheory::take_new_atoms`] is polled by the core at a propagation
    /// fixpoint *inside* a solve, so it cannot hand an index back to a caller
    /// that is still building the clause the variable belongs to. It is the
    /// counterpart of `CdclT::add_theory_variable`, split in two because on the
    /// native core the variable itself comes from
    /// `NativeIncrementalCdcl::reserve`.
    ///
    /// The gap below `var` is filled with `None`: those are the non-atom
    /// variables (Tseitin variables, and variables a clause added between
    /// solves introduced) that [`NativeTheory::assert`] must keep skipping.
    ///
    /// # Panics
    ///
    /// If `var` is already claimed by an atom. Variables are appended, never
    /// reused, so a repeat is a driver bug and silently re-pointing the map
    /// would be a wrong-answer defect of exactly the kind ADR-1911 removed.
    #[cfg_attr(
        not(feature = "full"),
        expect(dead_code, reason = "warm-route accessor")
    )]
    fn register_atom_variable(&mut self, var: usize) -> usize {
        if self.atom_for_var.len() <= var {
            self.atom_for_var.resize(var + 1, None);
        }
        assert!(
            self.atom_for_var[var].is_none(),
            "SAT variable {var} is already an atom"
        );
        let atom = self.var_for_atom.len();
        self.atom_for_var[var] = Some(atom);
        self.var_for_atom.push(var);
        atom
    }

    /// Copies the theory's engine counters to the mirror, if one is installed.
    fn mirror_engine_counters(&self) {
        if let Some(mirror) = self.engine_mirror.as_ref() {
            mirror.store(self.theory.engine_counters().as_ref());
        }
    }

    /// A `TheoryLit` as the CNF literal that is TRUE when the atom holds the
    /// value the theory named.
    fn cnf_lit(&self, lit: TheoryLit) -> CnfLit {
        let positive = CnfLit::positive(
            CnfVar::new(self.var_for_atom[lit.atom]).expect("atom variable index in range"),
        );
        if lit.value {
            positive
        } else {
            positive.negated()
        }
    }

    /// The conflict CLAUSE for a refuted conjunction of asserted literals:
    /// `¬⋀core`, so every literal is false under the current assignment. This
    /// is the one negation the two conventions differ by.
    fn conflict_clause(&self, core: &[TheoryLit]) -> Vec<CnfLit> {
        core.iter().map(|&l| self.cnf_lit(l).negated()).collect()
    }

    /// The reason CLAUSE for `antecedents ⊨ implied`: `¬⋀antecedents ∨ implied`.
    /// Unit once every antecedent is asserted, which is the invariant 1-UIP
    /// analysis relies on.
    fn reason_clause(&self, antecedents: &[TheoryLit], implied: CnfLit) -> Vec<CnfLit> {
        let mut clause = self.conflict_clause(antecedents);
        clause.push(implied);
        clause
    }
}

impl<T: TheorySolver> NativeTheory for NativeTheoryAdapter<T> {
    fn assert(&mut self, var: usize, value: bool) -> Result<(), Vec<CnfLit>> {
        // A pure Tseitin variable is not an atom and the theory is never told
        // about it — the same test `CdclT::assign` makes.
        let Some(atom) = self.atom_for_var.get(var).copied().flatten() else {
            return Ok(());
        };
        self.theory
            .assert(atom, value)
            .map_err(|core| self.conflict_clause(&core))
    }

    fn push(&mut self) {
        self.theory.push();
        // One decision per `push`, so this is already far coarser than
        // `assert`; the cadence makes it coarser still. With no mirror
        // installed the whole block is one `Option` test on a field the call
        // just touched.
        if self.engine_mirror.is_some() {
            self.engine_pushes += 1;
            if self.engine_pushes.is_multiple_of(ENGINE_MIRROR_PUSHES) {
                self.mirror_engine_counters();
            }
        }
    }

    fn pop(&mut self) {
        self.theory.pop();
    }

    fn propagate_into(&mut self, queue: &mut NativeQueue) {
        // Taken out so the translation loop can borrow `self` immutably while
        // the theory has already finished writing; the allocation goes back.
        let mut solver_queue = core::mem::take(&mut self.queue);
        solver_queue.clear();
        self.theory.propagate_into(&mut solver_queue);
        for (lit, explanation) in solver_queue.entries() {
            // An atom the driver has no variable for is skipped, not indexed:
            // `CdclT::theory_propagate` does exactly this
            // (`let Some(var) = self.theory_variable(lit.atom) else { continue }`),
            // and a theory that offers one is offering a propagation the driver
            // cannot act on rather than committing a contract violation.
            if lit.atom >= self.var_for_atom.len() {
                continue;
            }
            let implied = self.cnf_lit(*lit);
            match explanation {
                TheoryExplanation::Eager(antecedents) => {
                    queue.push_eager(implied, self.reason_clause(antecedents, implied));
                }
                // The lazy channel survives the translation: nothing is
                // materialised until conflict analysis walks past the literal,
                // and `explain` below is told which literal it is explaining so
                // the asserted form can be turned back into a clause then.
                TheoryExplanation::Lazy(handle) => {
                    queue.push_lazy(implied, NativeExplanationId(handle.0));
                }
            }
        }
        self.queue = solver_queue;
    }

    fn final_check(&mut self) -> NativeFinalCheck {
        // Every complete check, not on a cadence: a search can reach a total
        // assignment rarely, and when it does the engine counters have moved
        // the most.
        self.mirror_engine_counters();
        match self.theory.final_check() {
            FinalCheckOutcome::Sat => NativeFinalCheck::Sat,
            FinalCheckOutcome::Unknown => NativeFinalCheck::Unknown,
            FinalCheckOutcome::Conflict(TheoryExplanation::Eager(core)) => {
                NativeFinalCheck::Conflict(NativeExplanation::Eager(self.conflict_clause(&core)))
            }
            FinalCheckOutcome::Conflict(TheoryExplanation::Lazy(handle)) => {
                NativeFinalCheck::Conflict(NativeExplanation::Lazy(NativeExplanationId(handle.0)))
            }
        }
    }

    fn explain(
        &mut self,
        handle: NativeExplanationId,
        implied: Option<CnfLit>,
    ) -> Option<Vec<CnfLit>> {
        let asserted = self.theory.explain(ExplanationId(handle.0))?;
        Some(match implied {
            // A propagation reason: the implied literal plus one false literal
            // per antecedent.
            Some(lit) => self.reason_clause(&asserted, lit),
            // A conflict core: every literal false, nothing else.
            None => self.conflict_clause(&asserted),
        })
    }

    fn take_new_atoms(&mut self, next_var: usize) -> usize {
        let fresh = self.theory.take_new_atoms();
        // `next_var` is the CORE's current variable count, reported by the core
        // rather than mirrored here, and the core appends `fresh` variables
        // starting there, in order, immediately after this call. The map has to
        // be extended BEFORE the core asserts any of them.
        //
        // This used to be a private `next_var` counter seeded from the
        // construction-time variable count and bumped once per atom. That is
        // exact only while registration is the ONLY thing that moves the core's
        // count — true on the one-shot path, FALSE on a warm one, where
        // `NativeIncrementalCdcl::add_clause` grows the namespace between
        // solves with no callback here. The counter then ran behind and atoms
        // mapped to variables that belong to somebody else's clauses: a wrong
        // answer, not a panic, since the `debug_assert` below is compiled out
        // in release. ADR-1911.
        //
        // The gap is filled with `None` because the variables in it are exactly
        // the non-atom ones (Tseitin variables, or variables a clause added
        // between solves introduced), which `assert` must keep skipping.
        if self.atom_for_var.len() < next_var {
            self.atom_for_var.resize(next_var, None);
        }
        for var in next_var..next_var + fresh {
            debug_assert_eq!(self.atom_for_var.len(), var, "variable indices are dense");
            self.atom_for_var.push(Some(self.var_for_atom.len()));
            self.var_for_atom.push(var);
        }
        fresh
    }

    /// Forwards the core's branch notice to the wrapped theory, translated from
    /// the core's variable index into the theory's atom index (ADR-2122). A
    /// variable with no atom — a Tseitin variable, or one a clause added
    /// between warm solves introduced — is not a theory branch and is dropped
    /// here rather than reported as atom `0`.
    fn note_decision(&mut self, var: usize, value: bool) {
        let Some(atom) = self.atom_for_var.get(var).copied().flatten() else {
            return;
        };
        self.theory.note_decision(atom, value);
    }
}

/// A **warm** native CDCL(T) session: the `CdclT` surface an incremental,
/// root-only route uses, over `axeyum_cnf::NativeIncrementalCdcl`.
///
/// This is Phase B3 of the CDCL consolidation plan (ADR-1908). The one client
/// is `crate::qinst_egraph`'s `OnlineQuantifierClauseSession`, which inserts
/// checked clauses at **level zero** between solves and resumes a retained
/// search — the discipline `NativeIncrementalCdcl` already has, which is why
/// this route moves and the mid-search BV client (B4) does not.
///
/// # Why a type and not a direct instantiation in the route
///
/// Three things differ from `CdclT` and every one of them is a place a route
/// could get a wrong answer, so they live here, beside the one-shot
/// translation, rather than being re-derived at each call site:
///
/// 1. **Atom registration is two steps, not one.** `CdclT::add_theory_variable`
///    appends a variable *and* claims it for the next atom. On the native core
///    the variable comes from `NativeIncrementalCdcl::reserve` and the claim
///    from [`NativeTheoryAdapter::register_atom_variable`], and doing them out
///    of order, or forgetting the second, maps atoms onto clause variables.
///    See ADR-1911 — that failure is a wrong verdict and it is silent.
/// 2. **A variable in no clause is not branchable.** `CdclT::new` marks every
///    initial variable `active`; `axeyum_cnf`'s core marks only variables a
///    literal mentions, so [`Self::value`] reports `None` for the rest — the
///    same `occurring` filter [`NativeModel`] applies on the one-shot path, and
///    the same answer `CdclT::value` gives for a variable it never decided.
/// 3. **The theory epoch closes lazily.** The theory keeps the last solve's
///    assertions so a model can be read; a route that registers atoms (which
///    `EufTheory` allows only at an empty trail) has to close it first, which
///    is [`Self::unwind_to_root`].
pub(crate) struct WarmNativeCdclT<T: TheorySolver> {
    solver: NativeIncrementalCdcl<NativeTheoryAdapter<T>>,
    /// Variables that occur in some clause, so [`Self::value`] can report
    /// `None` for the rest — see point 2 in the type doc.
    occurring: Vec<bool>,
    /// Clauses the session holds: the seed clauses plus every accepted
    /// insertion. `CdclT::clause_count`'s counterpart, since the warm object's
    /// own `added_clause_count` counts insertions only.
    clauses: usize,
    /// The assignment of the most recent `Sat`, for [`Self::value`].
    model: Option<CnfAssignment>,
    deadline: Option<Instant>,
}

impl<T: TheorySolver> WarmNativeCdclT<T> {
    /// Seeds a warm session with `clauses` over `var_count` variables, the
    /// first `theory_atom_count` of which are theory atoms aligned by index —
    /// the same contract as `CdclT::new`.
    ///
    /// The heuristics are `solve_native`'s, not the one-shot SAT path's, for
    /// the reason recorded there: moving a route onto this core must be a swap
    /// of ENGINES and not also a swap of decision heuristics. Proof recording
    /// is **off**: a warm object accumulates every learned clause of every
    /// solve into one sink (ADR-1703 point 1), and this route's refutations are
    /// re-established against `ground` by a separate replay rather than read
    /// out of the session.
    ///
    /// # Panics
    ///
    /// If `theory_atom_count > var_count` — a caller bug, and the same panic
    /// `CdclT::new` makes.
    pub(crate) fn new(
        var_count: usize,
        theory_atom_count: usize,
        clauses: &[Vec<Lit>],
        theory: T,
        deadline: Option<Instant>,
    ) -> Self {
        let adapter = NativeTheoryAdapter::new(theory, var_count, theory_atom_count, None);
        let options = TheorySolveOptions {
            initial_phase: true,
            target_rephase: false,
            collect_layer_stats: false,
            search_profile: configured_search_profile(),
            record_proof: false,
            proof_literal_budget: PROOF_LITERAL_BUDGET,
        };
        let mut solver = NativeIncrementalCdcl::with_theory(adapter, options);
        // Make every seeded variable legal before any clause arrives, so the
        // atom-aligned prefix exists even if some atom occurs in no clause.
        // `reserve` leaves them non-branchable, which is the core's own rule
        // for a variable no literal mentions.
        solver.reserve(var_count);
        let mut occurring = vec![false; var_count];
        for clause in clauses {
            let lits = clause
                .iter()
                .map(|l| {
                    occurring[l.var] = true;
                    cnf_lit_of(l.var, l.positive)
                })
                .collect::<Vec<_>>();
            solver.add_clause(&lits);
        }
        Self {
            solver,
            occurring,
            clauses: clauses.len(),
            model: None,
            deadline,
        }
    }

    /// Returns the session to the between-solves state, closing the theory
    /// epoch. The counterpart of `CdclT::backtrack_to_root`.
    pub(crate) fn unwind_to_root(&mut self) {
        self.solver.unwind_to_root();
    }

    /// Resumes the retained search over everything accumulated so far.
    ///
    /// `Unknown` covers every undecided outcome the warm object can give —
    /// deadline, conflict budget, an unsat under assumptions (there are none),
    /// and a sink failure (recording is off) — because `unknown` is a
    /// first-class result and never an error.
    pub(crate) fn solve(&mut self) -> NativeSolveOutcome {
        // `CdclT::solve_inner` tests its deadline at the TOP of the main loop,
        // so an exhausted budget returns `Unknown` having propagated nothing;
        // `solve_native` restores that eager check for the same reason, and a
        // warm route needs it for the same reason. Without it the first solve
        // of an expired session can return `Sat` on a partial trail and the
        // route reads a model it should never have been handed.
        if self.deadline.is_some_and(|at| Instant::now() >= at) {
            self.model = None;
            return NativeSolveOutcome::Unknown;
        }
        let outcome = self.solver.solve(&[], self.deadline, usize::MAX);
        match outcome {
            IncrementalSolveOutcome::Sat(assignment) => {
                let model = NativeModel {
                    assignment: assignment.clone(),
                    occurring: self.occurring.clone(),
                };
                self.model = Some(assignment);
                NativeSolveOutcome::Sat(model)
            }
            IncrementalSolveOutcome::Unsat => {
                self.model = None;
                NativeSolveOutcome::Unsat
            }
            IncrementalSolveOutcome::UnsatUnderAssumptions(_)
            | IncrementalSolveOutcome::ResourceOut
            | IncrementalSolveOutcome::Interrupted
            | IncrementalSolveOutcome::SinkFailed(_) => {
                self.model = None;
                NativeSolveOutcome::Unknown
            }
        }
    }

    /// Inserts one clause permanently, at root. The counterpart of
    /// `CdclT::add_permanent_clause`.
    pub(crate) fn add_permanent_clause(&mut self, clause: &[Lit]) {
        let lits = clause
            .iter()
            .map(|l| {
                if l.var < self.occurring.len() {
                    self.occurring[l.var] = true;
                }
                cnf_lit_of(l.var, l.positive)
            })
            .collect::<Vec<_>>();
        self.solver.add_clause(&lits);
        self.clauses += 1;
    }

    /// Appends one SAT variable and claims it for the next theory atom,
    /// returning `(variable, atom)` — the counterpart of
    /// `CdclT::add_theory_variable`.
    ///
    /// The variable is appended **non-branchable**, exactly as `CdclT` appends
    /// it dormant; the `add_permanent_clause` that names it is what makes it
    /// decidable, on both engines.
    pub(crate) fn add_theory_variable(&mut self) -> (usize, usize) {
        let variable = self.solver.variable_count();
        self.solver.reserve(variable + 1);
        self.occurring.push(false);
        let atom = self.solver.theory_mut().register_atom_variable(variable);
        (variable, atom)
    }

    /// Appends one SAT variable that is **not** a theory atom, returning it
    /// (ADR-2124).
    ///
    /// The sibling of [`Self::add_theory_variable`] for a literal the session
    /// carries propositionally and hands no theory: an arithmetic comparison, a
    /// datatype tester, an array `select` equality — anything the wrapped
    /// `TheorySolver` has no arm for. The variable is appended
    /// **non-branchable**, exactly as `add_theory_variable` appends its own; the
    /// `add_permanent_clause` that names it is what makes it decidable.
    ///
    /// # Why this is not `add_theory_variable` with a registration skipped
    ///
    /// `NativeTheoryAdapter::register_atom_variable` **asserts** that a variable
    /// is claimed at most once and pushes it onto `var_for_atom`, so an atom
    /// index is allocated whether or not the theory can represent the term. A
    /// caller that claimed one and then failed to give the theory a matching
    /// atom would leave `var_for_atom` one longer than the theory's own atom
    /// list and every later index off by one — a silent misattribution of
    /// asserted literals, which is a wrong-answer defect and not a missing
    /// optimisation. This entry point never touches the map, so the theory's
    /// atom numbering is untouched by construction.
    ///
    /// # Soundness
    ///
    /// A variable no theory constrains is a free propositional variable, so
    /// every clause naming it is **weaker** than the term it abstracts: every
    /// model of the original extends to one of the skeleton by giving the
    /// variable the atom's truth value. `Unsat` therefore transfers back to the
    /// original and `Sat` says nothing about it — the caller must replay.
    pub(crate) fn add_variable(&mut self) -> usize {
        let variable = self.solver.variable_count();
        self.solver.reserve(variable + 1);
        self.occurring.push(false);
        variable
    }

    /// The SAT variable aligned with `atom`, when registered.
    pub(crate) fn theory_variable(&self, atom: usize) -> Option<usize> {
        self.solver.theory().theory_variable(atom)
    }

    /// The value of `variable` in the most recent `Sat`, or `None` when the
    /// search never assigned it — the same contract as `CdclT::value`.
    pub(crate) fn value(&self, variable: usize) -> Option<bool> {
        let model = self.model.as_ref()?;
        if variable < self.occurring.len() && !self.occurring[variable] {
            return None;
        }
        model.values().get(variable).copied()
    }

    /// Variables the session has room for.
    pub(crate) fn variable_count(&self) -> usize {
        self.solver.variable_count()
    }

    /// Clauses the session holds, seed clauses included.
    pub(crate) fn clause_count(&self) -> usize {
        self.clauses
    }

    /// The wrapped theory, mutably.
    pub(crate) fn theory_mut(&mut self) -> &mut T {
        self.solver.theory_mut().inner_mut()
    }

    /// The wrapped theory, for a caller that only needs to READ it — a trace
    /// counter, a test assertion (ADR-2130).
    ///
    /// Goes through the same `inner_mut` as [`Self::theory_mut`] and reborrows
    /// shared, rather than adding a second accessor path down the adapter, so
    /// there is one place the theory is reached from.
    pub(crate) fn theory(&mut self) -> &T {
        self.solver.theory_mut().inner_mut()
    }
}

/// A `(var, positive)` pair as a [`CnfLit`].
///
/// # Panics
///
/// If `var` is out of `CnfVar`'s range, which a caller building clauses over
/// its own variable count cannot reach.
fn cnf_lit_of(var: usize, positive: bool) -> CnfLit {
    let lit = CnfLit::positive(CnfVar::new(var).expect("clause variable index in range"));
    if positive { lit } else { lit.negated() }
}

/// `NativeTheoryAdapter::push` calls between two engine-counter mirrors.
///
/// One `push` is one decision, so this is already a decision cadence; the
/// multiple keeps a decision-heavy search from paying a lock per decision. It
/// bounds how stale a watchdog's simplex numbers can be and nothing else.
const ENGINE_MIRROR_PUSHES: usize = 256;

/// The theory-side counters a *running* search's adapter copies out, for a
/// reader on another thread.
///
/// Separate from `axeyum_cnf::NativeLayerStatsMirror` because the two halves of
/// [`TheoryLayerStats`] come from two places that cannot see each other while
/// the search runs: the driver owns the stage timings and search counters, the
/// `TheorySolver` owns `simplex_pivots` and friends, and at the driver's flush
/// point the theory is mutably borrowed. [`live_theory_layer_stats`] is where
/// the halves are put back together.
#[derive(Debug, Default)]
pub struct EngineCountersMirror {
    /// The most recent counters, or `None` before the first store and for a
    /// theory that keeps no feasibility engine.
    slot: Mutex<Option<TheoryEngineCounters>>,
}

impl EngineCountersMirror {
    /// Stores `counters`, overwriting the previous store. A poisoned lock is
    /// recovered rather than propagated: telemetry must not turn one panic into
    /// two.
    // ADR-2122 took `TheoryEngineCounters` past clippy's 256-byte by-value
    // limit (264 B with the six implied-bound counters). Borrowed rather than
    // allowed: the struct is `Copy`, so the caller keeps its value either way,
    // and a `#[allow]` here would silently cover the NEXT counter too.
    fn store(&self, counters: Option<&TheoryEngineCounters>) {
        let mut slot = self.slot.lock().unwrap_or_else(PoisonError::into_inner);
        *slot = counters.copied();
    }

    /// The most recent counters, readable from any thread at any time.
    #[must_use]
    pub fn sample(&self) -> Option<TheoryEngineCounters> {
        *self.slot.lock().unwrap_or_else(PoisonError::into_inner)
    }
}

/// The best theory-layer reading `board` holds: the completed snapshot when the
/// last CDCL(T) search on the worker returned, otherwise a partial reading
/// mirrored out of the search that is still running.
///
/// # Why this is a function and not two `board.sample` calls
///
/// A query runs many searches. The board therefore carries both a `Complete`
/// snapshot of whichever search last returned and a live handle onto whichever
/// one is running now, and which of the two answers the question "what is this
/// query doing" depends on their order: a mirror installed AFTER the last
/// completed snapshot means a search is in flight, and its partial counters are
/// the ones a reader wants, stale though they are. Reversing that would report
/// a finished search's numbers for a file that is currently stuck somewhere
/// else — the kind of stable, wrong number that is worse than no number.
///
/// The returned [`LiveSample::sampled`] says which case it is, and a consumer
/// must print that: an `InFlight` reading is a lower bound on every counter it
/// carries and is never a rate's denominator.
#[must_use]
pub fn live_theory_layer_stats(board: &LiveInstruments) -> Option<LiveSample<TheoryLayerStats>> {
    let completed = board.sample::<TheoryLayerStats>(instrument::THEORY_LAYER);
    let mirror = board.sample::<Arc<NativeLayerStatsMirror>>(instrument::THEORY_LAYER_MIRROR);
    let in_flight = mirror.and_then(|handle| {
        let (native, _flushes) = handle.value.sample()?;
        let engine = board
            .sample::<Arc<EngineCountersMirror>>(instrument::THEORY_ENGINE_MIRROR)
            .and_then(|m| m.value.sample());
        Some(LiveSample {
            value: theory_layer_stats(&native, engine.as_ref()),
            // Always partial: the mirror is written on an iteration cadence
            // from inside the search loop, never at a verdict.
            sampled: Sampled::InFlight,
            sequence: handle.sequence,
        })
    });
    match (completed, in_flight) {
        (Some(done), Some(live)) if live.sequence > done.sequence => Some(live),
        (Some(done), _) => Some(done),
        (None, live) => live,
    }
}

/// Runs the native CDCL(T) core over `clauses` with `theory` attached — the
/// one-shot counterpart of `CdclT::new(..).solve(&mut theory)`.
///
/// `theory_atom_count` has the same meaning as `CdclT::new`'s: atoms `0 ..
/// theory_atom_count` are the first that many SAT variables, and every other
/// variable is a Tseitin variable the theory is never told about.
///
/// The conflict budget is unbounded on purpose. `CdclT` has none either; both
/// are bounded by the deadline and by the native core's `THEORY_STEP_BUDGET`,
/// and introducing a conflict cap here would turn searches `CdclT` decides into
/// `Unknown` for a reason unrelated to the engine swap.
pub(crate) fn solve_native<T: TheorySolver>(
    var_count: usize,
    theory_atom_count: usize,
    clauses: &[Vec<Lit>],
    deadline: Option<Instant>,
    theory: &mut T,
) -> NativeSolveOutcome {
    solve_native_counted(var_count, theory_atom_count, clauses, deadline, theory).0
}

/// [`solve_native`] plus the theory-propagation count — the one driver
/// statistic a route hands back to its own callers rather than only printing
/// under `--trace`.
///
/// `uflra_online` / `uflia_online` publish it through the public
/// `check_qf_uf{lra,lia}_boolean_prop_metrics`, which is why it is a return
/// value here and not just a `TheoryLayerStats` field: those routes are called
/// on a DEFAULT run with no collection enabled, and
/// `CdclT::theory_propagations` — the accessor they migrated off — counts
/// unconditionally. The native core therefore counts this one field
/// unconditionally too (see `NativeLayerStats::theory_propagations` and
/// ADR-1908); every other counter in that struct still reports zero unless
/// collection is on, and a caller that wants those still asks for `--trace`.
///
/// The count is returned on **every** outcome, `Unknown` included, because
/// `CdclT`'s callers read it before matching on the verdict
/// (`*count = solver.theory_propagations()` runs first): a search that timed
/// out still propagated whatever it propagated.
pub(crate) fn solve_native_counted<T: TheorySolver>(
    var_count: usize,
    theory_atom_count: usize,
    clauses: &[Vec<Lit>],
    deadline: Option<Instant>,
    theory: &mut T,
) -> (NativeSolveOutcome, usize) {
    // `CdclT::solve_inner` tests its deadline at the TOP of the main loop, so an
    // already-exhausted budget returns `Outcome::Unknown` having propagated
    // nothing. The native core checks less eagerly, and the difference is
    // observable: measured on `x > 0 & x < 1` with a zero timeout, the core
    // propagated both units, ran a `final_check` the theory had no budget to
    // answer, and returned `Sat`, which `lia_theory` then turned into
    // `Unknown(Incomplete, "model did not replay")` instead of
    // `Unknown(Timeout)` -- a different Unknown KIND, which
    // `dpll_lia::check_with_arith_dpll` branches on. Restoring the eager check
    // here keeps the engine swap a swap: the whole point is that no verdict and
    // no give-up reason moves.
    if deadline.is_some_and(|at| Instant::now() >= at) {
        // Nothing ran, so nothing propagated: `0` here is a measured zero.
        return (NativeSolveOutcome::Unknown, 0);
    }
    let mut formula = CnfFormula::new(var_count);
    let mut occurring = vec![false; var_count];
    for clause in clauses {
        let lits = clause
            .iter()
            .map(|l| {
                occurring[l.var] = true;
                let positive =
                    CnfLit::positive(CnfVar::new(l.var).expect("clause variable index in range"));
                if l.positive {
                    positive
                } else {
                    positive.negated()
                }
            })
            .collect::<Vec<_>>();
        // The only rejection is an out-of-range variable, which the map above
        // has already made impossible.
        formula
            .add_clause(CnfClause::new(lits))
            .expect("clause literals are in range");
    }
    // Collection is read once here and governs both the returned stats and the
    // mirrors: a mirror without collection would publish measured zeros, which
    // is worse than publishing nothing.
    let collect_layer_stats = crate::cdclt::layer_stats_enabled();
    // Only worth building when something can read them. `installed()` is a
    // thread-local `bool`: on a default run this is false and the two `Arc`s,
    // the two `Mutex`es and every store below do not exist.
    let mirroring = collect_layer_stats && crate::live_instruments::installed();
    let layer_mirror = mirroring.then(|| Arc::new(NativeLayerStatsMirror::new()));
    let engine_mirror = mirroring.then(|| Arc::new(EngineCountersMirror::default()));
    if let (Some(layers), Some(engine)) = (layer_mirror.as_ref(), engine_mirror.as_ref()) {
        // Published as HANDLES, not snapshots: the search writes through them
        // for as long as it runs, so a reader always sees the latest flush
        // without the search having to publish again. The sequence numbers are
        // what `live_theory_layer_stats` orders against the completed snapshot
        // `publish_theory_layer_stats` leaves behind when this call returns.
        publish_live(
            instrument::THEORY_ENGINE_MIRROR,
            Arc::clone(engine),
            Sampled::InFlight,
        );
        publish_live(
            instrument::THEORY_LAYER_MIRROR,
            Arc::clone(layers),
            Sampled::InFlight,
        );
    }
    let mut adapter = NativeTheoryAdapter::new(theory, var_count, theory_atom_count, engine_mirror);
    clear_last_theory_refutation();
    // `CdclT`'s heuristics, not the one-shot SAT path's, so moving a route onto
    // this core is a swap of ENGINES and not also a swap of decision
    // heuristics: `CdclT` decides `true` first and does no target rephasing.
    // A model-based consumer can lose a verdict on a different-but-correct
    // model, and one did (see `TheorySolveOptions`).
    // `--trace` is a second consumer behind the same guard `CdclT` reads, and it
    // has to be honoured HERE rather than at construction because on this core
    // collection is a `TheorySolveOptions` field. A route moved onto this engine
    // otherwise stops answering `--trace` silently -- which is what
    // `lra_theory::tests::theory_layer_stats_are_populated_on_a_theory_conflict`
    // caught the moment `lra_theory` moved. Off unless asked: the timing hooks
    // are per-call clock reads.
    let options = TheorySolveOptions {
        initial_phase: true,
        target_rephase: false,
        collect_layer_stats,
        // EXPERIMENT ARM, `Shipped` unless asked. `Cdcl::set_policies` had two
        // callers -- the one-shot SAT entry and a unit test -- so every CDCL(T)
        // search ran pinned phases and Luby restarts, and
        // `RestartPolicy::mode_switching` / `PhasePolicy::scheduled` had zero
        // production callers despite being implemented and tested. Roadmap 1.6
        // asks for the mode schedule and says the default flips only when a
        // measurement says it should; this makes the measurement possible at
        // all, which it previously was not from any theory route.
        search_profile: configured_search_profile(),
        record_proof: recording_artifacts(),
        proof_literal_budget: PROOF_LITERAL_BUDGET,
    };
    let (outcome, native_stats) = solve_with_theory_and_drat_proof_mirrored(
        &formula,
        &mut adapter,
        deadline,
        usize::MAX,
        options,
        layer_mirror,
    );
    if collect_layer_stats {
        // The engine counters come from the THEORY, exactly as
        // `CdclT::theory_layer_stats` takes them, so an LRA route keeps
        // reporting simplex pivots through this engine too.
        crate::cdclt::publish_theory_layer_stats(&theory_layer_stats(
            &native_stats,
            adapter.theory.engine_counters().as_ref(),
        ));
    }
    // Read before the match so every arm reports the same number, exactly as
    // `CdclT`'s callers do. `usize` at this boundary because that is what
    // `CdclT::theory_propagations` returns and what the routes' `&mut usize`
    // out-parameters expect.
    let theory_propagations =
        usize::try_from(native_stats.theory_propagations).unwrap_or(usize::MAX);
    let verdict = match outcome {
        TheorySolveOutcome::Sat(assignment) => NativeSolveOutcome::Sat(NativeModel {
            assignment,
            occurring,
        }),
        TheorySolveOutcome::Unsat(refutation) => {
            // Counted whether or not an artifact was recorded: the guard is
            // about how many refutations HAPPENED, and a recording-off solve
            // that refuted a case-split branch makes the next one ambiguous
            // just the same.
            THEORY_REFUTATIONS.with(|count| count.set(count.get().saturating_add(1)));
            LAST_THEORY_REFUTATION.with(|slot| *slot.borrow_mut() = refutation);
            NativeSolveOutcome::Unsat
        }
        TheorySolveOutcome::ResourceOut | TheorySolveOutcome::Interrupted => {
            NativeSolveOutcome::Unknown
        }
    };
    (verdict, theory_propagations)
}

/// The CDCL(T) search profile for this process, from `AXEYUM_SEARCH_PROFILE`.
///
/// `Shipped` (the default, and any unrecognised value) is exactly what the
/// constructor already installs, so an unset variable is behaviour-identical to
/// before this knob existed. Read per call rather than cached: the reads are
/// one `var_os` against a search that runs for seconds.
fn configured_search_profile() -> SearchProfile {
    match std::env::var("AXEYUM_SEARCH_PROFILE").as_deref() {
        Ok("mode-switching") => SearchProfile::ModeSwitching,
        Ok("scheduled-phase") => SearchProfile::ScheduledPhase,
        Ok("mode-switching+scheduled-phase") => SearchProfile::ModeSwitchingScheduledPhase,
        _ => SearchProfile::Shipped,
    }
}

/// Lifts the native core's [`axeyum_cnf::NativeLayerStats`] into the
/// [`TheoryLayerStats`] `--trace` already prints, so one channel means the same
/// thing whichever engine ran.
///
/// The fifteen driver-side fields are a field-for-field port (S7b landed them at
/// the same increment sites in the native core); the engine-side fields come
/// from the theory's own `engine_counters`, which is where `CdclT` gets them
/// too. `None` there means "this theory keeps no feasibility engine", never
/// "zero".
fn theory_layer_stats(
    native: &axeyum_cnf::NativeLayerStats,
    engine: Option<&crate::theory_interface::TheoryEngineCounters>,
) -> crate::layers::TheoryLayerStats {
    crate::layers::TheoryLayerStats {
        boolean_propagate: native.boolean_propagate,
        theory_assert: native.theory_assert,
        theory_propagate: native.theory_propagate,
        theory_push_pop: native.theory_push_pop,
        conflict_analysis: native.conflict_analysis,
        theory_final_check: native.theory_final_check,
        theory_explain: native.theory_explain,
        final_checks: native.final_checks,
        theory_conflicts: native.theory_conflicts,
        theory_propagations: native.theory_propagations,
        decisions: native.decisions,
        learned_clauses: native.learned_clauses,
        learned_literals: native.learned_literals,
        learned_literals_before_minimization: native.learned_literals_before_minimization,
        restarts: native.restarts,
        simplex_pivots: engine.map(|e| e.simplex_pivots),
        simplex_checks: engine.map(|e| e.simplex_checks),
        simplex_cold_restarts: engine.map(|e| e.simplex_cold_restarts),
        bound_retractions: engine.map(|e| e.bound_retractions),
        bound_assertions: engine.map(|e| e.bound_assertions),
        theory_propagations_offered: engine.map(|e| e.propagations),
        simplex_rows: engine.map(|e| e.simplex_rows),
        simplex_columns: engine.map(|e| e.simplex_columns),
        // The seven counters below were previously left at `Default` here with a
        // comment saying this constructor "does not measure" them. That was
        // wrong in a way that mattered: they are not driver-side fields at all —
        // every one of them is already carried in the `engine` argument above,
        // filled by `LraTheory::engine_counters`. The constructor was dropping
        // values it held in hand.
        //
        // Why it was expensive: `lra_theory.rs` switched the shipped QF_LRA
        // route from `CdclT` to this native core (ea85c9813, 2026-09-07), so
        // from that commit onward `--trace` printed `final_check_core_widenings=n/a`
        // on *every* QF_LRA file. `n/a` is honest — it says "not measured", not
        // "zero" — but the counter is the pre-registered decision input for
        // whether the Farkas decline paths (`simplex.rs:801-805`, `:823-827`)
        // are the cheap large win, and an absent number reads as a settled one
        // to anybody who measured it on the old route.
        assert_partial_conflicts: engine.map(|e| e.assert_partial_conflicts),
        final_check_conflicts: engine.map(|e| e.final_check_conflicts),
        final_check_core_literals: engine.map(|e| e.final_check_core_literals),
        final_check_core_widenings: engine.map(|e| e.final_check_core_widenings),
        final_check_live_rows: engine.map(|e| e.final_check_live_rows),
        bound_scan_calls: engine.map(|e| e.bound_scan_calls),
        bound_scan_atoms: engine.map(|e| e.bound_scan_atoms),
        implied_bound_passes: engine.map(|e| e.implied_bound_passes),
        implied_bound_rows_scanned: engine.map(|e| e.implied_bound_rows_scanned),
        implied_bounds_derived: engine.map(|e| e.implied_bounds_derived),
        implied_bound_propagations: engine.map(|e| e.implied_bound_propagations),
        decisions_on_tracked_atoms: engine.map(|e| e.decisions_on_tracked_atoms),
        decisions_on_implied_atoms: engine.map(|e| e.decisions_on_implied_atoms),
        pivot_cells_written: engine.map(|e| e.pivot_cells_written),
        pivot_rows_combined: engine.map(|e| e.pivot_rows_combined),
        entering_scan_cells: engine.map(|e| e.entering_scan_cells),
        leaving_scan_rows: engine.map(|e| e.leaving_scan_rows),
        fill_nnz_sum: engine.map(|e| e.fill_nnz_sum),
        fill_samples: engine.map(|e| e.fill_samples),
        bland_fallbacks: engine.map(|e| e.bland_fallbacks),
        farkas_certificates: engine.map(|e| e.farkas_certificates),
        farkas_declined_basic_not_slack: engine.map(|e| e.farkas_declined_basic_not_slack),
        farkas_declined_nonbasic_problem_var: engine
            .map(|e| e.farkas_declined_nonbasic_problem_var),
        farkas_declined_self_check: engine.map(|e| e.farkas_declined_self_check),
        diseq_splits: engine.map(|e| e.diseq_splits),
        diseq_split_conflicts: engine.map(|e| e.diseq_split_conflicts),
        fill_cap_declines: engine.map(|e| e.fill_cap_declines),
    }
}

#[cfg(test)]
mod tests;
