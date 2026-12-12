//! EUF reasoning on the congruence-closure e-graph (Track 1, P1.5 / T1.5.5, first
//! slice).
//!
//! [`prove_unsat_by_congruence`] is the e-graph's first consumer in the solver: a
//! **sound** unsatisfiability prover for the conjunctive equality fragment. It
//! abstracts the assertions as uninterpreted equality logic — every term is an
//! e-node, every interpreted operator is treated as an uninterpreted function
//! (congruence still holds), and distinct literal constants are kept apart — then
//! asserts the top-level equalities into the [`EGraph`] and checks whether any
//! asserted disequality (or constant distinctness) is violated by congruence.
//!
//! Because the uninterpreted abstraction knows *less* than the real theory, a
//! contradiction it finds is a real contradiction: **proving UNSAT this way is
//! sound** (`x = f(a) ∧ a = b ∧ f(b) ≠ x` is UNSAT by congruence regardless of the
//! base sort). It is intentionally *incomplete* — consistency of the abstraction
//! says nothing, so the prover only ever returns a proof of UNSAT or "don't know",
//! and SAT is left to the bit-blaster. Every conflict it reports is re-validated by
//! the independent [`check_congruence`] checker before being returned, keeping it
//! inside the "trusted small checking" identity.
//!
//! This is the congruence core that the full lazy CDCL(T) loop (boolean search +
//! theory propagation, the rest of P1.5) and theory combination (P1.6) build on.

use crate::MonotonicInstant as Instant;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::time::Duration;

use axeyum_egraph::{EGraph, ENodeId, check_congruence};
use axeyum_ir::{
    Assignment, FuncId, FuncValue, Op, Sort, SymbolId, TermArena, TermId, TermNode, Value, eval,
    well_founded_default,
};
use axeyum_rewrite::replace_subterms;

use crate::backend::{CheckResult, SolverBackend, SolverConfig};
use crate::cdclt::Lit as CdcltLit;
use crate::model::Model;
use crate::native_cdclt::NativeSolveOutcome;
use crate::sat_bv_backend::SatBvBackend;

/// A congruence conflict proving the assertions UNSAT: the subset of original
/// assertions that, under congruence, are contradictory.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EufConflict {
    /// Original assertion ids whose conjunction is UNSAT by congruence.
    pub core: Vec<TermId>,
}

/// A theory literal in an online CDCL(T) search: a registered atom index and the
/// polarity it is currently asserted with. The negation of a conflict's literal
/// conjunction is a theory lemma the SAT layer can learn.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TheoryLit {
    /// Index into the atoms the theory was constructed with.
    pub atom: usize,
    /// Whether the atom is asserted true or false.
    pub value: bool,
}

/// The online theory-solver interface a CDCL(T) loop drives (Track 1, P1.5): the
/// SAT search asserts theory atoms as its trail grows ([`Self::assert`]) and
/// backtracks in lockstep ([`Self::push`]/[`Self::pop`]); the theory answers with a
/// conflict — the asserted literals whose conjunction it refutes — or `Ok(())`.
///
/// This is the *online* counterpart to the offline [`prove_unsat_lazy`]
/// enumeration: instead of rebuilding the e-graph for each complete Boolean model,
/// the theory keeps one backtrackable [`EGraph`] in sync with the search.
pub trait TheorySolver {
    /// Asserts `atom` at `value`. Returns the conflicting literal set if the
    /// resulting theory state is inconsistent (so `¬⋀lits` is a valid lemma);
    /// otherwise `Ok(())`. Assertions accumulate until the next [`Self::pop`].
    ///
    /// Under [ADR-1701](../../../docs/research/09-decisions/adr-1701-the-theory-interface-gains-final-check-a-driver-owned-queue-lazy-explanation-and-dynamic-atoms.md)
    /// this is the **cheap partial check**: a theory that has an expensive
    /// complete decision procedure should do bookkeeping plus whatever is cheap
    /// here, and put the complete decision in [`Self::final_check`].
    ///
    /// # Errors
    ///
    /// Returns the conflicting literals when the assertion makes the theory state
    /// inconsistent.
    fn assert(&mut self, atom: usize, value: bool) -> Result<(), Vec<TheoryLit>>;
    /// Saves a backtrack point aligned with a SAT decision level.
    fn push(&mut self);
    /// Undoes every assertion back to the most recent [`Self::push`].
    fn pop(&mut self);
    /// Sound theory propagation: the literals the theory entails under the current
    /// assertions, each with the asserted literals that force it (its explanation).
    /// A CDCL(T) loop can assign these without a decision. Only genuinely-entailed
    /// literals are emitted — an under-approximation that never fabricates one.
    fn propagate(&self) -> Vec<TheoryProp>;

    /// The **complete** check, run once the Boolean search has a *total*
    /// assignment of the active variables (ADR-1701). A theory whose
    /// [`Self::assert`] already decides everything needs no second opinion and
    /// keeps the default, [`FinalCheckOutcome::Sat`] — which is why widening the
    /// trait leaves every existing implementor byte-identical.
    ///
    /// The three answers are the three a complete check can honestly give:
    /// `Sat` (the assignment is theory-consistent), `Conflict` (a valid theory
    /// lemma `¬⋀core`), and [`FinalCheckOutcome::Unknown`] — a budget or an
    /// arithmetic overflow inside the check, on which the driver degrades the
    /// whole search to `Unknown`. `Unknown` is never a verdict.
    fn final_check(&mut self) -> FinalCheckOutcome {
        FinalCheckOutcome::Sat
    }

    /// Sound theory propagation into a **driver-owned** queue (ADR-1701).
    ///
    /// The default drains [`Self::propagate`] into `queue`, so an implementor
    /// that has not opted in propagates exactly what it propagated before, in
    /// the same order. An implementor that overrides this avoids the per-call
    /// `Vec` allocation and may attach a deferred explanation
    /// ([`PropagationQueue::push_lazy`]) instead of materialising every reason.
    ///
    /// The queue arrives empty; the driver clears and reuses it.
    fn propagate_into(&mut self, queue: &mut PropagationQueue) {
        for prop in self.propagate() {
            queue.push_eager(prop.lit, prop.reason);
        }
    }

    /// Resolves a deferred explanation handle this theory emitted (ADR-1701),
    /// returning the asserted literals whose conjunction justifies it.
    ///
    /// The default returns `None`, which is correct for every theory that never
    /// emits a handle. A `None` for a handle the theory *did* emit is a theory
    /// bug, and the driver treats it as one: it abandons the search and returns
    /// `Unknown`. It never treats a missing explanation as an empty clause,
    /// which would be a wrong `unsat`.
    ///
    /// **Contract.** A handle must stay resolvable for as long as the literal it
    /// explains is assigned. The driver drops every outstanding handle in the
    /// same step it pops the theory, so a handle never outlives the theory state
    /// that justifies it.
    fn explain(&mut self, handle: ExplanationId) -> Option<Vec<TheoryLit>> {
        let _ = handle;
        None
    }

    /// The number of theory atoms this theory has registered since the previous
    /// call (ADR-1701). The driver appends and activates exactly that many SAT
    /// variables, keeping the atom↔variable maps aligned without a side table
    /// owned by each adapter.
    ///
    /// Newly registered atoms must occupy the next consecutive atom indices, so
    /// a count is the whole registration signal. The default is `0`.
    fn take_new_atoms(&mut self) -> usize {
        0
    }

    /// The theory's own engine counters, when it keeps any (S4).
    ///
    /// **Diagnostic only — nothing in the search branches on these.** They exist
    /// because "does the feasibility engine warm-start between final checks?"
    /// and "does this theory propagate anything at all?" are questions a source
    /// reading answers badly and a counter answers exactly; the S4 warm-start
    /// and implied-bound work is scored on them. The default is `None`, so a
    /// theory that keeps no engine reports nothing rather than zero.
    fn engine_counters(&self) -> Option<TheoryEngineCounters> {
        None
    }

    /// The driver is about to BRANCH on `atom` at `value` (ADR-2122).
    ///
    /// Diagnostic only; the default is a no-op, so a theory that does not
    /// override this is byte-identical. The driver is the only party that can
    /// tell a decision from a unit propagation — a theory sees `assert` for
    /// both — so "how many decisions were on atoms the theory already implied"
    /// is a number only the driver can hand it. That ratio is the ceiling on
    /// what theory propagation can buy, which is why it is measured before a
    /// propagator is built rather than after.
    fn note_decision(&mut self, atom: usize, value: bool) {
        let _ = (atom, value);
    }
}

/// A theory reached through a mutable borrow is the same theory.
///
/// This is what lets one adapter type serve both protocols. The one-shot route
/// builds its theory on the stack and hands the adapter a `&mut` to it, because
/// it reads the theory back after the solve to assemble a model; a **warm**
/// route cannot, because `axeyum_cnf::NativeIncrementalCdcl` OWNS its theory and
/// a session holding both the solver and the theory as sibling fields would be
/// a self-referential struct. With this impl the warm route instantiates the
/// adapter over an owned `T` and the one-shot route over `&mut T`, with one
/// adapter and no lifetime parameter.
///
/// It mirrors `axeyum_cnf::theory::NativeTheory for &mut T` exactly, for the
/// same reason and at the same place in the stack.
impl<T: TheorySolver + ?Sized> TheorySolver for &mut T {
    fn assert(&mut self, atom: usize, value: bool) -> Result<(), Vec<TheoryLit>> {
        (**self).assert(atom, value)
    }

    fn push(&mut self) {
        (**self).push();
    }

    fn pop(&mut self) {
        (**self).pop();
    }

    fn propagate(&self) -> Vec<TheoryProp> {
        (**self).propagate()
    }

    fn final_check(&mut self) -> FinalCheckOutcome {
        (**self).final_check()
    }

    fn propagate_into(&mut self, queue: &mut PropagationQueue) {
        (**self).propagate_into(queue);
    }

    fn explain(&mut self, handle: ExplanationId) -> Option<Vec<TheoryLit>> {
        (**self).explain(handle)
    }

    fn take_new_atoms(&mut self) -> usize {
        (**self).take_new_atoms()
    }

    fn engine_counters(&self) -> Option<TheoryEngineCounters> {
        (**self).engine_counters()
    }

    fn note_decision(&mut self, atom: usize, value: bool) {
        (**self).note_decision(atom, value);
    }
}

/// Diagnostic counters a theory with a feasibility engine can expose to the
/// driver (S4). Every field is a monotone lifetime total, so a per-call figure
/// is a difference, and `0` means "this happened zero times" — never "not
/// measured", which is what the `Option` around the whole struct says.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct TheoryEngineCounters {
    /// Simplex pivots performed across the theory's whole life.
    pub simplex_pivots: u64,
    /// Completed feasibility checks (`simplex::Incremental::check` calls).
    pub simplex_checks: u64,
    /// Checks that discarded the basis and restarted from the pristine one —
    /// the direct measurement of how often the engine was *not* warm.
    pub simplex_cold_restarts: u64,
    /// Rows the bound-stack reconciliation retracted, summed over every check.
    /// With a persistent basis this is far below `simplex_checks × rows`.
    pub bound_retractions: u64,
    /// Rows the bound-stack reconciliation (re-)asserted, summed over every
    /// check.
    pub bound_assertions: u64,
    /// Literals the theory offered to the driver's propagation queue.
    pub propagations: u64,
    /// Rows of the theory's dense tableau. With `simplex_columns` this prices
    /// one pivot: `O(rows × columns)` exact-rational operations.
    pub simplex_rows: u64,
    /// Columns of the theory's dense tableau (problem variables + rows).
    pub simplex_columns: u64,
    /// Conflicts the theory found in its **cheap partial check** at `assert`
    /// time, before the complete decision (ADR-1701). Under the deferred split
    /// this is the only thing that prunes the Boolean search between two total
    /// assignments other than Boolean propagation, so a near-zero value is a
    /// direct explanation of a high `final_check` call count rather than an
    /// inference about one.
    pub assert_partial_conflicts: u64,
    /// Complete checks (`final_check`) that answered `Conflict`. With the
    /// driver's `final_checks` this splits "the search reached a total
    /// assignment and the theory accepted it" from "…and refuted it".
    pub final_check_conflicts: u64,
    /// Literals summed over those cores. `final_check_core_literals /
    /// final_check_conflicts` is the mean refutation width — the figure that
    /// says whether a learned theory lemma excludes a large region or close to
    /// one assignment.
    pub final_check_core_literals: u64,
    /// Complete-check refutations whose Farkas multipliers named **no** row, so
    /// the core widened to the entire currently-asserted set (sound, maximally
    /// coarse). A nonzero value is a weak-lemma source that costs nothing to
    /// find and would otherwise be invisible inside the mean above.
    pub final_check_core_widenings: u64,
    /// Live constraint rows summed over every complete check — the denominator
    /// the mean core width is a fraction of.
    pub final_check_live_rows: u64,
    /// Propagation calls the theory served, and the atoms those calls examined,
    /// summed over its life. Clock-free, so the cost of a scan is readable as a
    /// count rather than inferred from a wall time a busy host moves.
    pub bound_scan_calls: u64,
    /// Atoms those calls examined; see `bound_scan_calls`.
    pub bound_scan_atoms: u64,
    /// Passes the ADR-2122 implied-bound propagator ran: the touched filter
    /// (`ImpliedBounds::epoch`) let this many through, one per change of the
    /// asserted set. `0` with the lever off is the honest reading — the
    /// propagator exists and did nothing.
    pub implied_bound_passes: u64,
    /// Constraint coefficients the row analysis examined across every pass —
    /// the clock-free price of the mechanism, so its cost is a count and not a
    /// wall time a contended host moves.
    pub implied_bound_rows_scanned: u64,
    /// Column bounds installed across every pass, seeds included.
    pub implied_bounds_derived: u64,
    /// Literals the implied-bound propagator OFFERED the driver. Against
    /// `theory_propagations` this says how much of the theory's propagation is
    /// ADR-2122's rather than the older form-level scan's.
    pub implied_bound_propagations: u64,
    /// Search DECISIONS on atoms this theory tracks, as reported by the driver
    /// through `note_decision` — the denominator
    /// `decisions_on_implied_atoms` is a share of.
    pub decisions_on_tracked_atoms: u64,
    /// Of those, decisions on an atom the column bounds already entailed:
    /// ADR-2122's ceiling on what implied-bound propagation can remove. An
    /// UNDER-count by construction (see `LraTheory::note_decision`), so it is a
    /// floor on the prize and never a ceiling on it.
    pub decisions_on_implied_atoms: u64,
    /// Cells the simplex pivot actually wrote, summed over its life
    /// (`simplex::TableauCounters::pivot_cells_written`).
    ///
    /// This is the counter that prices a sparse tableau. `pivot_cells_written /
    /// simplex_pivots` is the *measured* cost of one pivot in exact-rational
    /// multiply-adds; `simplex_rows × simplex_columns` is the dense worst case.
    /// The ratio between them is how much sparsity the pivot already exploits,
    /// and therefore how much a representation change could still win — a
    /// number, where before there was an `O(rows × columns)` in a comment.
    pub pivot_cells_written: u64,
    /// Rows the pivot combined, summed over its life. With
    /// `pivot_cells_written` this splits "a pivot touches many rows" from "a
    /// pivot touches long rows", which want different fixes.
    pub pivot_rows_combined: u64,
    /// Columns the entering-variable scan examined, summed over its life. Bland
    /// stops at the first usable candidate and the fill-in rule does not, so
    /// this is the price the better rule pays, in the same units as the pivot.
    pub entering_scan_cells: u64,
    /// Rows the leaving-variable scan examined, summed over its life. Ours
    /// rescans from row 0 every iteration; this is exactly what a violated-basic
    /// priority heap would remove, measured rather than estimated.
    pub leaving_scan_rows: u64,
    /// Nonzero tableau cells summed over `fill_samples` samples (one per
    /// feasibility call). `fill_nnz_sum / fill_samples` against
    /// `simplex_rows × simplex_columns` is fill-in as a fraction — the second of
    /// the two numbers that decide whether the sparse rewrite is worth it.
    pub fill_nnz_sum: u64,
    /// Samples behind `fill_nnz_sum`; its denominator, never assumed to equal
    /// `simplex_checks`.
    pub fill_samples: u64,
    /// Feasibility calls that finished under the Bland fallback because the
    /// entering rule was repeating leaving variables. Nonzero means the fill-in
    /// rule was judged to be cycling on this query and the terminating rule took
    /// over — sound either way, but it is what tells a slow instance apart from
    /// a degenerate one.
    pub bland_fallbacks: u64,
    /// Infeasibility outcomes that produced a **verified** Farkas certificate.
    pub farkas_certificates: u64,
    /// Infeasibility outcomes where the closed-form Farkas extraction declined,
    /// by arm. A decline returns an empty support, which widens the theory's
    /// conflict core to the whole asserted set — so these are the direct cost
    /// model for the two decline paths, where before only their *consequence*
    /// (`final_check_core_widenings`) was visible and neither arm could be told
    /// from the other.
    pub farkas_declined_basic_not_slack: u64,
    /// Declines because a nonbasic problem variable appears in the row.
    pub farkas_declined_nonbasic_problem_var: u64,
    /// Declines because the extracted candidate failed its own self-check —
    /// distinct from the two structural arms, and the one that would point at
    /// arithmetic rather than shape.
    pub farkas_declined_self_check: u64,
    /// ADR-2147: disequalities (`x = y` asserted FALSE) the theory found
    /// violated at a feasible point and SPLIT by registering the two strict
    /// atoms `x < y` / `x > y` — once per equality atom, ever. 0 with the
    /// lever off, which is what makes an inert arm readable as inert.
    pub diseq_splits: u64,
    /// ADR-2147: complete checks that answered the trichotomy conflict
    /// `¬(¬eq ∧ ¬lt ∧ ¬gt)` because a split equality was false with both of
    /// its strict halves false and the point still on the hyperplane.
    pub diseq_split_conflicts: u64,
    /// ADR-2146: `Tableau::run` calls that declined at
    /// `MAX_TABLEAU_FILL_NONZEROS` — a pivot whose worst-case fill-in would
    /// have carried the live nonzeros past the cap. Always 0 for a tableau
    /// admitted on dense cells.
    pub fill_cap_declines: u64,
}

/// An opaque, theory-owned handle to an explanation the theory has **not**
/// materialised (ADR-1701). The driver carries it alongside the literal it
/// explains and calls [`TheorySolver::explain`] only when conflict analysis
/// actually reaches that literal — which, for most propagated literals, never
/// happens.
///
/// The value is meaningful only to the theory that produced it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExplanationId(pub u64);

/// A theory conflict core or propagation reason: either the literals themselves,
/// or a handle the driver resolves on demand (ADR-1701).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TheoryExplanation {
    /// The literals, materialised now. This is what the default
    /// [`TheorySolver::propagate_into`] produces, so an implementor that has not
    /// opted in never takes the deferred path.
    Eager(Vec<TheoryLit>),
    /// A handle resolved through [`TheorySolver::explain`] when — and only when
    /// — the driver needs the reason.
    Lazy(ExplanationId),
}

/// The answer a theory gives to [`TheorySolver::final_check`] (ADR-1701).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FinalCheckOutcome {
    /// The total assignment is theory-consistent.
    Sat,
    /// The total assignment is theory-inconsistent; `¬⋀core` is a valid theory
    /// lemma. The core need **not** name a current-decision-level literal — the
    /// driver backjumps to the highest level the core names before analysing it.
    Conflict(TheoryExplanation),
    /// The check could not be completed (budget, size guard, arithmetic
    /// overflow). The driver degrades the search to `Unknown`, which is always a
    /// permitted verdict.
    Unknown,
}

/// The driver-owned propagation queue handed to [`TheorySolver::propagate_into`]
/// (ADR-1701).
///
/// Replaces the freshly allocated `Vec<TheoryProp>` that [`TheorySolver::propagate`]
/// returns per call: the driver keeps one queue for the whole search, clears it
/// between fixpoint iterations, and so keeps its capacity.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct PropagationQueue {
    items: Vec<(TheoryLit, TheoryExplanation)>,
}

impl PropagationQueue {
    /// An empty queue.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Enqueues `lit` with an explanation that is already materialised.
    pub fn push_eager(&mut self, lit: TheoryLit, reason: Vec<TheoryLit>) {
        self.items.push((lit, TheoryExplanation::Eager(reason)));
    }

    /// Enqueues `lit` with a **deferred** explanation the driver will resolve
    /// through [`TheorySolver::explain`] if it ever needs the reason.
    pub fn push_lazy(&mut self, lit: TheoryLit, handle: ExplanationId) {
        self.items.push((lit, TheoryExplanation::Lazy(handle)));
    }

    /// Enqueues `lit` with either explanation form.
    pub fn push(&mut self, lit: TheoryLit, reason: TheoryExplanation) {
        self.items.push((lit, reason));
    }

    /// Number of queued propagations.
    #[must_use]
    pub fn len(&self) -> usize {
        self.items.len()
    }

    /// Whether the queue is empty.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    /// Empties the queue, retaining its allocation.
    pub fn clear(&mut self) {
        self.items.clear();
    }

    /// The queued propagations, in enqueue order.
    #[must_use]
    pub fn entries(&self) -> &[(TheoryLit, TheoryExplanation)] {
        &self.items
    }

    /// Removes and returns every queued propagation, retaining the allocation.
    pub fn drain(&mut self) -> std::vec::Drain<'_, (TheoryLit, TheoryExplanation)> {
        self.items.drain(..)
    }
}

/// Online EUF theory solver over the backtrackable congruence-closure e-graph
/// (Track 1, P1.5). Atoms are equality atoms `(= s t)`: asserting one **true**
/// merges its sides — justified by the atom index, so [`EGraph::explain`]
/// reconstructs the conflict core — and asserting one **false** records a
/// disequality. A conflict is an asserted disequality whose sides have become
/// congruent, or two distinct literal constants forced equal. Non-equality atoms
/// register as no-ops, keeping atom indices aligned with the caller's Boolean
/// variable numbering.
pub struct EufTheory {
    bridge: Bridge,
    /// Per atom index: the e-nodes of its two sides, or `None` for a non-equality
    /// atom (asserting it is a congruence no-op).
    atoms: Vec<Option<(ENodeId, ENodeId)>>,
    /// Per atom index: the value it is currently asserted at (`None` if unassigned).
    /// Lets [`EufTheory::propagate`] skip already-decided atoms.
    assigned: Vec<Option<bool>>,
    /// Atom indices assigned since the start, in order — the backtrack log for
    /// `assigned` (cleared back to a marker on [`EufTheory::pop`]).
    assigned_log: Vec<usize>,
    /// Currently-asserted disequalities: (atom index, side a, side b).
    diseqs: Vec<(usize, ENodeId, ENodeId)>,
    /// Backtrack trail: per [`EufTheory::push`], the `(diseqs, assigned_log)` lengths.
    trail: Vec<(usize, usize)>,
    /// Optional wall-clock bound for the *detection* scans (conflict search and
    /// propagation). Past the deadline both scans return "nothing found" —
    /// sound and conservative: a missed conflict can only delay the search
    /// (the driver's own deadline check then ends it as `Unknown`, and `sat`
    /// is replay-gated), never manufacture a verdict — so a large atom set
    /// cannot run its per-assert scans deadline-blind.
    deadline: Option<Instant>,
}

/// A sound theory propagation: a literal the theory entails under the current
/// assertions, with the asserted literals that force it (its explanation).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TheoryProp {
    /// The entailed literal.
    pub lit: TheoryLit,
    /// The asserted literals whose conjunction entails `lit`.
    pub reason: Vec<TheoryLit>,
}

impl EufTheory {
    /// Builds an online EUF theory over the given atom terms. Each `(= s t)` atom
    /// registers its two sides' e-nodes; any other atom registers as a no-op so
    /// indices stay aligned with the caller's atom numbering.
    #[must_use]
    pub fn new(arena: &TermArena, atom_terms: &[TermId]) -> Self {
        Self::new_with_observed_terms(arena, atom_terms, &[])
    }

    /// Builds an online EUF theory and pre-registers additional terms whose final
    /// e-class roots a cooperating theory needs to inspect. The observed terms do
    /// not assert equalities or otherwise change congruence; they only ensure the
    /// shared e-graph contains their structure.
    pub(crate) fn new_with_observed_terms(
        arena: &TermArena,
        atom_terms: &[TermId],
        observed_terms: &[TermId],
    ) -> Self {
        let mut bridge = Bridge::new();
        let mut atoms = Vec::with_capacity(atom_terms.len());
        for &t in atom_terms {
            let sides = euf_atom_sides(&mut bridge, arena, t);
            atoms.push(sides);
        }
        for &term in observed_terms {
            bridge.node(arena, term);
        }
        let n = atoms.len();
        Self {
            bridge,
            atoms,
            assigned: vec![None; n],
            assigned_log: Vec::new(),
            diseqs: Vec::new(),
            trail: Vec::new(),
            deadline: None,
        }
    }

    /// Bounds the detection scans by `deadline` (see the `deadline` field).
    #[must_use]
    pub(crate) fn with_deadline(mut self, deadline: Option<Instant>) -> Self {
        self.deadline = deadline;
        self
    }

    /// Appends an atom whose equality sides were pre-registered as observed
    /// terms. This is safe while decision scopes are open because it does not add
    /// e-nodes; the atom remains registered across backtracking while its later
    /// assignment and any resulting merge are trailed normally.
    pub(crate) fn add_atom_over_observed_terms(
        &mut self,
        arena: &TermArena,
        atom_term: TermId,
    ) -> Result<usize, &'static str> {
        let sides = match arena.node(atom_term) {
            TermNode::App { op: Op::Eq, args } if args.len() == 2 => {
                let left = self
                    .bridge
                    .term_to_node
                    .get(&args[0])
                    .copied()
                    .ok_or("dynamic EUF atom left side was not pre-observed")?;
                let right = self
                    .bridge
                    .term_to_node
                    .get(&args[1])
                    .copied()
                    .ok_or("dynamic EUF atom right side was not pre-observed")?;
                Some((left, right))
            }
            _ => None,
        };
        let atom = self.atoms.len();
        self.atoms.push(sides);
        self.assigned.push(None);
        Ok(atom)
    }

    /// Appends a dynamic atom at the root scope, registering its congruence
    /// sides when it has any and an **inert slot** when it has none (ADR-2130).
    ///
    /// This is [`Self::add_atom_at_root`] with the one difference that a shape
    /// the congruence closure has no opinion about — an arithmetic comparison,
    /// say — is accepted as a no-op rather than refused. Asserting such an atom
    /// is already a no-op here (`atoms` holds `None` for it, exactly as
    /// [`Self::new`] does for a non-equality atom in the initial set), so this
    /// adds no new behaviour to the theory; it only lets a caller that hosts a
    /// SECOND theory over the same atom index space keep that space dense.
    ///
    /// Keeping it dense is not tidiness. An atom index that the two theories
    /// disagree about is a silent misattribution of asserted literals, which is
    /// a wrong-answer defect rather than a failure — the same hazard
    /// `NativeTheoryAdapter::register_atom_variable` asserts against.
    ///
    /// # Errors
    ///
    /// Outside the root scope, for the same reason as [`Self::add_atom_at_root`]:
    /// this may register previously unseen term structure and the new e-node ids
    /// must stay stable across later backtracking.
    pub(crate) fn add_atom_or_inert_at_root(
        &mut self,
        arena: &TermArena,
        atom_term: TermId,
    ) -> Result<usize, &'static str> {
        if !self.trail.is_empty() {
            return Err("dynamic EUF atom insertion requires the root scope");
        }
        let sides = euf_atom_sides(&mut self.bridge, arena, atom_term);
        let atom = self.atoms.len();
        self.atoms.push(sides);
        self.assigned.push(None);
        Ok(atom)
    }

    /// Appends a dynamic equality atom while the theory is at its root scope.
    /// Unlike [`Self::add_atom_over_observed_terms`], this may register previously
    /// unseen term structure, so decision scopes must be closed to keep the new
    /// e-node ids stable across later backtracking.
    pub(crate) fn add_atom_at_root(
        &mut self,
        arena: &TermArena,
        atom_term: TermId,
    ) -> Result<usize, &'static str> {
        if !self.trail.is_empty() {
            return Err("dynamic EUF atom insertion requires the root scope");
        }
        let Some(sides) = euf_atom_sides(&mut self.bridge, arena, atom_term) else {
            return Err("dynamic EUF atom is not a binary equality or Boolean application");
        };
        let atom = self.atoms.len();
        self.atoms.push(Some(sides));
        self.assigned.push(None);
        Ok(atom)
    }

    /// Returns each observed term's current class root plus the asserted equality
    /// atom indices explaining its equality to that class's first observed term.
    /// The explanation is empty for the representative itself.
    pub(crate) fn observed_classes_with_reasons(
        &self,
        terms: &[TermId],
    ) -> Vec<(ENodeId, Vec<usize>)> {
        let nodes: Vec<ENodeId> = terms
            .iter()
            .map(|term| {
                self.bridge
                    .term_to_node
                    .get(term)
                    .copied()
                    .expect("observed EUF term was registered at construction")
            })
            .collect();
        let mut representatives: Vec<(ENodeId, ENodeId)> = Vec::new();
        nodes
            .into_iter()
            .map(|node| {
                let root = self.bridge.egraph.root(node);
                let representative = if let Some((_, representative)) =
                    representatives.iter().find(|(class, _)| *class == root)
                {
                    *representative
                } else {
                    representatives.push((root, node));
                    node
                };
                let mut reasons: Vec<usize> = self
                    .bridge
                    .egraph
                    .explain(node, representative)
                    .into_iter()
                    .map(|reason| reason as usize)
                    .collect();
                reasons.sort_unstable();
                reasons.dedup();
                (root, reasons)
            })
            .collect()
    }

    /// Sound EUF theory propagation, in **both** directions: the unassigned
    /// equality atoms whose two sides are already congruent (entailed `true`),
    /// and those whose two sides lie in classes an asserted disequality has
    /// separated (entailed `false`). Each carries the asserted literals forcing
    /// it, so a CDCL(T) loop can assign it without a decision.
    ///
    /// # Why the `false` direction exists
    ///
    /// It used to be absent, and its own doc comment said so — "disequality
    /// entailment ... needs the fuller distinct-classes analysis and is
    /// deferred". Measured 2026-09-10 on
    /// `QF_UF/QG-classification/qg7/iso_icl_repgen004.smt2`, an order-7
    /// quasigroup this route refutes:
    ///
    /// | | z3 4.13.3 | axeyum |
    /// |---|---:|---:|
    /// | conflicts | **559** | **94 100** |
    /// | decisions | 1 699 | 580 871 |
    /// | wall clock | 0.04 s | 60-75 s |
    ///
    /// The instance constrains 49 cells to 7 constants, so ~343 equality atoms
    /// share a handful of classes. With only the `true` direction, every atom an
    /// asserted disequality already refutes still had to be *guessed by the SAT
    /// layer and learned from a conflict*. Three search-heuristic arms
    /// (rephasing, stable/focused, both) moved the wall clock by ±25% and left
    /// the conflict count pinned at ~94k — the search was re-deriving what the
    /// theory knew and would not say.
    ///
    /// # Soundness
    ///
    /// If `x ~ a` and `y ~ b` and `a ≠ b` is asserted, then `x = y` would give
    /// `a ~ x = y ~ b`, contradicting the assertion. So `x ≠ y` is entailed, and
    /// the explanation is exactly the asserted disequality plus the merges
    /// putting `x` in `a`'s class and `y` in `b`'s. Both directions remain an
    /// under-approximation: a missing propagation costs search, never soundness.
    #[must_use]
    pub fn propagate(&self) -> Vec<TheoryProp> {
        // Sound early-out past the deadline: propagation is optional.
        if self.deadline.is_some_and(|d| Instant::now() >= d) {
            return Vec::new();
        }
        // Class-root pairs an asserted disequality has separated, normalised so
        // the lookup below is order-free. Built once per call rather than
        // scanned per atom: the naive form is O(atoms x diseqs) and this
        // instance class has hundreds of each.
        let mut separated: HashMap<(ENodeId, ENodeId), (usize, ENodeId, ENodeId)> =
            HashMap::with_capacity(self.diseqs.len());
        for &(atom, a, b) in &self.diseqs {
            let (ra, rb) = (self.bridge.egraph.root(a), self.bridge.egraph.root(b));
            if ra == rb {
                // An asserted disequality whose sides have since merged is a
                // CONFLICT, not a propagation source; `first_conflict` owns
                // that and reports it from `assert`. Skipping it here keeps
                // this function's contract ("never fabricates an entailment").
                continue;
            }
            let key = if ra <= rb { (ra, rb) } else { (rb, ra) };
            separated.entry(key).or_insert((atom, a, b));
        }

        let mut out = Vec::new();
        for (atom, sides) in self.atoms.iter().enumerate() {
            if self.assigned[atom].is_some() {
                continue; // already decided by the search
            }
            let Some((a, b)) = *sides else { continue };
            if self.bridge.egraph.equal(a, b) {
                out.push(TheoryProp {
                    lit: TheoryLit { atom, value: true },
                    reason: self.explain_true(a, b),
                });
                continue;
            }
            let (ra, rb) = (self.bridge.egraph.root(a), self.bridge.egraph.root(b));
            let key = if ra <= rb { (ra, rb) } else { (rb, ra) };
            if let Some(&(diseq_atom, da, db)) = separated.get(&key) {
                // Pair each side with the disequality side it is congruent to.
                let (pa, pb) = if self.bridge.egraph.equal(a, da) {
                    (da, db)
                } else {
                    (db, da)
                };
                let mut reason = vec![TheoryLit {
                    atom: diseq_atom,
                    value: false,
                }];
                reason.extend(self.explain_true(a, pa));
                reason.extend(self.explain_true(b, pb));
                reason.sort_unstable_by_key(|lit| (lit.atom, lit.value));
                reason.dedup();
                out.push(TheoryProp {
                    lit: TheoryLit { atom, value: false },
                    reason,
                });
            }
        }
        out
    }

    /// Builds a candidate model from the current e-graph state — valid to call when
    /// the theory is **consistent** (no conflict), e.g. once a DPLL(T) search reaches
    /// a total, theory-consistent assignment. Each congruence class takes a distinct
    /// value (a literal constant keeps its own), symbols take their class value, and
    /// each function an interpretation from its applications. Returns `None` for a
    /// sort the model builder does not cover (the caller treats that as `unknown`).
    #[must_use]
    pub fn model(&self, arena: &TermArena) -> Option<Model> {
        build_model(arena, &self.bridge)
    }

    /// The first conflict in the current state: an asserted disequality whose sides
    /// are congruent, or two distinct constants merged into one class. The conflict
    /// is the asserted literals (recovered via [`EGraph::explain`]) whose
    /// conjunction is refuted.
    fn first_conflict(&self) -> Option<Vec<TheoryLit>> {
        // Sound early-out past the deadline: reporting no conflict is
        // conservative (see the `deadline` field) and bounds the per-assert
        // scan cost once the budget is gone.
        if self.deadline.is_some_and(|d| Instant::now() >= d) {
            return None;
        }
        // An asserted disequality whose sides are now congruent.
        for &(atom, a, b) in &self.diseqs {
            if self.bridge.egraph.equal(a, b) {
                let mut lits = self.explain_true(a, b);
                lits.push(TheoryLit { atom, value: false });
                return Some(lits);
            }
        }
        // Two distinct literal constants forced into the same class.
        let constants = &self.bridge.constants;
        for i in 0..constants.len() {
            for j in (i + 1)..constants.len() {
                if self.bridge.egraph.equal(constants[i], constants[j]) {
                    return Some(self.explain_true(constants[i], constants[j]));
                }
            }
        }
        None
    }

    /// The asserted-true literals (atom indices) explaining `a = b`.
    fn explain_true(&self, a: ENodeId, b: ENodeId) -> Vec<TheoryLit> {
        self.bridge
            .egraph
            .explain(a, b)
            .into_iter()
            .map(|reason| TheoryLit {
                atom: reason as usize,
                value: true,
            })
            .collect()
    }
}

impl TheorySolver for EufTheory {
    fn assert(&mut self, atom: usize, value: bool) -> Result<(), Vec<TheoryLit>> {
        // Record the assignment (even for non-equality atoms) so propagation and a
        // future re-assert are consistent; backtracked in lockstep on `pop`.
        if self.assigned[atom].is_none() {
            self.assigned[atom] = Some(value);
            self.assigned_log.push(atom);
        }
        let Some((a, b)) = self.atoms[atom] else {
            return Ok(()); // non-equality atom: nothing for congruence to do
        };
        if value {
            let reason = u32::try_from(atom).expect("atom index fits u32");
            self.bridge.egraph.merge(a, b, reason);
        } else {
            self.diseqs.push((atom, a, b));
        }
        match self.first_conflict() {
            Some(lits) => Err(lits),
            None => Ok(()),
        }
    }

    fn push(&mut self) {
        self.bridge.egraph.push();
        self.trail
            .push((self.diseqs.len(), self.assigned_log.len()));
    }

    fn pop(&mut self) {
        self.bridge.egraph.pop();
        if let Some((diseq_len, assigned_len)) = self.trail.pop() {
            self.diseqs.truncate(diseq_len);
            while self.assigned_log.len() > assigned_len {
                if let Some(atom) = self.assigned_log.pop() {
                    self.assigned[atom] = None;
                }
            }
        }
    }

    fn propagate(&self) -> Vec<TheoryProp> {
        EufTheory::propagate(self)
    }
}

/// Tries to prove `assertions` UNSAT by congruence closure over their equality
/// structure (see module docs). Returns the conflict when proven, or `None` when
/// the abstraction is consistent (no claim about the real formula).
///
/// # Panics
///
/// Every returned conflict is re-checked by the independent congruence checker; a
/// conflict that fails that check is a soundness bug and panics rather than being
/// returned.
#[must_use]
pub fn prove_unsat_by_congruence(arena: &TermArena, assertions: &[TermId]) -> Option<EufConflict> {
    let mut bridge = Bridge::new();

    // Collect the definite top-level equality / disequality atoms (descending
    // through top-level conjunctions; an `or`/`ite`/predicate we cannot pin is just
    // dropped — using fewer constraints keeps an UNSAT proof sound).
    let mut eqs: Vec<Atom> = Vec::new();
    let mut diseqs: Vec<Atom> = Vec::new();
    for &assertion in assertions {
        bridge.collect(arena, assertion, true, assertion, &mut eqs, &mut diseqs);
    }

    // Assert every equality, tagging each with its index as the e-graph reason.
    for (reason, atom) in eqs.iter().enumerate() {
        bridge.egraph.merge(
            atom.a,
            atom.b,
            u32::try_from(reason).expect("equality count fits u32"),
        );
    }

    // A conflict is an asserted disequality whose sides are now congruent, or two
    // distinct literal constants that became congruent.
    if let Some(conflict) = bridge.first_diseq_conflict(&eqs, &diseqs) {
        return Some(conflict);
    }
    bridge.first_constant_conflict(&eqs)
}

/// Proves `assertions` UNSAT over **arbitrary boolean structure** by the offline
/// DPLL(T) loop (Track 1, P1.5): abstract each equality atom to a Boolean variable,
/// SAT-solve the boolean skeleton, theory-check the model on the e-graph, and on a
/// congruence conflict feed back a blocking clause built from the conflict's
/// `explain`, until the skeleton is UNSAT (⇒ the original is UNSAT) or a
/// theory-consistent model is found (⇒ not proven).
///
/// Like [`prove_unsat_by_congruence`] this is a **sound, incomplete** UNSAT prover:
/// the uninterpreted abstraction proves real contradictions, while a consistent
/// boolean model says nothing (the base-sort theory is left to the bit-blaster).
/// It strictly strengthens the conjunctive prover — e.g. `(a=b ∨ a=c) ∧ a≠b ∧ a≠c`
/// needs the boolean search to refute both disjuncts.
///
/// Returns `true` iff UNSAT was proven. Mutates `arena` (fresh atom variables and
/// blocking-clause terms).
///
/// # Panics
///
/// Panics on a soundness bug: a congruence conflict whose explanation fails the
/// independent [`check_congruence`] re-check (which cannot happen for a correct
/// e-graph).
#[must_use]
pub fn prove_unsat_lazy(arena: &mut TermArena, assertions: &[TermId]) -> bool {
    // Distinct equality atoms over the whole assertion set.
    let mut atom_terms: Vec<TermId> = Vec::new();
    let mut seen = std::collections::HashSet::new();
    for &a in assertions {
        collect_eq_atoms(arena, a, &mut atom_terms, &mut seen);
    }
    if atom_terms.is_empty() {
        return false; // no equalities: congruence cannot prove anything
    }

    // A fresh Boolean variable per atom, and the boolean skeleton (atoms replaced
    // by their variables).
    let mut subst: HashMap<TermId, TermId> = HashMap::new();
    let mut atoms: Vec<(TermId, SymbolId)> = Vec::new();
    for (i, &atom) in atom_terms.iter().enumerate() {
        let sym = arena
            .declare_internal(&format!("!euf_atom_{i}"), Sort::Bool)
            .expect("fresh atom symbol");
        let var = arena.var(sym);
        subst.insert(atom, var);
        atoms.push((atom, sym));
    }
    let mut memo: HashMap<TermId, TermId> = HashMap::new();
    let mut skeleton: Vec<TermId> = assertions
        .iter()
        .map(|&a| replace_subterms(arena, a, &subst, &mut memo).expect("skeleton substitution"))
        .collect();

    loop {
        let mut backend = SatBvBackend::new();
        let result = backend.check(arena, &skeleton, &SolverConfig::default());
        match result {
            Ok(CheckResult::Unsat) => return true,
            Ok(CheckResult::Sat(model)) => {
                let Some(conflict_lits) = lazy_theory_check(arena, &atoms, &model) else {
                    return false; // theory-consistent boolean model: not proven UNSAT
                };
                // Block this assignment: negate the conjunction of the conflicting
                // atom literals.
                let blocking = build_blocking_clause(arena, &atoms, &conflict_lits);
                skeleton.push(blocking);
            }
            _ => return false, // unknown / unsupported boolean skeleton
        }
    }
}

/// Online CDCL(T) refutation for the `QF_UF` equality fragment (Track 1, P1.5):
/// the generic `CdclT` driver runs the **online** [`EufTheory`] over the
/// backtrackable congruence-closure e-graph, instead of the offline
/// SAT-then-recheck enumeration of [`prove_unsat_lazy`].
///
/// The assertions are Tseitin-encoded into a CNF skeleton whose atom variables are
/// the distinct equality atoms (registered with [`EufTheory`]) plus Boolean-sorted
/// leaves; auxiliary variables gate the Boolean connectives. A CDCL(T) loop then
/// explores assignments: each equality-atom assignment is mirrored into
/// the theory ([`EufTheory::assert`]), theory conflicts/reasons flow into mixed
/// 1-UIP learning, theory propagations ([`EufTheory::propagate`]) extend the trail,
/// and the theory is pushed/popped in lockstep with the decision levels.
///
/// Like [`prove_unsat_lazy`] this is a **sound, incomplete** prover with the *same*
/// uninterpreted abstraction, so the two must return the identical Boolean verdict:
/// it returns `true` only when it genuinely refutes the assertions, and `false`
/// (proved nothing) for a Boolean- and theory-consistent assignment or for any
/// skeleton it cannot encode. Mutates `arena` only by registering atoms in the
/// theory's bridge (no new terms are created).
#[must_use]
pub fn prove_unsat_qf_uf_online(arena: &mut TermArena, assertions: &[TermId]) -> bool {
    matches!(solve_qf_uf_online(arena, assertions), CheckResult::Unsat)
}

/// Decides the `QF_UF`(-equality) fragment by the **online CDCL(T)** loop, returning
/// a **replay-checked** model on `sat`. This is the decision-procedure form of
/// [`prove_unsat_qf_uf_online`]: it is now the public compatibility wrapper over
/// the generic `CdclT` route ([`check_qf_uf_online_cdclt`]). On a Boolean- and
/// theory-consistent total assignment it builds a candidate model from the e-graph
/// classes ([`EufTheory::model`]) and **replays it against the original
/// assertions** — the soundness gate, so a model the uninterpreted abstraction
/// cannot justify (base-sort semantics outside congruence) yields
/// [`CheckResult::Unknown`], never a wrong `sat`. `unsat` is a sound refutation.
///
/// Returns [`CheckResult::Unknown`] when there are no equality atoms or the Boolean
/// skeleton has structure the encoder does not cover (the same conservative
/// give-ups as the offline [`check_qf_uf`], leaving those to the bit-blaster).
///
/// Mutates `arena` only via the model builder's read path (no fresh symbols, unlike
/// the offline loop).
#[must_use]
pub fn solve_qf_uf_online(arena: &mut TermArena, assertions: &[TermId]) -> CheckResult {
    check_qf_uf_online_cdclt(arena, assertions, &SolverConfig::default())
}

/// The share of `euf-online`'s remaining ladder clock it may spend once the
/// query forced it to abstract an arithmetic (or otherwise unencodable)
/// Boolean-position atom.
///
/// A *quarter*, not a reserve: on a UF+arithmetic query this route is a cheap
/// congruence SCREEN, not the ladder's main hope — `uf-arith-online`, the online
/// model-based EUF+LIA combination, runs after it and is the route the
/// architecture bets on. Handing the screen the whole remaining clock is how
/// `abv-online-cdclt` starved the array ladder (see
/// [`crate::auto`]'s `ABV_ONLINE_LADDER_RESERVE_SHARE`).
const EUF_ONLINE_ABSTRACT_SHARE: u32 = 4;

/// Flat ceiling on that share.
///
/// Measured 2026-09-08 on the committed 200-file `QF_UFLIA` parity list: every
/// file this route decides under abstraction decides in under 250 ms, so a
/// two-second ceiling is eight times the slowest observed decision and still
/// leaves ~22 s of a 24 s budget to the combination route below. See
/// `docs/research/12-performance/euf-online-arith-atoms-2026-09-08.md`.
const EUF_ONLINE_ABSTRACT_CEILING: Duration = Duration::from_secs(2);

/// `euf-online`'s slice when it abstracted at least one Boolean-position atom.
const EUF_ONLINE_ABSTRACT_SLICE: crate::auto::LadderSlice =
    crate::auto::LadderSlice::capped_fraction(
        "euf-online",
        EUF_ONLINE_ABSTRACT_SHARE,
        EUF_ONLINE_ABSTRACT_CEILING,
    );

/// What [`check_qf_uf_online_cdclt`] does when the Boolean skeleton contains a
/// subterm its Tseitin encoder has no arm for.
///
/// # Why this is a policy and not a constant
///
/// Until 2026-09-08 the answer was "refuse the whole query", and that single
/// branch is what removed the route on five `QF_UFLIA` files the route decides
/// `unsat` in **2–13 ms** when run alone. The dispatcher's own
/// `lift_arith_ite` normalization is what creates the offending atom: it hoists
/// each Int/Real `ite(c, a, b)` into `¬c ∨ t=a` / `c ∨ t=b`, which moves an
/// arithmetic condition like `(< (+ x y) 9)` — harmlessly buried inside an
/// opaque congruence term in the source file — to **Boolean position**, where
/// this encoder has no arm for `Op::Lt` and gave up on the entire formula.
/// Measured on `mathsat/EufLaArithmetic/medium/medium9.smt2`: solo `euf-online`
/// answers `unsat` in 2 ms; through the front door the same route declines in
/// 1.3 ms with "boolean skeleton outside the online CDCL(T) encoder", and
/// deleting the file's two `ite`-carrying conjuncts makes the front door decide
/// it. Full writeup:
/// `docs/research/12-performance/euf-online-arith-atoms-2026-09-08.md`.
///
/// Abstracting instead is sound in one direction only, which is why the arms
/// differ in BUDGET as well as behaviour: `unsat` transfers (the abstraction
/// only adds models), `sat` does not and is replay-gated, and a query the
/// abstraction cannot decide is now a route that SPENDS time where it used to
/// decline in a millisecond. [`Self::AbstractSliced`] is the arm that pays for
/// that with a bounded slice; [`Self::AbstractWholeBudget`] is the arm that
/// measures what the slice costs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EufOnlineAtomPolicy {
    /// The historical behaviour, kept as a named arm so the change can be
    /// measured against it rather than only remembered: any Boolean-position
    /// subterm outside the encoder's connective set makes the whole route
    /// return `Unknown`.
    Refuse,
    /// Abstract each such subterm to a fresh opaque skeleton variable, and — on
    /// a query where that fired — run under
    /// `EUF_ONLINE_ABSTRACT_SLICE` of the caller's remaining budget so the
    /// routes below keep theirs. A query needing no abstraction is byte-identical
    /// to [`Self::Refuse`], budget included. Default.
    AbstractSliced,
    /// Abstract, and take the caller's whole remaining budget. The measurement
    /// arm for what the slice costs and buys; never the shipped default.
    AbstractWholeBudget,
}

impl EufOnlineAtomPolicy {
    /// The short name this policy is selected by and reported as.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Refuse => "refuse",
            Self::AbstractSliced => "sliced",
            Self::AbstractWholeBudget => "whole",
        }
    }

    /// Whether the encoder abstracts rather than refuses under this policy.
    #[must_use]
    pub const fn abstracts(self) -> bool {
        matches!(self, Self::AbstractSliced | Self::AbstractWholeBudget)
    }

    /// The timeout this route runs under, given the caller's `config` and
    /// whether the encoding actually abstracted anything.
    ///
    /// `abstracted == false` returns the caller's timeout unchanged under EVERY
    /// arm: a pure-`QF_UF` query is not paying for a policy about arithmetic
    /// atoms.
    #[must_use]
    fn route_timeout(self, config: &SolverConfig, abstracted: bool) -> Option<Duration> {
        let remaining = config.timeout?;
        if !abstracted || self == Self::AbstractWholeBudget {
            return Some(remaining);
        }
        Some(EUF_ONLINE_ABSTRACT_SLICE.slice_of(remaining))
    }
}

std::thread_local! {
    /// A per-thread override of the process policy, set by
    /// [`EufOnlineAtomPolicyGuard`]. The process policy is read once from the
    /// environment, so without this no test could exercise more than one arm.
    static EUF_ONLINE_ATOM_OVERRIDE: std::cell::Cell<Option<EufOnlineAtomPolicy>> =
        const { std::cell::Cell::new(None) };
}

/// Forces `policy` on this thread for the lifetime of the guard, restoring the
/// previous setting on drop.
pub struct EufOnlineAtomPolicyGuard(Option<EufOnlineAtomPolicy>);

impl EufOnlineAtomPolicyGuard {
    /// Overrides the process policy on this thread.
    #[must_use]
    pub fn set(policy: EufOnlineAtomPolicy) -> Self {
        EufOnlineAtomPolicyGuard(EUF_ONLINE_ATOM_OVERRIDE.with(|c| c.replace(Some(policy))))
    }
}

impl Drop for EufOnlineAtomPolicyGuard {
    fn drop(&mut self) {
        EUF_ONLINE_ATOM_OVERRIDE.with(|c| c.set(self.0));
    }
}

/// The [`EufOnlineAtomPolicy`] in force on this thread: a live
/// [`EufOnlineAtomPolicyGuard`]'s choice, else the process policy resolved once
/// from `AXEYUM_EUF_ONLINE_ATOMS`. An unset or unrecognised value is the
/// default, so a typo degrades to the shipped behaviour rather than to an arm
/// nobody chose.
#[must_use]
pub fn euf_online_atom_policy() -> EufOnlineAtomPolicy {
    static RESOLVED: std::sync::OnceLock<EufOnlineAtomPolicy> = std::sync::OnceLock::new();
    if let Some(policy) = EUF_ONLINE_ATOM_OVERRIDE.with(std::cell::Cell::get) {
        return policy;
    }
    *RESOLVED.get_or_init(
        || match std::env::var("AXEYUM_EUF_ONLINE_ATOMS").as_deref() {
            Ok("refuse") => EufOnlineAtomPolicy::Refuse,
            Ok("whole") => EufOnlineAtomPolicy::AbstractWholeBudget,
            _ => EufOnlineAtomPolicy::AbstractSliced,
        },
    )
}

/// Clock-free counters for `euf-online`'s Boolean-skeleton admission decision:
/// how often the route was entered, how often the encoder had to abstract a
/// Boolean-position subterm, and how many it abstracted.
///
/// Every field is a count, never a duration — timing for this route is already
/// carried by [`crate::RouteTrace`]'s per-attempt `elapsed_ns`. What the route
/// trail cannot say is *why* the encoder gave up: before 2026-09-08 the only
/// evidence that this decision point existed at all was the string "boolean
/// skeleton outside the online CDCL(T) encoder" in a decline, which names the
/// encoder but not the atom, not the count, and not the policy in force.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
#[non_exhaustive]
pub struct EufOnlineAtomStats {
    /// Queries whose skeleton this route encoded at all (past the "no equality
    /// atoms" gate).
    pub entered: u32,
    /// Of those, the ones on which at least one Boolean-position subterm was
    /// abstracted (under [`EufOnlineAtomPolicy::Refuse`] this is always zero and
    /// [`Self::refused`] counts them instead).
    pub abstracted_queries: u32,
    /// Total distinct Boolean-position subterms abstracted across those queries.
    pub abstracted_atoms: u32,
    /// Of those entered, the ones the encoder gave up on entirely — the
    /// historical behaviour, and the field this instrument exists for. A
    /// nonzero count on a division we lose is the signal: the route was reached
    /// and threw the query away.
    pub refused: u32,
    /// The policy in force, as [`EufOnlineAtomPolicy::name`] reports it.
    pub policy: &'static str,
}

impl EufOnlineAtomStats {
    /// All-zero counters with no policy recorded yet.
    pub(crate) const ZERO: Self = Self {
        entered: 0,
        abstracted_queries: 0,
        abstracted_atoms: 0,
        refused: 0,
        policy: "unset",
    };

    /// The `; euf-online-atoms …` trace line, one `key=value` per field.
    #[must_use]
    pub fn trace_line(&self) -> String {
        format!(
            "euf-online-atoms policy={} entered={} abstracted_queries={} \
             abstracted_atoms={} refused={}",
            self.policy, self.entered, self.abstracted_queries, self.abstracted_atoms, self.refused
        )
    }
}

/// What the skeleton encoding did on one query — the three states a reader has
/// to be able to tell apart, and the reason the recording is a single call with
/// an enum rather than two booleans nobody can order.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum EncodeOutcome {
    /// Everything was inside the encoder's connective set; the abstraction never
    /// fired and the route runs exactly as it did before this policy existed.
    Clean,
    /// `n` Boolean-position subterms became opaque skeleton variables.
    Abstracted(usize),
    /// The encoder gave up and the route returned `Unknown` (the
    /// [`EufOnlineAtomPolicy::Refuse`] arm, or an unencodable NON-Boolean
    /// position that no policy abstracts).
    Refused,
}

std::thread_local! {
    /// Whether `euf-online` skeleton-admission counters are being collected on
    /// this thread. See [`EufOnlineAtomStatsGuard`].
    static COLLECT_EUF_ONLINE_ATOM_STATS: std::cell::Cell<bool> =
        const { std::cell::Cell::new(false) };
    /// The counters accumulated since the active guard was created.
    static EUF_ONLINE_ATOM_STATS: std::cell::Cell<EufOnlineAtomStats> =
        const { std::cell::Cell::new(EufOnlineAtomStats::ZERO) };
}

/// Enables `euf-online` skeleton-admission counter collection on this thread for
/// the lifetime of the guard, resetting the counters on construction and
/// restoring the previous setting on drop. Same opt-in, off-by-default
/// convention as [`crate::UfArithOverboundStatsGuard`]: with no guard live, the
/// recording path reads one thread-local `Cell<bool>` and returns.
pub struct EufOnlineAtomStatsGuard(bool);

impl EufOnlineAtomStatsGuard {
    /// Enables collection for the lifetime of the returned guard.
    #[must_use]
    pub fn enable() -> Self {
        let previous = COLLECT_EUF_ONLINE_ATOM_STATS.with(|c| c.replace(true));
        EUF_ONLINE_ATOM_STATS.with(|c| c.set(EufOnlineAtomStats::ZERO));
        EufOnlineAtomStatsGuard(previous)
    }
}

impl Drop for EufOnlineAtomStatsGuard {
    /// Restores the previous setting and publishes the finished counters.
    fn drop(&mut self) {
        COLLECT_EUF_ONLINE_ATOM_STATS.with(|c| c.set(self.0));
        crate::live_instruments::publish_live(
            crate::live_instruments::instrument::EUF_ONLINE_ATOMS,
            EUF_ONLINE_ATOM_STATS.with(std::cell::Cell::get),
            crate::live_instruments::Sampled::Complete,
        );
    }
}

/// The counters accumulated on this thread since the active
/// [`EufOnlineAtomStatsGuard`] (or the most recently dropped one) was created.
#[must_use]
pub fn last_euf_online_atom_stats() -> EufOnlineAtomStats {
    EUF_ONLINE_ATOM_STATS.with(std::cell::Cell::get)
}

/// Records one `euf-online` skeleton encoding when collection is enabled;
/// otherwise reads one `Cell<bool>` and returns.
fn note_euf_online_atoms(policy: EufOnlineAtomPolicy, outcome: EncodeOutcome) {
    if !COLLECT_EUF_ONLINE_ATOM_STATS.with(std::cell::Cell::get) {
        return;
    }
    let stats = EUF_ONLINE_ATOM_STATS.with(|c| {
        let mut stats = c.get();
        stats.policy = policy.name();
        stats.entered = stats.entered.saturating_add(1);
        match outcome {
            EncodeOutcome::Clean => {}
            EncodeOutcome::Abstracted(atoms) => {
                stats.abstracted_queries = stats.abstracted_queries.saturating_add(1);
                stats.abstracted_atoms = stats
                    .abstracted_atoms
                    .saturating_add(u32::try_from(atoms).unwrap_or(u32::MAX));
            }
            EncodeOutcome::Refused => stats.refused = stats.refused.saturating_add(1),
        }
        c.set(stats);
        stats
    });
    // Republished on every recording rather than through a handle on a cadence:
    // the route is entered a handful of times per query, never inside a loop.
    crate::live_instruments::publish_live(
        crate::live_instruments::instrument::EUF_ONLINE_ATOMS,
        stats,
        crate::live_instruments::Sampled::InFlight,
    );
}

/// Decides the `QF_UF`(-equality) fragment via the **generic online CDCL(T)**
/// driver `crate::cdclt::CdclT` with [`EufTheory`] as the first theory (Track 1,
/// P1.5 slice a). This is the canonical production online route behind
/// [`solve_qf_uf_online`]: the skeleton is the same Tseitin `Encoder` and one
/// backtrackable [`EufTheory`], but the search itself is the theory-agnostic
/// `CdclT` that any `T: TheorySolver` plugs into — so the same loop will drive the
/// arithmetic / combined theories as they land.
///
/// Verdict discipline matches the rest of the e-graph path:
/// - `unsat` is a sound refutation. It carries **no new trust surface** over the
///   offline route: the driver's theory conflict/reason clauses come from the *same*
///   [`EGraph::explain`] machinery (independently re-checked by [`check_congruence`]
///   on the offline path) that [`check_qf_uf`] already relies on, and 1-UIP
///   resolution over that mixed clause database is standard, model-independent
///   inference. Tests additionally gate every online `unsat` against the offline
///   [`check_qf_uf`] on the same query.
/// - `sat` is **not** trusted from the search: a candidate model is built from the
///   e-graph classes ([`EufTheory::model`]), skeleton-only Bool symbols are injected
///   from the solver trail, and the model is **replayed** against the original
///   assertions — a non-replay yields [`CheckResult::Unknown`], never a wrong `sat`.
/// - Deadline-bounded (`config.timeout`), returning [`CheckResult::Unknown`] under a
///   deterministic resource bound rather than running unbounded.
///
/// Returns [`CheckResult::Unknown`] when there are no equality atoms, or when the
/// Boolean skeleton has structure the encoder does not cover *and*
/// [`EufOnlineAtomPolicy`] says to refuse it. Under the default arm a
/// Boolean-position subterm outside the encoder's connective set — an arithmetic
/// comparison, a `distinct` — is instead abstracted to an opaque skeleton
/// variable, which weakens the formula (so `unsat` still transfers and the `sat`
/// replay above is what keeps that direction honest) and costs the route a
/// bounded slice of the caller's budget. See [`EufOnlineAtomPolicy`] for the
/// measurement that made this a policy. The `QF_UF` front-door default remains
/// the offline route until the default-dispatch measurement/ADR flip lands.
#[must_use]
pub fn check_qf_uf_online_cdclt(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> CheckResult {
    // Distinct EUF atoms (data-sorted equalities plus Boolean predicate
    // applications) — the theory's atom indices and the first
    // `atom_terms.len()` skeleton variables.
    let mut atom_terms: Vec<TermId> = Vec::new();
    let mut seen = HashSet::new();
    for &a in assertions {
        collect_euf_atoms(arena, a, &mut atom_terms, &mut seen);
    }
    if atom_terms.is_empty() {
        return CheckResult::Unknown(unknown("no equality atoms for the online CDCL(T) path"));
    }

    let policy = euf_online_atom_policy();
    let mut enc = Encoder::new(&atom_terms)
        .with_bool_apply_atoms()
        .with_opaque_bool_atoms(policy.abstracts());
    let mut clauses: Vec<Vec<Lit>> = Vec::new();
    for &assertion in assertions {
        let Some(top) = enc.encode(arena, assertion, &mut clauses) else {
            // RECORDED, not just returned. The refusal is the whole reason this
            // instrument exists, and an early `return` that skipped the counter
            // would leave the refusing arm reporting an all-zero line — the
            // exact blind spot that cost a division-sized measurement to find.
            // Caught by
            // `the_counters_separate_abstracted_from_refused_from_merely_entered`,
            // which read `policy="unset"` on the `Refuse` arm.
            note_euf_online_atoms(policy, EncodeOutcome::Refused);
            return CheckResult::Unknown(unknown(
                "boolean skeleton outside the online CDCL(T) encoder",
            ));
        };
        clauses.push(vec![Lit {
            var: top,
            positive: true,
        }]);
    }

    // The driver has its own literal type; the two are structurally identical.
    let driver_clauses: Vec<Vec<CdcltLit>> = clauses
        .iter()
        .map(|clause| {
            clause
                .iter()
                .map(|l| CdcltLit {
                    var: l.var,
                    positive: l.positive,
                })
                .collect()
        })
        .collect();

    let eq_count = atom_terms.len();
    // The budget is decided AFTER the encoding, because the policy's slice
    // applies only when the encoding actually abstracted something. A query with
    // no abstracted atom keeps the caller's whole timeout under every arm, so
    // pure `QF_UF` is byte-identical to the pre-policy behaviour.
    let abstracted = enc.opaque_atoms > 0;
    note_euf_online_atoms(
        policy,
        if abstracted {
            EncodeOutcome::Abstracted(enc.opaque_atoms)
        } else {
            EncodeOutcome::Clean
        },
    );
    let deadline = policy
        .route_timeout(config, abstracted)
        .and_then(|t| Instant::now().checked_add(t));
    let mut theory = EufTheory::new(arena, &atom_terms).with_deadline(deadline);
    // The NATIVE proof-producing core, not `CdclT` (plan slice S7b step 4, this
    // lane). Same watch scheme, same order heap, same clause minimizer -- S1 and
    // S1b ported all three into `CdclT` verbatim so this is a swap and not a
    // reconciliation -- and, unlike `CdclT`, it emits a DRAT stream and
    // enumerates every clause the theory contributed. So a refutation from this
    // route can arrive at the evidence layer as the ADR-1704 two-stream artifact
    // instead of a bare `unsat` whose theory reasoning is trusted and uncounted.
    // See `crate::native_cdclt`.
    let solved = crate::native_cdclt::solve_native(
        enc.var_count,
        eq_count,
        &driver_clauses,
        deadline,
        &mut theory,
    );
    match solved {
        NativeSolveOutcome::Unsat => CheckResult::Unsat,
        NativeSolveOutcome::Unknown => {
            CheckResult::Unknown(unknown("timeout in the online CDCL(T) QF_UF driver"))
        }
        NativeSolveOutcome::Sat(assignment) => {
            let Some(mut model) = theory.model(arena) else {
                return CheckResult::Unknown(unknown(
                    "online CDCL(T) e-graph model did not replay (base-sort semantics outside congruence)",
                ));
            };
            // Inject each skeleton-only Bool symbol (never an equality-atom side, so
            // absent from the e-graph model) from the solver trail. Additive and
            // replay-gated below, so it cannot manufacture a wrong `sat`. Sorted by
            // `TermId` for determinism (`term_var` is a `HashMap`).
            let mut term_vars: Vec<(TermId, usize)> =
                enc.term_var.iter().map(|(&t, &v)| (t, v)).collect();
            term_vars.sort_by_key(|(term, _)| *term);
            for (term, var) in term_vars {
                if let TermNode::Symbol(sym) = arena.node(term)
                    && arena.sort_of(term) == Sort::Bool
                    && model.get(*sym).is_none()
                    && let Some(value) = assignment.value(var)
                {
                    model.set(*sym, Value::Bool(value));
                }
            }
            if replays(arena, assertions, &model) {
                CheckResult::Sat(model)
            } else {
                CheckResult::Unknown(unknown(
                    "online CDCL(T) e-graph model did not replay (base-sort semantics outside congruence)",
                ))
            }
        }
    }
}

/// Decides a `QF_UF`(-equality) conjunction by the lazy DPLL(T) loop, returning a
/// **replay-checked** model on `sat`.
///
/// Like [`prove_unsat_lazy`] it abstracts equalities to Boolean atoms and searches;
/// on a theory-consistent boolean model it builds a candidate model from the
/// e-graph classes (each class a distinct value, literal constants their own value,
/// uninterpreted functions an interpretation consistent with congruence) and
/// **replays it against the original assertions**. The replay is the soundness
/// gate: a model that does not satisfy the originals (e.g. because the
/// uninterpreted abstraction missed base-sort semantics) yields
/// [`CheckResult::Unknown`], never a wrong `sat`. So this is a sound decider for
/// the equality-and-uninterpreted-function fragment and conservative elsewhere.
///
/// Mutates `arena` (fresh atom variables and blocking-clause terms).
///
/// # Panics
///
/// Panics on a soundness bug: a congruence conflict whose explanation fails the
/// independent [`check_congruence`] re-check (which cannot happen for a correct
/// e-graph).
#[must_use]
pub fn check_qf_uf(arena: &mut TermArena, assertions: &[TermId]) -> CheckResult {
    check_qf_uf_with_config(arena, assertions, &SolverConfig::default())
}

/// Deadline-aware variant of [`check_qf_uf`]: the offline lazy-DPLL(T) refinement
/// loop and every inner SAT solve are bounded by `config.timeout`, so
/// the path degrades to `Unknown` under a deterministic resource bound (hard rule)
/// instead of running unbounded. With a `config` carrying no timeout the behaviour
/// is byte-identical to [`check_qf_uf`].
///
/// # Panics
///
/// Panics on a soundness bug: a congruence conflict whose explanation fails the
/// independent [`check_congruence`] re-check (which cannot happen for a correct
/// e-graph).
#[must_use]
pub fn check_qf_uf_with_config(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> CheckResult {
    let _phase = crate::phase_breadcrumb::enter("euf:offline");
    let mut atom_terms: Vec<TermId> = Vec::new();
    let mut seen = HashSet::new();
    for &a in assertions {
        collect_eq_atoms(arena, a, &mut atom_terms, &mut seen);
    }
    if atom_terms.is_empty() {
        return CheckResult::Unknown(unknown("no equality atoms for the e-graph path"));
    }

    let mut subst: HashMap<TermId, TermId> = HashMap::new();
    let mut atoms: Vec<(TermId, SymbolId)> = Vec::new();
    for (i, &atom) in atom_terms.iter().enumerate() {
        let sym = arena
            .declare_internal(&format!("!euf_atom_{i}"), Sort::Bool)
            .expect("fresh atom symbol");
        let var = arena.var(sym);
        subst.insert(atom, var);
        atoms.push((atom, sym));
    }
    let mut memo: HashMap<TermId, TermId> = HashMap::new();
    let mut skeleton: Vec<TermId> = assertions
        .iter()
        .map(|&a| replace_subterms(arena, a, &subst, &mut memo).expect("skeleton substitution"))
        .collect();

    let deadline = config.timeout.and_then(|t| Instant::now().checked_add(t));
    // Equalities are replaced with Boolean symbols. For a purely propositional
    // skeleton, retain the CNF and learned clauses across theory conflicts.
    // Keep the one-shot path for mixed terms that need its preprocessing.
    let mut warm = crate::dpll_t::skeleton_is_pure_boolean(arena, &skeleton)
        .then(crate::incremental::IncrementalBvSolver::new);
    let mut encoded = 0;
    loop {
        if deadline.is_some_and(|d| Instant::now() >= d) {
            return CheckResult::Unknown(unknown("timeout in the QF_UF e-graph refinement loop"));
        }
        let result = if let Some(solver) = &mut warm {
            for &term in &skeleton[encoded..] {
                match solver.assert_with_deadline(arena, term, deadline) {
                    Ok(true) => {}
                    Ok(false) => {
                        return CheckResult::Unknown(unknown("timeout encoding QF_UF skeleton"));
                    }
                    Err(_) => {
                        return CheckResult::Unknown(unknown("could not encode QF_UF skeleton"));
                    }
                }
            }
            encoded = skeleton.len();
            solver.set_timeout(deadline.map(|d| d.saturating_duration_since(Instant::now())));
            solver.check(arena)
        } else {
            let inner_config = match deadline {
                Some(d) => SolverConfig::default()
                    .with_timeout(d.saturating_duration_since(Instant::now())),
                None => SolverConfig::default(),
            };
            SatBvBackend::new().check(arena, &skeleton, &inner_config)
        };
        match result {
            Ok(CheckResult::Unsat) => return CheckResult::Unsat,
            Ok(CheckResult::Sat(bool_model)) => {
                let (bridge, eq_nodes) = theory_state(arena, &atoms, &bool_model);
                if let Some(lits) = find_conflict(&bridge, &eq_nodes) {
                    let blocking = build_blocking_clause(arena, &atoms, &lits);
                    skeleton.push(blocking);
                    continue;
                }
                // Theory-consistent: build a candidate model and replay it.
                return match build_model(arena, &bridge) {
                    Some(mut model) => {
                        // Equality atoms were substituted to fresh `!euf_atom_i`
                        // vars, but a genuine Bool symbol used purely as a
                        // Boolean-skeleton leaf (e.g. an uninterpreted-sort `ite`
                        // condition) survives verbatim in the skeleton — so it never
                        // enters the e-graph bridge and `build_model` omits it, which
                        // makes the replay of `(¬a ∨ …)` fail on the unassigned `a`.
                        // Inject each such skeleton-only Bool symbol from the inner
                        // SAT solver's `bool_model`. Additive + replay-gated below,
                        // so it cannot manufacture a wrong `sat`.
                        inject_skeleton_bool_symbols(arena, assertions, &bool_model, &mut model);
                        if replays(arena, assertions, &model) {
                            CheckResult::Sat(model)
                        } else {
                            CheckResult::Unknown(unknown(
                                "e-graph model did not replay (base-sort semantics outside congruence)",
                            ))
                        }
                    }
                    None => CheckResult::Unknown(unknown(
                        "e-graph model did not replay (base-sort semantics outside congruence)",
                    )),
                };
            }
            _ => return CheckResult::Unknown(unknown("boolean skeleton undecided")),
        }
    }
}

/// Constructs a candidate model from a theory-consistent e-graph: each class gets
/// a distinct value (a literal constant's value if it has one), symbols take their
/// class value, and each function gets an interpretation from its applications.
/// Returns `None` for sorts outside `Bool`/`BitVec(≤128)`/uninterpreted carriers
/// (the caller treats that as `Unknown`).
fn build_model(arena: &TermArena, bridge: &Bridge) -> Option<Model> {
    // Iterate the bridge in a deterministic term order. `term_to_node` is a
    // `HashMap` whose iteration order is per-process randomized; assigning
    // uninterpreted class codes (below) in that order would relabel the model
    // run-to-run, and downstream array projection/repair (abv.rs) is sensitive
    // to which concrete code each class receives. Sorting by `TermId` ties the
    // whole construction to input/insertion order instead.
    let mut term_nodes: Vec<(TermId, ENodeId)> =
        bridge.term_to_node.iter().map(|(&t, &n)| (t, n)).collect();
    term_nodes.sort_by_key(|(term, _)| *term);

    let mut class_sort: HashMap<ENodeId, Sort> = HashMap::new();
    for &(term, node) in &term_nodes {
        let root = bridge.egraph.root(node);
        let sort = match arena.sort_of(term) {
            sort @ (Sort::Bool | Sort::Uninterpreted(_)) => sort,
            sort @ Sort::BitVec(w) if w <= 128 => sort,
            _ => return None,
        };
        if let Some(existing) = class_sort.insert(root, sort)
            && existing != sort
        {
            return None;
        }
    }

    let class_code = assign_class_codes(arena, bridge, &term_nodes, &mut class_sort)?;

    let mut model = Model::new();
    // `BTreeMap` + term-ordered pushes keep function-table construction (and
    // thus the emitted model) independent of hash iteration order. Congruent
    // applications share an argument-code key and (by congruence) a result
    // code, so duplicate keys are dropped at collection.
    let mut tables: BTreeMap<FuncId, Vec<(Vec<u128>, u128)>> = BTreeMap::new();
    let mut table_keys: HashSet<(FuncId, Vec<u128>)> = HashSet::new();
    for &(term, node) in &term_nodes {
        let code = class_code[&bridge.egraph.root(node)];
        match arena.node(term) {
            TermNode::Symbol(s) => {
                model.set(*s, value_from_code(arena.sort_of(term), code));
            }
            TermNode::App {
                op: Op::Apply(func),
                args,
            } => {
                let arg_codes: Vec<u128> = args
                    .iter()
                    .map(|&a| class_code[&bridge.egraph.root(bridge.term_to_node[&a])])
                    .collect();
                if table_keys.insert((*func, arg_codes.clone())) {
                    tables.entry(*func).or_default().push((arg_codes, code));
                }
            }
            _ => {}
        }
    }
    for (func, entries) in tables {
        let (_, params, result) = arena.function(func);
        let use_value_storage = FuncValue::uses_value_storage_for(params, result);
        let mut fv = if use_value_storage {
            let default = well_founded_default(arena, result)?;
            FuncValue::constant_value(params.to_vec(), result, default)
        } else {
            FuncValue::constant(params.to_vec(), result, 0)
        };
        for (args, res) in entries {
            if use_value_storage {
                let arg_values: Vec<Value> = params
                    .iter()
                    .zip(args)
                    .map(|(&sort, code)| value_from_code(sort, code))
                    .collect();
                fv = fv.define_value(&arg_values, value_from_code(result, res));
            } else {
                // In place: the persistent `define` clones the whole table per
                // entry, which is quadratic across thousands of applications.
                fv.define_in_place(&args, res);
            }
        }
        model.set_function(func, fv);
    }
    Some(model)
}

/// Class codes for [`build_model`]: constants pin their class, the
/// distinguished `true` node (when predicate atoms created it) pins its class
/// to `true`, and the remaining classes get fresh distinct codes in term order
/// (the first term that maps to an as-yet-uncoded root fixes that root's code),
/// so the value each uninterpreted class receives is deterministic.
fn assign_class_codes(
    arena: &TermArena,
    bridge: &Bridge,
    term_nodes: &[(TermId, ENodeId)],
    class_sort: &mut HashMap<ENodeId, Sort>,
) -> Option<HashMap<ENodeId, u128>> {
    let mut class_code: HashMap<ENodeId, u128> = HashMap::new();
    let mut used: HashMap<Sort, HashSet<u128>> = HashMap::new();
    // The distinguished `true` node backing predicate atoms has no term of its
    // own; pin its class to `true` so predicates merged with it model true.
    if let Some(node) = bridge.bool_true {
        let root = bridge.egraph.root(node);
        if let Some(&sort) = class_sort.get(&root)
            && sort != Sort::Bool
        {
            return None;
        }
        class_sort.insert(root, Sort::Bool);
        class_code.insert(root, 1);
        used.entry(Sort::Bool).or_default().insert(1);
    }
    for &(term, node) in term_nodes {
        if is_constant(arena.node(term)) {
            let root = bridge.egraph.root(node);
            let value = eval(arena, term, &Assignment::new()).ok()?;
            let code = euf_model_code(&value)?;
            class_code.insert(root, code);
            used.entry(class_sort[&root]).or_default().insert(code);
        }
    }
    // Fresh codes are assigned monotonically per sort (each next candidate
    // starts where the previous search ended, skipping constant-pinned codes),
    // which yields exactly the same smallest-unused-first codes as a scan from
    // zero would, without the quadratic rescan across thousands of classes.
    let mut next_free: HashMap<Sort, u128> = HashMap::new();
    for &(_, node) in term_nodes {
        let root = bridge.egraph.root(node);
        if class_code.contains_key(&root) {
            continue;
        }
        let sort = class_sort[&root];
        let set = used.entry(sort).or_default();
        let max = match sort {
            Sort::Bool => 1,
            Sort::BitVec(width) if width >= 128 => u128::MAX,
            Sort::BitVec(width) => (1u128 << width) - 1,
            Sort::Uninterpreted(_) => u128::MAX,
            _ => return None,
        };
        let mut v = next_free.get(&sort).copied().unwrap_or(0);
        while set.contains(&v) {
            if v == max {
                return None; // too many distinct classes for this width
            }
            v += 1;
        }
        if v > max {
            return None; // too many distinct classes for this width
        }
        set.insert(v);
        next_free.insert(sort, v.saturating_add(1));
        class_code.insert(root, v);
    }
    Some(class_code)
}

/// Whether a term node is a literal constant of any sort.
fn is_constant(node: &TermNode) -> bool {
    matches!(
        node,
        TermNode::BoolConst(_)
            | TermNode::BvConst { .. }
            | TermNode::WideBvConst(_)
            | TermNode::IntConst(_)
            | TermNode::WideIntConst(_)
            | TermNode::RealConst(_)
    )
}

/// A [`Value`] of `sort` carrying the encoded `code`.
fn value_from_code(sort: Sort, code: u128) -> Value {
    match sort {
        Sort::Bool => Value::Bool(code != 0),
        Sort::BitVec(width) => Value::from_scalar_code(Sort::BitVec(width), code),
        Sort::Uninterpreted(sort) => Value::Uninterpreted { sort, value: code },
        _ => unreachable!("build_model filtered to Bool/BitVec"),
    }
}

fn euf_model_code(value: &Value) -> Option<u128> {
    match value {
        Value::WideBv(_) => None,
        _ => Some(value.scalar_code()),
    }
}

/// Whether `model` satisfies every original assertion (the soundness gate for a
/// constructed `sat` model).
pub(crate) fn replays(arena: &TermArena, assertions: &[TermId], model: &Model) -> bool {
    let assignment = model.to_assignment();
    assertions
        .iter()
        .all(|&a| matches!(eval(arena, a, &assignment), Ok(Value::Bool(true))))
}

/// An [`UnknownReason`] for the e-graph path.
fn unknown(detail: &str) -> crate::backend::UnknownReason {
    crate::backend::UnknownReason {
        kind: crate::backend::UnknownKind::Other,
        detail: detail.to_owned(),
    }
}

/// Collects distinct equality subterms of `term`.
pub(crate) fn collect_eq_atoms(
    arena: &TermArena,
    term: TermId,
    out: &mut Vec<TermId>,
    seen: &mut std::collections::HashSet<TermId>,
) {
    if eq_atom_dag_walk_enabled() {
        collect_eq_atoms_dag(arena, term, out, seen);
        return;
    }
    if let TermNode::App { op, args } = arena.node(term) {
        // Only equalities over a *data* sort (uninterpreted carrier / BV / …) are
        // theory atoms for the congruence closure. A Bool-sorted equality is an
        // `iff` — a logical connective the Boolean skeleton must keep verbatim, not
        // a congruence atom. Abstracting `iff` as an atom (and merging its Bool
        // operands as e-graph nodes) is the "base-sort semantics outside
        // congruence" confusion that makes the model fail to replay. We still
        // recurse into it to collect the *inner* data-sorted equality atoms.
        if matches!(op, Op::Eq)
            && args.len() == 2
            && !matches!(arena.sort_of(args[0]), Sort::Bool)
            && seen.insert(term)
        {
            out.push(term);
        }
        let args = args.clone();
        for a in args {
            collect_eq_atoms(arena, a, out, seen);
        }
    }
}

/// Whether [`collect_eq_atoms`] walks the assertion **DAG** rather than
/// re-walking it as a tree. `AXEYUM_EQ_ATOM_DAG_WALK=1`; **off by default**.
///
/// Read once through a `OnceLock`, never per call: this sits at the top of a
/// function that recurses over every node of every assertion, so a per-call
/// `env::var` would put an allocating lookup in the hot path it exists to make
/// cheaper.
pub(crate) fn eq_atom_dag_walk_enabled() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var("AXEYUM_EQ_ATOM_DAG_WALK").is_ok_and(|v| v.trim() == "1"))
}

/// [`collect_eq_atoms`] with the visited check its two siblings in this file
/// already have.
///
/// # Why this is a separate function rather than a fix in place
///
/// The change is believed to be output-identical (see below) but that belief is
/// a claim, so both walks stay in the binary and the lever selects between
/// them. That is what lets an A/B run **one binary under two environment
/// values** instead of comparing two builds.
///
/// # The defect
///
/// `collect_euf_atoms` and `collect_bool_symbols`, 30 and 90 lines below, both
/// open with `if !seen.insert(term) { return; }`. `collect_eq_atoms` does not:
/// its `seen.insert(term)` sits *inside* the `Op::Eq` test, where it dedups the
/// OUTPUT list rather than marking the node visited. So every non-`Eq` node is
/// re-walked once per path that reaches it — **a DAG walked as a tree** — and
/// the `args.clone()` allocates a `Vec` on every one of those visits.
///
/// Measured 2026-09-15 (`bench-results/silent-hang-20260915/prof/fp-mqueue`):
/// on `UFNIA/lahiri-cav09-storm-queries/mqueue_example_2_2_2_4.smt2` this
/// function is **22.6 %** of sampled cycles with a further **44 %** in the
/// allocator, and the `euf:offline` phase that calls it as its first statement
/// had been inside that one call for **49,442 ms** of a 60 s budget when the
/// watchdog read the breadcrumb.
///
/// # Why the output is the same
///
/// Legacy: an atom term is pushed the first time the walk reaches it (later
/// reaches fail the inner `seen.insert`), and non-atoms are re-walked.
/// Here: every term is visited exactly once, at its first reach, and pushed
/// there if it is an atom. Pruning repeat visits cannot change which node is
/// reached FIRST, so `out` holds the same terms in the same order. `seen` now
/// holds every visited term rather than only the atoms; all four callers build
/// it locally, pass it only to this function, and never read it afterwards.
fn collect_eq_atoms_dag(
    arena: &TermArena,
    term: TermId,
    out: &mut Vec<TermId>,
    seen: &mut std::collections::HashSet<TermId>,
) {
    if !seen.insert(term) {
        return;
    }
    if let TermNode::App { op, args } = arena.node(term) {
        if matches!(op, Op::Eq) && args.len() == 2 && !matches!(arena.sort_of(args[0]), Sort::Bool)
        {
            out.push(term);
        }
        let args = args.clone();
        for a in args {
            collect_eq_atoms_dag(arena, a, out, seen);
        }
    }
}

/// Collects the distinct EUF theory atoms of `term` into `out`: the data-sorted
/// equality atoms of [`collect_eq_atoms`] **plus** Boolean-sorted uninterpreted
/// predicate applications `p(args)` (each registered by the theory as the
/// equation `p(args) = true`, so congruence carries predicate truth across
/// equal arguments). `seen` doubles as the visited-term memo, so shared
/// subgraphs are walked once.
pub(crate) fn collect_euf_atoms(
    arena: &TermArena,
    term: TermId,
    out: &mut Vec<TermId>,
    seen: &mut std::collections::HashSet<TermId>,
) {
    if !seen.insert(term) {
        return;
    }
    if let TermNode::App { op, args } = arena.node(term) {
        let is_atom = match op {
            Op::Eq => args.len() == 2 && !matches!(arena.sort_of(args[0]), Sort::Bool),
            Op::Apply(_) => arena.sort_of(term) == Sort::Bool,
            _ => false,
        };
        if is_atom {
            out.push(term);
        }
        let args = args.clone();
        for a in args {
            collect_euf_atoms(arena, a, out, seen);
        }
    }
}

/// Injects into `model` each genuine Bool symbol of `assertions` that `build_model`
/// omitted (because it never surfaced as an equality-atom side), reading its truth
/// value from the skeleton solver's `bool_model`. Symbols are visited in a sorted,
/// deduplicated order so the result is independent of hash iteration order.
fn inject_skeleton_bool_symbols(
    arena: &TermArena,
    assertions: &[TermId],
    bool_model: &Model,
    model: &mut Model,
) {
    let mut bool_syms: Vec<SymbolId> = Vec::new();
    let mut seen: HashSet<TermId> = HashSet::new();
    for &a in assertions {
        collect_bool_symbols(arena, a, &mut bool_syms, &mut seen);
    }
    bool_syms.sort();
    bool_syms.dedup();
    for sym in bool_syms {
        if model.get(sym).is_none()
            && let Some(value) = bool_model.get(sym)
        {
            model.set(sym, value);
        }
    }
}

/// Collects the distinct Bool-sorted leaf symbols of `term`.
fn collect_bool_symbols(
    arena: &TermArena,
    term: TermId,
    out: &mut Vec<SymbolId>,
    seen: &mut HashSet<TermId>,
) {
    if !seen.insert(term) {
        return;
    }
    match arena.node(term) {
        TermNode::Symbol(s) if arena.sort_of(term) == Sort::Bool => out.push(*s),
        TermNode::App { args, .. } => {
            let args = args.clone();
            for a in args {
                collect_bool_symbols(arena, a, out, seen);
            }
        }
        _ => {}
    }
}

/// Builds the e-graph theory state for a boolean model: every equality atom's
/// sides as e-nodes (with the atom's assigned truth value), with the true
/// equalities merged in.
fn theory_state(
    arena: &TermArena,
    atoms: &[(TermId, SymbolId)],
    model: &Model,
) -> (Bridge, Vec<(ENodeId, ENodeId, bool)>) {
    let mut bridge = Bridge::new();
    let mut eq_nodes: Vec<(ENodeId, ENodeId, bool)> = Vec::with_capacity(atoms.len());
    for &(eq_term, sym) in atoms {
        let TermNode::App { args, .. } = arena.node(eq_term) else {
            unreachable!("atom is an equality")
        };
        let (s, t) = (args[0], args[1]);
        let ns = bridge.node(arena, s);
        let nt = bridge.node(arena, t);
        let val = model.get(sym) == Some(Value::Bool(true));
        eq_nodes.push((ns, nt, val));
    }
    for (i, &(ns, nt, val)) in eq_nodes.iter().enumerate() {
        if val {
            bridge
                .egraph
                .merge(ns, nt, u32::try_from(i).expect("atom count fits u32"));
        }
    }
    (bridge, eq_nodes)
}

/// Looks for a congruence conflict in a theory state — a false equality whose
/// sides are congruent, or two distinct constants forced equal — returning the
/// conflicting atom literals `(index, assigned value)`, else `None` (consistent).
fn find_conflict(
    bridge: &Bridge,
    eq_nodes: &[(ENodeId, ENodeId, bool)],
) -> Option<Vec<(usize, bool)>> {
    for (i, &(ns, nt, val)) in eq_nodes.iter().enumerate() {
        if !val && bridge.egraph.equal(ns, nt) {
            let mut lits = explain_as_true_lits(&bridge.egraph, eq_nodes, ns, nt);
            lits.push((i, false));
            return Some(lits);
        }
    }
    for i in 0..bridge.constants.len() {
        for j in (i + 1)..bridge.constants.len() {
            let (ci, cj) = (bridge.constants[i], bridge.constants[j]);
            if bridge.egraph.equal(ci, cj) {
                return Some(explain_as_true_lits(&bridge.egraph, eq_nodes, ci, cj));
            }
        }
    }
    None
}

/// Theory-checks a boolean model, returning conflicting atom literals if
/// inconsistent (used by [`prove_unsat_lazy`]).
fn lazy_theory_check(
    arena: &TermArena,
    atoms: &[(TermId, SymbolId)],
    model: &Model,
) -> Option<Vec<(usize, bool)>> {
    let (bridge, eq_nodes) = theory_state(arena, atoms, model);
    find_conflict(&bridge, &eq_nodes)
}

/// The equality atoms (all assigned true) that force `a = b`, as `(index, true)`
/// literals, after re-validating the explanation with the independent checker.
fn explain_as_true_lits(
    egraph: &EGraph,
    eq_nodes: &[(ENodeId, ENodeId, bool)],
    a: ENodeId,
    b: ENodeId,
) -> Vec<(usize, bool)> {
    let reasons = egraph.explain(a, b);
    let premises: Vec<(ENodeId, ENodeId)> = reasons
        .iter()
        .map(|&r| (eq_nodes[r as usize].0, eq_nodes[r as usize].1))
        .collect();
    assert!(
        check_congruence(egraph, &premises, a, b),
        "lazy congruence conflict failed the independent checker (soundness bug)"
    );
    reasons.iter().map(|&r| (r as usize, true)).collect()
}

/// Builds the blocking clause `¬(⋀ conflicting literals)`: for an atom assigned
/// true the clause gets `¬atom`, for one assigned false it gets `atom`.
fn build_blocking_clause(
    arena: &mut TermArena,
    atoms: &[(TermId, SymbolId)],
    conflict_lits: &[(usize, bool)],
) -> TermId {
    let mut clause: Option<TermId> = None;
    for &(idx, assigned) in conflict_lits {
        let var = arena.var(atoms[idx].1);
        let lit = if assigned {
            arena.not(var).expect("not of a boolean")
        } else {
            var
        };
        clause = Some(match clause {
            None => lit,
            Some(acc) => arena.or(acc, lit).expect("or of booleans"),
        });
    }
    clause.expect("a conflict has at least one literal")
}

/// A CNF literal in the online DPLL(T) skeleton: a variable index and its polarity.
///
/// `pub(crate)` so the sibling online CDCL(T) entry points (EUF here, strings in
/// [`crate::string_theory`]) can reuse the shared `Encoder` and translate its
/// clauses into the driver's own literal type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Lit {
    pub(crate) var: usize,
    pub(crate) positive: bool,
}

impl Lit {
    fn negate(self) -> Self {
        Self {
            var: self.var,
            positive: !self.positive,
        }
    }
}

/// Tseitin encoder from the typed Boolean IR into a CNF skeleton. The first
/// `atom_index` variables are reserved for the equality atoms (numbered to match
/// [`EufTheory`]); Boolean-sorted leaves reuse those slots or take fresh indices,
/// and connective gates allocate fresh auxiliary variables.
pub(crate) struct Encoder {
    /// Variable index per already-encoded term (atoms and gates), so structurally
    /// shared subterms share a variable.
    pub(crate) term_var: HashMap<TermId, usize>,
    pub(crate) var_count: usize,
    /// Opt-in EUF-predicate mode: Boolean-sorted `Op::Apply` applications become
    /// atoms/opaque variables and Boolean-sorted `Op::Eq` becomes the `iff`
    /// connective. Off by default so the arithmetic/string routes that share
    /// this encoder keep their exact accepted fragment.
    bool_apply_atoms: bool,
    /// Opt-in: a Boolean-sorted application this encoder has no connective arm
    /// for (an arithmetic comparison, a `distinct`, …) becomes a fresh opaque
    /// skeleton variable instead of failing the whole encode.
    ///
    /// Off by default, for the same reason `bool_apply_atoms` is: the arithmetic
    /// and string routes that share this encoder REGISTER their comparisons as
    /// theory atoms, and silently abstracting one they failed to register would
    /// drop exactly the theory reasoning that is their job. It is sound only for
    /// a route whose `unsat` needs no information from the abstracted atom and
    /// whose `sat` is replay-gated — see [`check_qf_uf_online_cdclt`].
    opaque_bool_atoms: bool,
    /// How many Boolean-position subterms `opaque_bool_atoms` abstracted. Zero
    /// means the encoding is byte-identical to the refusing arm, which is what
    /// the route's budget policy branches on.
    pub(crate) opaque_atoms: usize,
}

impl Encoder {
    pub(crate) fn new(atom_terms: &[TermId]) -> Self {
        let mut term_var = HashMap::new();
        for (i, &t) in atom_terms.iter().enumerate() {
            term_var.insert(t, i);
        }
        Self {
            term_var,
            var_count: atom_terms.len(),
            bool_apply_atoms: false,
            opaque_bool_atoms: false,
            opaque_atoms: 0,
        }
    }

    /// Enables the EUF-predicate skeleton extension (see `bool_apply_atoms`).
    pub(crate) fn with_bool_apply_atoms(mut self) -> Self {
        self.bool_apply_atoms = true;
        self
    }

    /// Enables (or leaves off) opaque abstraction of Boolean-position subterms
    /// this encoder has no arm for — see `opaque_bool_atoms`.
    pub(crate) fn with_opaque_bool_atoms(mut self, on: bool) -> Self {
        self.opaque_bool_atoms = on;
        self
    }

    /// A fresh auxiliary variable index.
    fn fresh(&mut self) -> usize {
        let v = self.var_count;
        self.var_count += 1;
        v
    }

    /// Encodes the Boolean term `t` into `clauses`, returning the variable whose
    /// truth equals `t`, or `None` if `t` has Boolean-position structure outside the
    /// supported connectives (the caller then soundly gives up).
    pub(crate) fn encode(
        &mut self,
        arena: &TermArena,
        t: TermId,
        clauses: &mut Vec<Vec<Lit>>,
    ) -> Option<usize> {
        if let Some(&v) = self.term_var.get(&t) {
            return Some(v);
        }
        let v = match arena.node(t) {
            // A registered equality atom is handled by the map lookup above; a leaf
            // Boolean symbol becomes its own variable.
            TermNode::Symbol(_) if arena.sort_of(t) == Sort::Bool => self.fresh(),
            // EUF-predicate mode: a Boolean predicate application not already
            // registered as a theory atom is still a legal opaque skeleton
            // variable (an abstraction that only weakens the formula, so it
            // cannot manufacture a refutation; `sat` is replay-gated).
            TermNode::App {
                op: Op::Apply(_), ..
            } if self.bool_apply_atoms && arena.sort_of(t) == Sort::Bool => self.fresh(),
            TermNode::BoolConst(b) => {
                let value = *b;
                let g = self.fresh();
                // Force g to the constant.
                clauses.push(vec![Lit {
                    var: g,
                    positive: value,
                }]);
                g
            }
            TermNode::App { op, args } => {
                let op = *op;
                let args = args.clone();
                match self.encode_app(arena, op, &args, clauses) {
                    Some(v) => v,
                    // ABSTRACTION, not a give-up. A Boolean-sorted application
                    // with no connective arm here — an arithmetic comparison
                    // `(< (+ x y) 9)`, a `distinct`, an `is_int` — becomes a
                    // fresh skeleton variable rather than failing the encode of
                    // the whole query. The recursive `encode` above already
                    // abstracts a Boolean-sorted ARGUMENT at its own level, so
                    // the DEEPEST failing Boolean node is the one abstracted:
                    // `(and p (< a b))` keeps `p` and abstracts only the
                    // comparison.
                    //
                    // SOUNDNESS. Replacing an atom by a fresh variable only ADDS
                    // models — every model of the original induces one of the
                    // skeleton by giving the variable the atom's truth value —
                    // so `unsat` of the skeleton transfers to the original.
                    // Structural sharing keeps one variable per distinct term
                    // (`term_var` is keyed on the hash-consed `TermId`), so a
                    // repeated or negated occurrence stays consistent. `sat`
                    // says nothing about the original and MUST be replay-gated
                    // by the caller. This is the argument `bool_apply_atoms`
                    // above already rests on, applied one level further out.
                    None if self.opaque_bool_atoms && arena.sort_of(t) == Sort::Bool => {
                        self.opaque_atoms += 1;
                        self.fresh()
                    }
                    None => return None,
                }
            }
            // Non-Boolean leaf at a Boolean position cannot be encoded.
            _ => return None,
        };
        self.term_var.insert(t, v);
        Some(v)
    }

    /// Encodes a connective application into a fresh gate variable with the standard
    /// Tseitin clauses. Returns `None` for an unsupported operator at Boolean
    /// position (e.g. `Op::Eq` over non-Boolean sides is already an atom; any other
    /// operator yielding a non-Boolean is a give-up).
    fn encode_app(
        &mut self,
        arena: &TermArena,
        op: Op,
        args: &[TermId],
        clauses: &mut Vec<Vec<Lit>>,
    ) -> Option<usize> {
        let lits: Vec<Lit> = args
            .iter()
            .map(|&a| {
                self.encode(arena, a, clauses).map(|var| Lit {
                    var,
                    positive: true,
                })
            })
            .collect::<Option<Vec<_>>>()?;
        let g = self.fresh();
        let gl = Lit {
            var: g,
            positive: true,
        };
        match (op, lits.as_slice()) {
            (Op::BoolNot, [a]) => {
                // g <-> ¬a
                clauses.push(vec![gl.negate(), a.negate()]);
                clauses.push(vec![gl, *a]);
            }
            (Op::BoolAnd, [a, b]) => {
                // g <-> a ∧ b
                clauses.push(vec![gl.negate(), *a]);
                clauses.push(vec![gl.negate(), *b]);
                clauses.push(vec![a.negate(), b.negate(), gl]);
            }
            (Op::BoolOr, [a, b]) => {
                // g <-> a ∨ b
                clauses.push(vec![gl, a.negate()]);
                clauses.push(vec![gl, b.negate()]);
                clauses.push(vec![gl.negate(), *a, *b]);
            }
            (Op::BoolImplies, [a, b]) => {
                // g <-> (¬a ∨ b)
                clauses.push(vec![gl, *a]);
                clauses.push(vec![gl, b.negate()]);
                clauses.push(vec![gl.negate(), a.negate(), *b]);
            }
            (Op::BoolXor, [a, b]) => {
                // g <-> a xor b
                clauses.push(vec![gl.negate(), *a, *b]);
                clauses.push(vec![gl.negate(), a.negate(), b.negate()]);
                clauses.push(vec![gl, a.negate(), *b]);
                clauses.push(vec![gl, *a, b.negate()]);
            }
            // EUF-predicate mode only: a Boolean-sorted equality is the `iff`
            // connective (a data-sorted equality is an atom and never reaches
            // this arm: it is either in the atom map or its children fail to
            // encode).
            (Op::Eq, [a, b]) if self.bool_apply_atoms && arena.sort_of(args[0]) == Sort::Bool => {
                // g <-> (a <-> b)
                clauses.push(vec![gl.negate(), a.negate(), *b]);
                clauses.push(vec![gl.negate(), *a, b.negate()]);
                clauses.push(vec![gl, *a, *b]);
                clauses.push(vec![gl, a.negate(), b.negate()]);
            }
            (Op::Ite, [c, x, y]) => {
                // g <-> (c ? x : y), over Boolean branches only.
                clauses.push(vec![c.negate(), x.negate(), gl]);
                clauses.push(vec![c.negate(), *x, gl.negate()]);
                clauses.push(vec![*c, y.negate(), gl]);
                clauses.push(vec![*c, *y, gl.negate()]);
            }
            _ => return None,
        }
        Some(g)
    }
}

/// How a variable came to be assigned, so backtracking can undo theory state and
/// (for theory propagations) chronological backtracking stays correct.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg(test)]
enum Cause {
    /// A branching decision; its level owns a theory `push`.
    Decision,
    /// Forced by unit propagation, a theory propagation, or a learned unit.
    Implied,
}

/// A conflict surfaced by propagation: the falsified clause to analyze, tagged
/// with whether it is a **theory** clause (a theory conflict `¬⋀core`, entailed by
/// the theory alone) or a Boolean input clause. The tag seeds the theory-lemma
/// provenance tracked through 1-UIP resolution.
#[cfg(test)]
struct Conflict {
    clause: Vec<Lit>,
    is_theory: bool,
}

/// Test-only legacy embedded DPLL(T) search over the CNF skeleton, driving an
/// [`EufTheory`] online. Production `QF_UF` online solving uses the generic
/// [`CdclT`] route; this remains only for diagnostics that validate learned EUF
/// clauses against the congruence checker.
#[cfg(test)]
struct Dpll {
    var_count: usize,
    eq_count: usize,
    clauses: Vec<Vec<Lit>>,
    /// Current value per variable (`None` if unassigned).
    value: Vec<Option<bool>>,
    /// Trail of `(var, value, cause)` in assignment order.
    trail: Vec<(usize, bool, Cause)>,
    /// Per variable: the decision level it was assigned at (valid only while the
    /// variable is assigned).
    level: Vec<usize>,
    /// Per variable: the reason clause that forced it (a clause that, once all its
    /// other literals are false, propagates this variable). `None` for a decision.
    /// Valid only while the variable is assigned.
    reason: Vec<Option<Vec<Lit>>>,
    /// Per variable: whether its reason clause is a *theory* clause (a theory
    /// conflict `¬⋀core` or a theory propagation `¬reason ∨ lit`, both entailed by
    /// the theory alone) rather than a Boolean input clause. A 1-UIP clause resolved
    /// only through theory clauses is itself a theory lemma — the test gate uses this
    /// to pick clauses it can independently re-validate with the trusted congruence
    /// checker.
    reason_theory: Vec<bool>,
    /// The current decision level (incremented on every decision, restored on
    /// backjump).
    decision_level: usize,
    /// Test-only diagnostics for the 1-UIP path (fires counter and learned-vs-full
    /// conflict-clause lengths). Compiled out of the production library.
    #[cfg(test)]
    diag: Diagnostics,
}

/// Test-only counters proving the 1-UIP analysis fires and that its asserting
/// clauses are shorter than the full `¬⋀core` clause the old chronological scheme
/// would have learned.
#[cfg(test)]
#[derive(Default)]
struct Diagnostics {
    /// The number of 1-UIP analyses run.
    analyze_fires: usize,
    /// Summed length of every learned asserting clause.
    learned_len_total: u64,
    /// Summed length of the corresponding full conflict clause (`¬⋀core`).
    conflict_len_total: u64,
    /// The number of clauses present before any learning (the encoded skeleton);
    /// every clause at or after this index is a learned 1-UIP asserting clause.
    initial_clauses: usize,
    /// Per stored learned clause (aligned with `clauses[initial_clauses..]`):
    /// whether it is a pure theory lemma (entailed by the theory plus the level-0
    /// facts), so the test gate can re-validate it with the congruence checker.
    lemma_flags: Vec<bool>,
}

#[cfg(test)]
impl Dpll {
    fn new(var_count: usize, eq_count: usize, clauses: Vec<Vec<Lit>>) -> Self {
        #[cfg(test)]
        let diag = Diagnostics {
            initial_clauses: clauses.len(),
            ..Diagnostics::default()
        };
        Self {
            var_count,
            eq_count,
            clauses,
            value: vec![None; var_count],
            trail: Vec::new(),
            level: vec![0; var_count],
            reason: vec![None; var_count],
            reason_theory: vec![false; var_count],
            decision_level: 0,
            #[cfg(test)]
            diag,
        }
    }

    fn lit_sat(&self, lit: Lit) -> Option<bool> {
        self.value[lit.var].map(|v| v == lit.positive)
    }

    /// The literal currently true for `var` (its trail polarity).
    fn true_literal(&self, var: usize) -> Lit {
        Lit {
            var,
            positive: self.value[var].expect("assigned variable has a value"),
        }
    }

    /// Assigns `var := value` at the current decision level, recording its level and
    /// reason and mirroring an equality atom into the theory. `reason` is the forcing
    /// clause for a propagation, `None` for a decision. Returns the theory conflict if
    /// the assertion is inconsistent.
    fn assign(
        &mut self,
        theory: &mut EufTheory,
        var: usize,
        value: bool,
        cause: Cause,
        reason: Option<Vec<Lit>>,
        reason_is_theory: bool,
    ) -> Result<(), Vec<TheoryLit>> {
        self.value[var] = Some(value);
        self.level[var] = self.decision_level;
        self.reason[var] = reason;
        self.reason_theory[var] = reason_is_theory;
        self.trail.push((var, value, cause));
        if var < self.eq_count {
            theory.assert(var, value)?;
        }
        Ok(())
    }

    /// Boolean unit propagation to fixpoint over the current clauses. Returns `Err`
    /// with a falsified conflict clause (literals all currently false) on a Boolean
    /// conflict, or a learned theory-conflict clause on a forced theory inconsistency
    /// — tagged with which. `Ok(())` at a (Boolean-)consistent fixpoint.
    fn unit_propagate(&mut self, theory: &mut EufTheory) -> Result<(), Conflict> {
        let mut changed = true;
        while changed {
            changed = false;
            for ci in 0..self.clauses.len() {
                let mut unassigned: Option<Lit> = None;
                let mut satisfied = false;
                let mut count = 0;
                for &lit in &self.clauses[ci] {
                    match self.lit_sat(lit) {
                        Some(true) => {
                            satisfied = true;
                            break;
                        }
                        Some(false) => {}
                        None => {
                            unassigned = Some(lit);
                            count += 1;
                        }
                    }
                }
                if satisfied {
                    continue;
                }
                if count == 0 {
                    // The whole clause is falsified: a Boolean conflict clause.
                    return Err(Conflict {
                        clause: self.clauses[ci].clone(),
                        is_theory: false,
                    });
                }
                if count == 1 {
                    let lit = unassigned.expect("count == 1 has the unit literal");
                    // The reason for `lit` is this clause itself: once its other
                    // literals are false, it forces `lit`.
                    let reason = self.clauses[ci].clone();
                    if let Err(core) = self.assign(
                        theory,
                        lit.var,
                        lit.positive,
                        Cause::Implied,
                        Some(reason),
                        false,
                    ) {
                        return Err(Conflict {
                            clause: Self::theory_conflict_clause(&core),
                            is_theory: true,
                        });
                    }
                    changed = true;
                }
            }
        }
        Ok(())
    }

    /// Applies sound theory propagations to the trail until fixpoint. Returns the
    /// learned theory-conflict clause on a theory conflict, else `Ok(())`.
    fn theory_propagate(&mut self, theory: &mut EufTheory) -> Result<(), Conflict> {
        loop {
            let props = theory.propagate();
            let mut progress = false;
            for prop in props {
                let var = prop.lit.atom;
                match self.value[var] {
                    Some(v) if v == prop.lit.value => {}
                    Some(_) => {
                        // Theory entails the opposite of the current value: a
                        // conflict. Learn ¬(reason ∧ current literal).
                        let mut core = prop.reason.clone();
                        core.push(TheoryLit {
                            atom: var,
                            value: !prop.lit.value,
                        });
                        return Err(Conflict {
                            clause: Self::theory_conflict_clause(&core),
                            is_theory: true,
                        });
                    }
                    None => {
                        // The reason clause for the propagated literal is
                        // `¬(reason) ∨ lit`: once every reason literal (the asserted
                        // equalities the congruence `explain` returned) is asserted,
                        // this clause forces `lit`.
                        let reason_clause = Self::theory_reason_clause(&prop.reason, prop.lit);
                        if let Err(c) = self.assign(
                            theory,
                            var,
                            prop.lit.value,
                            Cause::Implied,
                            Some(reason_clause),
                            true,
                        ) {
                            return Err(Conflict {
                                clause: Self::theory_conflict_clause(&c),
                                is_theory: true,
                            });
                        }
                        progress = true;
                    }
                }
            }
            if !progress {
                return Ok(());
            }
        }
    }

    /// Maps a theory conflict core to a learned CNF conflict clause `¬⋀core` (every
    /// literal currently false, so it is the falsified clause to analyze): the
    /// disjunction of the negated core literals, each over the matching atom variable.
    fn theory_conflict_clause(core: &[TheoryLit]) -> Vec<Lit> {
        core.iter()
            .map(|l| Lit {
                var: l.atom,
                positive: !l.value,
            })
            .collect()
    }

    /// The reason clause for a theory propagation `reason ⊨ lit`, namely
    /// `¬(reason) ∨ lit`: each reason literal contributes its negation, plus the
    /// propagated literal. Once every reason literal is asserted, this clause is unit
    /// and forces `lit` — the invariant [`Self::analyze_conflict`] relies on.
    fn theory_reason_clause(reason: &[TheoryLit], lit: TheoryLit) -> Vec<Lit> {
        let mut clause: Vec<Lit> = reason
            .iter()
            .map(|l| Lit {
                var: l.atom,
                positive: !l.value,
            })
            .collect();
        clause.push(Lit {
            var: lit.atom,
            positive: lit.value,
        });
        clause
    }

    /// 1-UIP conflict analysis: resolves the falsified `conflict` clause against the
    /// reason clauses of current-decision-level literals (newest-first on the trail)
    /// until a single current-level literal — the first UIP — remains. Returns the
    /// asserting clause (the UIP literal at index 0, the lower-level literals after
    /// it), the backjump level (the second-highest decision level among the clause's
    /// literals, `0` if it has none), and whether the clause is a pure **theory
    /// lemma** — derived by resolving only theory clauses (the seed conflict and
    /// every resolved reason were theory clauses), so it is entailed by the theory
    /// alone. A mirror of `axeyum_cnf::proof_sat`'s `analyze`, without the
    /// VSIDS/LBD/minimization machinery (kept deliberately minimal for the online
    /// theory loop).
    fn analyze_conflict(&self, conflict: &[Lit], seed_is_theory: bool) -> (Vec<Lit>, usize, bool) {
        let mut seen = vec![false; self.var_count];
        let mut lower: Vec<Lit> = Vec::new();
        let mut path_count = 0_usize;
        let mut pivot: Option<usize> = None;
        let mut index = self.trail.len();
        let current = self.decision_level;
        let mut all_theory = seed_is_theory;
        // Seed the worklist with the falsified conflict clause; afterwards each
        // iteration resolves against the popped literal's reason clause.
        let mut clause: Vec<Lit> = conflict.to_vec();

        loop {
            for lit in &clause {
                let v = lit.var;
                if Some(v) == pivot || seen[v] || self.level[v] == 0 {
                    continue;
                }
                seen[v] = true;
                if self.level[v] >= current {
                    path_count += 1;
                } else {
                    lower.push(*lit);
                }
            }

            // Walk the trail newest-first for the next seen variable.
            let mut found = false;
            while index > 0 {
                index -= 1;
                if seen[self.trail[index].0] {
                    found = true;
                    break;
                }
            }
            if !found {
                // The conflict is implied at level 0: the empty asserting clause.
                return (Vec::new(), 0, all_theory);
            }

            let var = self.trail[index].0;
            seen[var] = false;
            path_count -= 1;
            pivot = Some(var);

            if path_count == 0 {
                // `var` is the 1-UIP. The asserting literal is the negation of its
                // trail polarity (the clause forces it the opposite way after the
                // backjump).
                let mut learned = Vec::with_capacity(lower.len() + 1);
                learned.push(self.true_literal(var).negate());
                learned.extend(lower);
                let backjump = Self::backjump_level(&self.level, &learned);
                return (learned, backjump, all_theory);
            }

            // Resolve against the reason clause of the next current-level literal;
            // the result is a theory lemma only if that reason is also a theory
            // clause.
            all_theory = all_theory && self.reason_theory[var];
            clause.clone_from(
                self.reason[var]
                    .as_ref()
                    .expect("a current-level implied literal has a reason clause"),
            );
        }
    }

    /// The backjump level of an asserting clause: the second-highest decision level
    /// among its literals (the asserting literal at index 0 sits at the highest
    /// level), or `0` for a unit asserting clause.
    fn backjump_level(level: &[usize], learned: &[Lit]) -> usize {
        learned
            .iter()
            .skip(1)
            .map(|lit| level[lit.var])
            .max()
            .unwrap_or(0)
    }

    /// Backjumps to `target_level`: pops every trail entry strictly above it,
    /// unassigning each variable and popping the theory **once per decision crossed**
    /// (the theory was pushed once per decision, so this keeps the push/pop stack in
    /// lockstep).
    fn backjump_to(&mut self, theory: &mut EufTheory, target_level: usize) {
        while let Some(&(var, _, _)) = self.trail.last() {
            if self.level[var] <= target_level {
                break;
            }
            let (var, _, cause) = self.trail.pop().expect("non-empty trail");
            self.value[var] = None;
            self.reason[var] = None;
            self.reason_theory[var] = false;
            if cause == Cause::Decision {
                theory.pop();
            }
        }
        self.decision_level = target_level;
    }

    /// The lowest-index unassigned variable, or `None` when the assignment is total.
    fn pick_unassigned(&self) -> Option<usize> {
        (0..self.var_count).find(|&v| self.value[v].is_none())
    }

    /// Runs the DPLL(T) search. Returns `true` iff the skeleton is UNSAT under the
    /// theory (a proof of UNSAT), `false` on a Boolean- and theory-consistent total
    /// assignment.
    fn solve(&mut self, theory: &mut EufTheory) -> bool {
        loop {
            match self.propagate(theory) {
                Ok(()) => {}
                Err(conflict) => {
                    if !self.learn_and_backjump(theory, &conflict) {
                        return true; // exhausted under a conflict: UNSAT
                    }
                    continue;
                }
            }
            match self.pick_unassigned() {
                None => return false, // total, consistent assignment: not UNSAT
                Some(var) => {
                    self.decision_level += 1;
                    theory.push();
                    if let Err(core) = self.assign(theory, var, true, Cause::Decision, None, false)
                    {
                        let conflict = Conflict {
                            clause: Self::theory_conflict_clause(&core),
                            is_theory: true,
                        };
                        if !self.learn_and_backjump(theory, &conflict) {
                            return true;
                        }
                    }
                }
            }
        }
    }

    /// Unit propagation interleaved with theory propagation to a joint fixpoint.
    fn propagate(&mut self, theory: &mut EufTheory) -> Result<(), Conflict> {
        loop {
            self.unit_propagate(theory)?;
            let before = self.trail.len();
            self.theory_propagate(theory)?;
            if self.trail.len() == before {
                return Ok(());
            }
        }
    }

    /// Handles a conflict by 1-UIP analysis: learns the asserting clause, jumps
    /// non-chronologically to the backjump level, and enqueues the UIP literal as an
    /// implied assignment with the learned clause as its reason. `false` when the
    /// conflict is implied at level 0 (UNSAT) — there is nothing to assert.
    fn learn_and_backjump(&mut self, theory: &mut EufTheory, conflict: &Conflict) -> bool {
        let (learned, backjump, is_theory_lemma) =
            self.analyze_conflict(&conflict.clause, conflict.is_theory);
        #[cfg(test)]
        {
            self.diag.analyze_fires += 1;
            self.diag.conflict_len_total +=
                u64::try_from(conflict.clause.len()).expect("clause length fits u64");
        }
        if learned.is_empty() {
            return false; // exhausted: UNSAT
        }
        #[cfg(test)]
        {
            // Only non-empty learned clauses are stored in `clauses`; keep the
            // length-total and lemma-flag streams aligned with that storage.
            self.diag.learned_len_total +=
                u64::try_from(learned.len()).expect("clause length fits u64");
            self.diag.lemma_flags.push(is_theory_lemma);
        }
        self.backjump_to(theory, backjump);
        let uip = learned[0];
        let reason = if learned.len() == 1 {
            None
        } else {
            Some(learned.clone())
        };
        self.clauses.push(learned);
        // Enqueue the UIP literal. At the backjump level its theory assertion is
        // consistent (the asserting clause is an entailed resolvent), but a *theory*
        // conflict can still surface here — re-analyze that conflict. The learned
        // clause is the UIP's reason, a theory clause iff it is a theory lemma.
        match self.assign(
            theory,
            uip.var,
            uip.positive,
            Cause::Implied,
            reason,
            is_theory_lemma,
        ) {
            Ok(()) => true,
            Err(core) => self.learn_and_backjump(
                theory,
                &Conflict {
                    clause: Self::theory_conflict_clause(&core),
                    is_theory: true,
                },
            ),
        }
    }
}

/// Test-only diagnostic run of the online EUF driver over `assertions`: returns the
/// registered equality-atom terms, the atom count, the learned 1-UIP asserting
/// clauses, the per-clause theory-lemma flags, and the fires/length diagnostics.
/// Mirrors the setup of [`solve_qf_uf_online`]. Used by the in-source soundness test
/// to confirm each learned theory-lemma clause is entailed (its negation is
/// congruence-UNSAT) and that 1-UIP fired and shrank the learned clauses below the
/// full conflict cores.
#[cfg(test)]
struct OnlineDiag {
    atom_terms: Vec<TermId>,
    atom_count: usize,
    learned: Vec<Vec<Lit>>,
    lemma_flags: Vec<bool>,
    analyze_fires: usize,
    learned_len_total: u64,
    conflict_len_total: u64,
}

#[cfg(test)]
fn run_online_diag(arena: &TermArena, assertions: &[TermId]) -> Option<OnlineDiag> {
    let mut atom_terms: Vec<TermId> = Vec::new();
    let mut seen = HashSet::new();
    for &a in assertions {
        collect_eq_atoms(arena, a, &mut atom_terms, &mut seen);
    }
    if atom_terms.is_empty() {
        return None;
    }
    let mut enc = Encoder::new(&atom_terms);
    let mut clauses: Vec<Vec<Lit>> = Vec::new();
    for &assertion in assertions {
        let top = enc.encode(arena, assertion, &mut clauses)?;
        clauses.push(vec![Lit {
            var: top,
            positive: true,
        }]);
    }
    let atom_count = atom_terms.len();
    let mut theory = EufTheory::new(arena, &atom_terms);
    let mut solver = Dpll::new(enc.var_count, atom_count, clauses);
    let _ = solver.solve(&mut theory);
    let learned = solver.clauses[solver.diag.initial_clauses..].to_vec();
    debug_assert_eq!(
        learned.len(),
        solver.diag.lemma_flags.len(),
        "one lemma flag per stored learned clause"
    );
    Some(OnlineDiag {
        atom_terms,
        atom_count,
        learned,
        lemma_flags: solver.diag.lemma_flags,
        analyze_fires: solver.diag.analyze_fires,
        learned_len_total: solver.diag.learned_len_total,
        conflict_len_total: solver.diag.conflict_len_total,
    })
}

/// An equality/disequality atom between two e-nodes, tagged with the original
/// assertion it came from.
struct Atom {
    a: ENodeId,
    b: ENodeId,
    origin: TermId,
}

/// Builds e-nodes for terms and assigns each symbol/function/constant a distinct
/// `decl`, so the e-graph's congruence matches the terms' structure.
struct Bridge {
    egraph: EGraph,
    term_to_node: HashMap<TermId, ENodeId>,
    decls: HashMap<DeclKey, u32>,
    /// Literal-constant e-nodes (kept pairwise distinct).
    constants: Vec<ENodeId>,
    /// Declaration ids already registered in `constants`. Registration is
    /// per-declaration (one entry per literal value): a later lookup of the
    /// same constant can return a merge-moved root id, and pushing that root
    /// as a second "distinct" constant would fabricate a conflict.
    constant_decls: HashSet<u32>,
    /// The distinguished `true` e-node backing Boolean predicate atoms, once
    /// created (see [`Bridge::true_node`]). Tracked so model construction can
    /// pin its class to the value `true` even when no genuine `BoolConst(true)`
    /// term maps into the class.
    bool_true: Option<ENodeId>,
    next_decl: u32,
}

/// What a `decl` identifies: a symbol, an uninterpreted function, an interpreted
/// operator (treated uninterpreted), or a literal constant value.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum DeclKey {
    Symbol(usize),
    Op(String),
    Const(String),
}

/// The congruence sides registered for one EUF theory atom, or `None` for a
/// shape congruence ignores. An equality atom `(= s t)` registers its two
/// sides. A **Boolean predicate application** `p(args)` registers as the
/// equation `p(args) = true` against the bridge's distinguished `true`
/// constant node: asserting it true merges the application with `true` (so
/// congruent applications propagate their truth), asserting it false records
/// the disequality, and a conflict (`p(a)` true, `p(b)` false, `a = b`) is an
/// ordinary congruent-disequality conflict over the same `EGraph::explain`
/// machinery equality atoms already rely on — no new inference surface.
fn euf_atom_sides(
    bridge: &mut Bridge,
    arena: &TermArena,
    atom_term: TermId,
) -> Option<(ENodeId, ENodeId)> {
    match arena.node(atom_term) {
        TermNode::App { op: Op::Eq, args } if args.len() == 2 => {
            let (l, r) = (args[0], args[1]);
            let a = bridge.node(arena, l);
            let b = bridge.node(arena, r);
            Some((a, b))
        }
        TermNode::App {
            op: Op::Apply(_), ..
        } if arena.sort_of(atom_term) == Sort::Bool => {
            let application = bridge.node(arena, atom_term);
            let true_node = bridge.true_node();
            Some((application, true_node))
        }
        _ => None,
    }
}

impl Bridge {
    fn new() -> Self {
        Self {
            egraph: EGraph::new(),
            term_to_node: HashMap::new(),
            decls: HashMap::new(),
            constants: Vec::new(),
            constant_decls: HashSet::new(),
            bool_true: None,
            next_decl: 0,
        }
    }

    /// The distinguished e-node for the literal `true`. It shares its
    /// `DeclKey` with any genuine `BoolConst(true)` term, so both name one
    /// hash-consed node, and it is registered as a literal constant so merging
    /// it with `false` (or any other constant) is a conflict.
    fn true_node(&mut self) -> ENodeId {
        if let Some(node) = self.bool_true {
            return node;
        }
        let key = DeclKey::Const(format!("{:?}", TermNode::BoolConst(true)));
        let decl = self.decl(key);
        let node = self.egraph.add(decl, &[]);
        if self.constant_decls.insert(decl) {
            self.constants.push(node);
        }
        self.bool_true = Some(node);
        node
    }

    /// A stable `decl` id for `key`.
    fn decl(&mut self, key: DeclKey) -> u32 {
        if let Some(&d) = self.decls.get(&key) {
            return d;
        }
        let d = self.next_decl;
        self.next_decl += 1;
        self.decls.insert(key, d);
        d
    }

    /// The e-node for `term`, creating it (and its subterms) on first use.
    ///
    /// # Why this is an explicit worklist and not native recursion
    ///
    /// The walk's depth is the term DAG's *depth*, so a deep operand spine — a
    /// `(store (store (store a i v) …) …)` chain, or any left-associated n-ary
    /// operator the SMT-LIB front door reproduces verbatim — overflowed the
    /// stack and **aborted** the process, which is strictly worse than an
    /// `unknown`: the solver cannot report a first-class `unknown` and a harness
    /// reads the exit as a crash (the failure mode fixed in `fcc8760d`).
    /// `term_to_node` is the memo, so the walk stays linear in DAG size, and the
    /// post-order `decl` assignment order is unchanged.
    fn node(&mut self, arena: &TermArena, term: TermId) -> ENodeId {
        enum Step {
            Enter(TermId),
            Build(TermId),
        }
        let mut work = vec![Step::Enter(term)];
        while let Some(step) = work.pop() {
            let (t, n) = match step {
                Step::Enter(t) => {
                    if self.term_to_node.contains_key(&t) {
                        continue;
                    }
                    match arena.node(t) {
                        TermNode::Symbol(s) => {
                            let decl = self.decl(DeclKey::Symbol(s.index()));
                            (t, self.egraph.add(decl, &[]))
                        }
                        TermNode::BoolConst(_)
                        | TermNode::BvConst { .. }
                        | TermNode::WideBvConst(_)
                        | TermNode::IntConst(_)
                        | TermNode::WideIntConst(_)
                        | TermNode::RealConst(_) => {
                            // Each distinct literal value is a distinct constant node.
                            let key = DeclKey::Const(format!("{:?}", arena.node(t)));
                            let decl = self.decl(key);
                            let node = self.egraph.add(decl, &[]);
                            if self.constant_decls.insert(decl) {
                                self.constants.push(node);
                            }
                            (t, node)
                        }
                        TermNode::App { args, .. } => {
                            // `Build(t)` sits *below* its children, so every
                            // operand is in `term_to_node` by the time it pops,
                            // and `decl` ids are still assigned post-order.
                            let args = args.clone();
                            work.push(Step::Build(t));
                            work.extend(args.iter().rev().map(|&a| Step::Enter(a)));
                            continue;
                        }
                    }
                }
                Step::Build(t) => {
                    if self.term_to_node.contains_key(&t) {
                        continue;
                    }
                    let TermNode::App { op, args } = arena.node(t) else {
                        unreachable!("Build is only pushed for App nodes")
                    };
                    let key = DeclKey::Op(format!("{op:?}"));
                    let child_nodes: Vec<ENodeId> =
                        args.iter().map(|a| self.term_to_node[a]).collect();
                    let decl = self.decl(key);
                    (t, self.egraph.add(decl, &child_nodes))
                }
            };
            self.term_to_node.insert(t, n);
        }
        self.term_to_node[&term]
    }

    /// Collects definite eq/diseq atoms reachable from `term` asserted with
    /// `polarity`, descending through Boolean connectives where it is sound.
    fn collect(
        &mut self,
        arena: &TermArena,
        term: TermId,
        polarity: bool,
        origin_term: TermId,
        eqs: &mut Vec<Atom>,
        diseqs: &mut Vec<Atom>,
    ) {
        if let TermNode::App { op, args } = arena.node(term) {
            match op {
                Op::Eq if args.len() == 2 => {
                    let (l, r) = (args[0], args[1]);
                    let a = self.node(arena, l);
                    let b = self.node(arena, r);
                    let atom = Atom {
                        a,
                        b,
                        origin: origin_term,
                    };
                    if polarity {
                        eqs.push(atom);
                    } else {
                        diseqs.push(atom);
                    }
                }
                Op::BoolNot if args.len() == 1 => {
                    let inner = args[0];
                    self.collect(arena, inner, !polarity, origin_term, eqs, diseqs);
                }
                Op::BoolAnd if polarity => {
                    let children = args.clone();
                    for &a in &children {
                        self.collect(arena, a, true, origin_term, eqs, diseqs);
                    }
                }
                Op::BoolOr if !polarity => {
                    // ¬(a ∨ b) ≡ ¬a ∧ ¬b.
                    let children = args.clone();
                    for &a in &children {
                        self.collect(arena, a, false, origin_term, eqs, diseqs);
                    }
                }
                _ => {}
            }
        }
    }

    /// The first asserted disequality whose sides became congruent.
    fn first_diseq_conflict(&self, eqs: &[Atom], diseqs: &[Atom]) -> Option<EufConflict> {
        for d in diseqs {
            if self.egraph.equal(d.a, d.b) {
                return Some(self.build_conflict(eqs, d.a, d.b, Some(d.origin)));
            }
        }
        None
    }

    /// The first pair of distinct literal constants that became congruent.
    fn first_constant_conflict(&self, eqs: &[Atom]) -> Option<EufConflict> {
        for i in 0..self.constants.len() {
            for j in (i + 1)..self.constants.len() {
                let (ci, cj) = (self.constants[i], self.constants[j]);
                if self.egraph.equal(ci, cj) {
                    return Some(self.build_conflict(eqs, ci, cj, None));
                }
            }
        }
        None
    }

    /// Builds and independently re-checks the conflict that `a` and `b` are forced
    /// equal: the core is the originating assertions of the equalities in the
    /// explanation plus (for a disequality conflict) the disequality's assertion.
    fn build_conflict(
        &self,
        eqs: &[Atom],
        a: ENodeId,
        b: ENodeId,
        diseq_origin: Option<TermId>,
    ) -> EufConflict {
        let reasons = self.egraph.explain(a, b);
        let premises: Vec<(ENodeId, ENodeId)> = reasons
            .iter()
            .map(|&r| (eqs[r as usize].a, eqs[r as usize].b))
            .collect();
        assert!(
            check_congruence(&self.egraph, &premises, a, b),
            "congruence conflict failed the independent checker (soundness bug)"
        );
        let mut core: Vec<TermId> = reasons.iter().map(|&r| eqs[r as usize].origin).collect();
        if let Some(origin) = diseq_origin {
            core.push(origin);
        }
        core.sort_by_key(|t| t.index());
        core.dedup();
        EufConflict { core }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use axeyum_ir::{Sort, TermArena};

    /// A deep term spine must not blow the stack when it enters the e-graph.
    ///
    /// `Bridge::node` interns a term and *all* its subterms, so its walk depth is
    /// the term DAG's depth — which an SMT-LIB source controls directly with a
    /// `(store (store (store a i v) …) …)` chain or any left-associated n-ary
    /// operator. A natively recursive walk aborts the process with a stack
    /// overflow instead of letting the solver report a first-class `unknown`, so
    /// a regression aborts the test binary rather than failing quietly.
    #[test]
    fn bridge_node_survives_a_deep_term_spine() {
        const DEPTH: usize = 100_000;
        let mut arena = TermArena::new();
        let x = arena
            .declare("deep_bx", Sort::BitVec(8))
            .expect("declare x");
        let mut acc = arena.var(x);
        let one = arena.bv_const(8, 1).expect("const");
        for _ in 0..DEPTH {
            acc = arena.bv_add(acc, one).expect("bvadd");
        }

        let mut bridge = Bridge::new();
        let node = bridge.node(&arena, acc);
        // Interning is memoized: a second pass is a lookup, not a rebuild.
        assert_eq!(bridge.node(&arena, acc), node);
        // Every distinct subterm on the spine has its own e-node.
        assert!(bridge.term_to_node.len() >= DEPTH);
    }

    /// Whether the conjunction of equality literals `lits` (each `(atom_term, value)`,
    /// `value=true` meaning the equality holds, `false` a disequality) is UNSAT by
    /// congruence: asserts them into a fresh [`EufTheory`] and reports whether any
    /// assertion conflicts. The independent EUF oracle for the learned-clause gate.
    fn congruence_unsat(arena: &TermArena, atom_terms: &[TermId], lits: &[(usize, bool)]) -> bool {
        let mut theory = EufTheory::new(arena, atom_terms);
        for &(atom, value) in lits {
            if theory.assert(atom, value).is_err() {
                return true;
            }
        }
        false
    }

    /// SOUNDNESS gate for **1-UIP theory-conflict learning** (the EUF mirror): over
    /// two deterministic UNSAT families (a pigeonhole family that forces deep,
    /// multi-level branching, and a transitivity-chain family whose theory
    /// propagation makes 1-UIP resolution strictly shorten the clause), drive the
    /// online driver and, for EVERY learned asserting clause that is a pure theory
    /// lemma over atom-only literals, independently verify with the trusted
    /// congruence checker that the clause is *entailed* — i.e. `¬clause` (every
    /// literal asserted at its falsifying polarity) is congruence-UNSAT. A learned
    /// clause that isn't implied is a hard failure (an unsound lemma would corrupt
    /// the search). Also proves the 1-UIP path FIRES and that learned clauses are
    /// strictly SHORTER on average than the full `¬⋀core` conflict clauses the old
    /// chronological scheme learned.
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn learned_clauses_are_entailed_and_shorter() {
        let mut fires_total = 0_usize;
        let mut learned_len_total = 0_u64;
        let mut conflict_len_total = 0_u64;
        let mut clauses_checked = 0_usize;

        // Accumulates the diagnostics and re-validates every theory-lemma clause.
        let mut absorb = |arena: &TermArena, assertions: &[TermId]| {
            let Some(diag) = run_online_diag(arena, assertions) else {
                return;
            };
            fires_total += diag.analyze_fires;
            learned_len_total += diag.learned_len_total;
            conflict_len_total += diag.conflict_len_total;
            for (clause, &is_lemma) in diag.learned.iter().zip(&diag.lemma_flags) {
                // Only PURE THEORY LEMMAS are entailed by the theory alone — a 1-UIP
                // clause that resolved through Boolean input clauses is entailed by
                // formula+theory, not the theory. Restrict to atom-only lemma clauses.
                if !is_lemma || clause.iter().any(|l| l.var >= diag.atom_count) {
                    continue;
                }
                // ¬clause: every clause literal falsified (atom `var` at `!positive`)
                // must be congruence-UNSAT.
                let neg: Vec<(usize, bool)> = clause.iter().map(|l| (l.var, !l.positive)).collect();
                assert!(
                    congruence_unsat(arena, &diag.atom_terms, &neg),
                    "UNSOUND LEARNED CLAUSE: ¬clause is congruence-SAT\nclause={clause:?}\n\
                     assertions={assertions:?}"
                );
                clauses_checked += 1;
            }
        };

        // (1) A transitivity-resolution family whose conflict CORE is longer than its
        // 1-UIP asserting clause: chain equalities x0=x1, …, x_{m-1}=xm are unit
        // facts that theory-PROPAGATE x0=xm; a disjunction then forces a decision that
        // collides with x0=xm. Analyzing the conflict resolves through the propagated
        // literal's reason (the whole chain) — but the 1-UIP clause keeps only the
        // single decision literal, strictly shorter than the full chain core.
        for m in 3..7usize {
            let mut arena = TermArena::new();
            let xs: Vec<TermId> = (0..=m)
                .map(|i| arena.bv_var(&format!("x{i}"), 8).unwrap())
                .collect();
            // Unit chain x_{i} = x_{i+1}.
            let mut assertions: Vec<TermId> = (0..m)
                .map(|i| arena.eq(xs[i], xs[i + 1]).unwrap())
                .collect();
            // The collision atom x0 = xm, and a disjunction forcing it false while
            // another (independently false) literal is the only alternative, so the
            // search must set x0 ≠ xm and conflict against the propagated x0 = xm.
            let x0_xm = arena.eq(xs[0], xs[m]).unwrap();
            let ne_x0_xm = arena.not(x0_xm).unwrap();
            let extra = arena.eq(xs[0], xs[1]).unwrap(); // already forced true
            let ne_extra = arena.not(extra).unwrap();
            // (x0 ≠ xm ∨ ¬extra): with extra forced true, this forces x0 ≠ xm, which
            // congruence refutes — a deep theory conflict resolving the chain.
            let disj = arena.or(ne_x0_xm, ne_extra).unwrap();
            assertions.push(disj);
            absorb(&arena, &assertions);
        }

        // (2) A parametric **pigeonhole** UNSAT family that guarantees deep,
        // multi-level theory conflicts (so the loop learns NON-empty 1-UIP asserting
        // clauses): n pigeons each forced (by a disjunction) to equal one of k < n
        // distinct holes, with the holes pairwise distinct literal constants. The
        // search must branch on the per-pigeon hole choices and refute every
        // assignment by a congruence collision, exercising real backjump learning.
        for shape in 0..120_u64 {
            let n = 3 + usize::try_from(shape % 3).unwrap(); // 3..=5 pigeons
            let k = n - 1 - usize::try_from((shape / 3) % 2).unwrap(); // k = n-1 or n-2
            let mut arena = TermArena::new();
            let holes: Vec<TermId> = (0..k)
                .map(|h| arena.bv_const(8, u128::try_from(h).unwrap()).unwrap())
                .collect();
            let pigeons: Vec<TermId> = (0..n)
                .map(|p| arena.bv_var(&format!("p{p}"), 8).unwrap())
                .collect();
            // Each pigeon p: (p = hole0 ∨ p = hole1 ∨ … ∨ p = hole_{k-1}).
            let assertions: Vec<TermId> = pigeons
                .iter()
                .map(|&p| {
                    let mut disj: Option<TermId> = None;
                    for &h in &holes {
                        let eq = arena.eq(p, h).unwrap();
                        disj = Some(match disj {
                            None => eq,
                            Some(acc) => arena.or(acc, eq).unwrap(),
                        });
                    }
                    disj.expect("k >= 1")
                })
                .collect();
            absorb(&arena, &assertions);
        }

        eprintln!(
            "EUF 1-UIP gate: fires={fires_total}, clauses_checked={clauses_checked}, \
             learned_len_total={learned_len_total}, conflict_len_total={conflict_len_total}"
        );
        assert!(fires_total > 50, "1-UIP analysis never meaningfully fired");
        assert!(
            clauses_checked > 20,
            "too few learned clauses entailment-checked ({clauses_checked})"
        );
        // The improvement metric: 1-UIP asserting clauses are strictly SHORTER on
        // average than the full `¬⋀core` conflict clauses — the transitivity family's
        // chain-resolution conflicts contribute clauses strictly below their cores
        // (the pigeonhole family's direct constant collisions contribute equal-length
        // clauses), so the sum is strictly less overall.
        assert!(
            learned_len_total < conflict_len_total,
            "learned clauses not shorter on average ({learned_len_total} vs {conflict_len_total})"
        );
    }

    #[test]
    #[allow(clippy::many_single_char_names)]
    fn online_euf_detects_congruence_conflict_and_explains_it() {
        // Atoms: 0: a=b, 1: f(a)=f(b). Assert a=b true, f(a)=f(b) false.
        // Congruence forces f(a)=f(b), contradicting the disequality. The conflict
        // core must name atom 0 (true) and atom 1 (false) — the minimal lemma.
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let f = arena.declare_fun("f", &[sort], sort).unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let fb = arena.apply(f, &[b]).unwrap();
        let a_eq_b = arena.eq(a, b).unwrap();
        let fa_eq_fb = arena.eq(fa, fb).unwrap();

        let mut theory = EufTheory::new(&arena, &[a_eq_b, fa_eq_fb]);
        assert!(theory.assert(0, true).is_ok());
        let conflict = theory.assert(1, false).expect_err("congruence conflict");
        assert!(conflict.contains(&TheoryLit {
            atom: 0,
            value: true
        }));
        assert!(conflict.contains(&TheoryLit {
            atom: 1,
            value: false
        }));
    }

    #[test]
    fn online_euf_backtracks_a_merge_on_pop() {
        // After a=b is asserted and then popped, a≠b must no longer conflict —
        // the e-graph merge was undone in lockstep with the search.
        let mut arena = TermArena::new();
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let a_eq_b = arena.eq(a, b).unwrap();

        let mut theory = EufTheory::new(&arena, &[a_eq_b]);
        theory.push();
        assert!(theory.assert(0, true).is_ok());
        theory.pop();
        // a=b is gone; asserting a≠b (atom 0 false) is now consistent.
        assert!(theory.assert(0, false).is_ok());
    }

    #[test]
    fn online_euf_dynamic_atom_persists_while_assignment_backtracks() {
        let mut arena = TermArena::new();
        let a = arena.bv_var("dynamic_atom_a", 8).unwrap();
        let b = arena.bv_var("dynamic_atom_b", 8).unwrap();
        let a_eq_b = arena.eq(a, b).unwrap();

        let mut theory = EufTheory::new_with_observed_terms(&arena, &[], &[a, b]);
        theory.push();
        assert_eq!(
            theory.add_atom_over_observed_terms(&arena, a_eq_b).unwrap(),
            0
        );
        assert!(theory.assert(0, true).is_ok());
        theory.pop();

        assert!(
            theory.assert(0, false).is_ok(),
            "the dynamic atom must survive while its scoped merge is undone"
        );
    }

    #[test]
    fn online_euf_root_atom_rejects_scopes_and_survives_later_backtracking() {
        let mut arena = TermArena::new();
        let a = arena.bv_var("root_dynamic_atom_a", 8).unwrap();
        let b = arena.bv_var("root_dynamic_atom_b", 8).unwrap();
        let a_eq_b = arena.eq(a, b).unwrap();
        let mut theory = EufTheory::new(&arena, &[]);

        theory.push();
        assert!(theory.add_atom_at_root(&arena, a_eq_b).is_err());
        theory.pop();
        assert_eq!(theory.add_atom_at_root(&arena, a_eq_b).unwrap(), 0);

        theory.push();
        assert!(theory.assert(0, true).is_ok());
        theory.pop();
        assert!(
            theory.assert(0, false).is_ok(),
            "root-appended atom must survive while its scoped merge rolls back"
        );
    }

    #[test]
    fn online_euf_detects_distinct_constant_collision() {
        // x = 1 ∧ x = 2 forces the distinct constants 1 and 2 into one class.
        let mut arena = TermArena::new();
        let x = arena.bv_var("x", 8).unwrap();
        let one = arena.bv_const(8, 1).unwrap();
        let two = arena.bv_const(8, 2).unwrap();
        let x_eq_1 = arena.eq(x, one).unwrap();
        let x_eq_2 = arena.eq(x, two).unwrap();

        let mut theory = EufTheory::new(&arena, &[x_eq_1, x_eq_2]);
        assert!(theory.assert(0, true).is_ok());
        let conflict = theory.assert(1, true).expect_err("1 = 2 is impossible");
        // Both equalities are needed to force the constant collision.
        assert!(conflict.contains(&TheoryLit {
            atom: 0,
            value: true
        }));
        assert!(conflict.contains(&TheoryLit {
            atom: 1,
            value: true
        }));
    }

    #[test]
    #[allow(clippy::many_single_char_names)]
    fn online_euf_propagates_entailed_equalities() {
        // Atoms: 0:a=b, 1:b=c, 2:a=c, 3:f(a)=f(c). Assert a=b and b=c. Congruence
        // then entails a=c (atom 2) and f(a)=f(c) (atom 3) — both unassigned — and
        // propagation must surface them with the equalities that force them.
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let c = arena.bv_var("c", 8).unwrap();
        let f = arena.declare_fun("f", &[sort], sort).unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let fc = arena.apply(f, &[c]).unwrap();
        let ab = arena.eq(a, b).unwrap();
        let bc = arena.eq(b, c).unwrap();
        let ac = arena.eq(a, c).unwrap();
        let fa_eq_fc = arena.eq(fa, fc).unwrap();

        let mut theory = EufTheory::new(&arena, &[ab, bc, ac, fa_eq_fc]);
        assert!(theory.propagate().is_empty(), "nothing entailed yet");
        assert!(theory.assert(0, true).is_ok());
        assert!(theory.assert(1, true).is_ok());

        let props = theory.propagate();
        let lits: Vec<TheoryLit> = props.iter().map(|p| p.lit).collect();
        assert!(
            lits.contains(&TheoryLit {
                atom: 2,
                value: true
            }),
            "a=c must be propagated"
        );
        assert!(
            lits.contains(&TheoryLit {
                atom: 3,
                value: true
            }),
            "f(a)=f(c) must be propagated by congruence"
        );
        // The already-asserted equalities are not re-propagated.
        assert!(!lits.contains(&TheoryLit {
            atom: 0,
            value: true
        }));
        // a=c is justified by exactly the two asserted equalities.
        let ac_prop = props.iter().find(|p| p.lit.atom == 2).unwrap();
        assert!(ac_prop.reason.contains(&TheoryLit {
            atom: 0,
            value: true
        }));
        assert!(ac_prop.reason.contains(&TheoryLit {
            atom: 1,
            value: true
        }));

        // After popping both asserts, nothing is entailed again.
        theory.push(); // (no-op marker so the asserts below pop cleanly in a real loop)
        theory.pop();
    }

    #[test]
    fn online_euf_propagation_retracts_on_backtrack() {
        // a=b entails f(a)=f(b); popping the a=b decision must retract that.
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let f = arena.declare_fun("f", &[sort], sort).unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let fb = arena.apply(f, &[b]).unwrap();
        let ab = arena.eq(a, b).unwrap();
        let fa_eq_fb = arena.eq(fa, fb).unwrap();

        let mut theory = EufTheory::new(&arena, &[ab, fa_eq_fb]);
        theory.push();
        assert!(theory.assert(0, true).is_ok());
        assert!(
            theory.propagate().iter().any(|p| p.lit
                == TheoryLit {
                    atom: 1,
                    value: true
                }),
            "f(a)=f(b) entailed while a=b holds"
        );
        theory.pop();
        assert!(
            theory.propagate().is_empty(),
            "entailment retracted once a=b is backtracked"
        );
    }

    #[test]
    fn online_euf_transitivity_conflict_core_is_complete() {
        // a=b, b=c, a≠c: the disequality conflict must cite both equalities.
        let mut arena = TermArena::new();
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let c = arena.bv_var("c", 8).unwrap();
        let ab = arena.eq(a, b).unwrap();
        let bc = arena.eq(b, c).unwrap();
        let ac = arena.eq(a, c).unwrap();

        let mut theory = EufTheory::new(&arena, &[ab, bc, ac]);
        assert!(theory.assert(0, true).is_ok()); // a=b
        assert!(theory.assert(1, true).is_ok()); // b=c
        let conflict = theory.assert(2, false).expect_err("a≠c after a=b=c"); // a≠c
        assert!(conflict.contains(&TheoryLit {
            atom: 0,
            value: true
        }));
        assert!(conflict.contains(&TheoryLit {
            atom: 1,
            value: true
        }));
        assert!(conflict.contains(&TheoryLit {
            atom: 2,
            value: false
        }));
    }

    #[test]
    fn congruence_contradiction_is_proven_unsat() {
        // a = b ∧ f(a) ≠ f(b): UNSAT by congruence.
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let f = arena.declare_fun("f", &[sort], sort).unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let fb = arena.apply(f, &[b]).unwrap();
        let a_eq_b = arena.eq(a, b).unwrap();
        let fa_eq_fb = arena.eq(fa, fb).unwrap();
        let fa_ne_fb = arena.not(fa_eq_fb).unwrap();

        let conflict = prove_unsat_by_congruence(&arena, &[a_eq_b, fa_ne_fb])
            .expect("a=b ∧ f(a)≠f(b) is UNSAT by congruence");
        assert!(conflict.core.contains(&a_eq_b));
        assert!(conflict.core.contains(&fa_ne_fb));
    }

    #[test]
    fn transitivity_chain_contradiction() {
        // a=b ∧ b=c ∧ a≠c is UNSAT; the core names the relevant assertions.
        let mut arena = TermArena::new();
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let c = arena.bv_var("c", 8).unwrap();
        let ab = arena.eq(a, b).unwrap();
        let bc = arena.eq(b, c).unwrap();
        let ac = arena.eq(a, c).unwrap();
        let a_ne_c = arena.not(ac).unwrap();

        let conflict =
            prove_unsat_by_congruence(&arena, &[ab, bc, a_ne_c]).expect("transitivity UNSAT");
        assert!(conflict.core.contains(&ab));
        assert!(conflict.core.contains(&bc));
        assert!(conflict.core.contains(&a_ne_c));
    }

    #[test]
    fn distinct_constants_force_unsat() {
        // x = 3 ∧ x = 5 is UNSAT because the literals 3 and 5 are kept distinct.
        let mut arena = TermArena::new();
        let x = arena.bv_var("x", 8).unwrap();
        let three = arena.bv_const(8, 3).unwrap();
        let five = arena.bv_const(8, 5).unwrap();
        let x3 = arena.eq(x, three).unwrap();
        let x5 = arena.eq(x, five).unwrap();

        let conflict = prove_unsat_by_congruence(&arena, &[x3, x5])
            .expect("x=3 ∧ x=5 contradicts constant distinctness");
        assert!(conflict.core.contains(&x3));
        assert!(conflict.core.contains(&x5));
    }

    #[test]
    fn consistent_assertions_are_not_claimed_unsat() {
        // a = b ∧ f(a) = f(b): consistent; the prover must not claim UNSAT.
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let f = arena.declare_fun("f", &[sort], sort).unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let fb = arena.apply(f, &[b]).unwrap();
        let ab = arena.eq(a, b).unwrap();
        let fa_eq_fb = arena.eq(fa, fb).unwrap();

        assert!(prove_unsat_by_congruence(&arena, &[ab, fa_eq_fb]).is_none());
    }

    #[test]
    fn lazy_loop_refutes_a_disjunction() {
        // (a=b ∨ a=c) ∧ a≠b ∧ a≠c is UNSAT: both disjuncts contradict a diseq.
        // The conjunctive prover cannot see this (the ∨); the lazy loop can.
        let mut arena = TermArena::new();
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let c = arena.bv_var("c", 8).unwrap();
        let ab = arena.eq(a, b).unwrap();
        let ac = arena.eq(a, c).unwrap();
        let ab_or_ac = arena.or(ab, ac).unwrap();
        let a_ne_b = arena.not(ab).unwrap();
        let a_ne_c = arena.not(ac).unwrap();

        // The conjunctive prover misses it (the disjunction is not a definite atom).
        assert!(prove_unsat_by_congruence(&arena, &[ab_or_ac, a_ne_b, a_ne_c]).is_none());
        // The lazy loop proves it.
        assert!(prove_unsat_lazy(&mut arena, &[ab_or_ac, a_ne_b, a_ne_c]));
    }

    #[test]
    #[allow(clippy::similar_names)]
    fn lazy_loop_refutes_transitive_disjunction_with_functions() {
        // f(a)=f(b) is forced by a=b; (a=b) ∧ (f(a)≠f(c) ∨ f(b)≠f(c)) ∧ f(a)=f(c)
        // ∧ f(b)=f(c): unsat once congruence makes f(a)=f(b).
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let c = arena.bv_var("c", 8).unwrap();
        let f = arena.declare_fun("f", &[sort], sort).unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let fb = arena.apply(f, &[b]).unwrap();
        let fc = arena.apply(f, &[c]).unwrap();
        let ab = arena.eq(a, b).unwrap();
        let fa_eq_fc0 = arena.eq(fa, fc).unwrap();
        let fa_ne_fc = arena.not(fa_eq_fc0).unwrap();
        let fb_eq_fc0 = arena.eq(fb, fc).unwrap();
        let fb_ne_fc = arena.not(fb_eq_fc0).unwrap();
        let disj = arena.or(fa_ne_fc, fb_ne_fc).unwrap();
        let fa_eq_fc = arena.eq(fa, fc).unwrap();
        let fb_eq_fc = arena.eq(fb, fc).unwrap();

        assert!(prove_unsat_lazy(
            &mut arena,
            &[ab, disj, fa_eq_fc, fb_eq_fc]
        ));
    }

    #[test]
    fn check_qf_uf_sat_model_replays() {
        // a=b ∧ f(a)=f(b): SAT; check_qf_uf must return a model that satisfies the
        // original assertions (the replay gate).
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let f = arena.declare_fun("f", &[sort], sort).unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let fb = arena.apply(f, &[b]).unwrap();
        let ab = arena.eq(a, b).unwrap();
        let fa_eq_fb = arena.eq(fa, fb).unwrap();
        let originals = [ab, fa_eq_fb];

        let CheckResult::Sat(model) = check_qf_uf(&mut arena, &originals) else {
            panic!("expected sat");
        };
        let assignment = model.to_assignment();
        for &asrt in &originals {
            assert_eq!(
                axeyum_ir::eval(&arena, asrt, &assignment).unwrap(),
                Value::Bool(true),
                "returned model must satisfy the original assertions"
            );
        }
    }

    #[test]
    #[allow(clippy::many_single_char_names)]
    fn check_qf_uf_decides_unsat_and_sat() {
        // UNSAT: a=b ∧ f(a)≠f(b).
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let f = arena.declare_fun("f", &[sort], sort).unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let fb = arena.apply(f, &[b]).unwrap();
        let ab = arena.eq(a, b).unwrap();
        let fa_eq_fb = arena.eq(fa, fb).unwrap();
        let fa_ne_fb = arena.not(fa_eq_fb).unwrap();
        assert_eq!(check_qf_uf(&mut arena, &[ab, fa_ne_fb]), CheckResult::Unsat);

        // SAT: a disequality alone (distinct values exist).
        let mut arena2 = TermArena::new();
        let x = arena2.bv_var("x", 8).unwrap();
        let y = arena2.bv_var("y", 8).unwrap();
        let xy = arena2.eq(x, y).unwrap();
        let x_ne_y = arena2.not(xy).unwrap();
        assert!(matches!(
            check_qf_uf(&mut arena2, &[x_ne_y]),
            CheckResult::Sat(_)
        ));
    }

    #[test]
    fn lazy_loop_does_not_claim_satisfiable_unsat() {
        // (a=b ∨ a=c): satisfiable; the lazy loop must not claim UNSAT.
        let mut arena = TermArena::new();
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let c = arena.bv_var("c", 8).unwrap();
        let ab = arena.eq(a, b).unwrap();
        let ac = arena.eq(a, c).unwrap();
        let disj = arena.or(ab, ac).unwrap();
        assert!(!prove_unsat_lazy(&mut arena, &[disj]));
    }

    #[test]
    fn conjunction_is_traversed() {
        // (a=b ∧ f(a)≠f(b)) as a single conjunctive assertion is still UNSAT.
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let f = arena.declare_fun("f", &[sort], sort).unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let fb = arena.apply(f, &[b]).unwrap();
        let ab = arena.eq(a, b).unwrap();
        let fa_eq_fb = arena.eq(fa, fb).unwrap();
        let fa_ne_fb = arena.not(fa_eq_fb).unwrap();
        let conj = arena.and(ab, fa_ne_fb).unwrap();

        assert!(prove_unsat_by_congruence(&arena, &[conj]).is_some());
    }

    #[test]
    #[allow(clippy::many_single_char_names)]
    fn prove_unsat_qf_uf_online_refutes_a_disjunction() {
        // (a=b ∨ a=c) ∧ a≠b ∧ a≠c is UNSAT; the online loop must prove it.
        let mut arena = TermArena::new();
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let c = arena.bv_var("c", 8).unwrap();
        let ab = arena.eq(a, b).unwrap();
        let ac = arena.eq(a, c).unwrap();
        let ab_or_ac = arena.or(ab, ac).unwrap();
        let a_ne_b = arena.not(ab).unwrap();
        let a_ne_c = arena.not(ac).unwrap();

        assert!(prove_unsat_qf_uf_online(
            &mut arena,
            &[ab_or_ac, a_ne_b, a_ne_c]
        ));
    }

    #[test]
    #[allow(clippy::many_single_char_names)]
    fn prove_unsat_qf_uf_online_refutes_transitivity() {
        // a=b ∧ b=c ∧ a≠c is UNSAT.
        let mut arena = TermArena::new();
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let c = arena.bv_var("c", 8).unwrap();
        let ab = arena.eq(a, b).unwrap();
        let bc = arena.eq(b, c).unwrap();
        let ac = arena.eq(a, c).unwrap();
        let a_ne_c = arena.not(ac).unwrap();

        assert!(prove_unsat_qf_uf_online(&mut arena, &[ab, bc, a_ne_c]));
    }

    #[test]
    #[allow(clippy::many_single_char_names)]
    fn prove_unsat_qf_uf_online_refutes_congruence() {
        // a=b ∧ f(a)≠f(b) is UNSAT by congruence.
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let f = arena.declare_fun("f", &[sort], sort).unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let fb = arena.apply(f, &[b]).unwrap();
        let ab = arena.eq(a, b).unwrap();
        let fa_eq_fb = arena.eq(fa, fb).unwrap();
        let fa_ne_fb = arena.not(fa_eq_fb).unwrap();

        assert!(prove_unsat_qf_uf_online(&mut arena, &[ab, fa_ne_fb]));
    }

    #[test]
    #[allow(clippy::many_single_char_names)]
    fn prove_unsat_qf_uf_online_does_not_claim_satisfiable_unsat() {
        // (a=b ∨ c=d) with nothing else is SAT; the online loop must return false.
        let mut arena = TermArena::new();
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let c = arena.bv_var("c", 8).unwrap();
        let d = arena.bv_var("d", 8).unwrap();
        let ab = arena.eq(a, b).unwrap();
        let cd = arena.eq(c, d).unwrap();
        let disj = arena.or(ab, cd).unwrap();

        assert!(!prove_unsat_qf_uf_online(&mut arena, &[disj]));
    }

    #[test]
    #[allow(clippy::many_single_char_names)]
    fn prove_unsat_qf_uf_online_matches_lazy_differential() {
        // ~50 small random QF_UF formulas: the online loop and the offline lazy
        // loop share the same uninterpreted abstraction, so they must agree on the
        // boolean verdict for every formula. Deterministic LCG, no `rand` crate.
        let mut rng: u64 = 0x9E37_79B9_7F4A_7C15;
        // Returns a 31-bit value; `u32 -> usize` is lossless on every target.
        let next = |rng: &mut u64| -> usize {
            *rng = rng
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            u32::try_from((*rng >> 33) & 0x7FFF_FFFF).expect("31-bit value fits u32") as usize
        };

        let mut agree = 0;
        let mut proved = 0;
        let rounds = 500;
        for _ in 0..rounds {
            // Fresh arena per formula keeps atom numbering clean across runs.
            let mut arena = TermArena::new();
            let sort = Sort::BitVec(8);
            let consts: Vec<TermId> = ["a", "b", "c", "d"]
                .iter()
                .map(|n| arena.bv_var(n, 8).unwrap())
                .collect();
            let f = arena.declare_fun("f", &[sort], sort).unwrap();

            // Build a handful of base equality atoms over constants and f-applies.
            let mut atoms: Vec<TermId> = Vec::new();
            let atom_count = 3 + next(&mut rng) % 3; // 3..=5
            for _ in 0..atom_count {
                let mk_term = |rng: &mut u64, arena: &mut TermArena| -> TermId {
                    let base = consts[next(rng) % consts.len()];
                    if next(rng) % 2 == 0 {
                        arena.apply(f, &[base]).unwrap()
                    } else {
                        base
                    }
                };
                let l = mk_term(&mut rng, &mut arena);
                let r = mk_term(&mut rng, &mut arena);
                let eq = arena.eq(l, r).unwrap();
                let lit = if next(&mut rng) % 2 == 0 {
                    eq
                } else {
                    arena.not(eq).unwrap()
                };
                atoms.push(lit);
            }

            // Combine the literals into a few assertions with and/or/not.
            let mut assertions: Vec<TermId> = Vec::new();
            let assertion_count = 1 + next(&mut rng) % 3; // 1..=3
            for _ in 0..assertion_count {
                let x = atoms[next(&mut rng) % atoms.len()];
                let y = atoms[next(&mut rng) % atoms.len()];
                let combined = match next(&mut rng) % 3 {
                    0 => arena.and(x, y).unwrap(),
                    1 => arena.or(x, y).unwrap(),
                    _ => arena.not(x).unwrap(),
                };
                assertions.push(combined);
            }

            let online = prove_unsat_qf_uf_online(&mut arena, &assertions);
            let lazy = prove_unsat_lazy(&mut arena, &assertions);
            assert_eq!(
                online, lazy,
                "online vs lazy disagree on {assertions:?} (online={online}, lazy={lazy})"
            );
            agree += 1;
            if online {
                proved += 1;
            }
        }
        assert_eq!(agree, rounds, "all formulas compared");
        // Sanity: the random mix should hit a healthy number of UNSAT cases.
        assert!(proved > 0, "differential set proved at least one UNSAT");
    }

    #[test]
    #[allow(clippy::many_single_char_names)]
    fn solve_qf_uf_online_returns_a_replayed_sat_model() {
        // a = b ∧ f(a) = c: satisfiable; the online decider must return a model that
        // replays against the original assertions.
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let c = arena.bv_var("c", 8).unwrap();
        let f = arena.declare_fun("f", &[sort], sort).unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let ab = arena.eq(a, b).unwrap();
        let fa_c = arena.eq(fa, c).unwrap();

        match solve_qf_uf_online(&mut arena, &[ab, fa_c]) {
            CheckResult::Sat(model) => {
                let assignment = model.to_assignment();
                for &assertion in &[ab, fa_c] {
                    assert_eq!(
                        eval(&arena, assertion, &assignment).unwrap(),
                        Value::Bool(true),
                        "sat model must satisfy the original assertion"
                    );
                }
            }
            other => panic!("expected Sat, got {other:?}"),
        }
    }

    #[test]
    #[allow(clippy::similar_names)]
    fn solve_qf_uf_online_decides_unsat() {
        // The disjunctive refutation, now via the decision entry point.
        let mut arena = TermArena::new();
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let c = arena.bv_var("c", 8).unwrap();
        let ab = arena.eq(a, b).unwrap();
        let ac = arena.eq(a, c).unwrap();
        let or = arena.or(ab, ac).unwrap();
        let ne_ab = arena.not(ab).unwrap();
        let ne_ac = arena.not(ac).unwrap();
        assert_eq!(
            solve_qf_uf_online(&mut arena, &[or, ne_ab, ne_ac]),
            CheckResult::Unsat
        );
    }

    #[test]
    #[allow(clippy::many_single_char_names)]
    fn solve_qf_uf_online_matches_check_qf_uf_differential() {
        // The decision procedure must agree with the offline check_qf_uf whenever
        // both decide (Sat/Unsat); an Unknown on either side is not a disagreement
        // (the two use different give-up boundaries). Every online Sat model is
        // additionally replay-checked above by construction.
        let mut rng: u64 = 0x2545_F491_4F6C_DD1D;
        let next = |rng: &mut u64| -> usize {
            *rng = rng
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            u32::try_from((*rng >> 33) & 0x7FFF_FFFF).expect("31-bit value fits u32") as usize
        };

        let rounds = 400;
        let mut both_decided = 0;
        for _ in 0..rounds {
            let mut arena = TermArena::new();
            let sort = Sort::BitVec(8);
            let consts: Vec<TermId> = ["a", "b", "c", "d"]
                .iter()
                .map(|n| arena.bv_var(n, 8).unwrap())
                .collect();
            let f = arena.declare_fun("f", &[sort], sort).unwrap();

            let mut atoms: Vec<TermId> = Vec::new();
            let atom_count = 3 + next(&mut rng) % 3;
            for _ in 0..atom_count {
                let mk = |rng: &mut u64, arena: &mut TermArena| -> TermId {
                    let base = consts[next(rng) % consts.len()];
                    if next(rng) % 2 == 0 {
                        arena.apply(f, &[base]).unwrap()
                    } else {
                        base
                    }
                };
                let l = mk(&mut rng, &mut arena);
                let r = mk(&mut rng, &mut arena);
                let eq = arena.eq(l, r).unwrap();
                atoms.push(if next(&mut rng) % 2 == 0 {
                    eq
                } else {
                    arena.not(eq).unwrap()
                });
            }
            let mut assertions: Vec<TermId> = Vec::new();
            let assertion_count = 1 + next(&mut rng) % 3;
            for _ in 0..assertion_count {
                let x = atoms[next(&mut rng) % atoms.len()];
                let y = atoms[next(&mut rng) % atoms.len()];
                assertions.push(match next(&mut rng) % 3 {
                    0 => arena.and(x, y).unwrap(),
                    1 => arena.or(x, y).unwrap(),
                    _ => arena.not(x).unwrap(),
                });
            }

            // Reduce each result to a decisive verdict (`Some(sat?)`) or `None`
            // (`unknown`); the two procedures have different give-up boundaries, so
            // only a clash where *both* decide is a real bug.
            let verdict = |r: &CheckResult| match r {
                CheckResult::Unsat => Some(false),
                CheckResult::Sat(_) => Some(true),
                CheckResult::Unknown(_) => None,
            };
            let online = solve_qf_uf_online(&mut arena, &assertions);
            let reference = check_qf_uf(&mut arena, &assertions);
            if let (Some(o), Some(r)) = (verdict(&online), verdict(&reference)) {
                assert_eq!(
                    o, r,
                    "online {online:?} vs check_qf_uf {reference:?} on {assertions:?}"
                );
                both_decided += 1;
            }
        }
        assert!(
            both_decided > 0,
            "the differential set jointly decided some cases"
        );
    }

    /// Each function value must be one of the same `holes` constants. Pairwise
    /// disequalities force the SAT loop to learn how those choices interact.
    fn pigeonhole_qf_uf(arena: &mut TermArena, holes: usize, count: usize) -> Vec<TermId> {
        let sort = Sort::BitVec(16);
        let f = arena.declare_fun("ph_f", &[sort], sort).unwrap();
        let pigeons: Vec<TermId> = (0..count)
            .map(|i| arena.bv_var(&format!("pigeon_{i}"), 16).unwrap())
            .collect();
        let mut assertions: Vec<TermId> = Vec::new();
        // Each pigeon maps to *some* hole value: f(p_i) in {0..holes-1}.
        for &p in &pigeons {
            let fp = arena.apply(f, &[p]).unwrap();
            let mut clause: Option<TermId> = None;
            for h in 0..holes {
                let hole = arena.bv_const(16, u128::try_from(h).unwrap()).unwrap();
                let eq = arena.eq(fp, hole).unwrap();
                clause = Some(match clause {
                    None => eq,
                    Some(acc) => arena.or(acc, eq).unwrap(),
                });
            }
            assertions.push(clause.unwrap());
        }
        // No two pigeons share a hole: f(p_i) != f(p_j). With holes+1 pigeons this
        // is UNSAT (pigeonhole), but only after the loop has chased many models.
        for i in 0..pigeons.len() {
            for j in (i + 1)..pigeons.len() {
                let fi = arena.apply(f, &[pigeons[i]]).unwrap();
                let fj = arena.apply(f, &[pigeons[j]]).unwrap();
                let eq = arena.eq(fi, fj).unwrap();
                assertions.push(arena.not(eq).unwrap());
            }
        }
        assertions
    }

    #[test]
    fn offline_refinement_preserves_a_tight_pigeonhole_model() {
        let mut arena = TermArena::new();
        let exact = pigeonhole_qf_uf(&mut arena, 4, 4);
        let CheckResult::Sat(model) = check_qf_uf(&mut arena, &exact) else {
            panic!("four distinct values fit in four holes");
        };
        assert!(super::replays(&arena, &exact, &model));

        let mut arena = TermArena::new();
        let over = pigeonhole_qf_uf(&mut arena, 4, 5);
        assert_eq!(check_qf_uf(&mut arena, &over), CheckResult::Unsat);
    }

    /// Hard rule: the offline `QF_UF` e-graph path must degrade to `Unknown` under a
    /// deterministic resource bound. A tight `config.timeout` on a heavy instance
    /// returns `Unknown` *within a small multiple of the budget* (bounded, never an
    /// unbounded hang); a generous budget on the SAME instance still decides it.
    #[test]
    fn check_qf_uf_with_config_is_bounded_by_timeout() {
        use std::time::Duration;

        let mut arena = TermArena::new();
        let assertions = pigeonhole_qf_uf(&mut arena, 9, 10);

        // Tight budget: must come back Unknown and must NOT overrun wall-clock by
        // more than a small multiple of the budget (the inner solve is itself
        // bounded by the remaining time).
        let budget = Duration::from_millis(50);
        let tight = SolverConfig::default().with_timeout(budget);
        let start = Instant::now();
        let bounded = check_qf_uf_with_config(&mut arena, &assertions, &tight);
        let elapsed = start.elapsed();
        assert!(
            matches!(bounded, CheckResult::Unknown(_)),
            "tight-timeout heavy QF_UF must degrade to Unknown, got {bounded:?}"
        );
        assert!(
            elapsed < budget * 40,
            "bounded run overran its budget: {elapsed:?} for a {budget:?} budget"
        );

        // Generous budget on the same instance still decides it (pigeonhole
        // UNSAT). The solve takes ~50 s on a fast dev box, so 60 s flaked on
        // slower CI runners (deadline hit mid-solve → "boolean skeleton
        // undecided" Unknown); the budget is generous relative to the
        // *slowest* environment, not the fastest.
        let mut arena2 = TermArena::new();
        let assertions2 = pigeonhole_qf_uf(&mut arena2, 9, 10);
        let generous = SolverConfig::default().with_timeout(Duration::from_secs(600));
        assert_eq!(
            check_qf_uf_with_config(&mut arena2, &assertions2, &generous),
            CheckResult::Unsat,
            "heavy QF_UF instance is pigeonhole-UNSAT under a generous budget"
        );
    }

    /// Verdict invariance: the default [`check_qf_uf`] wrapper and
    /// [`check_qf_uf_with_config`] under a generous timeout give IDENTICAL verdicts
    /// on small known sat/unsat instances (the deadline plumbing changes only the
    /// give-up boundary, never a verdict).
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn check_qf_uf_with_config_verdict_invariant() {
        use std::time::Duration;
        let generous = SolverConfig::default().with_timeout(Duration::from_secs(30));

        // UNSAT: a=b ∧ f(a)≠f(b).
        let mut arena = TermArena::new();
        let sort = Sort::BitVec(8);
        let a = arena.bv_var("a", 8).unwrap();
        let b = arena.bv_var("b", 8).unwrap();
        let f = arena.declare_fun("f", &[sort], sort).unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let fb = arena.apply(f, &[b]).unwrap();
        let ab = arena.eq(a, b).unwrap();
        let fa_eq_fb = arena.eq(fa, fb).unwrap();
        let fa_ne_fb = arena.not(fa_eq_fb).unwrap();
        let unsat_assertions = [ab, fa_ne_fb];
        let default_unsat = check_qf_uf(&mut arena, &unsat_assertions);
        let config_unsat = check_qf_uf_with_config(&mut arena, &unsat_assertions, &generous);
        assert_eq!(default_unsat, CheckResult::Unsat);
        assert_eq!(default_unsat, config_unsat);

        // SAT: a disequality alone.
        let mut arena2 = TermArena::new();
        let x = arena2.bv_var("x", 8).unwrap();
        let y = arena2.bv_var("y", 8).unwrap();
        let xy = arena2.eq(x, y).unwrap();
        let x_ne_y = arena2.not(xy).unwrap();
        let default_sat = check_qf_uf(&mut arena2, &[x_ne_y]);
        let config_sat = check_qf_uf_with_config(&mut arena2, &[x_ne_y], &generous);
        assert!(matches!(default_sat, CheckResult::Sat(_)));
        assert!(matches!(config_sat, CheckResult::Sat(_)));
    }

    /// Boolean predicate applications are EUF atoms (`p(args) = true` against
    /// the distinguished `true` node): congruence must carry predicate truth
    /// across equal arguments and refute `p(a) ∧ ¬p(b) ∧ a = b`.
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn online_cdclt_refutes_boolean_predicate_congruence() {
        let mut arena = TermArena::new();
        let u = arena.declare_uninterpreted_sort("U");
        let sort = Sort::Uninterpreted(u);
        let a = arena.declare("a", sort).unwrap();
        let b = arena.declare("b", sort).unwrap();
        let (av, bv) = (arena.var(a), arena.var(b));
        let p = arena.declare_fun("p", &[sort], Sort::Bool).unwrap();
        let pa = arena.apply(p, &[av]).unwrap();
        let pb = arena.apply(p, &[bv]).unwrap();
        let not_pb = arena.not(pb).unwrap();
        let a_eq_b = arena.eq(av, bv).unwrap();
        assert_eq!(
            check_qf_uf_online_cdclt(&mut arena, &[pa, not_pb, a_eq_b], &SolverConfig::default()),
            CheckResult::Unsat
        );
    }

    /// SOUNDNESS NEGATIVE: with `a` and `b` unrelated, `p(a) ∧ ¬p(b)` is
    /// satisfiable and must never refute.
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn online_cdclt_does_not_refute_independent_predicates() {
        let mut arena = TermArena::new();
        let u = arena.declare_uninterpreted_sort("U");
        let sort = Sort::Uninterpreted(u);
        let a = arena.declare("a", sort).unwrap();
        let b = arena.declare("b", sort).unwrap();
        let (av, bv) = (arena.var(a), arena.var(b));
        let p = arena.declare_fun("p", &[sort], Sort::Bool).unwrap();
        let pa = arena.apply(p, &[av]).unwrap();
        let pb = arena.apply(p, &[bv]).unwrap();
        let not_pb = arena.not(pb).unwrap();
        let result = check_qf_uf_online_cdclt(&mut arena, &[pa, not_pb], &SolverConfig::default());
        assert!(
            !matches!(result, CheckResult::Unsat),
            "independent predicate literals were wrongly refuted: {result:?}"
        );
    }

    /// Boolean equality is the `iff` connective in the extended skeleton;
    /// combined with predicate congruence it refutes
    /// `(p(a) ⇔ q(a)) ∧ p(a) ∧ ¬q(b) ∧ a = b`.
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn online_cdclt_refutes_through_predicate_iff_and_congruence() {
        let mut arena = TermArena::new();
        let u = arena.declare_uninterpreted_sort("U");
        let sort = Sort::Uninterpreted(u);
        let a = arena.declare("a", sort).unwrap();
        let b = arena.declare("b", sort).unwrap();
        let (av, bv) = (arena.var(a), arena.var(b));
        let p = arena.declare_fun("p", &[sort], Sort::Bool).unwrap();
        let q = arena.declare_fun("q", &[sort], Sort::Bool).unwrap();
        let pa = arena.apply(p, &[av]).unwrap();
        let qa = arena.apply(q, &[av]).unwrap();
        let qb = arena.apply(q, &[bv]).unwrap();
        let iff = arena.eq(pa, qa).unwrap();
        let not_qb = arena.not(qb).unwrap();
        let a_eq_b = arena.eq(av, bv).unwrap();
        assert_eq!(
            check_qf_uf_online_cdclt(
                &mut arena,
                &[iff, pa, not_qb, a_eq_b],
                &SolverConfig::default()
            ),
            CheckResult::Unsat
        );
    }

    /// SOUNDNESS NEGATIVE for the equation-against-`true` encoding: asserting
    /// a predicate FALSE must record a disequality, not merge with a `false`
    /// node that could over-merge two unrelated false predicates. `¬p(a) ∧
    /// ¬q(b) ∧ (f(p(a)) ≠ f(q(b)))` over a Bool-argument function is
    /// satisfiable and must never refute.
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn online_cdclt_false_predicates_are_not_identified() {
        let mut arena = TermArena::new();
        let u = arena.declare_uninterpreted_sort("U");
        let sort = Sort::Uninterpreted(u);
        let a = arena.declare("a", sort).unwrap();
        let b = arena.declare("b", sort).unwrap();
        let (av, bv) = (arena.var(a), arena.var(b));
        let p = arena.declare_fun("p", &[sort], Sort::Bool).unwrap();
        let q = arena.declare_fun("q", &[sort], Sort::Bool).unwrap();
        let f = arena.declare_fun("f", &[Sort::Bool], sort).unwrap();
        let pa = arena.apply(p, &[av]).unwrap();
        let qb = arena.apply(q, &[bv]).unwrap();
        let not_pa = arena.not(pa).unwrap();
        let not_qb = arena.not(qb).unwrap();
        let f_pa = arena.apply(f, &[pa]).unwrap();
        let f_qb = arena.apply(f, &[qb]).unwrap();
        let feq = arena.eq(f_pa, f_qb).unwrap();
        let fne = arena.not(feq).unwrap();
        let result =
            check_qf_uf_online_cdclt(&mut arena, &[not_pa, not_qb, fne], &SolverConfig::default());
        assert!(
            !matches!(result, CheckResult::Unsat),
            "two unrelated false predicates were wrongly identified: {result:?}"
        );
    }

    /// Builds a term whose DAG is linear in `depth` and whose tree unfolding is
    /// `2^depth`: each level names the level below it TWICE, and the arena
    /// hash-conses, so the two children are the same node.
    ///
    /// **The `Eq` atom is at the BOTTOM, under the whole doubling stack**, so
    /// it is reachable by `2^depth` distinct paths. That placement is the
    /// entire point and the first version of this fixture got it wrong: with
    /// the atom at the ROOT it is reachable by exactly one path, a walk with no
    /// visited check pushes it exactly once, and the equivalence test below
    /// passed under the very mutation it exists to catch. Both tests survived
    /// that mutation; the fixture, not the assertion, was what made them
    /// vacuous.
    fn shared_dag_assertion(arena: &mut TermArena, depth: usize) -> TermId {
        let x = arena.declare("sd_x", Sort::BitVec(8)).expect("declare x");
        let y = arena.declare("sd_y", Sort::BitVec(8)).expect("declare y");
        let xv = arena.var(x);
        let yv = arena.var(y);
        // A data-sorted equality: an atom for `collect_eq_atoms`, and the only
        // one in the term.
        let atom = arena.eq(xv, yv).expect("eq");
        let mut acc = atom;
        for _ in 0..depth {
            acc = arena.and(acc, acc).expect("and doubling");
        }
        acc
    }

    /// The two walks must agree on the WHOLE output, terms and order.
    ///
    /// This is the obligation the lever's doc comment claims and it must be
    /// checked rather than argued: pruning repeat visits cannot change which
    /// node is reached first, so `out` must be identical. If it ever is not,
    /// the lever is not a performance change and this test is what says so.
    ///
    /// Run at a depth whose tree unfolding is ~2M visits — big enough that the
    /// walks genuinely diverge in cost, small enough that the tree walk still
    /// finishes inside a unit test.
    #[test]
    fn the_eq_atom_dag_walk_returns_exactly_what_the_tree_walk_returns() {
        const DEPTH: usize = 20;
        let mut arena = TermArena::new();
        let assertion = shared_dag_assertion(&mut arena, DEPTH);

        let mut tree_out: Vec<TermId> = Vec::new();
        let mut tree_seen = std::collections::HashSet::new();
        // The legacy walk, called directly so the test does not depend on the
        // process environment (a test that passes only under an ambient env var
        // is a gate on one shell).
        collect_eq_atoms_tree_for_test(&arena, assertion, &mut tree_out, &mut tree_seen);

        let mut dag_out: Vec<TermId> = Vec::new();
        let mut dag_seen = std::collections::HashSet::new();
        collect_eq_atoms_dag(&arena, assertion, &mut dag_out, &mut dag_seen);

        assert_eq!(
            dag_out, tree_out,
            "the DAG walk must produce the same atoms in the same order as the tree walk"
        );
        // A positive control on the fixture: if the construction stopped
        // producing an atom, both sides would be empty and the equality above
        // would hold vacuously.
        assert_eq!(
            dag_out.len(),
            1,
            "the fixture must carry exactly one Eq atom"
        );
    }

    /// The FIXTURE's non-vacuity, and deliberately nothing else.
    ///
    /// The equivalence test above is only worth anything if its term really
    /// does have an exponential tree unfolding over a linear DAG. This asserts
    /// exactly that and **does not call the code under test at all**, so the
    /// mutation that kills the equivalence test leaves this one alive: two
    /// tests that die to one mutation are one test with a spare, and the whole
    /// reason to run the mutation is to find out which you have.
    ///
    /// The count is capped so a fixture regression turns this into a failure
    /// rather than a hang.
    #[test]
    fn the_shared_fixture_really_does_unfold_exponentially() {
        const DEPTH: usize = 24;
        const CAP: u64 = 5_000_000;
        let mut arena = TermArena::new();
        let assertion = shared_dag_assertion(&mut arena, DEPTH);

        let mut visits: u64 = 0;
        count_tree_visits(&arena, assertion, &mut visits, CAP);
        assert_eq!(
            visits, CAP,
            "the tree traversal must reach the {CAP} visit cap on a DAG of depth {DEPTH} \
             (its unfolding is 2^{DEPTH}); if it did not, this fixture no longer shares \
             and the equivalence test above is vacuous"
        );

        // …over a DAG that is linear: the distinct-node count is what makes the
        // gap a blow-up rather than a big term. Derived from DEPTH, not typed.
        let mut distinct = std::collections::HashSet::new();
        count_distinct_nodes(&arena, assertion, &mut distinct);
        assert!(
            distinct.len() <= DEPTH + 8,
            "the fixture's DAG must be linear in depth: {} distinct nodes at depth {DEPTH}",
            distinct.len()
        );
    }

    /// Distinct nodes reachable from `term`, counted with a visited set of its
    /// own so this control does not depend on the function under test.
    fn count_distinct_nodes(
        arena: &TermArena,
        term: TermId,
        seen: &mut std::collections::HashSet<TermId>,
    ) {
        if !seen.insert(term) {
            return;
        }
        if let TermNode::App { args, .. } = arena.node(term) {
            let args = args.clone();
            for a in args {
                count_distinct_nodes(arena, a, seen);
            }
        }
    }

    /// The pre-lever traversal, reproduced here so the equivalence test does
    /// not depend on which way the lever happens to be set.
    fn collect_eq_atoms_tree_for_test(
        arena: &TermArena,
        term: TermId,
        out: &mut Vec<TermId>,
        seen: &mut std::collections::HashSet<TermId>,
    ) {
        if let TermNode::App { op, args } = arena.node(term) {
            if matches!(op, Op::Eq)
                && args.len() == 2
                && !matches!(arena.sort_of(args[0]), Sort::Bool)
                && seen.insert(term)
            {
                out.push(term);
            }
            let args = args.clone();
            for a in args {
                collect_eq_atoms_tree_for_test(arena, a, out, seen);
            }
        }
    }

    /// Counts tree-shaped visits, stopping at `cap` so this can never hang.
    fn count_tree_visits(arena: &TermArena, term: TermId, visits: &mut u64, cap: u64) {
        if *visits >= cap {
            return;
        }
        *visits += 1;
        if let TermNode::App { args, .. } = arena.node(term) {
            let args = args.clone();
            for a in args {
                count_tree_visits(arena, a, visits, cap);
                if *visits >= cap {
                    return;
                }
            }
        }
    }
}
