//! Data and callbacks shared by the online CDCL(T) drivers and theory engines.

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
/// This is the *online* counterpart to the offline [`crate::euf_egraph::prove_unsat_lazy`]
/// enumeration: instead of rebuilding the e-graph for each complete Boolean model,
/// the theory keeps one backtrackable [`axeyum_egraph::EGraph`] in sync with the search.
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

/// A sound theory propagation: a literal the theory entails under the current
/// assertions, with the asserted literals that force it (its explanation).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TheoryProp {
    /// The entailed literal.
    pub lit: TheoryLit,
    /// The asserted literals whose conjunction entails `lit`.
    pub reason: Vec<TheoryLit>,
}
