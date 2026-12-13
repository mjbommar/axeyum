//! The adapter is checked against the driver it replaces, not against itself.
//!
//! Two engines now decide the same CDCL(T) problem. The only thing that makes
//! swapping one for the other safe is that they are made to disagree on
//! thousands of random instances and do not — and, separately, that a
//! third-party brute force agrees with both, so "they agree" cannot mean "they
//! are wrong in the same way".
//!
//! The theory is a set of forbidden cubes, and it is deliberately **incomplete
//! on partial assignments**: `assert` reports only a violated cube that names
//! the literal it was just handed, so a cube that became violated through some
//! earlier assignment is MISSED and surfaces later, at `final_check`. That is
//! not fastidiousness — a core with no current-decision-level literal
//! underflows 1-UIP's path counter in BOTH drivers (`c9d332c1`), so a fixture
//! that reported any violated cube would be testing a contract violation rather
//! than the adapter.
//!
//! It propagates: any cube one literal short of complete entails the negation of
//! that literal, with the rest of the cube as its reason. Both the eager and the
//! deferred explanation channel are exercised, because the second is where the
//! two drivers' translation of a reason differs and where both defects were.

use std::collections::BTreeSet;

use super::{NativeSolveOutcome, solve_native};
use crate::cdclt::{CdclT, Lit, Outcome};
use crate::theory_interface::{ExplanationId, FinalCheckOutcome, PropagationQueue, TheoryExplanation, TheoryLit, TheoryProp, TheorySolver};

/// A deterministic linear-congruential PRNG (MMIX constants) — the house
/// convention; no clock, no entropy, fully reproducible per seed.
struct Lcg(u64);

impl Lcg {
    fn new(seed: u64) -> Self {
        Lcg(seed
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407))
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 >> 11
    }

    fn below(&mut self, n: usize) -> usize {
        usize::try_from(self.next_u64() % n as u64).expect("modulus fits usize")
    }

    fn coin(&mut self) -> bool {
        self.next_u64() & 1 == 1
    }
}

/// A theory whose truth is "none of these cubes may all hold at once".
///
/// `assert` reports a conflict only for a violated cube that NAMES the literal
/// it was just handed, so the core always contains a current-decision-level
/// literal (see the module header). `propagate` emits the last literal of any
/// cube that is one short of complete, negated, with the rest of the cube as
/// its reason: a genuinely entailed literal, so both drivers may assign it
/// without a decision. `final_check` catches whatever `assert` missed.
#[derive(Clone)]
struct CubeTheory {
    forbidden: Vec<Vec<(usize, bool)>>,
    values: Vec<Option<bool>>,
    trail: Vec<usize>,
    marks: Vec<usize>,
    /// Emit reasons as deferred handles rather than materialised literals, so
    /// the lazy channel and `explain` are exercised too.
    lazy: bool,
    /// The handles issued, so `explain` can resolve one. Index is the handle.
    issued: Vec<Vec<TheoryLit>>,
}

impl CubeTheory {
    fn new(atoms: usize, forbidden: Vec<Vec<(usize, bool)>>, lazy: bool) -> Self {
        Self {
            forbidden,
            values: vec![None; atoms],
            trail: Vec::new(),
            marks: Vec::new(),
            lazy,
            issued: Vec::new(),
        }
    }

    /// A forbidden cube every one of whose literals is currently asserted.
    fn violated(&self) -> Option<&Vec<(usize, bool)>> {
        self.forbidden
            .iter()
            .find(|cube| cube.iter().all(|&(a, v)| self.values[a] == Some(v)))
    }

    /// A violated cube that NAMES `atom`.
    ///
    /// Both drivers' 1-UIP analysis requires a conflict core to contain a
    /// literal of the current decision level (`c9d332c1`), and the only literal
    /// `assert` can be sure is at the current level is the one it was just
    /// handed. Reporting any violated cube — including one that became violated
    /// earlier and was missed — hands the driver a core with no current-level
    /// literal and its path counter underflows. Every in-tree `TheorySolver`
    /// respects this; so must a fixture, or it is testing a contract violation
    /// rather than the adapter.
    fn violated_naming(&self, atom: usize) -> Option<&Vec<(usize, bool)>> {
        self.forbidden.iter().find(|cube| {
            cube.iter().any(|&(a, _)| a == atom)
                && cube.iter().all(|&(a, v)| self.values[a] == Some(v))
        })
    }
}

impl TheorySolver for CubeTheory {
    fn assert(&mut self, atom: usize, value: bool) -> Result<(), Vec<TheoryLit>> {
        self.values[atom] = Some(value);
        self.trail.push(atom);
        if let Some(cube) = self.violated_naming(atom) {
            return Err(cube
                .iter()
                .map(|&(a, v)| TheoryLit { atom: a, value: v })
                .collect());
        }
        Ok(())
    }

    fn push(&mut self) {
        self.marks.push(self.trail.len());
    }

    fn pop(&mut self) {
        let mark = self.marks.pop().unwrap_or(0);
        while self.trail.len() > mark {
            let atom = self.trail.pop().expect("trail above mark");
            self.values[atom] = None;
        }
    }

    fn propagate(&self) -> Vec<TheoryProp> {
        let mut out = Vec::new();
        for cube in &self.forbidden {
            let mut unassigned = None;
            let mut ok = true;
            for &(atom, value) in cube {
                match self.values[atom] {
                    Some(v) if v == value => {}
                    Some(_) => {
                        ok = false;
                        break;
                    }
                    None => {
                        if unassigned.is_some() {
                            ok = false;
                            break;
                        }
                        unassigned = Some((atom, value));
                    }
                }
            }
            if !ok {
                continue;
            }
            let Some((atom, value)) = unassigned else {
                continue;
            };
            // Every other literal of the cube holds, so the cube forbids this
            // one: `¬value` is entailed. The reason is the rest of the cube.
            let reason = cube
                .iter()
                .filter(|&&(a, _)| a != atom)
                .map(|&(a, v)| TheoryLit { atom: a, value: v })
                .collect();
            out.push(TheoryProp {
                lit: TheoryLit {
                    atom,
                    value: !value,
                },
                reason,
            });
        }
        out
    }

    fn propagate_into(&mut self, queue: &mut PropagationQueue) {
        for prop in self.propagate() {
            if self.lazy {
                let handle = ExplanationId(self.issued.len() as u64);
                self.issued.push(prop.reason);
                queue.push_lazy(prop.lit, handle);
            } else {
                queue.push_eager(prop.lit, prop.reason);
            }
        }
    }

    fn explain(&mut self, handle: ExplanationId) -> Option<Vec<TheoryLit>> {
        self.issued.get(usize::try_from(handle.0).ok()?).cloned()
    }

    fn final_check(&mut self) -> FinalCheckOutcome {
        match self.violated() {
            None => FinalCheckOutcome::Sat,
            Some(cube) => FinalCheckOutcome::Conflict(TheoryExplanation::Eager(
                cube.iter()
                    .map(|&(a, v)| TheoryLit { atom: a, value: v })
                    .collect(),
            )),
        }
    }
}

struct Instance {
    var_count: usize,
    atom_count: usize,
    clauses: Vec<Vec<Lit>>,
    forbidden: Vec<Vec<(usize, bool)>>,
}

fn gen_instance(rng: &mut Lcg) -> Instance {
    let atom_count = 3 + rng.below(4); // 3..=6 atoms
    let var_count = atom_count + rng.below(3); // plus 0..=2 Tseitin variables
    let clause_count = 2 + rng.below(8);
    let mut clauses = Vec::with_capacity(clause_count);
    for _ in 0..clause_count {
        let width = 1 + rng.below(3);
        let mut seen = BTreeSet::new();
        let mut clause = Vec::new();
        for _ in 0..width {
            let var = rng.below(var_count);
            if seen.insert(var) {
                clause.push(Lit {
                    var,
                    positive: rng.coin(),
                });
            }
        }
        if !clause.is_empty() {
            clauses.push(clause);
        }
    }
    let cube_count = rng.below(4);
    let mut forbidden = Vec::with_capacity(cube_count);
    for _ in 0..cube_count {
        let width = 1 + rng.below(3);
        let mut seen = BTreeSet::new();
        let mut cube = Vec::new();
        for _ in 0..width {
            let atom = rng.below(atom_count);
            if seen.insert(atom) {
                cube.push((atom, rng.coin()));
            }
        }
        if !cube.is_empty() {
            forbidden.push(cube);
        }
    }
    Instance {
        var_count,
        atom_count,
        clauses,
        forbidden,
    }
}

/// The independent answer: enumerate every total assignment of the skeleton and
/// ask whether one satisfies the clauses and violates no forbidden cube. This is
/// what makes "the two engines agree" mean something.
fn brute_force_sat(inst: &Instance) -> bool {
    (0u32..(1u32 << inst.var_count)).any(|bits| {
        let value = |var: usize| bits >> var & 1 == 1;
        let clauses_ok = inst
            .clauses
            .iter()
            .all(|c| c.iter().any(|l| value(l.var) == l.positive));
        let theory_ok = !inst
            .forbidden
            .iter()
            .any(|cube| cube.iter().all(|&(a, v)| value(a) == v));
        clauses_ok && theory_ok
    })
}

fn run_both(inst: &Instance, lazy: bool) -> (Outcome, Outcome) {
    let mut cdclt_theory = CubeTheory::new(inst.atom_count, inst.forbidden.clone(), lazy);
    let mut solver = CdclT::new(inst.var_count, inst.atom_count, inst.clauses.clone(), None);
    let legacy = solver.solve(&mut cdclt_theory);

    let mut native_theory = CubeTheory::new(inst.atom_count, inst.forbidden.clone(), lazy);
    let native = match solve_native(
        inst.var_count,
        inst.atom_count,
        &inst.clauses,
        None,
        &mut native_theory,
    ) {
        NativeSolveOutcome::Sat(_) => Outcome::Sat,
        NativeSolveOutcome::Unsat => Outcome::Unsat,
        NativeSolveOutcome::Unknown => Outcome::Unknown,
    };
    (legacy, native)
}

/// The gate. Two independent engines and one brute force over thousands of
/// random instances, in both the eager and the deferred explanation channel.
/// A single disagreement is a hard failure: this is the check that decides
/// whether a shipping route may be moved.
#[test]
fn the_two_engines_and_a_brute_force_agree_on_random_instances() {
    let mut rng = Lcg::new(0x5eed_5eed);
    let mut disagreements = 0usize;
    let mut unsat_seen = 0usize;
    let mut sat_seen = 0usize;
    for case in 0..4_000u64 {
        let inst = gen_instance(&mut rng);
        let expected = brute_force_sat(&inst);
        for lazy in [false, true] {
            let (legacy, native) = run_both(&inst, lazy);
            // `Unknown` is a permitted verdict for both and there is no deadline
            // here, so it should not appear; it is not a *wrong* answer though,
            // so only a contradiction counts.
            for (name, outcome) in [("cdclt", legacy), ("native", native)] {
                let wrong = match outcome {
                    Outcome::Sat => !expected,
                    Outcome::Unsat => expected,
                    Outcome::Unknown => false,
                };
                assert!(
                    !wrong,
                    "case {case} lazy={lazy}: {name} said {outcome:?}, brute force says \
                     sat={expected}; clauses={:?} forbidden={:?}",
                    inst.clauses, inst.forbidden
                );
            }
            if legacy != native {
                disagreements += 1;
            }
            match legacy {
                Outcome::Sat => sat_seen += 1,
                Outcome::Unsat => unsat_seen += 1,
                Outcome::Unknown => {}
            }
        }
    }
    assert_eq!(disagreements, 0, "the two engines must decide alike");
    // The population must contain both verdicts, or "they agree" is a statement
    // about one of them.
    assert!(sat_seen > 100, "sat instances seen: {sat_seen}");
    assert!(unsat_seen > 100, "unsat instances seen: {unsat_seen}");
}

/// A native refutation carries the ADR-1704 artifact, and the artifact's lemma
/// count is a subtraction on it rather than something the adapter asserts. This
/// is the capability `CdclT` structurally cannot provide, so it is checked
/// directly rather than inferred from the verdict agreement above.
#[test]
fn a_native_refutation_carries_a_checkable_two_stream_artifact() {
    // Skeleton `(x0) & (x1)` is Boolean-satisfiable; the theory forbids
    // `x0 & x1`, so the refutation is entirely the theory's.
    let clauses = vec![
        vec![Lit {
            var: 0,
            positive: true,
        }],
        vec![Lit {
            var: 1,
            positive: true,
        }],
    ];
    let mut theory = CubeTheory::new(2, vec![vec![(0, true), (1, true)]], false);
    // Recording is OFF by default -- the dispatcher pays nothing for a proof it
    // does not read -- so a test about the artifact has to ask for it exactly
    // the way the evidence layer does.
    let outcome =
        super::with_artifact_recording(|| solve_native(2, 2, &clauses, None, &mut theory));
    assert!(
        matches!(outcome, NativeSolveOutcome::Unsat),
        "the theory refutes the only Boolean model: {outcome:?}"
    );
    // Through the published slot, which is the channel the evidence layer
    // reads: a test that took the artifact from a return value would not
    // exercise the path a shipping route actually uses.
    let artifact =
        super::take_last_theory_refutation().expect("a native refutation publishes its artifact");
    assert_eq!(
        artifact.theory_lemma_count(),
        1,
        "one lemma was assumed, and the count is |extended| - |cnf|"
    );
    assert_eq!(
        artifact.check(),
        axeyum_cnf::TheoryRefutationCheck::CheckedModuloLemmas { lemmas: 1 },
        "the Boolean stream checks over cnf ++ lemmas, and the lemma is undischarged"
    );
    let step = crate::trust::theory_refutation_trust_step(&artifact);
    assert_eq!(step.id, crate::trust::TrustId::SatRefutationModuloTheory);
    assert!(!step.certified, "ADR-1704 prohibition 2");
}

/// The adapter negates once and in one direction. A conflict core the theory
/// reports as *asserted* literals must reach the core as a clause whose every
/// literal is FALSE — get the direction wrong and the search learns the
/// negation of what the theory meant. The check is behavioural: the fixture is
/// Boolean-satisfiable and only the theory refutes it, so an inverted
/// translation cannot produce this `unsat`.
#[test]
fn the_asserted_to_clause_translation_runs_in_the_right_direction() {
    // `(x0 | x1)` — satisfiable four ways propositionally. The theory forbids
    // all four combinations of `x0`, `x1`, so it is unsat only under the theory,
    // and each forbidden cube is a *different* pair of polarities: a translation
    // that dropped or flipped a negation would refute a different cube set and
    // could not close every branch.
    let clauses = vec![vec![
        Lit {
            var: 0,
            positive: true,
        },
        Lit {
            var: 1,
            positive: true,
        },
    ]];
    let forbidden = vec![
        vec![(0, true), (1, true)],
        vec![(0, true), (1, false)],
        vec![(0, false), (1, true)],
        vec![(0, false), (1, false)],
    ];
    let mut theory = CubeTheory::new(2, forbidden.clone(), false);
    assert!(matches!(
        solve_native(2, 2, &clauses, None, &mut theory),
        NativeSolveOutcome::Unsat
    ));
    // Dropping the `x0 & x1` cube leaves exactly one model that satisfies both
    // the clause and the theory, and the engine must FIND it. Without this the
    // assertion above would pass for a translation that refuses everything.
    let mut theory = CubeTheory::new(2, forbidden[1..].to_vec(), false);
    let outcome = solve_native(2, 2, &clauses, None, &mut theory);
    let NativeSolveOutcome::Sat(model) = outcome else {
        panic!("x0 = x1 = true satisfies the clause and violates no remaining cube: {outcome:?}");
    };
    assert_eq!(model.value(0), Some(true));
    assert_eq!(model.value(1), Some(true));
}

/// Recording is off by default, and a refutation reached that way publishes
/// NOTHING.
///
/// The distinction is the whole reason `TheorySolveOutcome::Unsat` carries an
/// `Option`: an absent artifact means "not recorded", while a present artifact
/// with `theory_lemma_count() == 0` means "nothing was assumed" and is a much
/// stronger claim. A route that read an absent artifact as the second would
/// report an unaudited refutation as an audited one.
#[test]
fn an_unrecorded_refutation_publishes_no_artifact() {
    let clauses = vec![
        vec![Lit {
            var: 0,
            positive: true,
        }],
        vec![Lit {
            var: 1,
            positive: true,
        }],
    ];
    let mut theory = CubeTheory::new(2, vec![vec![(0, true), (1, true)]], false);
    let outcome = solve_native(2, 2, &clauses, None, &mut theory);
    assert!(
        matches!(outcome, NativeSolveOutcome::Unsat),
        "the verdict is unaffected by whether a proof was recorded: {outcome:?}"
    );
    assert!(
        super::take_last_theory_refutation().is_none(),
        "no recording was asked for, so no artifact may appear"
    );
    // And the same query WITH recording does publish one, so the assertion
    // above is about the flag and not about this fixture never producing an
    // artifact at all.
    //
    // The reset is required, not decoration: the channel declines when MORE
    // THAN ONE refutation has happened since the last reset (see
    // `two_refutations_in_one_dispatch_publish_nothing`), and the solve above
    // already spent one. A real caller resets once per dispatch; this test is
    // two dispatches in one function.
    super::reset_theory_refutation_channel();
    let mut theory = CubeTheory::new(2, vec![vec![(0, true), (1, true)]], false);
    let _ = super::with_artifact_recording(|| solve_native(2, 2, &clauses, None, &mut theory));
    assert!(
        super::take_last_theory_refutation().is_some(),
        "recording on must publish the artifact"
    );
}

/// An already-exhausted deadline must be `Unknown` **before** anything is
/// propagated, exactly as `CdclT::solve_inner`'s top-of-loop `timed_out()` check
/// makes it.
///
/// This is not a stylistic parity. Measured while moving `lia_theory` onto this
/// core: without the eager check the core propagated the two units of
/// `x > 0 & x < 1`, ran a `final_check` the zero-budget theory could not answer,
/// and returned `Sat`. `lia_theory` then failed to build a model and reported
/// `Unknown { kind: Incomplete }` where `CdclT` reported
/// `Unknown { kind: Timeout }` — and `dpll_lia::check_with_arith_dpll` BRANCHES
/// on that kind, so the give-up reason moved even though no verdict did. The
/// engine swap is only a swap if neither moves.
///
/// The fixture is Boolean-satisfiable and theory-refuted, so every other outcome
/// is reachable: without the check this returns `Unsat`, which is what makes the
/// assertion discriminating rather than vacuous.
#[test]
fn an_exhausted_deadline_is_unknown_before_any_propagation() {
    let clauses = vec![
        vec![Lit {
            var: 0,
            positive: true,
        }],
        vec![Lit {
            var: 1,
            positive: true,
        }],
    ];
    let mut theory = CubeTheory::new(2, vec![vec![(0, true), (1, true)]], false);
    let past = crate::MonotonicInstant::now()
        .checked_sub(std::time::Duration::from_secs(1))
        .expect("the process clock is at least a second past its epoch");
    let outcome = solve_native(2, 2, &clauses, Some(past), &mut theory);
    assert!(
        matches!(outcome, NativeSolveOutcome::Unknown),
        "an exhausted budget must not reach the search: {outcome:?}"
    );
    assert!(
        super::take_last_theory_refutation().is_none(),
        "nothing ran, so nothing may be published as this query's refutation"
    );

    // The control: the SAME fixture with no deadline is refuted, so the
    // assertion above is about the deadline and not about a theory that cannot
    // decide anything.
    let mut theory = CubeTheory::new(2, vec![vec![(0, true), (1, true)]], false);
    assert!(
        matches!(
            solve_native(2, 2, &clauses, None, &mut theory),
            NativeSolveOutcome::Unsat
        ),
        "control: without a deadline this fixture is refuted"
    );
}

/// TWO refutations inside one dispatch make the published artifact ambiguous,
/// and the channel must then hand back NOTHING.
///
/// The slot holds the LAST refutation. A route calls `solve_native` once, but
/// `crate::auto::check_auto` does not: it enumerates case-split branches and
/// reports `unsat` only when every branch was refuted, discarding each branch's
/// own `CheckResult::Unsat` on the way (`auto.rs:1298`, `auto.rs:1458`). The
/// artifact left behind then refutes the last branch, not the query. Attaching
/// it would be a fabricated claim, so the guard declines instead.
///
/// The first assertion is the CONTROL: after exactly one refutation the same
/// channel does hand the artifact over, so the second assertion is about the
/// count and not about a channel that never publishes.
#[test]
fn two_refutations_in_one_dispatch_publish_nothing() {
    let clauses = vec![
        vec![Lit {
            var: 0,
            positive: true,
        }],
        vec![Lit {
            var: 1,
            positive: true,
        }],
    ];
    let cube = vec![vec![(0, true), (1, true)]];

    super::reset_theory_refutation_channel();
    let mut theory = CubeTheory::new(2, cube.clone(), false);
    let _ = super::with_artifact_recording(|| solve_native(2, 2, &clauses, None, &mut theory));
    assert!(
        super::take_last_theory_refutation().is_some(),
        "control: one refutation publishes its artifact"
    );

    super::reset_theory_refutation_channel();
    for _ in 0..2 {
        let mut theory = CubeTheory::new(2, cube.clone(), false);
        let outcome =
            super::with_artifact_recording(|| solve_native(2, 2, &clauses, None, &mut theory));
        assert!(
            matches!(outcome, NativeSolveOutcome::Unsat),
            "both sub-solves must refute for this fixture to test ambiguity"
        );
    }
    assert!(
        super::take_last_theory_refutation().is_none(),
        "two refutations: the slot names the last sub-solve, not the query"
    );
}

/// The reset is what scopes the count to one dispatch: without it the counter
/// carries an earlier query's refutations and the guard declines an artifact
/// this dispatch genuinely produced.
#[test]
fn the_channel_reset_scopes_the_count_to_one_dispatch() {
    let clauses = vec![
        vec![Lit {
            var: 0,
            positive: true,
        }],
        vec![Lit {
            var: 1,
            positive: true,
        }],
    ];
    let cube = vec![vec![(0, true), (1, true)]];

    // An earlier query on this thread refutes, and its artifact is never taken.
    super::reset_theory_refutation_channel();
    let mut theory = CubeTheory::new(2, cube.clone(), false);
    let _ = super::with_artifact_recording(|| solve_native(2, 2, &clauses, None, &mut theory));

    // The next dispatch resets, so its own single refutation is unambiguous.
    super::reset_theory_refutation_channel();
    let mut theory = CubeTheory::new(2, cube, false);
    let _ = super::with_artifact_recording(|| solve_native(2, 2, &clauses, None, &mut theory));
    assert!(
        super::take_last_theory_refutation().is_some(),
        "a reset dispatch is not charged for the previous query's refutation"
    );
}

/// Every field of [`crate::theory_interface::TheoryEngineCounters`] must reach the
/// `--trace` line, and this test derives that field list from the struct rather
/// than from a literal.
///
/// # Why the destructuring, and why it is the whole point
///
/// The defect this pins was not a wrong number — it was seven fields silently
/// left at `Default` (so reported as `n/a`, "not measured") by
/// [`super::theory_layer_stats`], while their values sat in the `engine`
/// argument it was handed. Because the constructor ended in
/// `..Default::default()`, adding a counter and forgetting to forward it
/// compiled cleanly and printed `n/a` forever. That is worse than printing
/// nothing: a reader who had a real number for the counter on the previous
/// driver reads `n/a` as a stale tool rather than as a dropped field.
///
/// The exhaustive `let TheoryEngineCounters { … }` pattern below carries **no**
/// `..` rest, so the compiler refuses this test the moment a field is added.
/// That makes the field list the struct's, not the maintainer's memory of it —
/// the only form of "every X" this language can enforce.
///
/// Each field gets a **distinct** value, so a forward that copies the wrong
/// source field fails as loudly as one that copies nothing.
#[test]
fn every_engine_counter_reaches_the_trace_line() {
    let counters = distinct_engine_counters();
    let stats =
        super::theory_layer_stats(&axeyum_cnf::NativeLayerStats::default(), Some(&counters));
    for (name, got, want) in forwarding_table(&stats, &counters) {
        assert_eq!(
            got,
            Some(want),
            "`{name}` did not reach the trace line; `n/a` there reads as \
             'not measured' about a counter the engine measured"
        );
    }

    // The other half of the contract: a theory with no feasibility engine must
    // still report `None` (rendered `n/a`) and never a manufactured zero.
    let none = super::theory_layer_stats(&axeyum_cnf::NativeLayerStats::default(), None);
    assert_eq!(
        none.final_check_core_widenings, None,
        "absent engine must read `n/a`, not `0`"
    );
    assert_eq!(none.simplex_pivots, None, "absent engine must read `n/a`");
}

/// Every counter at a **distinct** value, so a forward that copies the wrong
/// source field fails as loudly as one that copies nothing.
fn distinct_engine_counters() -> crate::theory_interface::TheoryEngineCounters {
    crate::theory_interface::TheoryEngineCounters {
        simplex_pivots: 1,
        simplex_checks: 2,
        simplex_cold_restarts: 3,
        bound_retractions: 4,
        bound_assertions: 5,
        propagations: 6,
        simplex_rows: 7,
        simplex_columns: 8,
        assert_partial_conflicts: 9,
        final_check_conflicts: 10,
        final_check_core_literals: 11,
        final_check_core_widenings: 12,
        final_check_live_rows: 13,
        bound_scan_calls: 14,
        bound_scan_atoms: 15,
        pivot_cells_written: 16,
        pivot_rows_combined: 17,
        entering_scan_cells: 18,
        leaving_scan_rows: 19,
        fill_nnz_sum: 20,
        fill_samples: 21,
        bland_fallbacks: 22,
        farkas_certificates: 23,
        farkas_declined_basic_not_slack: 24,
        farkas_declined_nonbasic_problem_var: 25,
        farkas_declined_self_check: 26,
        implied_bound_passes: 27,
        implied_bound_rows_scanned: 28,
        implied_bounds_derived: 29,
        implied_bound_propagations: 30,
        decisions_on_tracked_atoms: 31,
        decisions_on_implied_atoms: 32,
        diseq_splits: 33,
        diseq_split_conflicts: 34,
        fill_cap_declines: 35,
    }
}

/// Pairs each engine counter with the [`crate::layers::TheoryLayerStats`] field
/// it must reach.
///
/// The exhaustive `let TheoryEngineCounters { … }` below carries **no** `..`
/// rest, so the compiler refuses this function the moment a counter is added.
/// That is the guard: the field list is the struct's, not the maintainer's
/// memory of it.
// One line per counter is the guard, not incidental length: shortening this by
// looping or by a macro would put the field list back under the maintainer's
// control, which is exactly what the exhaustive destructure exists to prevent.
#[allow(clippy::too_many_lines)]
fn forwarding_table(
    stats: &crate::layers::TheoryLayerStats,
    counters: &crate::theory_interface::TheoryEngineCounters,
) -> [(&'static str, Option<u64>, u64); 35] {
    let &crate::theory_interface::TheoryEngineCounters {
        simplex_pivots,
        simplex_checks,
        simplex_cold_restarts,
        bound_retractions,
        bound_assertions,
        propagations,
        simplex_rows,
        simplex_columns,
        assert_partial_conflicts,
        final_check_conflicts,
        final_check_core_literals,
        final_check_core_widenings,
        final_check_live_rows,
        bound_scan_calls,
        bound_scan_atoms,
        pivot_cells_written,
        pivot_rows_combined,
        entering_scan_cells,
        leaving_scan_rows,
        fill_nnz_sum,
        fill_samples,
        bland_fallbacks,
        farkas_certificates,
        farkas_declined_basic_not_slack,
        farkas_declined_nonbasic_problem_var,
        farkas_declined_self_check,
        implied_bound_passes,
        implied_bound_rows_scanned,
        implied_bounds_derived,
        implied_bound_propagations,
        decisions_on_tracked_atoms,
        decisions_on_implied_atoms,
        diseq_splits,
        diseq_split_conflicts,
        fill_cap_declines,
    } = counters;

    [
        ("simplex_pivots", stats.simplex_pivots, simplex_pivots),
        ("simplex_checks", stats.simplex_checks, simplex_checks),
        (
            "simplex_cold_restarts",
            stats.simplex_cold_restarts,
            simplex_cold_restarts,
        ),
        (
            "bound_retractions",
            stats.bound_retractions,
            bound_retractions,
        ),
        ("bound_assertions", stats.bound_assertions, bound_assertions),
        (
            "theory_propagations_offered",
            stats.theory_propagations_offered,
            propagations,
        ),
        ("simplex_rows", stats.simplex_rows, simplex_rows),
        ("simplex_columns", stats.simplex_columns, simplex_columns),
        (
            "assert_partial_conflicts",
            stats.assert_partial_conflicts,
            assert_partial_conflicts,
        ),
        (
            "final_check_conflicts",
            stats.final_check_conflicts,
            final_check_conflicts,
        ),
        (
            "final_check_core_literals",
            stats.final_check_core_literals,
            final_check_core_literals,
        ),
        (
            "final_check_core_widenings",
            stats.final_check_core_widenings,
            final_check_core_widenings,
        ),
        (
            "final_check_live_rows",
            stats.final_check_live_rows,
            final_check_live_rows,
        ),
        ("bound_scan_calls", stats.bound_scan_calls, bound_scan_calls),
        ("bound_scan_atoms", stats.bound_scan_atoms, bound_scan_atoms),
        (
            "pivot_cells_written",
            stats.pivot_cells_written,
            pivot_cells_written,
        ),
        (
            "pivot_rows_combined",
            stats.pivot_rows_combined,
            pivot_rows_combined,
        ),
        (
            "entering_scan_cells",
            stats.entering_scan_cells,
            entering_scan_cells,
        ),
        (
            "leaving_scan_rows",
            stats.leaving_scan_rows,
            leaving_scan_rows,
        ),
        ("fill_nnz_sum", stats.fill_nnz_sum, fill_nnz_sum),
        ("fill_samples", stats.fill_samples, fill_samples),
        ("bland_fallbacks", stats.bland_fallbacks, bland_fallbacks),
        (
            "farkas_certificates",
            stats.farkas_certificates,
            farkas_certificates,
        ),
        (
            "farkas_declined_basic_not_slack",
            stats.farkas_declined_basic_not_slack,
            farkas_declined_basic_not_slack,
        ),
        (
            "farkas_declined_nonbasic_problem_var",
            stats.farkas_declined_nonbasic_problem_var,
            farkas_declined_nonbasic_problem_var,
        ),
        (
            "farkas_declined_self_check",
            stats.farkas_declined_self_check,
            farkas_declined_self_check,
        ),
        (
            "implied_bound_passes",
            stats.implied_bound_passes,
            implied_bound_passes,
        ),
        (
            "implied_bound_rows_scanned",
            stats.implied_bound_rows_scanned,
            implied_bound_rows_scanned,
        ),
        (
            "implied_bounds_derived",
            stats.implied_bounds_derived,
            implied_bounds_derived,
        ),
        (
            "implied_bound_propagations",
            stats.implied_bound_propagations,
            implied_bound_propagations,
        ),
        (
            "decisions_on_tracked_atoms",
            stats.decisions_on_tracked_atoms,
            decisions_on_tracked_atoms,
        ),
        (
            "decisions_on_implied_atoms",
            stats.decisions_on_implied_atoms,
            decisions_on_implied_atoms,
        ),
        ("diseq_splits", stats.diseq_splits, diseq_splits),
        (
            "diseq_split_conflicts",
            stats.diseq_split_conflicts,
            diseq_split_conflicts,
        ),
        (
            "fill_cap_declines",
            stats.fill_cap_declines,
            fill_cap_declines,
        ),
    ]
}

// ------------------------------------------------- the warm adapter's atom map

/// A theory with two atoms up front and a third registered **on demand**, whose
/// only rule is that the late atom may not hold.
///
/// The conflict names the literal `assert` was just handed, so the core always
/// contains a current-decision-level literal — the same requirement
/// [`CubeTheory`] documents and for the same reason.
struct LateAtomTheory {
    /// Set by the test between solves; the next `take_new_atoms` registers.
    arm: std::rc::Rc<std::cell::Cell<bool>>,
    /// Atoms registered so far; the next atom takes this index.
    atoms: usize,
    /// The late atom's index, once registered.
    late: Option<usize>,
    values: Vec<Option<bool>>,
    trail: Vec<usize>,
    marks: Vec<usize>,
}

impl LateAtomTheory {
    fn new(atoms: usize, arm: std::rc::Rc<std::cell::Cell<bool>>) -> Self {
        Self {
            arm,
            atoms,
            late: None,
            values: vec![None; atoms],
            trail: Vec::new(),
            marks: Vec::new(),
        }
    }
}

impl TheorySolver for LateAtomTheory {
    fn assert(&mut self, atom: usize, value: bool) -> Result<(), Vec<TheoryLit>> {
        if atom >= self.values.len() {
            self.values.resize(atom + 1, None);
        }
        self.values[atom] = Some(value);
        self.trail.push(atom);
        if self.late == Some(atom) && value {
            return Err(vec![TheoryLit { atom, value: true }]);
        }
        Ok(())
    }

    fn push(&mut self) {
        self.marks.push(self.trail.len());
    }

    fn pop(&mut self) {
        let bound = self.marks.pop().unwrap_or(0);
        while self.trail.len() > bound {
            let atom = self.trail.pop().expect("trail above its own mark");
            self.values[atom] = None;
        }
    }

    fn propagate(&self) -> Vec<TheoryProp> {
        Vec::new()
    }

    fn take_new_atoms(&mut self) -> usize {
        if self.late.is_some() || !self.arm.get() {
            return 0;
        }
        self.late = Some(self.atoms);
        self.atoms += 1;
        1
    }
}

/// A warm adapter must map a late-registered atom onto the variable the CORE
/// appended it at — and on a warm object that is **not** where a mirrored
/// counter says.
///
/// The adapter used to keep its own `next_var`, seeded from the
/// construction-time variable count and bumped once per registered atom. That
/// is exact only while registration is the one thing that moves the core's
/// count: true for a one-shot solve, false here, because
/// `NativeIncrementalCdcl::add_clause` grows the namespace between solves with
/// nothing telling the adapter. ADR-1911 replaced the counter with the count
/// the core reports into `NativeTheory::take_new_atoms`.
///
/// # Why this guard is a VERDICT and not an assertion
///
/// The adapter carries
/// `debug_assert_eq!(self.atom_for_var.len(), var, "variable indices are
/// dense")`, and the note that found this bug expected that to be what fires.
/// **It does not fire on this fixture, in debug or in release.** It compares
/// two counters the adapter owns, and a stale `next_var` keeps them consistent
/// with each other while both run behind the core — so the misalignment is
/// invisible to it by construction. Measured, not reasoned: with the fix
/// reverted this test reports `Unsat` for a satisfiable query under
/// `--release` **and** under the default debug profile, with no assertion
/// raised.
///
/// The shape: two variables and two atoms are decided in a first solve; then
/// clauses over two FRESH variables are added, which is the growth a mirroring
/// adapter cannot see; then the theory registers one atom. The core appends it
/// at variable 4. A mirrored counter says variable 2 — which the added clauses
/// force TRUE — so the theory's "this atom may not hold" is enforced against
/// somebody else's clause variable and refutes a satisfiable database.
#[test]
fn a_warm_adapter_maps_a_late_atom_onto_the_variable_the_core_appended_it_at() {
    use axeyum_cnf::{CnfLit, CnfVar, IncrementalSolveOutcome, NativeIncrementalCdcl};

    /// `lit(3)` is variable index 2, positive; `lit(-3)` its negation.
    fn lit(signed: i64) -> CnfLit {
        let var = CnfVar::new(usize::try_from(signed.abs()).expect("positive") - 1)
            .expect("variable index in range");
        let positive = CnfLit::positive(var);
        if signed < 0 {
            positive.negated()
        } else {
            positive
        }
    }

    let arm = std::rc::Rc::new(std::cell::Cell::new(false));
    let mut theory = LateAtomTheory::new(2, std::rc::Rc::clone(&arm));
    let adapter = super::NativeTheoryAdapter::new(&mut theory, 2, 2, None);
    let mut solver = NativeIncrementalCdcl::warm_theory(adapter);

    // Two variables, both atoms, both free of any theory rule.
    solver.add_clause(&[lit(1), lit(2)]);
    assert_eq!(solver.variable_count(), 2, "two variables so far");
    let first = solver.solve(&[], None, 10_000);
    assert!(
        matches!(first, IncrementalSolveOutcome::Sat(_)),
        "first solve must be satisfiable: {first:?}"
    );

    // The growth a mirroring adapter never hears about: two fresh variables
    // (indices 2 and 3) that belong to clauses, not to atoms. Together the two
    // clauses entail x3 without either being a level-zero unit, so x3 is forced
    // only once the search decides — i.e. AFTER registration, which is what
    // makes the misalignment observable rather than merely deaf.
    solver.add_clause(&[lit(3), lit(4)]);
    solver.add_clause(&[lit(3), lit(-4)]);
    assert_eq!(
        solver.variable_count(),
        4,
        "add_clause grows the namespace with no theory involvement"
    );

    arm.set(true);
    let second = solver.solve(&[], None, 10_000);

    // The VERDICT first: this is the half a release build can observe, and the
    // half that makes the defect a wrong answer rather than a bookkeeping slip.
    let IncrementalSolveOutcome::Sat(model) = second else {
        panic!(
            "a satisfiable database was refuted -- the late atom was mapped \
             onto a clause variable: {second:?}"
        );
    };

    // Model validity, replayed against BOTH the clauses and the theory rule.
    // Not model EQUALITY with a one-shot solve: a warm solver enters its second
    // solve holding the previous solve's saved phases, so its model differs and
    // is meant to.
    let values = model.values();
    assert!(
        values[0] || values[1],
        "clause [x1, x2] unsatisfied by {values:?}"
    );
    assert!(values[2], "x3 is entailed by the two clauses: {values:?}");
    assert!(
        !values[4],
        "the late atom's variable must be false -- the theory forbids it: {values:?}"
    );

    assert_eq!(
        solver.variable_count(),
        5,
        "the core appends the registered atom at its current count"
    );
    // The map, read directly: atom 2 is the late one and it must name variable
    // 4, not the 2 a mirrored counter would still be holding.
    assert_eq!(
        solver.theory().var_for_atom,
        vec![0, 1, 4],
        "the late atom must map onto the variable the core appended"
    );
    assert_eq!(
        solver.theory().atom_for_var,
        vec![Some(0), Some(1), None, None, Some(2)],
        "the clause variables between the atoms are not atoms"
    );
}
