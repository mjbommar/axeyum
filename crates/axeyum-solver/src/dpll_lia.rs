//! Boolean-structured linear arithmetic (`QF_LIA`, `QF_LRA`, and their
//! combination `QF_LIRA`) by lazy-SMT / DPLL(T) over the exact-rational
//! simplices.
//!
//! The conjunctive procedures decide a *conjunction* of linear constraints —
//! [`crate::check_with_lia_simplex`] for integers (ADR-0020),
//! [`crate::check_with_lra`] for reals (ADR-0015). This module lifts them to
//! **arbitrary Boolean structure** (disjunctions, implications, negations of
//! arithmetic atoms, over both sorts at once):
//!
//! 1. **Abstract** every linear-arithmetic order atom to a fresh Boolean
//!    proposition (equality `a = b` split to `(a <= b) AND (a >= b)`), tagging
//!    each by its theory (`Int`/`Real`), and keep the Boolean structure.
//! 2. **Decide the skeleton** (pure Boolean) for a truth assignment.
//! 3. **Theory-check** each theory's implied conjunction independently — integers
//!    and reals share no sort, so the combination is just propositional (no
//!    interface equalities). `sat` in both ⇒ build and replay a model; `unsat` in
//!    either ⇒ block the minimized conflict core and retry.
//!
//! Soundness: every model induces a skeleton-satisfying truth assignment whose
//! per-theory conjunctions are each satisfiable; the loop returns `sat` only
//! after replaying the original assertions, and `unsat` only when the skeleton
//! plus learned lemmas is propositionally unsatisfiable. A round budget bounds
//! the search (`unknown`, never wrong).

use crate::MonotonicInstant as Instant;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::time::Duration;

use axeyum_cnf::{CnfClause, CnfLit, CnfVar, IncrementalSat, SatError, SatResult};
use axeyum_ir::{
    Op, Sort, SymbolId, TermArena, TermId, TermNode, Value, eval, well_founded_default,
};

use crate::backend::{CheckResult, SolverConfig, SolverError, UnknownKind, UnknownReason};
use crate::lra::{
    check_with_lia_opaque_apps, check_with_lia_opaque_apps_within_node_cap,
    check_with_lia_opaque_apps_within_nodes, check_with_lia_simplex_within, check_with_lra,
    check_with_lra_within, lia_lp_relaxation_unsat_core,
};
use crate::model::Model;
use crate::proof::{UnsatProof, UnsatProofOutcome, export_qf_bv_unsat_proof};

const ATOM_PREFIX: &str = "!arith_atom_";
const MAX_DPLL_ROUNDS: usize = 10_000;
const MAX_INITIAL_BOUND_MUTEX_LEMMAS: usize = 8_192;
const MAX_INITIAL_BOUND_IMPLICATION_LEMMAS: usize = 4_096;
const MAX_INITIAL_BOUND_IMPLICATION_ATOMS: usize = 512;
/// The input bound [`initial_int_bound_mutex_lemmas`] never had, at the value
/// its sibling [`MAX_INITIAL_BOUND_IMPLICATION_ATOMS`] uses.
///
/// **Crossing it is recorded on every run; DECLINING on it happens only under
/// `AXEYUM_LIA_INITIAL_BOUND_MUTEX_ATOM_CAP=1`.** The two halves are separate
/// deliberately. The record is the census surface the pass did not have — an
/// empty lemma vector is also what a pass that ran and found nothing returns,
/// so without it the two readings are the same bytes. The decline is a
/// CAPABILITY change, not an optimisation: skipping the pass drops valid
/// lemmas, and ADR-2055 measured an enforced cap of this shape costing 18 clean
/// exits and turning one `sat` into an abort. It ships `Off` and the cost of
/// turning it on is measured rather than assumed.
const MAX_INITIAL_BOUND_MUTEX_ATOMS: usize = 512;
/// Width above which a **retained** theory core counts against
/// [`MAX_DYNAMIC_LARGE_CORE_LITERALS`].
///
/// This is an accounting threshold, not an admission gate: it describes what the
/// warm propositional solver actually receives, which is the quantity that
/// budget was measured against. Until 2026-08-21 the same constant also decided
/// whether deletion minimization was *attempted*, and the two jobs pull in
/// opposite directions -- see [`MINIMIZATION_ORACLE_CALL_BUDGET`].
const WIDE_THEORY_CORE_ATOMS: usize = 128;
const MAX_TWO_EDGE_DIFF_EDGES: usize = 512;

axeyum_ir::cap_lever! {
    /// The effective value of [`MAX_TWO_EDGE_DIFF_EDGES`]: the compiled default, or
    /// `AXEYUM_MAX_TWO_EDGE_DIFF_EDGES` when that variable is set.
    ///
    /// A measurement lever, not a tuning knob. With the variable unset this is
    /// exactly `MAX_TWO_EDGE_DIFF_EDGES`, so the shipped binary is unchanged; a malformed
    /// value is refused rather than silently defaulted. See
    /// [`axeyum_ir::config_lever`] for the contract.
    fn max_two_edge_diff_edges() -> usize = "AXEYUM_MAX_TWO_EDGE_DIFF_EDGES" or MAX_TWO_EDGE_DIFF_EDGES;
}

const MAX_BELLMAN_FORD_DIFF_EDGES: usize = 256;

axeyum_ir::cap_lever! {
    /// The effective value of [`MAX_BELLMAN_FORD_DIFF_EDGES`]: the compiled default, or
    /// `AXEYUM_MAX_BELLMAN_FORD_DIFF_EDGES` when that variable is set.
    ///
    /// A measurement lever, not a tuning knob. With the variable unset this is
    /// exactly `MAX_BELLMAN_FORD_DIFF_EDGES`, so the shipped binary is unchanged; a malformed
    /// value is refused rather than silently defaulted. See
    /// [`axeyum_ir::config_lever`] for the contract.
    fn max_bellman_ford_diff_edges() -> usize = "AXEYUM_MAX_BELLMAN_FORD_DIFF_EDGES" or MAX_BELLMAN_FORD_DIFF_EDGES;
}

const MAX_DYNAMIC_BOUND_CONFLICT_BATCH: usize = 32;
const MAX_DYNAMIC_AFFINE_BOUND_CONFLICT_BATCH: usize = 1;
/// Joint pre-SAT admission boundary for very large arithmetic skeletons.
///
/// Neither dimension alone is sufficient evidence of risk: Axeyum handles
/// large flat atom sets and large mostly-Boolean skeletons elsewhere. Decline
/// only when both stable, pre-solve counts cross the boundary.
///
/// **This is a floor, not the decision.** A query crossing it is still admitted
/// if it lies inside the measured-safe envelope below, so these two numbers
/// have not moved and do not need to: nothing is refused on them alone.
///
/// # The justification this replaces, and why it had to be replaced
///
/// From 2026-08-08 (`d599b682f`) to 2026-09-08 this pair was justified by:
/// "the SAL `pursuit-safety-16.smt2` combination (1,447 arithmetic atoms and
/// 4,733 CNF variables) made `BatSat` allocate past an 8 GiB process ceiling on
/// its third solve with only two learned clauses, before its cooperative
/// deadline poll."
///
/// **`BatSat` is not on this path.** ADR-1703 (`317be80fe`, 2026-09-05) made
/// the native CDCL core the SAT engine everywhere; [`BoolSkeletonSolver::sat`]
/// is an `IncrementalSat`, which is now a `NativeIncrementalCdcl`, and the
/// field the justification blames — `IncrementalBatSat` — occurs nowhere in
/// `crates/`. Not one line of this file changed on 2026-09-05, so nothing
/// could have reported it: the measurement simply stopped describing anything,
/// and stood for 28 more days. That is the failure mode
/// `scripts/check-admission-limit-basis.py` now catches, and this constant is
/// its founding case.
const MAX_PRE_SAT_ARITH_ATOMS: usize = 1_024;
const MAX_PRE_SAT_CNF_VARS: usize = 4_096;
/// Measured-safe envelope above the joint pre-SAT trigger. **This** is what
/// decides admission; crossing the trigger alone refuses nothing.
///
/// # Re-derived 2026-09-08 against the native CDCL core
///
/// Method: every `QF_LIA` reference-only loss file that declines here
/// (`bench-results/parity-losses-20260905/QF_LIA.txt`, 10 of the 26 remaining)
/// run through `smtcomp_cli --timeout-ms 24000` in release, `taskset -c 0-7`,
/// each inside a `systemd-run --scope -p MemoryMax=8G -p MemorySwapMax=0`
/// confinement — the same 8 GiB ceiling the old justification cites — with this
/// envelope at its committed value and again at `usize::MAX`, the two arms run
/// back to back on each file so host load drifts across the pair rather than
/// across the arms. Shared dev box, load average 16-31; **peak RSS and verdicts
/// are the load-robust quantities and are what this bound rests on.**
///
/// | atoms / CNF vars | admitted (peak RSS) | refused (peak RSS) |
/// | --- | --- | --- |
/// | 9,846 / 12,155 (`BART-PT-020/RF-13`) | **sat**, 71.3 MiB | unknown, 72.5 MiB |
/// | 2,850 / 6,533 (`bofill ex8280`, `ex9600`) | **sat**, 37.6 MiB | unknown, 37.4 MiB |
/// | 3,992 / 9,205 (`bofill ex13800` + 3) | unknown, 41.5 MiB | unknown, 42.0 MiB |
/// | 3,076 / 6,365 (`convert-jpg2gif-1423`) | unknown, 35.9 MiB | unknown, 35.8 MiB |
///
/// **Three of the ten refusals are decided when the envelope is removed, and
/// peak RSS moves by at most 0.5 % in either direction on every file.** At
/// 9,846 atoms — 7.7x the old envelope — the whole process peaks at 71 MiB,
/// which is 1/115th of the ceiling this bound cites. There is no measured
/// memory risk anywhere in the region it was refusing.
///
/// The cited control refutes it a second way: `pursuit-safety-16.smt2` is
/// `QF_LRA`, does **not** reach this gate through the shipped front door
/// (measured: no boundary decline in either arm), and peaks at 3.47 GiB
/// identically with the envelope raised or not. The bound does not protect the
/// case it names.
///
/// So the envelope is set to the largest point measured safe, rounded up to the
/// next power of two in each dimension, and **not extrapolated beyond it**:
/// above this, nobody has measured, and unmeasured is not the same as safe.
/// Keep the exception conjunctive so neither dimension alone can admit a
/// previously excluded large skeleton.
///
/// # What this costs, stated plainly
///
/// The seven files that stay `unknown` now spend the caller's whole budget
/// (~24 s) instead of stopping at [`OVERSIZED_ADMISSION_PROBE_BUDGET`] (~10 s).
/// Under PAR-2 an `unknown` scores the same either way and each file has its own
/// budget, so the three recovered decisions are a straight gain; the cost is
/// wall-clock on a sweep, not score. Recorded here rather than left for someone
/// to rediscover.
///
/// # What is still owed
///
/// A rectangle in (atoms, CNF vars) is the wrong shape for a memory bound at
/// all — ADR-1752 already replaced exactly this pattern in `lra_online`
/// (`MAX_ONLINE_LRA_ATOMS`, a flat atom cap) with a byte budget and measured
/// per-atom costs. Doing the same here is the real fix and needs an ADR; this
/// is a re-derivation of the existing shape against the engine that actually
/// runs, not a redesign.
const MAX_MODERATE_PRE_SAT_ARITH_ATOMS: usize = 10_240;
const MAX_MODERATE_PRE_SAT_CNF_VARS: usize = 16_384;

/// A/B lever (ADR-2020, **off by default — the shipped arm is the unset one**):
/// override the moderate envelope above from the environment, so one binary can
/// measure both arms.
///
/// # Why this exists
///
/// The envelope's own re-derivation (`832c2afd0`, 2026-09-08, the doc comment
/// above) is a **memory** justification, and it measured peak RSS at **71 MiB**
/// on the largest admitted point — `1/115th` of the 8 GiB ceiling the bound
/// cites — with peak RSS moving by at most **0.5 %** in either arm on every
/// file. It then set the envelope to the largest point *measured* and said so
/// plainly: *"above this, nobody has measured, and unmeasured is not the same
/// as safe."*
///
/// [ADR-2015]'s held-set replay census shows this boundary is now the **single
/// largest binding cause** of our ground checker declining our own instantiated
/// conjunction — 22 of the 78 declining replays — at `atoms ≈ 14.7 k` /
/// `cnf_vars ≈ 24 k`, i.e. **1.4x** the measured-safe point on a bound whose
/// measured memory headroom was two orders of magnitude. So "nobody has
/// measured" is the actual state of the region that is refusing these queries,
/// and measuring it is the point of this knob.
///
/// This is a **measurement lever, not a policy change**: unset (or empty, or
/// unparseable) it returns the shipped constants byte for byte, so the default
/// build is unaffected. It is read once per process.
///
/// Format: `AXEYUM_GROUND_DECIDE_PRESAT_ENVELOPE=<atoms>,<cnf_vars>`.
fn moderate_pre_sat_envelope() -> (usize, usize) {
    static ENVELOPE: std::sync::OnceLock<(usize, usize)> = std::sync::OnceLock::new();
    *ENVELOPE.get_or_init(|| {
        parse_moderate_pre_sat_envelope(
            std::env::var("AXEYUM_GROUND_DECIDE_PRESAT_ENVELOPE")
                .ok()
                .as_deref(),
        )
    })
}

/// Parses [`moderate_pre_sat_envelope`]'s spelling. Split out so the OFF/ON
/// polarity is testable without touching process environment: **every**
/// rejected spelling must return the shipped pair, because a lever that fails
/// open would silently measure the shipped arm against itself.
fn parse_moderate_pre_sat_envelope(raw: Option<&str>) -> (usize, usize) {
    let shipped = (
        MAX_MODERATE_PRE_SAT_ARITH_ATOMS,
        MAX_MODERATE_PRE_SAT_CNF_VARS,
    );
    let Some(raw) = raw else { return shipped };
    let Some((atoms, vars)) = raw.trim().split_once(',') else {
        return shipped;
    };
    let (Ok(atoms), Ok(vars)) = (atoms.trim().parse::<usize>(), vars.trim().parse::<usize>())
    else {
        return shipped;
    };
    // A zero in either dimension would refuse everything rather than admit it:
    // that is the opposite of this lever's direction, so it is not a spelling.
    if atoms == 0 || vars == 0 {
        return shipped;
    }
    (atoms, vars)
}
/// Explicit, absolute wall-clock cap on the bounded online-probe fallback
/// [`arith_dpll_admission_preflight`] tries for a non-difference-logic query
/// that would otherwise decline outright on the boundary above (S2-followup,
/// `docs/plan/archive/lanes/s2-followup-lia-probe.md`).
///
/// **Absolute, not proportional.** The two `QF_LIA/bofill-scheduling` files
/// this recovers refute inside [`crate::lia_theory::check_qf_lia_online_cdclt`]'s
/// own root-propagation fixpoint (`decisions=0`) only once handed at least
/// ~7 s — measured on an idle host, `taskset`-pinned, repeatable within
/// ~40 ms — and, oddly, the search consumes very close to whatever larger
/// budget it is given rather than converging on one intrinsic completion
/// time once above that floor (7.0 s at a 7 s cap, ~30 s at a 30 s cap,
/// `decisions=0` throughout). A *proportional* share of the caller's
/// timeout — the shape [`online_lia_probe_config`] already uses for the
/// non-oversized case — is therefore not "cheap" here: it costs exactly as
/// much as whatever cap is picked, for files that also fail to decide on it.
/// 10 s is a fixed margin over the measured ~7-8 s floor.
const OVERSIZED_ADMISSION_PROBE_BUDGET: Duration = Duration::from_secs(10);
/// Total literals retained in dynamically learned, unminimized theory cores.
///
/// A wide core is the fail-closed fallback when deterministic minimization is
/// itself too expensive.  Repeatedly feeding such clauses back into the warm
/// propositional solver can make one later SAT round allocate far faster than
/// its cooperative deadline callback is polled.  The public `QF_LRA`
/// `sal/tgc/tgc_io-safe-20.smt2` case demonstrated the failure mode: 24 cores of
/// roughly 430 literals were enough for `BatSat` to grow from 1.8 GiB to the
/// external 8 GiB ceiling and abort the process before the 24-second timeout.
/// Bound the retained wide-core work deterministically and return a first-class
/// resource limit before starting the next SAT round.  Small/minimized cores do
/// not consume this budget.
const MAX_DYNAMIC_LARGE_CORE_LITERALS: usize = 8_192;

/// Deterministic work budget for deletion-based theory-core minimization,
/// counted in **conjunctive theory-oracle calls** and cumulative over the
/// lifetime of one [`IncrementalArithDpll`].
///
/// **Why a budget and not a width gate.** Until 2026-08-21 a core wider than
/// [`WIDE_THEORY_CORE_ATOMS`] was not minimized *at all*, reasoning that
/// minimization costs one oracle call per atom. Width is only a proxy for that
/// cost, and it is the wrong proxy in the worst possible direction: the cores too
/// wide to minimize are exactly the cores whose width then exhausts
/// [`MAX_DYNAMIC_LARGE_CORE_LITERALS`], so the solve declined for want of the
/// narrow clauses it had refused to narrow. Measured over the pinned `QF_UFLIA`
/// competition list -- see the linear-arithmetic deficit diagnosis of 2026-08-21
/// under `docs/research/05-algorithms/`, section 5.2 -- 48 files
/// returned `unknown` after a median 1.3 s of a 24 s budget, reporting
/// `core_src_minimized=0` beside `core_src_large=24` averaging 351 literals each.
///
/// **Why oracle calls and not wall clock.** Determinism is a public API promise
/// here, and a wall-clock budget would make the learned clause set -- and so the
/// verdict on a marginal instance -- a function of machine load. One deletion
/// candidate is exactly one conjunctive theory solve, so oracle calls are both
/// machine-independent and directly proportional to the cost being rationed. The
/// pre-existing deadline poll inside [`minimize_core`] stays as the outer safety
/// bound, because a single oracle call can run for tens of seconds; it is simply
/// no longer the only thing bounding this work.
///
/// **Why this size.** Fully minimizing every wide core the measured `QF_UFLIA`
/// solves produce costs about 8.4k calls (24 cores of roughly 351 atoms). Four
/// full deletion passes over the entire retained-wide-literal budget covers that
/// with headroom for solves several times as conflict-heavy, while keeping the
/// worst case bounded by a number rather than by a clock. Exhaustion is not an
/// error: a partially minimized core is still a valid conflict core, and the loop
/// retains it as [`ArithCoreSource::Large`].
const MINIMIZATION_ORACLE_CALL_BUDGET: usize = 4 * MAX_DYNAMIC_LARGE_CORE_LITERALS;

/// The arithmetic theory an atom belongs to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Theory {
    Int,
    Real,
}

/// Hard cap on Boolean symbols a refutation's propositional half may have to be
/// verified by exhaustive enumeration; above it the certificate is declined.
const MAX_CERTIFIABLE_BOOLS: usize = 22;

/// One literal of a learned theory lemma: the atom's proposition, the truth it
/// took in the conflict, the arithmetic literal (atom or its negation) used to
/// re-check the lemma, and the theory that decides it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ArithLemmaLiteral {
    /// The fresh Boolean proposition standing for the atom.
    pub prop: SymbolId,
    /// The truth value the proposition took in the (infeasible) assignment.
    pub truth: bool,
    /// The arithmetic literal: the atom term when `truth`, else its negation.
    pub literal: TermId,
    theory: Theory,
}

/// A checkable refutation of a Boolean-structured linear-arithmetic query: the
/// Boolean skeleton plus the learned theory lemmas (each an infeasible core).
/// [`Self::verify`] re-checks it independently of the search: every lemma core is
/// re-decided `unsat` by its theory's exact procedure, and the skeleton with all
/// lemma clauses is shown propositionally unsatisfiable by enumeration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArithDpllRefutation {
    /// The Boolean skeleton (one term per assertion, arithmetic atoms as props).
    pub skeleton: Vec<TermId>,
    /// The learned theory lemmas; each is an infeasible core of arithmetic
    /// literals from a single theory.
    pub lemmas: Vec<Vec<ArithLemmaLiteral>>,
    /// DRAT proof for the propositional closure when exhaustive checking would
    /// exceed the verifier's bounded-enumeration threshold.
    pub propositional_proof: Option<UnsatProof>,
}

/// The outcome of [`certify_arith_dpll_unsat`].
#[derive(Debug, Clone)]
pub enum ArithDpllOutcome {
    /// Satisfiable, with a replayed model.
    Sat(Model),
    /// Unsatisfiable, with a self-checked refutation.
    Unsat(ArithDpllRefutation),
    /// Undecided / not certifiable, with a reason.
    Unknown(UnknownReason),
}

/// Decides a Boolean-structured linear-arithmetic query and, on `unsat`, returns
/// a self-checked [`ArithDpllRefutation`].
///
/// # Errors
///
/// Returns [`SolverError::Unsupported`] for input outside Boolean-structured
/// linear arithmetic or with too many Boolean symbols to verify; or
/// [`SolverError::Backend`] if the refutation fails its own check (a soundness
/// alarm).
pub fn certify_arith_dpll_unsat(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<ArithDpllOutcome, SolverError> {
    let run = run_arith_dpll_mode(arena, assertions, config, true)?;
    match run.result {
        CheckResult::Sat(model) => Ok(ArithDpllOutcome::Sat(model)),
        CheckResult::Unknown(reason) => Ok(ArithDpllOutcome::Unknown(reason)),
        CheckResult::Unsat => {
            let mut refutation = ArithDpllRefutation {
                skeleton: run.skeleton,
                lemmas: run.lemmas,
                propositional_proof: None,
            };
            refutation.attach_large_propositional_proof(arena)?;
            if refutation.verify_for(arena, assertions)? {
                Ok(ArithDpllOutcome::Unsat(refutation))
            } else {
                Err(SolverError::Backend(
                    "arith-dpll refutation failed its own self-check".to_string(),
                ))
            }
        }
    }
}

impl ArithDpllRefutation {
    fn propositional_assertions(&self, arena: &mut TermArena) -> Result<Vec<TermId>, SolverError> {
        let mut assertions = self.skeleton.clone();
        for lemma in &self.lemmas {
            let mut clause = None;
            for literal in lemma {
                let prop = arena.var(literal.prop);
                let term = if literal.truth {
                    arena.not(prop)?
                } else {
                    prop
                };
                clause = Some(match clause {
                    None => term,
                    Some(previous) => arena.or(previous, term)?,
                });
            }
            assertions.push(clause.ok_or_else(|| {
                SolverError::Backend("arith-dpll refutation has an empty lemma".to_owned())
            })?);
        }
        Ok(assertions)
    }

    fn attach_large_propositional_proof(
        &mut self,
        arena: &mut TermArena,
    ) -> Result<(), SolverError> {
        if self.bool_symbols(arena).len() <= MAX_CERTIFIABLE_BOOLS {
            return Ok(());
        }
        let assertions = self.propositional_assertions(arena)?;
        self.propositional_proof = match export_qf_bv_unsat_proof(arena, &assertions)? {
            UnsatProofOutcome::Proved(proof) => Some(proof),
            UnsatProofOutcome::Satisfiable => {
                return Err(SolverError::Backend(
                    "arith-dpll propositional closure unexpectedly satisfiable".to_owned(),
                ));
            }
            UnsatProofOutcome::Inconclusive => {
                return Err(SolverError::Unsupported(
                    "arith-dpll propositional proof search exhausted its budget".to_owned(),
                ));
            }
        };
        Ok(())
    }

    /// Verifies this refutation **as evidence for `assertions`** (ADR-2170): it
    /// independently rebuilds the Boolean abstraction of `assertions` and
    /// requires
    ///
    /// 1. the carried skeleton to be exactly that abstraction, and
    /// 2. every lemma literal to be the literal of *its own proposition's* atom
    ///    in that abstraction — same atom term, same polarity, same theory —
    ///
    /// and only then runs [`Self::verify`].
    ///
    /// Both bindings are needed. [`Self::verify`] alone never reads the
    /// assertions. The skeleton alone is not enough either: propositions are
    /// named by first-seen order, so `[x >= 1, x <= 0]` and `[x >= 1, y <= 0]`
    /// abstract to the same skeleton, and the first one's lemma (theory-unsat
    /// over `1 <= x, x <= 0`) would close the second one's skeleton. Condition 2
    /// is what makes the propositional clause `¬p0 ∨ ¬p1` a consequence of the
    /// checked problem rather than of some other one.
    ///
    /// # Errors
    ///
    /// Returns the same errors as [`Self::verify`], plus abstraction errors for
    /// unsupported source assertions.
    pub fn verify_for(
        &self,
        arena: &TermArena,
        assertions: &[TermId],
    ) -> Result<bool, SolverError> {
        let mut scratch = arena.clone();
        let mut abstractor = ArithAbstractor::default();
        let expected = assertions
            .iter()
            .map(|&assertion| abstractor.abstract_term(&mut scratch, assertion))
            .collect::<Result<Vec<_>, _>>()?;
        if expected != self.skeleton {
            return Ok(false);
        }
        abstractor.intern_negative_literals(&mut scratch)?;
        // Fresh proposition numbers recur across different queries. The
        // skeleton alone does not bind the meaning of a learned clause.
        let atoms: HashMap<_, _> = abstractor.atoms.iter().map(|a| (a.prop, a)).collect();
        for lit in self.lemmas.iter().flatten() {
            let Some(atom) = atoms.get(&lit.prop) else {
                return Ok(false);
            };
            if static_lemma_literal(&mut scratch, atom, lit.truth)? != *lit {
                return Ok(false);
            }
        }
        self.verify(&scratch)
    }

    /// The Boolean symbols (atom props and original Boolean variables) the
    /// refutation ranges over, in deterministic order.
    fn bool_symbols(&self, arena: &TermArena) -> Vec<SymbolId> {
        let mut set = std::collections::BTreeSet::new();
        let mut stack = self.skeleton.clone();
        let mut seen = HashSet::new();
        while let Some(t) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            match arena.node(t) {
                TermNode::Symbol(symbol) if arena.sort_of(t) == Sort::Bool => {
                    set.insert(*symbol);
                }
                TermNode::App { args, .. } => stack.extend(args.iter().copied()),
                _ => {}
            }
        }
        for lemma in &self.lemmas {
            for literal in lemma {
                set.insert(literal.prop);
            }
        }
        set.into_iter().collect()
    }

    /// Independently re-checks the refutation. Returns `Ok(true)` iff it holds.
    ///
    /// # Errors
    ///
    /// Returns [`SolverError::Unsupported`] if there are too many Boolean symbols
    /// to enumerate, or [`SolverError`] from a theory re-check or evaluation.
    pub fn verify(&self, arena: &TermArena) -> Result<bool, SolverError> {
        // (1) Every lemma core is a genuine theory contradiction.
        for lemma in &self.lemmas {
            let lits: Vec<TermId> = lemma.iter().map(|l| l.literal).collect();
            if lits.is_empty() {
                return Ok(false);
            }
            let theory = lemma[0].theory;
            let unsat = match theory {
                Theory::Int => {
                    matches!(
                        check_with_lia_opaque_apps(arena, &lits)?,
                        CheckResult::Unsat
                    )
                }
                // ADR-2065: with the abstraction armed, a real lemma core can
                // contain an opaque atom, and the unabstracted decider answers
                // `Unsupported` on it — which would make this re-check report
                // `Ok(false)` for a refutation that is in fact sound. Ask the
                // same oracle the loop asked. Sound because the opaque oracle's
                // `Unsat` transfers to the original literals; its type has no
                // `Sat` to mistake for one.
                Theory::Real if crate::lra::opaque_real_apps_enabled() => matches!(
                    crate::lra::check_with_lra_opaque_apps_within(arena, &lits, None)?
                        .into_check_result(),
                    CheckResult::Unsat
                ),
                Theory::Real => matches!(check_with_lra(arena, &lits)?, CheckResult::Unsat),
            };
            if !unsat {
                return Ok(false);
            }
        }

        // (2) skeleton AND every lemma clause is propositionally unsatisfiable.
        let bools = self.bool_symbols(arena);
        if bools.len() > MAX_CERTIFIABLE_BOOLS {
            let Some(proof) = &self.propositional_proof else {
                return Ok(false);
            };
            let mut scratch = arena.clone();
            let assertions = self.propositional_assertions(&mut scratch)?;
            return proof.recheck_for_bool_terms(&scratch, &assertions);
        }
        let index_of: HashMap<SymbolId, usize> =
            bools.iter().enumerate().map(|(i, &s)| (s, i)).collect();
        let n = bools.len();
        for mask in 0u64..(1u64 << n) {
            let mut assignment = axeyum_ir::Assignment::new();
            for (i, &symbol) in bools.iter().enumerate() {
                assignment.set(symbol, Value::Bool((mask >> i) & 1 == 1));
            }
            let mut skeleton_holds = true;
            for &term in &self.skeleton {
                match eval(arena, term, &assignment) {
                    Ok(Value::Bool(true)) => {}
                    Ok(_) => {
                        skeleton_holds = false;
                        break;
                    }
                    Err(error) => {
                        return Err(SolverError::Backend(format!(
                            "arith-dpll verify: skeleton evaluation error: {error}"
                        )));
                    }
                }
            }
            if !skeleton_holds {
                continue;
            }
            // A lemma clause (the core's negation) is false exactly when the core
            // is fully satisfied; the refutation needs at least one clause false.
            let all_clauses_hold = self.lemmas.iter().all(|lemma| {
                let core_fully_satisfied = lemma
                    .iter()
                    .all(|l| (mask >> index_of[&l.prop]) & 1 == u64::from(l.truth));
                !core_fully_satisfied
            });
            if all_clauses_hold {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// Decides a Boolean-structured `QF_LIA` query (integer atoms only) by lazy-SMT.
///
/// A thin wrapper over [`check_with_arith_dpll`]; kept as a named entry point for
/// the integer dispatcher.
///
/// # Errors
///
/// See [`check_with_arith_dpll`].
pub fn check_with_lia_dpll(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<CheckResult, SolverError> {
    check_with_arith_dpll(arena, assertions, config)
}

/// Decides a Boolean-structured linear-arithmetic query — integer, real, or
/// combined `QF_LIRA` — by lazy-SMT over the exact-rational simplices.
///
/// # Errors
///
/// Returns [`SolverError::Unsupported`] if an assertion is not Boolean structure
/// over linear-arithmetic atoms (e.g. it mentions bit-vectors, arrays, or
/// functions), so the caller can fall back; or [`SolverError::Backend`] on a
/// replay alarm.
///
/// # ADR-2065's hand-back was deleted here, and what replaced it (ADR-2100)
///
/// This route used to answer `Unsupported` in one further case: when ADR-2065's
/// opaque-real abstraction admitted an atom the route would otherwise have
/// refused and then failed to refute the query. The stated reason was that "this
/// route's callers treat `Err(Unsupported)` as 'not mine, keep going' and `Ok`
/// as final", so an error was the only way to say "I did not decide this"
/// without taking the query away from the route that can.
///
/// **That premise no longer holds**: the dispatcher decides whether a rung's
/// non-decision stops the ladder from the rung's own ownership declaration
/// (`auto.rs`'s `route_ownership`), not from the variant it returned. This route
/// is declared to own `{Int, Real}`, so on a query that also carries an array the
/// ladder treats its `Unknown` as a decline and `array-fast-path` — the route
/// that owns the construct — runs. That is exactly what the hand-back existed to
/// achieve, and the general rule holds for every rung and every construct rather
/// than for this one rung and opaque reals. `hand_back_unless_refuted`'s own doc
/// comment named the constraint that forced it to be narrow: a repair inside the
/// route "would require this route to reason about what OTHER routes can do".
/// A declaration consulted by the ladder requires nothing of the kind.
pub fn check_with_arith_dpll(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<CheckResult, SolverError> {
    let deadline = config
        .timeout
        .and_then(|timeout| Instant::now().checked_add(timeout));
    if contains_smtlib_unspecified_arith(arena, assertions) {
        return Err(SolverError::Unsupported(
            "lazy arithmetic: integer/real division or modulo with a divisor \
             that may be zero needs an explicit SMT-LIB underspecification encoding"
                .to_owned(),
        ));
    }
    // NONLINEAR GUARD. A query carrying a genuinely nonlinear integer product is
    // outside this entry point's fragment: the legacy loop below rejects it in
    // well under a millisecond (`lra.rs`, "unsupported arithmetic atom: QF_LIA:
    // nonlinear integer multiplication"), because the abstractor cannot build a
    // simplex row for `x·y`. The online CDCL(T) probe has no such guard —
    // `lia_online::is_lia_atom` accepts `(<= (* x y) c)` and `classify` then marks
    // it `AtomKind::Unsupported`, which contributes NO row, so asserting it is a
    // no-op, no theory conflict is ever produced, and the driver enumerates until
    // its deadline. Measured on the committed `QF_NIA` parity list at the standard
    // 24 s budget: the probe spent 1.7-8.0 s per file reaching `Unknown`, and the
    // legacy rejection that follows it costs 0.2-0.6 ms. Running the cheap
    // rejection FIRST hands that time back to the nonlinear tail
    // (`nia_linearize::check_with_nia`), which is the only route that can decide
    // these at all.
    //
    // This is a *routing* change, not a fragment change: the outcome is identical
    // to today's whenever the probe declines, which is what it did on every file
    // measured. What it gives up is the case where the probe refutes a nonlinear
    // query from its purely-linear live subset alone (an unsupported atom
    // contributes no constraint, so the theory decides a relaxation and a
    // relaxation `unsat` transfers soundly). That is a real capability, so the
    // guard is ratcheted by `tests/progress_frontier.rs` (`nia_unsat`) rather than
    // argued: it is only taken when the *whole* query is nonlinear-integer, and any
    // frontier movement means it is too aggressive.
    if crate::nia_linearize::has_nonlinear_int_product(arena, assertions) {
        return Ok(
            run_arith_dpll(arena, assertions, &config_with_deadline(config, deadline))?.result,
        );
    }
    // S2 dispatch-overrun fix: evaluate the pre-SAT skeleton size admission
    // BEFORE the online probe below spends its share of the caller's
    // reserve. See [`arith_dpll_admission_preflight`] for the measured
    // defect this closes.
    let admission = arith_dpll_admission_preflight(arena, assertions, deadline)?;
    let remaining = config_with_deadline(config, deadline);
    if remaining.timeout == Some(Duration::ZERO) {
        return Ok(CheckResult::Unknown(UnknownReason {
            kind: UnknownKind::Timeout,
            detail: "linear-arithmetic admission exhausted the caller's deadline".to_owned(),
        }));
    }
    if let Some(mut reason) = admission {
        // Keep the admission refusal and the outcome of any subsequent probe.
        match oversized_admission_probe(arena, assertions, config, deadline)? {
            Some(CheckResult::Unknown(probe)) => {
                reason.detail = format!(
                    "{}; bounded online CDCL(T) probe returned [{:?}] {}",
                    reason.detail, probe.kind, probe.detail
                );
            }
            Some(decided) => return Ok(decided),
            None => {}
        }
        return Ok(CheckResult::Unknown(reason));
    }
    // Certification calls run_arith_dpll directly for its refutation artifact.
    let probe_config = online_lia_probe_config(&remaining);
    let reason =
        match crate::lia_theory::check_qf_lia_online_cdclt(arena, assertions, &probe_config)? {
            CheckResult::Sat(model) => return Ok(CheckResult::Sat(model)),
            CheckResult::Unsat => return Ok(CheckResult::Unsat),
            CheckResult::Unknown(reason) => reason,
        };
    let fallback = config_with_deadline(config, deadline);
    if fallback.timeout == Some(Duration::ZERO) {
        let detail = format!(
            "linear-arithmetic online probe exhausted the caller's deadline: {}",
            reason.detail
        );
        return Ok(CheckResult::Unknown(UnknownReason {
            kind: UnknownKind::Timeout,
            detail,
        }));
    }
    Ok(run_arith_dpll(arena, assertions, &fallback)?.result)
}

/// The share of the caller's wall clock the online CDCL(T) probe gets before the
/// legacy enumerate-and-block loop below takes the rest: **one third**.
///
/// This was `min(timeout/2, 1s)`, which on the standard 24 s budget handed the
/// online route 1 s and the legacy loop the other 23 s. It is budget-proportional
/// now, and the proportion was measured, not assumed. On the committed 200-file
/// `QF_LIA` parity list, the five files whose verdict moved at all behave like this
/// (24 s budget, sequential, load ~1-2):
///
/// | probe share | `ex3000` | `ex4320` | `ex6960` | `0006-still_live` | net |
/// |-------------|----------|----------|----------|-------------------|-----|
/// | 1 s (old)   | unknown  | unknown  | sat 15.7s| sat 20.6s         | —   |
/// | ¼ (6 s)     | unknown  | unknown  | sat 20.7s| unknown           | −1  |
/// | ⅓ (8 s)     | unsat 8.2s | unsat 8.2s | sat 22.8s | unknown        | **+1** |
/// | ½ (12 s)    | unsat 12.2s| unsat 12.2s| unknown  | unknown          | 0   |
/// | all (24 s)  | unsat 24.2s| unsat 24.2s| unknown  | unknown          | 0   |
///
/// Both new `unsat`s match the declared `:status` and `cvc5 --tlimit=24000`. The
/// shape is a genuine trade — a larger share buys refutations the online route can
/// only reach with real time, and costs `sat` files the legacy loop needs 15-20 s
/// for — and a third is where it comes out ahead rather than even.
///
/// The reason a proportional share is affordable at all is that the online theory
/// now declines *fast*: `LiaTheory` decides on a warm rational simplex first (see
/// `crate::lia_online`), and a query outside its fragment gives up on arithmetic
/// grounds in milliseconds, handing the unused time straight back through
/// [`config_with_deadline`]. Measured on the `QF_IDL` residuals, where the probe
/// declines in 0.7 ms-334 ms and the whole division is unmoved by this constant.
fn online_lia_probe_config(config: &SolverConfig) -> SolverConfig {
    let mut probe = config.clone();
    if let Some(timeout) = probe.timeout {
        let share = timeout.checked_div(3).unwrap_or(timeout);
        probe.timeout = Some(if share.is_zero() { timeout } else { share });
    }
    probe
}

fn config_with_deadline(config: &SolverConfig, deadline: Option<Instant>) -> SolverConfig {
    let Some(deadline) = deadline else {
        return config.clone();
    };
    let remaining = deadline
        .checked_duration_since(Instant::now())
        .unwrap_or(Duration::ZERO);
    let mut scoped = config.clone();
    scoped.timeout = Some(match config.timeout {
        Some(existing) => existing.min(remaining),
        None => remaining,
    });
    scoped
}

/// The lazy-SMT loop plus the trace needed to certify an `unsat` (the Boolean
/// skeleton and the learned theory lemmas).
struct ArithRun {
    result: CheckResult,
    skeleton: Vec<TermId>,
    lemmas: Vec<Vec<ArithLemmaLiteral>>,
    initial_lemma_count: usize,
}

/// Term-level arithmetic theory clauses learned by one lazy-LIA solve and
/// reusable by a later solve over a strengthened Boolean/UF abstraction.
#[derive(Default)]
pub(crate) struct ReusableArithLemmas {
    clauses: Vec<TermId>,
    seen: HashSet<TermId>,
}

impl ReusableArithLemmas {
    pub(crate) fn len(&self) -> usize {
        self.clauses.len()
    }

    fn assertions<'a>(&'a self, assertions: &'a [TermId]) -> Vec<TermId> {
        let mut combined = Vec::with_capacity(assertions.len() + self.clauses.len());
        combined.extend_from_slice(assertions);
        combined.extend(self.clauses.iter().copied());
        combined
    }

    fn absorb_dynamic_from_run(
        &mut self,
        arena: &mut TermArena,
        run: &ArithRun,
    ) -> Result<usize, SolverError> {
        let mut added = 0usize;
        for lemma in run.lemmas.iter().skip(run.initial_lemma_count) {
            let clause = lemma_clause_over_original_terms(arena, lemma)?;
            if self.seen.insert(clause) {
                self.clauses.push(clause);
                added += 1;
            }
        }
        Ok(added)
    }
}

/// Decides Boolean-structured linear arithmetic while preserving dynamically
/// learned theory clauses for callers that repeatedly strengthen the same
/// abstraction, such as lazy UF congruence CEGAR.
///
/// The carried clauses are rebuilt over original arithmetic terms, not private
/// `!arith_atom_N` symbols, so they remain valid across a fresh abstraction.
pub(crate) fn check_with_arith_dpll_reusing_lemmas(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    reusable: &mut ReusableArithLemmas,
) -> Result<CheckResult, SolverError> {
    if contains_smtlib_unspecified_arith(arena, assertions) {
        return Err(SolverError::Unsupported(
            "lazy arithmetic: integer/real division or modulo with a divisor \
             that may be zero needs an explicit SMT-LIB underspecification encoding"
                .to_owned(),
        ));
    }

    let combined = reusable.assertions(assertions);
    let previous = reusable.len();
    let run = run_arith_dpll(arena, &combined, config)?;
    let newly_reusable = reusable.absorb_dynamic_from_run(arena, &run)?;
    let mut result = run.result;
    if let CheckResult::Unknown(reason) = &mut result {
        reason.detail = format!(
            "{}; reusable_arith_lemmas={}, new_reusable_arith_lemmas={}",
            reason.detail,
            reusable.len(),
            newly_reusable
        );
    }
    debug_assert!(reusable.len() >= previous);
    Ok(result)
}

#[derive(Default)]
struct ArithCoreStats {
    count: usize,
    total_len: usize,
    min_len: usize,
    max_len: usize,
    last_len: usize,
    bound_count: usize,
    diff_count: usize,
    affine_count: usize,
    lp_count: usize,
    minimized_count: usize,
    large_count: usize,
    large_literals: usize,
}

impl ArithCoreStats {
    fn record(&mut self, source: ArithCoreSource, len: usize) {
        self.count += 1;
        self.total_len += len;
        self.last_len = len;
        self.min_len = if self.count == 1 {
            len
        } else {
            self.min_len.min(len)
        };
        self.max_len = self.max_len.max(len);
        match source {
            ArithCoreSource::Bound => self.bound_count += 1,
            ArithCoreSource::Difference => self.diff_count += 1,
            ArithCoreSource::AffineBound => self.affine_count += 1,
            ArithCoreSource::LpRelaxation => self.lp_count += 1,
            ArithCoreSource::Minimized => self.minimized_count += 1,
            ArithCoreSource::Large => self.large_count += 1,
        }
        // Charge the retention budget by the core's RETAINED WIDTH, not by
        // whether minimization was attempted. `MAX_DYNAMIC_LARGE_CORE_LITERALS`
        // rations what the warm propositional solver actually receives -- 24
        // clauses of roughly 430 literals grew `BatSat` from 1.8 GiB to an 8 GiB
        // abort -- and a core that *was* minimized and is still wide costs
        // exactly as much as one that never was. While minimization was
        // width-gated that case could not arise, so provenance and width agreed;
        // now that it is budget-gated they do not, and width is the one that
        // matches the hazard. Cores from the cheap extractors above
        // (bound/difference/affine/LP) are unchanged: they never fed this budget.
        if matches!(source, ArithCoreSource::Minimized | ArithCoreSource::Large)
            && len > WIDE_THEORY_CORE_ATOMS
        {
            self.large_literals = self.large_literals.saturating_add(len);
        }
    }

    fn summary(&self) -> String {
        if self.count == 0 {
            return "core_lengths=none".to_owned();
        }
        let avg_tenths = self.total_len.saturating_mul(10) / self.count;
        format!(
            "core_len_last={}, core_len_min={}, core_len_max={}, core_len_avg={}.{}, \
             core_src_bound={}, core_src_diff={}, core_src_affine={}, core_src_lp={}, \
             core_src_minimized={}, core_src_large={}, core_large_literals={}",
            self.last_len,
            self.min_len,
            self.max_len,
            avg_tenths / 10,
            avg_tenths % 10,
            self.bound_count,
            self.diff_count,
            self.affine_count,
            self.lp_count,
            self.minimized_count,
            self.large_count,
            self.large_literals
        )
    }
}

/// Remaining deletion-minimization oracle calls for one lazy-SMT solver, with
/// the spend and the number of cores retained unminimized for want of budget.
///
/// Cumulative across `solve` calls, exactly like the wide-core retention budget
/// it is paired with: both ration a resource whose danger is cumulative.
struct MinimizationBudget {
    remaining: usize,
    spent: usize,
    declined_cores: usize,
}

impl Default for MinimizationBudget {
    fn default() -> Self {
        Self {
            remaining: MINIMIZATION_ORACLE_CALL_BUDGET,
            spent: 0,
            declined_cores: 0,
        }
    }
}

impl MinimizationBudget {
    /// Whether any minimization work at all may still be done.
    fn is_exhausted(&self) -> bool {
        self.remaining == 0
    }

    /// Charges one oracle call, returning `false` when nothing is left -- in
    /// which case the caller must stop *without* issuing the call.
    fn charge(&mut self) -> bool {
        if self.remaining == 0 {
            return false;
        }
        self.remaining -= 1;
        self.spent += 1;
        true
    }

    /// Records that a whole core was retained unminimized for want of budget.
    fn note_declined_core(&mut self) {
        self.declined_cores += 1;
    }

    fn summary(&self) -> String {
        format!(
            "min_oracle_calls={}, min_oracle_budget_left={}, min_declined_cores={}",
            self.spent, self.remaining, self.declined_cores
        )
    }
}

#[derive(Clone, Copy)]
enum ArithCoreSource {
    Bound,
    Difference,
    AffineBound,
    LpRelaxation,
    Minimized,
    Large,
}

struct ArithConflictCore {
    indices: Vec<usize>,
    source: ArithCoreSource,
}

impl ArithConflictCore {
    fn new(source: ArithCoreSource, indices: Vec<usize>) -> Self {
        Self { indices, source }
    }
}

#[derive(Default)]
struct ArithSupportStats {
    attempts: usize,
    unavailable: usize,
    conflict_batches: usize,
    model_attempts: usize,
    replay_failures: usize,
    full_fallbacks: usize,
}

impl ArithSupportStats {
    fn summary(&self) -> String {
        format!(
            "support_attempts={}, support_unavailable={}, support_conflict_batches={}, \
             support_model_attempts={}, support_replay_failures={}, full_fallbacks={}",
            self.attempts,
            self.unavailable,
            self.conflict_batches,
            self.model_attempts,
            self.replay_failures,
            self.full_fallbacks
        )
    }
}

/// Warm lazy-SMT state for callers that strengthen the same arithmetic
/// abstraction monotonically.
pub(crate) struct IncrementalArithDpll {
    ctx: ArithAbstractor,
    skeleton: Vec<TermId>,
    prop_solver: BoolSkeletonSolver,
    initial_clauses: HashSet<TermId>,
    blocking: Vec<TermId>,
    lemmas: Vec<Vec<ArithLemmaLiteral>>,
    initial_lemma_count: usize,
    /// Simple integer bounds extracted from `ctx.atoms[..]`, retained across
    /// refreshes. Populated only on the indexed refresh path
    /// ([`initial_bound_index_enabled`]); empty and unread otherwise.
    initial_bounds: Vec<SimpleIntBound>,
    /// How many atoms [`Self::initial_bounds`] covers. `None` until the first
    /// indexed refresh, which is what distinguishes "nothing extracted yet"
    /// from "extracted, and there were no atoms".
    initial_bounds_atoms: Option<usize>,
    core_stats: ArithCoreStats,
    min_budget: MinimizationBudget,
    support_stats: ArithSupportStats,
    total_rounds: usize,
    solve_calls: usize,
}

impl IncrementalArithDpll {
    /// [`IncrementalArithDpll::new_within`] with no deadline.
    ///
    /// Only for callers that genuinely have no budget to pass — which, since
    /// 2026-09-12, does not include `euf::check_with_incremental_arith`: that
    /// one had a deadline all along and this constructor threw it away. Keep it
    /// for tests and for calibration paths; reach for `new_within` anywhere a
    /// `SolverConfig` is in scope.
    #[cfg(test)]
    pub(crate) fn new(arena: &mut TermArena, assertions: &[TermId]) -> Result<Self, SolverError> {
        Self::new_within(arena, assertions, None)
    }

    /// Builds the incremental solver: the Boolean-skeleton abstraction plus
    /// the initial bound lemmas, under an optional wall-clock deadline.
    ///
    /// That build is the phase the `QF_UFLRA` lazy-UF route is killed inside,
    /// and until 2026-09-12 the only outside caller went through a `new()` that
    /// hardcoded `None`. The parameter is not optional decoration: it is the
    /// difference between a budget the caller can enforce and one only a
    /// process watchdog could. `None` reads no clock.
    pub(crate) fn new_within(
        arena: &mut TermArena,
        assertions: &[TermId],
        deadline: Option<Instant>,
    ) -> Result<Self, SolverError> {
        Self::build(arena, assertions, deadline, false)
    }

    fn build(
        arena: &mut TermArena,
        assertions: &[TermId],
        deadline: Option<Instant>,
        certificate: bool,
    ) -> Result<Self, SolverError> {
        let _phase = crate::phase_breadcrumb::enter("dpll-lia:new");
        {
            let _phase = crate::phase_breadcrumb::enter("dpll-lia:unspecified-scan");
            if contains_smtlib_unspecified_arith(arena, assertions) {
                return Err(SolverError::Unsupported(
                    "lazy arithmetic: integer/real division or modulo with a divisor \
                     that may be zero needs an explicit SMT-LIB underspecification encoding"
                        .to_owned(),
                ));
            }
        }

        let mut solver = Self {
            ctx: ArithAbstractor {
                deadline,
                ..ArithAbstractor::default()
            },
            skeleton: Vec::with_capacity(assertions.len()),
            prop_solver: BoolSkeletonSolver::new(),
            initial_clauses: HashSet::new(),
            blocking: Vec::new(),
            lemmas: Vec::new(),
            initial_lemma_count: 0,
            initial_bounds: Vec::new(),
            initial_bounds_atoms: None,
            core_stats: ArithCoreStats::default(),
            min_budget: MinimizationBudget::default(),
            support_stats: ArithSupportStats::default(),
            total_rounds: 0,
            solve_calls: 0,
        };
        {
            let _phase = crate::phase_breadcrumb::enter("dpll-lia:assert-all");
            solver.assert_all(arena, assertions)?;
        }
        if !solver.ctx.timed_out {
            if certificate {
                solver.ctx.intern_negative_literals(arena)?;
            }
            let _phase = crate::phase_breadcrumb::enter("dpll-lia:initial-lemmas");
            solver.refresh_initial_lemmas(arena)?;
            solver.initial_lemma_count = solver.lemmas.len();
        }
        Ok(solver)
    }

    pub(crate) fn assert_incremental(
        &mut self,
        arena: &mut TermArena,
        assertion: TermId,
    ) -> Result<(), SolverError> {
        if contains_smtlib_unspecified_arith(arena, &[assertion]) {
            return Err(SolverError::Unsupported(
                "lazy arithmetic: integer/real division or modulo with a divisor \
                 that may be zero needs an explicit SMT-LIB underspecification encoding"
                    .to_owned(),
            ));
        }
        self.assert_one(arena, assertion)?;
        self.refresh_initial_lemmas(arena)
    }

    fn assert_all(
        &mut self,
        arena: &mut TermArena,
        assertions: &[TermId],
    ) -> Result<(), SolverError> {
        for &assertion in assertions {
            self.assert_one(arena, assertion)?;
            if self.ctx.timed_out {
                break;
            }
        }
        Ok(())
    }

    fn assert_one(&mut self, arena: &mut TermArena, assertion: TermId) -> Result<(), SolverError> {
        let skeleton = {
            let _phase = crate::phase_breadcrumb::enter("dpll-lia:abstract");
            self.ctx.abstract_term(arena, assertion)?
        };
        if self.ctx.timed_out {
            return Ok(());
        }
        let _phase = crate::phase_breadcrumb::enter("dpll-lia:prop-assert");
        self.prop_solver.assert(arena, skeleton)?;
        self.skeleton.push(skeleton);
        Ok(())
    }

    fn refresh_initial_lemmas(&mut self, arena: &mut TermArena) -> Result<(), SolverError> {
        if initial_bound_index_enabled() {
            return self.refresh_initial_lemmas_indexed(arena);
        }
        let mut initial_lemmas = initial_int_bound_mutex_lemmas(arena, &self.ctx)?;
        initial_lemmas.extend(initial_int_bound_implication_lemmas(arena, &self.ctx)?);
        self.seed_initial_lemmas(arena, initial_lemmas)
    }

    /// The incremental form of [`Self::refresh_initial_lemmas`], behind
    /// [`initial_bound_index_enabled`].
    ///
    /// # Why the shipped form is quadratic in the number of ASSERTIONS
    ///
    /// [`Self::assert_incremental`] calls the refresh **once per assertion**,
    /// and the shipped refresh rebuilds everything from scratch: an O(atoms)
    /// rescan through [`simple_int_literal_bounds`] and then a pair loop over
    /// the bounds it found. Measured 2026-09-15 on
    /// `UFNIA/vcc-havoc/havoc-bench_sum.1.bar.smt2` under an attribution build:
    /// **293,304 refresh calls**, `mutex_ms=21100` of a 24,000 ms budget, of
    /// which `extract_ms=20585` is the rescan — against a high-water mark of
    /// **7,794 atoms** and **90 bounds**. So the atom set is read about 2.3
    /// billion times to find at most ninety bounds, and the quadratic pair loop
    /// everyone looks at is 0.5 s of the 21.1 s.
    ///
    /// Three changes, each **output-preserving by construction**:
    ///
    /// 1. **No new atoms, no work.** Both passes are pure functions of
    ///    `ctx.atoms` (the arena only ever gains hash-consed nodes, so the same
    ///    atoms yield the same clause handles), so a refresh at an unchanged
    ///    atom count can only re-derive clauses `initial_clauses` already
    ///    holds. Returning early is not an approximation.
    /// 2. **The bound extraction is cached.** `ctx.atoms` is append-only
    ///    (`ArithAbstractor::atom_for` is the only writer), and
    ///    [`simple_int_literal_bounds`] reads an atom and the arena and nothing
    ///    else, so extending the cache over the new suffix yields exactly the
    ///    vector a full rescan would build.
    /// 3. **The pair loop is indexed by expression.** [`conflicting_bounds`]
    ///    returns `None` unless `a.expr == b.expr`, so the shipped loop spends
    ///    almost all of its iterations proving two bounds are about different
    ///    terms. [`scan_bound_conflicts_indexed`] visits the same `(i, j)`
    ///    pairs in the same order and skips only pairs the shipped loop
    ///    rejects.
    ///
    /// **Not a cap.** Nothing is dropped, so this cannot convert a row that
    /// decides today into a faster `unknown` — the failure mode an input cap
    /// has (ADR-2055 measured one costing 18 clean exits).
    fn refresh_initial_lemmas_indexed(&mut self, arena: &mut TermArena) -> Result<(), SolverError> {
        if self.initial_bounds_atoms == Some(self.ctx.atoms.len()) {
            return Ok(());
        }
        let from = self.initial_bounds_atoms.unwrap_or(0);
        for idx in from..self.ctx.atoms.len() {
            let more = simple_int_literal_bounds(arena, idx, &self.ctx.atoms[idx]);
            self.initial_bounds.extend(more);
        }
        self.initial_bounds_atoms = Some(self.ctx.atoms.len());

        let mut initial_lemmas =
            initial_int_bound_mutex_lemmas_indexed(arena, &self.ctx, &self.initial_bounds)?;
        initial_lemmas.extend(initial_int_bound_implication_lemmas_indexed(
            arena,
            &self.ctx,
            &self.initial_bounds,
        )?);
        self.seed_initial_lemmas(arena, initial_lemmas)
    }

    /// Asserts each initial lemma clause that is new to this solver. Shared by
    /// both refresh paths so neither can drift from the other.
    fn seed_initial_lemmas(
        &mut self,
        arena: &mut TermArena,
        initial_lemmas: Vec<(TermId, Vec<ArithLemmaLiteral>)>,
    ) -> Result<(), SolverError> {
        for (clause, lemma) in initial_lemmas {
            if self.initial_clauses.insert(clause) {
                self.prop_solver.assert(arena, clause)?;
                self.lemmas.push(lemma);
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_lines)]
    pub(crate) fn solve(
        &mut self,
        arena: &mut TermArena,
        assertions: &[TermId],
        config: &SolverConfig,
    ) -> Result<CheckResult, SolverError> {
        // Wall-clock deadline (graceful `Unknown`, never an unbounded hang — the
        // standing hard rule). The lazy-SMT loop can need many refinements, each a
        // SAT solve plus simplex over a growing clause set; on a large instance
        // that is effectively unbounded, so honor `config.timeout` at the top of
        // every round. A decided verdict is only ever reached *inside* a round,
        // never by timeout.
        let deadline = config.timeout.map(|t| Instant::now() + t);
        let _phase = crate::phase_breadcrumb::enter("dpll-lia:solve");
        self.solve_calls += 1;
        let enable_affine_bound_cores = self.solve_calls > 1;

        if exceeds_pre_sat_skeleton_boundary(self.ctx.atoms.len(), self.prop_solver.next_var) {
            // ADR-2035: this is the site that refuses 22 of 22 censused
            // boundary declines, and it is the one WITHOUT the
            // [`oversized_admission_probe`] rescue its sibling at
            // [`arith_dpll_admission_preflight`] has. Off by default the call
            // below only records the crossing; the rescue runs only under the
            // lever.
            if let Some(result) = pre_sat_boundary_rescue(
                arena,
                assertions,
                config,
                deadline,
                "solve",
                self.ctx.atoms.len(),
                self.prop_solver.next_var,
            )? {
                return Ok(result);
            }
            return Ok(CheckResult::Unknown(pre_sat_skeleton_boundary_reason(
                self.ctx.atoms.len(),
                self.prop_solver.next_var,
                self.initial_clauses.len(),
                self.blocking.len(),
                "declining before the first SAT round",
            )));
        }

        for round in 0..MAX_DPLL_ROUNDS {
            if self.core_stats.large_literals >= MAX_DYNAMIC_LARGE_CORE_LITERALS {
                return Ok(CheckResult::Unknown(UnknownReason {
                    kind: UnknownKind::ResourceLimit,
                    detail: format!(
                        "lazy linear arithmetic retained {} literals in unminimized theory \
                         cores (limit {MAX_DYNAMIC_LARGE_CORE_LITERALS}, wide above \
                         {WIDE_THEORY_CORE_ATOMS}) after {round} rounds this solve; declining \
                         before the next SAT round (solve_calls={}, total_rounds={}, atoms={}, \
                         bound_lemmas={}, blocking_lemmas={}, {}, {}, {})",
                        self.core_stats.large_literals,
                        self.solve_calls,
                        self.total_rounds,
                        self.ctx.atoms.len(),
                        self.initial_clauses.len(),
                        self.blocking.len(),
                        self.core_stats.summary(),
                        self.support_stats.summary(),
                        self.min_budget.summary()
                    ),
                }));
            }
            if crate::portfolio::stop_or_past_deadline(deadline) {
                return Ok(CheckResult::Unknown(UnknownReason {
                    kind: UnknownKind::Timeout,
                    detail: format!(
                        "lazy linear arithmetic exhausted the configured timeout after {round} \
                         rounds this solve (solve_calls={}, total_rounds={}, atoms={}, \
                         bound_lemmas={}, blocking_lemmas={}, {}, {}, {})",
                        self.solve_calls,
                        self.total_rounds,
                        self.ctx.atoms.len(),
                        self.initial_clauses.len(),
                        self.blocking.len(),
                        self.core_stats.summary(),
                        self.support_stats.summary(),
                        self.min_budget.summary()
                    ),
                }));
            }
            self.total_rounds += 1;
            let round_config = config_with_deadline(config, deadline);
            let round_solve = {
                let _phase = crate::phase_breadcrumb::enter("dpll-lia:prop-solve");
                self.prop_solver.solve(&round_config)?
            };
            let propositional = match round_solve {
                CheckResult::Sat(model) => model,
                CheckResult::Unsat => return Ok(CheckResult::Unsat),
                CheckResult::Unknown(reason) => {
                    return Ok(CheckResult::Unknown(UnknownReason {
                        kind: reason.kind,
                        detail: format!(
                            "lazy linear arithmetic SAT skeleton declined after round {round} \
                             (solve_calls={}, total_rounds={}, atoms={}, bound_lemmas={}, \
                             blocking_lemmas={}, {}, {}): {}",
                            self.solve_calls,
                            self.total_rounds,
                            self.ctx.atoms.len(),
                            self.initial_clauses.len(),
                            self.blocking.len(),
                            self.core_stats.summary(),
                            self.support_stats.summary(),
                            reason.detail
                        ),
                    }));
                }
            };

            let mut truths = Vec::with_capacity(self.ctx.atoms.len());
            let mut lits = Vec::with_capacity(self.ctx.atoms.len());
            for atom in &self.ctx.atoms {
                let truth = propositional
                    .get(atom.prop)
                    .and_then(|v| v.as_bool())
                    .unwrap_or(false);
                truths.push(truth);
                lits.push(if truth {
                    atom.term
                } else {
                    arena.not(atom.term)?
                });
            }

            let justified = {
                let _phase = crate::phase_breadcrumb::enter("dpll-lia:justified-support");
                justified_theory_indices(arena, &self.ctx, &self.skeleton, &propositional)
            };
            if let Some(support) = justified {
                self.support_stats.attempts += 1;
                let int_conflicts = theory_conflicts_for_indices(
                    arena,
                    &self.ctx,
                    &lits,
                    &support,
                    TheoryProbe::int(enable_affine_bound_cores, deadline),
                    &mut self.min_budget,
                )?;
                if !int_conflicts.is_empty() {
                    self.support_stats.conflict_batches += 1;
                    let mut learn = ArithLearnState {
                        prop_solver: &mut self.prop_solver,
                        blocking: &mut self.blocking,
                        lemmas: &mut self.lemmas,
                        core_stats: &mut self.core_stats,
                    };
                    record_conflict_batch(
                        arena,
                        &self.ctx,
                        &truths,
                        &lits,
                        &int_conflicts,
                        &mut learn,
                    )?;
                    continue;
                }
                let real_conflicts = theory_conflicts_for_indices(
                    arena,
                    &self.ctx,
                    &lits,
                    &support,
                    TheoryProbe::real(enable_affine_bound_cores, deadline),
                    &mut self.min_budget,
                )?;
                if !real_conflicts.is_empty() {
                    self.support_stats.conflict_batches += 1;
                    let mut learn = ArithLearnState {
                        prop_solver: &mut self.prop_solver,
                        blocking: &mut self.blocking,
                        lemmas: &mut self.lemmas,
                        core_stats: &mut self.core_stats,
                    };
                    record_conflict_batch(
                        arena,
                        &self.ctx,
                        &truths,
                        &lits,
                        &real_conflicts,
                        &mut learn,
                    )?;
                    continue;
                }
                if !self.ctx.has_opaque_int_apps(arena) && !self.ctx.has_opaque_real_apps(arena) {
                    self.support_stats.model_attempts += 1;
                    let _phase = crate::phase_breadcrumb::enter("dpll-lia:finish-sat");
                    match try_finish_sat(
                        arena,
                        assertions,
                        &self.ctx,
                        &propositional,
                        &lits,
                        &support,
                        deadline,
                    ) {
                        SatFinishAttempt::Result(result) => return Ok(result),
                        SatFinishAttempt::ReplayRejected(_) => {
                            self.support_stats.replay_failures += 1;
                        }
                    }
                }
            } else {
                self.support_stats.unavailable += 1;
            }

            self.support_stats.full_fallbacks += 1;
            let int_conflicts = theory_conflicts(
                arena,
                &self.ctx,
                &lits,
                TheoryProbe::int(enable_affine_bound_cores, deadline),
                &mut self.min_budget,
            )?;
            if !int_conflicts.is_empty() {
                let mut learn = ArithLearnState {
                    prop_solver: &mut self.prop_solver,
                    blocking: &mut self.blocking,
                    lemmas: &mut self.lemmas,
                    core_stats: &mut self.core_stats,
                };
                record_conflict_batch(
                    arena,
                    &self.ctx,
                    &truths,
                    &lits,
                    &int_conflicts,
                    &mut learn,
                )?;
                continue;
            }
            let real_conflicts = theory_conflicts(
                arena,
                &self.ctx,
                &lits,
                TheoryProbe::real(enable_affine_bound_cores, deadline),
                &mut self.min_budget,
            )?;
            if !real_conflicts.is_empty() {
                let mut learn = ArithLearnState {
                    prop_solver: &mut self.prop_solver,
                    blocking: &mut self.blocking,
                    lemmas: &mut self.lemmas,
                    core_stats: &mut self.core_stats,
                };
                record_conflict_batch(
                    arena,
                    &self.ctx,
                    &truths,
                    &lits,
                    &real_conflicts,
                    &mut learn,
                )?;
                continue;
            }

            if self.ctx.has_opaque_int_apps(arena) {
                return Ok(CheckResult::Unknown(UnknownReason {
                    kind: UnknownKind::Incomplete,
                    detail: "linear-arithmetic abstraction with opaque integer UF applications is \
                             satisfiable; use the UFLIA backend for model lifting"
                        .to_owned(),
                }));
            }
            // The real mirror (ADR-2065). The abstraction is a relaxation, so a
            // satisfiable abstraction says nothing about the original query.
            if self.ctx.has_opaque_real_apps(arena) {
                return Ok(CheckResult::Unknown(UnknownReason {
                    kind: UnknownKind::Incomplete,
                    detail: "linear-arithmetic abstraction with opaque real UF applications or \
                             array reads is satisfiable; a relaxation's model is not a model of \
                             the original query"
                        .to_owned(),
                }));
            }
            return finish_sat(
                arena,
                assertions,
                &self.ctx,
                &propositional,
                &lits,
                deadline,
            );
        }

        Ok(CheckResult::Unknown(UnknownReason {
            kind: UnknownKind::Incomplete,
            detail: format!("lazy linear arithmetic exceeded {MAX_DPLL_ROUNDS} refinement rounds"),
        }))
    }

    fn into_run(self, result: CheckResult) -> ArithRun {
        ArithRun {
            result,
            skeleton: self.skeleton,
            lemmas: self.lemmas,
            initial_lemma_count: self.initial_lemma_count,
        }
    }
}

fn exceeds_pre_sat_skeleton_boundary(atoms: usize, cnf_vars: usize) -> bool {
    let crosses_base_trigger = atoms > MAX_PRE_SAT_ARITH_ATOMS && cnf_vars > MAX_PRE_SAT_CNF_VARS;
    let (envelope_atoms, envelope_cnf_vars) = moderate_pre_sat_envelope();
    let outside_moderate_envelope = atoms > envelope_atoms || cnf_vars > envelope_cnf_vars;
    let exceeds = crosses_base_trigger && outside_moderate_envelope;
    // Attribution, not decoration: the `UnknownReason` this feeds already names
    // the boundary, but only on the path that RETURNS it. A `--trace` run needs
    // the crossing recorded where it is DECIDED, so a query that crosses here
    // and is then rescued by `oversized_admission_probe` still shows which
    // bound it crossed and by how much. Off by default this is one
    // thread-local `Cell<bool>` read; no clock, no allocation, no verdict
    // change.
    if exceeds {
        crate::config_registry::note_crossed(
            "crates/axeyum-solver/src/dpll_lia.rs::MAX_PRE_SAT_ARITH_ATOMS",
            atoms as u64,
            MAX_PRE_SAT_ARITH_ATOMS as u64,
        );
        crate::config_registry::note_crossed(
            "crates/axeyum-solver/src/dpll_lia.rs::MAX_PRE_SAT_CNF_VARS",
            cnf_vars as u64,
            MAX_PRE_SAT_CNF_VARS as u64,
        );
    }
    exceeds
}

/// Builds the `ResourceLimit` decline for [`exceeds_pre_sat_skeleton_boundary`],
/// shared by [`arith_dpll_admission_preflight`] (checked before the online
/// probe spends its share of the caller's reserve) and
/// [`IncrementalArithDpll::solve`]'s own internal check (reached only when the
/// preflight already passed but the skeleton grew past the boundary during a
/// later incremental `assert`). `stage` names which of the two call sites
/// declined, so a trace line still says which admission gate fired.
///
/// The `moderate_envelope` it prints is the **effective** envelope
/// ([`moderate_pre_sat_envelope`]), not the shipped constants. That is what
/// makes ADR-2020's A/B arm visible **by mechanism**: a silently ignored
/// `AXEYUM_GROUND_DECIDE_PRESAT_ENVELOPE` would print the shipped pair, so the
/// two arms are distinguishable in the trace without trusting verdict counts.
fn pre_sat_skeleton_boundary_reason(
    atoms: usize,
    cnf_vars: usize,
    initial_clauses: usize,
    blocking_lemmas: usize,
    stage: &str,
) -> UnknownReason {
    let (envelope_atoms, envelope_cnf_vars) = moderate_pre_sat_envelope();
    UnknownReason {
        kind: UnknownKind::ResourceLimit,
        detail: format!(
            "lazy linear arithmetic pre-SAT skeleton exceeds the joint resource boundary \
             (atoms={atoms}, cnf_vars={cnf_vars}, base_trigger=>{MAX_PRE_SAT_ARITH_ATOMS}/\
             >{MAX_PRE_SAT_CNF_VARS}, moderate_envelope<={envelope_atoms}/\
             <={envelope_cnf_vars}, initial_clauses={initial_clauses}, \
             blocking_lemmas={blocking_lemmas}); {stage}"
        ),
    }
}

/// S2 dispatch-overrun fix (2026-09-05,
/// `docs/plan/smt-parity-plan-2026-09-05.md` row S2): evaluates the pre-SAT
/// skeleton size admission constant BEFORE [`check_with_arith_dpll`] spends
/// [`online_lia_probe_config`]'s share of the caller's reserve on the online
/// CDCL(T) probe.
///
/// **Why this was wrong before.** The admission check already existed inside
/// [`IncrementalArithDpll::solve`] ("declining before the first SAT round"),
/// but that function is only reached *after* the online probe has already run
/// for up to a third of the configured timeout (a fixed ~8 s on the standard
/// 24 s budget, measured
/// `docs/research/11-design-review/2026-09-05-arith-timeout-profiles.md`).
/// [`crate::lia_theory::check_qf_lia_online_cdclt`] has no size gate of its
/// own, so a query already known (from its Boolean-abstraction size alone) to
/// be inadmissible still paid the online probe's full reserve before falling
/// through to the instant decline. Three of five traced `QF_IDL` timeouts
/// summed `dl-online`'s ~18-21 s reserve plus this ~8 s past the caller's 24 s
/// budget, so `smtcomp_cli`'s watchdog killed the process before any
/// statistics — including the eventual decline — could be printed.
///
/// **The fix.** Building the Boolean abstraction (`IncrementalArithDpll::new`)
/// is the only way to learn the exact atom/CNF-variable counts the admission
/// constant compares against, and building it is the "t=0" moment the
/// existing "declining before the first SAT round" message already assumes —
/// it is cheap relative to the online probe's multi-second search, not free.
/// The preflight builds the abstraction to compute those counts. Admission,
/// the online probe and legacy search draw from the same caller deadline.
/// A timed-out preflight leaves the boundary unknown. The caller then
/// reports a timeout before starting the next phase.
fn arith_dpll_admission_preflight(
    arena: &mut TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
) -> Result<Option<UnknownReason>, SolverError> {
    let solver = IncrementalArithDpll::new_within(arena, assertions, deadline)?;
    if solver.ctx.timed_out {
        return Ok(None);
    }
    if exceeds_pre_sat_skeleton_boundary(solver.ctx.atoms.len(), solver.prop_solver.next_var) {
        // ADR-2035 ordered probe. This site's rescue is unconditional and
        // SHIPPED, so the line is emitted here rather than through
        // [`pre_sat_boundary_rescue`]: what the probe has to separate is
        // "this query never reached a rescue" from "it reached one and came out
        // the other side", and only a line per SITE can do that.
        if pre_sat_probe_enabled() {
            eprintln!(
                "PRESATPROBE site=preflight atoms={} cnf_vars={} rescue=shipped outcome=pending",
                solver.ctx.atoms.len(),
                solver.prop_solver.next_var,
            );
        }
        return Ok(Some(pre_sat_skeleton_boundary_reason(
            solver.ctx.atoms.len(),
            solver.prop_solver.next_var,
            solver.initial_clauses.len(),
            solver.blocking.len(),
            "declining before the online CDCL(T) probe (dispatch-overrun fix: admission \
             evaluated before the reserve was spent)",
        )));
    }
    Ok(None)
}

/// S2-followup (`docs/plan/archive/lanes/s2-followup-lia-probe.md`): an oversized
/// skeleton that [`arith_dpll_admission_preflight`] would otherwise decline
/// outright still gets one bounded shot at
/// [`crate::lia_theory::check_qf_lia_online_cdclt`] — **but only when the
/// query is not difference-logic shaped**
/// ([`crate::dl_online::is_difference_logic_shape`]).
///
/// **Why the gate, not just a bounded budget.** A bounded budget alone is not
/// enough to keep S2's fix intact. Measured directly against the real
/// dispatcher (`solve_smtlib`, not this function in isolation): for a
/// genuine oversized `QF_IDL`/`QF_RDL` query, `dispatch_difference_logic`
/// runs *before* this function is ever reached and, because the query is
/// difference-logic shaped by construction, spends up to its full reserved
/// share (`dl_probe_budget`: 18 s of a 24 s caller budget in the standard
/// case) actually searching before giving up — e.g.
/// `QF_IDL/bcnscheduling/bcnscheduling105.smt2` (`atoms=1560,
/// cnf_vars=9652`, the identical admission boundary as the two files this
/// recovers) measured at 18.07 s before `dl-online` gives up and everything
/// downstream, including this preflight, declines in single-digit
/// milliseconds. Because [`check_with_arith_dpll`] measures its own deadline
/// from its own entry point (unaware of what `dl-online` already spent —
/// the same "not one shared, shrinking deadline" property the original S2
/// fix's own docs name), an *unconditional* bounded probe here would add
/// another ~7-10 s on top of that 18 s for exactly this population,
/// reproducing the class of overrun S2 fixed.
///
/// For the two files this recovers, `dl-online` declines the *shape* check
/// in single-digit milliseconds (`reason: not-applicable`, not `budget`) —
/// confirmed via `explain_corpus --json --timed-trace`
/// (`bench-results/s2-followup-lia-probe-20260906/explain_corpus_route_attempts.jsonl`)
/// — so the caller's nominal budget is still intact by the time this
/// function runs, and [`is_difference_logic_shape`] is exactly that same
/// cheap, purely structural test (`crate::dl_online::scan_dl`'s own `None`),
/// reused rather than re-derived so this cannot silently diverge from what
/// `dl-online` actually accepts.
///
/// Returns `Ok(None)` when the shape or deadline gate skips the probe.
/// A probe that ran returns its outcome, including its reason for giving up.
fn oversized_admission_probe(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    deadline: Option<Instant>,
) -> Result<Option<CheckResult>, SolverError> {
    if crate::dl_online::is_difference_logic_shape(arena, assertions, deadline) {
        return Ok(None);
    }
    let mut probe_config = config_with_deadline(config, deadline);
    probe_config.timeout = Some(match probe_config.timeout {
        Some(caller) if caller.is_zero() => return Ok(None),
        Some(caller) => caller.min(OVERSIZED_ADMISSION_PROBE_BUDGET),
        None => OVERSIZED_ADMISSION_PROBE_BUDGET,
    });
    crate::lia_theory::check_qf_lia_online_cdclt(arena, assertions, &probe_config).map(Some)
}

/// ADR-2035 **ordered probe**: `AXEYUM_PRESATPROBE=1` prints one line per
/// crossing of the pre-SAT skeleton boundary, naming which of the two call
/// sites crossed it and what happened next. Off by default, **printed and never
/// acted on**, the same discipline as [ADR-2030]'s `AXEYUM_ACKPROBE`.
///
/// # Why an ordered probe and not a census
///
/// The committed census records the give-up string of whichever site refused
/// **last**. `pre_sat_skeleton_boundary_reason` is called from two places, and
/// the string is identical but for a `stage` suffix, so a census keyed on the
/// sentence merges them — and even the `stage`-split census cannot say whether
/// a query ALSO crossed the other site earlier and was offered the rescue
/// there. That is precisely the reading [ADR-2020] §8.3 made about
/// `combined.rs:86` and [ADR-2030] refuted. This probe separates
/// "never reached the rescue" from "reached it and came out the other side".
///
/// Exact `1` only: every other spelling is off, so a typo measures the shipped
/// arm rather than a half-enabled one.
pub(crate) fn pre_sat_probe_enabled() -> bool {
    static PROBE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *PROBE.get_or_init(|| parse_pre_sat_flag(std::env::var("AXEYUM_PRESATPROBE").ok().as_deref()))
}

/// ADR-2035 **A/B lever** (off by default — the shipped arm is the unset one):
/// `AXEYUM_PRESAT_RESCUE=1` gives [`IncrementalArithDpll::solve`]'s boundary
/// refusal the same [`oversized_admission_probe`] rescue that
/// [`arith_dpll_admission_preflight`] already has.
///
/// [ADR-2020] §8.3 recorded this as a second missing wiring beside the one
/// [ADR-2030] refuted, and nobody has measured it. It is a **different**
/// hypothesis from [ADR-2020]'s own envelope lever: raising the envelope admits
/// the oversized skeleton to `IncrementalArithDpll`'s enumerate-and-block loop
/// (measured, 0 of 129, the refusal becoming a timeout); this hands the same
/// query to [`crate::lia_theory::check_qf_lia_online_cdclt`], a different engine
/// with 1-UIP learning and theory propagation, under its own bounded budget.
///
/// One binary, two env values. Fails **closed**: unset, empty, or any spelling
/// but an exact `1` leaves the shipped refusal in place.
fn pre_sat_rescue_enabled() -> bool {
    static RESCUE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *RESCUE
        .get_or_init(|| parse_pre_sat_flag(std::env::var("AXEYUM_PRESAT_RESCUE").ok().as_deref()))
}

/// The PARSE for both flags above, split from the env lookup so the OFF/ON
/// polarity is a pure unit test. A `OnceLock`-backed reader resolves once per
/// process, so a test that sets the variable after any other test has read it
/// measures the wrong arm and still passes — a guard that cannot fail.
fn parse_pre_sat_flag(raw: Option<&str>) -> bool {
    matches!(raw.map(str::trim), Some("1"))
}

/// How many times the ADR-2035 rescue is offered per process: **once**.
///
/// [ADR-2020] asked for "one bounded online-CDCL(T) shot"; this is literally
/// one. The bound is not decoration. `exceeds_pre_sat_skeleton_boundary` is
/// consulted once per CEGAR round **and** once per integer-bit-blast width rung,
/// and [ADR-2030] measured **60 to 1,605** such consultations on a single file.
/// An unbounded rescue would multiply [`OVERSIZED_ADMISSION_PROBE_BUDGET`] by up
/// to four digits and turn every target file into a harness timeout — which the
/// A/B would then read as a LOSS caused by the lever rather than by its shape.
/// That is the dispatch-overrun class the S2 fix exists to prevent.
///
/// **Per PROCESS, not per query.** `smtcomp_cli` runs one query per process,
/// which is the measurement configuration, so here the two coincide. A library
/// caller solving many queries in one process gets the shot on the first
/// oversized query only. Stated because it is a real limitation of this shape,
/// not hidden behind the word "bounded".
const MAX_PRE_SAT_RESCUE_ATTEMPTS: usize = 1;

static PRE_SAT_RESCUE_ATTEMPTS: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(0);

/// Claims one of the [`MAX_PRE_SAT_RESCUE_ATTEMPTS`] rescue attempts, returning
/// whether the caller got one. Split out from [`pre_sat_boundary_rescue`] so the
/// bound is a pure unit test: the lever itself is read through a `OnceLock`, so
/// a test cannot turn it on after any other test has read it.
fn claim_pre_sat_rescue_attempt() -> bool {
    PRE_SAT_RESCUE_ATTEMPTS.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
        < MAX_PRE_SAT_RESCUE_ATTEMPTS
}

/// Serializes the two tests that touch the process-global attempt counter, and
/// gives them a reset.
///
/// Without this they are **order-dependent in a way that silently disarms one of
/// them**: the one-shot test consumes the process's only attempt, so if it runs
/// first the polarity test's rescue is refused by the BUDGET rather than by the
/// lever, and an inverted lever survives. That is the same shape as the vacuous
/// fixture this lane already found once — a guard that cannot fail.
#[cfg(test)]
fn with_fresh_pre_sat_rescue_budget<T>(body: impl FnOnce() -> T) -> T {
    static LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());
    let guard = LOCK
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    PRE_SAT_RESCUE_ATTEMPTS.store(0, std::sync::atomic::Ordering::Relaxed);
    let out = body();
    drop(guard);
    out
}

/// Records a pre-SAT skeleton boundary crossing and, under the ADR-2035 lever,
/// offers the crossing query the [`oversized_admission_probe`] rescue.
///
/// Returns `Ok(None)` — leaving the caller's refusal exactly as shipped —
/// whenever the lever is off, the query is nonlinear-integer, or the probe does
/// not decide.
///
/// # The nonlinear guard is not optional
///
/// [`check_with_arith_dpll`] rejects a genuinely nonlinear integer query
/// *before* it ever reaches the preflight, because
/// `lia_online::is_lia_atom` accepts `(<= (* x y) c)` and then classifies it
/// `Unsupported`, contributing **no row** — so no theory conflict is ever
/// produced and the driver enumerates until its deadline (measured 1.7–8.0 s
/// per file). The site this rescue is wired into has no such guard upstream,
/// and three of the 22 files it fires on are `UFNIA`, so the guard is
/// reproduced here rather than inherited.
fn pre_sat_boundary_rescue(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    deadline: Option<Instant>,
    site: &str,
    atoms: usize,
    cnf_vars: usize,
) -> Result<Option<CheckResult>, SolverError> {
    if !pre_sat_rescue_enabled() {
        if pre_sat_probe_enabled() {
            eprintln!(
                "PRESATPROBE site={site} atoms={atoms} cnf_vars={cnf_vars} \
                 rescue=lever-off outcome=refused"
            );
        }
        return Ok(None);
    }
    if deadline.is_some_and(|end| Instant::now() >= end) {
        return Ok(None);
    }
    if crate::nia_linearize::has_nonlinear_int_product(arena, assertions) {
        if pre_sat_probe_enabled() {
            eprintln!(
                "PRESATPROBE site={site} atoms={atoms} cnf_vars={cnf_vars} \
                 rescue=skipped-nonlinear-int outcome=refused"
            );
        }
        return Ok(None);
    }
    if !claim_pre_sat_rescue_attempt() {
        if pre_sat_probe_enabled() {
            eprintln!(
                "PRESATPROBE site={site} atoms={atoms} cnf_vars={cnf_vars} \
                 rescue=budget-spent outcome=refused"
            );
        }
        return Ok(None);
    }
    let rescued = oversized_admission_probe(arena, assertions, config, deadline)?;
    if pre_sat_probe_enabled() {
        let outcome = match &rescued {
            Some(CheckResult::Sat(_)) => "sat",
            Some(CheckResult::Unsat) => "unsat",
            Some(CheckResult::Unknown(_)) => "unknown",
            None => "declined",
        };
        eprintln!(
            "PRESATPROBE site={site} atoms={atoms} cnf_vars={cnf_vars} \
             rescue=ran outcome={outcome}"
        );
    }
    Ok(rescued.filter(|result| !matches!(result, CheckResult::Unknown(_))))
}

fn run_arith_dpll(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<ArithRun, SolverError> {
    run_arith_dpll_mode(arena, assertions, config, false)
}

fn run_arith_dpll_mode(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    certificate: bool,
) -> Result<ArithRun, SolverError> {
    let deadline = config.timeout.and_then(|t| Instant::now().checked_add(t));
    let mut solver = IncrementalArithDpll::build(arena, assertions, deadline, certificate)?;
    if solver.ctx.timed_out {
        let reason = UnknownReason {
            kind: UnknownKind::Timeout,
            detail: format!(
                "lazy linear arithmetic exhausted the configured timeout while building the \
                 Boolean abstraction (atoms={}, cnf_vars={}, initial_clauses={}, \
                 blocking_lemmas={}, {}, {})",
                solver.ctx.atoms.len(),
                solver.prop_solver.next_var,
                solver.initial_clauses.len(),
                solver.blocking.len(),
                solver.core_stats.summary(),
                solver.support_stats.summary(),
            ),
        };
        return Ok(solver.into_run(CheckResult::Unknown(reason)));
    }
    let solve_config = config_with_deadline(config, deadline);
    let result = solver.solve(arena, assertions, &solve_config)?;
    Ok(solver.into_run(result))
}

/// Records a theory conflict core as a structured lemma for certification.
fn record_lemma(
    ctx: &ArithAbstractor,
    truths: &[bool],
    lits: &[TermId],
    core: &[usize],
) -> Vec<ArithLemmaLiteral> {
    core.iter()
        .map(|&i| ArithLemmaLiteral {
            prop: ctx.atoms[i].prop,
            truth: truths[i],
            literal: lits[i],
            theory: ctx.atoms[i].theory,
        })
        .collect()
}

struct ArithLearnState<'a> {
    prop_solver: &'a mut BoolSkeletonSolver,
    blocking: &'a mut Vec<TermId>,
    lemmas: &'a mut Vec<Vec<ArithLemmaLiteral>>,
    core_stats: &'a mut ArithCoreStats,
}

fn record_conflict_batch(
    arena: &mut TermArena,
    ctx: &ArithAbstractor,
    truths: &[bool],
    lits: &[TermId],
    conflicts: &[ArithConflictCore],
    learn: &mut ArithLearnState<'_>,
) -> Result<(), SolverError> {
    for conflict in conflicts {
        learn
            .core_stats
            .record(conflict.source, conflict.indices.len());
        learn
            .lemmas
            .push(record_lemma(ctx, truths, lits, &conflict.indices));
        let clause = block_clause(arena, &ctx.atoms, truths, &conflict.indices)?;
        learn.prop_solver.assert(arena, clause)?;
        learn.blocking.push(clause);
    }
    Ok(())
}

/// A conjunctive theory decision procedure that honors an absolute wall-clock
/// `deadline`.
///
/// The lazy loop's per-round work is dominated by these calls, and a *single*
/// one of them can run for tens of seconds (measured: 46 s on a 3×20
/// market-split conjunction) — far past the caller's whole budget — because the
/// round-top deadline poll cannot interrupt work already in flight. Every oracle
/// the loop drives therefore takes the deadline, and expiry degrades it to
/// `Unknown`, which the loop treats exactly as "no conflict found" (sound: a
/// missed conflict can only cost completeness, and a `sat` is still gated by the
/// full model replay in [`try_finish_sat`]).
type DeadlinedTheoryOracle =
    fn(&TermArena, &[TermId], Option<Instant>) -> Result<CheckResult, SolverError>;

/// The integer oracle the lazy loop drives: opaque-UF-tolerant conjunctive
/// `QF_LIA`, deadline-bounded, and keeping the deterministic node backstop (see
/// [`check_with_lia_opaque_apps_within_node_cap`]).
fn int_theory_oracle(
    arena: &TermArena,
    conj: &[TermId],
    deadline: Option<Instant>,
) -> Result<CheckResult, SolverError> {
    check_with_lia_opaque_apps_within_node_cap(arena, conj, deadline)
}

/// Branch-and-bound node budget for one deletion-minimization trial.
///
/// A trial asks whether the core minus one literal is still `unsat`; `unknown`
/// keeps the literal, so a smaller budget only ever costs core quality, never
/// soundness. Dropping a literal often removes the only bound on a column, and
/// the remainder is then an LP-feasible, integer-infeasible slab over unbounded
/// columns that branch-and-bound cannot close at any budget: measured on the
/// `usc-t2-s6314` readings-differ obligation, every such trial spent the full
/// 50,000-node theory budget (about 1 s each) before saying `unknown`, and the
/// trials were 90% of a 30 s solve.
const MINIMIZATION_TRIAL_BNB_NODES: u64 = 2_000;

/// The integer oracle for deletion-minimization trials: [`int_theory_oracle`]
/// under [`MINIMIZATION_TRIAL_BNB_NODES`].
fn int_minimization_trial_oracle(
    arena: &TermArena,
    conj: &[TermId],
    deadline: Option<Instant>,
) -> Result<CheckResult, SolverError> {
    check_with_lia_opaque_apps_within_nodes(arena, conj, deadline, MINIMIZATION_TRIAL_BNB_NODES)
}

/// The integer oracle used for **sat-model reconstruction**: the plain conjunctive
/// `QF_LIA` decision (which returns a model), deadline-bounded. Distinct from
/// [`int_theory_oracle`], which tolerates opaque UF applications and therefore
/// never returns a `Sat` model.
fn int_model_oracle(
    arena: &TermArena,
    conj: &[TermId],
    deadline: Option<Instant>,
) -> Result<CheckResult, SolverError> {
    check_with_lia_simplex_within(arena, conj, deadline)
}

/// The real oracle the lazy loop drives: conjunctive `QF_LRA`, deadline-bounded,
/// and — unless the ADR-2065 kill switch is set — tolerating opaque real UF
/// applications and array reads.
///
/// The opaque form **cannot** return a `Sat`: its outcome type
/// ([`crate::lra::LraOpaqueOutcome`]) has no such variant, because the
/// abstraction is a relaxation and only `unsat` transfers. The loop reads
/// exactly `Unsat` from this call, so nothing is lost by that; what it buys is
/// that the `sat` side cannot be reached through here by any future edit.
/// Distinct from [`real_model_oracle`], which is what sat-model reconstruction
/// must use.
fn real_theory_oracle(
    arena: &TermArena,
    conj: &[TermId],
    deadline: Option<Instant>,
) -> Result<CheckResult, SolverError> {
    if crate::lra::opaque_real_apps_enabled() {
        return Ok(
            crate::lra::check_with_lra_opaque_apps_within(arena, conj, deadline)?
                .into_check_result(),
        );
    }
    check_with_lra_within(arena, conj, deadline)
}

/// The real oracle used for **sat-model reconstruction**: the plain conjunctive
/// `QF_LRA` decision (which returns a model), deadline-bounded.
///
/// Deliberately NOT [`real_theory_oracle`]. A model has to be a model of the
/// original assertions, and the abstraction's solutions are not — so this side
/// keeps the unabstracted decider, which answers `Unsupported` on exactly the
/// atoms the abstraction admitted. That decline is the caller's "no checkable
/// model" case and degrades to a first-class `Unknown`. It is the second of
/// three independent closures of the same `sat` exit; the first is
/// [`ArithAbstractor::has_opaque_real_apps`] before the call, and the third is
/// the full model replay against the original assertions after it.
///
/// Mirrors [`int_model_oracle`], which exists for exactly this reason.
fn real_model_oracle(
    arena: &TermArena,
    conj: &[TermId],
    deadline: Option<Instant>,
) -> Result<CheckResult, SolverError> {
    check_with_lra_within(arena, conj, deadline)
}

/// Whether `deadline` (if set) has passed.
fn past_deadline(deadline: Option<Instant>) -> bool {
    crate::portfolio::stop_or_past_deadline(deadline)
}

/// One theory's side of a conflict scan: which theory, the deadline-bounded
/// conjunctive decision procedure for it, whether the affine-bound core
/// extractor is enabled this solve, and the absolute wall-clock deadline that
/// bounds every oracle call and quadratic scan below.
#[derive(Clone, Copy)]
struct TheoryProbe {
    theory: Theory,
    oracle: DeadlinedTheoryOracle,
    /// The oracle a deletion-minimization trial asks (see [`minimize_core`]).
    trial_oracle: DeadlinedTheoryOracle,
    enable_affine_bound_cores: bool,
    deadline: Option<Instant>,
}

impl TheoryProbe {
    /// The integer probe: opaque-UF-tolerant conjunctive `QF_LIA`.
    fn int(enable_affine_bound_cores: bool, deadline: Option<Instant>) -> Self {
        Self {
            theory: Theory::Int,
            oracle: int_theory_oracle,
            trial_oracle: int_minimization_trial_oracle,
            enable_affine_bound_cores,
            deadline,
        }
    }

    /// The real probe: conjunctive `QF_LRA`.
    fn real(enable_affine_bound_cores: bool, deadline: Option<Instant>) -> Self {
        Self {
            theory: Theory::Real,
            oracle: real_theory_oracle,
            trial_oracle: real_theory_oracle,
            enable_affine_bound_cores,
            deadline,
        }
    }
}

/// Checks one theory's conjunction; on `unsat`, returns one or more conflict
/// cores as global atom indices.
fn theory_conflicts(
    arena: &TermArena,
    ctx: &ArithAbstractor,
    lits: &[TermId],
    probe: TheoryProbe,
    budget: &mut MinimizationBudget,
) -> Result<Vec<ArithConflictCore>, SolverError> {
    let indices: Vec<usize> = (0..ctx.atoms.len())
        .filter(|&i| ctx.atoms[i].theory == probe.theory)
        .collect();
    theory_conflicts_for_indices(arena, ctx, lits, &indices, probe, budget)
}

fn theory_conflicts_for_indices(
    arena: &TermArena,
    ctx: &ArithAbstractor,
    lits: &[TermId],
    indices: &[usize],
    probe: TheoryProbe,
    budget: &mut MinimizationBudget,
) -> Result<Vec<ArithConflictCore>, SolverError> {
    let _phase = crate::phase_breadcrumb::enter("dpll-lia:theory-conflicts");
    let TheoryProbe {
        theory,
        oracle,
        trial_oracle,
        enable_affine_bound_cores,
        deadline,
    } = probe;
    let indices: Vec<usize> = indices
        .iter()
        .copied()
        .filter(|&i| ctx.atoms[i].theory == theory)
        .collect();
    if indices.is_empty() {
        return Ok(Vec::new());
    }
    let conj: Vec<TermId> = indices.iter().map(|&i| lits[i]).collect();
    if !matches!(oracle(arena, &conj, deadline)?, CheckResult::Unsat) {
        return Ok(Vec::new());
    }
    if theory == Theory::Int {
        let bound_cores = cheap_int_bound_conflict_cores(arena, ctx, lits, &indices, deadline);
        if !bound_cores.is_empty() {
            return Ok(bound_cores
                .into_iter()
                .map(|core| ArithConflictCore::new(ArithCoreSource::Bound, core))
                .collect());
        }
        if let Some(core) = cheap_int_difference_conflict_core(arena, ctx, lits, &indices) {
            return Ok(vec![ArithConflictCore::new(
                ArithCoreSource::Difference,
                core,
            )]);
        }
        if enable_affine_bound_cores {
            let affine_cores =
                cheap_int_affine_bound_conflict_cores(arena, ctx, lits, &indices, deadline);
            if !affine_cores.is_empty() {
                return Ok(affine_cores
                    .into_iter()
                    .map(|core| ArithConflictCore::new(ArithCoreSource::AffineBound, core))
                    .collect());
            }
        }
        // A whole extra LP solve plus core extraction, and purely a core-quality
        // improvement — skip it once the caller is out of time.
        if !past_deadline(deadline)
            && let Some(core) = lp_relaxation_conflict_core(arena, lits, &indices)?
        {
            return Ok(vec![ArithConflictCore::new(
                ArithCoreSource::LpRelaxation,
                core,
            )]);
        }
    }
    // Deletion minimization costs up to one oracle call per atom, so it is
    // rationed -- but by the WORK BUDGET, never by the core's width. Past the
    // deadline that work is exactly what the caller no longer has time for, and
    // the unminimized index set is already a valid conflict core, so hand it back
    // as `Large` rather than spending another `indices.len()` theory checks.
    if past_deadline(deadline) {
        return Ok(vec![ArithConflictCore::new(
            ArithCoreSource::Large,
            indices,
        )]);
    }
    if budget.is_exhausted() {
        budget.note_declined_core();
        return Ok(vec![ArithConflictCore::new(
            ArithCoreSource::Large,
            indices,
        )]);
    }
    Ok(vec![ArithConflictCore::new(
        ArithCoreSource::Minimized,
        minimize_core(arena, &indices, lits, trial_oracle, deadline, budget)?,
    )])
}

/// Extracts an LP-relaxation Farkas-supported core from the integer side of a
/// theory conflict. The integer oracle has already established the full
/// conjunction is `unsat`; this helper applies only when the real relaxation is
/// also infeasible, in which case the returned core is a sound LIA conflict.
fn lp_relaxation_conflict_core(
    arena: &TermArena,
    lits: &[TermId],
    indices: &[usize],
) -> Result<Option<Vec<usize>>, SolverError> {
    let conj: Vec<TermId> = indices.iter().map(|&i| lits[i]).collect();
    let Some(local_core) = lia_lp_relaxation_unsat_core(arena, &conj, true)? else {
        return Ok(None);
    };
    let mut core: Vec<usize> = local_core.into_iter().map(|local| indices[local]).collect();
    core.sort_unstable();
    core.dedup();
    Ok((!core.is_empty()).then_some(core))
}

/// Extracts a small conflicting integer-bound core from the current SAT
/// assignment. The oracle has already established that the full integer slice is
/// unsatisfiable; this helper only replaces a large low-relevance core with an
/// independently checkable two-literal bound conflict when one is obvious.
fn cheap_int_bound_conflict_cores(
    arena: &TermArena,
    ctx: &ArithAbstractor,
    lits: &[TermId],
    indices: &[usize],
    deadline: Option<Instant>,
) -> Vec<Vec<usize>> {
    let mut bounds = Vec::new();
    for &idx in indices {
        let Some(truth) = assigned_atom_truth(arena, &ctx.atoms[idx], lits[idx]) else {
            return Vec::new();
        };
        bounds.extend(
            simple_int_literal_bounds(arena, idx, &ctx.atoms[idx])
                .into_iter()
                .filter(|bound| bound.truth == truth),
        );
    }

    let mut conflicts = Vec::new();
    let mut seen = HashSet::new();
    for i in 0..bounds.len() {
        // `bounds` grows with the atom count (700+ on the measured `QF_NIA` rows),
        // so this pair scan is quadratic and runs inside a single lazy round.
        // Returning the cores found so far is sound — each is independently a
        // conflict — and only costs the loop some learned clauses.
        if past_deadline(deadline) {
            return conflicts;
        }
        for j in (i + 1)..bounds.len() {
            let Some((lower, upper)) = conflicting_bounds(&bounds[i], &bounds[j]) else {
                continue;
            };
            let key = if lower.atom_idx <= upper.atom_idx {
                (lower.atom_idx, upper.atom_idx)
            } else {
                (upper.atom_idx, lower.atom_idx)
            };
            if !seen.insert(key) {
                continue;
            }
            conflicts.push(vec![lower.atom_idx, upper.atom_idx]);
            if conflicts.len() >= MAX_DYNAMIC_BOUND_CONFLICT_BATCH {
                return conflicts;
            }
        }
    }
    conflicts
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct AffineBound {
    coeffs: BTreeMap<SymbolId, i128>,
    upper: i128,
    atom_idx: usize,
}

#[derive(Clone, Debug)]
struct LinearIntExpr {
    coeffs: BTreeMap<SymbolId, i128>,
    constant: i128,
}

impl LinearIntExpr {
    fn zero() -> Self {
        Self {
            coeffs: BTreeMap::new(),
            constant: 0,
        }
    }

    fn constant(value: i128) -> Self {
        Self {
            coeffs: BTreeMap::new(),
            constant: value,
        }
    }

    fn symbol(symbol: SymbolId) -> Self {
        let mut coeffs = BTreeMap::new();
        coeffs.insert(symbol, 1);
        Self {
            coeffs,
            constant: 0,
        }
    }

    fn add(mut self, rhs: &Self) -> Option<Self> {
        self.constant = self.constant.checked_add(rhs.constant)?;
        for (&symbol, &coeff) in &rhs.coeffs {
            let next = self
                .coeffs
                .get(&symbol)
                .copied()
                .unwrap_or(0)
                .checked_add(coeff)?;
            if next == 0 {
                self.coeffs.remove(&symbol);
            } else {
                self.coeffs.insert(symbol, next);
            }
        }
        Some(self)
    }

    fn sub(self, rhs: &Self) -> Option<Self> {
        self.add(&rhs.clone().scale(-1)?)
    }

    fn scale(mut self, scalar: i128) -> Option<Self> {
        if scalar == 0 {
            return Some(Self::zero());
        }
        self.constant = self.constant.checked_mul(scalar)?;
        let mut scaled = BTreeMap::new();
        for (symbol, coeff) in self.coeffs {
            let next = coeff.checked_mul(scalar)?;
            if next != 0 {
                scaled.insert(symbol, next);
            }
        }
        self.coeffs = scaled;
        Some(self)
    }
}

/// Extracts batched two-literal conflicts between bounds on the same general
/// linear integer expression. This covers generated selector ladders that encode
/// alternatives as paired bounds over `x - y`, `x - y + c`, or constant-scaled
/// variants. The full LIA oracle has already proved the current conjunction
/// infeasible; this helper only replaces a larger LP core with a smaller core
/// that the existing arithmetic-lemma verifier still rechecks independently.
fn cheap_int_affine_bound_conflict_cores(
    arena: &TermArena,
    ctx: &ArithAbstractor,
    lits: &[TermId],
    indices: &[usize],
    deadline: Option<Instant>,
) -> Vec<Vec<usize>> {
    let mut bounds = Vec::new();
    for &idx in indices {
        let Some(truth) = assigned_atom_truth(arena, &ctx.atoms[idx], lits[idx]) else {
            return Vec::new();
        };
        if let Some(bound) = affine_bound_for_atom(arena, idx, &ctx.atoms[idx], truth) {
            bounds.push(bound);
        }
    }

    let mut conflicts = Vec::new();
    let mut seen = HashSet::new();
    for i in 0..bounds.len() {
        // Same quadratic pair scan as `cheap_int_bound_conflict_cores`, same
        // sound early return.
        if past_deadline(deadline) {
            return conflicts;
        }
        for j in (i + 1)..bounds.len() {
            let Some(core) = conflicting_affine_bounds(&bounds[i], &bounds[j]) else {
                continue;
            };
            let key = if core[0] <= core[1] {
                (core[0], core[1])
            } else {
                (core[1], core[0])
            };
            if !seen.insert(key) {
                continue;
            }
            conflicts.push(core);
            if conflicts.len() >= MAX_DYNAMIC_AFFINE_BOUND_CONFLICT_BATCH {
                return conflicts;
            }
        }
    }
    conflicts
}

fn affine_bound_for_atom(
    arena: &TermArena,
    atom_idx: usize,
    atom: &ArithAtom,
    truth: bool,
) -> Option<AffineBound> {
    if atom.theory != Theory::Int {
        return None;
    }
    let TermNode::App { op, args } = arena.node(atom.term) else {
        return None;
    };
    if *op != Op::IntLe {
        return None;
    }
    if truth {
        affine_bound_for_order(arena, atom_idx, args[0], args[1], 0)
    } else {
        // not (lhs <= rhs) is rhs < lhs, i.e. rhs - lhs <= -1 over integers.
        affine_bound_for_order(arena, atom_idx, args[1], args[0], -1)
    }
}

fn affine_bound_for_order(
    arena: &TermArena,
    atom_idx: usize,
    lhs: TermId,
    rhs: TermId,
    offset: i128,
) -> Option<AffineBound> {
    let expr = linear_int_expr(arena, lhs)?.sub(&linear_int_expr(arena, rhs)?)?;
    if expr.coeffs.is_empty() {
        return None;
    }
    Some(AffineBound {
        coeffs: expr.coeffs,
        upper: offset.checked_sub(expr.constant)?,
        atom_idx,
    })
}

fn conflicting_affine_bounds(lhs: &AffineBound, rhs: &AffineBound) -> Option<Vec<usize>> {
    if coeffs_are_negated(&lhs.coeffs, &rhs.coeffs) {
        let lower = rhs.upper.checked_neg()?;
        if lower > lhs.upper {
            return Some(vec![lhs.atom_idx, rhs.atom_idx]);
        }
    }
    if coeffs_are_negated(&rhs.coeffs, &lhs.coeffs) {
        let lower = lhs.upper.checked_neg()?;
        if lower > rhs.upper {
            return Some(vec![lhs.atom_idx, rhs.atom_idx]);
        }
    }
    None
}

fn coeffs_are_negated(lhs: &BTreeMap<SymbolId, i128>, rhs: &BTreeMap<SymbolId, i128>) -> bool {
    lhs.len() == rhs.len()
        && lhs.iter().all(|(symbol, coeff)| {
            coeff
                .checked_neg()
                .is_some_and(|negated| rhs.get(symbol).is_some_and(|other| *other == negated))
        })
}

fn linear_int_expr(arena: &TermArena, term: TermId) -> Option<LinearIntExpr> {
    if arena.sort_of(term) != Sort::Int {
        return None;
    }
    match arena.node(term) {
        TermNode::IntConst(value) => Some(LinearIntExpr::constant(*value)),
        TermNode::Symbol(symbol) if arena.symbol(*symbol).1 == Sort::Int => {
            Some(LinearIntExpr::symbol(*symbol))
        }
        TermNode::App {
            op: Op::IntNeg | Op::IntSub,
            args,
        } if args.len() == 1 => linear_int_expr(arena, args[0])?.scale(-1),
        TermNode::App {
            op: Op::IntAdd,
            args,
        } if !args.is_empty() => {
            let mut acc = LinearIntExpr::zero();
            for &arg in args {
                acc = acc.add(&linear_int_expr(arena, arg)?)?;
            }
            Some(acc)
        }
        TermNode::App {
            op: Op::IntSub,
            args,
        } if !args.is_empty() => {
            let mut acc = linear_int_expr(arena, args[0])?;
            for &arg in &args[1..] {
                acc = acc.sub(&linear_int_expr(arena, arg)?)?;
            }
            Some(acc)
        }
        TermNode::App {
            op: Op::IntMul,
            args,
        } if !args.is_empty() => linear_int_product(arena, args),
        _ => None,
    }
}

fn linear_int_product(arena: &TermArena, args: &[TermId]) -> Option<LinearIntExpr> {
    let mut scalar = 1i128;
    let mut nonconstant = None;
    for &arg in args {
        if let Some(value) = constant_int_expr(arena, arg) {
            scalar = scalar.checked_mul(value)?;
            continue;
        }
        if nonconstant.replace(linear_int_expr(arena, arg)?).is_some() {
            return None;
        }
    }
    nonconstant
        .unwrap_or_else(|| LinearIntExpr::constant(1))
        .scale(scalar)
}

fn constant_int_expr(arena: &TermArena, term: TermId) -> Option<i128> {
    if arena.sort_of(term) != Sort::Int {
        return None;
    }
    match arena.node(term) {
        TermNode::IntConst(value) => Some(*value),
        TermNode::App {
            op: Op::IntNeg | Op::IntSub,
            args,
        } if args.len() == 1 => constant_int_expr(arena, args[0])?.checked_neg(),
        TermNode::App {
            op: Op::IntAdd,
            args,
        } if !args.is_empty() => {
            let mut acc = 0i128;
            for &arg in args {
                acc = acc.checked_add(constant_int_expr(arena, arg)?)?;
            }
            Some(acc)
        }
        TermNode::App {
            op: Op::IntSub,
            args,
        } if !args.is_empty() => {
            let mut acc = constant_int_expr(arena, args[0])?;
            for &arg in &args[1..] {
                acc = acc.checked_sub(constant_int_expr(arena, arg)?)?;
            }
            Some(acc)
        }
        TermNode::App {
            op: Op::IntMul,
            args,
        } if !args.is_empty() => {
            let mut acc = 1i128;
            for &arg in args {
                acc = acc.checked_mul(constant_int_expr(arena, arg)?)?;
            }
            Some(acc)
        }
        _ => None,
    }
}

fn assigned_atom_truth(arena: &TermArena, atom: &ArithAtom, lit: TermId) -> Option<bool> {
    if lit == atom.term {
        return Some(true);
    }
    let TermNode::App { op, args } = arena.node(lit) else {
        return None;
    };
    (*op == Op::BoolNot && args[0] == atom.term).then_some(false)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum DiffVar {
    Zero,
    Sym(SymbolId),
}

#[derive(Clone, Copy)]
struct AffineUnit {
    var: DiffVar,
    constant: i128,
}

#[derive(Clone, Copy)]
struct DifferenceEdge {
    from: DiffVar,
    to: DiffVar,
    weight: i128,
    atom_idx: usize,
}

/// Extracts a small integer-difference-logic conflict core from the current SAT
/// assignment. This recognizes only unit-coefficient affine terms (`x + c`) and
/// strict/non-strict order atoms. It is deliberately a cheap pre-core heuristic:
/// the full LIA oracle has already said the conjunction is unsat, and the normal
/// arithmetic lemma verifier still checks any returned cycle.
fn cheap_int_difference_conflict_core(
    arena: &TermArena,
    ctx: &ArithAbstractor,
    lits: &[TermId],
    indices: &[usize],
) -> Option<Vec<usize>> {
    let mut edges = Vec::new();
    for &idx in indices {
        let truth = assigned_atom_truth(arena, &ctx.atoms[idx], lits[idx])?;
        if let Some(edge) = difference_edge_for_atom(arena, idx, &ctx.atoms[idx], truth) {
            edges.push(edge);
        }
    }
    negative_cycle_core(&edges)
}

fn difference_edge_for_atom(
    arena: &TermArena,
    atom_idx: usize,
    atom: &ArithAtom,
    truth: bool,
) -> Option<DifferenceEdge> {
    if atom.theory != Theory::Int {
        return None;
    }
    let TermNode::App { op, args } = arena.node(atom.term) else {
        return None;
    };
    let strict = match op {
        Op::IntLt => true,
        Op::IntLe => false,
        _ => return None,
    };
    if truth {
        difference_edge_for_order(arena, atom_idx, args[0], args[1], strict)
    } else {
        // not (a <= b)  ==  b < a
        // not (a < b)   ==  b <= a
        difference_edge_for_order(arena, atom_idx, args[1], args[0], !strict)
    }
}

fn difference_edge_for_order(
    arena: &TermArena,
    atom_idx: usize,
    lhs: TermId,
    rhs: TermId,
    strict: bool,
) -> Option<DifferenceEdge> {
    let lhs = affine_unit(arena, lhs)?;
    let rhs = affine_unit(arena, rhs)?;
    let mut weight = rhs.constant.checked_sub(lhs.constant)?;
    if strict {
        weight = weight.checked_sub(1)?;
    }
    Some(DifferenceEdge {
        from: rhs.var,
        to: lhs.var,
        weight,
        atom_idx,
    })
}

fn affine_unit(arena: &TermArena, term: TermId) -> Option<AffineUnit> {
    match arena.node(term) {
        TermNode::IntConst(value) => Some(AffineUnit {
            var: DiffVar::Zero,
            constant: *value,
        }),
        TermNode::Symbol(symbol) if arena.sort_of(term) == Sort::Int => Some(AffineUnit {
            var: DiffVar::Sym(*symbol),
            constant: 0,
        }),
        TermNode::App {
            op: Op::IntAdd,
            args,
        } => affine_unit_const_add(arena, args[0], args[1]),
        TermNode::App {
            op: Op::IntSub,
            args,
        } => {
            let mut base = affine_unit(arena, args[0])?;
            let c = int_const_value(arena, args[1])?;
            base.constant = base.constant.checked_sub(c)?;
            Some(base)
        }
        _ => None,
    }
}

fn affine_unit_const_add(arena: &TermArena, lhs: TermId, rhs: TermId) -> Option<AffineUnit> {
    if let Some(c) = int_const_value(arena, lhs) {
        let mut base = affine_unit(arena, rhs)?;
        base.constant = base.constant.checked_add(c)?;
        return Some(base);
    }
    let c = int_const_value(arena, rhs)?;
    let mut base = affine_unit(arena, lhs)?;
    base.constant = base.constant.checked_add(c)?;
    Some(base)
}

fn negative_cycle_core(edges: &[DifferenceEdge]) -> Option<Vec<usize>> {
    if edges.is_empty() {
        return None;
    }
    if edges.len() > max_two_edge_diff_edges() {
        // Both of this function's size refusals return the same bare `None` as
        // "there is no negative cycle", so the search continues without the
        // core and nothing downstream can tell a refusal from an absence.
        // Recording the crossing is the only thing that distinguishes them.
        crate::config_registry::note_crossed(
            "crates/axeyum-solver/src/dpll_lia.rs::MAX_TWO_EDGE_DIFF_EDGES",
            edges.len() as u64,
            max_two_edge_diff_edges() as u64,
        );
        return None;
    }
    if let Some(core) = two_edge_negative_cycle_core(edges) {
        return Some(core);
    }
    if edges.len() > max_bellman_ford_diff_edges() {
        crate::config_registry::note_crossed(
            "crates/axeyum-solver/src/dpll_lia.rs::MAX_BELLMAN_FORD_DIFF_EDGES",
            edges.len() as u64,
            max_bellman_ford_diff_edges() as u64,
        );
        return None;
    }
    let mut vars = BTreeMap::new();
    for edge in edges {
        let next = vars.len();
        vars.entry(edge.from).or_insert(next);
        let next = vars.len();
        vars.entry(edge.to).or_insert(next);
    }

    let n = vars.len();
    let mut dist = vec![0_i128; n];
    let mut pred_vertex: Vec<Option<usize>> = vec![None; n];
    let mut pred_edge: Vec<Option<usize>> = vec![None; n];
    let mut changed = None;

    for _ in 0..n {
        changed = None;
        for (edge_idx, edge) in edges.iter().enumerate() {
            let from = vars[&edge.from];
            let to = vars[&edge.to];
            let candidate = dist[from].checked_add(edge.weight)?;
            if candidate < dist[to] {
                dist[to] = candidate;
                pred_vertex[to] = Some(from);
                pred_edge[to] = Some(edge_idx);
                changed = Some(to);
            }
        }
    }

    let mut v = changed?;
    for _ in 0..n {
        v = pred_vertex[v]?;
    }
    let start = v;
    let mut core = Vec::new();
    for _ in 0..=n {
        let edge_idx = pred_edge[v]?;
        core.push(edges[edge_idx].atom_idx);
        v = pred_vertex[v]?;
        if v == start {
            core.sort_unstable();
            core.dedup();
            return Some(core);
        }
    }
    None
}

fn two_edge_negative_cycle_core(edges: &[DifferenceEdge]) -> Option<Vec<usize>> {
    let mut best: BTreeMap<(DiffVar, DiffVar), (i128, usize)> = BTreeMap::new();
    for edge in edges {
        let entry = best
            .entry((edge.from, edge.to))
            .or_insert((edge.weight, edge.atom_idx));
        if edge.weight < entry.0 {
            *entry = (edge.weight, edge.atom_idx);
        }
    }
    for (&(from, to), &(weight, atom_idx)) in &best {
        let Some(&(reverse_weight, reverse_atom_idx)) = best.get(&(to, from)) else {
            continue;
        };
        if weight
            .checked_add(reverse_weight)
            .is_some_and(|sum| sum < 0)
        {
            let mut core = vec![atom_idx, reverse_atom_idx];
            core.sort_unstable();
            core.dedup();
            return Some(core);
        }
    }
    None
}

/// Deletion-based minimization: returns a minimal still-unsatisfiable subset of
/// `indices` (global atom indices). Each surviving member is necessary, so the
/// negated core is a strong, sound lemma.
fn minimize_core(
    arena: &TermArena,
    indices: &[usize],
    lits: &[TermId],
    oracle: DeadlinedTheoryOracle,
    deadline: Option<Instant>,
    budget: &mut MinimizationBudget,
) -> Result<Vec<usize>, SolverError> {
    let mut core: Vec<usize> = indices.to_vec();
    for &candidate in indices {
        // Up to `indices.len()` conjunctive theory solves, each of which can be
        // slow: this is the loop that turns one lazy round into a multi-second
        // budget overrun. Stopping early keeps the *current* `core`, which is
        // always a valid conflict core (it starts as the full inconsistent set and
        // only ever drops atoms whose removal was re-verified `unsat`) — so the
        // deadline degrades core quality, never soundness.
        if past_deadline(deadline) {
            break;
        }
        if !core.contains(&candidate) {
            continue;
        }
        let trial: Vec<TermId> = core
            .iter()
            .filter(|&&i| i != candidate)
            .map(|&i| lits[i])
            .collect();
        if trial.is_empty() {
            continue;
        }
        // One trial is exactly one conjunctive theory solve, which is the unit
        // `MINIMIZATION_ORACLE_CALL_BUDGET` rations. Charge before issuing it and
        // stop rather than overspend: the current `core` is always valid, so an
        // exhausted budget degrades core quality and never soundness -- the same
        // contract the deadline poll above has.
        if !budget.charge() {
            break;
        }
        if matches!(oracle(arena, &trial, deadline)?, CheckResult::Unsat) {
            core.retain(|&i| i != candidate);
        }
    }
    Ok(core)
}

fn justified_theory_indices(
    arena: &TermArena,
    ctx: &ArithAbstractor,
    skeleton: &[TermId],
    propositional: &Model,
) -> Option<Vec<usize>> {
    let prop_to_atom: HashMap<SymbolId, usize> = ctx
        .atoms
        .iter()
        .enumerate()
        .map(|(idx, atom)| (atom.prop, idx))
        .collect();
    let mut support = BTreeSet::new();
    for &assertion in skeleton {
        collect_bool_support(
            arena,
            assertion,
            true,
            propositional,
            &prop_to_atom,
            &mut support,
        )?;
    }
    Some(support.into_iter().collect())
}

fn collect_bool_support(
    arena: &TermArena,
    term: TermId,
    expected: bool,
    propositional: &Model,
    prop_to_atom: &HashMap<SymbolId, usize>,
    support: &mut BTreeSet<usize>,
) -> Option<()> {
    if skeleton_bool_value(arena, term, propositional)? != expected {
        return None;
    }
    match arena.node(term) {
        TermNode::BoolConst(_) => Some(()),
        TermNode::Symbol(symbol) if arena.sort_of(term) == Sort::Bool => {
            if let Some(&idx) = prop_to_atom.get(symbol) {
                support.insert(idx);
            }
            Some(())
        }
        TermNode::App { op, args } => match op {
            Op::BoolNot => collect_bool_support(
                arena,
                args[0],
                !expected,
                propositional,
                prop_to_atom,
                support,
            ),
            Op::BoolAnd => {
                collect_and_support(arena, args, expected, propositional, prop_to_atom, support)
            }
            Op::BoolOr => {
                collect_or_support(arena, args, expected, propositional, prop_to_atom, support)
            }
            Op::BoolImplies => {
                collect_implies_support(arena, args, expected, propositional, prop_to_atom, support)
            }
            Op::BoolXor => {
                collect_binary_value_support(arena, args, propositional, prop_to_atom, support)
            }
            Op::Eq if arena.sort_of(args[0]) == Sort::Bool => {
                collect_binary_value_support(arena, args, propositional, prop_to_atom, support)
            }
            Op::Ite if arena.sort_of(term) == Sort::Bool => {
                collect_ite_support(arena, args, expected, propositional, prop_to_atom, support)
            }
            _ => None,
        },
        _ => None,
    }
}

fn collect_all_bool_support(
    arena: &TermArena,
    args: &[TermId],
    expected: bool,
    propositional: &Model,
    prop_to_atom: &HashMap<SymbolId, usize>,
    support: &mut BTreeSet<usize>,
) -> Option<()> {
    for &arg in args {
        collect_bool_support(arena, arg, expected, propositional, prop_to_atom, support)?;
    }
    Some(())
}

fn collect_and_support(
    arena: &TermArena,
    args: &[TermId],
    expected: bool,
    propositional: &Model,
    prop_to_atom: &HashMap<SymbolId, usize>,
    support: &mut BTreeSet<usize>,
) -> Option<()> {
    if expected {
        collect_all_bool_support(arena, args, true, propositional, prop_to_atom, support)
    } else {
        let witness = args
            .iter()
            .copied()
            .find(|&arg| skeleton_bool_value(arena, arg, propositional) == Some(false))?;
        collect_bool_support(arena, witness, false, propositional, prop_to_atom, support)
    }
}

fn collect_or_support(
    arena: &TermArena,
    args: &[TermId],
    expected: bool,
    propositional: &Model,
    prop_to_atom: &HashMap<SymbolId, usize>,
    support: &mut BTreeSet<usize>,
) -> Option<()> {
    if expected {
        let witness = args
            .iter()
            .copied()
            .find(|&arg| skeleton_bool_value(arena, arg, propositional) == Some(true))?;
        collect_bool_support(arena, witness, true, propositional, prop_to_atom, support)
    } else {
        collect_all_bool_support(arena, args, false, propositional, prop_to_atom, support)
    }
}

fn collect_implies_support(
    arena: &TermArena,
    args: &[TermId],
    expected: bool,
    propositional: &Model,
    prop_to_atom: &HashMap<SymbolId, usize>,
    support: &mut BTreeSet<usize>,
) -> Option<()> {
    let lhs = skeleton_bool_value(arena, args[0], propositional)?;
    let rhs = skeleton_bool_value(arena, args[1], propositional)?;
    if expected {
        if lhs {
            collect_bool_support(arena, args[1], true, propositional, prop_to_atom, support)
        } else {
            collect_bool_support(arena, args[0], false, propositional, prop_to_atom, support)
        }
    } else if lhs && !rhs {
        collect_bool_support(arena, args[0], true, propositional, prop_to_atom, support)?;
        collect_bool_support(arena, args[1], false, propositional, prop_to_atom, support)
    } else {
        None
    }
}

fn collect_ite_support(
    arena: &TermArena,
    args: &[TermId],
    expected: bool,
    propositional: &Model,
    prop_to_atom: &HashMap<SymbolId, usize>,
    support: &mut BTreeSet<usize>,
) -> Option<()> {
    let condition = skeleton_bool_value(arena, args[0], propositional)?;
    collect_bool_support(
        arena,
        args[0],
        condition,
        propositional,
        prop_to_atom,
        support,
    )?;
    collect_bool_support(
        arena,
        args[if condition { 1 } else { 2 }],
        expected,
        propositional,
        prop_to_atom,
        support,
    )
}

fn collect_binary_value_support(
    arena: &TermArena,
    args: &[TermId],
    propositional: &Model,
    prop_to_atom: &HashMap<SymbolId, usize>,
    support: &mut BTreeSet<usize>,
) -> Option<()> {
    let lhs = skeleton_bool_value(arena, args[0], propositional)?;
    let rhs = skeleton_bool_value(arena, args[1], propositional)?;
    collect_bool_support(arena, args[0], lhs, propositional, prop_to_atom, support)?;
    collect_bool_support(arena, args[1], rhs, propositional, prop_to_atom, support)
}

fn skeleton_bool_value(arena: &TermArena, term: TermId, propositional: &Model) -> Option<bool> {
    match arena.node(term) {
        TermNode::BoolConst(value) => Some(*value),
        TermNode::Symbol(symbol) if arena.sort_of(term) == Sort::Bool => propositional
            .get(*symbol)
            .and_then(|value| value.as_bool())
            .or(Some(false)),
        TermNode::App { op, args } => match op {
            Op::BoolNot => Some(!skeleton_bool_value(arena, args[0], propositional)?),
            Op::BoolAnd => Some(
                skeleton_bool_value(arena, args[0], propositional)?
                    && skeleton_bool_value(arena, args[1], propositional)?,
            ),
            Op::BoolOr => Some(
                skeleton_bool_value(arena, args[0], propositional)?
                    || skeleton_bool_value(arena, args[1], propositional)?,
            ),
            Op::BoolImplies => Some(
                !skeleton_bool_value(arena, args[0], propositional)?
                    || skeleton_bool_value(arena, args[1], propositional)?,
            ),
            Op::BoolXor => Some(
                skeleton_bool_value(arena, args[0], propositional)?
                    ^ skeleton_bool_value(arena, args[1], propositional)?,
            ),
            Op::Eq if arena.sort_of(args[0]) == Sort::Bool => Some(
                skeleton_bool_value(arena, args[0], propositional)?
                    == skeleton_bool_value(arena, args[1], propositional)?,
            ),
            Op::Ite if arena.sort_of(term) == Sort::Bool => {
                if skeleton_bool_value(arena, args[0], propositional)? {
                    skeleton_bool_value(arena, args[1], propositional)
                } else {
                    skeleton_bool_value(arena, args[2], propositional)
                }
            }
            _ => None,
        },
        _ => None,
    }
}

/// Builds the combined model (integers from the integer simplex, reals from the
/// real engine, Booleans from the skeleton) and replays the original assertions.
#[allow(clippy::unnecessary_wraps)] // returns Result for API uniformity with sibling finishers
fn finish_sat(
    arena: &mut TermArena,
    assertions: &[TermId],
    ctx: &ArithAbstractor,
    propositional: &Model,
    lits: &[TermId],
    deadline: Option<Instant>,
) -> Result<CheckResult, SolverError> {
    let all_indices = (0..ctx.atoms.len()).collect::<Vec<_>>();
    Ok(
        match try_finish_sat(
            arena,
            assertions,
            ctx,
            propositional,
            lits,
            &all_indices,
            deadline,
        ) {
            SatFinishAttempt::Result(result) => result,
            SatFinishAttempt::ReplayRejected(rejection) => CheckResult::Unknown(UnknownReason {
                kind: UnknownKind::Incomplete,
                detail: rejection.detail(),
            }),
        },
    )
}

/// Bounded diagnostic for an arithmetic SAT candidate that evaluated one original
/// assertion to a value other than `true`.
///
/// This record carries no model values and cannot affect the verdict. The support-
/// subset fast path may still retry with the full atom set after receiving it; only
/// [`finish_sat`] renders it when the full reconstructed model also fails replay.
#[derive(Debug, Clone, PartialEq, Eq)]
struct ReplayRejection {
    assertion_ordinal: usize,
    assertion: TermId,
    outcome: String,
    bound_symbols: usize,
    unbound_symbols: usize,
    selected_literal_rejection: Option<SelectedLiteralRejection>,
}

#[derive(Debug)]
enum SatFinishAttempt {
    Result(CheckResult),
    ReplayRejected(ReplayRejection),
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct SelectedLiteralRejection {
    ordinal: usize,
    literal: TermId,
    outcome: String,
}

impl ReplayRejection {
    fn detail(&self) -> String {
        let selected_literal = self.selected_literal_rejection.as_ref().map_or_else(
            || "all selected arithmetic literals replayed true".to_owned(),
            |rejection| {
                format!(
                    "selected arithmetic literal ordinal {} (term #{}) {}",
                    rejection.ordinal,
                    rejection.literal.index(),
                    rejection.outcome,
                )
            },
        );
        format!(
            "arith DPLL candidate failed full model replay at assertion ordinal {} \
             (term #{}): {}; original-symbol bindings={}/{} (unbound={}); {selected_literal}",
            self.assertion_ordinal,
            self.assertion.index(),
            self.outcome,
            self.bound_symbols,
            self.bound_symbols + self.unbound_symbols,
            self.unbound_symbols,
        )
    }
}

fn try_finish_sat(
    arena: &mut TermArena,
    assertions: &[TermId],
    ctx: &ArithAbstractor,
    propositional: &Model,
    lits: &[TermId],
    indices: &[usize],
    deadline: Option<Instant>,
) -> SatFinishAttempt {
    // Re-decide each theory's conjunction to recover its model (the loop only
    // learned that they are *consistent*). Sat-model reconstruction is INFALLIBLE at
    // the caller boundary: every failure to produce a checkable model degrades to a
    // first-class `Unknown` (returned as `Some(Unknown)`), never a hard error — so this
    // returns a bare `Option` (`None` = this atom subset did not replay `true`; retry
    // or, at full indices, a replay miss the caller degrades to `Unknown`).
    let int_lits: Vec<TermId> = atom_lits(ctx, lits, indices, Theory::Int);
    let real_lits: Vec<TermId> = atom_lits(ctx, lits, indices, Theory::Real);
    // Re-decoding a theory's model can fail when a concrete theory solver rejects a
    // subterm the abstraction accepted as opaque — e.g. an opaque UF application (the
    // live entry guards the integer case via `has_opaque_int_apps`, but an opaque
    // *real* application reaches `check_with_lra` here). That is "no checkable model",
    // not an internal error: degrade to a first-class `Unknown`, never a hard error and
    // never an unchecked `sat`.
    //
    // Both re-decisions are DEADLINE-BOUNDED. They are full conjunctive solves,
    // and a single one of them measured **55 s** on a market-split cube under a
    // 200 ms budget — the largest single overrun in this loop, and invisible to
    // the round-top poll because it happens inside the round. Expiry yields no
    // model, the replay below then fails, and the caller degrades to `Unknown`:
    // the deadline can cost a `sat`, never fabricate one.
    let int_model = match theory_model(arena, &int_lits, int_model_oracle, deadline) {
        Ok(TheoryModelOutcome::Empty) => None,
        Ok(TheoryModelOutcome::Model(model)) => Some(model),
        Ok(TheoryModelOutcome::Declined(reason)) => {
            return SatFinishAttempt::Result(sat_reconstruction_declined("integer", &reason));
        }
        Ok(TheoryModelOutcome::Inconsistent) => {
            return SatFinishAttempt::Result(sat_reconstruction_inconsistent("integer"));
        }
        Err(error) => {
            return SatFinishAttempt::Result(sat_reconstruction_unknown("integer", &error));
        }
    };
    let real_model = match theory_model(arena, &real_lits, real_model_oracle, deadline) {
        Ok(TheoryModelOutcome::Empty) => None,
        Ok(TheoryModelOutcome::Model(model)) => Some(model),
        Ok(TheoryModelOutcome::Declined(reason)) => {
            return SatFinishAttempt::Result(sat_reconstruction_declined("real", &reason));
        }
        Ok(TheoryModelOutcome::Inconsistent) => {
            return SatFinishAttempt::Result(sat_reconstruction_inconsistent("real"));
        }
        Err(error) => {
            return SatFinishAttempt::Result(sat_reconstruction_unknown("real", &error));
        }
    };

    let mut model = Model::new();
    let mut assignment = axeyum_ir::Assignment::new();
    for (symbol, name, sort) in arena.symbols() {
        if ctx.is_atom_prop(symbol) || name.starts_with(ATOM_PREFIX) {
            continue;
        }
        let value = (match sort {
            Sort::Int => int_model.as_ref().and_then(|m| m.get(symbol)),
            Sort::Real => real_model.as_ref().and_then(|m| m.get(symbol)),
            Sort::Bool => propositional.get(symbol),
            _ => None,
        })
        .or_else(|| well_founded_default(arena, sort));
        let Some(value) = value else {
            continue;
        };
        model.set(symbol, value.clone());
        assignment.set(symbol, value);
    }
    for (assertion_ordinal, &assertion) in assertions.iter().enumerate() {
        match eval(arena, assertion, &assignment) {
            Ok(Value::Bool(true)) => {}
            Ok(value) => {
                let (bound_symbols, unbound_symbols) =
                    replay_binding_counts(arena, assertions, ctx, &assignment);
                return SatFinishAttempt::ReplayRejected(ReplayRejection {
                    assertion_ordinal,
                    assertion,
                    outcome: match value {
                        Value::Bool(false) => "evaluated false".to_owned(),
                        value => format!("evaluated to non-Boolean {value}"),
                    },
                    bound_symbols,
                    unbound_symbols,
                    selected_literal_rejection: first_selected_literal_rejection(
                        arena,
                        lits,
                        indices,
                        &assignment,
                    ),
                });
            }
            // The arithmetic model could not *evaluate* this assertion — e.g. it
            // contains an opaque UF application the LIA/LRA abstraction does not model.
            // As with a theory re-decode failure above, this is "no checkable model",
            // not an internal error: degrade to a first-class `Unknown`.
            Err(error) => {
                let (bound_symbols, unbound_symbols) =
                    replay_binding_counts(arena, assertions, ctx, &assignment);
                return SatFinishAttempt::Result(sat_reconstruction_unknown(
                    &format!(
                        "model replay of assertion ordinal {assertion_ordinal} (term #{}) with \
                         original-symbol bindings={}/{} (unbound={unbound_symbols})",
                        assertion.index(),
                        bound_symbols,
                        bound_symbols + unbound_symbols,
                    ),
                    &error,
                ));
            }
        }
    }
    SatFinishAttempt::Result(CheckResult::Sat(model))
}

fn first_selected_literal_rejection(
    arena: &TermArena,
    lits: &[TermId],
    indices: &[usize],
    assignment: &axeyum_ir::Assignment,
) -> Option<SelectedLiteralRejection> {
    indices.iter().copied().find_map(|ordinal| {
        let literal = lits[ordinal];
        let outcome = match eval(arena, literal, assignment) {
            Ok(Value::Bool(true)) => return None,
            Ok(Value::Bool(false)) => "evaluated false".to_owned(),
            Ok(value) => format!("evaluated to non-Boolean {value}"),
            Err(error) => format!("failed evaluation: {error}"),
        };
        Some(SelectedLiteralRejection {
            ordinal,
            literal,
            outcome,
        })
    })
}

/// Counts non-abstraction symbols reachable from the replayed assertions that do
/// and do not have a value in the reconstructed assignment.
fn replay_binding_counts(
    arena: &TermArena,
    assertions: &[TermId],
    ctx: &ArithAbstractor,
    assignment: &axeyum_ir::Assignment,
) -> (usize, usize) {
    let mut symbols = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let mut stack = assertions.to_vec();
    while let Some(term) = stack.pop() {
        if !seen.insert(term) {
            continue;
        }
        match arena.node(term) {
            TermNode::Symbol(symbol) if !ctx.is_atom_prop(*symbol) => {
                symbols.insert(*symbol);
            }
            TermNode::App { args, .. } => stack.extend(args.iter().copied()),
            _ => {}
        }
    }
    symbols.iter().fold((0, 0), |(bound, unbound), symbol| {
        if assignment.get(*symbol).is_some() {
            (bound + 1, unbound)
        } else {
            (bound, unbound + 1)
        }
    })
}

/// Build the first-class `Unknown` returned when linear-arithmetic **sat-model
/// reconstruction** cannot produce a checkable model — a theory re-decode error or an
/// unevaluable replay (typically an opaque UF application outside the LIA/LRA
/// abstraction). Never a hard error, never an unchecked `sat` (the solver-result hard
/// rule / ADR-0002): the caller degrades to `Unknown` and points at the UFLIA/UFLRA
/// backend for model lifting.
fn sat_reconstruction_unknown(stage: &str, error: &dyn std::fmt::Display) -> CheckResult {
    CheckResult::Unknown(UnknownReason {
        kind: UnknownKind::Incomplete,
        detail: format!(
            "linear-arithmetic sat-model reconstruction failed at {stage} \
             (likely an opaque UF application outside the LIA/LRA abstraction): \
             {error}; use the UFLIA/UFLRA backend for model lifting"
        ),
    })
}

fn sat_reconstruction_declined(stage: &str, reason: &UnknownReason) -> CheckResult {
    CheckResult::Unknown(UnknownReason {
        kind: reason.kind,
        detail: format!(
            "linear-arithmetic sat-model reconstruction declined in the {stage} theory: {}",
            reason.detail,
        ),
    })
}

fn sat_reconstruction_inconsistent(stage: &str) -> CheckResult {
    CheckResult::Unknown(UnknownReason {
        kind: UnknownKind::Incomplete,
        detail: format!(
            "linear-arithmetic sat-model reconstruction found the selected {stage} literals \
             inconsistent after the earlier bounded consistency probe declined to refute them"
        ),
    })
}

/// The literals of one theory's atoms.
fn atom_lits(
    ctx: &ArithAbstractor,
    lits: &[TermId],
    indices: &[usize],
    theory: Theory,
) -> Vec<TermId> {
    indices
        .iter()
        .copied()
        .filter(|&i| ctx.atoms[i].theory == theory)
        .map(|i| lits[i])
        .collect()
}

/// Outcome of re-deciding one selected theory conjunction for a concrete model.
enum TheoryModelOutcome {
    Empty,
    Model(Model),
    Declined(UnknownReason),
    Inconsistent,
}

/// Re-decides a provisionally consistent theory conjunction to recover its model.
///
/// The preceding bounded conflict probe can return `Unknown`, which means only that
/// it found no conflict within its budget—not that the conjunction was proved
/// consistent. Preserve a reconstruction `Unknown` or `Unsat` explicitly; treating
/// either as an empty model would fabricate well-founded defaults and erase the
/// actual decline behind a secondary replay failure.
fn theory_model(
    arena: &TermArena,
    lits: &[TermId],
    oracle: DeadlinedTheoryOracle,
    deadline: Option<Instant>,
) -> Result<TheoryModelOutcome, SolverError> {
    if lits.is_empty() {
        return Ok(TheoryModelOutcome::Empty);
    }
    match oracle(arena, lits, deadline)? {
        CheckResult::Sat(model) => Ok(TheoryModelOutcome::Model(model)),
        CheckResult::Unknown(reason) => Ok(TheoryModelOutcome::Declined(reason)),
        CheckResult::Unsat => Ok(TheoryModelOutcome::Inconsistent),
    }
}

/// Warm propositional SAT solver for the arithmetic skeleton.
///
/// The legacy arithmetic loop repeatedly adds theory blocking clauses over the
/// same Boolean skeleton. Re-lowering that pure-Boolean formula through the
/// general BV backend every round spends most of the budget on Bool→AIG→CNF
/// rebuilding once the learned clause set grows. This small encoder builds a
/// Tseitin CNF for the skeleton once, keeps the warm [`IncrementalSat`] — the
/// native CDCL core since ADR-1703, `BatSat` before it — warm across rounds, and
/// adds each learned
/// theory clause incrementally. SAT candidates still flow through
/// `finish_sat`, which reconstructs arithmetic models and replays the original
/// assertions before returning `sat`.
#[derive(Default)]
struct BoolSkeletonSolver {
    sat: IncrementalSat,
    next_var: usize,
    term_lit: HashMap<TermId, BoolCnfLit>,
    symbol_var: HashMap<SymbolId, CnfVar>,
}

impl BoolSkeletonSolver {
    fn new() -> Self {
        Self::default()
    }

    fn assert(&mut self, arena: &TermArena, assertion: TermId) -> Result<(), SolverError> {
        let lit = self.encode(arena, assertion)?;
        self.add_clause(&[lit])
    }

    fn solve(&mut self, config: &SolverConfig) -> Result<CheckResult, SolverError> {
        match self
            .sat
            .solve(config.timeout)
            .map_err(|error| map_incremental_sat_error(&error))?
        {
            SatResult::Sat(assignment) => Ok(CheckResult::Sat(self.model_from(&assignment))),
            SatResult::Unsat(_) => Ok(CheckResult::Unsat),
            SatResult::Unknown(reason) => Ok(CheckResult::Unknown(UnknownReason {
                kind: UnknownKind::Timeout,
                detail: reason.detail,
            })),
        }
    }

    fn model_from(&self, assignment: &axeyum_cnf::CnfAssignment) -> Model {
        let mut model = Model::new();
        for (&symbol, &var) in &self.symbol_var {
            if let Some(value) = assignment.value(var) {
                model.set(symbol, Value::Bool(value));
            }
        }
        model
    }

    fn encode(&mut self, arena: &TermArena, term: TermId) -> Result<BoolCnfLit, SolverError> {
        if let Some(&lit) = self.term_lit.get(&term) {
            return Ok(lit);
        }
        let mut pending = vec![(term, false)];
        while let Some((current, children_ready)) = pending.pop() {
            if self.term_lit.contains_key(&current) {
                continue;
            }
            let lit = match arena.node(current).clone() {
                TermNode::BoolConst(value) => BoolCnfLit::Const(value),
                TermNode::Symbol(symbol) if arena.sort_of(current) == Sort::Bool => {
                    BoolCnfLit::Lit(CnfLit::positive(self.symbol_var(symbol)?))
                }
                TermNode::App { args, .. } if !children_ready => {
                    pending.push((current, true));
                    pending.extend(args.iter().rev().map(|&arg| (arg, false)));
                    continue;
                }
                TermNode::App { op, args } => {
                    self.encode_app_from_cached_children(arena, current, op, &args)?
                }
                _ => {
                    return Err(SolverError::Unsupported(
                        "arithmetic skeleton SAT: non-Boolean term in Boolean skeleton".to_owned(),
                    ));
                }
            };
            self.term_lit.insert(current, lit);
        }
        self.term_lit.get(&term).copied().ok_or_else(|| {
            SolverError::Backend("arithmetic skeleton SAT: root was not encoded".to_owned())
        })
    }

    fn encode_app_from_cached_children(
        &mut self,
        arena: &TermArena,
        term: TermId,
        op: Op,
        args: &[TermId],
    ) -> Result<BoolCnfLit, SolverError> {
        if arena.sort_of(term) != Sort::Bool {
            return Err(SolverError::Unsupported(
                "arithmetic skeleton SAT: non-Boolean application in skeleton".to_owned(),
            ));
        }
        let lits = args
            .iter()
            .map(|arg| {
                self.term_lit.get(arg).copied().ok_or_else(|| {
                    SolverError::Backend(
                        "arithmetic skeleton SAT: child was not encoded before its parent"
                            .to_owned(),
                    )
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        match op {
            Op::BoolNot => Ok(lits[0].negated()),
            Op::BoolAnd => self.encode_and_lits(&lits),
            Op::BoolOr => self.encode_or_lits(&lits),
            Op::BoolImplies => {
                let lhs = lits[0].negated();
                let rhs = lits[1];
                self.encode_or_lits(&[lhs, rhs])
            }
            Op::BoolXor => self.encode_xor_lits(lits[0], lits[1]),
            Op::Eq if arena.sort_of(args[0]) == Sort::Bool => {
                self.encode_iff_lits(lits[0], lits[1])
            }
            Op::Ite => self.encode_ite_lits(lits[0], lits[1], lits[2]),
            _ => Err(SolverError::Unsupported(format!(
                "arithmetic skeleton SAT: unsupported Boolean op {op:?}"
            ))),
        }
    }

    fn encode_and_lits(&mut self, lits: &[BoolCnfLit]) -> Result<BoolCnfLit, SolverError> {
        let mut active = Vec::new();
        let mut seen = HashSet::new();
        for &lit in lits {
            match lit {
                BoolCnfLit::Const(false) => return Ok(BoolCnfLit::Const(false)),
                BoolCnfLit::Const(true) => {}
                BoolCnfLit::Lit(_) => {
                    if seen.contains(&lit.negated()) {
                        return Ok(BoolCnfLit::Const(false));
                    }
                    if seen.insert(lit) {
                        active.push(lit);
                    }
                }
            }
        }
        match active.as_slice() {
            [] => Ok(BoolCnfLit::Const(true)),
            [lit] => Ok(*lit),
            _ => {
                let out = self.fresh_lit()?;
                for &lit in &active {
                    self.add_clause(&[out.negated(), lit])?;
                }
                let mut down = Vec::with_capacity(active.len() + 1);
                down.push(out);
                down.extend(active.iter().map(|lit| lit.negated()));
                self.add_clause(&down)?;
                Ok(out)
            }
        }
    }

    fn encode_or_lits(&mut self, lits: &[BoolCnfLit]) -> Result<BoolCnfLit, SolverError> {
        let mut active = Vec::new();
        let mut seen = HashSet::new();
        for &lit in lits {
            match lit {
                BoolCnfLit::Const(true) => return Ok(BoolCnfLit::Const(true)),
                BoolCnfLit::Const(false) => {}
                BoolCnfLit::Lit(_) => {
                    if seen.contains(&lit.negated()) {
                        return Ok(BoolCnfLit::Const(true));
                    }
                    if seen.insert(lit) {
                        active.push(lit);
                    }
                }
            }
        }
        match active.as_slice() {
            [] => Ok(BoolCnfLit::Const(false)),
            [lit] => Ok(*lit),
            _ => {
                let out = self.fresh_lit()?;
                for &lit in &active {
                    self.add_clause(&[out, lit.negated()])?;
                }
                let mut down = Vec::with_capacity(active.len() + 1);
                down.push(out.negated());
                down.extend(active.iter().copied());
                self.add_clause(&down)?;
                Ok(out)
            }
        }
    }

    fn encode_xor_lits(
        &mut self,
        lhs: BoolCnfLit,
        rhs: BoolCnfLit,
    ) -> Result<BoolCnfLit, SolverError> {
        match (lhs, rhs) {
            (BoolCnfLit::Const(a), BoolCnfLit::Const(b)) => Ok(BoolCnfLit::Const(a ^ b)),
            (BoolCnfLit::Const(false), lit) | (lit, BoolCnfLit::Const(false)) => Ok(lit),
            (BoolCnfLit::Const(true), lit) | (lit, BoolCnfLit::Const(true)) => Ok(lit.negated()),
            _ if lhs == rhs => Ok(BoolCnfLit::Const(false)),
            _ => {
                let out = self.fresh_lit()?;
                self.add_clause(&[lhs, rhs, out.negated()])?;
                self.add_clause(&[lhs.negated(), rhs.negated(), out.negated()])?;
                self.add_clause(&[lhs, rhs.negated(), out])?;
                self.add_clause(&[lhs.negated(), rhs, out])?;
                Ok(out)
            }
        }
    }

    fn encode_iff_lits(
        &mut self,
        lhs: BoolCnfLit,
        rhs: BoolCnfLit,
    ) -> Result<BoolCnfLit, SolverError> {
        match (lhs, rhs) {
            (BoolCnfLit::Const(a), BoolCnfLit::Const(b)) => Ok(BoolCnfLit::Const(a == b)),
            (BoolCnfLit::Const(true), lit) | (lit, BoolCnfLit::Const(true)) => Ok(lit),
            (BoolCnfLit::Const(false), lit) | (lit, BoolCnfLit::Const(false)) => Ok(lit.negated()),
            _ if lhs == rhs => Ok(BoolCnfLit::Const(true)),
            _ => {
                let out = self.fresh_lit()?;
                self.add_clause(&[lhs, rhs, out])?;
                self.add_clause(&[lhs.negated(), rhs.negated(), out])?;
                self.add_clause(&[lhs, rhs.negated(), out.negated()])?;
                self.add_clause(&[lhs.negated(), rhs, out.negated()])?;
                Ok(out)
            }
        }
    }

    fn encode_ite_lits(
        &mut self,
        condition: BoolCnfLit,
        then_lit: BoolCnfLit,
        else_lit: BoolCnfLit,
    ) -> Result<BoolCnfLit, SolverError> {
        match condition {
            BoolCnfLit::Const(true) => return Ok(then_lit),
            BoolCnfLit::Const(false) => return Ok(else_lit),
            BoolCnfLit::Lit(_) if then_lit == else_lit => return Ok(then_lit),
            _ => {}
        }
        let out = self.fresh_lit()?;
        self.add_clause(&[condition.negated(), then_lit.negated(), out])?;
        self.add_clause(&[condition.negated(), then_lit, out.negated()])?;
        self.add_clause(&[condition, else_lit.negated(), out])?;
        self.add_clause(&[condition, else_lit, out.negated()])?;
        Ok(out)
    }

    fn symbol_var(&mut self, symbol: SymbolId) -> Result<CnfVar, SolverError> {
        if let Some(&var) = self.symbol_var.get(&symbol) {
            return Ok(var);
        }
        let var = self.alloc_var()?;
        self.symbol_var.insert(symbol, var);
        Ok(var)
    }

    fn fresh_lit(&mut self) -> Result<BoolCnfLit, SolverError> {
        Ok(BoolCnfLit::Lit(CnfLit::positive(self.alloc_var()?)))
    }

    fn alloc_var(&mut self) -> Result<CnfVar, SolverError> {
        let var = CnfVar::new(self.next_var)
            .map_err(|error| SolverError::Backend(format!("arithmetic skeleton SAT: {error}")))?;
        self.next_var += 1;
        self.sat
            .reserve(self.next_var)
            .map_err(|error| map_incremental_sat_error(&error))?;
        Ok(var)
    }

    fn add_clause(&mut self, lits: &[BoolCnfLit]) -> Result<(), SolverError> {
        let mut clause = Vec::with_capacity(lits.len());
        for &lit in lits {
            match lit {
                BoolCnfLit::Const(true) => return Ok(()),
                BoolCnfLit::Const(false) => {}
                BoolCnfLit::Lit(lit) => clause.push(lit),
            }
        }
        clause.sort_unstable();
        for pair in clause.windows(2) {
            if pair[0].var() == pair[1].var() && pair[0].is_negated() != pair[1].is_negated() {
                return Ok(());
            }
        }
        clause.dedup();
        self.sat
            .add_clause(CnfClause::new(clause))
            .map_err(|error| map_incremental_sat_error(&error))
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum BoolCnfLit {
    Const(bool),
    Lit(CnfLit),
}

impl BoolCnfLit {
    fn negated(self) -> Self {
        match self {
            Self::Const(value) => Self::Const(!value),
            Self::Lit(lit) => Self::Lit(lit.negated()),
        }
    }
}

fn map_incremental_sat_error(error: &SatError) -> SolverError {
    SolverError::Backend(format!("arithmetic skeleton SAT failed: {error}"))
}

/// A clause forcing at least one atom in `core` to flip from `truths`. `core`
/// indexes `atoms`/`truths`.
fn block_clause(
    arena: &mut TermArena,
    atoms: &[ArithAtom],
    truths: &[bool],
    core: &[usize],
) -> Result<TermId, SolverError> {
    let mut clause: Option<TermId> = None;
    for &i in core {
        let prop = arena.var(atoms[i].prop);
        let lit = if truths[i] { arena.not(prop)? } else { prop };
        clause = Some(match clause {
            None => lit,
            Some(acc) => arena.or(acc, lit)?,
        });
    }
    clause.ok_or_else(|| SolverError::Backend("arith dpll: empty conflict clause".to_string()))
}

fn lemma_clause_over_original_terms(
    arena: &mut TermArena,
    lemma: &[ArithLemmaLiteral],
) -> Result<TermId, SolverError> {
    let mut clause: Option<TermId> = None;
    for literal in lemma {
        let lit = negate_original_arith_literal(arena, literal.literal)?;
        clause = Some(match clause {
            None => lit,
            Some(acc) => arena.or(acc, lit)?,
        });
    }
    clause.ok_or_else(|| SolverError::Backend("arith dpll: empty reusable lemma".to_string()))
}

fn negate_original_arith_literal(
    arena: &mut TermArena,
    literal: TermId,
) -> Result<TermId, SolverError> {
    if let Some(inner) = bool_not_child(arena, literal) {
        Ok(inner)
    } else {
        Ok(arena.not(literal)?)
    }
}

/// Records that the mutex pass read more atoms than its sibling would accept,
/// and answers whether it should therefore DECLINE.
///
/// The record runs unconditionally and the decline only under the lever, so the
/// shipped behaviour is byte-identical to the behaviour before this bound
/// existed — with one line of census surface added. It is recorded through
/// `config_registry::note_crossed`, which reaches `--trace` output as `; config
/// … crossed=` and, on a query the watchdog kills mid-search, as
/// `; partial config …`: the leading token changes rather than a field being
/// appended, so a consumer grepping for COMPLETE lines cannot sweep a
/// mid-search reading into a total. ADR-2075's whole finding was a census that
/// implemented only the first half of that contract, so the prefix is named
/// here rather than left to be rediscovered.
fn mutex_pass_input_declined(ctx: &ArithAbstractor) -> bool {
    if ctx.atoms.len() <= MAX_INITIAL_BOUND_MUTEX_ATOMS {
        return false;
    }
    crate::config_registry::note_crossed(
        "crates/axeyum-solver/src/dpll_lia.rs::MAX_INITIAL_BOUND_MUTEX_ATOMS",
        ctx.atoms.len() as u64,
        MAX_INITIAL_BOUND_MUTEX_ATOMS as u64,
    );
    mutex_atom_cap_enforced()
}

/// Whether crossing [`MAX_INITIAL_BOUND_MUTEX_ATOMS`] makes the mutex pass
/// decline. `AXEYUM_LIA_INITIAL_BOUND_MUTEX_ATOM_CAP=1`; **off by default**.
///
/// Fails CLOSED: anything but exactly `1` leaves the cap unenforced, so a
/// mistyped value cannot silently enable a capability change in both arms of an
/// A/B and report a confident zero.
pub(crate) fn mutex_atom_cap_enforced() -> bool {
    static ENFORCED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENFORCED.get_or_init(|| {
        std::env::var("AXEYUM_LIA_INITIAL_BOUND_MUTEX_ATOM_CAP").is_ok_and(|v| v.trim() == "1")
    })
}

/// Whether the initial bound-lemma refresh takes the incremental, expression-
/// indexed path. `AXEYUM_LIA_INITIAL_BOUND_INDEX=1`; **off by default**.
///
/// Both paths stay compiled in deliberately: that is what lets an A/B run **one
/// binary under two environment values** rather than comparing two builds, and
/// it is what makes the differential test in this module able to run the two
/// side by side on one input.
///
/// Read once through a `OnceLock`. The refresh is entered once per assertion —
/// 293,304 times on the worst measured row — so a per-call `env::var` would put
/// an allocating lookup in the path this exists to make cheap.
pub(crate) fn initial_bound_index_enabled() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| {
        std::env::var("AXEYUM_LIA_INITIAL_BOUND_INDEX").is_ok_and(|v| v.trim() == "1")
    })
}

/// Adds cheap theory lemmas for contradictory simple integer bounds before the
/// first SAT solve.
///
/// Generated benchmark families often encode finite branch selectors as
/// disjunctions over `x = 0`, `x = 1`, ... . Integer equality is represented as a
/// pair of order atoms, so the Boolean skeleton alone does not know that
/// `x >= 1` and `x <= 0` are mutually exclusive. Without these clauses the
/// DPLL(T) loop rediscovers those contradictions one SAT model at a time. Each
/// lemma recorded here is just the two-literal theory conflict
/// `{lower-bound, upper-bound}` and is verified by the same certificate checker
/// as dynamically learned conflicts. Only asserted bounds are pre-seeded here;
/// negated/complement bounds are still handled by the dynamic theory loop. This
/// keeps the Boolean skeleton small enough for large scalar abstractions while
/// pruning the common branch-selector conflict pattern.
fn initial_int_bound_mutex_lemmas(
    arena: &mut TermArena,
    ctx: &ArithAbstractor,
) -> Result<Vec<(TermId, Vec<ArithLemmaLiteral>)>, SolverError> {
    if mutex_pass_input_declined(ctx) {
        return Ok(Vec::new());
    }
    let mut bounds = Vec::new();
    for (idx, atom) in ctx.atoms.iter().enumerate() {
        bounds.extend(simple_int_literal_bounds(arena, idx, atom));
    }
    let conflicts = scan_bound_conflicts(&bounds);
    emit_bound_mutex_lemmas(arena, ctx, &conflicts)
}

/// [`initial_int_bound_mutex_lemmas`] over an already-extracted bound vector,
/// with the expression-indexed scan. See
/// [`IncrementalArithDpll::refresh_initial_lemmas_indexed`] for why both exist
/// and why the two produce the same lemma sequence.
fn initial_int_bound_mutex_lemmas_indexed(
    arena: &mut TermArena,
    ctx: &ArithAbstractor,
    bounds: &[SimpleIntBound],
) -> Result<Vec<(TermId, Vec<ArithLemmaLiteral>)>, SolverError> {
    if mutex_pass_input_declined(ctx) {
        return Ok(Vec::new());
    }
    let conflicts = scan_bound_conflicts_indexed(bounds);
    emit_bound_mutex_lemmas(arena, ctx, &conflicts)
}

/// The shipped scan: every ordered pair of bounds, in `(i, j)` lexicographic
/// order, truncated at [`MAX_INITIAL_BOUND_MUTEX_LEMMAS`] conflicts FOUND.
///
/// The cap is tested inside the loop, so it bounds what this produces and not
/// what it reads — which is the distinction [ADR-2075] §7(B) named. The measured
/// consequence is in [`IncrementalArithDpll::refresh_initial_lemmas_indexed`],
/// and it is not the one that ADR expected: the loop this walks is over the
/// BOUNDS (90 of them on the worst measured row), not over the atoms (7,794).
///
/// [ADR-2075]: https://github.com/axeyum/axeyum/blob/main/docs/research/09-decisions/adr-2075-the-silent-hang-is-not-silent-it-is-the-inventory-of-code-that-polls-no-deadline.md
fn scan_bound_conflicts(bounds: &[SimpleIntBound]) -> Vec<(SimpleIntBound, SimpleIntBound)> {
    let mut conflicts = Vec::new();
    let mut seen = HashSet::new();
    for i in 0..bounds.len() {
        for j in (i + 1)..bounds.len() {
            let Some((lower, upper)) = conflicting_bounds(&bounds[i], &bounds[j]) else {
                continue;
            };
            if !lower.truth || !upper.truth {
                continue;
            }
            let key = (lower.atom_idx, lower.truth, upper.atom_idx, upper.truth);
            if seen.insert(key) {
                conflicts.push((*lower, *upper));
                if conflicts.len() >= MAX_INITIAL_BOUND_MUTEX_LEMMAS {
                    break;
                }
            }
        }
        if conflicts.len() >= MAX_INITIAL_BOUND_MUTEX_LEMMAS {
            break;
        }
    }
    conflicts
}

/// [`scan_bound_conflicts`] with the inner loop restricted to the bounds that
/// can possibly match.
///
/// [`conflicting_bounds`] answers `None` unless `a.expr == b.expr`, so grouping
/// the indices by `expr` first and visiting only a group's members costs the
/// same answer for a fraction of the iterations. Each group's index vector is
/// built in increasing `i`, so it is sorted, and `partition_point` finds the
/// first member above `i`: the accepted pairs are therefore visited in exactly
/// the order the shipped double loop visits them, **including under the
/// truncation cap**, which is what makes the two sequences equal rather than
/// merely equal as sets.
///
/// The map is only ever looked up, never iterated, so no output here depends on
/// hash order (the determinism promise in `CLAUDE.md`).
fn scan_bound_conflicts_indexed(
    bounds: &[SimpleIntBound],
) -> Vec<(SimpleIntBound, SimpleIntBound)> {
    let mut by_expr: HashMap<TermId, Vec<usize>> = HashMap::new();
    for (i, bound) in bounds.iter().enumerate() {
        by_expr.entry(bound.expr).or_default().push(i);
    }

    let mut conflicts = Vec::new();
    let mut seen = HashSet::new();
    for i in 0..bounds.len() {
        let Some(group) = by_expr.get(&bounds[i].expr) else {
            continue;
        };
        let start = group.partition_point(|&j| j <= i);
        for &j in &group[start..] {
            let Some((lower, upper)) = conflicting_bounds(&bounds[i], &bounds[j]) else {
                continue;
            };
            if !lower.truth || !upper.truth {
                continue;
            }
            let key = (lower.atom_idx, lower.truth, upper.atom_idx, upper.truth);
            if seen.insert(key) {
                conflicts.push((*lower, *upper));
                if conflicts.len() >= MAX_INITIAL_BOUND_MUTEX_LEMMAS {
                    break;
                }
            }
        }
        if conflicts.len() >= MAX_INITIAL_BOUND_MUTEX_LEMMAS {
            break;
        }
    }
    conflicts
}

/// Builds the blocking clause and the reusable lemma for each conflicting bound
/// pair. Shared by both scans so the two paths cannot drift in what they emit,
/// only in which pairs they find.
fn emit_bound_mutex_lemmas(
    arena: &mut TermArena,
    ctx: &ArithAbstractor,
    conflicts: &[(SimpleIntBound, SimpleIntBound)],
) -> Result<Vec<(TermId, Vec<ArithLemmaLiteral>)>, SolverError> {
    let mut out = Vec::with_capacity(conflicts.len());
    for (lower, upper) in conflicts {
        let mut truths = vec![false; ctx.atoms.len()];
        truths[lower.atom_idx] = lower.truth;
        truths[upper.atom_idx] = upper.truth;
        let core = [lower.atom_idx, upper.atom_idx];
        let clause = block_clause(arena, &ctx.atoms, &truths, &core)?;
        let lemma = vec![
            static_lemma_literal(arena, &ctx.atoms[lower.atom_idx], lower.truth)?,
            static_lemma_literal(arena, &ctx.atoms[upper.atom_idx], upper.truth)?,
        ];
        out.push((clause, lemma));
    }
    Ok(out)
}

/// Adds adjacent monotonicity lemmas for simple integer bounds before the first
/// SAT solve.
///
/// For a fixed expression, a stronger lower bound implies the next weaker lower
/// bound (`x >= 2 => x >= 1`), and a stronger upper bound implies the next
/// weaker upper bound (`x <= 1 => x <= 2`). The same monotonicity applies to
/// complement literals once they are viewed as bounds (`not (x <= 1)` is
/// `x >= 2`). We seed only adjacent distinct thresholds, so the clause count is
/// linear in the discovered bound ladder rather than quadratic. Each implication
/// is recorded as the unsatisfiable core `{stronger_bound, not weaker_bound}`,
/// so it is checked by the same LIA certificate route as dynamic theory lemmas.
fn initial_int_bound_implication_lemmas(
    arena: &mut TermArena,
    ctx: &ArithAbstractor,
) -> Result<Vec<(TermId, Vec<ArithLemmaLiteral>)>, SolverError> {
    if implication_pass_declined(ctx) {
        return Ok(Vec::new());
    }

    let mut bounds = Vec::new();
    for (idx, atom) in ctx.atoms.iter().enumerate() {
        bounds.extend(simple_int_literal_bounds(arena, idx, atom));
    }
    initial_int_bound_implication_lemmas_from(arena, ctx, &bounds)
}

/// Whether the implication pass declines because its INPUT is too large, and
/// the record of that decline.
///
/// This is the half of the pair [ADR-2075] §7(B) singled out: the cap is tested
/// at entry, against what the pass would READ, and the crossing is recorded
/// where a census can see it — because an empty lemma vector is also what a
/// pass that ran and found nothing returns, so without the record the two
/// readings are the same bytes.
///
/// [ADR-2075]: https://github.com/axeyum/axeyum/blob/main/docs/research/09-decisions/adr-2075-the-silent-hang-is-not-silent-it-is-the-inventory-of-code-that-polls-no-deadline.md
fn implication_pass_declined(ctx: &ArithAbstractor) -> bool {
    if ctx.atoms.len() <= MAX_INITIAL_BOUND_IMPLICATION_ATOMS {
        return false;
    }
    crate::config_registry::note_crossed(
        "crates/axeyum-solver/src/dpll_lia.rs::MAX_INITIAL_BOUND_IMPLICATION_ATOMS",
        ctx.atoms.len() as u64,
        MAX_INITIAL_BOUND_IMPLICATION_ATOMS as u64,
    );
    true
}

/// [`initial_int_bound_implication_lemmas`] over an already-extracted bound
/// vector. The grouping below depends only on the ORDER of `bounds`, and the
/// cache the indexed refresh keeps is built by the same per-atom extraction in
/// the same order, so the two see identical groups.
fn initial_int_bound_implication_lemmas_indexed(
    arena: &mut TermArena,
    ctx: &ArithAbstractor,
    bounds: &[SimpleIntBound],
) -> Result<Vec<(TermId, Vec<ArithLemmaLiteral>)>, SolverError> {
    if implication_pass_declined(ctx) {
        return Ok(Vec::new());
    }
    initial_int_bound_implication_lemmas_from(arena, ctx, bounds)
}

fn initial_int_bound_implication_lemmas_from(
    arena: &mut TermArena,
    ctx: &ArithAbstractor,
    bounds: &[SimpleIntBound],
) -> Result<Vec<(TermId, Vec<ArithLemmaLiteral>)>, SolverError> {
    let mut groups: BTreeMap<(TermId, BoundSide), Vec<SimpleIntBound>> = BTreeMap::new();
    for bound in bounds {
        groups
            .entry((bound.expr, bound.side))
            .or_default()
            .push(*bound);
    }

    let mut implications = Vec::new();
    let mut seen = HashSet::new();
    for ((_expr, side), mut bounds) in groups {
        bounds.sort_by_key(|bound| (bound.value, bound.atom_idx, bound.truth));
        let mut distinct = Vec::new();
        for bound in bounds {
            if distinct
                .last()
                .is_none_or(|previous: &SimpleIntBound| previous.value != bound.value)
            {
                distinct.push(bound);
            }
        }

        for pair in distinct.windows(2) {
            let (stronger, weaker) = match side {
                BoundSide::Lower => (pair[1], pair[0]),
                BoundSide::Upper => (pair[0], pair[1]),
            };
            if stronger.atom_idx == weaker.atom_idx {
                continue;
            }
            let key = (
                stronger.atom_idx,
                stronger.truth,
                weaker.atom_idx,
                weaker.truth,
            );
            if seen.insert(key) {
                implications.push((stronger, weaker));
                if implications.len() >= MAX_INITIAL_BOUND_IMPLICATION_LEMMAS {
                    break;
                }
            }
        }
        if implications.len() >= MAX_INITIAL_BOUND_IMPLICATION_LEMMAS {
            break;
        }
    }

    let mut out = Vec::with_capacity(implications.len());
    for (stronger, weaker) in implications {
        let mut truths = vec![false; ctx.atoms.len()];
        truths[stronger.atom_idx] = stronger.truth;
        truths[weaker.atom_idx] = !weaker.truth;
        let core = [stronger.atom_idx, weaker.atom_idx];
        let clause = block_clause(arena, &ctx.atoms, &truths, &core)?;
        let lemma = vec![
            static_lemma_literal(arena, &ctx.atoms[stronger.atom_idx], stronger.truth)?,
            static_lemma_literal(arena, &ctx.atoms[weaker.atom_idx], !weaker.truth)?,
        ];
        out.push((clause, lemma));
    }
    Ok(out)
}

fn static_lemma_literal(
    arena: &mut TermArena,
    atom: &ArithAtom,
    truth: bool,
) -> Result<ArithLemmaLiteral, SolverError> {
    let literal = if truth {
        atom.term
    } else {
        arena
            .not(atom.term)
            .map_err(|e| SolverError::Backend(format!("arith bound lemma build failed: {e}")))?
    };
    Ok(ArithLemmaLiteral {
        prop: atom.prop,
        truth,
        literal,
        theory: atom.theory,
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum BoundSide {
    Lower,
    Upper,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SimpleIntBound {
    atom_idx: usize,
    expr: TermId,
    value: i128,
    side: BoundSide,
    truth: bool,
}

fn simple_int_literal_bounds(
    arena: &TermArena,
    atom_idx: usize,
    atom: &ArithAtom,
) -> Vec<SimpleIntBound> {
    if atom.theory != Theory::Int {
        return Vec::new();
    }
    let TermNode::App { op, args } = arena.node(atom.term) else {
        return Vec::new();
    };
    let strict = match op {
        Op::IntLt => true,
        Op::IntLe => false,
        _ => return Vec::new(),
    };
    simple_int_bounds_for_order(arena, atom_idx, args[0], args[1], strict)
}

fn simple_int_bounds_for_order(
    arena: &TermArena,
    atom_idx: usize,
    left: TermId,
    right: TermId,
    strict: bool,
) -> Vec<SimpleIntBound> {
    let left_const = int_const_value(arena, left);
    let right_const = int_const_value(arena, right);
    match (left_const, right_const) {
        (None, Some(c)) => bounds_for_expr_le_const(atom_idx, left, c, strict),
        (Some(c), None) => bounds_for_const_le_expr(atom_idx, right, c, strict),
        _ => Vec::new(),
    }
}

fn bounds_for_expr_le_const(
    atom_idx: usize,
    expr: TermId,
    c: i128,
    strict: bool,
) -> Vec<SimpleIntBound> {
    let Some(true_upper) = (if strict { c.checked_sub(1) } else { Some(c) }) else {
        return Vec::new();
    };
    let Some(false_lower) = (if strict { Some(c) } else { c.checked_add(1) }) else {
        return Vec::new();
    };
    vec![
        SimpleIntBound {
            atom_idx,
            expr,
            value: true_upper,
            side: BoundSide::Upper,
            truth: true,
        },
        SimpleIntBound {
            atom_idx,
            expr,
            value: false_lower,
            side: BoundSide::Lower,
            truth: false,
        },
    ]
}

fn bounds_for_const_le_expr(
    atom_idx: usize,
    expr: TermId,
    c: i128,
    strict: bool,
) -> Vec<SimpleIntBound> {
    let Some(true_lower) = (if strict { c.checked_add(1) } else { Some(c) }) else {
        return Vec::new();
    };
    let Some(false_upper) = (if strict { Some(c) } else { c.checked_sub(1) }) else {
        return Vec::new();
    };
    vec![
        SimpleIntBound {
            atom_idx,
            expr,
            value: true_lower,
            side: BoundSide::Lower,
            truth: true,
        },
        SimpleIntBound {
            atom_idx,
            expr,
            value: false_upper,
            side: BoundSide::Upper,
            truth: false,
        },
    ]
}

fn int_const_value(arena: &TermArena, term: TermId) -> Option<i128> {
    match arena.node(term) {
        TermNode::IntConst(value) => Some(*value),
        _ => None,
    }
}

fn conflicting_bounds<'a>(
    a: &'a SimpleIntBound,
    b: &'a SimpleIntBound,
) -> Option<(&'a SimpleIntBound, &'a SimpleIntBound)> {
    if a.expr != b.expr || a.side == b.side {
        return None;
    }
    if a.atom_idx == b.atom_idx && a.truth != b.truth {
        return None;
    }
    let (lower, upper) = if a.side == BoundSide::Lower {
        (a, b)
    } else {
        (b, a)
    };
    (lower.value > upper.value).then_some((lower, upper))
}

fn int_bound_and_is_contradiction(arena: &TermArena, terms: &[TermId]) -> bool {
    let mut flat = Vec::new();
    for &term in terms {
        flatten_bool_and(arena, term, &mut flat);
    }
    let bounds = flat
        .iter()
        .flat_map(|&term| int_bounds_for_bool_literal(arena, term, true))
        .collect::<Vec<_>>();
    int_bounds_have_conflict(&bounds)
}

fn int_bound_or_is_tautology(arena: &TermArena, terms: &[TermId]) -> bool {
    let mut flat = Vec::new();
    for &term in terms {
        flatten_bool_or(arena, term, &mut flat);
    }
    let bounds = flat
        .iter()
        .flat_map(|&term| int_bounds_for_bool_literal(arena, term, false))
        .collect::<Vec<_>>();
    int_bounds_have_conflict(&bounds)
}

fn int_bounds_have_conflict(bounds: &[SimpleIntBound]) -> bool {
    let mut extrema: HashMap<TermId, (Vec<SimpleIntBound>, Vec<SimpleIntBound>)> = HashMap::new();
    for &bound in bounds {
        let (lowers, uppers) = extrema.entry(bound.expr).or_default();
        let candidates = match bound.side {
            BoundSide::Lower => lowers,
            BoundSide::Upper => uppers,
        };
        if candidates.iter().any(|candidate| {
            candidate.value == bound.value
                && candidate.atom_idx == bound.atom_idx
                && candidate.truth == bound.truth
        }) {
            continue;
        }
        candidates.push(bound);
        candidates.sort_by_key(|candidate| (candidate.value, candidate.atom_idx, candidate.truth));
        if bound.side == BoundSide::Lower {
            candidates.reverse();
        }
        // The most extreme candidate decides the result unless it is the
        // complementary view of the same source atom. One runner-up is enough:
        // a source atom contributes at most one bound on a given side.
        candidates.truncate(2);
    }

    for (lowers, uppers) in extrema.values() {
        for lower in lowers {
            for upper in uppers {
                if conflicting_bounds(lower, upper).is_some() {
                    return true;
                }
            }
        }
    }
    false
}

fn int_bounds_for_bool_literal(
    arena: &TermArena,
    term: TermId,
    truth: bool,
) -> Vec<SimpleIntBound> {
    if let Some(inner) = bool_not_child(arena, term) {
        return int_bounds_for_bool_literal(arena, inner, !truth);
    }

    let TermNode::App { op, args } = arena.node(term) else {
        return Vec::new();
    };
    let Some((left, right, strict)) = canonical_int_order(args, *op, arena) else {
        return Vec::new();
    };
    simple_int_bounds_for_order(arena, term.index(), left, right, strict)
        .into_iter()
        .filter(|bound| bound.truth == truth)
        .collect()
}

fn canonical_int_order(
    args: &[TermId],
    op: Op,
    arena: &TermArena,
) -> Option<(TermId, TermId, bool)> {
    if args.len() != 2 {
        return None;
    }
    match op {
        Op::IntLe => Some((args[0], args[1], false)),
        Op::IntLt => Some((args[0], args[1], true)),
        Op::IntGe => Some((args[1], args[0], false)),
        Op::IntGt => Some((args[1], args[0], true)),
        _ => None,
    }
    .filter(|(left, right, _strict)| {
        arena.sort_of(*left) == Sort::Int && arena.sort_of(*right) == Sort::Int
    })
}

/// One abstracted arithmetic order atom: its fresh proposition, the atom term,
/// and which theory decides it.
struct ArithAtom {
    prop: SymbolId,
    term: TermId,
    theory: Theory,
}

/// Abstracts Boolean structure over linear-arithmetic atoms into a propositional
/// skeleton.
#[derive(Default)]
struct ArithAbstractor {
    atom_of: HashMap<TermId, SymbolId>,
    props: HashSet<SymbolId>,
    atoms: Vec<ArithAtom>,
    fresh_counter: usize,
    deadline: Option<Instant>,
    timed_out: bool,
    /// Memo for [`ArithAbstractor::abstract_term`]: the skeleton already built
    /// for a term, so a subterm reachable by many paths through the assertion
    /// **DAG** is rebuilt once rather than once per path.
    ///
    /// Without it the recursion is a *tree* walk over a DAG, i.e. exponential
    /// in the sharing. `atom_of` above memoises the LEAVES and was mistaken for
    /// this: it stops an atom being re-admitted, and does nothing at all about
    /// the Boolean structure above it, which is where the sharing lives.
    ///
    /// `dpll_t::Abstractor` was given the same memo on 2026-09-12 (`c4046c2d6`)
    /// and that fixed the `cpachecker-induction` family reached through the
    /// `nra` route. It did not touch this abstractor, which is the one the
    /// `euf` lazy-UF+arithmetic route reaches — 49 of `QF_UFLRA`'s 51 watchdog
    /// files. Measured here on `cpachecker-induction.minepump_spec1_product56…`
    /// at a 12 s budget: the SECOND `abstract_term` call held the whole budget
    /// and the worker was killed inside it.
    ///
    /// Denotation-identical, for the same reason it is there: the abstraction
    /// of a term depends only on that term and on `atom_of`, itself keyed by
    /// term, so a repeat call already had to return the same skeleton.
    ///
    /// A timed-out walk is NEVER memoised: it returns a `false` constant that
    /// stands for "we stopped", not for the term's abstraction, and caching it
    /// would make that placeholder permanent for the rest of the build.
    memo: HashMap<TermId, TermId>,
    /// How many times the walk has EXPANDED a node (a memo miss), over the
    /// whole abstraction.
    ///
    /// The memo above is a *performance* claim, and a performance claim that
    /// nothing counts is a comment. This is the falsifiable form: with the memo
    /// the walk is linear in the DAG, so this stays within a small multiple of
    /// the number of distinct nodes. Without it the same walk is exponential in
    /// the sharing, and
    /// `the_abstraction_expands_a_shared_dag_once_per_node` fails on the COUNT
    /// rather than on a wall time — a timing assertion on a box at load 20 is
    /// not a guard, it is a coin flip.
    abstract_expansions: u64,
}

impl ArithAbstractor {
    // Search may create unrelated terms between two negated atoms. Assign
    // these IDs in abstraction order on both sides of the certificate boundary.
    fn intern_negative_literals(&self, arena: &mut TermArena) -> Result<(), SolverError> {
        for atom in &self.atoms {
            arena.not(atom.term)?;
        }
        Ok(())
    }

    fn is_atom_prop(&self, symbol: SymbolId) -> bool {
        self.props.contains(&symbol)
    }

    /// Memoising wrapper over [`ArithAbstractor::abstract_term_uncached`].
    ///
    /// See [`ArithAbstractor::memo`] for why this exists and why it cannot
    /// change an answer.
    fn abstract_term(
        &mut self,
        arena: &mut TermArena,
        term: TermId,
    ) -> Result<TermId, SolverError> {
        if let Some(&cached) = self.memo.get(&term) {
            return Ok(cached);
        }
        let rebuilt = self.abstract_term_uncached(arena, term)?;
        // Never cache a stopped walk: the `false` constant it returns stands
        // for "we ran out of budget", not for this term's abstraction.
        if !self.timed_out {
            self.memo.insert(term, rebuilt);
        }
        Ok(rebuilt)
    }

    fn abstract_term_uncached(
        &mut self,
        arena: &mut TermArena,
        term: TermId,
    ) -> Result<TermId, SolverError> {
        self.abstract_expansions += 1;
        if crate::portfolio::stop_or_past_deadline(self.deadline) {
            self.timed_out = true;
            return Ok(arena.bool_const(false));
        }
        let node = arena.node(term).clone();
        match node {
            TermNode::BoolConst(_) => Ok(term),
            TermNode::Symbol(_) if arena.sort_of(term) == Sort::Bool => Ok(term),
            TermNode::App { op, args } => match op {
                Op::BoolNot => self.abstract_negation(arena, args[0]),
                Op::BoolAnd => self.abstract_and(arena, &args),
                Op::BoolOr => self.abstract_or(arena, &args),
                Op::BoolXor => self.abstract_xor(arena, &args),
                Op::BoolImplies => self.abstract_implies(arena, &args),
                Op::Eq if args[0] == args[1] => Ok(arena.bool_const(true)),
                Op::Eq if arena.sort_of(args[0]) == Sort::Bool => {
                    self.abstract_bool_eq(arena, &args)
                }
                Op::Ite if arena.sort_of(term) == Sort::Bool => {
                    let c = self.abstract_term(arena, args[0])?;
                    if let Some(value) = bool_const_value(arena, c) {
                        return self.abstract_term(arena, args[if value { 1 } else { 2 }]);
                    }
                    let t = self.abstract_term(arena, args[1])?;
                    let e = self.abstract_term(arena, args[2])?;
                    if t == e {
                        return Ok(t);
                    }
                    match (bool_const_value(arena, t), bool_const_value(arena, e)) {
                        (Some(true), Some(false)) => Ok(c),
                        (Some(false), Some(true)) => Self::negate_abstracted(arena, c),
                        _ => Ok(arena.ite(c, t, e)?),
                    }
                }
                Op::IntLt | Op::IntLe | Op::IntGt | Op::IntGe => {
                    self.order_atom(arena, term, op, &args, Theory::Int)
                }
                Op::RealLt | Op::RealLe | Op::RealGt | Op::RealGe => {
                    self.order_atom(arena, term, op, &args, Theory::Real)
                }
                Op::Eq if arena.sort_of(args[0]) == Sort::Int => {
                    let le = arena.int_le(args[0], args[1])?;
                    let ge = arena.int_ge(args[0], args[1])?;
                    let le_prop = self.abstract_term(arena, le)?;
                    let ge_prop = self.abstract_term(arena, ge)?;
                    Ok(arena.and(le_prop, ge_prop)?)
                }
                Op::Eq if arena.sort_of(args[0]) == Sort::Real => {
                    let le = arena.real_le(args[0], args[1])?;
                    let ge = arena.real_ge(args[0], args[1])?;
                    let le_prop = self.abstract_term(arena, le)?;
                    let ge_prop = self.abstract_term(arena, ge)?;
                    Ok(arena.and(le_prop, ge_prop)?)
                }
                _ => Err(SolverError::Unsupported(
                    "lazy arithmetic: assertion is not Boolean structure over linear-arithmetic \
                     atoms"
                        .to_owned(),
                )),
            },
            _ => Err(SolverError::Unsupported(
                "lazy arithmetic: non-Boolean, non-arithmetic-atom term in a Boolean position"
                    .to_owned(),
            )),
        }
    }

    fn abstract_and(
        &mut self,
        arena: &mut TermArena,
        args: &[TermId],
    ) -> Result<TermId, SolverError> {
        let mut flat = Vec::new();
        for &arg in args {
            flatten_bool_and(arena, arg, &mut flat);
        }
        if int_bound_and_is_contradiction(arena, &flat) {
            return Ok(arena.bool_const(false));
        }
        let mut terms = Vec::with_capacity(flat.len());
        for arg in flat {
            let term = self.abstract_term(arena, arg)?;
            if self.timed_out {
                return Ok(term);
            }
            if matches!(bool_const_value(arena, term), Some(false)) {
                return Ok(term);
            }
            terms.push(term);
        }
        simplify_bool_and(arena, terms)
    }

    fn abstract_or(
        &mut self,
        arena: &mut TermArena,
        args: &[TermId],
    ) -> Result<TermId, SolverError> {
        let mut flat = Vec::new();
        for &arg in args {
            flatten_bool_or(arena, arg, &mut flat);
        }
        if int_bound_or_is_tautology(arena, &flat) {
            return Ok(arena.bool_const(true));
        }
        let mut terms = Vec::with_capacity(flat.len());
        for arg in flat {
            let term = self.abstract_term(arena, arg)?;
            if self.timed_out {
                return Ok(term);
            }
            if matches!(bool_const_value(arena, term), Some(true)) {
                return Ok(term);
            }
            terms.push(term);
        }
        simplify_bool_or(arena, terms)
    }

    fn abstract_xor(
        &mut self,
        arena: &mut TermArena,
        args: &[TermId],
    ) -> Result<TermId, SolverError> {
        let a = self.abstract_term(arena, args[0])?;
        let b = self.abstract_term(arena, args[1])?;
        match (bool_const_value(arena, a), bool_const_value(arena, b)) {
            (Some(x), Some(y)) => Ok(arena.bool_const(x ^ y)),
            (Some(false), _) => Ok(b),
            (_, Some(false)) => Ok(a),
            (Some(true), _) => Self::negate_abstracted(arena, b),
            (_, Some(true)) => Self::negate_abstracted(arena, a),
            _ if a == b => Ok(arena.bool_const(false)),
            _ => Ok(arena.xor(a, b)?),
        }
    }

    fn abstract_implies(
        &mut self,
        arena: &mut TermArena,
        args: &[TermId],
    ) -> Result<TermId, SolverError> {
        let a = self.abstract_term(arena, args[0])?;
        match bool_const_value(arena, a) {
            Some(false) => return Ok(arena.bool_const(true)),
            Some(true) => return self.abstract_term(arena, args[1]),
            None => {}
        }
        let b = self.abstract_term(arena, args[1])?;
        match bool_const_value(arena, b) {
            Some(true) => Ok(arena.bool_const(true)),
            Some(false) => Self::negate_abstracted(arena, a),
            None if a == b => Ok(arena.bool_const(true)),
            // Keep the implication shape instead of flattening `(a1 ∧ a2) => b`
            // to `¬a1 ∨ ¬a2 ∨ b`: the flatter form is logically equivalent, but
            // on the generated QF_UFLIA overbound rows it loses the first 1 s UF
            // candidate by changing SAT search shape.
            None => Ok(arena.implies(a, b)?),
        }
    }

    fn abstract_bool_eq(
        &mut self,
        arena: &mut TermArena,
        args: &[TermId],
    ) -> Result<TermId, SolverError> {
        let a = self.abstract_term(arena, args[0])?;
        let b = self.abstract_term(arena, args[1])?;
        match (bool_const_value(arena, a), bool_const_value(arena, b)) {
            (Some(x), Some(y)) => Ok(arena.bool_const(x == y)),
            (Some(true), _) => Ok(b),
            (_, Some(true)) => Ok(a),
            (Some(false), _) => Self::negate_abstracted(arena, b),
            (_, Some(false)) => Self::negate_abstracted(arena, a),
            _ if a == b => Ok(arena.bool_const(true)),
            _ => Ok(arena.eq(a, b)?),
        }
    }

    fn negate_abstracted(arena: &mut TermArena, term: TermId) -> Result<TermId, SolverError> {
        if let Some(value) = bool_const_value(arena, term) {
            return Ok(arena.bool_const(!value));
        }
        if let Some(inner) = bool_not_child(arena, term) {
            return Ok(inner);
        }
        Ok(arena.not(term)?)
    }

    fn abstract_negation(
        &mut self,
        arena: &mut TermArena,
        inner: TermId,
    ) -> Result<TermId, SolverError> {
        let node = arena.node(inner).clone();
        match node {
            TermNode::BoolConst(value) => Ok(arena.bool_const(!value)),
            TermNode::App { op, args } => match op {
                Op::Eq if args[0] == args[1] => Ok(arena.bool_const(false)),
                _ => {
                    let a = self.abstract_term(arena, inner)?;
                    Self::negate_abstracted(arena, a)
                }
            },
            _ => {
                let a = self.abstract_term(arena, inner)?;
                Self::negate_abstracted(arena, a)
            }
        }
    }

    fn order_atom(
        &mut self,
        arena: &mut TermArena,
        term: TermId,
        op: Op,
        args: &[TermId],
        theory: Theory,
    ) -> Result<TermId, SolverError> {
        if args[0] == args[1] {
            return Ok(arena.bool_const(matches!(
                op,
                Op::IntLe | Op::IntGe | Op::RealLe | Op::RealGe
            )));
        }
        let (canonical, polarity) = match op {
            Op::IntLe | Op::RealLe => (term, true),
            Op::IntGe => (arena.int_le(args[1], args[0])?, true),
            Op::IntLt => (arena.int_le(args[1], args[0])?, false),
            Op::IntGt => (arena.int_le(args[0], args[1])?, false),
            Op::RealGe => (arena.real_le(args[1], args[0])?, true),
            Op::RealLt => (arena.real_le(args[1], args[0])?, false),
            Op::RealGt => (arena.real_le(args[0], args[1])?, false),
            _ => unreachable!("order_atom called only for arithmetic order atoms"),
        };
        // Only for an atom this abstractor has not already admitted. The check
        // is a WHOLE conjunctive decision (`check_with_lra` / `check_with_lia_
        // opaque_apps` — collection, Fourier–Motzkin, simplex) run to find out
        // whether one atom is in the fragment, and it carries no deadline of
        // its own. Unguarded it re-ran for every occurrence of every atom:
        // measured 2026-09-12 on the `QF_UFLRA`
        // `cpachecker-induction.32_1_cilled…` family, **11,236** deadline-free
        // `lra::decide_within` calls on one-assertion systems in a 6 s run.
        // `atom_of` already keys the proposition by this same canonical term,
        // so a hit is an atom that passed this check when it was first seen.
        if !self.atom_of.contains_key(&canonical) {
            Self::ensure_supported_atom(arena, canonical, theory)?;
        }
        let prop = self.atom(arena, canonical, theory);
        let prop_term = arena.var(prop);
        if polarity {
            Ok(prop_term)
        } else {
            Self::negate_abstracted(arena, prop_term)
        }
    }

    fn ensure_supported_atom(
        arena: &TermArena,
        atom: TermId,
        theory: Theory,
    ) -> Result<(), SolverError> {
        // A membership question, answered by the collector alone.
        //
        // This used to be `check_with_lra(arena, &[atom])` /
        // `check_with_lia_opaque_apps(arena, &[atom])` — a WHOLE conjunctive
        // decision (collection, then Fourier–Motzkin or the exact-rational
        // simplex) run to find out whether one atom is in the fragment, with
        // the verdict then thrown away. It carried no deadline of its own, so
        // the abstraction build it sits in could not be stopped by any budget:
        // measured 2026-09-12 on `QF_UFLRA`'s `cpachecker-induction.minepump_
        // spec1_product56…`, **540** such decisions inside one build, 539
        // reaching Fourier–Motzkin, and the build still running when the
        // harness watchdog fired at 12 s.
        //
        // Every `Unsupported` either route can raise comes from its collector —
        // see `lra::atom_in_lra_fragment` for the four sites and why nothing
        // past collection can produce one. So the search after collection could
        // never change this answer.
        //
        // Memoising the call (the same day, one commit earlier) cut it from
        // 11,236 decisions to one per DISTINCT atom. That is the right guard
        // and it is not enough: 540 distinct atoms is still 540 whole
        // decisions. Not running the search is what makes the phase cheap.
        //
        // ADR-2065: the real side now asks the SAME question the integer side
        // has always asked — membership *with* uninterpreted real applications
        // and real array reads admitted as opaque columns. Before it, two to
        // four such atoms discarded a 14-conjunct `AUFLIRA` query whose
        // refutation was propositional. With the kill switch set this is
        // byte-for-byte the old membership test.
        let result = match theory {
            Theory::Int => crate::lra::atom_in_lia_opaque_fragment(arena, atom),
            Theory::Real if crate::lra::opaque_real_apps_enabled() => {
                crate::lra::atom_in_lra_opaque_fragment(arena, atom)
            }
            Theory::Real => crate::lra::atom_in_lra_fragment(arena, atom),
        };
        match result {
            Ok(()) => Ok(()),
            Err(SolverError::Unsupported(detail)) => Err(SolverError::Unsupported(format!(
                "lazy arithmetic: unsupported arithmetic atom: {detail}"
            ))),
            Err(error) => Err(error),
        }
    }

    fn atom(&mut self, arena: &mut TermArena, term: TermId, theory: Theory) -> SymbolId {
        if let Some(&prop) = self.atom_of.get(&term) {
            return prop;
        }
        let name = format!("{ATOM_PREFIX}{}", self.fresh_counter);
        self.fresh_counter += 1;
        let prop = arena
            .declare_internal(&name, Sort::Bool)
            .expect("fresh Boolean proposition declares");
        self.atom_of.insert(term, prop);
        self.props.insert(prop);
        self.atoms.push(ArithAtom { prop, term, theory });
        prop
    }

    fn has_opaque_int_apps(&self, arena: &TermArena) -> bool {
        self.atoms.iter().any(|atom| {
            atom.theory == Theory::Int
                && contains_int_uf_application(arena, atom.term, &mut HashSet::new())
        })
    }

    /// The real mirror of [`ArithAbstractor::has_opaque_int_apps`] (ADR-2065):
    /// whether any admitted real atom carries a subterm the linear-real
    /// collector only accepted by making it an opaque column.
    ///
    /// Gates both `sat` exits of the refinement loop. With the abstraction off
    /// no such atom can have been admitted, so this is `false` by construction
    /// and the scan is skipped rather than merely returning `false` — a scan
    /// over every atom of every round is not free.
    fn has_opaque_real_apps(&self, arena: &TermArena) -> bool {
        crate::lra::opaque_real_apps_enabled()
            && self.atoms.iter().any(|atom| {
                atom.theory == Theory::Real
                    && contains_real_opaque_subterm(arena, atom.term, &mut HashSet::new())
            })
    }
}

fn bool_const_value(arena: &TermArena, term: TermId) -> Option<bool> {
    match arena.node(term) {
        TermNode::BoolConst(value) => Some(*value),
        _ => None,
    }
}

fn simplify_bool_and(arena: &mut TermArena, terms: Vec<TermId>) -> Result<TermId, SolverError> {
    let mut flat = Vec::new();
    for term in terms {
        flatten_bool_and(arena, term, &mut flat);
    }

    let mut active = Vec::new();
    let mut active_set = HashSet::new();
    let mut negated_children = HashSet::new();
    for term in flat {
        match bool_const_value(arena, term) {
            Some(false) => return Ok(arena.bool_const(false)),
            Some(true) => continue,
            None => {}
        }
        if active_set.contains(&term) {
            continue;
        }
        if bool_not_child(arena, term).is_some_and(|inner| active_set.contains(&inner))
            || negated_children.contains(&term)
        {
            return Ok(arena.bool_const(false));
        }
        active_set.insert(term);
        if let Some(inner) = bool_not_child(arena, term) {
            negated_children.insert(inner);
        }
        active.push(term);
    }
    if bool_and_is_contradiction(arena, &active) {
        return Ok(arena.bool_const(false));
    }
    rebuild_bool_and(arena, active)
}

fn simplify_bool_or(arena: &mut TermArena, terms: Vec<TermId>) -> Result<TermId, SolverError> {
    let mut flat = Vec::new();
    for term in terms {
        flatten_bool_or(arena, term, &mut flat);
    }

    let mut active = Vec::new();
    let mut active_set = HashSet::new();
    let mut negated_children = HashSet::new();
    for term in flat {
        match bool_const_value(arena, term) {
            Some(true) => return Ok(arena.bool_const(true)),
            Some(false) => continue,
            None => {}
        }
        if active_set.contains(&term) {
            continue;
        }
        if bool_not_child(arena, term).is_some_and(|inner| active_set.contains(&inner))
            || negated_children.contains(&term)
        {
            return Ok(arena.bool_const(true));
        }
        active_set.insert(term);
        if let Some(inner) = bool_not_child(arena, term) {
            negated_children.insert(inner);
        }
        active.push(term);
    }
    if bool_or_is_tautology(arena, &active) {
        return Ok(arena.bool_const(true));
    }
    rebuild_bool_or(arena, active)
}

fn flatten_bool_and(arena: &TermArena, term: TermId, out: &mut Vec<TermId>) {
    let mut work = vec![term];
    while let Some(current) = work.pop() {
        if let TermNode::App {
            op: Op::BoolAnd,
            args,
        } = arena.node(current)
        {
            for &arg in args.iter().rev() {
                work.push(arg);
            }
        } else {
            out.push(current);
        }
    }
}

fn flatten_bool_or(arena: &TermArena, term: TermId, out: &mut Vec<TermId>) {
    let mut work = vec![term];
    while let Some(current) = work.pop() {
        if let TermNode::App {
            op: Op::BoolOr,
            args,
        } = arena.node(current)
        {
            for &arg in args.iter().rev() {
                work.push(arg);
            }
        } else {
            out.push(current);
        }
    }
}

fn bool_not_child(arena: &TermArena, term: TermId) -> Option<TermId> {
    let TermNode::App {
        op: Op::BoolNot,
        args,
    } = arena.node(term)
    else {
        return None;
    };
    Some(args[0])
}

fn bool_or_is_tautology(arena: &TermArena, terms: &[TermId]) -> bool {
    let term_set = terms.iter().copied().collect::<HashSet<_>>();
    let negated_children = terms
        .iter()
        .filter_map(|&term| bool_not_child(arena, term))
        .collect::<HashSet<_>>();
    for &term in terms {
        if let Some(inner) = bool_not_child(arena, term) {
            let mut and_children = Vec::new();
            flatten_bool_and(arena, inner, &mut and_children);
            if and_children.len() > 1 && and_children.iter().any(|child| term_set.contains(child)) {
                return true;
            }

            let mut or_children = Vec::new();
            flatten_bool_or(arena, inner, &mut or_children);
            if or_children.len() > 1 && or_children.iter().all(|child| term_set.contains(child)) {
                return true;
            }
        } else {
            let mut and_children = Vec::new();
            flatten_bool_and(arena, term, &mut and_children);
            if and_children.len() > 1
                && and_children.iter().all(|&child| {
                    bool_not_child(arena, child).is_some_and(|inner| term_set.contains(&inner))
                        || negated_children.contains(&child)
                })
            {
                return true;
            }
        }
    }
    false
}

fn bool_and_is_contradiction(arena: &TermArena, terms: &[TermId]) -> bool {
    let term_set = terms.iter().copied().collect::<HashSet<_>>();
    let negated_children = terms
        .iter()
        .filter_map(|&term| bool_not_child(arena, term))
        .collect::<HashSet<_>>();
    for &term in terms {
        if let Some(inner) = bool_not_child(arena, term) {
            let mut or_children = Vec::new();
            flatten_bool_or(arena, inner, &mut or_children);
            if or_children.len() > 1 && or_children.iter().any(|child| term_set.contains(child)) {
                return true;
            }

            let mut and_children = Vec::new();
            flatten_bool_and(arena, inner, &mut and_children);
            if and_children.len() > 1 && and_children.iter().all(|child| term_set.contains(child)) {
                return true;
            }
        } else {
            let mut or_children = Vec::new();
            flatten_bool_or(arena, term, &mut or_children);
            if or_children.len() > 1
                && or_children.iter().all(|&child| {
                    bool_not_child(arena, child).is_some_and(|inner| term_set.contains(&inner))
                        || negated_children.contains(&child)
                })
            {
                return true;
            }
        }
    }
    false
}

fn rebuild_bool_and(arena: &mut TermArena, terms: Vec<TermId>) -> Result<TermId, SolverError> {
    let mut iter = terms.into_iter();
    let Some(mut acc) = iter.next() else {
        return Ok(arena.bool_const(true));
    };
    for term in iter {
        acc = arena.and(acc, term)?;
    }
    Ok(acc)
}

fn rebuild_bool_or(arena: &mut TermArena, terms: Vec<TermId>) -> Result<TermId, SolverError> {
    let mut iter = terms.into_iter();
    let Some(mut acc) = iter.next() else {
        return Ok(arena.bool_const(false));
    };
    for term in iter {
        acc = arena.or(acc, term)?;
    }
    Ok(acc)
}

fn contains_int_uf_application(
    arena: &TermArena,
    term: TermId,
    seen: &mut HashSet<TermId>,
) -> bool {
    if !seen.insert(term) {
        return false;
    }
    let TermNode::App { op, args } = arena.node(term) else {
        return false;
    };
    if matches!(op, Op::Apply(_)) && arena.sort_of(term) == Sort::Int {
        return true;
    }
    args.iter()
        .any(|&arg| contains_int_uf_application(arena, arg, seen))
}

/// Whether `term` contains a real-sorted subterm that the ADR-2065 abstraction
/// would turn into an opaque column — an uninterpreted application or an array
/// read of real sort.
///
/// The shapes here must be the SAME two the linearizer's opaque arm accepts
/// (`lra::Collector::linearize_uncached`). They are the authority; this is the
/// detector, and a shape admitted there but missed here would be an atom whose
/// abstraction no `sat` guard sees.
fn contains_real_opaque_subterm(
    arena: &TermArena,
    term: TermId,
    seen: &mut HashSet<TermId>,
) -> bool {
    if !seen.insert(term) {
        return false;
    }
    let TermNode::App { op, args } = arena.node(term) else {
        return false;
    };
    if matches!(op, Op::Apply(_) | Op::Select) && arena.sort_of(term) == Sort::Real {
        return true;
    }
    args.iter()
        .any(|&arg| contains_real_opaque_subterm(arena, arg, seen))
}

fn contains_smtlib_unspecified_arith(arena: &TermArena, assertions: &[TermId]) -> bool {
    let mut seen = HashSet::new();
    let mut stack = assertions.to_vec();
    while let Some(term) = stack.pop() {
        if !seen.insert(term) {
            continue;
        }
        if let TermNode::App { op, args } = arena.node(term) {
            match op {
                Op::IntDiv | Op::IntMod
                    if args
                        .get(1)
                        .is_none_or(|&divisor| !is_known_nonzero_int(arena, divisor)) =>
                {
                    return true;
                }
                Op::RealDiv
                    if args
                        .get(1)
                        .is_none_or(|&divisor| !is_known_nonzero_real(arena, divisor)) =>
                {
                    return true;
                }
                _ => {}
            }
            stack.extend(args.iter().copied());
        }
    }
    false
}

fn is_known_nonzero_int(arena: &TermArena, term: TermId) -> bool {
    matches!(arena.node(term), TermNode::IntConst(value) if *value != 0)
}

fn is_known_nonzero_real(arena: &TermArena, term: TermId) -> bool {
    matches!(arena.node(term), TermNode::RealConst(value) if !value.is_zero())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lra::check_with_lia_simplex;

    /// ADR-2170: the lemma theory picks the decider that re-checks the lemma,
    /// and an integer decider refutes `0 < x < 1` where a real one does not.
    /// A real lemma relabelled `Int` must not verify for the satisfiable real
    /// problem it was forged against; the identical lemma labelled `Real` is
    /// the control (it fails only because it is theory-satisfiable).
    ///
    /// Not a mutation guard for the `theory` comparison in `verify_for`: with
    /// that comparison deleted this still passes, because the integer decider
    /// declines real-sorted literals on its own. The comparison is kept so the
    /// rejection does not rest on that decider's input check.
    #[test]
    fn verify_for_binds_the_lemma_theory_to_the_atom() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Real).unwrap();
        let x = arena.var(x);
        let zero = arena.real_const(axeyum_ir::Rational::integer(0));
        let one = arena.real_const(axeyum_ir::Rational::integer(1));
        let above_zero = arena.real_gt(x, zero).unwrap();
        let below_one = arena.real_lt(x, one).unwrap();
        let assertions = vec![above_zero, below_one];

        let mut scratch = arena.clone();
        let mut abstractor = ArithAbstractor::default();
        let skeleton = assertions
            .iter()
            .map(|&a| abstractor.abstract_term(&mut scratch, a).unwrap())
            .collect::<Vec<_>>();
        assert_eq!(abstractor.atoms.len(), 2);
        let forged = |arena: &mut TermArena, theory: Theory| ArithDpllRefutation {
            skeleton: skeleton.clone(),
            lemmas: vec![
                abstractor
                    .atoms
                    .iter()
                    .map(|atom| ArithLemmaLiteral {
                        prop: atom.prop,
                        truth: false,
                        literal: arena.not(atom.term).unwrap(),
                        theory,
                    })
                    .collect(),
            ],
            propositional_proof: None,
        };
        let honest_label = forged(&mut scratch, Theory::Real);
        let relabelled = forged(&mut scratch, Theory::Int);
        assert!(!honest_label.verify_for(&scratch, &assertions).unwrap());
        assert!(
            !relabelled
                .verify_for(&scratch, &assertions)
                .unwrap_or(false),
            "an Int-labelled lemma over real atoms must not refute a satisfiable real problem"
        );
    }

    #[test]
    fn abstractor_survives_a_deep_boolean_spine() {
        const DEPTH: usize = 100_000;
        let mut arena = TermArena::new();
        let leaf = arena.bool_const(true);
        let mut root = leaf;
        for _ in 0..DEPTH {
            root = arena.and(root, leaf).expect("Boolean conjunction");
        }

        let mut ctx = ArithAbstractor::default();
        let abstracted = ctx
            .abstract_term(&mut arena, root)
            .expect("deep Boolean abstraction");
        assert!(matches!(arena.node(abstracted), TermNode::BoolConst(true)));
        assert!(!ctx.timed_out);
        assert!(ctx.atoms.is_empty());
    }

    #[test]
    fn abstractor_scales_linearly_on_a_wide_boolean_disjunction() {
        const WIDTH: usize = 20_000;
        let mut arena = TermArena::new();
        let mut terms = Vec::with_capacity(WIDTH);
        for index in 0..WIDTH {
            let symbol = arena
                .declare(&format!("wide_{index}"), Sort::Bool)
                .expect("fresh Boolean symbol");
            terms.push(arena.var(symbol));
        }
        let mut root = terms[0];
        for &term in &terms[1..] {
            root = arena.or(root, term).expect("Boolean disjunction");
        }

        let mut ctx = ArithAbstractor::default();
        let abstracted = ctx
            .abstract_term(&mut arena, root)
            .expect("wide Boolean abstraction");
        let mut flattened = Vec::new();
        flatten_bool_or(&arena, abstracted, &mut flattened);

        assert_eq!(flattened, terms);
        assert!(!ctx.timed_out);
        assert!(ctx.atoms.is_empty());
    }

    /// A **shared** DAG is expanded once per distinct node, not once per path.
    ///
    /// Every existing scaling test above builds a TREE — a deep chain, a wide
    /// disjunction — and a tree walk is linear on a tree. The shape that killed
    /// the `QF_UFLRA` `cpachecker-induction` family is sharing: each level
    /// mentions the level below it TWICE, so `k` levels are `k` distinct nodes
    /// and `2^k` paths. `k = 40` is 26 nodes of structure and about a trillion
    /// paths; without the memo this test does not finish, which is precisely
    /// why it asserts a COUNT and not a duration. A wall-clock assertion on a
    /// shared box is a coin flip, and a `#[test]` that hangs is a worse gate
    /// than none.
    #[test]
    fn the_abstraction_expands_a_shared_dag_once_per_node() {
        const LEVELS: usize = 40;
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Real).expect("real symbol");
        let xv = arena.var(x);
        let zero = arena.real_const(axeyum_ir::Rational::integer(0));
        // One arithmetic atom at the bottom, so the walk really does reach
        // `order_atom` rather than short-circuiting on Boolean constants.
        let mut level = arena.real_le(xv, zero).expect("atom");
        for _ in 0..LEVELS {
            // `or(level, level)` would be folded by interning into `level`
            // itself, so each level pairs the shared child with a NEGATION of
            // it — two distinct parents of one shared node, which is the DAG
            // shape, without introducing a second atom.
            let negated = arena.not(level).expect("negation");
            level = arena.or(level, negated).expect("disjunction");
        }

        let mut ctx = ArithAbstractor::default();
        let _abstracted = ctx
            .abstract_term(&mut arena, level)
            .expect("shared DAG abstraction");
        assert!(!ctx.timed_out);
        // Distinct nodes are O(LEVELS); the walk visits a small constant number
        // of them per level. The bound is deliberately generous — the finding
        // it has to separate is "linear" from "2^40", not 3x from 4x.
        assert!(
            ctx.abstract_expansions <= 16 * (LEVELS as u64 + 1),
            "the shared DAG was walked as a tree: {} expansions over {LEVELS} levels",
            ctx.abstract_expansions
        );
        assert_eq!(ctx.atoms.len(), 1, "one distinct arithmetic atom");
    }

    #[test]
    fn abstractor_honors_an_expired_deadline() {
        let mut arena = TermArena::new();
        let leaf = arena.bool_const(true);
        let expired = Instant::now()
            .checked_sub(Duration::from_secs(1))
            .expect("representable prior instant");
        let mut ctx = ArithAbstractor {
            deadline: Some(expired),
            ..ArithAbstractor::default()
        };

        let _ = ctx
            .abstract_term(&mut arena, leaf)
            .expect("deadline-aware abstraction");
        assert!(ctx.timed_out);
        assert!(ctx.atoms.is_empty());
    }

    #[test]
    fn abstractor_reuses_reversed_order_atoms() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let y = arena.declare("y", Sort::Int).unwrap();
        let xv = arena.var(x);
        let yv = arena.var(y);
        let x_ge_y = arena.int_ge(xv, yv).unwrap();
        let y_le_x = arena.int_le(yv, xv).unwrap();
        let both = arena.and(x_ge_y, y_le_x).unwrap();

        let mut ctx = ArithAbstractor::default();
        let _ = ctx.abstract_term(&mut arena, both).unwrap();
        assert_eq!(
            ctx.atoms.len(),
            1,
            "x >= y and y <= x must share one canonical arithmetic atom"
        );
    }

    #[test]
    fn abstractor_folds_self_order_atoms_and_equalities() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let xv = arena.var(x);
        let x_lt_x = arena.int_lt(xv, xv).unwrap();
        let x_eq_x = arena.eq(xv, xv).unwrap();

        let mut ctx = ArithAbstractor::default();
        let lt = ctx.abstract_term(&mut arena, x_lt_x).unwrap();
        let eq = ctx.abstract_term(&mut arena, x_eq_x).unwrap();
        assert!(matches!(arena.node(lt), TermNode::BoolConst(false)));
        assert!(matches!(arena.node(eq), TermNode::BoolConst(true)));
        assert!(
            ctx.atoms.is_empty(),
            "trivial self-comparisons/equalities should not allocate arithmetic atoms"
        );
    }

    #[test]
    fn abstractor_reuses_negated_order_atoms() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let y = arena.declare("y", Sort::Int).unwrap();
        let xv = arena.var(x);
        let yv = arena.var(y);
        let x_lt_y = arena.int_lt(xv, yv).unwrap();
        let not_x_lt_y = arena.not(x_lt_y).unwrap();
        let y_le_x = arena.int_le(yv, xv).unwrap();
        let both = arena.and(not_x_lt_y, y_le_x).unwrap();

        let mut ctx = ArithAbstractor::default();
        let _ = ctx.abstract_term(&mut arena, both).unwrap();
        assert_eq!(
            ctx.atoms.len(),
            1,
            "not (x < y) and y <= x must share one canonical arithmetic atom"
        );
    }

    #[test]
    fn abstractor_collapses_order_complements_to_boolean_negations() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let xv = arena.var(x);
        let zero = arena.int_const(0);
        let x_le_zero = arena.int_le(xv, zero).unwrap();
        let not_x_le_zero = arena.not(x_le_zero).unwrap();
        let both = arena.and(x_le_zero, not_x_le_zero).unwrap();

        let mut ctx = ArithAbstractor::default();
        let folded = ctx.abstract_term(&mut arena, both).unwrap();
        assert!(matches!(arena.node(folded), TermNode::BoolConst(false)));
        assert_eq!(
            ctx.atoms.len(),
            1,
            "an order atom and its negation should share one Boolean proposition"
        );
    }

    #[test]
    fn abstractor_folds_generated_boolean_definition_tautologies() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let xv = arena.var(x);
        let zero = arena.int_const(0);
        let nonpositive = arena.int_le(xv, zero).unwrap();
        let nonnegative = arena.int_ge(xv, zero).unwrap();
        let equality_pair = arena.and(nonpositive, nonnegative).unwrap();
        let not_pair = arena.not(equality_pair).unwrap();
        let pair_implies_nonpositive = arena.or(not_pair, nonpositive).unwrap();

        let mut ctx = ArithAbstractor::default();
        let folded = ctx
            .abstract_term(&mut arena, pair_implies_nonpositive)
            .unwrap();
        assert!(matches!(arena.node(folded), TermNode::BoolConst(true)));

        let not_nonpositive = arena.not(nonpositive).unwrap();
        let not_nonnegative = arena.not(nonnegative).unwrap();
        let not_equality_pair = arena.or(not_nonpositive, not_nonnegative).unwrap();
        let reverse_definition = arena.or(not_equality_pair, equality_pair).unwrap();
        let folded = ctx.abstract_term(&mut arena, reverse_definition).unwrap();
        assert!(matches!(arena.node(folded), TermNode::BoolConst(true)));
        assert_eq!(
            ctx.atoms.len(),
            2,
            "the equality-pair tautologies should allocate only the two real bounds"
        );
    }

    #[test]
    fn abstractor_short_circuits_boolean_constants() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let y = arena.declare("y", Sort::Int).unwrap();
        let xv = arena.var(x);
        let yv = arena.var(y);
        let expensive = arena.int_lt(xv, yv).unwrap();
        let false_term = arena.bool_const(false);
        let dead_and = arena.and(false_term, expensive).unwrap();

        let mut ctx = ArithAbstractor::default();
        let folded = ctx.abstract_term(&mut arena, dead_and).unwrap();
        assert!(matches!(arena.node(folded), TermNode::BoolConst(false)));
        assert!(
            ctx.atoms.is_empty(),
            "a dead Boolean branch must not allocate arithmetic atoms"
        );
    }

    #[test]
    fn abstractor_rejects_unsupported_integer_mod_atom() {
        let mut arena = TermArena::new();
        let zero = arena.int_const(0);
        let large = arena.int_const(775);
        let modulo = arena.int_mod(zero, zero).unwrap();
        let atom = arena.int_lt(large, modulo).unwrap();

        let mut ctx = ArithAbstractor::default();
        let err = ctx
            .abstract_term(&mut arena, atom)
            .expect_err("mod-by-zero atom is outside linear arithmetic");
        assert!(
            matches!(err, SolverError::Unsupported(_)),
            "expected unsupported arithmetic atom, got {err:?}"
        );
        assert!(
            ctx.atoms.is_empty(),
            "unsupported arithmetic atoms must not enter the Boolean skeleton"
        );
    }

    #[test]
    fn abstractor_folds_integer_bound_or_tautology_before_atoms() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let xv = arena.var(x);
        let six = arena.int_const(6);
        let eight = arena.int_const(8);
        let at_least_eight = arena.int_ge(xv, eight).unwrap();
        let at_most_six = arena.int_le(xv, six).unwrap();
        let below_eight = arena.not(at_least_eight).unwrap();
        let above_six = arena.not(at_most_six).unwrap();
        let clause = arena.or(below_eight, above_six).unwrap();

        let mut ctx = ArithAbstractor::default();
        let folded = ctx.abstract_term(&mut arena, clause).unwrap();

        assert!(matches!(arena.node(folded), TermNode::BoolConst(true)));
        assert!(
            ctx.atoms.is_empty(),
            "pre-abstraction theory tautologies should not allocate dead atoms"
        );
    }

    #[test]
    fn abstractor_folds_integer_bound_and_contradiction_before_atoms() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let xv = arena.var(x);
        let six = arena.int_const(6);
        let eight = arena.int_const(8);
        let x_ge_eight = arena.int_ge(xv, eight).unwrap();
        let x_le_six = arena.int_le(xv, six).unwrap();
        let both = arena.and(x_ge_eight, x_le_six).unwrap();

        let mut ctx = ArithAbstractor::default();
        let folded = ctx.abstract_term(&mut arena, both).unwrap();

        assert!(matches!(arena.node(folded), TermNode::BoolConst(false)));
        assert!(
            ctx.atoms.is_empty(),
            "pre-abstraction theory contradictions should not allocate dead atoms"
        );
    }

    #[test]
    fn upfront_integer_bound_mutex_lemmas_are_certified() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let xv = arena.var(x);
        let zero = arena.int_const(0);
        let one = arena.int_const(1);
        let x_eq_zero = arena.eq(xv, zero).unwrap();
        let x_eq_one = arena.eq(xv, one).unwrap();
        let both = arena.and(x_eq_zero, x_eq_one).unwrap();

        let run = run_arith_dpll(&mut arena, &[both], &SolverConfig::default()).unwrap();
        assert!(matches!(run.result, CheckResult::Unsat));
        assert!(
            !run.lemmas.is_empty(),
            "distinct integer equalities should produce an upfront bound-conflict lemma"
        );
        let refutation = ArithDpllRefutation {
            skeleton: run.skeleton,
            lemmas: run.lemmas,
            propositional_proof: None,
        };
        assert!(
            refutation.verify(&arena).unwrap(),
            "upfront bound lemmas must be checkable by the normal verifier"
        );
    }

    #[test]
    fn upfront_integer_bound_implication_lemmas_are_certified() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let xv = arena.var(x);
        let zero = arena.int_const(0);
        let one = arena.int_const(1);
        let x_le_zero = arena.int_le(xv, zero).unwrap();
        let x_le_one = arena.int_le(xv, one).unwrap();
        let either = arena.or(x_le_zero, x_le_one).unwrap();

        let mut ctx = ArithAbstractor::default();
        let _ = ctx.abstract_term(&mut arena, either).unwrap();
        let x_le_zero_idx = ctx
            .atoms
            .iter()
            .position(|atom| atom.term == x_le_zero)
            .unwrap();
        let x_le_one_idx = ctx
            .atoms
            .iter()
            .position(|atom| atom.term == x_le_one)
            .unwrap();

        let lemmas = initial_int_bound_implication_lemmas(&mut arena, &ctx).unwrap();
        let expected_core = lemmas
            .iter()
            .map(|(_, lemma)| lemma)
            .find(|lemma| {
                lemma.iter().any(|lit| {
                    lit.prop == ctx.atoms[x_le_zero_idx].prop
                        && lit.truth
                        && lit.literal == x_le_zero
                }) && lemma.iter().any(|lit| {
                    lit.prop == ctx.atoms[x_le_one_idx].prop
                        && !lit.truth
                        && matches!(
                            arena.node(lit.literal),
                            TermNode::App { op: Op::BoolNot, args }
                                if args[0] == x_le_one
                        )
                })
            })
            .expect("x <= 0 should imply x <= 1");

        let core_lits = expected_core
            .iter()
            .map(|literal| literal.literal)
            .collect::<Vec<_>>();
        assert!(matches!(
            check_with_lia_simplex(&arena, &core_lits).unwrap(),
            CheckResult::Unsat
        ));
    }

    #[test]
    fn upfront_integer_bound_complement_implication_lemmas_are_certified() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let xv = arena.var(x);
        let zero = arena.int_const(0);
        let one = arena.int_const(1);
        let x_le_zero = arena.int_le(xv, zero).unwrap();
        let x_le_one = arena.int_le(xv, one).unwrap();
        let either = arena.or(x_le_zero, x_le_one).unwrap();

        let mut ctx = ArithAbstractor::default();
        let _ = ctx.abstract_term(&mut arena, either).unwrap();
        let x_le_zero_idx = ctx
            .atoms
            .iter()
            .position(|atom| atom.term == x_le_zero)
            .unwrap();
        let x_le_one_idx = ctx
            .atoms
            .iter()
            .position(|atom| atom.term == x_le_one)
            .unwrap();

        let lemmas = initial_int_bound_implication_lemmas(&mut arena, &ctx).unwrap();
        let expected_core = lemmas
            .iter()
            .map(|(_, lemma)| lemma)
            .find(|lemma| {
                lemma.iter().any(|lit| {
                    lit.prop == ctx.atoms[x_le_one_idx].prop
                        && !lit.truth
                        && matches!(
                            arena.node(lit.literal),
                            TermNode::App { op: Op::BoolNot, args }
                                if args[0] == x_le_one
                        )
                }) && lemma.iter().any(|lit| {
                    lit.prop == ctx.atoms[x_le_zero_idx].prop
                        && lit.truth
                        && lit.literal == x_le_zero
                })
            })
            .expect("not (x <= 1) should imply not (x <= 0)");

        let core_lits = expected_core
            .iter()
            .map(|literal| literal.literal)
            .collect::<Vec<_>>();
        assert!(matches!(
            check_with_lia_simplex(&arena, &core_lits).unwrap(),
            CheckResult::Unsat
        ));
    }

    #[test]
    fn justified_support_ignores_dead_or_branch_conflict() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let y = arena.declare("y", Sort::Int).unwrap();
        let xv = arena.var(x);
        let yv = arena.var(y);
        let zero = arena.int_const(0);
        let one = arena.int_const(1);
        let two = arena.int_const(2);
        let x_le_zero = arena.int_le(xv, zero).unwrap();
        let x_ge_two = arena.int_ge(xv, two).unwrap();
        let y_ge_zero = arena.int_ge(yv, zero).unwrap();
        let x_plus_y = arena.int_add(xv, yv).unwrap();
        let x_plus_y_le_one = arena.int_le(x_plus_y, one).unwrap();
        let dead_tail = arena.and(y_ge_zero, x_plus_y_le_one).unwrap();
        let dead_conflict = arena.and(x_ge_two, dead_tail).unwrap();
        let assertion = arena.or(x_le_zero, dead_conflict).unwrap();

        let mut ctx = ArithAbstractor::default();
        let skeleton = vec![ctx.abstract_term(&mut arena, assertion).unwrap()];
        let mut propositional = Model::new();
        for atom in &ctx.atoms {
            propositional.set(atom.prop, Value::Bool(true));
        }

        let support = justified_theory_indices(&arena, &ctx, &skeleton, &propositional).unwrap();
        let x_le_zero_idx = ctx
            .atoms
            .iter()
            .position(|atom| atom.term == x_le_zero)
            .unwrap();
        assert_eq!(support, vec![x_le_zero_idx]);

        let lits = ctx.atoms.iter().map(|atom| atom.term).collect::<Vec<_>>();
        let all = (0..ctx.atoms.len()).collect::<Vec<_>>();
        assert!(
            !theory_conflicts_for_indices(
                &arena,
                &ctx,
                &lits,
                &all,
                TheoryProbe::int(true, None),
                &mut MinimizationBudget::default(),
            )
            .unwrap()
            .is_empty(),
            "the full arbitrary SAT assignment is theory-inconsistent"
        );
        assert!(
            theory_conflicts_for_indices(
                &arena,
                &ctx,
                &lits,
                &support,
                TheoryProbe::int(true, None),
                &mut MinimizationBudget::default(),
            )
            .unwrap()
            .is_empty(),
            "the Boolean justification branch is theory-consistent"
        );
        assert!(matches!(
            try_finish_sat(
                &mut arena,
                &[assertion],
                &ctx,
                &propositional,
                &lits,
                &support,
                None,
            ),
            SatFinishAttempt::Result(CheckResult::Sat(_))
        ));
    }

    /// Regression (#59): when the arithmetic model cannot *evaluate* a replayed
    /// assertion — here an opaque UF application `(g x)` the LIA abstraction treats as
    /// an opaque atom but the reconstructed model does not bind — `try_finish_sat`
    /// must degrade to a first-class `Unknown`, NOT return a hard `SolverError`.
    /// `unknown` is a first-class result; a model-replay eval failure is "no checkable
    /// model", never an error (and never an unchecked `sat`). (The live solve entry
    /// guards this via `has_opaque_int_apps` → `Unknown` before `finish_sat`; this test
    /// exercises the inner replay path directly, which must be equally graceful.)
    #[test]
    fn opaque_uf_model_replay_is_unknown_not_error() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let xv = arena.var(x);
        let g = arena
            .declare_fun("g", &[Sort::Int], Sort::Int)
            .expect("declare opaque int UF");
        let gx = arena.apply(g, &[xv]).expect("apply g");
        let zero = arena.int_const(0);
        // `(g x) >= 0`: LIA-consistent in the abstraction (the opaque `(g x)` term is
        // unconstrained), but the reconstructed arithmetic model binds no value for the
        // uninterpreted `g`, so replaying the assertion fails to evaluate.
        let assertion = arena.int_ge(gx, zero).unwrap();

        let mut ctx = ArithAbstractor::default();
        // Populate `ctx.atoms` via the abstraction (its side effect is what we need).
        let _atom = ctx.abstract_term(&mut arena, assertion).unwrap();
        let mut propositional = Model::new();
        for atom in &ctx.atoms {
            propositional.set(atom.prop, Value::Bool(true));
        }
        let lits = ctx.atoms.iter().map(|atom| atom.term).collect::<Vec<_>>();
        let all = (0..ctx.atoms.len()).collect::<Vec<_>>();

        // `try_finish_sat` is infallible now: a replay/re-decode failure is a
        // `Some(Unknown)`, never a hard error.
        let outcome = try_finish_sat(
            &mut arena,
            &[assertion],
            &ctx,
            &propositional,
            &lits,
            &all,
            None,
        );
        assert!(
            matches!(outcome, SatFinishAttempt::Result(CheckResult::Unknown(_))),
            "an unevaluable opaque-UF replay degrades to Unknown, got {outcome:?}"
        );
        // And the wrapping `finish_sat` propagates the same `Unknown` (not an `Err`).
        let finished = finish_sat(&mut arena, &[assertion], &ctx, &propositional, &lits, None)
            .expect("finish_sat must surface Unknown, not a backend error");
        assert!(matches!(finished, CheckResult::Unknown(_)));
    }

    #[test]
    fn false_full_replay_candidate_is_unknown_not_backend_error() {
        let mut arena = TermArena::new();
        let assertion = arena.bool_const(false);
        let ctx = ArithAbstractor::default();
        let propositional = Model::new();

        let SatFinishAttempt::ReplayRejected(replay_rejection) = try_finish_sat(
            &mut arena,
            &[assertion],
            &ctx,
            &propositional,
            &[],
            &[],
            None,
        ) else {
            panic!("the deliberately false candidate must miss full replay");
        };
        assert_eq!(
            replay_rejection,
            ReplayRejection {
                assertion_ordinal: 0,
                assertion,
                outcome: "evaluated false".to_owned(),
                bound_symbols: 0,
                unbound_symbols: 0,
                selected_literal_rejection: None,
            }
        );
        let result = finish_sat(&mut arena, &[assertion], &ctx, &propositional, &[], None)
            .expect("a failed SAT replay is a first-class Unknown, never a backend error");
        let CheckResult::Unknown(reason) = result else {
            panic!("expected replay rejection to remain Unknown");
        };
        assert_eq!(reason.kind, UnknownKind::Incomplete);
        assert_eq!(
            reason.detail,
            format!(
                "arith DPLL candidate failed full model replay at assertion ordinal 0 \
                 (term #{}): evaluated false; original-symbol bindings=0/0 (unbound=0); \
                 all selected arithmetic literals replayed true",
                assertion.index(),
            )
        );
    }

    #[allow(clippy::unnecessary_wraps)] // matches the fallible reconstruction-oracle contract
    fn declining_reconstruction_oracle(
        _arena: &TermArena,
        _lits: &[TermId],
        _deadline: Option<Instant>,
    ) -> Result<CheckResult, SolverError> {
        Ok(CheckResult::Unknown(UnknownReason {
            kind: UnknownKind::Timeout,
            detail: "bounded reconstruction expired".to_owned(),
        }))
    }

    #[allow(clippy::unnecessary_wraps)] // matches the fallible reconstruction-oracle contract
    fn inconsistent_reconstruction_oracle(
        _arena: &TermArena,
        _lits: &[TermId],
        _deadline: Option<Instant>,
    ) -> Result<CheckResult, SolverError> {
        Ok(CheckResult::Unsat)
    }

    #[test]
    fn theory_model_preserves_decline_and_inconsistency_instead_of_defaulting() {
        let mut arena = TermArena::new();
        let literal = arena.bool_const(true);

        let declined = theory_model(&arena, &[literal], declining_reconstruction_oracle, None)
            .expect("the synthetic oracle returns a typed decline");
        let TheoryModelOutcome::Declined(reason) = declined else {
            panic!("a reconstruction decline must not become an empty model");
        };
        assert_eq!(reason.kind, UnknownKind::Timeout);
        assert_eq!(reason.detail, "bounded reconstruction expired");

        assert!(matches!(
            theory_model(&arena, &[literal], inconsistent_reconstruction_oracle, None,)
                .expect("the synthetic oracle returns an inconsistent outcome"),
            TheoryModelOutcome::Inconsistent
        ));
    }

    #[test]
    fn lia_budget_unknown_reports_support_stats() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let xv = arena.var(x);
        let zero = arena.int_const(0);
        let ge = arena.int_ge(xv, zero).unwrap();
        let config = SolverConfig::default().with_timeout(Duration::ZERO);

        let run = run_arith_dpll(&mut arena, &[ge], &config).unwrap();
        let CheckResult::Unknown(reason) = run.result else {
            panic!("expected a timeout unknown");
        };
        assert!(reason.detail.contains("support_attempts=0"));
        assert!(reason.detail.contains("full_fallbacks=0"));
    }

    #[test]
    fn arith_core_stats_report_source_counts() {
        let mut stats = ArithCoreStats::default();
        stats.record(ArithCoreSource::Bound, 2);
        stats.record(ArithCoreSource::LpRelaxation, 5);
        stats.record(ArithCoreSource::Large, 20);

        let summary = stats.summary();
        assert!(summary.contains("core_len_last=20"));
        assert!(summary.contains("core_len_min=2"));
        assert!(summary.contains("core_len_max=20"));
        assert!(summary.contains("core_src_bound=1"));
        assert!(summary.contains("core_src_diff=0"));
        assert!(summary.contains("core_src_affine=0"));
        assert!(summary.contains("core_src_lp=1"));
        assert!(summary.contains("core_src_minimized=0"));
        assert!(summary.contains("core_src_large=1"));
    }

    #[test]
    fn incremental_arithmetic_clock_expiry_reports_timeout() {
        let mut arena = TermArena::new();
        let assertion = arena.bool_const(true);
        let mut solver = IncrementalArithDpll::new(&mut arena, &[assertion]).unwrap();
        let config = SolverConfig {
            timeout: Some(Duration::ZERO),
            ..SolverConfig::default()
        };
        let result = solver.solve(&mut arena, &[assertion], &config).unwrap();
        let CheckResult::Unknown(reason) = result else {
            panic!("the expired deadline must stop the SAT loop, got {result:?}");
        };
        assert_eq!(reason.kind, UnknownKind::Timeout);
        assert!(reason.detail.contains("after 0 rounds"));
        assert_eq!(solver.total_rounds, 0);
    }

    #[test]
    fn wide_theory_core_budget_declines_before_another_sat_round() {
        let mut arena = TermArena::new();
        let assertion = arena.bool_const(true);
        let mut solver = IncrementalArithDpll::new(&mut arena, &[assertion]).unwrap();
        solver
            .core_stats
            .record(ArithCoreSource::Large, MAX_DYNAMIC_LARGE_CORE_LITERALS);

        let result = solver
            .solve(&mut arena, &[assertion], &SolverConfig::default())
            .unwrap();
        let CheckResult::Unknown(reason) = result else {
            panic!("wide-core exhaustion must decline, got {result:?}");
        };
        assert_eq!(reason.kind, UnknownKind::ResourceLimit);
        assert!(
            reason
                .detail
                .contains("declining before the next SAT round")
        );
        assert!(reason.detail.contains("core_large_literals=8192"));
        assert_eq!(solver.total_rounds, 0, "the SAT loop must not start");
    }

    #[test]
    fn joint_large_skeleton_budget_declines_before_the_first_sat_round() {
        let mut arena = TermArena::new();
        let assertion = arena.bool_const(true);
        let mut solver = IncrementalArithDpll::new(&mut arena, &[assertion]).unwrap();
        let proposition = arena.declare("large_atom_prop", Sort::Bool).unwrap();
        let real = arena.declare("large_atom_real", Sort::Real).unwrap();
        let value = arena.var(real);
        let zero = arena.real_const(axeyum_ir::Rational::integer(0));
        let atom = arena.real_le(value, zero).unwrap();
        for _ in 0..=MAX_MODERATE_PRE_SAT_ARITH_ATOMS {
            solver.ctx.atoms.push(ArithAtom {
                prop: proposition,
                term: atom,
                theory: Theory::Real,
            });
        }
        solver.prop_solver.next_var = MAX_PRE_SAT_CNF_VARS + 1;
        assert!(solver.ctx.atoms.len() > MAX_MODERATE_PRE_SAT_ARITH_ATOMS);
        assert!(solver.prop_solver.next_var > MAX_PRE_SAT_CNF_VARS);

        let result = solver
            .solve(&mut arena, &[assertion], &SolverConfig::default())
            .unwrap();
        let CheckResult::Unknown(reason) = result else {
            panic!("large joint skeleton must decline, got {result:?}");
        };
        assert_eq!(reason.kind, UnknownKind::ResourceLimit);
        assert!(reason.detail.contains("before the first SAT round"));
        assert_eq!(solver.total_rounds, 0, "the SAT loop must not start");
    }

    /// ADR-2035's two flags must **fail closed**. A lever that failed open
    /// would run the rescue in BOTH arms and report a confident zero; a probe
    /// that failed open would put a line on stderr in the shipped build.
    ///
    /// The OFF cases are asserted first and by name, and the ON case is a
    /// single exact spelling — `parse_pre_sat_flag` is the whole decision, so
    /// deleting its `Some("1")` arm or widening it to any truthy string must
    /// break exactly this test.
    #[test]
    fn the_presat_rescue_flags_are_off_unless_spelled_exactly() {
        // OFF: unset, and every spelling the flag does not understand.
        assert!(!parse_pre_sat_flag(None), "unset");
        for raw in [
            "", " ", "0", "01", "1 1", "true", "TRUE", "yes", "on", "2", "-1", "1x", "x1", "one",
        ] {
            assert!(!parse_pre_sat_flag(Some(raw)), "must be OFF: {raw:?}");
        }
        // ON: an exact `1`, with surrounding whitespace tolerated.
        for raw in ["1", " 1", "1 ", "  1  "] {
            assert!(parse_pre_sat_flag(Some(raw)), "must be ON: {raw:?}");
        }
    }

    /// A query on which the rescue, if it ran, would DECIDE — so that a test
    /// asserting the rescue does **not** run can actually fail.
    ///
    /// # This is the second version of this fixture, and the first could not fail
    ///
    /// The first used `x <= 0`, which `oversized_admission_probe` refuses at its
    /// own `is_difference_logic_shape` gate before reaching the online route.
    /// So it returned `None` in BOTH arms, for a reason that has nothing to do
    /// with the lever: inverting the lever's polarity to "always rescue" killed
    /// **0 of 1757** tests. The fixture has to be outside the difference-logic
    /// fragment for the rescue's `None` to mean what the test says it means.
    fn non_dl_decidable_query(arena: &mut TermArena) -> TermId {
        // `2x + 3y <= 5 /\ 2x + 3y >= 6` -- affine coefficients put it outside
        // the difference-logic fragment, and it is refutable, so a rescue that
        // ran would return `Unsat` rather than declining.
        let x = arena.declare("rescue_x", Sort::Int).unwrap();
        let y = arena.declare("rescue_y", Sort::Int).unwrap();
        let two = arena.int_const(2);
        let three = arena.int_const(3);
        let xv = arena.var(x);
        let yv = arena.var(y);
        let tx = arena.int_mul(two, xv).unwrap();
        let ty = arena.int_mul(three, yv).unwrap();
        let sum = arena.int_add(tx, ty).unwrap();
        let five = arena.int_const(5);
        let six = arena.int_const(6);
        let le = arena.int_le(sum, five).unwrap();
        let ge = arena.int_le(six, sum).unwrap();
        arena.and(le, ge).unwrap()
    }

    /// The fixture above is **non-vacuous**: with the boundary rescue actually
    /// invoked, `oversized_admission_probe` decides it. Without this control the
    /// polarity test below would pass on a query the rescue declines anyway,
    /// which is exactly how its first version failed.
    #[test]
    fn the_presat_rescue_fixture_is_one_the_rescue_would_decide() {
        let mut arena = TermArena::new();
        let assertion = non_dl_decidable_query(&mut arena);
        let decided =
            oversized_admission_probe(&mut arena, &[assertion], &SolverConfig::default(), None)
                .unwrap();
        assert!(
            matches!(decided, Some(CheckResult::Unsat)),
            "fixture must be one the rescue DECIDES, or the polarity test cannot \
             fail; got {decided:?}"
        );
    }

    #[test]
    fn exhausted_arithmetic_admission_starts_no_search() {
        let mut arena = TermArena::new();
        let assertion = non_dl_decidable_query(&mut arena);
        let mut config = SolverConfig {
            timeout: Some(Duration::ZERO),
            ..SolverConfig::default()
        };
        let result = check_with_arith_dpll(&mut arena, &[assertion], &config).unwrap();
        let CheckResult::Unknown(reason) = result else {
            panic!("admission should exhaust the deadline: {result:?}");
        };
        assert_eq!(reason.kind, UnknownKind::Timeout);
        assert!(reason.detail.contains("admission"));
        config.timeout = None;
        assert!(matches!(
            check_with_arith_dpll(&mut arena, &[assertion], &config).unwrap(),
            CheckResult::Unsat
        ));
    }

    /// The rescue is offered ONCE per process. Without this bound the lever
    /// would run a 10 s probe at every boundary consultation — 60 to 1,605 of
    /// them on a single file by [ADR-2030]'s count — and the A/B would read the
    /// resulting harness timeouts as losses caused by the lever's idea rather
    /// than by its plumbing.
    ///
    /// This test is the ONLY consumer of the process-global counter in the
    /// shipped build (the lever is off, so `pre_sat_boundary_rescue` never
    /// reaches the claim), which is what makes a global safe to assert on here.
    #[test]
    fn the_presat_rescue_is_offered_once_per_process() {
        with_fresh_pre_sat_rescue_budget(|| {
            assert!(
                claim_pre_sat_rescue_attempt(),
                "the first attempt is granted"
            );
            for attempt in 2..=5 {
                assert!(
                    !claim_pre_sat_rescue_attempt(),
                    "attempt {attempt} must be refused: the bound is one per process"
                );
            }
        });
    }

    /// The shipped default is the REFUSAL, not the rescue. This pins the
    /// polarity at the site rather than at the parser: with neither flag set,
    /// `pre_sat_boundary_rescue` must return `None` so the caller's decline
    /// stands byte for byte — on a query the control above proves the rescue
    /// would otherwise have decided.
    #[test]
    fn the_presat_boundary_rescue_is_off_in_the_shipped_build() {
        let rescued = with_fresh_pre_sat_rescue_budget(|| {
            let mut arena = TermArena::new();
            let assertion = non_dl_decidable_query(&mut arena);
            pre_sat_boundary_rescue(
                &mut arena,
                &[assertion],
                &SolverConfig::default(),
                None,
                "test",
                99_999,
                99_999,
            )
            .unwrap()
        });
        assert!(
            rescued.is_none(),
            "the shipped build must keep the boundary refusal, got {rescued:?}"
        );
    }

    /// ADR-2020's A/B lever must **fail closed**: every spelling it does not
    /// understand returns the shipped envelope, because a lever that failed
    /// open would measure the shipped arm against itself and report a
    /// confident zero. The OFF case is asserted first and by name.
    #[test]
    fn the_presat_envelope_lever_is_off_unless_spelled_exactly() {
        let shipped = (
            MAX_MODERATE_PRE_SAT_ARITH_ATOMS,
            MAX_MODERATE_PRE_SAT_CNF_VARS,
        );
        // OFF: unset, and every malformed spelling.
        assert_eq!(parse_moderate_pre_sat_envelope(None), shipped, "unset");
        for raw in [
            "",
            "  ",
            "40960",
            "40960;65536",
            "abc,65536",
            "40960,abc",
            ",",
            "40960,",
            ",65536",
            "0,65536",
            "40960,0",
            "0,0",
            "-1,-1",
        ] {
            assert_eq!(
                parse_moderate_pre_sat_envelope(Some(raw)),
                shipped,
                "malformed spelling {raw:?} must leave the shipped envelope in force",
            );
        }
        // ON: the one spelling it does understand, including surrounding space.
        assert_eq!(
            parse_moderate_pre_sat_envelope(Some("40960,65536")),
            (40_960, 65_536),
        );
        assert_eq!(
            parse_moderate_pre_sat_envelope(Some("  40960 , 65536  ")),
            (40_960, 65_536),
        );
        // And the ON value must actually be capable of ADMITTING a point the
        // shipped envelope refuses -- otherwise the lever has no polarity.
        let (atoms, cnf_vars) = (14_686, 24_076); // ADR-2015's censused decline
        assert!(
            atoms > MAX_MODERATE_PRE_SAT_ARITH_ATOMS && cnf_vars > MAX_MODERATE_PRE_SAT_CNF_VARS,
            "the exemplar must be outside the shipped envelope or this test is vacuous",
        );
        let (on_atoms, on_cnf_vars) = parse_moderate_pre_sat_envelope(Some("40960,65536"));
        assert!(
            atoms <= on_atoms && cnf_vars <= on_cnf_vars,
            "the ON arm must admit the exemplar the OFF arm refuses",
        );
    }

    #[test]
    fn moderate_pre_sat_skeleton_envelope_is_conjunctive_and_bounded() {
        assert!(!exceeds_pre_sat_skeleton_boundary(
            MAX_PRE_SAT_ARITH_ATOMS,
            usize::MAX,
        ));
        assert!(!exceeds_pre_sat_skeleton_boundary(
            usize::MAX,
            MAX_PRE_SAT_CNF_VARS,
        ));
        assert!(!exceeds_pre_sat_skeleton_boundary(
            MAX_MODERATE_PRE_SAT_ARITH_ATOMS,
            MAX_MODERATE_PRE_SAT_CNF_VARS,
        ));
        assert!(exceeds_pre_sat_skeleton_boundary(
            MAX_MODERATE_PRE_SAT_ARITH_ATOMS + 1,
            MAX_PRE_SAT_CNF_VARS + 1,
        ));
        assert!(exceeds_pre_sat_skeleton_boundary(
            MAX_PRE_SAT_ARITH_ATOMS + 1,
            MAX_MODERATE_PRE_SAT_CNF_VARS + 1,
        ));
        // The `QF_LRA` monotonicity control `windowreal-no_t_deadlock-17.smt2`.
        assert!(!exceeds_pre_sat_skeleton_boundary(1_217, 6_526));
        // Still refused: 31,944 CNF variables is 1.9x the measured envelope in
        // a dimension nobody has measured above. This is the assertion that
        // makes the envelope a bound rather than a formality.
        assert!(exceeds_pre_sat_skeleton_boundary(1_084, 31_944));

        // ADMITTED SINCE 2026-09-08, and these two assertions were INVERTED by
        // the re-derivation above. They are the historical `BatSat`
        // allocation-abort controls -- `pursuit-safety-16.smt2` (1,447 / 4,733)
        // and the 1,411-atom case -- and their failure mode was BatSat's
        // allocator, which ADR-1703 took off this path. Measured against the
        // native core at 2.0x to 6.8x these atom counts, peak RSS is 37-71 MiB;
        // no envelope can admit that measured-safe region and still exclude
        // these strictly smaller skeletons, so inverting them is the consistent
        // conclusion rather than a convenience.
        assert!(!exceeds_pre_sat_skeleton_boundary(1_447, 4_733));
        assert!(!exceeds_pre_sat_skeleton_boundary(1_411, 6_774));

        // The four measured-safe points the 2026-09-08 re-derivation rests on.
        // Written as the counts actually observed, so this test fails if the
        // envelope is ever narrowed back under them without re-measuring.
        for (atoms, cnf_vars) in [
            (9_846, 12_155),
            (3_992, 9_205),
            (3_076, 6_365),
            (2_850, 6_533),
        ] {
            assert!(
                !exceeds_pre_sat_skeleton_boundary(atoms, cnf_vars),
                "measured safe at {atoms} atoms / {cnf_vars} CNF vars \
                 (peak RSS 35-72 MiB against an 8 GiB ceiling), so it must be admitted"
            );
        }
    }

    /// Crossing the rectangle must be ATTRIBUTABLE, not merely fatal.
    ///
    /// The decline already carried an `UnknownReason` naming the boundary, but
    /// only on the path that RETURNS it — a query that crosses here and is then
    /// rescued by `oversized_admission_probe` left no record at all, so "how
    /// many files did this bound cost us?" could not be answered from a run's
    /// own output. This drives the REAL decision function, not `note_crossed`
    /// directly, so it fails if the wiring is removed rather than only if the
    /// mechanism breaks.
    #[test]
    fn crossing_the_pre_sat_rectangle_is_recorded_with_its_numbers() {
        // A pair that genuinely crosses the 2026-09-08 envelope: 31,944 CNF
        // variables is 1.9x it. The pre-2026-09-08 draft of this test used
        // (1_447, 4_733) -- the historical BatSat control -- which the
        // re-derivation admits, so it asserted a crossing that no longer
        // happens and died the moment the envelope moved. That is the test
        // working, and the replacement is a pair the boundary test above
        // independently asserts still declines.
        let atoms = 1_084;
        let cnf_vars = 31_944;

        // The opt-in half FIRST, on this test's own fresh thread: the recorder
        // is a thread-local, so an empty start is a real precondition and not
        // an assumption. Ordering matters -- checking it AFTER a guard would
        // pass vacuously, because a guard clears on `enable` rather than on
        // drop and the set it captured is still readable afterwards.
        assert!(
            crate::config_registry::crossings().is_empty(),
            "this thread must start with nothing recorded"
        );
        assert!(exceeds_pre_sat_skeleton_boundary(atoms, cnf_vars));
        assert!(
            crate::config_registry::crossings().is_empty(),
            "recording must be opt-in: a crossing outside a guard recorded anyway"
        );

        let crossed = {
            let _g = crate::config_registry::ConfigTraceGuard::enable();
            assert!(exceeds_pre_sat_skeleton_boundary(atoms, cnf_vars));
            crate::config_registry::crossings()
        };
        assert_eq!(
            crossed,
            vec![
                (
                    "crates/axeyum-solver/src/dpll_lia.rs::MAX_PRE_SAT_ARITH_ATOMS",
                    atoms as u64,
                    MAX_PRE_SAT_ARITH_ATOMS as u64,
                ),
                (
                    "crates/axeyum-solver/src/dpll_lia.rs::MAX_PRE_SAT_CNF_VARS",
                    cnf_vars as u64,
                    MAX_PRE_SAT_CNF_VARS as u64,
                ),
            ],
            "the crossing must name both dimensions with the observed counts"
        );
        // A query INSIDE the envelope must record nothing, and it needs its OWN
        // guard to say so. Read inside the guard above, this assertion was
        // VACUOUS: `note_crossed` keeps only the first crossing of a key, so
        // once both keys are recorded the set cannot grow whatever an admitted
        // query does, and `admitted == crossed` held no matter what.
        let admitted = {
            let _g = crate::config_registry::ConfigTraceGuard::enable();
            let _ = exceeds_pre_sat_skeleton_boundary(8, 8);
            crate::config_registry::crossings()
        };
        assert!(
            admitted.is_empty(),
            "an admitted skeleton must record no crossing; got {admitted:?}"
        );
    }

    /// `edges.len()` edges from the fixed source to `edges.len()` distinct
    /// variables, all of weight zero — an acyclic system, so no cycle route can
    /// return a core and every refusal below is a SIZE refusal.
    fn acyclic_difference_edges(count: usize) -> Vec<DifferenceEdge> {
        let mut arena = TermArena::new();
        (0..count)
            .map(|i| DifferenceEdge {
                from: DiffVar::Zero,
                to: DiffVar::Sym(arena.declare(&format!("v{i}"), Sort::Int).expect("declare")),
                weight: 0,
                atom_idx: i,
            })
            .collect()
    }

    /// The two core-extraction size refusals must be attributable.
    ///
    /// Both leave through the same bare `None` as "there is no negative cycle",
    /// so before this the search simply continued without a core and no trace
    /// could say a bound had decided that. Driven through the real
    /// `negative_cycle_core`, not `note_crossed`, so removing the wiring kills
    /// it rather than only breaking the mechanism.
    #[test]
    fn crossing_a_difference_core_bound_is_recorded_with_its_numbers() {
        let over_two_edge = acyclic_difference_edges(MAX_TWO_EDGE_DIFF_EDGES + 1);
        let over_bellman_ford = acyclic_difference_edges(MAX_BELLMAN_FORD_DIFF_EDGES + 1);
        assert!(
            over_bellman_ford.len() <= MAX_TWO_EDGE_DIFF_EDGES,
            "the second fixture must pass the first gate, or it measures the first gate twice"
        );

        // Opt-in first, on this test's own thread: an empty start is a real
        // precondition, and checking it after a guard would pass vacuously.
        assert!(
            crate::config_registry::crossings().is_empty(),
            "this thread must start with nothing recorded"
        );
        assert!(negative_cycle_core(&over_two_edge).is_none());
        assert!(
            crate::config_registry::crossings().is_empty(),
            "recording must be opt-in: a crossing outside a guard recorded anyway"
        );

        let two_edge = {
            let _g = crate::config_registry::ConfigTraceGuard::enable();
            assert!(negative_cycle_core(&over_two_edge).is_none());
            crate::config_registry::crossings()
        };
        assert_eq!(
            two_edge,
            vec![(
                "crates/axeyum-solver/src/dpll_lia.rs::MAX_TWO_EDGE_DIFF_EDGES",
                (MAX_TWO_EDGE_DIFF_EDGES + 1) as u64,
                MAX_TWO_EDGE_DIFF_EDGES as u64,
            )],
            "the first size refusal must name itself with the observed edge count"
        );

        let bellman_ford = {
            let _g = crate::config_registry::ConfigTraceGuard::enable();
            assert!(negative_cycle_core(&over_bellman_ford).is_none());
            crate::config_registry::crossings()
        };
        assert_eq!(
            bellman_ford,
            vec![(
                "crates/axeyum-solver/src/dpll_lia.rs::MAX_BELLMAN_FORD_DIFF_EDGES",
                (MAX_BELLMAN_FORD_DIFF_EDGES + 1) as u64,
                MAX_BELLMAN_FORD_DIFF_EDGES as u64,
            )],
            "the second size refusal must name itself, and not the first"
        );
        // The admitted case gets its OWN guard, asserted EMPTY. Checked inside
        // the guard above it would be vacuous: `note_crossed` keeps only the
        // first crossing per key, so a wrongly recorded second call cannot grow
        // a set that already holds that key.
        let admitted = {
            let _g = crate::config_registry::ConfigTraceGuard::enable();
            let _ = negative_cycle_core(&acyclic_difference_edges(4));
            crate::config_registry::crossings()
        };
        assert!(
            admitted.is_empty(),
            "an edge set inside both bounds must record no crossing; got {admitted:?}"
        );
    }

    /// Declining the initial bound-implication pass must be attributable.
    ///
    /// The skip returns the same empty vector as "there were no implications to
    /// find", so the two are indistinguishable without a record.
    #[test]
    fn declining_initial_bound_implications_is_recorded() {
        let mut arena = TermArena::new();
        let mut assertions = Vec::new();
        for i in 0..=MAX_INITIAL_BOUND_IMPLICATION_ATOMS {
            let v = arena.int_var(&format!("b{i}")).expect("int var");
            let k = arena.int_const(i as i128);
            assertions.push(arena.int_le(v, k).expect("bound atom"));
        }
        let mut ctx = ArithAbstractor::default();
        for a in &assertions {
            ctx.abstract_term(&mut arena, *a).expect("abstract");
        }
        assert!(
            ctx.atoms.len() > MAX_INITIAL_BOUND_IMPLICATION_ATOMS,
            "the fixture must actually cross the bound; it has {} atoms",
            ctx.atoms.len()
        );

        let observed = ctx.atoms.len() as u64;
        let crossed = {
            let _g = crate::config_registry::ConfigTraceGuard::enable();
            let lemmas = initial_int_bound_implication_lemmas(&mut arena, &ctx)
                .expect("the decline is not an error");
            assert!(lemmas.is_empty(), "the pass must be skipped, not run");
            crate::config_registry::crossings()
        };
        assert_eq!(
            crossed,
            vec![(
                "crates/axeyum-solver/src/dpll_lia.rs::MAX_INITIAL_BOUND_IMPLICATION_ATOMS",
                observed,
                MAX_INITIAL_BOUND_IMPLICATION_ATOMS as u64,
            )],
            "the forgone pass must name the bound and the observed atom count"
        );
    }

    #[test]
    fn bool_skeleton_simplifies_duplicate_and_complementary_literals() {
        let mut arena = TermArena::new();
        let p = arena.bool_var("p").unwrap();
        let not_p = arena.not(p).unwrap();
        let tautology = arena.or(p, not_p).unwrap();
        let duplicate = arena.or(p, p).unwrap();
        let contradiction = arena.and(p, not_p).unwrap();

        let mut taut_solver = BoolSkeletonSolver::new();
        taut_solver.assert(&arena, tautology).unwrap();
        assert_eq!(taut_solver.sat.clause_count(), 0);

        let mut duplicate_solver = BoolSkeletonSolver::new();
        duplicate_solver.assert(&arena, duplicate).unwrap();
        assert_eq!(
            duplicate_solver.sat.clause_count(),
            1,
            "duplicate literal disjunction should assert only the single unit"
        );
        assert_eq!(duplicate_solver.sat.variable_count(), 1);

        let mut contradiction_solver = BoolSkeletonSolver::new();
        contradiction_solver.assert(&arena, contradiction).unwrap();
        assert_eq!(contradiction_solver.sat.clause_count(), 1);
        assert!(matches!(
            contradiction_solver
                .solve(&SolverConfig::default())
                .unwrap(),
            CheckResult::Unsat
        ));
    }

    #[test]
    fn bool_skeleton_encoder_survives_a_deep_boolean_spine() {
        const DEPTH: usize = 100_000;
        let mut arena = TermArena::new();
        let leaf = arena.bool_var("deep_skeleton_leaf").unwrap();
        let mut root = leaf;
        for _ in 0..DEPTH {
            root = arena.not(root).expect("Boolean negation");
        }

        let mut solver = BoolSkeletonSolver::new();
        let encoded = solver.encode(&arena, root).expect("deep skeleton encoding");

        assert_eq!(solver.term_lit.len(), DEPTH + 1);
        assert!(encoded == solver.term_lit[&leaf]);
        assert_eq!(solver.sat.variable_count(), 1);
        assert_eq!(solver.sat.clause_count(), 0);
    }

    #[test]
    fn reusable_arith_lemmas_capture_dynamic_cores() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let y = arena.declare("y", Sort::Int).unwrap();
        let z = arena.declare("z", Sort::Int).unwrap();
        let xv = arena.var(x);
        let yv = arena.var(y);
        let zv = arena.var(z);
        let x_le_y = arena.int_le(xv, yv).unwrap();
        let y_le_z = arena.int_le(yv, zv).unwrap();
        let z_lt_x = arena.int_lt(zv, xv).unwrap();
        let chain = arena.and(x_le_y, y_le_z).unwrap();
        let assertion = arena.and(chain, z_lt_x).unwrap();

        let mut reusable = ReusableArithLemmas::default();
        let result = check_with_arith_dpll_reusing_lemmas(
            &mut arena,
            &[assertion],
            &SolverConfig::default(),
            &mut reusable,
        )
        .unwrap();

        assert!(matches!(result, CheckResult::Unsat));
        assert_eq!(
            reusable.len(),
            1,
            "a dynamic arithmetic conflict should be reusable in later CEGAR rounds"
        );
        assert_eq!(reusable.assertions(&[assertion]).len(), 2);
    }

    #[test]
    fn reusable_arith_lemmas_skip_regenerated_initial_bounds() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let xv = arena.var(x);
        let zero = arena.int_const(0);
        let one = arena.int_const(1);
        let x_eq_zero = arena.eq(xv, zero).unwrap();
        let x_eq_one = arena.eq(xv, one).unwrap();
        let assertion = arena.and(x_eq_zero, x_eq_one).unwrap();

        let mut reusable = ReusableArithLemmas::default();
        let result = check_with_arith_dpll_reusing_lemmas(
            &mut arena,
            &[assertion],
            &SolverConfig::default(),
            &mut reusable,
        )
        .unwrap();

        assert!(matches!(result, CheckResult::Unsat));
        assert_eq!(
            reusable.len(),
            0,
            "static upfront bound lemmas are regenerated per solve and should not be carried"
        );
    }

    #[test]
    fn incremental_arith_dpll_accepts_strengthened_assertions() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let y = arena.declare("y", Sort::Int).unwrap();
        let z = arena.declare("z", Sort::Int).unwrap();
        let xv = arena.var(x);
        let yv = arena.var(y);
        let zv = arena.var(z);
        let x_le_y = arena.int_le(xv, yv).unwrap();
        let y_le_z = arena.int_le(yv, zv).unwrap();
        let z_lt_x = arena.int_lt(zv, xv).unwrap();
        let first = [x_le_y, y_le_z];

        let mut solver = IncrementalArithDpll::new(&mut arena, &first).unwrap();
        assert!(matches!(
            solver
                .solve(&mut arena, &first, &SolverConfig::default())
                .unwrap(),
            CheckResult::Sat(_)
        ));

        solver.assert_incremental(&mut arena, z_lt_x).unwrap();
        let strengthened = [x_le_y, y_le_z, z_lt_x];
        assert!(matches!(
            solver
                .solve(&mut arena, &strengthened, &SolverConfig::default())
                .unwrap(),
            CheckResult::Unsat
        ));
        assert_eq!(solver.solve_calls, 2);
        assert!(
            !solver.blocking.is_empty(),
            "the strengthened solve should reuse the same warm state and learn a theory block"
        );
    }

    #[test]
    fn cheap_integer_bound_core_uses_current_literal_polarity() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let xv = arena.var(x);
        let zero = arena.int_const(0);
        let one = arena.int_const(1);
        let x_le_zero = arena.int_le(xv, zero).unwrap();
        let x_le_one = arena.int_le(xv, one).unwrap();
        let both_atoms = arena.and(x_le_zero, x_le_one).unwrap();

        let mut ctx = ArithAbstractor::default();
        let _ = ctx.abstract_term(&mut arena, both_atoms).unwrap();
        let upper_zero_idx = ctx
            .atoms
            .iter()
            .position(|atom| atom.term == x_le_zero)
            .unwrap();
        let upper_one_idx = ctx
            .atoms
            .iter()
            .position(|atom| atom.term == x_le_one)
            .unwrap();
        let upper_one_term = ctx.atoms[upper_one_idx].term;
        let not_x_le_one = arena.not(upper_one_term).unwrap();
        let mut lits: Vec<TermId> = ctx.atoms.iter().map(|atom| atom.term).collect();
        lits[upper_one_idx] = not_x_le_one;

        let indices = vec![upper_zero_idx, upper_one_idx];
        let mut core = cheap_int_bound_conflict_cores(&arena, &ctx, &lits, &indices, None)
            .into_iter()
            .next()
            .unwrap();
        core.sort_unstable();
        let mut expected = indices;
        expected.sort_unstable();
        assert_eq!(core, expected);

        let core_lits = core.iter().map(|&idx| lits[idx]).collect::<Vec<_>>();
        assert!(matches!(
            check_with_lia_simplex(&arena, &core_lits).unwrap(),
            CheckResult::Unsat
        ));
    }

    #[test]
    fn cheap_integer_bound_cores_batch_independent_conflicts() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let y = arena.declare("y", Sort::Int).unwrap();
        let xv = arena.var(x);
        let yv = arena.var(y);
        let zero = arena.int_const(0);
        let one = arena.int_const(1);
        let x_le_zero = arena.int_le(xv, zero).unwrap();
        let x_le_one = arena.int_le(xv, one).unwrap();
        let y_le_zero = arena.int_le(yv, zero).unwrap();
        let y_le_one = arena.int_le(yv, one).unwrap();
        let x_pair = arena.and(x_le_zero, x_le_one).unwrap();
        let y_pair = arena.and(y_le_zero, y_le_one).unwrap();
        let all_atoms = arena.and(x_pair, y_pair).unwrap();

        let mut ctx = ArithAbstractor::default();
        let _ = ctx.abstract_term(&mut arena, all_atoms).unwrap();
        let idx = |term| ctx.atoms.iter().position(|atom| atom.term == term).unwrap();
        let x_le_zero_idx = idx(x_le_zero);
        let x_le_one_idx = idx(x_le_one);
        let y_le_zero_idx = idx(y_le_zero);
        let y_le_one_idx = idx(y_le_one);

        let mut lits: Vec<TermId> = ctx.atoms.iter().map(|atom| atom.term).collect();
        lits[x_le_one_idx] = arena.not(ctx.atoms[x_le_one_idx].term).unwrap();
        lits[y_le_one_idx] = arena.not(ctx.atoms[y_le_one_idx].term).unwrap();

        let indices = vec![x_le_zero_idx, x_le_one_idx, y_le_zero_idx, y_le_one_idx];
        let mut cores = cheap_int_bound_conflict_cores(&arena, &ctx, &lits, &indices, None);
        for core in &mut cores {
            core.sort_unstable();
        }
        cores.sort();

        let mut expected = vec![
            vec![x_le_zero_idx, x_le_one_idx],
            vec![y_le_zero_idx, y_le_one_idx],
        ];
        for core in &mut expected {
            core.sort_unstable();
        }
        expected.sort();
        assert_eq!(cores, expected);

        for core in cores {
            let core_lits = core.iter().map(|&idx| lits[idx]).collect::<Vec<_>>();
            assert!(matches!(
                check_with_lia_simplex(&arena, &core_lits).unwrap(),
                CheckResult::Unsat
            ));
        }
    }

    #[test]
    fn cheap_integer_difference_core_finds_negative_cycle() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let y = arena.declare("y", Sort::Int).unwrap();
        let xv = arena.var(x);
        let yv = arena.var(y);
        let one = arena.int_const(1);
        let y_plus_one = arena.int_add(yv, one).unwrap();
        let x_le_y = arena.int_le(xv, yv).unwrap();
        let y_plus_one_le_x = arena.int_le(y_plus_one, xv).unwrap();
        let both = arena.and(x_le_y, y_plus_one_le_x).unwrap();

        let mut ctx = ArithAbstractor::default();
        let _ = ctx.abstract_term(&mut arena, both).unwrap();
        let lits: Vec<TermId> = ctx.atoms.iter().map(|atom| atom.term).collect();
        let indices: Vec<usize> = (0..ctx.atoms.len()).collect();
        let mut core = cheap_int_difference_conflict_core(&arena, &ctx, &lits, &indices).unwrap();
        core.sort_unstable();
        assert_eq!(core, indices);

        let core_lits = core.iter().map(|&idx| lits[idx]).collect::<Vec<_>>();
        assert!(matches!(
            check_with_lia_simplex(&arena, &core_lits).unwrap(),
            CheckResult::Unsat
        ));
    }

    #[test]
    fn cheap_integer_affine_bound_cores_batch_general_linear_conflicts() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let y = arena.declare("y", Sort::Int).unwrap();
        let xv = arena.var(x);
        let yv = arena.var(y);
        let minus_one = arena.int_const(-1);
        let zero = arena.int_const(0);
        let one = arena.int_const(1);
        let x_minus_y = arena.int_sub(xv, yv).unwrap();
        let neg_y = arena.int_mul(minus_one, yv).unwrap();
        let x_plus_neg_y = arena.int_add(xv, neg_y).unwrap();
        let expr_le_zero = arena.int_le(x_minus_y, zero).unwrap();
        let expr_ge_one = arena.int_ge(x_plus_neg_y, one).unwrap();

        let mut ctx = ArithAbstractor::default();
        let _ = ctx.abstract_term(&mut arena, expr_le_zero).unwrap();
        let _ = ctx.abstract_term(&mut arena, expr_ge_one).unwrap();
        let lits: Vec<TermId> = ctx.atoms.iter().map(|atom| atom.term).collect();
        let indices: Vec<usize> = (0..ctx.atoms.len()).collect();

        assert!(
            cheap_int_difference_conflict_core(&arena, &ctx, &lits, &indices).is_none(),
            "this regression must exercise the general affine extractor, not the old unit-difference path"
        );

        let mut cores = cheap_int_affine_bound_conflict_cores(&arena, &ctx, &lits, &indices, None);
        assert_eq!(cores.len(), 1);
        let mut core = cores.pop().unwrap();
        core.sort_unstable();
        assert_eq!(core, indices);

        let core_lits = core.iter().map(|&idx| lits[idx]).collect::<Vec<_>>();
        assert!(matches!(
            check_with_lia_simplex(&arena, &core_lits).unwrap(),
            CheckResult::Unsat
        ));
    }
    /// GUARD: a core that *was* minimized and is still wider than
    /// [`WIDE_THEORY_CORE_ATOMS`] costs the warm propositional solver exactly what
    /// an unminimized one of the same width costs, so it must consume the same
    /// retention budget. Before minimization became budget-gated this case could
    /// not arise -- the width gate made "minimized" imply "narrow" -- which is why
    /// the accounting used to key off provenance.
    #[test]
    fn a_minimized_but_still_wide_core_consumes_the_retention_budget() {
        let mut stats = ArithCoreStats::default();
        stats.record(ArithCoreSource::Minimized, WIDE_THEORY_CORE_ATOMS + 1);
        assert_eq!(
            stats.large_literals,
            WIDE_THEORY_CORE_ATOMS + 1,
            "a wide retained core charges the retention budget whatever its provenance"
        );
    }

    /// GUARD: the retention budget is charged by WIDTH, not by provenance. A
    /// narrow core -- however it was produced -- is not the hazard
    /// [`MAX_DYNAMIC_LARGE_CORE_LITERALS`] exists for, and charging it would
    /// re-create the decline this change removes.
    #[test]
    fn narrow_retained_cores_do_not_consume_the_retention_budget() {
        let mut stats = ArithCoreStats::default();
        stats.record(ArithCoreSource::Large, WIDE_THEORY_CORE_ATOMS);
        stats.record(ArithCoreSource::Minimized, 2);
        assert_eq!(
            stats.large_literals, 0,
            "cores at or below the wide threshold are free"
        );
    }

    /// GUARD: deletion minimization stops when the work budget is spent, having
    /// issued exactly the budgeted number of oracle calls -- and the core it hands
    /// back is the partially minimized one, which is still a valid conflict core.
    #[test]
    fn the_minimization_budget_bounds_deletion_work_in_oracle_calls() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let xv = arena.var(x);
        let zero = arena.int_const(0);
        let one = arena.int_const(1);

        // Eight irrelevant satisfiable atoms in front of the two-atom
        // contradiction, so deletion has to spend calls before it can shrink.
        let mut lits = Vec::new();
        for i in 0..8u32 {
            let y = arena.declare(&format!("y{i}"), Sort::Int).unwrap();
            let yv = arena.var(y);
            lits.push(arena.int_le(zero, yv).unwrap());
        }
        lits.push(arena.int_le(one, xv).unwrap());
        lits.push(arena.int_le(xv, zero).unwrap());
        let indices: Vec<usize> = (0..lits.len()).collect();

        let mut generous = MinimizationBudget::default();
        let full = minimize_core(
            &arena,
            &indices,
            &lits,
            int_theory_oracle,
            None,
            &mut generous,
        )
        .unwrap();
        assert_eq!(
            full.len(),
            2,
            "an unrationed pass minimizes to the two-atom conflict"
        );
        assert_eq!(
            generous.spent,
            indices.len(),
            "one candidate is exactly one oracle call"
        );

        let mut rationed = MinimizationBudget {
            remaining: 3,
            spent: 0,
            declined_cores: 0,
        };
        let partial = minimize_core(
            &arena,
            &indices,
            &lits,
            int_theory_oracle,
            None,
            &mut rationed,
        )
        .unwrap();
        assert_eq!(
            rationed.spent, 3,
            "the budget is spent exactly, not overspent"
        );
        assert!(rationed.is_exhausted());
        assert_eq!(
            partial.len(),
            indices.len() - 3,
            "minimization stopped mid-pass and kept the still-valid partial core"
        );
    }

    /// GUARD: with the work budget gone the conflict is retained unminimized and
    /// the decline is counted, rather than the loop paying for a pass it cannot
    /// afford. This is the fail-closed half of the budget: the old width gate's
    /// job, done against cost instead of against a proxy for cost.
    #[test]
    fn an_exhausted_minimization_budget_retains_the_core_unminimized() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let xv = arena.var(x);
        let one = arena.int_const(1);
        let two_x = arena.int_add(xv, xv).unwrap();
        // 1 <= 2x <= 1 is LP-feasible at x = 1/2 and integer-infeasible, so none
        // of the cheap extractors above the minimization decision point fire.
        let lo = arena.int_le(one, two_x).unwrap();
        let hi = arena.int_le(two_x, one).unwrap();
        let both = arena.and(lo, hi).unwrap();

        let mut ctx = ArithAbstractor::default();
        let _ = ctx.abstract_term(&mut arena, both).unwrap();
        let lits: Vec<TermId> = ctx.atoms.iter().map(|atom| atom.term).collect();
        let indices: Vec<usize> = (0..ctx.atoms.len()).collect();

        let mut fresh = MinimizationBudget::default();
        let baseline = theory_conflicts_for_indices(
            &arena,
            &ctx,
            &lits,
            &indices,
            TheoryProbe::int(false, None),
            &mut fresh,
        )
        .unwrap();
        assert_eq!(baseline.len(), 1);
        assert!(
            matches!(baseline[0].source, ArithCoreSource::Minimized),
            "control: with budget available this conflict reaches the minimizer"
        );

        let mut spent = MinimizationBudget {
            remaining: 0,
            spent: MINIMIZATION_ORACLE_CALL_BUDGET,
            declined_cores: 0,
        };
        let cores = theory_conflicts_for_indices(
            &arena,
            &ctx,
            &lits,
            &indices,
            TheoryProbe::int(false, None),
            &mut spent,
        )
        .unwrap();
        assert_eq!(cores.len(), 1);
        assert!(
            matches!(cores[0].source, ArithCoreSource::Large),
            "with no budget left the conflict is retained unminimized"
        );
        assert_eq!(cores[0].indices, indices);
        assert_eq!(
            spent.declined_cores, 1,
            "a core retained for want of budget is counted, so the decline is visible"
        );
    }

    /// CHARACTERIZATION, not a guard, and the distinction is the point. Past the
    /// deadline this route spends **no** minimization work -- but not via the
    /// `past_deadline` arm at the decision point, which is unreachable this way:
    /// the top-of-function oracle call itself declines on an expired deadline and
    /// the function returns no cores at all. That arm is reachable only when the
    /// deadline expires *inside* the cheap extractors above it, which is a timing
    /// race no deterministic fixture can force -- so its mutant survives, and
    /// this test records why rather than pretending otherwise. It is not a
    /// soundness hole: [`minimize_core`] polls the same deadline itself and
    /// returns the unmodified core, so deleting the arm changes a provenance tag
    /// and one vector copy, nothing else.
    #[test]
    fn an_expired_deadline_spends_no_minimization_work() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let xv = arena.var(x);
        let one = arena.int_const(1);
        let two_x = arena.int_add(xv, xv).unwrap();
        let lo = arena.int_le(one, two_x).unwrap();
        let hi = arena.int_le(two_x, one).unwrap();
        let both = arena.and(lo, hi).unwrap();

        let mut ctx = ArithAbstractor::default();
        let _ = ctx.abstract_term(&mut arena, both).unwrap();
        let lits: Vec<TermId> = ctx.atoms.iter().map(|atom| atom.term).collect();
        let indices: Vec<usize> = (0..ctx.atoms.len()).collect();

        let expired = Instant::now()
            .checked_sub(Duration::from_secs(3600))
            .expect("an hour before now is representable");
        assert!(past_deadline(Some(expired)));
        let mut budget = MinimizationBudget::default();
        let cores = theory_conflicts_for_indices(
            &arena,
            &ctx,
            &lits,
            &indices,
            TheoryProbe::int(false, Some(expired)),
            &mut budget,
        )
        .unwrap();
        assert!(
            cores.is_empty(),
            "the deadline-expired oracle declines, so no conflict is reported"
        );
        assert_eq!(
            budget.spent, 0,
            "and no oracle call is charged for a pass that was never started"
        );
    }

    /// GUARD: minimization is no longer refused on WIDTH. A conflict far wider
    /// than the old `MAX_MINIMIZED_THEORY_CORE_ATOMS = 128` gate must now reach
    /// the minimizer and come back narrow -- this is the whole measured defect:
    /// the cores too wide to minimize were the cores whose width then exhausted
    /// the retention budget.
    #[test]
    fn a_core_wider_than_the_old_width_gate_is_minimized() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let xv = arena.var(x);
        let one = arena.int_const(1);
        let two_x = arena.int_add(xv, xv).unwrap();
        let lo = arena.int_le(one, two_x).unwrap();
        let hi = arena.int_le(two_x, one).unwrap();
        let mut conjuncts = vec![lo, hi];
        // 200 irrelevant satisfiable atoms: 202 > 128, so the old gate refused.
        for i in 0..200u32 {
            let y = arena.declare(&format!("y{i}"), Sort::Int).unwrap();
            let yv = arena.var(y);
            let zero = arena.int_const(0);
            conjuncts.push(arena.int_le(zero, yv).unwrap());
        }
        let mut both = conjuncts[0];
        for &c in &conjuncts[1..] {
            both = arena.and(both, c).unwrap();
        }

        let mut ctx = ArithAbstractor::default();
        let _ = ctx.abstract_term(&mut arena, both).unwrap();
        let lits: Vec<TermId> = ctx.atoms.iter().map(|atom| atom.term).collect();
        let indices: Vec<usize> = (0..ctx.atoms.len()).collect();
        assert!(
            indices.len() > 128,
            "the fixture must exceed the width gate this change removed"
        );

        let mut budget = MinimizationBudget::default();
        let cores = theory_conflicts_for_indices(
            &arena,
            &ctx,
            &lits,
            &indices,
            TheoryProbe::int(false, None),
            &mut budget,
        )
        .unwrap();
        assert_eq!(cores.len(), 1);
        assert!(
            matches!(cores[0].source, ArithCoreSource::Minimized),
            "a wide conflict must be minimized, not banked as `Large`"
        );
        assert!(
            cores[0].indices.len() <= WIDE_THEORY_CORE_ATOMS,
            "and it must come back narrow enough to stop charging the retention budget"
        );
    }

    // ---- LEMMA-INPUT: the incremental, expression-indexed bound refresh -----

    /// A fixture with SEVERAL distinct bounded expressions and several
    /// conflicting bound pairs per expression, which is what makes the indexed
    /// scan's skipping observable: with one expression the index degenerates to
    /// the shipped loop and nothing is skipped.
    ///
    /// Each assertion is `(or (<= x_e a) (<= a+2 x_e))`, so every atom is a
    /// simple integer bound and `x_e <= a` conflicts with `a' + 2 <= x_e`
    /// whenever `a' + 2 > a`.
    fn bound_scan_fixture(arena: &mut TermArena) -> Vec<TermId> {
        let mut assertions = Vec::new();
        for expr_index in 0..3 {
            let symbol = arena
                .declare(&format!("li_x{expr_index}"), Sort::Int)
                .expect("fresh integer symbol");
            let value = arena.var(symbol);
            for threshold in 0..5i128 {
                let low = arena.int_const(threshold);
                let high = arena.int_const(threshold + 2);
                let upper = arena.int_le(value, low).expect("upper bound atom");
                let lower = arena.int_le(high, value).expect("lower bound atom");
                assertions.push(arena.or(upper, lower).expect("bound disjunction"));
            }
        }
        assertions
    }

    /// Extracts the bound vector the mutex pass reads, the way both passes do.
    fn fixture_bounds(arena: &TermArena, ctx: &ArithAbstractor) -> Vec<SimpleIntBound> {
        let mut bounds = Vec::new();
        for (idx, atom) in ctx.atoms.iter().enumerate() {
            bounds.extend(simple_int_literal_bounds(arena, idx, atom));
        }
        bounds
    }

    /// The fixture abstracted, with the bound vector both scans read.
    fn fixture_bound_vector(arena: &mut TermArena) -> Vec<SimpleIntBound> {
        let assertions = bound_scan_fixture(arena);
        let solver = IncrementalArithDpll::new(arena, &assertions).expect("fixture abstracts");
        fixture_bounds(arena, &solver.ctx)
    }

    /// **The fixture-validity control.** It deliberately does NOT call
    /// `scan_bound_conflicts_indexed`, so it survives every mutation of the
    /// indexed path and fails only when the fixture stops being able to tell
    /// the two scans apart — which is exactly how both `collect_eq_atoms` tests
    /// in ADR-2075 came out vacuous on their first mutation run.
    #[test]
    fn the_bound_scan_fixture_can_tell_the_two_scans_apart() {
        let mut arena = TermArena::new();
        let bounds = fixture_bound_vector(&mut arena);

        let distinct_exprs: HashSet<TermId> = bounds.iter().map(|bound| bound.expr).collect();
        assert!(
            distinct_exprs.len() >= 2,
            "the fixture must bound more than one expression, else the index \
             degenerates to the shipped loop; saw {}",
            distinct_exprs.len()
        );

        let mut cross_expr_pairs = 0usize;
        for i in 0..bounds.len() {
            for j in (i + 1)..bounds.len() {
                if bounds[i].expr != bounds[j].expr {
                    cross_expr_pairs += 1;
                }
            }
        }
        assert!(
            cross_expr_pairs > 0,
            "the fixture must contain pairs the index SKIPS, else the two scans \
             visit the same iterations and the differential test is vacuous"
        );

        assert!(
            !scan_bound_conflicts(&bounds).is_empty(),
            "the fixture must produce at least one conflict, else both scans \
             return the empty vector and equality proves nothing"
        );
    }

    /// R12: the indexed scan produces the **same sequence** of conflicting
    /// pairs, not merely the same set — the truncation cap makes order
    /// observable.
    #[test]
    fn the_indexed_bound_scan_matches_the_quadratic_scan_pair_for_pair() {
        let mut arena = TermArena::new();
        let bounds = fixture_bound_vector(&mut arena);

        let shipped = scan_bound_conflicts(&bounds);
        let indexed = scan_bound_conflicts_indexed(&bounds);
        assert_eq!(
            shipped, indexed,
            "the expression-indexed scan must visit the same accepted pairs in \
             the same order as the shipped double loop"
        );
    }

    /// R12 for the CACHE: after driving the incremental refresh, the retained
    /// bound vector must equal — element for element, in order — the vector a
    /// full rescan of `ctx.atoms` builds.
    ///
    /// This test exists because a mutation run said it had to. Rewriting the
    /// suffix bound `from..atoms.len()` as `0..atoms.len()`, which makes the
    /// cache accumulate a duplicate copy of every bound on every refresh, was
    /// caught by NOTHING: the duplicates land after the originals, the
    /// first-occurrence order is unchanged, and `seen` dedups the repeated
    /// pairs, so the lemma output is byte-identical and every output test
    /// passes over a cache that doubles on each call. The cache's contents are
    /// a claim of their own and need an assertion of their own.
    #[test]
    fn the_cached_bound_vector_equals_a_full_rescan() {
        let mut arena = TermArena::new();
        let assertions = bound_scan_fixture(&mut arena);
        let seed = arena.bool_const(true);
        let mut arm = IncrementalArithDpll::new(&mut arena, &[seed]).expect("arm solver");
        for &assertion in &assertions {
            arm.assert_one(&mut arena, assertion)
                .expect("arm assertion");
            arm.refresh_initial_lemmas_indexed(&mut arena)
                .expect("arm indexed refresh");
        }

        let rescanned = fixture_bounds(&arena, &arm.ctx);
        assert!(
            !rescanned.is_empty(),
            "the fixture must produce bounds, else this compares two empty \
             vectors"
        );
        assert_eq!(
            arm.initial_bounds, rescanned,
            "the retained bound cache must be exactly what a full rescan builds"
        );
        assert_eq!(
            arm.initial_bounds_atoms,
            Some(arm.ctx.atoms.len()),
            "the cache must record the atom count it actually covers"
        );
    }

    /// R12 end to end: driving the incremental refresh one assertion at a time
    /// leaves the solver holding exactly what a full rebuild leaves.
    #[test]
    fn the_indexed_refresh_seeds_exactly_the_clauses_a_full_rebuild_does() {
        assert!(
            !initial_bound_index_enabled(),
            "this test compares the two refresh paths against each other, so \
             the ambient environment must not already have selected one: unset \
             AXEYUM_LIA_INITIAL_BOUND_INDEX"
        );

        let mut arena = TermArena::new();
        let assertions = bound_scan_fixture(&mut arena);
        let seed = arena.bool_const(true);

        // BASE: `assert_incremental` routes through `refresh_initial_lemmas`,
        // which takes the shipped path because the lever is off.
        let mut base = IncrementalArithDpll::new(&mut arena, &[seed]).expect("base solver");
        for &assertion in &assertions {
            base.assert_incremental(&mut arena, assertion)
                .expect("base incremental assertion");
        }

        // ARM: the same assertions, one at a time, through the indexed refresh.
        let mut arm = IncrementalArithDpll::new(&mut arena, &[seed]).expect("arm solver");
        for &assertion in &assertions {
            arm.assert_one(&mut arena, assertion)
                .expect("arm assertion");
            arm.refresh_initial_lemmas_indexed(&mut arena)
                .expect("arm indexed refresh");
            // Most of the 293,304 refreshes measured on the worst row add no
            // atoms at all, so the repeated call is the common case and must be
            // a no-op rather than a second seeding.
            arm.refresh_initial_lemmas_indexed(&mut arena)
                .expect("arm indexed refresh, repeated");
        }

        assert!(
            !base.lemmas.is_empty(),
            "the fixture must seed at least one initial lemma, else this \
             compares two empty solvers"
        );
        assert_eq!(
            base.lemmas, arm.lemmas,
            "the indexed refresh must record the same lemmas, in the same order"
        );
        let mut base_clauses: Vec<TermId> = base.initial_clauses.iter().copied().collect();
        let mut arm_clauses: Vec<TermId> = arm.initial_clauses.iter().copied().collect();
        base_clauses.sort_unstable();
        arm_clauses.sort_unstable();
        assert_eq!(
            base_clauses, arm_clauses,
            "the indexed refresh must assert the same initial clause set"
        );
    }
}
