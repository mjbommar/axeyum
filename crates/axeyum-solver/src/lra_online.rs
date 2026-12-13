//! Online (incremental, backtrackable) linear real arithmetic (`QF_LRA`) theory
//! solver — the first slice of the online theory-combination keystone (Track 1,
//! P1.6).
//!
//! The offline [`crate::lra`] path decides a *conjunction* by a single
//! Fourier–Motzkin elimination, and [`crate::dpll_t::check_with_lra_dpll`] drives
//! it with a cold Boolean abstraction (re-running the whole decision on every
//! refinement round). This module adds the **warm** counterpart: an
//! [`LraTheory`] keeping a backtrackable stack of asserted linear-real atoms that
//! a `DPLL(T)` loop drives via the same [`TheorySolver`] trait the online
//! [`crate::euf_egraph::EufTheory`] implements — `assert` / `push` / `pop` in
//! lockstep with the search's decision levels.
//!
//! [`LraTheory`] implements [`TheorySolver`]:
//! - [`LraTheory::assert`] asserts an order/equality atom (true or false) by
//!   pushing its normalized `expr {<,<=} 0` constraint(s) onto the trail and
//!   re-deciding feasibility on the **warm general simplex**
//!   ([`crate::simplex::Incremental`], Dutertre–de Moura): the tableau is built
//!   once over every registered atom, an assert only moves a *bound*, and a check
//!   resumes from the previous basis. (Fourier–Motzkin, which re-eliminated every
//!   variable of the whole live system on every assert and is doubly exponential in
//!   the variable count, survives only for instances whose tableau exceeds
//!   [`crate::simplex::MAX_TABLEAU_CELLS`].) On infeasibility it returns the
//!   **explained conflict**: the subset of asserted atoms whose constraints carry
//!   a nonzero Farkas multiplier in the derived contradiction — a genuine,
//!   typically small core (mirroring [`crate::euf_egraph::EufTheory`]'s explained
//!   conflict).
//! - [`LraTheory::push`] / [`LraTheory::pop`] snapshot and restore the trail
//!   length, so a backtrack drops exactly the constraints and atom assignments
//!   added since the matching `push`.
//! - [`LraTheory::propagate`] probes each unassigned order atom's opposite
//!   polarity — on the warm engine that is one speculative bound plus a re-check,
//!   not a snapshot-and-re-eliminate; an infeasible probe yields an
//!   asserted-literal explanation for the entailed atom. Deadline or
//!   arithmetic-budget exhaustion emits no propagation, a sound
//!   under-approximation.
//!
//! [`check_qf_lra_online`] wires [`LraTheory`] into a self-contained `DPLL(T)`
//! search over the Boolean skeleton (the same shape as
//! [`crate::euf_egraph::solve_qf_uf_online`], since that driver is hardwired to
//! [`crate::euf_egraph::EufTheory`] and not reusable as-is). It is the warm
//! analogue of [`crate::dpll_t::check_with_lra_dpll`].
//!
//! **Trust.** This is a decision procedure: its soundness is established by the
//! differential gate against the trusted offline [`crate::lra::check_with_lra`]
//! (see `tests/lra_online.rs`) plus model replay, not by a post-hoc re-check.
//! Every `sat` model the driver returns is replayed through the ground evaluator
//! against the *original* assertions before it is handed back, so neither the
//! Boolean search nor the incremental theory can yield an unsound `sat`. Every
//! `unsat` is only ever reported at a root-level conflict whose core is a Farkas
//! combination of asserted atoms. All exact arithmetic is `i128`-`checked_*`;
//! any overflow degrades the *current feasibility check* to "don't know"
//! (treated as feasible — never a wrong `unsat`), and the driver carries that to
//! a conservative [`CheckResult::Unknown`] verdict. Caller deadlines cover atom
//! normalization, feasibility, propagation, and model reconstruction.

use crate::MonotonicInstant as Instant;
use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt;
use std::time::Duration;

use axeyum_ir::{
    Assignment, Op, Rational, Sort, SymbolId, TermArena, TermId, TermNode, Value, eval,
};

use crate::backend::{CheckResult, SolverConfig, SolverError, UnknownKind, UnknownReason};
use crate::theory_interface::{FinalCheckOutcome, PropagationQueue, TheoryEngineCounters, TheoryExplanation, TheoryLit, TheoryProp, TheorySolver};
use crate::model::Model;
use crate::simplex;

/// Diagnostic (`AXEYUM_LRAMODELPROBE=1`): report WHICH way online model
/// reconstruction failed.
///
/// [ADR-2045] named *"online CDCL(T) LRA model did not replay (arithmetic
/// outside the incremental engine)"* as this division's capability wall — 19 of
/// 21 rows that reach the engine die on it. That one sentence covers two
/// structurally different failures and five distinct sites, which demand
/// different work, so a lane sizing the wall from the message alone cannot tell
/// what to build. Printed, never acted on: nothing branches on this.
pub(crate) fn model_probe(site: &str) {
    if !model_probe_enabled() {
        return;
    }
    eprintln!("; LRAMODELPROBE site={site}");
}

/// Whether `AXEYUM_LRAMODELPROBE=1` is set, read once.
fn model_probe_enabled() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var("AXEYUM_LRAMODELPROBE").is_ok_and(|v| v.trim() == "1"))
}

/// Hard ceiling on constraints produced by a single Fourier–Motzkin elimination
/// step inside an incremental feasibility check. Mirrors the offline
/// `MAX_FM_CONSTRAINTS`: above it the step declines (feasibility check returns
/// "don't know", treated as feasible — never a wrong `unsat`).
const MAX_FM_CONSTRAINTS: usize = 20_000;

/// Defense-in-depth ceiling on [`Dpll::solve_with_deadline`] main-loop iterations
/// when no wall-clock deadline is configured (`config.timeout == None`, the
/// [`SolverConfig::default`] and the `wasm32` case). The loop already polls the
/// deadline at its head and inside every propagation fixpoint, so a *deadline-set*
/// run cannot spin; this belt is the braces for the *no-deadline* run, guaranteeing
/// the search cannot livelock on a pathological / non-monotone theory. Exhaustion
/// is **sound** — the loop degrades to a graceful `None` (⇒ [`CheckResult::Unknown`]
/// upstream), never a wrong `sat`/`unsat`. Mirrors [`crate::cdclt`]'s
/// `DEFAULT_STEP_BUDGET` so both online CDCL(T) drivers carry the identical
/// termination guarantee (ADR-0060). The value is deliberately enormous: a real
/// query that runs 16M CDCL main-loop iterations without a deadline is already
/// pathological, so no in-corpus instance is turned into `Unknown` by the belt.
const DEFAULT_STEP_BUDGET: usize = 16_000_000;

/// Literals one [`LraTheory::propagate_bounds`] call will offer before it stops
/// (S4).
///
/// Propagation must never cost more than it saves, so a single call is bounded.
/// The value is not a completeness limit: the driver runs propagation to a
/// fixpoint and every literal this call emits is assigned before the next
/// iteration, so a capped call resumes on the remaining atoms rather than losing
/// them. It is set well above the per-call yield measured on the `QF_LRA` timeout
/// population, so it bounds a pathological call rather than a normal one.
const MAX_BOUND_PROPAGATIONS_PER_CALL: usize = 256;

// ---------------------------------------------------------------------------
// ADR-2122 — implied-bound propagation from the asserted rows into the SAT core
// ---------------------------------------------------------------------------

/// Rounds of row-driven bound tightening one propagation pass performs.
///
/// Round 0 is the seed table alone (the bounds an asserted UNIT constraint
/// gives a problem variable directly); each further round re-reads every
/// asserted row and derives a bound on one of its variables from the bounds of
/// the others. The rounds are capped because exact-rational bound tightening
/// over a cycle of rows does not converge in general — it approaches a limit
/// one strictly-tighter step at a time and never reaches it — so a fixpoint
/// loop here would be a non-terminating one. z3 bounds the same work by
/// clearing its touched-row set after each pass rather than by a round count
/// (`lar_solver::propagate_bounds_for_touched_rows`); the effect is the same
/// and a count is what this engine can state.
const MAX_IMPLIED_BOUND_ROUNDS: usize = 2;

/// Atoms one derived bound's explanation may name before the bound is dropped.
///
/// An explanation is a clause the SAT core learns and then carries, so a
/// derived bound justified by forty literals costs more in the clause database
/// than the propagation buys. Dropping the bound is sound — a bound not
/// derived is a propagation not made, which costs completeness and never
/// soundness.
const MAX_IMPLIED_BOUND_EXPLANATION: usize = 16;

/// Coefficients a constraint may carry and still be analysed for implied
/// bounds. z3 refuses the same work above
/// `max_row_length_for_bound_propagation`, default **300**
/// (`src/math/lp/lp_settings.h`), and for the same reason: the per-variable
/// derivation is quadratic in the row length, so one wide row can cost more
/// than every narrow one together.
const MAX_IMPLIED_BOUND_ROW_LENGTH: usize = 300;

/// Column bounds one pass will derive before it stops tightening.
const MAX_IMPLIED_BOUNDS_PER_PASS: usize = 4_096;

/// Literals one implied-bound pass will offer the driver. Same structural
/// argument as [`MAX_BOUND_PROPAGATIONS_PER_CALL`]: the driver runs
/// propagation to a fixpoint, so a capped pass defers work to the next
/// iteration rather than discarding it.
const MAX_IMPLIED_BOUND_PROPAGATIONS_PER_CALL: usize = 256;

/// What the ADR-2122 implied-bound propagator does, read once from
/// `AXEYUM_LRA_BOUND_PROPAGATION`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum BoundPropagation {
    /// Today's behaviour byte for byte: no column-bound table is built, no
    /// entailment is tested, and nothing new is offered. The **shipped
    /// default** until the A/B says otherwise.
    Off,
    /// The table is built and entailment is TESTED, but no literal is offered
    /// to the driver. This is the sizing mode: it moves counters and nothing
    /// else, so a run in it answers "how many of the search's decisions were on
    /// atoms the theory already implied" without changing the search that
    /// produced them. A probe that changed the trajectory would be measuring a
    /// different search from the one it is sizing.
    Probe,
    /// The table is built and entailed literals are offered with their
    /// explanations.
    On,
}

/// Reads the ADR-2122 lever once. An unset or unrecognised value is
/// [`BoundPropagation::Off`] — the shipped behaviour — so a typo in the
/// variable name cannot silently turn a measurement into a different one.
pub(crate) fn bound_propagation_mode() -> BoundPropagation {
    static MODE: std::sync::OnceLock<BoundPropagation> = std::sync::OnceLock::new();
    *MODE.get_or_init(|| match std::env::var("AXEYUM_LRA_BOUND_PROPAGATION") {
        Ok(v) => match v.trim() {
            "on" => BoundPropagation::On,
            "probe" => BoundPropagation::Probe,
            _ => BoundPropagation::Off,
        },
        Err(_) => BoundPropagation::Off,
    })
}

/// Whether the caller-owned absolute deadline has passed.
fn past_deadline(deadline: Option<Instant>) -> bool {
    crate::portfolio::stop_or_past_deadline(deadline)
}

/// A linear expression `Σ coeff_i · x_i + constant` over densely-indexed real
/// variables. A local mirror of the offline `lra::LinExpr` (kept private there);
/// all arithmetic is `i128`-`checked_*`, returning `None` on overflow so the
/// caller degrades to a graceful "don't know".
#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct LinExpr {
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

    fn neg(&self) -> Option<Self> {
        self.scale(Rational::integer(-1))
    }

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

    fn sub(&self, other: &Self) -> Option<Self> {
        self.add(&other.neg()?)
    }
}

/// A normalized constraint `expr <= 0` (or `expr < 0` when `strict`), tagged with
/// the nonnegative combination (`mult`) of the *currently asserted* atom
/// constraints it was derived from. Original constraints carry a unit `mult`;
/// Fourier–Motzkin accumulates `mult` so an infeasible residual constraint names
/// the atom constraints behind it. `atom` is the index, into the theory's
/// registered atoms, that produced this constraint (an equality atom produces two
/// constraints sharing one `atom`).
#[derive(Debug, Clone)]
struct Constraint {
    expr: LinExpr,
    strict: bool,
    /// Nonnegative multiplier per *currently asserted constraint slot* (the row
    /// index in the live constraint list at the time the feasibility check ran).
    mult: Vec<Rational>,
    /// The registered atom index this constraint came from.
    atom: usize,
    /// This constraint template's fixed row in the warm simplex tableau
    /// ([`SimplexEngine`]) and the bound asserting it imposes on that row.
    ///
    /// An order atom needs **one** row, not two: its `when_false` constraint is the
    /// exact negation of its `when_true` one, so the same slack `s = Σ aⱼ·xⱼ` serves
    /// both — `when_true` bounds it above, `when_false` below (Dutertre–de Moura
    /// §4). That is a 4× cut in tableau cells versus a row per polarity.
    ///
    /// `None` for a constraint that is not a registered template (the intermediate
    /// constraints Fourier–Motzkin derives, which the tableau never sees).
    row: Option<(usize, simplex::Rel, Rational)>,
    /// The **linear form** this constraint bounds, and the bound it imposes on
    /// it: `(form id, is an upper bound, the bound's value)`, with the bound
    /// strict exactly when [`Self::strict`] is (S4).
    ///
    /// Two constraints over the same linear functional up to positive scaling
    /// — `x + y ≤ 3` and `2x + 2y ≤ 7`, or an order atom's two polarities —
    /// share a form id, which is what makes "this asserted atom already entails
    /// that unassigned one" an O(1) comparison instead of a simplex probe.
    /// `None` for a constraint whose normalization overflowed, and for the
    /// intermediate constraints Fourier–Motzkin derives.
    form: Option<(usize, bool, Rational)>,
}

/// Outcome of an incremental feasibility check over the asserted constraints.
enum Feasibility {
    /// The asserted constraints are jointly feasible.
    Sat,
    /// Infeasible; the row indices (into the live constraint list) whose Farkas
    /// multiplier is nonzero — the constraints participating in the refutation.
    Unsat(Vec<usize>),
    /// Overflow or the size guard tripped: the check is inconclusive. Treated as
    /// feasible by the caller (never a wrong `unsat`).
    Unknown,
}

/// What [`LraTheory::cube_check`] concluded about one TOTAL cube (ADR-2125).
///
/// Distinct from [`Feasibility`] in exactly one way, and it is the reason this
/// type exists: `Feasibility::Unknown` is rendered as `Sat` by
/// [`TheorySolver::final_check`], because the online driver's model replay is
/// what gates its `sat` and answering `Unknown` there would be more conservative
/// than that route has ever been. The offline lazy-SMT loop has the opposite
/// need — an inconclusive warm check must FALL THROUGH to the cold decider that
/// would otherwise have run, and a verdict it could have produced must not be
/// lost to a shortcut. Folding the two into one token is what would lose it.
pub(crate) enum CubeVerdict {
    /// Jointly feasible, with a real witness over the theory's own symbols. The
    /// caller replays it against the ORIGINAL assertions; that replay, not this
    /// value, is what makes a `sat` trustworthy.
    Feasible(Model),
    /// Jointly infeasible. The payload is the conflict core — the distinct
    /// asserted atom literals carrying a nonzero, self-verified Farkas
    /// multiplier — which is the same shape, from the same certificate, that the
    /// cold route's `conflict_core` produces.
    Unsat(Vec<TheoryLit>),
    /// No answer from the warm engine: arithmetic declined, the pivot budget ran
    /// out, the cube named an atom this theory cannot represent, or the engine
    /// does not see the whole system. **Never** a verdict, and the caller must
    /// run the cold decider rather than treat it as either side.
    Decline,
}

/// A parsed real atom: its normalized constraints for each polarity. An order
/// atom (`<`, `<=`, `>`, `>=`) has exactly one constraint per polarity. An
/// equality atom asserted *true* is two `<=` constraints; asserted *false* it is
/// a disjunction (`a < b ∨ a > b`) which a single conjunctive theory cannot
/// represent — see [`LraTheory::assert`].
#[derive(Debug, Clone)]
enum AtomKind {
    /// An order atom: `when_true` when asserted true, `when_false` when asserted
    /// false (each a single normalized constraint).
    Order {
        when_true: Constraint,
        when_false: Constraint,
    },
    /// An equality atom: two `<=` constraints when asserted true; asserting it
    /// false is a disjunction the theory declines (a sound no-op).
    Equality { when_true: [Constraint; 2] },
    /// A non-LRA atom (BV / disequality / nonlinear / non-real): asserting it is a
    /// no-op, keeping atom indices aligned with the caller's numbering.
    Unsupported,
    /// ADR-2147: one STRICT half of a split disequality, registered mid-search
    /// by [`LraTheory::split_violated_disequalities`] — `e < c` or `e > c` for
    /// an equality atom `e = c` the search asserted FALSE while the feasible
    /// point sat exactly on the hyperplane.
    ///
    /// Asserting it true imposes `when_true`; asserting it **false imposes
    /// nothing**, and that is complete rather than lossy because the three
    /// trichotomy conflicts the theory raises (`{eq, lt}`, `{eq, gt}` from the
    /// form-bound crossing at `assert`; `{¬eq, ¬lt, ¬gt}` at `final_check`)
    /// leave `¬lt` entailed by whichever of `eq`/`gt` is true whenever the
    /// assignment is total. It rides the equality's OWN tableau row (`e ≤ c`
    /// for `lt`, `−e ≤ −c` for `gt`) at the strict relation, so no row is
    /// added mid-search and no row is ever bounded twice: the conflict fires at
    /// `assert`, before any `sync`. cvc5's `Constraint::split`
    /// (`constraint.cpp:1265`) is the model; z3 does the same split EAGERLY at
    /// internalization (`arith_eq_adapter.cpp:208-210`).
    Split { when_true: Constraint },
}

/// The warm general-simplex engine [`LraTheory`] decides feasibility with, plus the
/// bookkeeping that maps its rows back to atoms.
///
/// One tableau **row per constraint template** (`(atom, polarity slot)`) is built
/// once, at theory construction, over every registered atom — so asserting or
/// retracting an atom only moves that row's bound and a re-check warm-starts from
/// the previous basis. Contrast the Fourier–Motzkin core this replaces, which
/// re-eliminated every variable of the whole live system on *every* assert and is
/// doubly exponential in the variable count.
struct SimplexEngine {
    inner: simplex::Incremental,
    /// Row → the registered atom that owns it (the conflict-core map).
    row_atom: Vec<usize>,
    /// The `(row, rel, rhs)` bounds currently imposed, positionally aligned with
    /// [`LraTheory::live`] — the stack [`SimplexEngine::sync`] reconciles before
    /// every check.
    active: Vec<(usize, simplex::Rel, Rational)>,
    /// Whether each row currently carries a bound. A row holds **one** bound at a
    /// time, so this is the invariant guard: an attempt to bound an already-bounded
    /// row means the live system is not representable here and [`SimplexEngine::sync`]
    /// declines rather than silently dropping the earlier bound.
    row_bounded: Vec<bool>,
    /// Per row: the bound currently imposed on it, or `None`.
    ///
    /// [`SimplexEngine::row_bounded`] answers "is this row bounded"; this answers
    /// "with WHAT", which is the question [`SimplexEngine::sync_cube`] has to ask
    /// to move only what changed. The two are redundant on purpose: `row_bounded`
    /// is the O(1) invariant guard the prefix `sync` already relied on, and
    /// splitting them keeps that guard exactly as it was rather than re-deriving
    /// it from a richer structure a bug could make disagree with itself.
    row_bound: Vec<Option<(simplex::Rel, Rational)>>,
    /// Rows [`SimplexEngine::sync`] has retracted over this engine's whole life.
    /// Diagnostic only (S4): with a persistent bound stack this stays far below
    /// `checks × rows`, which is what distinguishes a warm reconciliation from a
    /// rebuild.
    sync_retractions: u64,
    /// Rows [`SimplexEngine::sync`] has (re-)asserted over its whole life.
    /// Diagnostic only (S4).
    sync_assertions: u64,
}

impl SimplexEngine {
    /// Brings the engine's bound stack in line with `live` (which the theory grows
    /// by `assert` and truncates by `pop`). Diverging suffixes are retracted and the
    /// remainder asserted, so the engine's state is a pure function of `live` — no
    /// hidden coupling to the order the theory happened to call things in.
    ///
    /// Returns `false` if any live constraint has no registered row, which would
    /// mean the engine does not see the whole live system — the caller must then
    /// **not** trust a refutation from it.
    fn sync(&mut self, live: &[Constraint]) -> bool {
        // The shared prefix must match on the WHOLE bound, not just the row: an
        // order atom's two polarities ride the same slack, so `pop` + re-assert at
        // the opposite value keeps the row index and changes only the relation.
        // Comparing row indices alone left the old bound in place — a stale-bound
        // wrong `unsat` (caught by `push_assert_pop_restores_feasibility`).
        let mut shared = 0usize;
        while shared < self.active.len()
            && shared < live.len()
            && live[shared].row == Some(self.active[shared])
        {
            shared += 1;
        }
        while self.active.len() > shared {
            let (row, _, _) = self
                .active
                .pop()
                .expect("non-empty above the shared prefix");
            self.inner.retract(row);
            self.row_bounded[row] = false;
            self.row_bound[row] = None;
            self.sync_retractions += 1;
        }
        for c in &live[shared..] {
            let Some((row, rel, rhs)) = c.row else {
                return false;
            };
            if self.row_bounded[row] {
                return false;
            }
            self.inner.assert_bound(row, rel, rhs);
            self.row_bounded[row] = true;
            self.row_bound[row] = Some((rel, rhs));
            self.active.push((row, rel, rhs));
            self.sync_assertions += 1;
        }
        true
    }

    /// Installs a whole cube by MOVING ONLY THE BOUNDS THAT CHANGED (ADR-2125).
    ///
    /// # Why [`SimplexEngine::sync`] is the wrong shape for a cube
    ///
    /// `sync` reconciles by SHARED PREFIX, which is exactly right for a DPLL(T)
    /// trail: the driver grows `live` by `assert` and truncates it by `pop`, so
    /// the divergence is always a suffix and the prefix test finds it in O(1)
    /// comparisons per shared entry.
    ///
    /// A cube is not a trail. Two consecutive cubes differ by a handful of
    /// literals anywhere in the atom order, so the shared prefix ends at the
    /// FIRST flip and everything after it is retracted and re-asserted. Measured
    /// on `QF_LRA/sc/sc-39.base.cvc.smt2` at 24 s: **1,133,095 retractions and
    /// 1,135,797 assertions over 632 checks** — about 1,793 bound moves per
    /// check against 2,702 atoms, i.e. the whole cube, every round. The warm
    /// basis removed 796 tableau builds and paid for them in reconciliation;
    /// `lra_rounds` fell from 796 to 633 in the same budget.
    ///
    /// # What this does instead
    ///
    /// Compares the bound each row SHOULD carry against the one it DOES
    /// ([`SimplexEngine::row_bound`]) and touches only the differences. That is
    /// z3's shape — it patches `m_columns_with_changed_bounds` and nothing else
    /// (`lar_solver.cpp:1280-1283`) — and with a measured 1.4 flipped literals
    /// per round it turns a four-figure count of bound moves into a single-digit
    /// one.
    ///
    /// `active` is still rebuilt POSITIONALLY against `live`, because that
    /// alignment is what [`SimplexEngine::live_indices`] and
    /// `LraTheory::rows_to_core` read a Farkas refutation through. Getting it
    /// wrong makes multiplier position `i` name some other atom: a wrong CORE,
    /// and so a blocking clause that rules out satisfiable assignments. The
    /// alignment is a `Vec` rebuild and costs no tableau work; only the bound
    /// moves are diffed.
    ///
    /// Returns `false`, having installed nothing new, if any live constraint has
    /// no registered row or two of them want the same row — the caller must then
    /// not trust a refutation, because the engine would not see the whole system.
    fn sync_cube(&mut self, live: &[Constraint]) -> bool {
        // Pass 1: what the cube wants, and the representability check. Done
        // BEFORE any mutation so a refusal leaves the engine exactly as it was
        // -- a half-installed cube would be a state no verdict describes.
        let mut next: Vec<(usize, simplex::Rel, Rational)> = Vec::with_capacity(live.len());
        for c in live {
            let Some((row, rel, rhs)) = c.row else {
                return false;
            };
            next.push((row, rel, rhs));
        }
        // A row holds ONE bound at a time. Two live constraints on one row is
        // the same condition the prefix `sync` refuses through `row_bounded`,
        // checked here over the target set rather than as it installs.
        let mut wanted: Vec<Option<(simplex::Rel, Rational)>> = vec![None; self.row_bound.len()];
        for &(row, rel, rhs) in &next {
            if row >= wanted.len() || wanted[row].is_some() {
                return false;
            }
            wanted[row] = Some((rel, rhs));
        }

        // Pass 2: retract what this cube does not want. Only rows the PREVIOUS
        // cube bounded can need it, so this walks `active` rather than every row
        // -- the difference is the cube's width against the tableau's.
        for &(row, _, _) in &self.active {
            if wanted[row].is_none() && self.row_bounded[row] {
                self.inner.retract(row);
                self.row_bounded[row] = false;
                self.row_bound[row] = None;
                self.sync_retractions += 1;
            }
        }

        // Pass 3: assert what changed. A row already carrying the identical
        // bound is skipped entirely: `assert_bound` would clamp its slack again
        // and the clamp is where the engine's value repair happens, so a
        // redundant one is not free.
        for &(row, rel, rhs) in &next {
            if self.row_bound[row] == Some((rel, rhs)) {
                continue;
            }
            self.inner.assert_bound(row, rel, rhs);
            self.row_bounded[row] = true;
            self.row_bound[row] = Some((rel, rhs));
            self.sync_assertions += 1;
        }

        self.active = next;
        true
    }

    /// Maps tableau row indices back to indices into `live` (the shape
    /// [`Feasibility::Unsat`] promises). Rows that are not currently bounded cannot
    /// appear in a verified certificate, so they are simply skipped.
    fn live_indices(&self, rows: &[usize]) -> Vec<usize> {
        let mut out = Vec::with_capacity(rows.len());
        for (index, &(row, _, _)) in self.active.iter().enumerate() {
            if rows.contains(&row) {
                out.push(index);
            }
        }
        out
    }
}

/// Online (incremental, backtrackable) `QF_LRA` theory solver over a stack of
/// asserted linear-real atoms. Implements [`TheorySolver`] so a `DPLL(T)` loop
/// drives it: the SAT search asserts atoms as its trail grows, backtracks in
/// lockstep via [`push`](TheorySolver::push) / [`pop`](TheorySolver::pop), and
/// learns the explained conflict on infeasibility.
///
/// Feasibility is re-decided on the **warm exact-rational simplex**
/// (`simplex::Incremental`) over the currently-asserted constraints —
/// Fourier–Motzkin survives only for instances whose dense tableau exceeds the
/// module's cell cap. On infeasibility the self-verified Farkas
/// multipliers name the participating atoms (the conflict core).
pub struct LraTheory {
    /// Per registered atom: how asserting it true/false translates to
    /// constraints, in the dense variable indexing.
    atoms: Vec<AtomKind>,
    /// Number of distinct real variables seen across all registered atoms.
    nvars: usize,
    /// The constraints currently asserted, each tagged with its source atom — the
    /// live constraint list Fourier–Motzkin runs over.
    live: Vec<Constraint>,
    /// Per atom index: the value it is currently asserted at (`None` if
    /// unassigned), so a re-assert of the same value is idempotent and a
    /// re-assert of the OPPOSITE value is a conflict, never an overwrite
    /// (ADR-2143).
    assigned: Vec<Option<bool>>,
    /// Atom indices assigned since the start, in order — the backtrack log for
    /// `assigned`.
    assigned_log: Vec<usize>,
    /// Backtrack trail: per [`push`](TheorySolver::push), the
    /// `(live, assigned_log)` lengths to restore on the matching
    /// [`pop`](TheorySolver::pop).
    trail: Vec<(usize, usize)>,
    /// The real symbols in dense-variable-index order — `builder_vars[i]` is the
    /// symbol of variable `i`. Lets [`LraTheory::real_model`] read a witness back
    /// over the original symbols (used by the online theory-combination path).
    vars: Vec<SymbolId>,
    /// Caller-owned absolute deadline for incremental feasibility, propagation,
    /// and model reconstruction. `None` preserves the original untimed behavior.
    deadline: Option<Instant>,
    /// The warm simplex engine — the feasibility decision procedure. `None` only
    /// when the dense tableau would exceed [`simplex::MAX_TABLEAU_CELLS`] or a
    /// template's right-hand side overflowed `i128`; the Fourier–Motzkin core then
    /// decides, exactly as before. Interior mutability because the tableau is
    /// *mutated* by a check (it warm-starts) while [`LraTheory::propagate`] and
    /// [`LraTheory::model`] hold only `&self`.
    simplex: Option<RefCell<SimplexEngine>>,
    /// Whether [`TheorySolver::assert`] defers the **complete** simplex
    /// feasibility decision to [`TheorySolver::final_check`] (ADR-1701,
    /// Dutertre–de Moura). Off by default, and deliberately so: the
    /// [`crate::uflra_online`] combination loop and the self-contained
    /// [`Dpll`] search below drive this theory with searches of their own that
    /// never call `final_check`, and would silently lose their per-assert
    /// completeness if this flipped globally. Only the `CdclT`-driven adapter
    /// ([`crate::lra_theory::check_qf_lra_online_cdclt`]) turns it on.
    deferred_final_check: bool,
    /// Per **linear form** (S4; see [`assign_forms`]), the tightest
    /// currently-asserted lower bound and the atom that imposed it. Maintained
    /// only in `deferred_final_check` mode: it is the O(1) partial check
    /// `assert` keeps once the complete decision has moved to `final_check`, and
    /// the source of the cheap bound-implication propagation.
    ///
    /// Indexed by form rather than by variable since S4. A single variable is
    /// the form with one coefficient, so this strictly extends what it held
    /// before; what it gains is every multi-variable atom, which is most of
    /// them.
    bound_lower: Vec<Option<FormBound>>,
    /// Per linear form, the tightest currently-asserted upper bound.
    bound_upper: Vec<Option<FormBound>>,
    /// One entry per [`Self::live`] constraint (in `deferred_final_check` mode):
    /// the bound slot that constraint overwrote, so `pop` restores the bound
    /// tables in lockstep with `live.truncate`.
    bound_log: Vec<Option<BoundUndo>>,
    /// Literals this theory has offered to the driver's propagation queue.
    /// Diagnostic only (S4) — the counter that answers "does `propagate` return
    /// anything for `LraTheory`?" with a number instead of a reading.
    propagations_offered: u64,
    /// The memory budget this construction was admitted under (ADR-1752), kept
    /// so the **Fourier–Motzkin fallback** can be bounded in bytes at the point
    /// it allocates. See [`solve`] for why an admission-time projection cannot
    /// do that job.
    budget_bytes: usize,
    /// The order atoms [`Self::propagate_bounds`] can ever emit: those at least
    /// one of whose two polarity forms is **also** bounded by some *other*
    /// atom. See [`propagatable_atoms`] for why restricting the scan to this
    /// list is exactly output-preserving rather than an approximation, and for
    /// the measurement it exists for (75% of a 24 s budget spent scanning, zero
    /// literals offered).
    propagatable: Vec<usize>,
    /// Conflicts [`Self::install_bounds`] found — the cheap partial check at
    /// `assert` time. Diagnostic only.
    assert_partial_conflicts: u64,
    /// [`Self::propagate_bounds`] calls, and the atoms they examined, summed
    /// over this theory's life. Clock-free, so a scan cost is readable as a
    /// count rather than inferred from a wall time a busy host moves.
    bound_scan_calls: u64,
    bound_scan_atoms: u64,
    /// Complete checks that answered `Conflict`, the literals summed over their
    /// cores, how many of those cores came from the `rows_to_core` widening
    /// fallback, and the live rows summed over every complete check.
    /// Diagnostic only; see [`TheoryEngineCounters`].
    final_check_conflicts: u64,
    final_check_core_literals: u64,
    final_check_core_widenings: u64,
    final_check_live_rows: u64,
    /// ADR-2122's implied-bound propagator. Inert unless
    /// `AXEYUM_LRA_BOUND_PROPAGATION` says otherwise; see [`ImpliedBounds`].
    implied: Option<Box<ImpliedBounds>>,
    /// ADR-2147: whether [`TheorySolver::final_check`] splits a violated
    /// disequality. Meaningful only with [`Self::deferred_final_check`]; see
    /// [`Self::with_diseq_split`].
    diseq_split: bool,
    /// ADR-2147: per split equality atom, the indices of its `lt` and `gt`
    /// halves. Keyed by the equality; an entry is written once and never
    /// removed, because the atoms it names are registered with the driver for
    /// the rest of the search.
    split_of: BTreeMap<usize, (usize, usize)>,
    /// ADR-2147: atoms registered by a split that the driver has not yet been
    /// told about. Drained by [`TheorySolver::take_new_atoms`].
    pending_new_atoms: usize,
    /// ADR-2147 counters; see [`TheoryEngineCounters`].
    diseq_splits: u64,
    diseq_split_conflicts: u64,
}

/// A bound on one linear form, currently asserted, with the atom that imposed
/// it — the state behind `assert`'s cheap partial check (ADR-1701, generalized
/// from a variable to a form by S4).
#[derive(Debug, Clone)]
struct FormBound {
    /// The bound's value: `f <= value` for an upper bound, `f >= value` for a
    /// lower one (strictly, when `strict`), with `f` the canonical form.
    value: Rational,
    strict: bool,
    /// The registered atom that imposed it.
    atom: usize,
}

/// What one live constraint changed in the bound tables, so `pop` can undo it.
#[derive(Debug, Clone)]
struct BoundUndo {
    form: usize,
    upper: bool,
    previous: Option<FormBound>,
}

/// A bound on one **problem variable** implied by the currently-asserted
/// constraints, with the asserted atoms whose conjunction implies it
/// (ADR-2122).
///
/// This is the quantity [`FormBound`] is not. A `FormBound` is a bound on a
/// canonical linear FORM, installed verbatim by the atom that asserts it, and
/// it entails another atom only when the two share a form. A `ColBound` is a
/// bound on a single VARIABLE, and it is what lets a bound asserted on one form
/// entail an atom over a completely different one — which is the whole of what
/// z3's `lp_bound_propagator` buys and the reason ADR-2111 measured 19 theory
/// propagations against 836,531 decisions.
#[derive(Debug, Clone)]
struct ColBound {
    /// `x ≤ value` for an upper bound, `x ≥ value` for a lower one.
    value: Rational,
    /// Whether the bound is strict (`<` / `>`), i.e. is a supremum the variable
    /// never attains rather than a maximum it can.
    strict: bool,
    /// The asserted atoms whose conjunction implies it — **ascending and
    /// deduplicated**, because it becomes the body of a learned clause and a
    /// clause's literal order is part of the determinism promise.
    why: Vec<usize>,
}

/// What one live constraint changed in the SEED column-bound tables, so `pop`
/// can undo it — the ADR-2122 sibling of [`BoundUndo`], kept positionally
/// aligned with [`LraTheory::live`] for the same reason and undone by the same
/// truncation.
#[derive(Debug, Clone)]
struct ColUndo {
    var: usize,
    upper: bool,
    previous: Option<ColBound>,
}

/// The ADR-2122 implied-bound state: a column-bound table over the problem
/// variables, the touched-variable filter that decides when a pass is worth
/// running, and the counters the lever is scored on.
///
/// # Why a column table and not the tableau's own rows
///
/// z3 propagates over the rows of its *current basis*
/// (`lar_solver::propagate_bounds_for_touched_rows`), which works there because
/// a single-variable atom `x ≤ 3` creates **no row at all** — `is_unit_var`
/// short-circuits and the atom becomes a column bound on `x`
/// (`theory_lra.cpp:807-809,856-857`). Ours makes one slack row per constraint
/// template, `x ≤ 3` included, so in this encoding **no problem variable ever
/// carries a bound** and a scan of the pristine rows derives nothing: every row
/// relates a bounded slack to unbounded problem variables.
///
/// This table supplies the missing half. An asserted UNIT constraint gives its
/// one variable a column bound directly (the *seed*); every asserted row then
/// bounds each of its variables from the others' column bounds (the *rounds*);
/// and an atom is entailed when the interval its own expression is confined to
/// lies entirely on one side of zero. That is z3's `bound_analyzer_on_row`
/// arithmetic over this engine's constraint templates rather than over its
/// basis, and it is basis-independent — so it does not depend on which pivots
/// the last feasibility check happened to make, which is a determinism
/// property the basis form would not have.
struct ImpliedBounds {
    /// What this instance does; see [`BoundPropagation`].
    mode: BoundPropagation,
    /// Per problem variable, the tightest bound an asserted UNIT constraint
    /// gives it, with the single atom that imposed it.
    seed_lower: Vec<Option<ColBound>>,
    seed_upper: Vec<Option<ColBound>>,
    /// One entry per [`LraTheory::live`] constraint: the seed slot it
    /// overwrote, so `pop` restores the table by truncation in lockstep with
    /// `live` — exactly as [`LraTheory::bound_log`] does for the form tables.
    seed_log: Vec<Option<ColUndo>>,
    /// Problem variables whose seed bound has moved since the last pass — the
    /// touched filter. An empty list means the same seeds would derive the same
    /// bounds and entail the same atoms, so the pass is provably output-empty
    /// and is skipped. This is the counterpart of z3's touched-row set
    /// (`lar_solver.h`), and the reason this scan is bounded by what CHANGED
    /// rather than by a per-call literal cap over a full rescan.
    dirty: Vec<usize>,
    /// Membership bit for [`Self::dirty`], so adding a variable is `O(1)`
    /// rather than a linear scan of a list that can hold every variable.
    dirty_mark: Vec<bool>,
    /// `var_atoms[v]` = the registered ORDER atoms at least one of whose
    /// polarity templates mentions variable `v`, ascending. Built once; this is
    /// what turns "which atoms could a moved bound on `v` newly entail" from a
    /// full atom scan into a lookup.
    var_atoms: Vec<Vec<usize>>,
    /// Scratch bound tables a pass derives into, on top of the seeds.
    ///
    /// Derived bounds are deliberately NOT persisted across an assert: they
    /// depend on other derived bounds, so undoing one on `pop` would mean
    /// undoing a dependency graph, and the repository's own rule is that a
    /// structure whose invalidation is hard to get right is where a wrong
    /// answer hides. Recomputing from the seeds is `O(asserted rows × rounds)`
    /// and runs only when the touched filter says something moved.
    lo: Vec<Option<ColBound>>,
    hi: Vec<Option<ColBound>>,
    /// Scratch slots written since the last reset, so a pass clears exactly
    /// what it wrote instead of walking all `nvars`.
    scratch_written: Vec<usize>,
    /// Membership bit for [`Self::scratch_written`].
    scratch_mark: Vec<bool>,
    /// Every problem variable that has EVER held a seed bound, ascending-ish
    /// and never removed (a pop can drop a seed, and the stale entry then
    /// simply finds `None` and does nothing).
    ///
    /// This exists because [`Self::reset_scratch`] runs once per pass and used
    /// to walk `0..nvars`. The ADR-2122 sizing run measured a median **140,606
    /// passes** against a median **1,706 variables** on this population, i.e.
    /// about 240 M slot reads to copy a handful of bounds -- the same order as
    /// the 252 M coefficient reads the row analysis itself does. Half the
    /// propagator's cost was the reset, and none of it was arithmetic.
    seeded: Vec<usize>,
    /// Membership bit for [`Self::seeded`].
    seeded_mark: Vec<bool>,
    /// Per atom, the pass number that last put it on the candidate list — an
    /// epoch stamp, so deduplicating candidates costs no allocation.
    cand_epoch: Vec<u64>,
    /// Bumped once per change to the ASSERTED set: every constraint `assert`
    /// pushes, and every `pop` that truncates. This is the touched filter's
    /// authority, and it is a counter rather than a dirty flag for one reason
    /// — a pop followed by an assert can leave `live` the same LENGTH with
    /// different CONTENT, and a length test would then read a stale scratch
    /// table as current.
    epoch: u64,
    /// The [`Self::epoch`] the scratch tables were last built at. Equal means
    /// nothing has changed and the pass would derive exactly what is already
    /// there.
    scratch_epoch: u64,
    /// Passes entered (the touched filter let them through).
    passes: u64,
    /// Tightening rounds run across every pass.
    rounds: u64,
    /// Column bounds installed across every pass, seeds included.
    derived: u64,
    /// Literals offered to the driver by this propagator.
    propagations: u64,
    /// Constraint coefficients the row analysis examined — the clock-free cost
    /// of the whole mechanism, so "what did propagation cost" is a count and
    /// not a wall time a busy host moves.
    row_cells: u64,
    /// Search DECISIONS on atoms this theory tracks, and how many of those were
    /// on an atom the column bounds ALREADY entailed (ADR-2122's ceiling).
    /// Populated in [`BoundPropagation::Probe`] and [`BoundPropagation::On`].
    decisions_seen: u64,
    decisions_implied: u64,
}

impl ImpliedBounds {
    /// Builds the state for a theory over `atoms` with `nvars` problem
    /// variables. `mode` decides whether anything is ever done with it.
    fn new(mode: BoundPropagation, nvars: usize, atoms: &[AtomKind]) -> Self {
        let mut var_atoms: Vec<Vec<usize>> = vec![Vec::new(); nvars];
        if mode != BoundPropagation::Off {
            for (index, atom) in atoms.iter().enumerate() {
                let AtomKind::Order {
                    when_true,
                    when_false,
                } = atom
                else {
                    // Only an ORDER atom is a propagation TARGET: an equality
                    // asserted false is a disjunction this theory declines, and
                    // an unsupported atom has no constraint at all. Both can
                    // still HOLD a bound, and both do so through `live`, which
                    // the seeding walks — so leaving them out of this index
                    // loses no derivation.
                    continue;
                };
                // The two polarity templates are exact negations, so they touch
                // the same variables; both are walked anyway rather than
                // assuming it, because an overflowed normalization can leave
                // one of them shaped differently from the other.
                for c in [when_true, when_false] {
                    for (&j, &coeff) in &c.expr.coeffs {
                        if coeff.is_zero() || j >= nvars {
                            continue;
                        }
                        // Atoms are walked in ascending index order, so the
                        // last entry is the only one that can repeat: one
                        // comparison deduplicates, and the list comes out
                        // ascending, which is what makes the candidate order
                        // reproducible.
                        if var_atoms[j].last().copied() != Some(index) {
                            var_atoms[j].push(index);
                        }
                    }
                }
            }
        }
        Self {
            mode,
            seed_lower: vec![None; nvars],
            seed_upper: vec![None; nvars],
            seed_log: Vec::new(),
            dirty: Vec::new(),
            dirty_mark: vec![false; nvars],
            var_atoms,
            lo: vec![None; nvars],
            hi: vec![None; nvars],
            scratch_written: Vec::new(),
            scratch_mark: vec![false; nvars],
            seeded: Vec::new(),
            seeded_mark: vec![false; nvars],
            cand_epoch: vec![u64::MAX; atoms.len()],
            epoch: 0,
            // Deliberately NOT `0`: a fresh theory has never built a scratch
            // table, and starting both at zero would make the very first pass
            // look like a repeat and skip it.
            scratch_epoch: u64::MAX,
            passes: 0,
            rounds: 0,
            derived: 0,
            propagations: 0,
            row_cells: 0,
            decisions_seen: 0,
            decisions_implied: 0,
        }
    }

    /// Whether this instance does anything at all.
    fn active(&self) -> bool {
        self.mode != BoundPropagation::Off
    }

    /// Records the seed bound `c` gives a problem variable, if it is a unit
    /// constraint and the bound is strictly tighter than what is held.
    ///
    /// Exactly one entry is pushed onto [`Self::seed_log`] per call, so the log
    /// stays positionally aligned with [`LraTheory::live`] and `pop` undoes it
    /// by truncation. A constraint that is not unit, whose arithmetic declined,
    /// or whose bound is not an improvement pushes `None` — a slot, not
    /// nothing, because the alignment is the undo.
    fn install_seed(&mut self, c: &Constraint) {
        if !self.active() {
            return;
        }
        // One bump per live constraint, tighter bound or not: the asserted set
        // changed, and the ROW analysis reads the whole asserted set, not only
        // the constraints that moved a seed.
        self.epoch = self.epoch.wrapping_add(1);
        let Some((var, upper, value, strict)) = unit_col_bound(c) else {
            self.seed_log.push(None);
            return;
        };
        if var >= self.seed_lower.len() {
            self.seed_log.push(None);
            return;
        }
        let current = if upper {
            self.seed_upper[var].as_ref()
        } else {
            self.seed_lower[var].as_ref()
        };
        if !tighter_col(&value, strict, current, upper) {
            self.seed_log.push(None);
            return;
        }
        let fresh = ColBound {
            value,
            strict,
            why: vec![c.atom],
        };
        let previous = if upper {
            self.seed_upper[var].replace(fresh)
        } else {
            self.seed_lower[var].replace(fresh)
        };
        self.seed_log.push(Some(ColUndo {
            var,
            upper,
            previous,
        }));
        if !self.seeded_mark[var] {
            self.seeded_mark[var] = true;
            self.seeded.push(var);
        }
        self.derived += 1;
        if !self.dirty_mark[var] {
            self.dirty_mark[var] = true;
            self.dirty.push(var);
        }
    }

    /// Undoes every seed change recorded at or above `live_len`.
    ///
    /// The touched list is deliberately NOT extended here. A pop only ever
    /// LOOSENS a bound, and a looser bound entails a subset of what the tighter
    /// one did, so no propagation can become available because of a pop. Adding
    /// the popped variables would buy a pass that is provably output-empty.
    fn undo(&mut self, live_len: usize) {
        if self.seed_log.len() > live_len {
            self.epoch = self.epoch.wrapping_add(1);
        }
        while self.seed_log.len() > live_len {
            let Some(entry) = self.seed_log.pop() else {
                continue;
            };
            let Some(undo) = entry else { continue };
            if undo.upper {
                self.seed_upper[undo.var] = undo.previous;
            } else {
                self.seed_lower[undo.var] = undo.previous;
            }
        }
    }

    /// Resets the scratch tables to the seeds, clearing exactly the slots the
    /// last pass wrote.
    fn reset_scratch(&mut self) {
        for &var in &self.scratch_written {
            self.lo[var] = None;
            self.hi[var] = None;
            self.scratch_mark[var] = false;
        }
        self.scratch_written.clear();
        // `seeded`, not `0..nvars`: only a variable that has held a seed bound
        // can contribute anything here, and the pass runs often enough that the
        // difference is half this mechanism's cost (see the field docs). A
        // STALE entry -- a variable whose seed a `pop` has since removed -- is
        // harmless: both slots read `None` and nothing is written.
        for index in 0..self.seeded.len() {
            let var = self.seeded[index];
            let mut written = false;
            if let Some(b) = &self.seed_lower[var] {
                self.lo[var] = Some(b.clone());
                written = true;
            }
            if let Some(b) = &self.seed_upper[var] {
                self.hi[var] = Some(b.clone());
                written = true;
            }
            if written {
                self.scratch_mark[var] = true;
                self.scratch_written.push(var);
            }
        }
    }

    /// Installs a derived bound into the scratch tables if it is strictly
    /// tighter, returning whether it was.
    fn install_derived(
        &mut self,
        var: usize,
        upper: bool,
        value: Rational,
        strict: bool,
        why: Vec<usize>,
    ) -> bool {
        let current = if upper {
            self.hi[var].as_ref()
        } else {
            self.lo[var].as_ref()
        };
        if !tighter_col(&value, strict, current, upper) {
            return false;
        }
        let fresh = ColBound { value, strict, why };
        if upper {
            self.hi[var] = Some(fresh);
        } else {
            self.lo[var] = Some(fresh);
        }
        if !self.scratch_mark[var] {
            self.scratch_mark[var] = true;
            self.scratch_written.push(var);
        }
        self.derived += 1;
        true
    }
}

/// The ADR-2122 state for a theory over `atoms`, or `None` when the lever is
/// `off` — which is the shipped default, so a default build allocates no table,
/// builds no `var_atoms` index, and takes no branch it did not take before.
fn implied_state(nvars: usize, atoms: &[AtomKind]) -> Option<Box<ImpliedBounds>> {
    let mode = bound_propagation_mode();
    if mode == BoundPropagation::Off {
        return None;
    }
    Some(Box::new(ImpliedBounds::new(mode, nvars, atoms)))
}

/// Whether `(value, strict)` is a strictly tighter bound than `current` on the
/// given side. Inconclusive arithmetic answers `false` — a bound not installed
/// costs completeness, never soundness.
fn tighter_col(value: &Rational, strict: bool, current: Option<&ColBound>, upper: bool) -> bool {
    let Some(cur) = current else { return true };
    let Some(ord) = value.checked_cmp(&cur.value) else {
        return false;
    };
    let better = if upper {
        ord == Ordering::Less
    } else {
        ord == Ordering::Greater
    };
    better || (ord == Ordering::Equal && strict && !cur.strict)
}

/// The column bound an asserted UNIT constraint gives its one variable:
/// `(variable, is an upper bound, value, strict)`.
///
/// `c` reads `Σ aⱼ·xⱼ + k ≤ 0` (`<` when strict). With one nonzero coefficient
/// `a` at `x`, that is `x ≤ −k/a` for `a > 0` and `x ≥ −k/a` for `a < 0` — the
/// division by a negative is what flips the side, and getting that backwards is
/// a wrong bound, which is why `a`'s sign is compared explicitly rather than
/// inferred from the value.
///
/// `None` when the constraint is not unit or the exact arithmetic declined.
fn unit_col_bound(c: &Constraint) -> Option<(usize, bool, Rational, bool)> {
    let mut nonzero = c.expr.coeffs.iter().filter(|(_, v)| !v.is_zero());
    let (&var, &coeff) = nonzero.next()?;
    if nonzero.next().is_some() {
        return None;
    }
    let upper = coeff.checked_cmp(&Rational::zero())? == Ordering::Greater;
    let value = c.expr.constant.checked_neg()?.checked_div(coeff)?;
    Some((var, upper, value, c.strict))
}

/// The supremum (`maximise`) or infimum of `expr` under the column bounds
/// `lo`/`hi`, the atoms justifying it appended to `why`, and whether the
/// extremum is **attained**.
///
/// `skip` names a variable to leave OUT of the sum — the one a row analysis is
/// deriving a bound FOR; `usize::MAX` skips nothing. The constant term is never
/// skipped: a row analysis needs `inf(rest + k)`, not `inf(rest)`.
///
/// `None` when a variable is unbounded on the side its sign needs, the exact
/// arithmetic declined, or the explanation grew past
/// [`MAX_IMPLIED_BOUND_EXPLANATION`]. All three are "no bound derived", which
/// costs completeness and never soundness.
fn extremum(
    expr: &LinExpr,
    lo: &[Option<ColBound>],
    hi: &[Option<ColBound>],
    maximise: bool,
    skip: usize,
    why: &mut Vec<usize>,
) -> Option<(Rational, bool)> {
    let zero = Rational::zero();
    let mut total = expr.constant;
    let mut attained = true;
    for (&j, &coeff) in &expr.coeffs {
        if j == skip || coeff.is_zero() {
            continue;
        }
        let positive = coeff.checked_cmp(&zero)? == Ordering::Greater;
        // Maximising takes the UPPER bound of a positively-signed term and the
        // LOWER bound of a negatively-signed one; minimising takes the other.
        let bound = if positive == maximise {
            hi.get(j)?.as_ref()?
        } else {
            lo.get(j)?.as_ref()?
        };
        total = total.checked_add(coeff.checked_mul(bound.value)?)?;
        if bound.strict {
            attained = false;
        }
        for &atom in &bound.why {
            if let Err(at) = why.binary_search(&atom) {
                why.insert(at, atom);
                if why.len() > MAX_IMPLIED_BOUND_EXPLANATION {
                    return None;
                }
            }
        }
    }
    Some((total, attained))
}

/// Whether the column bounds ENTAIL the constraint `c` (`expr ≤ 0`, strict when
/// `c.strict`), with the justifying atoms left in `why`.
///
/// Soundness in one line: `expr ≤ sup` holds at every point the bounds allow,
/// so `sup ≤ 0` gives `expr ≤ 0` everywhere. The strict cases are the two the
/// attainment flag exists for — `expr < 0` needs `sup < 0`, **or** `sup = 0`
/// with the supremum never reached; and `expr ≤ 0` is content with `sup = 0`
/// whether or not it is reached.
fn entails(
    c: &Constraint,
    lo: &[Option<ColBound>],
    hi: &[Option<ColBound>],
    why: &mut Vec<usize>,
) -> bool {
    let Some((sup, attained)) = extremum(&c.expr, lo, hi, true, usize::MAX, why) else {
        return false;
    };
    let Some(ord) = sup.checked_cmp(&Rational::zero()) else {
        return false;
    };
    match ord {
        Ordering::Less => true,
        Ordering::Equal => !c.strict || !attained,
        Ordering::Greater => false,
    }
}

/// One constraint template as a row the simplex can decide: `Σ aⱼ·xⱼ ⋈ −k`.
///
/// This is the bridge the explanation CHECKER needs. A propagation's
/// explanation is a claim — "these asserted literals imply this one" — and the
/// only way to check it without re-running the arithmetic that produced it is
/// to hand the reasons plus the propagated literal's NEGATION to the
/// feasibility engine and require `unsat`. That engine shares no code with
/// [`extremum`], so a sign error in one is not a sign error in the other.
fn sparse_row(c: &Constraint) -> Option<simplex::SparseConstraint> {
    let mut coeffs = Vec::new();
    for (&j, &v) in &c.expr.coeffs {
        if !v.is_zero() {
            coeffs.push((j, v));
        }
    }
    Some(simplex::SparseConstraint {
        coeffs,
        rel: if c.strict {
            simplex::Rel::Lt
        } else {
            simplex::Rel::Le
        },
        rhs: c.expr.constant.checked_neg()?,
    })
}

/// Why construction of an online LRA theory stopped before all atoms were
/// normalized. Both outcomes are conservative solver declines, never errors.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum LraTheoryBuildStop {
    Deadline,
    ResourceLimit,
    /// The construction's projected resident footprint exceeded its memory
    /// budget (ADR-1752). Carries the numbers so the refusal can state them:
    /// what it would have cost, what it was allowed, and the shape it got there
    /// with. A refusal that only says "too big" is what the flat atom cap gave,
    /// and it is why nobody could tell whether the cap was still load-bearing.
    MemoryBudget {
        estimated_bytes: usize,
        budget_bytes: usize,
        atoms: usize,
        vars: usize,
    },
}

impl LraTheory {
    /// Builds an online `LRA` theory over the given atom terms. Each `(< a b)` /
    /// `(<= a b)` / `(> a b)` / `(>= a b)` and each real `(= a b)` registers its
    /// normalized constraints; any other atom registers as a no-op so indices
    /// stay aligned with the caller's atom numbering.
    ///
    /// Variable indices are assigned in first-seen order over the atom terms,
    /// deterministically (a stable scan), so the dense indexing is reproducible.
    ///
    /// # Panics
    ///
    /// If a caller uses this low-level convenience constructor on an adversarial
    /// atom set that exceeds the deterministic normalization ceiling. Production
    /// solver routes use the crate-private `try_new_with_deadline` constructor
    /// and return `Unknown(ResourceLimit)` instead.
    #[must_use]
    pub fn new(arena: &TermArena, atom_terms: &[TermId]) -> Self {
        Self::try_new_with_deadline(arena, atom_terms, None)
            .expect("test-sized unbounded LRA theory construction exceeded its resource ceiling")
    }

    /// Builds the theory while honoring the absolute deadline and deterministic
    /// normalization ceilings. `None` means either conservative stop; callers that
    /// expose the reason use [`Self::try_new_with_deadline`].
    #[must_use]
    pub(crate) fn new_with_deadline(
        arena: &TermArena,
        atom_terms: &[TermId],
        deadline: Option<Instant>,
    ) -> Option<Self> {
        Self::try_new_with_deadline(arena, atom_terms, deadline).ok()
    }

    /// Resource-aware construction used by top-level solver routes that must
    /// distinguish a deterministic normalization ceiling from wall-clock expiry.
    pub(crate) fn try_new_with_deadline(
        arena: &TermArena,
        atom_terms: &[TermId],
        deadline: Option<Instant>,
    ) -> Result<Self, LraTheoryBuildStop> {
        Self::try_new_with_budget(arena, atom_terms, deadline, DEFAULT_ONLINE_LRA_BUDGET_BYTES)
    }

    /// The same construction under an explicit memory budget in bytes
    /// (ADR-1752). This is what replaced the flat `MAX_ONLINE_LRA_ATOMS = 1_024`
    /// admission cap: a count is the wrong currency, because the footprint is
    /// `atoms x variables-per-atom` and the count refused a wide-and-shallow
    /// query as readily as a narrow-and-deep one.
    ///
    /// The budget is enforced **incrementally**, from the builder's own
    /// deterministic coefficient counters, so the answer does not depend on
    /// machine speed or on what else the host is doing, and a query that is
    /// genuinely cheap is admitted however many atoms it has.
    pub(crate) fn try_new_with_budget(
        arena: &TermArena,
        atom_terms: &[TermId],
        deadline: Option<Instant>,
        budget_bytes: usize,
    ) -> Result<Self, LraTheoryBuildStop> {
        Self::try_new_with_budget_and_levers(
            arena,
            atom_terms,
            deadline,
            budget_bytes,
            LraOnlineLevers::from_env(),
        )
    }

    /// [`Self::try_new_with_budget`] with the ADR-2146 admission arm named by
    /// the caller instead of read from the environment.
    ///
    /// Only the admission half of `levers` is consumed here: the ADR-2147
    /// split is a property of the DEFERRED mode and is switched on beside it
    /// by [`Self::with_diseq_split`], because a split registers atoms the
    /// driver must poll for, and only the `CdclT`-driven adapter does.
    pub(crate) fn try_new_with_budget_and_levers(
        arena: &TermArena,
        atom_terms: &[TermId],
        deadline: Option<Instant>,
        budget_bytes: usize,
        levers: LraOnlineLevers,
    ) -> Result<Self, LraTheoryBuildStop> {
        let admission = if levers.admit_nonzeros {
            TableauAdmission::OnlineNonzeros
        } else {
            TableauAdmission::DenseCells
        };
        Self::try_new_with_budget_and_admission(
            arena,
            atom_terms,
            deadline,
            budget_bytes,
            admission,
        )
    }

    /// The same construction, admitting the tableau on the currency the caller
    /// names (ADR-2125). The online route asks [`TableauAdmission::DenseCells`]
    /// unless `AXEYUM_LRA_ADMIT_NONZEROS` is set (ADR-2146), in which case it
    /// asks [`TableauAdmission::OnlineNonzeros`]; the warm cube decider asks
    /// [`TableauAdmission::Nonzeros`].
    pub(crate) fn try_new_with_budget_and_admission(
        arena: &TermArena,
        atom_terms: &[TermId],
        deadline: Option<Instant>,
        budget_bytes: usize,
        admission: TableauAdmission,
    ) -> Result<Self, LraTheoryBuildStop> {
        let mut builder = AtomBuilder::with_deadline(deadline, budget_bytes);
        let mut atoms = Vec::with_capacity(atom_terms.len());
        for &term in atom_terms {
            if past_deadline(deadline) {
                return Err(LraTheoryBuildStop::Deadline);
            }
            atoms.push(builder.build(arena, term));
            if let Some(stop) = builder.stop {
                return Err(stop);
            }
            if past_deadline(deadline) {
                return Err(LraTheoryBuildStop::Deadline);
            }
        }
        let nvars = builder.vars.len();
        let count = atoms.len();
        // S4: forms are assigned BEFORE the tableau is built, because
        // `build_simplex_engine` can decline (an oversized tableau, an
        // overflowed right-hand side) and the cheap bound check must keep
        // working when it does.
        let forms = assign_forms(&mut atoms);
        let simplex = build_simplex_engine(&mut atoms, nvars, admission).map(RefCell::new);
        // THIS COMMENT DESCRIBED A GUARD THAT IS NOT HERE, and said so in the
        // present tense for long enough that ADR-2111's lane read it as live
        // code and had to `git log -S` to find out otherwise. Corrected rather
        // than deleted, because the history is the reason the atom screen in
        // `lra_theory.rs` still exists and a later reader needs it:
        //
        // `c615e835b` added a guard here refusing any system whose DENSE tableau
        // exceeded `MAX_TABLEAU_CELLS`, because removing the flat atom cap had
        // let `_sanfoundry_10_ground.i_6_3_3.bpl_13.smt2` go from a 0.82 s
        // decline at 121 MB to a 7.7 GB abort: when the tableau did not fit,
        // `LraTheory` fell back to Fourier-Motzkin, which is doubly exponential
        // and carried no memory bound at all.
        //
        // `6a37b934d` REMOVED that guard and replaced it, because it was
        // measured wrong in the other direction on the same 200-file sweep: it
        // also refused `TM/p5-driverlogNumeric_s9.smt2`, which Fourier-Motzkin
        // decides `unsat` in 0.18 s at 41 MB. Net 97 -> 97, one gain and one
        // loss. The right quantity was never the tableau: it is Fourier-Motzkin's
        // ENTRY cost, `n^2 * size_of::<Rational>()` for the `unit_vec`
        // multipliers `solve` hands every input constraint before a single
        // variable is eliminated, which `MAX_FM_CONSTRAINTS` (a per-STEP count)
        // says nothing whatever about.
        //
        // So the protection is real and lives where the allocation is made, not
        // here. What survives at this site is only the ordering note above: forms
        // are assigned BEFORE the tableau is built, because
        // `build_simplex_engine` can decline and the cheap bound check must keep
        // working when it does.
        // Order-preserving scan filter for `propagate_bounds`; see the field docs.
        let propagatable = propagatable_atoms(&atoms, forms);
        // ADR-2122's column-bound table, built BEFORE `atoms` is moved into the
        // struct because it indexes them.
        let implied = implied_state(nvars, &atoms);
        Ok(Self {
            atoms,
            nvars,
            live: Vec::new(),
            assigned: vec![None; count],
            assigned_log: Vec::new(),
            trail: Vec::new(),
            vars: builder.vars,
            deadline,
            simplex,
            deferred_final_check: false,
            bound_lower: vec![None; forms],
            bound_upper: vec![None; forms],
            bound_log: Vec::new(),
            budget_bytes,
            propagatable,
            propagations_offered: 0,
            assert_partial_conflicts: 0,
            bound_scan_calls: 0,
            bound_scan_atoms: 0,
            final_check_conflicts: 0,
            final_check_core_literals: 0,
            final_check_core_widenings: 0,
            final_check_live_rows: 0,
            implied,
            diseq_split: false,
            split_of: BTreeMap::new(),
            pending_new_atoms: 0,
            diseq_splits: 0,
            diseq_split_conflicts: 0,
        })
    }

    /// Whether feasibility is decided by the warm simplex rather than the
    /// Fourier–Motzkin fallback. Test-only: it exists so the rewiring cannot
    /// silently become inert (see
    /// `tests::ordinary_atom_sets_are_decided_by_the_warm_simplex`) — nothing in the
    /// solve path branches on it, because the fallback is a pure implementation
    /// detail of [`Self::feasibility`].
    #[cfg(test)]
    #[must_use]
    pub(crate) fn uses_simplex(&self) -> bool {
        self.simplex.is_some()
    }

    /// Bounds every Fourier–Motzkin pass performed by this incremental theory by
    /// the caller's absolute deadline.
    #[must_use]
    #[cfg(test)]
    pub(crate) fn with_deadline(mut self, deadline: Option<Instant>) -> Self {
        self.deadline = deadline;
        self
    }

    /// Turns on the ADR-1701 split: `assert` keeps only bound bookkeeping plus
    /// the O(1) bound-crossing check, and the **complete** simplex feasibility
    /// decision moves to [`TheorySolver::final_check`], which the `CdclT` driver
    /// calls once the Boolean assignment is total.
    ///
    /// Only a driver that calls `final_check` may enable this. Enabling it under
    /// a search that does not would drop the per-assert completeness this
    /// theory's `sat` side is otherwise argued from — which is why it is opt-in
    /// per instance rather than a property of the type.
    #[must_use]
    pub(crate) fn with_deferred_final_check(mut self) -> Self {
        self.deferred_final_check = true;
        self
    }

    /// ADR-2147: at a complete check whose feasible point violates an equality
    /// atom the search asserted FALSE, register the two strict halves of that
    /// equality as fresh atoms and let the SAT search split on them, instead of
    /// answering `Sat` with a model the replay gate will reject.
    ///
    /// Requires the deferred mode — a split is discovered at `final_check` and
    /// registers atoms through [`TheorySolver::take_new_atoms`], which only a
    /// driver that polls it (the native core under `CdcltLraTheory`) can act
    /// on. Under a driver that never polls, a registered pair sits unclaimed
    /// and the route behaves exactly as it does with the lever off: the model
    /// is built, fails to replay, and the verdict is `unknown`.
    ///
    /// # Panics
    ///
    /// If called before [`Self::with_deferred_final_check`]: the split's three
    /// conflicts are raised by the deferred mode's form-bound check, and a
    /// theory in the eager mode would instead reach `sync` with one row bounded
    /// twice.
    #[must_use]
    pub(crate) fn with_diseq_split(mut self, on: bool) -> Self {
        assert!(
            self.deferred_final_check || !on,
            "the disequality split needs the deferred final check; enable that first"
        );
        self.diseq_split = on;
        self
    }

    /// ADR-2147: whether the split lever is armed on this instance.
    #[cfg(test)]
    #[must_use]
    pub(crate) fn diseq_split_armed(&self) -> bool {
        self.diseq_split
    }

    /// ADR-2147: disequalities split so far, and trichotomy conflicts raised.
    #[cfg(test)]
    #[must_use]
    pub(crate) fn diseq_split_counts(&self) -> (u64, u64) {
        (self.diseq_splits, self.diseq_split_conflicts)
    }

    /// ADR-2147: evaluates `expr` at `point` in checked arithmetic; `None` on
    /// overflow, which the caller treats as "cannot tell" and does not split.
    fn eval_at(expr: &LinExpr, point: &[Rational]) -> Option<Rational> {
        let mut acc = expr.constant;
        for (&j, &a) in &expr.coeffs {
            if a.is_zero() {
                continue;
            }
            acc = acc.checked_add(a.checked_mul(*point.get(j)?)?)?;
        }
        Some(acc)
    }

    /// ADR-2147, the cvc5 shape (`splitDisequalities`,
    /// `theory_arith_private.cpp:4251-4286`): after the simplex has answered
    /// FEASIBLE, walk every equality atom currently asserted false, evaluate its
    /// functional at the materialized point, and for each one that sits
    /// EXACTLY on the hyperplane either
    ///
    /// * register its two strict halves as fresh atoms (once per equality,
    ///   ever), so the driver decides them and the next complete check runs
    ///   under `e < c` or `e > c`; or
    /// * if the halves already exist and the assignment set BOTH false, answer
    ///   the trichotomy conflict `{¬eq, ¬lt, ¬gt}` — every literal currently
    ///   asserted, so `¬(¬eq ∧ ¬lt ∧ ¬gt) = eq ∨ lt ∨ gt` is the clause the
    ///   driver learns, and it is an LRA tautology.
    ///
    /// Returns the conflict core when one was found. A registration alone
    /// returns `None`; the caller then answers `Sat`, and the native core polls
    /// [`TheorySolver::take_new_atoms`] before it believes a `Sat` that arrived
    /// with fresh atoms behind it.
    ///
    /// The point is read from the warm engine the check just ran on (`sync`ed
    /// to `live`, `Feasible`), so it is the same point [`Self::model`] will
    /// materialize for the replay. A disequality the point satisfies costs one
    /// evaluation and nothing else — the same relevancy the replay gate has.
    /// No engine (Fourier–Motzkin fallback) or a point outside `i128` means no
    /// split: the route then behaves as it did before this lever existed.
    fn split_violated_disequalities(&mut self) -> Option<Vec<TheoryLit>> {
        let point = {
            let cell = self.simplex.as_ref()?;
            let mut engine = cell.borrow_mut();
            // `feasibility` answers `Sat` for an EMPTY live system without
            // touching the engine, whose bounds may then still be a popped
            // scope's. Reconciling here is a no-op when the check just ran
            // (the shared prefix is the whole stack) and otherwise makes the
            // point the one `model` will materialize for the replay.
            if !engine.sync(&self.live) {
                return None;
            }
            engine.inner.point()?
        };
        let mut fresh: Vec<(usize, Constraint, Constraint)> = Vec::new();
        for (eq, kind) in self.atoms.iter().enumerate() {
            let AtomKind::Equality { when_true } = kind else {
                continue;
            };
            if self.assigned.get(eq).copied().flatten() != Some(false) {
                continue;
            }
            // `when_true[0]` is `e − c ≤ 0`; on the hyperplane it is exactly 0.
            let Some(value) = Self::eval_at(&when_true[0].expr, &point) else {
                continue;
            };
            if !value.is_zero() {
                continue; // the point already satisfies `e ≠ c`
            }
            if let Some((lt, gt)) = self.split_of.get(&eq).copied() {
                let lt_false = self.assigned.get(lt).copied().flatten() == Some(false);
                let gt_false = self.assigned.get(gt).copied().flatten() == Some(false);
                if lt_false && gt_false {
                    self.diseq_split_conflicts += 1;
                    return Some(vec![
                        TheoryLit {
                            atom: eq,
                            value: false,
                        },
                        TheoryLit {
                            atom: lt,
                            value: false,
                        },
                        TheoryLit {
                            atom: gt,
                            value: false,
                        },
                    ]);
                }
                // A half is true, so its strict bound is live and the engine's
                // point cannot sit on the hyperplane. Reaching here means the
                // check did not run on the live system (an `Unknown` the
                // caller mapped to `Sat`); nothing to learn from, and never a
                // conflict on a guess.
                continue;
            }
            // `e < c` rides row 0 (`e ≤ c`) at `<`; `e > c` rides row 1
            // (`−e ≤ −c`) at `<` on the negated functional. Same form ids, so
            // the form-bound crossing raises `{eq, lt}`, `{eq, gt}` and
            // `{lt, gt}` at `assert` with no simplex.
            let mut lt = when_true[0].clone();
            let mut gt = when_true[1].clone();
            lt.strict = true;
            gt.strict = true;
            lt.row = lt.row.map(|(row, _, rhs)| (row, simplex::Rel::Lt, rhs));
            gt.row = gt.row.map(|(row, _, rhs)| (row, simplex::Rel::Lt, rhs));
            fresh.push((eq, lt, gt));
        }
        for (eq, lt, gt) in fresh {
            let lt_index = self.atoms.len();
            let gt_index = lt_index + 1;
            self.atoms.push(AtomKind::Split { when_true: lt });
            self.atoms.push(AtomKind::Split { when_true: gt });
            self.assigned.push(None);
            self.assigned.push(None);
            self.split_of.insert(eq, (lt_index, gt_index));
            self.pending_new_atoms += 2;
            self.diseq_splits += 1;
        }
        None
    }

    /// Replaces the ADR-2122 propagator's mode, for tests.
    ///
    /// The shipped mode comes from a process-wide `OnceLock` over an
    /// environment variable, which is the right shape for a lever and the
    /// wrong shape for a test: one process cannot then exercise two modes, and
    /// a suite that sets the variable is a gate on one shell. This rebuilds the
    /// state instead, and must be called BEFORE any `assert`, because
    /// `seed_log` is positionally aligned with `live`.
    #[cfg(test)]
    #[must_use]
    fn with_bound_propagation(mut self, mode: BoundPropagation) -> Self {
        assert!(
            self.live.is_empty(),
            "the seed log is aligned with `live`; set the mode before asserting"
        );
        self.implied = if mode == BoundPropagation::Off {
            None
        } else {
            Some(Box::new(ImpliedBounds::new(mode, self.nvars, &self.atoms)))
        };
        self
    }

    /// The bound a constraint imposes on its **linear form**, read off the
    /// `form` slot [`assign_forms`] filled at construction: `(form id, is an
    /// upper bound, value, strict)`.
    ///
    /// This is the S4 generalization of the one-variable version it replaces.
    /// The old form asked `c.expr.coeffs.len() == 1` and so said nothing at all
    /// about a multi-variable atom — which is most of them, and is why
    /// `propagations_offered` read 79 across 6,571 final checks on
    /// `QF_LRA/2019-ezsmt/blending/1.smt2`. A one-variable constraint is just
    /// the special case whose form has a single coefficient, so nothing that
    /// propagated before stops propagating.
    fn form_bound(c: &Constraint) -> Option<(usize, bool, Rational, bool)> {
        let (form, upper, value) = c.form?;
        Some((form, upper, value, c.strict))
    }

    /// Whether `candidate` is strictly tighter than `current` on the same side.
    fn tighter(candidate: (&Rational, bool), current: &FormBound, upper: bool) -> Option<bool> {
        let ordering = candidate.0.checked_cmp(&current.value)?;
        let strictly_better = if upper {
            ordering == Ordering::Less
        } else {
            ordering == Ordering::Greater
        };
        Some(strictly_better || (ordering == Ordering::Equal && candidate.1 && !current.strict))
    }

    /// Installs the one-variable bounds of `added` (the constraints `assert`
    /// just pushed onto [`Self::live`]) and returns the two-literal conflict
    /// core if a bound now crosses its opposite (ADR-1701's cheap partial
    /// check).
    ///
    /// The core is `{the atom that imposed the crossing bound, the atom holding
    /// the opposite bound}` — exact and minimal by construction: two bounds on
    /// one variable that cross are infeasible on their own, so `¬(l₁ ∧ l₂)` is a
    /// valid theory lemma with no simplex run at all.
    ///
    /// One `bound_log` entry is appended per constraint, so the log stays
    /// positionally aligned with `live` and [`TheorySolver::pop`] can undo it by
    /// truncation.
    fn install_bounds(&mut self, first: usize) -> Option<Vec<TheoryLit>> {
        let mut conflict: Option<Vec<TheoryLit>> = None;
        for index in first..self.live.len() {
            // ADR-2122: one seed entry per live constraint, pushed FIRST and
            // unconditionally, so `seed_log` stays positionally aligned with
            // `live` whatever the form bookkeeping below decides. The two logs
            // are separate because they undo different tables, and a single
            // `continue` in the form path would otherwise skip the seed's slot
            // and silently shear the alignment `pop` relies on.
            if let Some(imp) = self.implied.as_mut() {
                imp.install_seed(&self.live[index]);
            }
            let Some((form, upper, value, strict)) = Self::form_bound(&self.live[index]) else {
                self.bound_log.push(None);
                continue;
            };
            let atom = self.live[index].atom;
            let current = if upper {
                &self.bound_upper[form]
            } else {
                &self.bound_lower[form]
            };
            let install = match current {
                None => true,
                Some(existing) => Self::tighter((&value, strict), existing, upper).unwrap_or(false),
            };
            if install {
                let previous = if upper {
                    self.bound_upper[form].replace(FormBound {
                        value,
                        strict,
                        atom,
                    })
                } else {
                    self.bound_lower[form].replace(FormBound {
                        value,
                        strict,
                        atom,
                    })
                };
                self.bound_log.push(Some(BoundUndo {
                    form,
                    upper,
                    previous,
                }));
            } else {
                self.bound_log.push(None);
            }
            if conflict.is_none() {
                conflict = self.bound_crossing(form);
                if conflict.is_some() {
                    self.assert_partial_conflicts += 1;
                }
            }
        }
        conflict
    }

    /// The two-literal core when linear form `form`'s lower and upper bounds
    /// cross, else `None`. Inconclusive arithmetic (an overflowed comparison)
    /// reports nothing — a missed conflict costs completeness, never soundness.
    ///
    /// Sound at a form exactly as it was at a variable: `f ≥ l` and `f ≤ u` with
    /// `l > u` is infeasible on those two literals alone, whatever `f` is.
    fn bound_crossing(&self, form: usize) -> Option<Vec<TheoryLit>> {
        let lower = self.bound_lower[form].as_ref()?;
        let upper = self.bound_upper[form].as_ref()?;
        let ordering = lower.value.checked_cmp(&upper.value)?;
        let crosses = ordering == Ordering::Greater
            || (ordering == Ordering::Equal && (lower.strict || upper.strict));
        if !crosses {
            return None;
        }
        let mut core = Vec::with_capacity(2);
        for atom in [lower.atom, upper.atom] {
            let Some(value) = self.assigned.get(atom).copied().flatten() else {
                // A bound whose atom is no longer asserted cannot appear in a
                // core; without both literals there is nothing to learn.
                return None;
            };
            if !core.iter().any(|l: &TheoryLit| l.atom == atom) {
                core.push(TheoryLit { atom, value });
            }
        }
        Some(core)
    }

    /// Undoes every bound change recorded at or above `live_len`, restoring the
    /// tables to the state that matches `live[..live_len]`.
    fn undo_bounds(&mut self, live_len: usize) {
        if let Some(imp) = self.implied.as_mut() {
            imp.undo(live_len);
        }
        while self.bound_log.len() > live_len {
            let Some(entry) = self.bound_log.pop() else {
                continue;
            };
            let Some(undo) = entry else { continue };
            if undo.upper {
                self.bound_upper[undo.form] = undo.previous;
            } else {
                self.bound_lower[undo.form] = undo.previous;
            }
        }
    }

    /// Cheap implied-bound propagation (ADR-1701, generalized by S4): an
    /// unassigned order atom whose *true* polarity bounds a linear form the
    /// tightest asserted bound on that **same form** already entails is
    /// propagated true, explained by the single atom holding that bound;
    /// symmetrically for its false polarity.
    ///
    /// This is the implication the bound tables already expose — one rational
    /// comparison per atom, no simplex probe and no tableau scan. Soundness is
    /// immediate and independent of what the form is: from `f ≤ u` and `u ≤ b`
    /// follows `f ≤ b`, so the lemma `¬(reason ∧ ¬entailed)` rests on the single
    /// asserted literal named in the explanation. Only genuinely-entailed
    /// literals are emitted: an inconclusive comparison yields nothing, which
    /// costs completeness and never soundness.
    ///
    /// # The budget, and why capping a call is free
    ///
    /// One call stops after [`MAX_BOUND_PROPAGATIONS_PER_CALL`] literals. The
    /// scan itself is already bounded — `atoms.len()` is capped at
    /// `MAX_ONLINE_LRA_ATOMS` (1,024) by the route that enables this mode — but
    /// the *reason* the emission cap costs nothing is structural: the driver
    /// runs propagation to a fixpoint, and an atom this call emitted is assigned
    /// by the time the next iteration runs, so a capped call defers work to the
    /// next iteration rather than discarding it. The cap therefore bounds the
    /// latency of one call without bounding what the fixpoint derives.
    fn propagate_bounds(&mut self, queue: &mut PropagationQueue) {
        let mut emitted = 0usize;
        self.bound_scan_calls += 1;
        // `propagatable` is the ascending subsequence of atom indices that can
        // emit at all (see [`propagatable_atoms`]), so this visits the same
        // atoms in the same order as the full `0..atoms.len()` scan it replaces,
        // minus ones the `held.atom == atom` guard would have rejected anyway.
        for index in 0..self.propagatable.len() {
            let atom = self.propagatable[index];
            if past_deadline(self.deadline) || emitted >= MAX_BOUND_PROPAGATIONS_PER_CALL {
                return;
            }
            self.bound_scan_atoms += 1;
            if self.assigned.get(atom).copied().flatten().is_some() {
                continue;
            }
            let AtomKind::Order {
                when_true,
                when_false,
            } = &self.atoms[atom]
            else {
                continue;
            };
            for (constraint, value) in [(when_true, true), (when_false, false)] {
                let Some((form, upper, bound, strict)) = Self::form_bound(constraint) else {
                    continue;
                };
                // `constraint` says `f ≤ bound` (or `f ≥ bound`) for its
                // canonical linear form `f`. It is entailed when the
                // already-asserted bound on the same side of the SAME form is at
                // least as tight.
                let held = if upper {
                    self.bound_upper[form].as_ref()
                } else {
                    self.bound_lower[form].as_ref()
                };
                let Some(held) = held else { continue };
                let Some(ordering) = held.value.checked_cmp(&bound) else {
                    continue;
                };
                let entailed = if upper {
                    ordering == Ordering::Less
                        || (ordering == Ordering::Equal && (held.strict || !strict))
                } else {
                    ordering == Ordering::Greater
                        || (ordering == Ordering::Equal && (held.strict || !strict))
                };
                if !entailed {
                    continue;
                }
                let Some(reason_value) = self.assigned.get(held.atom).copied().flatten() else {
                    continue;
                };
                if held.atom == atom {
                    continue;
                }
                let reason_atom = held.atom;
                queue.push_eager(
                    TheoryLit { atom, value },
                    vec![TheoryLit {
                        atom: reason_atom,
                        value: reason_value,
                    }],
                );
                self.propagations_offered += 1;
                emitted += 1;
                break;
            }
        }
    }

    /// ADR-2122's implied-bound pass: rebuild the scratch column bounds from
    /// the seeds, tighten them against the asserted rows, and offer the driver
    /// every unassigned atom the result entails.
    ///
    /// # What makes a propagation from here sound
    ///
    /// Every bound in the table is an implication from a set of ASSERTED
    /// literals, carried on the bound as [`ColBound::why`]: a seed bound is
    /// implied by the one constraint that gave it, and a derived bound by that
    /// row's atom together with the bounds the row's other variables held.
    /// [`entails`] then confines the candidate atom's own expression to an
    /// interval lying wholly on one side of zero, so the offered literal is a
    /// consequence of the union of those `why` sets and of nothing else. The
    /// explanation clause is `¬⋀why ∨ lit`, valid over ℝ.
    ///
    /// The claim is not left resting on that paragraph. In debug builds every
    /// offered literal is re-checked by
    /// [`Self::implied_propagation_is_valid`], which hands the reasons and the
    /// literal's NEGATION to the simplex and requires `unsat` — an engine that
    /// shares no arithmetic with [`extremum`], so a sign error here is not a
    /// sign error there.
    ///
    /// # What bounds the work
    ///
    /// The pass runs only when the asserted set has CHANGED since the last one
    /// ([`ImpliedBounds::epoch`]); z3 gates the same work on a touched-row set
    /// it clears after each pass (`lar_solver.h:283-304`). Within a pass:
    /// [`MAX_IMPLIED_BOUND_ROUNDS`] tightening rounds, rows longer than
    /// [`MAX_IMPLIED_BOUND_ROW_LENGTH`] skipped entirely (z3's
    /// `max_row_length_for_bound_propagation`, default 300,
    /// `lar_solver.h:114`), [`MAX_IMPLIED_BOUNDS_PER_PASS`] installs, and
    /// [`MAX_IMPLIED_BOUND_PROPAGATIONS_PER_CALL`] literals offered.
    // The pass is one decision procedure and reads as one: the rounds derive
    // the table the emission reads, and splitting them would put the scratch
    // tables' lifetime across a function boundary the borrow checker would then
    // need a second structure to express.
    #[allow(clippy::too_many_lines)]
    fn implied_bound_pass(&mut self, queue: &mut PropagationQueue) {
        // Disjoint-field borrows: `implied` mutably, the rest shared. Nothing
        // below may call a `&mut self` method, which is why the pass is one
        // function rather than a chain of helpers.
        let Some(imp) = self.implied.as_mut() else {
            return;
        };
        if !imp.active() || self.nvars == 0 || imp.epoch == imp.scratch_epoch {
            return;
        }
        if past_deadline(self.deadline) {
            return;
        }
        imp.passes += 1;
        imp.scratch_epoch = imp.epoch;
        let pass = imp.passes;
        imp.reset_scratch();

        // `changed` starts as the variables whose SEED moved since the last
        // pass and grows with every variable a round newly bounds; it is both
        // the tightening worklist's record and the emission candidate set.
        // `dirty_mark` is its membership bit, left set from `install_seed` and
        // cleared once at the end.
        let mut changed: Vec<usize> = std::mem::take(&mut imp.dirty);
        let mut budget = MAX_IMPLIED_BOUNDS_PER_PASS;
        for _ in 0..MAX_IMPLIED_BOUND_ROUNDS {
            if budget == 0 || past_deadline(self.deadline) {
                break;
            }
            imp.rounds += 1;
            let mut moved = false;
            for c in &self.live {
                let len = c.expr.coeffs.len();
                // A UNIT row is the seed table's own job and a zero-variable
                // row bounds nothing; a row past the length cap is refused
                // outright, because the per-variable derivation re-reads the
                // row and so costs O(len^2).
                if !(2..=MAX_IMPLIED_BOUND_ROW_LENGTH).contains(&len) {
                    continue;
                }
                imp.row_cells += len as u64;
                for (&j, &a) in &c.expr.coeffs {
                    if a.is_zero() || budget == 0 {
                        continue;
                    }
                    // `c` reads `a·xⱼ + rest ≤ 0`, so `a·xⱼ ≤ −rest` and
                    // therefore `a·xⱼ ≤ −inf(rest)`. The result is strict when
                    // the row is, and ALSO when the infimum is not attained:
                    // `rest > inf` then gives `−rest < −inf`.
                    let mut why: Vec<usize> = Vec::new();
                    let Some((inf, attained)) =
                        extremum(&c.expr, &imp.lo, &imp.hi, false, j, &mut why)
                    else {
                        continue;
                    };
                    let Some(sign) = a.checked_cmp(&Rational::zero()) else {
                        continue;
                    };
                    let Some(value) = inf.checked_neg().and_then(|r| r.checked_div(a)) else {
                        continue;
                    };
                    // Dividing by a NEGATIVE coefficient flips the side. Read
                    // off the sign rather than from the value, because a wrong
                    // side here is a wrong bound and a wrong bound is a wrong
                    // propagation.
                    let upper = sign == Ordering::Greater;
                    let strict = c.strict || !attained;
                    if let Err(at) = why.binary_search(&c.atom) {
                        why.insert(at, c.atom);
                        if why.len() > MAX_IMPLIED_BOUND_EXPLANATION {
                            continue;
                        }
                    }
                    if imp.install_derived(j, upper, value, strict, why) {
                        moved = true;
                        budget -= 1;
                        if !imp.dirty_mark[j] {
                            imp.dirty_mark[j] = true;
                            changed.push(j);
                        }
                    }
                }
            }
            if !moved {
                break;
            }
        }

        // Emission. `Probe` stops here: it has built exactly the same table and
        // will answer exactly the same entailment questions at
        // `note_decision`, but it offers nothing, so the search it is sizing is
        // the search that actually ran.
        if imp.mode == BoundPropagation::On {
            let mut emitted = 0usize;
            'outer: for &var in &changed {
                for k in 0..imp.var_atoms[var].len() {
                    if emitted >= MAX_IMPLIED_BOUND_PROPAGATIONS_PER_CALL
                        || past_deadline(self.deadline)
                    {
                        break 'outer;
                    }
                    let atom = imp.var_atoms[var][k];
                    // One epoch stamp per pass deduplicates the candidate list
                    // without allocating a set; `changed` is ascending only in
                    // its seed prefix, so a stamp is the honest form.
                    if imp.cand_epoch[atom] == pass {
                        continue;
                    }
                    imp.cand_epoch[atom] = pass;
                    if self.assigned[atom].is_some() {
                        continue;
                    }
                    let AtomKind::Order {
                        when_true,
                        when_false,
                    } = &self.atoms[atom]
                    else {
                        continue;
                    };
                    for (constraint, value) in [(when_true, true), (when_false, false)] {
                        let mut why: Vec<usize> = Vec::new();
                        if !entails(constraint, &imp.lo, &imp.hi, &mut why) {
                            continue;
                        }
                        // A literal explained by ITSELF is not an
                        // implication -- and this cannot happen, so it is
                        // ASSERTED rather than filtered. Every atom in `why`
                        // came from a bound installed by a LIVE constraint and
                        // is therefore assigned; `atom` reached this line only
                        // because it is NOT assigned.
                        //
                        // It was a `continue` until the mutation run said
                        // otherwise: deleting the guard left all 38 tests
                        // green, i.e. it was decoration, and decoration shaped
                        // like a soundness filter is worse than no filter at
                        // all -- it is a line a reader counts as protection.
                        // What is real here is the invariant, so the invariant
                        // is what is checked.
                        debug_assert!(
                            !why.contains(&atom),
                            "ADR-2122: atom {atom} is explained by itself; every \
                             reason atom must be asserted and this one is not"
                        );
                        let mut reason = Vec::with_capacity(why.len());
                        let mut usable = true;
                        for &r in &why {
                            let Some(v) = self.assigned.get(r).copied().flatten() else {
                                usable = false;
                                break;
                            };
                            reason.push(TheoryLit { atom: r, value: v });
                        }
                        if !usable || reason.is_empty() {
                            continue;
                        }
                        debug_assert!(
                            Self::implied_propagation_is_valid(
                                &self.atoms,
                                self.nvars,
                                atom,
                                value,
                                &reason,
                                self.deadline,
                            ) != Some(false),
                            "ADR-2122: the simplex refuted an implied-bound explanation \
                             for atom {atom}={value}: {reason:?}"
                        );
                        queue.push_eager(TheoryLit { atom, value }, reason);
                        imp.propagations += 1;
                        emitted += 1;
                        break;
                    }
                }
            }
        }

        for &var in &changed {
            imp.dirty_mark[var] = false;
        }
        changed.clear();
        imp.dirty = changed;
    }

    /// Re-checks one implied-bound propagation with the **simplex**:
    /// `Some(true)` when the reasons together with the NEGATION of the
    /// propagated literal are infeasible (so the explanation clause is a valid
    /// implication over ℝ), `Some(false)` when they are satisfiable (the
    /// explanation is WRONG), and `None` when the engine declined and the check
    /// is inconclusive.
    ///
    /// This is deliberately not a re-run of [`extremum`]. A checker that
    /// recomputes what the producer computed agrees with the producer's own
    /// sign errors — the shape this repository keeps being caught by — so the
    /// check goes through the general feasibility engine, which shares no
    /// arithmetic with the interval reasoning above and is itself gated by the
    /// Farkas self-check.
    fn implied_propagation_is_valid(
        atoms: &[AtomKind],
        nvars: usize,
        atom: usize,
        value: bool,
        reason: &[TheoryLit],
        deadline: Option<Instant>,
    ) -> Option<bool> {
        /// The constraint a registered atom imposes at the given polarity, or
        /// `None` when that polarity imposes none (an equality asserted false).
        fn template(atoms: &[AtomKind], atom: usize, value: bool) -> Option<&Constraint> {
            match (atoms.get(atom)?, value) {
                (
                    AtomKind::Order {
                        when_true,
                        when_false,
                    },
                    v,
                ) => Some(if v { when_true } else { when_false }),
                (AtomKind::Equality { when_true }, true) => Some(&when_true[0]),
                (AtomKind::Split { when_true }, true) => Some(when_true),
                (AtomKind::Equality { .. } | AtomKind::Split { .. }, false)
                | (AtomKind::Unsupported, _) => None,
            }
        }
        let mut rows = Vec::with_capacity(reason.len() + 2);
        for lit in reason {
            rows.push(sparse_row(template(atoms, lit.atom, lit.value)?)?);
            // An equality asserted true is TWO constraints; naming only the
            // first would check a weaker premise than the one that was used,
            // which is a check that can pass over a wrong explanation.
            if let Some(AtomKind::Equality { when_true }) = atoms.get(lit.atom)
                && lit.value
            {
                rows.push(sparse_row(&when_true[1])?);
            }
        }
        rows.push(sparse_row(template(atoms, atom, !value)?)?);
        if rows
            .iter()
            .any(|r| r.coeffs.iter().any(|&(j, _)| j >= nvars))
        {
            return None;
        }
        match simplex::feasible_within_sparse(nvars, &rows, deadline) {
            simplex::SimplexOutcome::Infeasible(_) => Some(true),
            simplex::SimplexOutcome::Feasible(_) => Some(false),
            simplex::SimplexOutcome::Unknown => None,
        }
    }

    /// A real witness for the currently-asserted constraints, over the original
    /// symbols, or `None` if the live system is infeasible / arithmetic overflowed.
    /// The crate-internal reader the online theory-combination path
    /// ([`crate::uflra_online`]) uses to build the `LRA` half of a combined model at
    /// a consistent leaf — the same reconstruction [`LraTheory::model`] performs, but
    /// keyed by the symbols the theory was built over (so the caller needs no separate
    /// variable list). Soundness rests on the caller replaying the assembled model
    /// against the original assertions.
    #[must_use]
    pub(crate) fn real_model(&self) -> Option<Model> {
        self.model(&self.vars)
    }

    /// Decides ONE total cube on the **warm** engine, reusing the tableau and the
    /// basis this instance already holds (ADR-2125).
    ///
    /// # What is warm and what is not
    ///
    /// The tableau structure — one row per constraint template, built once in
    /// [`Self::try_new_with_budget`] — is **never** rebuilt here, and the basis
    /// [`simplex::Incremental::check`] left behind on the previous cube is the
    /// basis this one resumes from. What moves is the set of ROW BOUNDS:
    /// [`SimplexEngine::sync`] retracts the bounds that diverge from the new cube
    /// and asserts the rest, which is Dutertre–de Moura's `assert`/`check` split
    /// and is what every reference does across a SAT backjump (z3 trails bounds
    /// only, `lar_core_solver::push` saving nothing but the strategy scalar and
    /// the column types, `lar_core_solver.h:123-130`; cvc5 gives its bound
    /// journal the SAT context and default-constructs the tableau without one,
    /// `theory_arith_private.cpp:117,122`).
    ///
    /// The offline lazy-SMT loop this serves previously built a fresh `Collector`
    /// and a fresh tableau for every cube — ADR-2111 measured
    /// `cube_simplex_calls=651` with `cube_matrices=0` on one file, 651 solves
    /// from scratch, one per SAT model.
    ///
    /// # Why the cube is installed WHOLE rather than by difference
    ///
    /// Two consecutive cubes differ by a handful of literals (ADR-2111 measured
    /// 1.1 to 4.2 flips against 265–1,736 atoms), so a difference-based install
    /// is tempting. It is not taken, because [`Self::live`] is the index space
    /// [`Self::rows_to_core`] reads a Farkas refutation through: a `live` list
    /// that was not rebuilt in a known order would make multiplier position `i`
    /// mean something different from atom `i`, which is a wrong CORE — a
    /// blocking clause ruling out satisfiable assignments — rather than a slow
    /// one. Rebuilding `live` is a `Vec` of small values and touches no tableau;
    /// `sync` then does the difference over the ROWS, where the cost actually is,
    /// and its shared-prefix test compares the whole bound rather than the row
    /// index, which is the guard `push_assert_pop_restores_feasibility` was
    /// written for.
    ///
    /// # Refusals, and why each is a `Decline` rather than a verdict
    ///
    /// * **No warm engine.** `simplex` is `None` when the tableau declined to
    ///   exist; the Fourier–Motzkin fallback behind it is a DIFFERENT engine, not
    ///   a cold version of this one, so answering from it would make an A/B of
    ///   this lever an A/B of two engines.
    /// * **An atom this theory does not represent** — [`AtomKind::Unsupported`],
    ///   or an equality asserted FALSE, which is a disjunction. Asserting neither
    ///   adds no constraint, so the system the engine would decide is strictly
    ///   WEAKER than the cube. A refutation of a weaker system is still sound,
    ///   but a `Feasible` on one is not a witness for the cube, and the two
    ///   cannot be told apart at the call site. Refused whole.
    ///
    /// Every other outcome is the engine's own, and `Unsat` carries only rows
    /// whose Farkas multiplier was self-verified before this function saw them.
    pub(crate) fn cube_check(&mut self, truths: &[bool]) -> CubeVerdict {
        if self.simplex.is_none() || truths.len() != self.atoms.len() {
            return CubeVerdict::Decline;
        }
        // Reset to a level-0 state. `assigned_log` is the authority for which
        // atoms carry a value, so it is drained rather than the whole `assigned`
        // vector being cleared: at 1,839 atoms the difference is the length of
        // the previous cube against the atom count, every round.
        while let Some(atom) = self.assigned_log.pop() {
            self.assigned[atom] = None;
        }
        self.live.clear();
        self.trail.clear();

        for (index, &value) in truths.iter().enumerate() {
            match (&self.atoms[index], value) {
                (AtomKind::Order { when_true, .. }, true) => {
                    let c = tag(when_true, index);
                    self.live.push(c);
                }
                (AtomKind::Order { when_false, .. }, false) => {
                    let c = tag(when_false, index);
                    self.live.push(c);
                }
                (AtomKind::Equality { when_true }, true) => {
                    self.live.push(tag(&when_true[0], index));
                    self.live.push(tag(&when_true[1], index));
                }
                // The shapes that add NOTHING, and so would leave the engine
                // deciding a weaker system than the cube. See the doc above. A
                // split atom never exists on this route (it is registered only
                // under the deferred mode), so it is refused rather than
                // reasoned about.
                (AtomKind::Equality { .. }, false)
                | (AtomKind::Unsupported | AtomKind::Split { .. }, _) => {
                    self.live.clear();
                    while let Some(atom) = self.assigned_log.pop() {
                        self.assigned[atom] = None;
                    }
                    return CubeVerdict::Decline;
                }
            }
            self.assigned[index] = Some(value);
            self.assigned_log.push(index);
        }

        match self.cube_feasibility() {
            Feasibility::Sat => self
                .real_model()
                .map_or(CubeVerdict::Decline, CubeVerdict::Feasible),
            Feasibility::Unsat(rows) => {
                let core = self.rows_to_core(&rows);
                if core.is_empty() {
                    // `rows_to_core` widens to the whole asserted set rather than
                    // returning nothing, so an empty core here means there was
                    // nothing asserted at all — a cube of zero representable
                    // atoms, which is not a refutation of anything.
                    return CubeVerdict::Decline;
                }
                CubeVerdict::Unsat(core)
            }
            Feasibility::Unknown => CubeVerdict::Decline,
        }
    }

    /// The theory the OFFLINE lazy-SMT loop drives its cubes on (ADR-2125), or
    /// the screen that refused it.
    ///
    /// Two things differ from [`Self::try_new_with_deadline`], and both are
    /// forced by a measurement rather than chosen:
    ///
    /// * **The tableau is admitted on NONZEROS.** See
    ///   [`simplex::Incremental::with_nonzero_admission`]: the dense-cell cap
    ///   refuses a 188 KB tableau on `sc-39.base.cvc.smt2` while the cold path
    ///   builds that same system 839 times uncapped, and with it the ADR-2125
    ///   lever measured `warm_cube_checks=0` in BOTH arms.
    /// * **The atom budget is the same.** It is NOT raised. [ADR-2045] raised
    ///   exactly this budget on exactly this population and got **21 rows
    ///   reaching the engine, 0 newly decided, and five NEW aborts**; repeating
    ///   that inside a lever whose question is a warm basis would answer a
    ///   different question with the same number.
    ///
    /// The error is returned rather than swallowed so the caller can record
    /// WHICH screen refused. A lever that declines silently is indistinguishable
    /// from one that ran and found nothing, which is the reading [ADR-2111] had
    /// to publish about its own inert arm.
    pub(crate) fn try_new_for_cubes(
        arena: &TermArena,
        atom_terms: &[TermId],
        deadline: Option<Instant>,
    ) -> Result<Self, LraTheoryBuildStop> {
        Self::try_new_with_budget_and_admission(
            arena,
            atom_terms,
            deadline,
            DEFAULT_ONLINE_LRA_BUDGET_BYTES,
            TableauAdmission::Nonzeros(simplex::MAX_WARM_CUBE_NONZEROS),
        )
    }

    /// [`Self::feasibility`] over a whole CUBE, reconciled by
    /// [`SimplexEngine::sync_cube`] rather than by shared prefix (ADR-2125).
    ///
    /// Identical to `feasibility` in every other respect, including the refusal
    /// to trust a refutation from an engine that does not see the whole live
    /// system. It does NOT fall back to Fourier–Motzkin when the warm engine is
    /// absent: `cube_check` has already refused that case, because deciding on a
    /// different engine would make an A/B of this lever an A/B of two engines.
    fn cube_feasibility(&self) -> Feasibility {
        if self.live.is_empty() {
            return Feasibility::Sat;
        }
        let Some(cell) = &self.simplex else {
            return Feasibility::Unknown;
        };
        let mut engine = cell.borrow_mut();
        // ADR-2132's attribution instrument. Clocked only when the lazy-SMT
        // counters are armed — one thread-local `bool` read otherwise — for the
        // reason `feasible_within_sparse` gives about the same hot path: this
        // runs once per cube and the route takes hundreds per second.
        //
        // The two halves are clocked SEPARATELY and filed by one call. A cube
        // this engine answers skips both a from-scratch simplex and a
        // `Collector` rebuild, and [ADR-2125] measured −9.2 % without being able
        // to say which of the two paid for it; `warm_cube_sync` is what keeping
        // the basis COSTS and `warm_cube_solve` is what re-solving from it
        // costs, so the saving can be attributed instead of asserted.
        let clocked = crate::lazy_smt_counters::enabled();
        let sync_started = clocked.then(Instant::now);
        let synced = engine.sync_cube(&self.live);
        let sync_elapsed = sync_started.map_or(Duration::ZERO, |t| t.elapsed());
        if !synced {
            // A refused sync still SPENT the reconciliation pass, and charging
            // it to nothing would make the field a measurement of the cubes that
            // happened to succeed. The solve half is genuinely zero here.
            if clocked {
                crate::lazy_smt_counters::record_warm_cube_time(sync_elapsed, Duration::ZERO);
            }
            return Feasibility::Unknown;
        }
        let solve_started = clocked.then(Instant::now);
        let status = engine.inner.check(self.deadline);
        if clocked {
            crate::lazy_smt_counters::record_warm_cube_time(
                sync_elapsed,
                solve_started.map_or(Duration::ZERO, |t| t.elapsed()),
            );
        }
        match status {
            simplex::Status::Feasible => Feasibility::Sat,
            simplex::Status::Infeasible(rows) => Feasibility::Unsat(engine.live_indices(&rows)),
            simplex::Status::Unknown => Feasibility::Unknown,
        }
    }

    /// Whether this instance decides on the warm simplex rather than the
    /// Fourier–Motzkin fallback (ADR-2125).
    ///
    /// Read at the offline loop's construction site so a warm cube decider that
    /// silently became a Fourier–Motzkin decider refuses to exist rather than
    /// answering from an engine the lever does not name.
    #[must_use]
    pub(crate) fn has_warm_engine(&self) -> bool {
        self.simplex.is_some()
    }

    /// Whether the warm engine's tableau invariant holds right now (ADR-2125);
    /// see [`simplex::Incremental::tableau_invariant_holds`] for the three
    /// answers and why `None` is not `true`.
    ///
    /// `None` also when there is no warm engine at all, which a caller must
    /// distinguish -- [`Self::has_warm_engine`] is the question that separates
    /// the two.
    #[cfg(test)]
    #[must_use]
    pub(crate) fn tableau_invariant_holds(&self) -> Option<bool> {
        self.simplex
            .as_ref()?
            .borrow()
            .inner
            .tableau_invariant_holds()
    }

    /// Rows the warm engine has retracted and (re-)asserted over its whole life,
    /// and the checks it has run (ADR-2125). Diagnostic only.
    ///
    /// `None` when there is no warm engine. Reported because "the tableau was
    /// never rebuilt" is otherwise not observable from outside this module: a
    /// `cold_restarts` that stays 0 across thousands of checks is what
    /// distinguishes a warm reconciliation from a rebuild wearing its name.
    #[must_use]
    pub(crate) fn warm_engine_churn(&self) -> Option<(u64, u64, u64, u64, u64)> {
        let cell = self.simplex.as_ref()?;
        let engine = cell.borrow();
        let counters = engine.inner.counters();
        Some((
            engine.sync_retractions,
            engine.sync_assertions,
            engine.inner.cold_restarts(),
            counters.fill_nnz_peak,
            counters.entry_nnz,
        ))
    }

    /// The engine counters behind [`TheorySolver::engine_counters`] (S4).
    /// Diagnostic only; `None` when this instance runs on Fourier–Motzkin
    /// because the warm engine declined to exist.
    #[must_use]
    pub(crate) fn engine_counters(&self) -> Option<TheoryEngineCounters> {
        let cell = self.simplex.as_ref()?;
        let engine = cell.borrow();
        Some(TheoryEngineCounters {
            simplex_pivots: engine.inner.pivots(),
            simplex_checks: engine.inner.checks(),
            simplex_cold_restarts: engine.inner.cold_restarts(),
            bound_retractions: engine.sync_retractions,
            bound_assertions: engine.sync_assertions,
            propagations: self.propagations_offered,
            simplex_rows: engine.inner.rows() as u64,
            simplex_columns: engine.inner.columns(),
            assert_partial_conflicts: self.assert_partial_conflicts,
            final_check_conflicts: self.final_check_conflicts,
            final_check_core_literals: self.final_check_core_literals,
            final_check_core_widenings: self.final_check_core_widenings,
            final_check_live_rows: self.final_check_live_rows,
            bound_scan_calls: self.bound_scan_calls,
            bound_scan_atoms: self.bound_scan_atoms,
            implied_bound_passes: self.implied.as_ref().map_or(0, |i| i.passes),
            implied_bound_rows_scanned: self.implied.as_ref().map_or(0, |i| i.row_cells),
            implied_bounds_derived: self.implied.as_ref().map_or(0, |i| i.derived),
            implied_bound_propagations: self.implied.as_ref().map_or(0, |i| i.propagations),
            decisions_on_tracked_atoms: self.implied.as_ref().map_or(0, |i| i.decisions_seen),
            decisions_on_implied_atoms: self.implied.as_ref().map_or(0, |i| i.decisions_implied),
            pivot_cells_written: engine.inner.counters().pivot_cells_written,
            pivot_rows_combined: engine.inner.counters().pivot_rows_combined,
            entering_scan_cells: engine.inner.counters().entering_scan_cells,
            leaving_scan_rows: engine.inner.counters().leaving_scan_rows,
            fill_nnz_sum: engine.inner.counters().fill_nnz_sum,
            fill_samples: engine.inner.counters().fill_samples,
            bland_fallbacks: engine.inner.counters().bland_fallbacks,
            farkas_certificates: engine.inner.counters().farkas_certificates,
            farkas_declined_basic_not_slack: engine
                .inner
                .counters()
                .farkas_declined_basic_not_slack,
            farkas_declined_nonbasic_problem_var: engine
                .inner
                .counters()
                .farkas_declined_nonbasic_problem_var,
            farkas_declined_self_check: engine.inner.counters().farkas_declined_self_check,
            diseq_splits: self.diseq_splits,
            diseq_split_conflicts: self.diseq_split_conflicts,
            fill_cap_declines: engine.inner.counters().fill_cap_declines,
        })
    }

    /// Whether atom `index` is an LRA order/equality atom this theory tracks.
    /// (`false` for a registered no-op, e.g. a BV or disequality atom.)
    #[must_use]
    pub fn tracks(&self, index: usize) -> bool {
        self.atoms
            .get(index)
            .is_some_and(|a| !matches!(a, AtomKind::Unsupported))
    }

    /// Re-decides feasibility of the live constraints on the **warm simplex**
    /// (P1.9 · T1.9.2), falling back to Fourier–Motzkin only when the engine
    /// declined to exist.
    ///
    /// The `Unsat` payload keeps its contract — indices into [`Self::live`] — so
    /// [`Self::rows_to_core`] is unchanged. Only rows carrying a **self-verified**
    /// Farkas multiplier are named; when the certificate could not be extracted and
    /// verified the payload is empty and `rows_to_core` widens to the full asserted
    /// set (sound, just coarser), exactly as it already did for a degenerate
    /// Fourier–Motzkin refutation.
    fn feasibility(&self) -> Feasibility {
        if self.live.is_empty() {
            return Feasibility::Sat;
        }
        if let Some(cell) = &self.simplex {
            let mut engine = cell.borrow_mut();
            if engine.sync(&self.live) {
                return match engine.inner.check(self.deadline) {
                    simplex::Status::Feasible => Feasibility::Sat,
                    simplex::Status::Infeasible(rows) => {
                        Feasibility::Unsat(engine.live_indices(&rows))
                    }
                    simplex::Status::Unknown => Feasibility::Unknown,
                };
            }
            // The engine does not see the whole live system; never trust a
            // refutation from a partial view.
            return Feasibility::Unknown;
        }
        solve(&self.live, self.nvars, self.deadline, self.budget_bytes)
    }

    /// Maps a set of live row indices (a Farkas-participating constraint subset)
    /// back to the distinct asserted atom literals behind them: the conflict core.
    fn rows_to_core(&mut self, rows: &[usize]) -> Vec<TheoryLit> {
        let mut seen: BTreeSet<usize> = BTreeSet::new();
        let mut core = Vec::new();
        for &row in rows {
            let Some(c) = self.live.get(row) else {
                continue;
            };
            if seen.insert(c.atom) {
                let value = self.assigned[c.atom].unwrap_or(true);
                core.push(TheoryLit {
                    atom: c.atom,
                    value,
                });
            }
        }
        // If, for any reason, the multipliers named no rows (should not happen for
        // a genuine refutation), fall back to the full set of currently-asserted
        // atoms — a sound, if coarse, conflict.
        if core.is_empty() {
            self.final_check_core_widenings += 1;
            for &atom in &self.assigned_log {
                if let Some(value) = self.assigned[atom] {
                    core.push(TheoryLit { atom, value });
                }
            }
        }
        core
    }

    /// Maps Farkas-participating row indices (into a *probe* constraint list that
    /// equals the live system plus appended negation constraint(s)) back to the
    /// **asserted-only** literals behind the refutation — explicitly excluding the
    /// probed atom, whose negation was added speculatively and is *not* asserted.
    ///
    /// This is the soundness anchor of [`LraTheory::propagate`]: the explanation a
    /// propagated literal carries must be exactly the currently-asserted literals
    /// (mirroring [`crate::euf_egraph::EufTheory`]'s `explain_*`), so the learned
    /// lemma `¬(reason ∧ ¬entailed)` is entailed by the asserted state alone.
    /// Returns `None` if the refutation rests on no asserted atom (then the probe
    /// is not a sound propagation under the *asserted* state — skip it).
    fn probe_core(
        &self,
        probe: &[Constraint],
        rows: &[usize],
        probe_atom: usize,
    ) -> Option<Vec<TheoryLit>> {
        let mut seen: BTreeSet<usize> = BTreeSet::new();
        let mut core = Vec::new();
        for &row in rows {
            let Some(c) = probe.get(row) else { continue };
            if c.atom == probe_atom {
                // The speculative negation row — never part of the asserted reason.
                continue;
            }
            // Only genuinely-asserted atoms may appear in the reason.
            let Some(value) = self.assigned.get(c.atom).copied().flatten() else {
                continue;
            };
            if seen.insert(c.atom) {
                core.push(TheoryLit {
                    atom: c.atom,
                    value,
                });
            }
        }
        if core.is_empty() {
            return None;
        }
        Some(core)
    }

    /// Builds a candidate model from a feasible live system: each real variable
    /// gets a satisfying rational, returned as a [`Model`] over the original
    /// symbols. Returns `None` if the system is (now) infeasible or arithmetic
    /// overflows — the caller then yields `Unknown`, never a wrong `sat`.
    ///
    /// Diagnostic (`AXEYUM_LRAMODELPROBE=1`): each `None` says WHICH of the five
    /// ways it failed. [ADR-2045] found 19 of 21 rows that reach this engine die
    /// at one string — *"online CDCL(T) LRA model did not replay (arithmetic
    /// outside the incremental engine)"* — and named that as the capability
    /// wall for the next lane. But that one string stands for **two structurally
    /// different failures** at its two call sites in `lra_theory.rs`: this
    /// function returning `None`, and a model that WAS built failing
    /// `replays()`. They demand opposite work — the first is reconstruction, the
    /// second is an encoding or skeleton-leaf gap — and the message cannot tell
    /// them apart. That is the same shape as ADR-2045's own `lra.rs:159`
    /// finding, one level down.
    ///
    /// `feasible-but-witness-out-of-i128` is the arm worth separating most: the
    /// system IS feasible and we decline anyway, because
    /// [`crate::simplex::Incremental::point`] narrows to `i128` and drops the
    /// whole vector if one coordinate does not fit. That is already tracked as
    /// roadmap item 2.3, so if this arm dominates, the "capability wall" is a
    /// known open item rather than new work.
    #[must_use]
    fn model(&self, builder_vars: &[SymbolId]) -> Option<Model> {
        let values = if let Some(cell) = &self.simplex {
            let mut engine = cell.borrow_mut();
            if !engine.sync(&self.live) {
                model_probe("sync-failed");
                return None;
            }
            match engine.inner.check(self.deadline) {
                simplex::Status::Feasible => {
                    let Some(point) = engine.inner.point() else {
                        // FEASIBLE, and still no witness. `point()` narrows to
                        // `i128` rationals and discards the WHOLE vector if any
                        // coordinate does not fit — the boundary `simplex.rs`
                        // pins as roadmap item 2.3. So this arm is a query that
                        // HAS a model we decline to report. [ADR-2055] measured
                        // it at 0 of 23 rows, so it is NOT what this division's
                        // wall is made of.
                        model_probe("feasible-but-witness-out-of-i128");
                        return None;
                    };
                    point
                }
                simplex::Status::Infeasible(_) => {
                    model_probe("live-system-infeasible");
                    return None;
                }
                simplex::Status::Unknown => {
                    model_probe("simplex-declined");
                    return None;
                }
            }
        } else {
            let Some(values) =
                solve_values(&self.live, self.nvars, self.deadline, self.budget_bytes)
            else {
                model_probe("fm-fallback-declined");
                return None;
            };
            values
        };
        // ADR-2147's sizing probe: how many equality atoms the search set
        // FALSE at the moment the witness is read out, against how many there
        // are, and how many of those the point violates. Read under
        // `AXEYUM_LRAMODELPROBE=1` only; the census this repairs counted the
        // same thing from a patched tree, and a shipped route should be able
        // to say it about itself.
        if model_probe_enabled() {
            let (mut equalities, mut asserted_false, mut violated) = (0u64, 0u64, 0u64);
            for (index, kind) in self.atoms.iter().enumerate() {
                let AtomKind::Equality { when_true } = kind else {
                    continue;
                };
                equalities += 1;
                if self.assigned.get(index).copied().flatten() == Some(false) {
                    asserted_false += 1;
                    if Self::eval_at(&when_true[0].expr, &values).is_some_and(Rational::is_zero) {
                        violated += 1;
                    }
                }
            }
            eprintln!(
                "; LRAMODELPROBE equalities={equalities} eq_asserted_false={asserted_false} \
                 diseq_violated_at_point={violated} splits={} split_conflicts={}",
                self.diseq_splits, self.diseq_split_conflicts
            );
        }
        let mut model = Model::new();
        for (index, &symbol) in builder_vars.iter().enumerate() {
            model.set(symbol, Value::Real(values[index]));
        }
        Some(model)
    }

    /// Sound `LRA` theory propagation by the **negation probe**: for each
    /// unassigned tracked order atom, speculatively impose the bound for the atom's
    /// *opposite* polarity on the live system, and re-decide. If
    /// that augmented system is infeasible, the atom is **entailed** at the tested
    /// polarity under the currently-asserted constraints — emit it as a
    /// [`TheoryProp`] whose `reason` is the **asserted-only** Farkas core (the
    /// probed negation excluded). A `DPLL(T)` loop can then assign the entailed
    /// literal without a decision.
    ///
    /// Only genuinely-entailed literals are emitted: an inconclusive probe
    /// (overflow / size guard, or no asserted atom in the core) yields nothing — a
    /// sound under-approximation that **never** fabricates a propagation. Equality
    /// atoms are skipped (their negation is a disjunction the conjunctive probe
    /// cannot represent — the same restriction [`TheorySolver::assert`] makes).
    #[must_use]
    pub fn propagate(&self) -> Vec<TheoryProp> {
        let mut out = Vec::new();
        for atom in 0..self.atoms.len() {
            if past_deadline(self.deadline) {
                break;
            }
            if self.assigned.get(atom).copied().flatten().is_some() {
                continue; // already decided by the search
            }
            let AtomKind::Order {
                when_true,
                when_false,
            } = &self.atoms[atom]
            else {
                continue; // equality-false is a disjunction; unsupported is a no-op
            };
            // Probe ¬atom (the `when_false` constraint): infeasible ⇒ atom entailed true.
            if let Some(reason) = self.probe_entails(when_false, atom) {
                out.push(TheoryProp {
                    lit: TheoryLit { atom, value: true },
                    reason,
                });
                continue;
            }
            // Probe atom (the `when_true` constraint): infeasible ⇒ ¬atom entailed.
            if let Some(reason) = self.probe_entails(when_true, atom) {
                out.push(TheoryProp {
                    lit: TheoryLit { atom, value: false },
                    reason,
                });
            }
        }
        out
    }

    /// Tests whether adding `probe_constraint` (the opposite polarity of atom
    /// `atom`) to the live system is infeasible. On infeasibility returns the
    /// asserted-only Farkas core (the entailment's explanation); otherwise `None`
    /// (feasible, inconclusive, or no asserted support — never a fabrication).
    fn probe_entails(&self, probe_constraint: &Constraint, atom: usize) -> Option<Vec<TheoryLit>> {
        if let Some(cell) = &self.simplex {
            let mut engine = cell.borrow_mut();
            let (row, rel, rhs) = probe_constraint.row?;
            if !engine.sync(&self.live) || engine.row_bounded[row] {
                return None;
            }
            // The probed atom is unassigned, so its row is not in `active`; bounding
            // it speculatively and retracting it afterwards leaves the engine's state
            // a pure function of `live` again.
            engine.inner.assert_bound(row, rel, rhs);
            let status = engine.inner.check(self.deadline);
            engine.inner.retract(row);
            let simplex::Status::Infeasible(rows) = status else {
                return None;
            };
            // Asserted-only explanation: the speculative row is excluded by
            // construction, and every other named row must belong to an atom the
            // search has actually assigned.
            let mut seen: BTreeSet<usize> = BTreeSet::new();
            let mut core = Vec::new();
            for &row in &rows {
                let owner = engine.row_atom[row];
                if owner == atom {
                    continue;
                }
                let Some(value) = self.assigned.get(owner).copied().flatten() else {
                    continue;
                };
                if seen.insert(owner) {
                    core.push(TheoryLit { atom: owner, value });
                }
            }
            return if core.is_empty() { None } else { Some(core) };
        }
        let mut probe = self.live.clone();
        probe.push(tag(probe_constraint, atom));
        match solve(&probe, self.nvars, self.deadline, self.budget_bytes) {
            Feasibility::Unsat(rows) => self.probe_core(&probe, &rows, atom),
            Feasibility::Sat | Feasibility::Unknown => None,
        }
    }
}

impl TheorySolver for LraTheory {
    /// Asserts atom `index` at `value`, pushing its constraint(s) and re-deciding
    /// feasibility. Returns the explained conflict (a Farkas-minimal subset of
    /// asserted atoms) on infeasibility.
    ///
    /// An equality atom asserted **false** is a disjunction the conjunctive
    /// theory cannot represent; rather than over- or under-constrain, the theory
    /// records the assignment but adds no constraint (a sound no-op — it never
    /// makes a feasible state infeasible, so it cannot cause a wrong `unsat`).
    ///
    /// THIS CASE ARISES, and the sentence that used to stand here said it did
    /// not. The offline [`check_qf_lra_online`] driver never abstracts a bare
    /// equality, but the CDCL(T) driver's `is_lra_atom` admits every real
    /// `Op::Eq`, so the SAT solver sets equality atoms either way: the
    /// LRA-MODEL-REPLAY census counted **371 of 776** equality atoms asserted
    /// false on `QF_LRA/sc/sc-25.base.cvc.smt2` and 11 pinned files losing
    /// their verdict to exactly this drop. Under the deferred mode with
    /// `with_diseq_split` the drop is repaired at `final_check` (ADR-2147);
    /// here it stays a no-op.
    fn assert(&mut self, index: usize, value: bool) -> Result<(), Vec<TheoryLit>> {
        match self.assigned.get(index).copied().flatten() {
            // Idempotent re-assert at the same value.
            Some(current) if current == value => return Ok(()),
            // ADR-2143: the opposite polarity is live at this or an enclosing
            // level — a conflict, and the core is that pair. Here `live` already
            // accumulated both constraints, so the feasibility check below DID
            // report the conflict; what went wrong was the bookkeeping: the
            // marker was overwritten and the index logged a second time, so the
            // driver's `pop` past the conflict set `assigned[index]` to `None`
            // while the outer constraint stayed in `live` — a stale marker that
            // idempotence, `propagate`'s skip list and the explanation walk all
            // read. Rejecting before touching any state keeps every log entry
            // a `None → Some` transition, which is what makes `pop` exact.
            Some(current) => {
                return Err(vec![
                    TheoryLit {
                        atom: index,
                        value: current,
                    },
                    TheoryLit { atom: index, value },
                ]);
            }
            None => {}
        }
        self.assigned[index] = Some(value);
        self.assigned_log.push(index);

        let added: Vec<Constraint> = match (&self.atoms[index], value) {
            // ADR-2147: a strict half imposes its bound when true, exactly as
            // an order atom does, and nothing when false (see `AtomKind::Split`
            // for why that is complete).
            (AtomKind::Order { when_true, .. } | AtomKind::Split { when_true }, true) => {
                vec![tag(when_true, index)]
            }
            (AtomKind::Order { when_false, .. }, false) => vec![tag(when_false, index)],
            (AtomKind::Equality { when_true }, true) => {
                vec![tag(&when_true[0], index), tag(&when_true[1], index)]
            }
            // Equality-false (disjunction) and unsupported atoms add nothing.
            (AtomKind::Equality { .. } | AtomKind::Split { .. }, false)
            | (AtomKind::Unsupported, _) => Vec::new(),
        };
        let first_new = self.live.len();
        for c in added {
            self.live.push(c);
        }

        if self.deferred_final_check {
            // ADR-1701: the cheap partial check only. Bound bookkeeping plus an
            // O(1) crossing test; the complete simplex decision runs once, in
            // `final_check`, at a total Boolean assignment.
            return match self.install_bounds(first_new) {
                Some(core) => Err(core),
                None => Ok(()),
            };
        }

        match self.feasibility() {
            Feasibility::Sat | Feasibility::Unknown => Ok(()),
            Feasibility::Unsat(rows) => Err(self.rows_to_core(&rows)),
        }
    }

    /// Saves a backtrack point: the current `(live, assigned_log)` lengths.
    fn push(&mut self) {
        self.trail.push((self.live.len(), self.assigned_log.len()));
    }

    /// Restores to the most recent [`push`](TheorySolver::push): drops every
    /// constraint and atom assignment added since.
    ///
    /// Exact because [`assert`](TheorySolver::assert) never overwrites a live
    /// marker (ADR-2143): every logged atom went `None → Some` at this level.
    fn pop(&mut self) {
        let Some((live_len, log_len)) = self.trail.pop() else {
            return;
        };
        // Unassign atoms recorded since the marker.
        while self.assigned_log.len() > log_len {
            let atom = self.assigned_log.pop().expect("log non-empty above marker");
            debug_assert!(
                self.assigned[atom].is_some(),
                "assigned_log entry for atom {atom} without a live assignment"
            );
            self.assigned[atom] = None;
        }
        if self.deferred_final_check {
            self.undo_bounds(live_len);
        }
        self.live.truncate(live_len);
    }

    fn propagate(&self) -> Vec<TheoryProp> {
        LraTheory::propagate(self)
    }

    /// The **complete** feasibility decision, deferred here from `assert` when
    /// this instance opted into the ADR-1701 split. A theory left in the
    /// eager mode answers `Sat` — it already decided every assert, so there is
    /// nothing left to check and the driver's behaviour is unchanged.
    ///
    /// An inconclusive check (`Feasibility::Unknown`: arithmetic overflow or a
    /// size guard) answers `Sat`, exactly as `assert` treated it before —
    /// "feasible, don't know" — and the caller's model replay against the
    /// original assertions remains what gates a `sat`. Answering `Unknown`
    /// here would be more conservative than the route has ever been and would
    /// lose files the replay decides.
    fn final_check(&mut self) -> FinalCheckOutcome {
        if !self.deferred_final_check {
            return FinalCheckOutcome::Sat;
        }
        self.final_check_live_rows += self.live.len() as u64;
        match self.feasibility() {
            // ADR-2147: a FEASIBLE system whose point violates a disequality is
            // not yet a model. `Unknown` is left alone: with no trustworthy
            // point there is nothing to split on, and the replay gate keeps
            // the verdict honest exactly as before.
            Feasibility::Sat if self.diseq_split => match self.split_violated_disequalities() {
                Some(core) => {
                    self.final_check_conflicts += 1;
                    self.final_check_core_literals += core.len() as u64;
                    FinalCheckOutcome::Conflict(TheoryExplanation::Eager(core))
                }
                None => FinalCheckOutcome::Sat,
            },
            Feasibility::Sat | Feasibility::Unknown => FinalCheckOutcome::Sat,
            Feasibility::Unsat(rows) => {
                let core = self.rows_to_core(&rows);
                if core.is_empty() {
                    return FinalCheckOutcome::Sat;
                }
                self.final_check_conflicts += 1;
                self.final_check_core_literals += core.len() as u64;
                FinalCheckOutcome::Conflict(TheoryExplanation::Eager(core))
            }
        }
    }

    /// In the deferred mode this is the cheap bound-implication propagation the
    /// bound tables already expose (ADR-1701); in the eager mode it is the
    /// existing negation probe, unchanged.
    fn propagate_into(&mut self, queue: &mut PropagationQueue) {
        if self.deferred_final_check {
            self.propagate_bounds(queue);
            // ADR-2122. Ordered AFTER the form-level scan deliberately: the two
            // derive different things (a form bound entails an atom over the
            // SAME form; a column bound entails one over any form that mentions
            // the variable), and running the cheaper, older one first keeps a
            // default build's trajectory byte-identical when the lever is off,
            // because the call below returns on its first line.
            self.implied_bound_pass(queue);
            return;
        }
        for prop in LraTheory::propagate(self) {
            queue.push_eager(prop.lit, prop.reason);
            self.propagations_offered += 1;
        }
    }

    fn engine_counters(&self) -> Option<TheoryEngineCounters> {
        LraTheory::engine_counters(self)
    }

    /// ADR-2147: the strict halves registered since the last poll, as
    /// consecutive atom indices from the previous atom count — the whole
    /// registration signal the driver needs.
    fn take_new_atoms(&mut self) -> usize {
        std::mem::take(&mut self.pending_new_atoms)
    }

    /// ADR-2122's ceiling, counted rather than estimated: of the decisions the
    /// search spends on atoms this theory tracks, how many were on an atom the
    /// column bounds ALREADY entailed — one the propagator would have supplied
    /// as a unit instead.
    ///
    /// The scratch table this reads is the one the last
    /// [`Self::implied_bound_pass`] built, and a pass runs whenever the
    /// asserted set changed, so at a decision — which the driver takes only
    /// after propagation has reached a fixpoint — it is current. It is
    /// deliberately a READ and not a recomputation: recomputing here would
    /// measure a table the search never had.
    ///
    /// This is an UNDER-count and says so. An atom whose entailment needed more
    /// than [`MAX_IMPLIED_BOUND_ROUNDS`] rounds, or whose explanation exceeded
    /// [`MAX_IMPLIED_BOUND_EXPLANATION`], is not counted, so the number is a
    /// floor on what propagation could have removed and never a ceiling on it.
    fn note_decision(&mut self, atom: usize, _value: bool) {
        let Some(imp) = self.implied.as_mut() else {
            return;
        };
        if !imp.active() {
            return;
        }
        let Some(AtomKind::Order {
            when_true,
            when_false,
        }) = self.atoms.get(atom)
        else {
            return;
        };
        imp.decisions_seen += 1;
        for constraint in [when_true, when_false] {
            let mut why: Vec<usize> = Vec::new();
            // The `why.contains` test is kept HERE, where the emission path
            // asserts the same invariant instead: this is a COUNTER, and a
            // counter that over-reports its own ceiling is a worse failure than
            // a redundant comparison. It costs one scan of a list capped at 16.
            if entails(constraint, &imp.lo, &imp.hi, &mut why) && !why.contains(&atom) {
                imp.decisions_implied += 1;
                return;
            }
        }
    }
}

/// The order atoms [`LraTheory::propagate_bounds`] can ever emit: those sharing
/// at least one polarity **form** with some *other* registered atom.
///
/// # Why this is exact, not a heuristic
///
/// `propagate_bounds` emits an atom only when the tightest currently-asserted
/// bound on one of that atom's two forms entails the atom's own threshold, and
/// it explains the emission by the atom that **imposed** that bound. A bound on
/// form `f` can only ever be installed from a live constraint whose template
/// carries `f`, i.e. by an atom that touches `f`. So if `f` is touched by one
/// atom alone, the only bound `f` can ever hold was imposed by that atom — and
/// the emission is then refused by the existing `held.atom == atom` guard.
/// Dropping such an atom from the scan therefore removes iterations that
/// provably emit nothing, in the same order, rather than trading completeness
/// for speed.
///
/// # The number this exists for
///
/// Measured on `QF_LRA/miplib/pp08a-1000.smt2` at a 24 s budget:
/// `theory_propagate` was **18.05 s of 24.03 s (75%)** and
/// `propagations_offered` was **0**. The scan visits every registered atom at
/// both polarities on every propagation call, and that file takes 1.9 M
/// decisions — so the loop overhead alone, not the rational comparison it
/// guards, spent three quarters of the budget producing nothing.
fn propagatable_atoms(atoms: &[AtomKind], forms: usize) -> Vec<usize> {
    /// Every form a registered atom's constraint templates bound.
    fn atom_forms(atom: &AtomKind, out: &mut Vec<usize>) {
        out.clear();
        let constraints: [&Constraint; 2] = match atom {
            AtomKind::Order {
                when_true,
                when_false,
            } => [when_true, when_false],
            AtomKind::Equality { when_true } => [&when_true[0], &when_true[1]],
            // Registered after this scan runs, so never seen here.
            AtomKind::Unsupported | AtomKind::Split { .. } => return,
        };
        for c in constraints {
            if let Some((form, _, _)) = c.form {
                out.push(form);
            }
        }
    }

    // `owner[f]` is the single atom seen touching form `f` so far; `shared[f]`
    // records that a second, DIFFERENT atom also touches it. An equality atom
    // contributes two templates of its own, which must not make its form look
    // shared — hence the comparison against the stored owner rather than a count.
    let mut owner: Vec<Option<usize>> = vec![None; forms];
    let mut shared: Vec<bool> = vec![false; forms];
    let mut scratch = Vec::with_capacity(2);
    for (index, atom) in atoms.iter().enumerate() {
        atom_forms(atom, &mut scratch);
        for &form in &scratch {
            match owner[form] {
                None => owner[form] = Some(index),
                Some(first) if first != index => shared[form] = true,
                Some(_) => {}
            }
        }
    }

    // Only `Order` atoms are propagation TARGETS (the scan skips every other
    // kind), but any kind can be the atom that HOLDS the entailing bound, which
    // is why `shared` above is computed over all of them.
    let mut out = Vec::new();
    for (index, atom) in atoms.iter().enumerate() {
        if !matches!(atom, AtomKind::Order { .. }) {
            continue;
        }
        atom_forms(atom, &mut scratch);
        if scratch.iter().any(|&form| shared[form]) {
            out.push(index);
        }
    }
    out
}

/// Assigns every constraint template of every registered atom the **linear form**
/// it bounds, mutating the templates in place so [`tag`] carries the form onto
/// each asserted copy; returns the number of distinct forms (S4).
///
/// A constraint is `Σ aⱼ·xⱼ + k {<,≤} 0`. Dividing through by the coefficient of
/// its lowest-indexed variable puts the *functional* into a canonical shape whose
/// leading coefficient is exactly `1`, and turns the constraint into a bound on
/// that shape: for a positive leading coefficient the direction is kept
/// (`f ≤ −k/a₀`, an upper bound), for a negative one it flips (`f ≥ −k/a₀`).
/// Two constraints share a form id exactly when they bound the same functional
/// up to positive scaling, which is what lets one entail the other by a single
/// rational comparison.
///
/// The key is the canonical coefficient vector as `(variable, numerator,
/// denominator)` triples in variable order. `Rational` keeps one representation
/// per value, so equal functionals produce equal keys; a `BTreeMap` keeps the id
/// assignment deterministic, which the determinism promise requires.
///
/// A constraint whose normalization overflows `i128` gets no form — it simply
/// never participates in the cheap check, exactly as a multi-variable constraint
/// never did before.
fn assign_forms(atoms: &mut [AtomKind]) -> usize {
    type FormKey = Vec<(usize, i128, i128)>;

    fn canonicalize(c: &mut Constraint, forms: &mut BTreeMap<FormKey, usize>) {
        let Some((&_lead_var, &lead)) = c.expr.coeffs.iter().find(|(_, a)| !a.is_zero()) else {
            // A constraint over no variable is `k {<,≤} 0`: a ground fact, not a
            // bound on anything, so it has no form.
            return;
        };
        let mut key: FormKey = Vec::with_capacity(c.expr.coeffs.len());
        for (&var, &a) in &c.expr.coeffs {
            if a.is_zero() {
                continue;
            }
            let Some(scaled) = a.checked_div(lead) else {
                return;
            };
            // `numerator()` PANICS on a promoted value. `checked_div` declines
            // rather than promoting (ADR-1702's `wide_*` opt-in is contained in
            // `simplex`), so this cannot fire today — but a form key is not worth
            // a panic if that ever changes, and a constraint with no form simply
            // does not take part in the cheap check.
            let (Some(num), Some(den)) = (scaled.checked_numerator(), scaled.checked_denominator())
            else {
                return;
            };
            key.push((var, num, den));
        }
        let Some(value) = c
            .expr
            .constant
            .checked_neg()
            .and_then(|n| n.checked_div(lead))
        else {
            return;
        };
        let Some(order) = lead.checked_cmp(&Rational::zero()) else {
            return;
        };
        let upper = order == Ordering::Greater;
        let next = forms.len();
        let id = *forms.entry(key).or_insert(next);
        c.form = Some((id, upper, value));
    }

    let mut forms: BTreeMap<FormKey, usize> = BTreeMap::new();
    for kind in atoms.iter_mut() {
        match kind {
            AtomKind::Order {
                when_true,
                when_false,
            } => {
                canonicalize(when_true, &mut forms);
                canonicalize(when_false, &mut forms);
            }
            AtomKind::Equality { when_true } => {
                canonicalize(&mut when_true[0], &mut forms);
                canonicalize(&mut when_true[1], &mut forms);
            }
            // A split atom is cloned from an equality's already-canonical
            // templates AFTER this pass, so it carries its form from there.
            AtomKind::Unsupported | AtomKind::Split { .. } => {}
        }
    }
    forms.len()
}

/// Assigns every constraint template of every registered atom a fixed tableau row
/// (mutating the templates in place so [`tag`] carries the row onto each asserted
/// copy) and builds the warm simplex over them.
///
/// Returns `None` — leaving the theory on Fourier–Motzkin, unchanged — when a
/// template's right-hand side overflows `i128` or the dense tableau would exceed
/// [`simplex::MAX_TABLEAU_CELLS`]. Both declines are structural and deterministic.
/// Which structural ceiling [`build_simplex_engine`] admits the tableau by
/// (ADR-2125).
///
/// Two currencies for one structure, and they disagree by three orders of
/// magnitude on a real file — see
/// [`simplex::Incremental::with_nonzero_admission`] for the measurement. An
/// enum rather than an `Option<usize>` so a call site states which question it
/// is asking instead of encoding it in the absence of a number.
#[derive(Debug, Clone, Copy)]
pub(crate) enum TableauAdmission {
    /// `m × (nvars+m)` against `simplex::MAX_TABLEAU_CELLS`. What the ONLINE
    /// engine uses, and what it keeps using: this lane does not move it.
    DenseCells,
    /// Stored nonzeros against a cap. What the ADR-2125 warm cube decider uses,
    /// because that is what the sparse tableau costs.
    Nonzeros(usize),
    /// ADR-2146: the ONLINE engine's admission under
    /// `AXEYUM_LRA_ADMIT_NONZEROS=1` — entry nonzeros against
    /// [`simplex::MAX_ONLINE_TABLEAU_NONZEROS`], rows against
    /// [`simplex::MAX_ONLINE_TABLEAU_ROWS`], and fill-in bounded at run time
    /// by [`simplex::MAX_TABLEAU_FILL_NONZEROS`]. See
    /// [`simplex::Incremental::with_online_admission`].
    OnlineNonzeros,
}

/// The two ADR-2146 / ADR-2147 levers of the online CDCL(T) `QF_LRA` route,
/// as VALUES rather than as environment reads, so one process can run every
/// arm (the ADR-2132 fixture shape: a lever memoised per process can be
/// compared against its other arms only if the arm is an argument).
///
/// The production caller is [`LraOnlineLevers::from_env`]; every other
/// constructor is a test or a fixture naming its arm explicitly.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct LraOnlineLevers {
    /// ADR-2146: admit the warm tableau on stored nonzeros
    /// (`TableauAdmission::OnlineNonzeros`) instead of dense cells.
    pub admit_nonzeros: bool,
    /// ADR-2147: split a violated disequality into its two strict halves
    /// instead of reporting a model that will not replay.
    pub diseq_split: bool,
}

impl LraOnlineLevers {
    /// The SHIPPED arms: the split ON (ADR-2147 accepted it on 5 + 4 stable
    /// gains against 0 losses over the pinned and held-out `QF_LRA` draws), the
    /// nonzero admission OFF (ADR-2146: inert at the shipped atom screen).
    #[must_use]
    pub const fn shipped() -> Self {
        Self {
            admit_nonzeros: false,
            diseq_split: true,
        }
    }

    /// Both levers OFF: the route as it was before ADR-2146 / ADR-2147 — the
    /// arm every A/B in those ADRs is a difference against, and the one whose
    /// `unknown` at the replay gate the soundness fixtures assert.
    #[must_use]
    pub const fn off() -> Self {
        Self {
            admit_nonzeros: false,
            diseq_split: false,
        }
    }

    /// The process-wide arms, read ONCE each from `AXEYUM_LRA_ADMIT_NONZEROS`
    /// and `AXEYUM_LRA_DISEQ_SPLIT`.
    #[must_use]
    pub fn from_env() -> Self {
        Self {
            admit_nonzeros: admit_nonzeros_lever(),
            diseq_split: diseq_split_lever(),
        }
    }
}

/// The spellings of a lever that SHIPS OFF: `1` and `on` (case-insensitive,
/// trimmed) arm it; **everything else, the empty string included, is OFF.** A
/// lever is the only difference between two arms of an A/B, so a typo must
/// produce the shipped route and not a third behaviour — the ADR-2125 rule,
/// kept here verbatim.
#[must_use]
pub(crate) fn parse_lever(value: Option<&str>) -> bool {
    matches!(
        value.map(|v| v.trim().to_ascii_lowercase()).as_deref(),
        Some("1" | "on")
    )
}

/// The spellings of a lever that SHIPS ON: `0` and `off` disarm it;
/// **everything else, unset and the empty string included, is ON** — the same
/// rule as [`parse_lever`] with the shipped route on the other side, so a typo
/// in an A/B still measures the shipped route and not a third behaviour.
#[must_use]
pub(crate) fn parse_lever_default_on(value: Option<&str>) -> bool {
    !matches!(
        value.map(|v| v.trim().to_ascii_lowercase()).as_deref(),
        Some("0" | "off")
    )
}

/// Lever (`AXEYUM_LRA_ADMIT_NONZEROS`, ADR-2146): admit the online engine's
/// warm tableau on stored nonzeros rather than on `m × (nvars+m)` dense cells.
///
/// Read once into a `OnceLock`, so a process answers one way for its whole
/// life and a mid-run change cannot produce two halves of one measurement.
fn admit_nonzeros_lever() -> bool {
    /// The lever's environment variable, and the `config_registry` entry's name.
    const AXEYUM_LRA_ADMIT_NONZEROS: &str = "AXEYUM_LRA_ADMIT_NONZEROS";
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| {
        crate::config_registry::note_consulted(
            "crates/axeyum-solver/src/lra_online.rs::AXEYUM_LRA_ADMIT_NONZEROS",
        );
        parse_lever(std::env::var(AXEYUM_LRA_ADMIT_NONZEROS).ok().as_deref())
    })
}

/// Lever (`AXEYUM_LRA_DISEQ_SPLIT`, ADR-2147): turn a disequality the
/// candidate model violates into a case split the SAT search does, instead of
/// an `unknown`. Read once, as above. **Ships ON** (`0` | `off` disarms it):
/// the A/B was 5 stable gains on the pinned `QF_LRA` 200, 4 on the held-out
/// 200 and 2 on `QF_UFLRA`, against 0 losses, 0 flips, 0 `:status`
/// disagreements and 0 aborts, with `QF_IDL` / `QF_RDL` unmoved.
fn diseq_split_lever() -> bool {
    /// The lever's environment variable, and the `config_registry` entry's name.
    const AXEYUM_LRA_DISEQ_SPLIT: &str = "AXEYUM_LRA_DISEQ_SPLIT";
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| {
        crate::config_registry::note_consulted(
            "crates/axeyum-solver/src/lra_online.rs::AXEYUM_LRA_DISEQ_SPLIT",
        );
        parse_lever_default_on(std::env::var(AXEYUM_LRA_DISEQ_SPLIT).ok().as_deref())
    })
}

fn build_simplex_engine(
    atoms: &mut [AtomKind],
    nvars: usize,
    admission: TableauAdmission,
) -> Option<SimplexEngine> {
    /// Opens a fresh row for `c` and records the **upper** bound asserting it
    /// imposes: `expr {<,≤} 0` with `expr = Σ aⱼ·xⱼ + k` is the row `Σ aⱼ·xⱼ {<,≤} −k`.
    fn open_row(
        c: &mut Constraint,
        atom: usize,
        rows: &mut Vec<Vec<(usize, Rational)>>,
        owners: &mut Vec<usize>,
    ) -> Option<()> {
        let rhs = c.expr.constant.checked_neg()?;
        let rel = if c.strict {
            simplex::Rel::Lt
        } else {
            simplex::Rel::Le
        };
        c.row = Some((rows.len(), rel, rhs));
        rows.push(
            c.expr
                .coeffs
                .iter()
                .filter(|(_, a)| !a.is_zero())
                .map(|(&j, &a)| (j, a))
                .collect(),
        );
        owners.push(atom);
        Some(())
    }

    let mut rows_sparse: Vec<Vec<(usize, Rational)>> = Vec::new();
    let mut row_atom: Vec<usize> = Vec::new();

    for (atom, kind) in atoms.iter_mut().enumerate() {
        match kind {
            AtomKind::Order {
                when_true,
                when_false,
            } => {
                open_row(when_true, atom, &mut rows_sparse, &mut row_atom)?;
                let (row, _, rhs) = when_true.row.expect("just opened");
                // `when_false` is the exact negation of `when_true`, so it rides the
                // SAME slack as a *lower* bound at the same rhs:
                //   −(Σ aⱼ·xⱼ + k) {<,≤} 0  ⇔  Σ aⱼ·xⱼ {>,≥} −k.
                // Verified, not assumed — if the normalizer ever produced something
                // else, `when_false` simply gets its own row and nothing is lost.
                if negates(&when_true.expr, &when_false.expr) {
                    let rel = if when_false.strict {
                        simplex::Rel::Gt
                    } else {
                        simplex::Rel::Ge
                    };
                    when_false.row = Some((row, rel, rhs));
                } else {
                    open_row(when_false, atom, &mut rows_sparse, &mut row_atom)?;
                }
            }
            AtomKind::Equality { when_true } => {
                // `a = b` is `a − b ≤ 0 ∧ b − a ≤ 0` — BOTH go live at once, so they
                // need separate rows: a tableau row holds one bound at a time, and
                // the sharing trick above works only because an order atom's two
                // polarities are mutually exclusive.
                open_row(&mut when_true[0], atom, &mut rows_sparse, &mut row_atom)?;
                open_row(&mut when_true[1], atom, &mut rows_sparse, &mut row_atom)?;
            }
            // A split atom is registered AFTER the tableau exists and rides
            // its equality's rows; construction never sees one.
            AtomKind::Unsupported | AtomKind::Split { .. } => {}
        }
    }
    if rows_sparse.is_empty() {
        return None;
    }
    let inner = match admission {
        TableauAdmission::DenseCells => simplex::Incremental::new(nvars, rows_sparse)?,
        TableauAdmission::Nonzeros(max) => {
            simplex::Incremental::with_nonzero_admission(nvars, rows_sparse, max)?
        }
        TableauAdmission::OnlineNonzeros => {
            simplex::Incremental::with_online_admission(nvars, rows_sparse)?
        }
    };
    debug_assert_eq!(inner.rows(), row_atom.len());
    let row_bounded = vec![false; row_atom.len()];
    let row_bound = vec![None; row_atom.len()];
    Some(SimplexEngine {
        inner,
        row_atom,
        active: Vec::new(),
        row_bounded,
        row_bound,
        sync_retractions: 0,
        sync_assertions: 0,
    })
}

/// Whether `b` is exactly `−a` on the *variable* coefficients (the constants are
/// handled by the shared right-hand side).
fn negates(a: &LinExpr, b: &LinExpr) -> bool {
    let nonzero = |e: &LinExpr| e.coeffs.iter().filter(|(_, c)| !c.is_zero()).count();
    if nonzero(a) != nonzero(b) {
        return false;
    }
    a.coeffs.iter().all(|(&i, &c)| {
        c.is_zero()
            || c.checked_neg()
                .is_some_and(|neg| b.coeff(i).checked_cmp(&neg) == Some(core::cmp::Ordering::Equal))
    })
}

/// Attaches an empty `mult` (seeded by [`solve`] once the live row count is known)
/// and the source `atom` to a template constraint.
fn tag(template: &Constraint, atom: usize) -> Constraint {
    Constraint {
        expr: template.expr.clone(),
        strict: template.strict,
        mult: Vec::new(),
        atom,
        row: template.row,
        form: template.form,
    }
}

/// Builds the dense-indexed atom translations and tracks the variable order.
///
/// These ceilings bound adversarial shared/nested sums before the builder can
/// retain a quadratic number of dense coefficient maps. They count deterministic
/// semantic work, so the same term graph is admitted or refused independently of
/// machine speed.
const MAX_LRA_NORMALIZATION_NODES: usize = 1_000_000;
const MAX_LRA_COEFFICIENT_WORK: usize = 4_000_000;
const MAX_LRA_CACHED_COEFFICIENTS: usize = 262_144;

/// Resident bytes one retained linear-form coefficient costs (ADR-1752).
///
/// # Where this number comes from, and what it is NOT
///
/// It is a **structural accounting**, not a division of a measured peak RSS by a
/// coefficient count — and the distinction matters, because a peak RSS on a real
/// benchmark is dominated by things that are not this: measured on `s7`,
/// `QF_LRA/sc/sc-11.base.cvc.smt2` is already at **617 MiB resident at backend
/// entry**, before the LRA route runs at all. Dividing that by a coefficient
/// count would produce a confident number about the wrong thing.
///
/// One *semantic* coefficient is stored four times over:
///
/// | where | bytes |
/// |---|---:|
/// | `LinExpr::coeffs`, a `BTreeMap<usize, Rational>` entry (8 + 32 payload, over a node that is typically ~2/3 occupied) | ~75 |
/// | the `assign_forms` canonical key, `(usize, i128, i128)` | 40 |
/// | that key again, stored inside the form map | 40 |
/// | the sparse tableau row, `(usize, Rational)` | 40 |
///
/// ≈ 195 bytes, rounded up to 224 for the allocator's own per-allocation share
/// and for the `Vec` headers the table above charges nothing for. A budget wants
/// to be **conservative** — over-estimating the cost refuses a query that would
/// have fitted, which is a lost decide, while under-estimating it admits one that
/// will not, which is an abort — so the rounding is deliberately in the
/// over-estimating direction.
///
/// The corpus observations that bound this from above, and the reason none of
/// them can calibrate it directly, are in
/// `docs/research/12-performance/lra-theory-side-2026-09-07-log.md`.
pub(crate) const BYTES_PER_LRA_COEFFICIENT: usize = 224;

/// Bytes of budget one admitted atom is conservatively charged at ADMISSION
/// (ADR-1752), before anything about the query is known but its atom count.
///
/// # This is a SCREEN, and it is deliberately not a cost model
///
/// Three cost models were built and each was falsified by the corpus within one
/// lane:
///
/// 1. the retained-coefficient budget — passed
///    `QF_LRA/2017-Heizmann-…/_sanfoundry_10_ground.i_6_3_3.bpl_13.smt2`, which
///    then aborted at **7.8 GB**, because those bytes are not coefficients;
/// 2. a dense-tableau projection — caught that file but also refused
///    `QF_LRA/TM/p5-driverlogNumeric_s9.smt2`, which the Fourier–Motzkin
///    fallback decides `unsat` in 0.18 s at 41 MB;
/// 3. Fourier–Motzkin's own entry and per-step allocations, bounded in bytes at
///    the point they are made — correct as far as it goes, and it still did not
///    stop `QF_LRA/miplib/danoint-266.smt2` (7.8 GB, 11 s, previously a 0.04 s
///    decline at 15 MB). Whatever holds those bytes is somewhere this lane did
///    not find, and `crates/axeyum-solver/src/memory_budget.rs` says why a
///    faithful answer is ADR-sized: there is no `#[global_allocator]` hook, so
///    nothing here can attribute an allocation it did not make itself.
///
/// So the atom count survives as the **outer, conservative** gate, and this
/// constant is chosen for exactly one property: at
/// [`DEFAULT_ONLINE_LRA_BUDGET_BYTES`] it reproduces the previously shipped
/// `MAX_ONLINE_LRA_ATOMS = 1_024` **exactly**, so the default build's admission
/// behaviour is byte-identical and the change cannot regress it. What ADR-1752
/// buys is not a looser gate: it is that the gate now MOVES with
/// `SolverConfig::memory_limit_mb`, and that a refusal states its numbers. A
/// caller that can afford 8 GiB gets 13 107 atoms by asking, where before no
/// amount of memory bought a single atom past 1 024.
///
/// # Re-derived 2026-09-08: the falsifying bytes were on a DIFFERENT ROUTE
///
/// The three falsifications above are real, and one of them was attributed to
/// the wrong place — which is why three cost models in a row could not catch
/// it. `_sanfoundry_10_ground.i_6_3_3.bpl_13.smt2` is named above as the file
/// that "aborted at 7.8 GB". On 2026-09-08 it was measured again, at
/// `--memory-limit-mb 8192`, and this time a live stack sample was taken while
/// the process was at 4.4 GB on its way to a kernel OOM kill at 26.6 GB:
///
/// ```text
/// lra::decide_within
/// lra::check_with_lra_within_certified
/// dpll_t::check_with_lra_dpll_within
/// nra::check_with_nra
/// auto::check_auto_dispatch
/// ```
///
/// That is the **offline** Fourier–Motzkin route. It is not the online CDCL(T)
/// construction this constant admits into, so no cost model of THIS
/// construction — coefficients, dense tableau, or Fourier–Motzkin's own entry
/// cost — could have predicted those bytes, and none of the three should be
/// read as having been refuted by them. The allocation was
/// `decide_within`'s `n x n` Farkas multiplier matrix at
/// `lra::BYTES_PER_FARKAS_MULTIPLIER` = 32 B, priced from 2026-09-08 by
/// `lra::fm_admission` and now refused before it is made.
///
/// So the re-derivation KEEPS the value, for the reason it was chosen and not
/// for the evidence that turned out to belong elsewhere: at
/// [`DEFAULT_ONLINE_LRA_BUDGET_BYTES`] it reproduces `MAX_ONLINE_LRA_ATOMS`
/// exactly, and that property is checkable in the tree today rather than
/// resting on a corpus run. What the re-derivation removes is the belief that
/// 8 GiB of admission arithmetic was arithmetic on an ENFORCED budget: until
/// 2026-09-08 it was not, on this route or any other that allocates in a loop.
/// Now that `memory_limit_mb` binds, a screen derived from it means what it
/// says.
///
/// Replacing this with a real cost model is still the open work, and the thing
/// it needs first is an answer to "where do `danoint-266`'s 7.8 GB go" — a
/// question the 2026-09-08 finding makes worth re-asking with a stack sample
/// rather than a model, since that is what settled this one in a minute.
pub(crate) const BYTES_PER_ADMITTED_ATOM: usize = DEFAULT_ONLINE_LRA_BUDGET_BYTES / 1_024;

/// Resident bytes one dense simplex tableau cell costs: a [`Rational`] is two
/// `i128`s and the tableau was `Vec<Vec<Rational>>`, so the per-cell share of
/// the row vectors' own headers is negligible beside the 32-byte payload.
///
/// **The tableau has not been dense since ADR-2111 (2026-09-15).** The constant
/// is still correct about what a cell WOULD cost and is still what
/// [`TableauReserve::Dense`] spends, which is the shipped default, so it stays;
/// what changed is that the structure no longer HAS `m × (nvars+m)` cells.
/// [`BYTES_PER_TABLEAU_NONZERO`] is the rate the storage actually charges.
pub(crate) const BYTES_PER_TABLEAU_CELL: usize = 32;

/// Resident bytes one *stored* simplex tableau cell costs after ADR-2111: a
/// [`Rational`] payload (32 B, two `i128`s) plus its column index in
/// `Tableau::row_nz` (8 B). The column index (`col_rows`) adds another 8 B per
/// nonzero, and the per-row `Vec` headers are `24 B × m` against `40 B × nnz`,
/// so 40 is the payload rate and the true figure is nearer 48; the difference is
/// deliberately not modelled here, because this number's only job is to be a
/// FLOOR big enough that a small budget does not derive a zero ceiling, and a
/// floor that understates by 20 % is still a floor.
pub(crate) const BYTES_PER_TABLEAU_NONZERO: usize = 40;

/// Nonzeros the sparse reserve is sized for; see [`TableauReserve::Sparse`].
///
/// `MAX_TABLEAU_CELLS / 10`, which is a round number and is named as one rather
/// than dressed up as a derivation. What it is measured AGAINST is real: over
/// the 23 `QF_LRA` rows that reach this engine at all (ADR-2111's census) the
/// mean tableau holds a median **8,086** nonzeros, and over the 74 rows
/// [ADR-2055] profiled on the offline route the median is **34,555**. So 400,000
/// is 49× and 11.6× those two medians respectively. Nobody has taken the
/// distribution's tail, and until someone does this is a generous floor and not
/// an estimate.
pub(crate) const SPARSE_TABLEAU_RESERVE_NONZEROS: usize = simplex::MAX_TABLEAU_CELLS / 10;

/// How much of the online LRA memory budget is reserved for the simplex
/// tableau, before any is left for coefficients (ADR-2111).
///
/// # Why this is a lever and not just a corrected constant
///
/// [`NormalizationLimits::for_budget`] spends the tableau's ceiling out of
/// [`DEFAULT_ONLINE_LRA_BUDGET_BYTES`] *first*, and
/// [`NormalizationLimits::estimated_bytes`] adds it back into every projection.
/// Under [`Self::Dense`] that is `MAX_TABLEAU_CELLS × 32 B` = **128 MiB**, i.e.
/// **20 % of a 640 MiB budget**, held for a structure that ADR-2111 made cost
/// about 1.4 MB at the profiled median. So this is not a diagnostic: it decides
/// which queries the online CDCL(T) engine ADMITS, and ADR-2111's census found
/// only **23 of 93** undecided rows reaching that engine at all.
///
/// It is a lever because the direction of the *routing* consequence is not
/// obvious from the direction of the *memory* correction, and this repository
/// has measured that exact surprise twice. [ADR-2045] raised the same budget
/// from 640 MiB to 8 GiB: **21 rows reached the engine, 0 were newly decided,
/// and the arm CAUSED five new aborts** because one knob drove two screens
/// wanting opposite settings. [ADR-2055] capped the tableau and **18 rows that
/// terminated cleanly became `rc=134` aborts** — "the unpriced allocation was
/// accidentally load-bearing". A correction that is right about bytes can still
/// be wrong about verdicts, so it ships `Dense` and moves only on a measured
/// A/B.
///
/// Read **once** from `AXEYUM_LRA_TABLEAU_RESERVE`, because determinism is a
/// public API promise and the reserve must not change between two solves in one
/// process. An unrecognised value is [`Self::Dense`]: this is a measurement
/// lever and a typo in a sweep script must not change a verdict.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum TableauReserve {
    /// `MAX_TABLEAU_CELLS × BYTES_PER_TABLEAU_CELL` — 128 MiB. The shipped
    /// default and the pre-ADR-2111 behaviour, byte for byte.
    Dense,
    /// `SPARSE_TABLEAU_RESERVE_NONZEROS × BYTES_PER_TABLEAU_NONZERO` — 16 MiB,
    /// the rate the storage has charged since ADR-2111.
    Sparse,
}

impl TableauReserve {
    /// The bytes this reserve holds back.
    pub(crate) const fn bytes(self) -> usize {
        match self {
            Self::Dense => simplex::MAX_TABLEAU_CELLS.saturating_mul(BYTES_PER_TABLEAU_CELL),
            Self::Sparse => {
                SPARSE_TABLEAU_RESERVE_NONZEROS.saturating_mul(BYTES_PER_TABLEAU_NONZERO)
            }
        }
    }

    /// The reserve in force, read once from `AXEYUM_LRA_TABLEAU_RESERVE`.
    pub(crate) fn configured() -> Self {
        static RESERVE: std::sync::OnceLock<TableauReserve> = std::sync::OnceLock::new();
        *RESERVE.get_or_init(|| match std::env::var("AXEYUM_LRA_TABLEAU_RESERVE") {
            Ok(v) if v.trim().eq_ignore_ascii_case("sparse") => Self::Sparse,
            _ => Self::Dense,
        })
    }
}

/// Default memory budget for **one** online CDCL(T) LRA construction
/// (ADR-1752), overridden by `SolverConfig::memory_limit_mb` when that is set.
///
/// This replaces the flat `MAX_ONLINE_LRA_ATOMS = 1_024` admission cap. A count
/// is the wrong currency: 23,385 atoms over few variables cost less than 1,492
/// atoms over 700, and the count refused both identically.
///
/// # Why this number
///
/// It is chosen so the ceilings [`NormalizationLimits::for_budget`] derives sit
/// **close to the ones already in force**, because this change is meant to be
/// one of currency and reporting rather than a loosening. 640 MiB less the
/// tableau's own 128 MiB leaves 512 MiB of coefficients, i.e. 2 396 745 of them
/// at [`BYTES_PER_LRA_COEFFICIENT`], hence a `coefficient_work` ceiling of
/// 4 793 490 against the 4 000 000 the flat constant carried — 20% looser, on
/// the axis where the loosening buys the wide-and-shallow queries the atom count
/// refused. The memo ceiling moves much further (1 198 372 against 262 144),
/// which is the point: the memo is what the cap's own doc named as the cost, and
/// 262 144 was never derived from a byte figure at all.
pub(crate) const DEFAULT_ONLINE_LRA_BUDGET_BYTES: usize = 640 * 1_024 * 1_024;

#[derive(Clone, Copy)]
struct NormalizationLimits {
    nodes: usize,
    coefficient_work: usize,
    cached_coefficients: usize,
    /// The budget the two coefficient ceilings above were derived from, kept so
    /// a refusal can report the number rather than the derived ceiling.
    budget_bytes: usize,
}

impl Default for NormalizationLimits {
    fn default() -> Self {
        Self {
            nodes: MAX_LRA_NORMALIZATION_NODES,
            coefficient_work: MAX_LRA_COEFFICIENT_WORK,
            cached_coefficients: MAX_LRA_CACHED_COEFFICIENTS,
            budget_bytes: DEFAULT_ONLINE_LRA_BUDGET_BYTES,
        }
    }
}

impl NormalizationLimits {
    /// The ceilings a `budget_bytes` memory budget implies (ADR-1752).
    ///
    /// `nodes` is a *work* bound, not a memory one — a term graph can be walked
    /// without retaining anything — so it is unchanged. The two coefficient
    /// ceilings are memory bounds and become the budget divided by the measured
    /// per-coefficient cost; the retained set and the memo are charged against
    /// the same budget because they are alive at the same time, so each gets
    /// half.
    fn for_budget(budget_bytes: usize) -> Self {
        // The dense tableau is built from the same construction and is alive at
        // the same time, so its own ceiling is spent out of this budget before
        // anything is left for coefficients. Accounting for it here is what
        // stops the two halves drifting apart until one of them stops binding —
        // the exact failure that let the atom cap outlive its own measurement.
        let tableau = TableauReserve::configured().bytes();
        let coefficients = budget_bytes.saturating_sub(tableau) / BYTES_PER_LRA_COEFFICIENT;
        Self {
            nodes: MAX_LRA_NORMALIZATION_NODES,
            // `coefficient_work` is charged at `2 x (|left| + |right|)` per atom
            // while roughly `|left| + |right|` coefficients are RETAINED, so the
            // work ceiling that corresponds to `n` retained coefficients is `2n`;
            // the memo holds a further share of the same budget.
            coefficient_work: coefficients.saturating_mul(2),
            cached_coefficients: coefficients / 2,
            budget_bytes,
        }
    }
}

#[derive(Default)]
struct AtomBuilder {
    var_index: BTreeMap<SymbolId, usize>,
    vars: Vec<SymbolId>,
    linearized: HashMap<TermId, Option<LinExpr>>,
    deadline: Option<Instant>,
    node_visits: usize,
    coefficient_work: usize,
    cached_coefficients: usize,
    /// Atoms handed to [`Self::build`] so far, so a budget refusal can say at
    /// what atom count the projection crossed the line — the number a caller
    /// (or a sibling division) needs in order to act on the refusal.
    atoms_built: usize,
    stop: Option<LraTheoryBuildStop>,
    limits: NormalizationLimits,
}

impl AtomBuilder {
    fn with_deadline(deadline: Option<Instant>, budget_bytes: usize) -> Self {
        Self {
            deadline,
            limits: NormalizationLimits::for_budget(budget_bytes),
            ..Self::default()
        }
    }

    #[cfg(test)]
    fn with_limits(deadline: Option<Instant>, limits: NormalizationLimits) -> Self {
        Self {
            deadline,
            limits,
            ..Self::default()
        }
    }

    fn index_of(&mut self, symbol: SymbolId) -> usize {
        if let Some(&index) = self.var_index.get(&symbol) {
            return index;
        }
        let index = self.vars.len();
        self.vars.push(symbol);
        self.var_index.insert(symbol, index);
        index
    }

    fn check_deadline(&mut self) -> bool {
        if past_deadline(self.deadline) {
            self.stop = Some(LraTheoryBuildStop::Deadline);
            false
        } else {
            true
        }
    }

    fn charge_node(&mut self) -> bool {
        self.node_visits = self.node_visits.saturating_add(1);
        if self.node_visits > self.limits.nodes {
            // A *work* ceiling, not a memory one — it stays `ResourceLimit` so a
            // reader can tell "this term graph is too big to walk" apart from
            // "this construction would not fit in its budget".
            self.stop = Some(LraTheoryBuildStop::ResourceLimit);
            false
        } else {
            true
        }
    }

    fn charge_coefficients(&mut self, count: usize) -> bool {
        self.coefficient_work = self.coefficient_work.saturating_add(count);
        if self.coefficient_work > self.limits.coefficient_work {
            self.stop = Some(self.budget_stop());
            false
        } else {
            true
        }
    }

    /// The coefficients this construction is holding resident: the ones charged
    /// into the built atoms plus the ones the linearization memo is keeping.
    ///
    /// `coefficient_work` is charged at `2 x (|left| + |right|)` per atom while
    /// roughly `|left| + |right|` end up retained, hence the halving — the same
    /// relation [`NormalizationLimits::for_budget`] inverts.
    fn resident_coefficients(&self) -> usize {
        (self.coefficient_work / 2).saturating_add(self.cached_coefficients)
    }

    /// The projected resident footprint of what has been built so far
    /// (ADR-1752): the coefficients held, **plus** the dense tableau's own
    /// ceiling, which [`NormalizationLimits::for_budget`] already spent out of
    /// the budget and which is alive at the same time.
    ///
    /// Including it is what makes the reported number honest at small budgets:
    /// without it, a budget under the tableau's own 128 MiB derives a
    /// zero-coefficient ceiling and then refuses with "projected 0 MiB > budget
    /// 1 MiB", which is true of nothing.
    fn estimated_bytes(&self) -> usize {
        TableauReserve::configured().bytes().saturating_add(
            self.resident_coefficients()
                .saturating_mul(BYTES_PER_LRA_COEFFICIENT),
        )
    }

    /// The stop a ceiling breach reports. Every one of these ceilings is now
    /// *derived from* the byte budget, so the refusal states the budget and the
    /// projection rather than the intermediate constant nobody can act on.
    fn budget_stop(&self) -> LraTheoryBuildStop {
        LraTheoryBuildStop::MemoryBudget {
            estimated_bytes: self.estimated_bytes(),
            budget_bytes: self.limits.budget_bytes,
            atoms: self.atoms_built,
            vars: self.vars.len(),
        }
    }

    /// Parses one atom term into its [`AtomKind`]. Any overflow or non-LRA shape
    /// yields [`AtomKind::Unsupported`] (a registered no-op), never a panic.
    fn build(&mut self, arena: &TermArena, term: TermId) -> AtomKind {
        self.atoms_built += 1;
        if !self.check_deadline() {
            return AtomKind::Unsupported;
        }
        match arena.node(term) {
            TermNode::App { op, args }
                if matches!(op, Op::RealLt | Op::RealLe | Op::RealGt | Op::RealGe) =>
            {
                let (Some(left), Some(right)) = (
                    self.linearize(arena, args[0]),
                    self.linearize(arena, args[1]),
                ) else {
                    return AtomKind::Unsupported;
                };
                if !self.check_deadline()
                    || !self.charge_coefficients(
                        left.coeffs
                            .len()
                            .saturating_add(right.coeffs.len())
                            .saturating_mul(2),
                    )
                {
                    return AtomKind::Unsupported;
                }
                let when_true = normalize(*op, &left, &right);
                if !self.check_deadline() {
                    return AtomKind::Unsupported;
                }
                match (when_true, normalize(negate_op(*op), &left, &right)) {
                    (Some(when_true), Some(when_false)) => AtomKind::Order {
                        when_true,
                        when_false,
                    },
                    _ => AtomKind::Unsupported,
                }
            }
            TermNode::App { op: Op::Eq, args } if is_real(arena, args[0]) => {
                let (Some(left), Some(right)) = (
                    self.linearize(arena, args[0]),
                    self.linearize(arena, args[1]),
                ) else {
                    return AtomKind::Unsupported;
                };
                // a == b  <=>  a - b <= 0  AND  b - a <= 0.
                if !self.check_deadline()
                    || !self.charge_coefficients(
                        left.coeffs
                            .len()
                            .saturating_add(right.coeffs.len())
                            .saturating_mul(2),
                    )
                {
                    return AtomKind::Unsupported;
                }
                let Some(diff) = left.sub(&right) else {
                    return AtomKind::Unsupported;
                };
                if !self.check_deadline() {
                    return AtomKind::Unsupported;
                }
                let Some(diff_neg) = diff.neg() else {
                    return AtomKind::Unsupported;
                };
                AtomKind::Equality {
                    when_true: [
                        Constraint {
                            expr: diff,
                            strict: false,
                            mult: Vec::new(),
                            atom: 0,
                            row: None,
                            form: None,
                        },
                        Constraint {
                            expr: diff_neg,
                            strict: false,
                            mult: Vec::new(),
                            atom: 0,
                            row: None,
                            form: None,
                        },
                    ],
                }
            }
            _ => AtomKind::Unsupported,
        }
    }

    /// Converts a real-sorted term into a [`LinExpr`]; `None` on overflow or a
    /// non-linear / non-real subterm (→ unsupported atom).
    fn linearize(&mut self, arena: &TermArena, term: TermId) -> Option<LinExpr> {
        if !self.check_deadline() || !self.charge_node() {
            return None;
        }
        if let Some(cached) = self.linearized.get(&term) {
            let cached = cached.clone();
            let cost = cached.as_ref().map_or(0, |expr| expr.coeffs.len());
            return self.charge_coefficients(cost).then_some(cached).flatten();
        }
        let result = match arena.node(term) {
            TermNode::RealConst(value) => Some(LinExpr::constant(*value)),
            TermNode::Symbol(symbol) if is_real(arena, term) => {
                Some(LinExpr::var(self.index_of(*symbol)))
            }
            TermNode::App {
                op: Op::RealNeg,
                args,
            } => {
                let inner = self.linearize(arena, args[0])?;
                if !self.check_deadline() || !self.charge_coefficients(inner.coeffs.len()) {
                    return None;
                }
                inner.neg()
            }
            TermNode::App {
                op: Op::RealAdd,
                args,
            } => {
                let a = self.linearize(arena, args[0])?;
                let b = self.linearize(arena, args[1])?;
                if !self.check_deadline()
                    || !self.charge_coefficients(a.coeffs.len().saturating_add(b.coeffs.len()))
                {
                    return None;
                }
                a.add(&b)
            }
            TermNode::App {
                op: Op::RealSub,
                args,
            } => {
                let a = self.linearize(arena, args[0])?;
                let b = self.linearize(arena, args[1])?;
                if !self.check_deadline()
                    || !self.charge_coefficients(a.coeffs.len().saturating_add(b.coeffs.len()))
                {
                    return None;
                }
                a.sub(&b)
            }
            TermNode::App {
                op: Op::RealMul,
                args,
            } => {
                let a = self.linearize(arena, args[0])?;
                let b = self.linearize(arena, args[1])?;
                if !self.check_deadline()
                    || !self.charge_coefficients(a.coeffs.len().saturating_add(b.coeffs.len()))
                {
                    return None;
                }
                if a.is_constant() {
                    b.scale(a.constant)
                } else if b.is_constant() {
                    a.scale(b.constant)
                } else {
                    None
                }
            }
            _ => None,
        };
        if let Some(expr) = &result {
            let cache_cost = expr.coeffs.len();
            if self.cached_coefficients.saturating_add(cache_cost)
                <= self.limits.cached_coefficients
            {
                self.cached_coefficients += cache_cost;
                self.linearized.insert(term, result.clone());
            }
        }
        result
    }
}

/// Normalizes `left <op> right` to a single `expr {<=,<} 0` [`Constraint`] (with
/// an empty `mult`, `atom = 0` to be filled by [`tag`]). `None` on overflow.
fn normalize(op: Op, left: &LinExpr, right: &LinExpr) -> Option<Constraint> {
    let (expr, strict) = match op {
        Op::RealLt => (left.sub(right)?, true),
        Op::RealLe => (left.sub(right)?, false),
        Op::RealGt => (right.sub(left)?, true),
        Op::RealGe => (right.sub(left)?, false),
        _ => return None,
    };
    Some(Constraint {
        expr,
        strict,
        mult: Vec::new(),
        atom: 0,
        row: None,
        form: None,
    })
}

/// The opposite order relation (`<` ↔ `>=`, `<=` ↔ `>`).
fn negate_op(op: Op) -> Op {
    match op {
        Op::RealLt => Op::RealGe,
        Op::RealLe => Op::RealGt,
        Op::RealGt => Op::RealLe,
        Op::RealGe => Op::RealLt,
        other => other,
    }
}

/// Whether `term` is real-sorted.
fn is_real(arena: &TermArena, term: TermId) -> bool {
    arena.sort_of(term) == Sort::Real
}

/// A unit multiplier vector of length `n` with `1` at position `i`.
fn unit_vec(n: usize, i: usize) -> Vec<Rational> {
    let mut v = vec![Rational::zero(); n];
    v[i] = Rational::integer(1);
    v
}

/// `factor · v`, elementwise; `None` on overflow.
fn scale_vec(v: &[Rational], factor: Rational) -> Option<Vec<Rational>> {
    v.iter().map(|&x| x.checked_mul(factor)).collect()
}

/// `a + b`, elementwise (equal lengths); `None` on overflow.
fn add_vec(a: &[Rational], b: &[Rational]) -> Option<Vec<Rational>> {
    a.iter().zip(b).map(|(&x, &y)| x.checked_add(y)).collect()
}

/// Decides feasibility of `constraints` over `nvars` variables by Fourier–Motzkin
/// elimination, returning (on infeasibility) the row indices whose Farkas
/// multiplier is nonzero. Multipliers are seeded as unit vectors over the input
/// rows and accumulated through elimination, so a residual infeasible constant
/// constraint names the rows behind it.
fn solve(
    constraints: &[Constraint],
    nvars: usize,
    deadline: Option<Instant>,
    budget_bytes: usize,
) -> Feasibility {
    let n = constraints.len();
    // ADR-1752. Fourier–Motzkin is the fallback when the dense tableau does not
    // fit, and it is the one engine here with no memory bound of its own:
    // `MAX_FM_CONSTRAINTS` caps how many constraints ONE elimination step may
    // produce and says nothing about the bytes behind them, because every
    // constraint carries a length-`n` multiplier vector. Entering costs
    // `n^2 x size_of::<Rational>()` before a variable is eliminated.
    //
    // Bounding this at ADMISSION was tried twice and is not possible: a
    // projection tight enough to stop `QF_LRA/miplib/danoint-266.smt2` (which
    // aborted at 7.8 GB) also refuses `QF_LRA/TM/p5-driverlogNumeric_s9.smt2`
    // (which the fallback decides `unsat` in 0.17 s), because how far one
    // elimination step actually expands is a property of the data, not of the
    // atom or variable count. So the bound lives where the allocation is.
    //
    // `Unknown` here is what the caller already handles for an overflow or a
    // step-count breach: "feasible, don't know", gated by the model replay. It
    // is never a wrong verdict.
    if n.saturating_mul(n)
        .saturating_mul(std::mem::size_of::<Rational>())
        > budget_bytes
    {
        return Feasibility::Unknown;
    }
    let mut current: Vec<Constraint> = Vec::with_capacity(n);
    for (i, c) in constraints.iter().enumerate() {
        if i % 64 == 0 && past_deadline(deadline) {
            return Feasibility::Unknown;
        }
        current.push(Constraint {
            expr: c.expr.clone(),
            strict: c.strict,
            mult: unit_vec(n, i),
            atom: c.atom,
            row: c.row,
            form: c.form,
        });
    }

    for v in (0..nvars).rev() {
        if past_deadline(deadline) {
            return Feasibility::Unknown;
        }
        // The memory bound, at the same boundary as the wall-clock one. The two
        // ceilings above are PER STEP; nothing bounds their SUM, and on
        // 2026-09-08 a stack sample found this exact frame at 15.3 GB resident
        // under an 8 GiB `memory_limit_mb`, with every individual step inside
        // its own budget. One relaxed atomic load
        // (`memory_budget::watchdog_tripped`), which is why it can sit in a loop
        // where the module's 9.4 us `/proc` probe could not.
        if crate::memory_budget::watchdog_tripped() {
            return Feasibility::Unknown;
        }
        match eliminate(&current, v, deadline, budget_bytes) {
            Some(next) => current = next,
            None => return Feasibility::Unknown,
        }
    }
    for (i, c) in current.iter().enumerate() {
        if i % 64 == 0 && past_deadline(deadline) {
            return Feasibility::Unknown;
        }
        if !constant_feasible(c) {
            let rows: Vec<usize> = c
                .mult
                .iter()
                .enumerate()
                .filter(|(_, m)| !m.is_zero())
                .map(|(i, _)| i)
                .collect();
            return Feasibility::Unsat(rows);
        }
    }
    Feasibility::Sat
}

/// Reconstructs a feasible assignment for `constraints` over `nvars` variables,
/// or `None` if the system is infeasible / arithmetic overflows. Used only to
/// build a `sat` model (which is then replayed against the originals).
fn solve_values(
    constraints: &[Constraint],
    nvars: usize,
    deadline: Option<Instant>,
    budget_bytes: usize,
) -> Option<Vec<Rational>> {
    let mut saved: Vec<(usize, Vec<Constraint>)> = Vec::with_capacity(nvars);
    let mut current: Vec<Constraint> = Vec::with_capacity(constraints.len());
    for (i, constraint) in constraints.iter().enumerate() {
        if i % 64 == 0 && past_deadline(deadline) {
            return None;
        }
        current.push(constraint.clone());
    }
    for v in (0..nvars).rev() {
        if past_deadline(deadline) {
            return None;
        }
        // Same boundary, same reason as in `solve`, and this loop is the worse
        // of the two: `saved` keeps a full CLONE of the system per variable, so
        // its footprint grows monotonically with no ceiling of its own.
        if crate::memory_budget::watchdog_tripped() {
            return None;
        }
        saved.push((v, current.clone()));
        current = eliminate(&current, v, deadline, budget_bytes)?;
    }
    for (i, c) in current.iter().enumerate() {
        if i % 64 == 0 && past_deadline(deadline) {
            return None;
        }
        if !constant_feasible(c) {
            return None;
        }
    }
    let mut model = vec![Rational::zero(); nvars];
    for (v, system) in saved.iter().rev() {
        if past_deadline(deadline) {
            return None;
        }
        model[*v] = pick_value(system, &model, *v, deadline)?;
    }
    Some(model)
}

/// One Fourier–Motzkin elimination of variable `v`, carrying multipliers. `None`
/// on overflow or when the cross product would exceed [`MAX_FM_CONSTRAINTS`].
fn eliminate(
    system: &[Constraint],
    v: usize,
    deadline: Option<Instant>,
    budget_bytes: usize,
) -> Option<Vec<Constraint>> {
    // Checked BEFORE the partition loop below, which CLONES a constraint — with
    // its length-`n` multiplier vector — for every row that does not mention `v`.
    // Placing this after that loop (the first attempt) leaves the allocation
    // already made: `current` grows to `MAX_FM_CONSTRAINTS` after one step while
    // the multiplier vectors keep the ORIGINAL system's length, so the input to
    // the NEXT step is 20 000 x n x 32 bytes — gigabytes at a few thousand rows,
    // and the measured 7.8 GB abort on `QF_LRA/miplib/danoint-266.smt2`.
    let mult_len = system.first().map_or(0, |c| c.mult.len());
    if system
        .len()
        .saturating_mul(mult_len)
        .saturating_mul(std::mem::size_of::<Rational>())
        > budget_bytes
    {
        return None;
    }
    let mut out = Vec::new();
    let mut pos = Vec::new();
    let mut neg = Vec::new();
    let zero = Rational::zero();
    for (i, c) in system.iter().enumerate() {
        if i % 64 == 0 && past_deadline(deadline) {
            return None;
        }
        // This loop CLONES a constraint, with its length-`n` multiplier vector,
        // for every row that does not mention `v`, so it is a growth site in its
        // own right and not only a scan. The caller reads the reason off the
        // watchdog; here the decline is the same `None` a size breach gives.
        if crate::memory_budget::watchdog_tripped() {
            return None;
        }
        let a = c.expr.coeff(v);
        if a.is_zero() {
            out.push(c.clone());
        } else {
            match a.checked_cmp(&zero)? {
                core::cmp::Ordering::Greater => pos.push(c),
                core::cmp::Ordering::Less => neg.push(c),
                core::cmp::Ordering::Equal => out.push(c.clone()),
            }
        }
    }
    let produced = out
        .len()
        .saturating_add(pos.len().saturating_mul(neg.len()));
    // Two ceilings, and the second is the one that was missing (ADR-1752). The
    // COUNT ceiling has always been here; the BYTES behind that count had no
    // bound at all, because each produced constraint carries a multiplier vector
    // as long as the original system. At the shipped 20 000-constraint ceiling
    // and a few thousand input rows that is gigabytes for a single step — the
    // measured 7.8 GB abort on `QF_LRA/miplib/danoint-266.smt2`, whose trace
    // showed `simplex_rows=n/a` and `final_checks=1`, i.e. one call to this.
    let step_bytes = produced
        .saturating_mul(mult_len)
        .saturating_mul(std::mem::size_of::<Rational>());
    if produced > MAX_FM_CONSTRAINTS || step_bytes > budget_bytes {
        return None;
    }
    // Combine each positive-coefficient bound with each negative-coefficient
    // bound to cancel `v`: `(-qc)·p + pc·q` where pc = p[v] > 0, qc = q[v] < 0,
    // both scale factors positive so the accumulated multipliers stay nonnegative.
    for p in &pos {
        let pc = p.expr.coeff(v); // > 0
        for q in &neg {
            if deadline.is_some() && past_deadline(deadline) {
                return None;
            }
            let qc = q.expr.coeff(v); // < 0
            let neg_qc = qc.checked_neg()?; // > 0
            let scaled_p = p.expr.scale(neg_qc)?;
            let scaled_q = q.expr.scale(pc)?;
            let expr = scaled_p.add(&scaled_q)?;
            let mult_p = scale_vec(&p.mult, neg_qc)?;
            let mult_q = scale_vec(&q.mult, pc)?;
            let mult = add_vec(&mult_p, &mult_q)?;
            out.push(Constraint {
                expr,
                strict: p.strict || q.strict,
                mult,
                atom: p.atom,
                row: None,
                form: None,
            });
        }
    }
    Some(out)
}

/// Whether a constant-only constraint `constant {<,<=} 0` is feasible.
fn constant_feasible(c: &Constraint) -> bool {
    let value = c.expr.constant;
    if c.strict {
        value < Rational::zero()
    } else {
        value <= Rational::zero()
    }
}

/// Picks a feasible value for variable `v` given earlier-indexed variables are
/// assigned in `model`; `None` on overflow or no feasible value.
fn pick_value(
    system: &[Constraint],
    model: &[Rational],
    v: usize,
    deadline: Option<Instant>,
) -> Option<Rational> {
    use core::cmp::Ordering;
    let zero = Rational::zero();
    let mut lower: Option<(Rational, bool)> = None;
    let mut upper: Option<(Rational, bool)> = None;
    for (row, c) in system.iter().enumerate() {
        if row % 64 == 0 && past_deadline(deadline) {
            return None;
        }
        let a = c.expr.coeff(v);
        let mut rest = c.expr.constant;
        for (column, (&i, &coeff)) in c.expr.coeffs.iter().enumerate() {
            if column % 64 == 0 && past_deadline(deadline) {
                return None;
            }
            if i != v {
                rest = rest.checked_add(coeff.checked_mul(model[i])?)?;
            }
        }
        if a.is_zero() {
            let ok = if c.strict { rest < zero } else { rest <= zero };
            if !ok {
                return None;
            }
            continue;
        }
        let bound = rest.checked_neg()?.checked_div(a)?;
        match a.cmp(&zero) {
            Ordering::Greater => update_bound(&mut upper, bound, c.strict, false)?,
            Ordering::Less => update_bound(&mut lower, bound, c.strict, true)?,
            Ordering::Equal => unreachable!("a is nonzero in this branch"),
        }
    }
    choose(lower, upper)
}

/// Tightens a bound: `is_lower` true picks the largest lower bound, false the
/// smallest upper bound. `None` propagates overflow.
fn update_bound(
    slot: &mut Option<(Rational, bool)>,
    value: Rational,
    strict: bool,
    is_lower: bool,
) -> Option<()> {
    match slot {
        None => *slot = Some((value, strict)),
        Some((cur, cur_strict)) => {
            let cmp = value.checked_cmp(cur)?;
            let replace = if is_lower {
                cmp == core::cmp::Ordering::Greater
                    || (cmp == core::cmp::Ordering::Equal && strict && !*cur_strict)
            } else {
                cmp == core::cmp::Ordering::Less
                    || (cmp == core::cmp::Ordering::Equal && strict && !*cur_strict)
            };
            if replace {
                *slot = Some((value, strict));
            }
        }
    }
    Some(())
}

/// Picks a value in the (possibly half-open) interval `(lower, upper)` after
/// bound tightening. Returns a representative rational, or `None` if empty (a
/// reconstruction bug, treated as "no value").
fn choose(lower: Option<(Rational, bool)>, upper: Option<(Rational, bool)>) -> Option<Rational> {
    match (lower, upper) {
        (None, None) => Some(Rational::zero()),
        (Some((lo, _)), None) => lo.checked_add(Rational::integer(1)),
        (None, Some((hi, _))) => hi.checked_sub(Rational::integer(1)),
        (Some((lo, lo_strict)), Some((hi, hi_strict))) => {
            let cmp = lo.checked_cmp(&hi)?;
            match cmp {
                core::cmp::Ordering::Less => {
                    // Midpoint lies strictly between.
                    let sum = lo.checked_add(hi)?;
                    sum.checked_div(Rational::integer(2))
                }
                core::cmp::Ordering::Equal => {
                    if lo_strict || hi_strict {
                        None // empty open interval at a point
                    } else {
                        Some(lo)
                    }
                }
                core::cmp::Ordering::Greater => None,
            }
        }
    }
}

// --- The online DPLL(T) driver (a mirror of euf_egraph::Dpll retargeted to
// --- LraTheory, since that one is hardwired to EufTheory). ------------------

/// Learned clauses tolerated before the first [`Dpll::reduce_db`]. Mirrors
/// `axeyum_cnf::proof_sat`'s additive schedule, scaled for the smaller working
/// instances of the online theory loop so reduction actually triggers.
const REDUCE_FIRST: usize = 2_000;
/// Additive growth of the learned-clause budget after each reduction: the budget
/// is `REDUCE_FIRST + REDUCE_INC * reductions`, so reductions become less frequent
/// over time (the standard Glucose/`MiniSat` schedule shape).
const REDUCE_INC: usize = 300;
/// Learned clauses whose literal-block distance (`LBD`) is at or below this are
/// "glue" clauses and are never deleted (the canonical Glucose protection rule).
const GLUE_LBD: usize = 2;

/// `VSIDS` activity decay: after each conflict the bump increment `var_inc` is
/// divided by this, so older activity bumps decay geometrically relative to
/// fresh ones (the `MiniSat` scheme; mirrors `axeyum_cnf::proof_sat`).
const VSIDS_DECAY: f64 = 0.95;
/// Rescale all activities (and `var_inc`) by this when any exceeds the cap, to
/// avoid `f64` overflow without changing their relative order.
const VSIDS_RESCALE: f64 = 1e-100;
/// Activity ceiling that triggers a rescale.
const VSIDS_RESCALE_LIMIT: f64 = 1e100;

/// Conflict-interval unit multiplied by the Luby value to set each restart's
/// length: the `restart_count`-th restart fires after `luby(restart_count) *
/// LUBY_UNIT` conflicts. Mirrors `axeyum_cnf::proof_sat`'s `LUBY_UNIT`.
const LUBY_UNIT: usize = 100;

/// The `i`-th term (1-indexed) of the Luby sequence `1,1,2,1,1,2,4,1,1,2,1,1,2,
/// 4,8,…`, used to space restarts (Knuth's reluctant-doubling formulation,
/// iterative). The schedule is a pure function of the restart index, so it is
/// deterministic: the same query crosses the same restart points and follows
/// the same trajectory. Mirrors `axeyum_cnf::proof_sat`'s `luby`.
fn luby(mut i: u64) -> u64 {
    let mut k = 1_u64;
    loop {
        let pow = 1_u64 << k; // 2^k
        if i == pow - 1 {
            return 1_u64 << (k - 1); // 2^(k-1)
        }
        let half = 1_u64 << (k - 1); // 2^(k-1)
        if half <= i && i < pow - 1 {
            i = i - half + 1;
            k = 1;
        } else {
            k += 1;
        }
    }
}

/// A CNF literal in the online `DPLL(T)` skeleton: a variable index and polarity.
///
/// `pub(crate)` so the `QF_UFLRA` Boolean layer ([`crate::uflra_online`]) can build the
/// extended skeleton (theory atoms ++ interface vars ++ Tseitin auxiliaries) it hands to
/// the generic [`Dpll`] driving a [`crate::combined_theory::CombinedIncremental`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Lit {
    pub(crate) var: usize,
    pub(crate) positive: bool,
}

impl Lit {
    pub(crate) fn negate(self) -> Self {
        Self {
            var: self.var,
            positive: !self.positive,
        }
    }
}

/// How a variable came to be assigned, so backtracking undoes theory state.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Cause {
    Decision,
    Implied,
}

/// A conflict surfaced by propagation: the falsified clause to analyze, tagged
/// with whether it is a **theory** clause (a theory conflict `¬⋀core`, entailed by
/// the theory alone) or a Boolean input clause. The tag seeds the theory-lemma
/// provenance tracked through 1-UIP resolution.
struct Conflict {
    clause: Vec<Lit>,
    is_theory: bool,
}

enum PropagationStop {
    Conflict(Conflict),
    Timeout,
}

/// A self-contained `DPLL(T)` search over the CNF skeleton driving any online
/// [`TheorySolver`]: **1-UIP** theory-conflict learning with non-chronological
/// backjumping, the theory pushed on each decision and popped once per decision
/// crossed when backjumping. The loop is generic over the theory (its methods
/// take `&mut T` where `T: TheorySolver`); [`check_qf_lra_online`] instantiates
/// it with [`LraTheory`] and the `QF_UFLRA` Boolean layer
/// ([`crate::uflra_online`]) instantiates it with a
/// [`crate::combined_theory::CombinedIncremental`] (the shared-`CDCL(T)`-combination
/// keystone, slice 3c) — hence `pub(crate)`.
pub(crate) struct Dpll {
    var_count: usize,
    atom_count: usize,
    clauses: Vec<Vec<Lit>>,
    value: Vec<Option<bool>>,
    /// The assignment trail: `(var, value, cause)` in assignment order.
    trail: Vec<(usize, bool, Cause)>,
    /// Per variable: the decision level it was assigned at (valid only while the
    /// variable is assigned).
    level: Vec<usize>,
    /// Per variable: the reason clause that forced it (a clause that, once all
    /// its other literals are false, propagates this variable). `None` for a
    /// decision. Valid only while the variable is assigned.
    reason: Vec<Option<Vec<Lit>>>,
    /// Per variable: whether its reason clause is a *theory* clause (a theory
    /// conflict `¬⋀core` or a theory propagation `¬reason ∨ lit`, both entailed by
    /// the theory alone) rather than a Boolean input clause. A 1-UIP clause
    /// resolved only through theory clauses is itself a theory lemma — the test
    /// gate uses this to pick clauses it can independently re-validate with the
    /// trusted conjunctive offline decider.
    reason_theory: Vec<bool>,
    /// Per variable: the clause index in [`Self::clauses`] of the learned clause
    /// that is currently this variable's reason, or `None` if its reason is not a
    /// stored learned clause (a decision, a Boolean input clause, or a synthesized
    /// theory clause). Lets [`Self::reduce_db`] protect a *locked* learned clause
    /// (one currently a reason on the trail) in O(1). Valid only while the variable
    /// is assigned.
    reason_clause: Vec<Option<usize>>,
    /// The current decision level (incremented on every decision, restored on
    /// backjump).
    decision_level: usize,
    /// Number of Boolean decisions attempted by the search.
    decisions: usize,
    /// `VSIDS` activity per variable (higher ⇒ decided sooner). Bumped for every
    /// variable that participates in a conflict's 1-UIP resolution
    /// ([`Self::analyze_conflict`]); decided most-active-first by
    /// [`Self::pick_unassigned`]. Pure search heuristic — never affects sat/unsat.
    activity: Vec<f64>,
    /// Current `VSIDS` bump increment, grown by `1/VSIDS_DECAY` after each conflict
    /// so older bumps decay geometrically relative to fresh ones (the `MiniSat`
    /// trick; mirrors `axeyum_cnf::proof_sat`'s `var_inc`).
    var_inc: f64,
    /// Per variable: the last polarity it was assigned (phase saving). Updated in
    /// [`Self::assign`] on every assignment — both decisions and propagations — so a
    /// variable re-decided after a backjump or restart reuses the polarity it last
    /// settled on (the `MiniSat`/`BatSat` "progress saving" heuristic; mirrors
    /// `axeyum_cnf::proof_sat`'s `phase`). Initialized to `true` so the *first*
    /// decision of each variable matches the prior fixed `true`-first default,
    /// keeping the determinism baseline unchanged. Pure search heuristic: the
    /// polarity of a decision is a free branch choice, so this never affects
    /// sat/unsat, only the search trajectory. Read at the decision in
    /// [`Self::solve`].
    saved_phase: Vec<bool>,
    /// Number of original (input + Tseitin skeleton) clauses. Clause indices
    /// `< num_original` are permanent (never deletion-eligible); learned 1-UIP
    /// asserting clauses are appended at indices `>= num_original`.
    num_original: usize,
    /// Per clause (indexed like [`Self::clauses`]): the literal-block distance
    /// (`LBD`) — the number of distinct decision levels among the clause's literals
    /// at learning time. Meaningful for learned clauses only (`0` for originals).
    lbd: Vec<usize>,
    /// Per clause: a monotone learning-time activity stamp (the deletion
    /// tie-break, fresher = higher = more valuable). `0.0` for originals.
    cla_activity: Vec<f64>,
    /// Per clause: tombstone flag. A deleted learned clause keeps its slot (so the
    /// `clauses[num_original..]` stream stays aligned with the diagnostics and no
    /// index shifts) but is skipped everywhere in propagation. Originals are never
    /// tombstoned.
    deleted: Vec<bool>,
    /// Current clause-activity stamp, advanced on each learned clause so the stamp
    /// is a strictly increasing recency key (deterministic, no clock).
    cla_inc: f64,
    /// Number of [`Self::reduce_db`] reductions performed so far (drives the
    /// growing budget).
    reductions: usize,
    /// Number of live (non-deleted) learned clauses. Drives the reduce trigger.
    learned_live: usize,
    /// Conflicts seen since the last [`Luby`](luby) restart (reset to `0` on each
    /// restart). Bumped once per conflict in [`Self::learn_and_backjump`] and
    /// compared against [`Self::restart_limit`] in [`Self::solve`].
    conflicts_since_restart: usize,
    /// Total Boolean/theory conflicts analyzed by this search.
    conflicts: usize,
    /// The Luby-sequence index (1-based; advances by one on each restart), so the
    /// next restart fires after `luby(restart_count) * LUBY_UNIT` conflicts.
    /// Restarting is verdict-invariant: it abandons only the current partial
    /// assignment, keeping every learned clause and every `VSIDS` activity.
    restart_count: u64,
    /// Test-only override of [`REDUCE_FIRST`] so a small fixture can cross the
    /// budget and exercise [`Self::reduce_db`] without millions of conflicts.
    /// `None` in production (the standard schedule).
    #[cfg(test)]
    reduce_first_override: Option<usize>,
    /// Test-only override of [`LUBY_UNIT`] so a small conflict-heavy fixture crosses
    /// the Luby restart trigger after a handful of conflicts (rather than hundreds).
    /// `None` in production (the standard `LUBY_UNIT` schedule).
    #[cfg(test)]
    restart_unit_override: Option<usize>,
    /// Test-only diagnostics for the 1-UIP path (fires counter and learned-vs-full
    /// conflict-clause lengths). Compiled out of the production library.
    #[cfg(test)]
    diag: Diagnostics,
    /// Defense-in-depth main-loop iteration ceiling (starts at
    /// [`DEFAULT_STEP_BUDGET`]); [`Self::solve_with_deadline`] degrades to a
    /// graceful decline once [`Self::steps`] reaches it, so the no-deadline search
    /// cannot livelock on a pathological theory. Sound — exhaustion is `Unknown`.
    step_budget: usize,
    /// Main-loop iterations taken so far (the step-budget counter).
    steps: usize,
    /// Set once the step budget was exhausted, so a test can distinguish a
    /// budget-driven decline from a deadline-driven one.
    step_budget_hit: bool,
}

/// Stable snapshot of the shared online DPLL(T) state for timeout diagnostics.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct DpllStats {
    vars: usize,
    theory_atoms: usize,
    clauses: usize,
    original_clauses: usize,
    learned_live: usize,
    learned_deleted: usize,
    trail: usize,
    decision_level: usize,
    decisions: usize,
    conflicts: usize,
    conflicts_since_restart: usize,
    restarts: u64,
    reductions: usize,
}

impl fmt::Display for DpllStats {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "vars={}, theory_atoms={}, clauses={} (original={}, learned_live={}, \
             learned_deleted={}), trail={}, decision_level={}, decisions={}, conflicts={}, \
             conflicts_since_restart={}, restarts={}, reductions={}",
            self.vars,
            self.theory_atoms,
            self.clauses,
            self.original_clauses,
            self.learned_live,
            self.learned_deleted,
            self.trail,
            self.decision_level,
            self.decisions,
            self.conflicts,
            self.conflicts_since_restart,
            self.restarts,
            self.reductions
        )
    }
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
    /// The number of conflicts whose 1-UIP clause lost at least one literal to
    /// self-subsuming minimization.
    minimize_fires: usize,
    /// Summed count of literals dropped by minimization across all conflicts.
    minimize_removed_total: u64,
    /// The number of clauses present before any learning (the encoded skeleton);
    /// every clause at or after this index is a learned 1-UIP asserting clause.
    initial_clauses: usize,
    /// Per stored learned clause (aligned with `clauses[initial_clauses..]`):
    /// whether it is a pure theory lemma (entailed by the theory plus the
    /// level-0 facts), so the test gate can re-validate it with the conjunctive
    /// offline decider.
    lemma_flags: Vec<bool>,
    /// Per stored learned clause: the level-0 atom assignments `(atom, value)` in
    /// force when it was learned — the unconditional facts the lemma rests on, so
    /// the entailment oracle conjoins them with `¬clause`.
    lemma_level0: Vec<Vec<(usize, bool)>>,
}

impl Dpll {
    pub(crate) fn new(var_count: usize, atom_count: usize, clauses: Vec<Vec<Lit>>) -> Self {
        #[cfg(test)]
        let diag = Diagnostics {
            initial_clauses: clauses.len(),
            ..Diagnostics::default()
        };
        let num_original = clauses.len();
        Self {
            var_count,
            atom_count,
            clauses,
            value: vec![None; var_count],
            trail: Vec::new(),
            level: vec![0; var_count],
            reason: vec![None; var_count],
            reason_theory: vec![false; var_count],
            reason_clause: vec![None; var_count],
            decision_level: 0,
            decisions: 0,
            activity: vec![0.0; var_count],
            var_inc: 1.0,
            saved_phase: vec![true; var_count],
            num_original,
            lbd: vec![0; num_original],
            cla_activity: vec![0.0; num_original],
            deleted: vec![false; num_original],
            cla_inc: 1.0,
            reductions: 0,
            learned_live: 0,
            conflicts_since_restart: 0,
            conflicts: 0,
            restart_count: 1,
            #[cfg(test)]
            reduce_first_override: None,
            #[cfg(test)]
            restart_unit_override: None,
            #[cfg(test)]
            diag,
            step_budget: DEFAULT_STEP_BUDGET,
            steps: 0,
            step_budget_hit: false,
        }
    }

    /// Overrides the defense-in-depth step budget (see [`DEFAULT_STEP_BUDGET`]).
    /// Test-only: production always uses the default enormous ceiling so no
    /// in-corpus query is turned into `Unknown` by the belt.
    #[cfg(test)]
    pub(crate) fn with_step_budget(mut self, budget: usize) -> Self {
        self.step_budget = budget;
        self
    }

    /// Whether the last [`Self::solve_with_deadline`] ended by exhausting the step
    /// budget (rather than the deadline or a real verdict). Test-only.
    #[cfg(test)]
    pub(crate) fn step_budget_hit(&self) -> bool {
        self.step_budget_hit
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

    /// Assigns `var := value` at the current decision level, recording its level
    /// and reason and mirroring a theory atom into [`LraTheory`]. `reason` is the
    /// forcing clause for a propagation, `None` for a decision.
    fn assign<T: TheorySolver>(
        &mut self,
        theory: &mut T,
        var: usize,
        value: bool,
        cause: Cause,
        reason: Option<Vec<Lit>>,
        reason_is_theory: bool,
    ) -> Result<(), Vec<TheoryLit>> {
        self.value[var] = Some(value);
        // Phase saving: remember this polarity so a later re-decision of `var`
        // (after a backjump or restart unassigns it) reuses it. Captured on every
        // assignment — decisions and propagations alike, matching the SAT core's
        // `enqueue`. Heuristic only; never affects the verdict.
        self.saved_phase[var] = value;
        self.level[var] = self.decision_level;
        self.reason[var] = reason;
        self.reason_theory[var] = reason_is_theory;
        self.trail.push((var, value, cause));
        if var < self.atom_count {
            theory.assert(var, value)?;
        }
        Ok(())
    }

    /// Boolean unit propagation to fixpoint. `Err` carries a falsified conflict
    /// clause (literals all currently false) on a Boolean conflict, or a learned
    /// theory-conflict clause on a forced theory inconsistency — tagged with which.
    fn unit_propagate<T: TheorySolver>(
        &mut self,
        theory: &mut T,
        deadline: Option<Instant>,
    ) -> Result<(), PropagationStop> {
        let mut changed = true;
        while changed {
            if deadline.is_some_and(|d| Instant::now() >= d) {
                return Err(PropagationStop::Timeout);
            }
            changed = false;
            for ci in 0..self.clauses.len() {
                if deadline.is_some_and(|d| Instant::now() >= d) {
                    return Err(PropagationStop::Timeout);
                }
                // Skip tombstoned (reduce_db-deleted) learned clauses: they are
                // redundant resolvents, so omitting them only forgoes pruning.
                if self.deleted[ci] {
                    continue;
                }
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
                    return Err(PropagationStop::Conflict(Conflict {
                        clause: self.clauses[ci].clone(),
                        is_theory: false,
                    }));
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
                        return Err(PropagationStop::Conflict(Conflict {
                            clause: Self::theory_conflict_clause(&core),
                            is_theory: true,
                        }));
                    }
                    changed = true;
                }
            }
        }
        Ok(())
    }

    /// Applies sound theory propagations to the trail until fixpoint. Returns the
    /// learned theory-conflict clause on a theory conflict, else `Ok(())`. A
    /// mirror of `crate::euf_egraph::Dpll::theory_propagate` retargeted to
    /// [`LraTheory`].
    fn theory_propagate<T: TheorySolver>(
        &mut self,
        theory: &mut T,
        deadline: Option<Instant>,
    ) -> Result<(), PropagationStop> {
        loop {
            if deadline.is_some_and(|d| Instant::now() >= d) {
                return Err(PropagationStop::Timeout);
            }
            let props = theory.propagate();
            let mut progress = false;
            for prop in props {
                if deadline.is_some_and(|d| Instant::now() >= d) {
                    return Err(PropagationStop::Timeout);
                }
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
                        return Err(PropagationStop::Conflict(Conflict {
                            clause: Self::theory_conflict_clause(&core),
                            is_theory: true,
                        }));
                    }
                    None => {
                        // The reason clause for the propagated literal is
                        // `¬(reason) ∨ lit`: once every reason literal is asserted
                        // (so its negation is false), this clause forces `lit`.
                        let reason_clause = Self::theory_reason_clause(&prop.reason, prop.lit);
                        if let Err(c) = self.assign(
                            theory,
                            var,
                            prop.lit.value,
                            Cause::Implied,
                            Some(reason_clause),
                            true,
                        ) {
                            return Err(PropagationStop::Conflict(Conflict {
                                clause: Self::theory_conflict_clause(&c),
                                is_theory: true,
                            }));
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

    /// Unit propagation interleaved with theory propagation to a joint fixpoint. A
    /// mirror of `crate::euf_egraph::Dpll::propagate` retargeted to [`LraTheory`].
    fn propagate<T: TheorySolver>(
        &mut self,
        theory: &mut T,
        deadline: Option<Instant>,
    ) -> Result<(), PropagationStop> {
        loop {
            self.unit_propagate(theory, deadline)?;
            let before = self.trail.len();
            self.theory_propagate(theory, deadline)?;
            if self.trail.len() == before {
                return Ok(());
            }
        }
    }

    /// Maps a theory conflict core to a learned CNF conflict clause `¬⋀core`
    /// (every literal currently false, so it is the falsified clause to analyze).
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
    /// propagated literal. Once every reason literal is asserted, this clause is
    /// unit and forces `lit` — the invariant [`Self::analyze_conflict`] relies on.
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

    /// 1-UIP conflict analysis: resolves the falsified `conflict` clause against
    /// the reason clauses of current-decision-level literals (newest-first on the
    /// trail) until a single current-level literal — the first UIP — remains.
    /// Returns the asserting clause (the UIP literal at index 0, the lower-level
    /// literals after it), the backjump level (the second-highest decision level
    /// among the clause's literals, `0` if it has none), and whether the clause is
    /// a pure **theory lemma** — derived by resolving only theory clauses (the
    /// seed conflict and every resolved reason were theory clauses), so it is
    /// entailed by the theory alone. A mirror of `axeyum_cnf::proof_sat`'s
    /// `analyze`, without the VSIDS/LBD/minimization machinery (kept deliberately
    /// minimal for the online theory loop).
    fn analyze_conflict(
        &mut self,
        conflict: &[Lit],
        seed_is_theory: bool,
    ) -> (Vec<Lit>, usize, bool) {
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
                // VSIDS: bump every variable on the conflict side as it is first
                // resolved through, exactly as `axeyum_cnf::proof_sat`'s `analyze`.
                // Heuristic only — does not affect which clauses are learned.
                self.bump_var(v);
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
                // Recursive (self-subsuming) minimization: drop non-asserting
                // literals whose negation is already implied — through their reason
                // chains — by the rest of the clause (`MiniSat` `ccmin_mode = 2`,
                // mirroring `axeyum_cnf::proof_sat`'s `minimize`/`lit_redundant`).
                // At this point `seen[w]` is true exactly for the non-asserting
                // (`lower`) variables and false for the asserting literal's variable
                // — the precondition [`Self::minimize`] relies on. The backjump
                // level is recomputed from the *minimized* clause below, so it stays
                // a valid asserting clause (single current-level literal at index 0).
                #[cfg(test)]
                let pre_min_len = learned.len();
                // Minimization resolves the clause against the reason chains of the
                // dropped literals. A clause is a pure *theory* lemma only if EVERY
                // reason it was resolved through — in 1-UIP *and* in minimization —
                // is a theory clause. `minimize` ANDs the theory-purity of the
                // reasons it traverses into `all_theory`, so a literal removed via a
                // Boolean reason correctly downgrades the lemma flag (the test gate's
                // conjunctive offline oracle is only valid for pure theory lemmas).
                self.minimize(&mut learned, &mut seen, &mut all_theory);
                #[cfg(test)]
                {
                    let removed =
                        u64::try_from(pre_min_len - learned.len()).expect("removed fits u64");
                    if removed > 0 {
                        self.diag.minimize_fires += 1;
                        self.diag.minimize_removed_total += removed;
                    }
                }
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

    /// An abstraction of a variable's decision level as a single-bit mask
    /// (`MiniSat`'s `abstractLevel`). The union of these masks over a clause's
    /// non-asserting literals lets [`Self::lit_redundant`] short-circuit: a reason
    /// literal whose level-bit is absent from the clause's mask comes from a
    /// decision level unrelated to the clause and so cannot be resolved away.
    #[inline]
    fn abstract_level(&self, var: usize) -> u32 {
        1_u32 << (self.level[var] & 31)
    }

    /// Recursive (self-subsuming) minimization of the 1-UIP asserting clause —
    /// `MiniSat` `ccmin_mode = 2`, mirroring `axeyum_cnf::proof_sat`'s `minimize`.
    ///
    /// A non-asserting literal `l` (index `>= 1`) is dropped when its negation is
    /// already entailed by the remaining clause literals through `l`'s reason
    /// chain: every literal in `reason(l)` (other than `l` itself) must be already
    /// in the clause (`seen`), fixed at level 0, or itself recursively redundant.
    /// Resolving the clause against those reason chains keeps it entailed, so the
    /// minimized clause is still implied — verdict-invariant. Decision literals (no
    /// reason) are never redundant, and the asserting literal (index 0, the only
    /// current-level literal) is always kept, so the result is still a valid
    /// asserting clause that forces the same UIP after the recomputed backjump.
    ///
    /// Precondition: `seen[w]` is true exactly for the non-asserting clause
    /// variables and false for the asserting literal's variable. `seen` is the
    /// per-conflict local owned by [`Self::analyze_conflict`] and discarded when
    /// that frame returns, so no state leaks across conflicts; the result depends
    /// only on this conflict's `seen` state, the reason graph, and the input clause
    /// order — hence deterministic (no hash-map iteration).
    ///
    /// `all_theory` is conjoined with the theory-purity of every reason clause the
    /// minimization walk traverses, so a clause flagged a pure theory lemma stays
    /// flagged only if no Boolean reason was resolved through — the test gate's
    /// conjunctive offline oracle is sound only for pure theory lemmas, and a
    /// minimized clause that resolved through a Boolean reason is no longer one.
    fn minimize(&self, learned: &mut Vec<Lit>, seen: &mut [bool], all_theory: &mut bool) {
        if learned.len() <= 1 {
            return;
        }
        // Mask of the decision levels present among the non-asserting literals.
        let mut abstract_levels = 0_u32;
        for lit in &learned[1..] {
            abstract_levels |= self.abstract_level(lit.var);
        }
        let mut stack: Vec<usize> = Vec::new();
        let mut to_clear: Vec<usize> = Vec::new();
        let mut write = 1_usize;
        for read in 1..learned.len() {
            let lit = learned[read];
            // Keep `lit` if it is a decision (no reason) or not redundant.
            if self.reason[lit.var].is_none()
                || !self.lit_redundant(
                    lit.var,
                    abstract_levels,
                    seen,
                    &mut stack,
                    &mut to_clear,
                    all_theory,
                )
            {
                learned[write] = lit;
                write += 1;
            }
        }
        learned.truncate(write);
    }

    /// Can the literal on variable `p` be removed from the learned clause?
    /// Iterative self-subsumption check (an explicit `stack` avoids stack overflow
    /// on deep reason chains), mirroring `axeyum_cnf::proof_sat`'s `lit_redundant`.
    ///
    /// `p` is redundant iff, walking its reason chain, every encountered literal
    /// (other than the propagated literal itself) is fixed at level 0, already in
    /// the clause (`seen`), or has a reason and a level present in
    /// `abstract_levels` (so it can in turn be resolved away). The first literal
    /// that has no reason, or whose level is outside `abstract_levels`, makes `p`
    /// irredundant — and every `seen` mark this call set (recorded in `to_clear`)
    /// is rolled back before returning `false`, so a failed probe leaves no state
    /// behind. On success the marks set during the walk are retained.
    fn lit_redundant(
        &self,
        p: usize,
        abstract_levels: u32,
        seen: &mut [bool],
        stack: &mut Vec<usize>,
        to_clear: &mut Vec<usize>,
        all_theory: &mut bool,
    ) -> bool {
        stack.clear();
        stack.push(p);
        let top = to_clear.len();
        while let Some(qv) = stack.pop() {
            // Conservatively downgrade the theory-lemma flag for every reason this
            // probe walks: resolving through a Boolean reason means the resolvent is
            // no longer a pure theory lemma. Downgrading on a walked-but-failed probe
            // is sound (it only makes the flag `false` more often).
            *all_theory = *all_theory && self.reason_theory[qv];
            let reason = self.reason[qv]
                .as_ref()
                .expect("lit_redundant only walks variables with a reason clause");
            for lit in reason {
                let lv = lit.var;
                // Skip the propagated literal itself (it is the clause member the
                // reason forces, the analogue of `proof_sat`'s reason slot 0).
                if lv == qv || self.level[lv] == 0 || seen[lv] {
                    continue;
                }
                if self.reason[lv].is_some() && (self.abstract_level(lv) & abstract_levels) != 0 {
                    // `l` may itself be redundant: mark it and recurse.
                    seen[lv] = true;
                    stack.push(lv);
                    to_clear.push(lv);
                } else {
                    // `l` has no reason or comes from an unrelated decision level:
                    // `p` cannot be removed. Roll back this probe's marks.
                    for &w in &to_clear[top..] {
                        seen[w] = false;
                    }
                    to_clear.truncate(top);
                    return false;
                }
            }
        }
        true
    }

    /// The backjump level of an asserting clause: the second-highest decision
    /// level among its literals (the asserting literal at index 0 sits at the
    /// highest level), or `0` for a unit asserting clause.
    fn backjump_level(level: &[usize], learned: &[Lit]) -> usize {
        learned
            .iter()
            .skip(1)
            .map(|lit| level[lit.var])
            .max()
            .unwrap_or(0)
    }

    /// Backjumps to `target_level`: pops every trail entry strictly above it,
    /// unassigning each variable and popping the theory **once per decision
    /// crossed** (the theory was pushed once per decision, so this keeps the
    /// push/pop stack in lockstep).
    fn backjump_to<T: TheorySolver>(&mut self, theory: &mut T, target_level: usize) {
        while let Some(&(var, _, _)) = self.trail.last() {
            if self.level[var] <= target_level {
                break;
            }
            let (var, _, cause) = self.trail.pop().expect("non-empty trail");
            self.value[var] = None;
            self.reason[var] = None;
            self.reason_theory[var] = false;
            self.reason_clause[var] = None;
            if cause == Cause::Decision {
                theory.pop();
            }
        }
        self.decision_level = target_level;
    }

    /// The unassigned variable of highest `VSIDS` activity, ties broken by lowest
    /// index, or `None` when every variable is assigned (a total model). A
    /// deterministic `O(n)` max-scan: the best is replaced only on a *strictly*
    /// greater activity, so among equal activities the lowest index wins — the same
    /// total order `axeyum_cnf::proof_sat`'s activity heap uses. No hash-map
    /// iteration, so the same query always picks the same variable.
    ///
    /// This is a pure search heuristic: it changes only the *order* decisions are
    /// taken, never which assignments are consistent, so it cannot change the
    /// sat/unsat verdict (the theory still gates every assignment; every learned
    /// clause is still an entailed resolvent).
    fn pick_unassigned(&self) -> Option<usize> {
        let mut best: Option<usize> = None;
        for v in 0..self.var_count {
            if self.value[v].is_some() {
                continue;
            }
            match best {
                None => best = Some(v),
                Some(b) if self.activity[v] > self.activity[b] => best = Some(v),
                Some(_) => {}
            }
        }
        best
    }

    /// Bumps `var`'s `VSIDS` activity by the current increment, rescaling **all**
    /// activities (and `var_inc`) by [`VSIDS_RESCALE`] when any exceeds
    /// [`VSIDS_RESCALE_LIMIT`], to avoid `f64` overflow. Rescaling multiplies every
    /// activity by the same positive factor, preserving their relative order — and
    /// hence every `pick_unassigned` decision — exactly (mirrors `proof_sat`).
    fn bump_var(&mut self, var: usize) {
        self.activity[var] += self.var_inc;
        if self.activity[var] > VSIDS_RESCALE_LIMIT {
            for a in &mut self.activity {
                *a *= VSIDS_RESCALE;
            }
            self.var_inc *= VSIDS_RESCALE;
        }
    }

    /// Decays activity by growing the bump increment (the `MiniSat` trick): future
    /// bumps weigh more, so older bumps fade geometrically. Called once per
    /// conflict.
    fn decay(&mut self) {
        self.var_inc /= VSIDS_DECAY;
    }

    /// The current Boolean value of `var` (its trail polarity), or `None` if it is
    /// unassigned. `pub(crate)` so the `QF_UFLRA` Boolean layer can read the
    /// theory-atom + interface assignment off a SAT leaf to rebuild and replay-check the
    /// combined model.
    pub(crate) fn value_of(&self, var: usize) -> Option<bool> {
        self.value.get(var).copied().flatten()
    }

    /// Snapshot of the current search state for budget/timeout diagnostics.
    pub(crate) fn stats(&self) -> DpllStats {
        DpllStats {
            vars: self.var_count,
            theory_atoms: self.atom_count,
            clauses: self.clauses.len(),
            original_clauses: self.num_original,
            learned_live: self.learned_live,
            learned_deleted: (self.clauses.len() - self.num_original) - self.learned_live,
            trail: self.trail.len(),
            decision_level: self.decision_level,
            decisions: self.decisions,
            conflicts: self.conflicts,
            conflicts_since_restart: self.conflicts_since_restart,
            restarts: self.restart_count - 1,
            reductions: self.reductions,
        }
    }

    /// Test-only: the number of 1-UIP conflict analyses run (the "the loop fires"
    /// diagnostic for the `QF_UFLRA` real-`CDCL(T)` layer, mirroring the `LRA` driver's
    /// own `analyze_fires` gate).
    #[cfg(test)]
    pub(crate) fn analyze_fires(&self) -> usize {
        self.diag.analyze_fires
    }

    /// Test-only: lowers the first-reduction budget so a small conflict-heavy
    /// fixture exercises [`Self::reduce_db`]. Must be set before [`Self::solve`].
    #[cfg(test)]
    pub(crate) fn set_reduce_first_for_test(&mut self, first: usize) {
        self.reduce_first_override = Some(first);
    }

    /// Test-only: the number of [`Self::reduce_db`] reductions performed.
    #[cfg(test)]
    pub(crate) fn reductions(&self) -> usize {
        self.reductions
    }

    /// Test-only: the number of [`Luby`](luby) restarts performed so far. The index
    /// starts at `1`, so the restart count is `restart_count - 1`.
    #[cfg(test)]
    pub(crate) fn restarts(&self) -> u64 {
        self.restart_count - 1
    }

    /// Test-only: lowers the restart unit so a small conflict-heavy fixture crosses
    /// the Luby trigger and exercises a real restart. Must be set before
    /// [`Self::solve`].
    #[cfg(test)]
    pub(crate) fn force_early_restart_for_test(&mut self) {
        self.restart_unit_override = Some(1);
    }

    /// Test-only: raises the restart unit so the Luby trigger is never crossed — the
    /// never-restart baseline for the verdict-invariance comparison. Must be set
    /// before [`Self::solve`].
    #[cfg(test)]
    pub(crate) fn disable_restarts_for_test(&mut self) {
        self.restart_unit_override = Some(usize::MAX);
    }

    /// Test-only: the number of learned clauses tombstoned by reductions so far
    /// (total stored learned clauses minus the live count).
    #[cfg(test)]
    pub(crate) fn deleted_learned_count(&self) -> usize {
        (self.clauses.len() - self.num_original) - self.learned_live
    }

    /// Test-only soundness check: no tombstoned clause is currently a *locked*
    /// reason on the trail (an active reason clause must never be deleted). Returns
    /// `true` when every assigned variable whose reason is a stored learned clause
    /// points at a live (non-deleted) clause.
    #[cfg(test)]
    pub(crate) fn no_deleted_active_reason(&self) -> bool {
        self.reason_clause
            .iter()
            .enumerate()
            .all(|(var, slot)| match slot {
                Some(cid) => self.value[var].is_none() || !self.deleted[*cid],
                None => true,
            })
    }

    /// Test-only: the summed length of every learned 1-UIP asserting clause.
    /// `pub(crate)` so the `QF_LIA` driver's in-source 1-UIP gate
    /// ([`crate::lia_online`]) can read the shorter-on-average improvement metric
    /// off the shared generic driver, exactly as the in-`LRA` gate does.
    #[cfg(test)]
    pub(crate) fn learned_len_total(&self) -> u64 {
        self.diag.learned_len_total
    }

    /// Test-only: the summed length of the corresponding full conflict clauses
    /// (`¬⋀core`) the old chronological scheme would have learned. Paired with
    /// [`Self::learned_len_total`] for the `QF_LIA` driver's shorter-on-average gate.
    #[cfg(test)]
    pub(crate) fn conflict_len_total(&self) -> u64 {
        self.diag.conflict_len_total
    }

    /// Test-only: the learned 1-UIP asserting clauses (those stored after the initial
    /// skeleton), each paired with `(is_theory_lemma, level0_atom_facts)`. The `QF_UFLRA`
    /// layer's 1-UIP-over-combination soundness gate re-validates every theory lemma with
    /// the trusted conjunctive decider, exactly as the `LRA` driver's gate does.
    #[cfg(test)]
    #[allow(clippy::type_complexity)]
    pub(crate) fn learned_lemmas(&self) -> Vec<(Vec<Lit>, bool, Vec<(usize, bool)>)> {
        let learned = &self.clauses[self.diag.initial_clauses..];
        learned
            .iter()
            .zip(self.diag.lemma_flags.iter())
            .zip(self.diag.lemma_level0.iter())
            .map(|((clause, &lemma), level0)| (clause.clone(), lemma, level0.clone()))
            .collect()
    }

    /// Runs the search. Returns `true` iff the skeleton is UNSAT under the theory,
    /// `false` on a Boolean- and theory-consistent total assignment.
    #[cfg(test)]
    pub(crate) fn solve<T: TheorySolver>(&mut self, theory: &mut T) -> bool {
        self.solve_with_deadline(theory, None)
            .expect("unbounded DPLL(T) solve cannot time out")
    }

    /// Runs the search with an optional wall-clock deadline. Returns `None` when
    /// the deadline is reached before a verdict is found.
    pub(crate) fn solve_with_deadline<T: TheorySolver>(
        &mut self,
        theory: &mut T,
        deadline: Option<Instant>,
    ) -> Option<bool> {
        loop {
            // Defense in depth against a non-monotone-theory livelock: bound the
            // main-loop iterations even with no deadline (the default `SolverConfig`
            // and `wasm32`). Sound — `None` (⇒ `Unknown` upstream) is a permitted
            // verdict — never a wrong sat/unsat. Mirrors `crate::cdclt::CdclT::solve`.
            if self.steps >= self.step_budget {
                self.step_budget_hit = true;
                // `step_budget_hit` is read only by tests, and this `None`
                // becomes an `UnknownKind::Timeout` whose detail says "timeout
                // in the online LRA driver" even when there is no deadline at
                // all -- which is precisely the case this budget exists for.
                // Recording the crossing is what makes the two tellable apart.
                crate::config_registry::note_crossed(
                    "crates/axeyum-solver/src/lra_online.rs::DEFAULT_STEP_BUDGET",
                    self.steps as u64,
                    self.step_budget as u64,
                );
                return None;
            }
            self.steps += 1;
            if deadline.is_some_and(|d| Instant::now() >= d) {
                return None;
            }
            match self.propagate(theory, deadline) {
                Ok(()) => {}
                Err(PropagationStop::Timeout) => return None,
                Err(PropagationStop::Conflict(conflict)) => {
                    if !self.learn_and_backjump(theory, &conflict) {
                        return Some(true);
                    }
                    continue;
                }
            }
            // Luby restart: once enough conflicts have accumulated, abandon the
            // current partial assignment and re-decide from the root. We backjump to
            // decision level 0 — undoing the trail, popping `theory` once per crossed
            // decision in lockstep (the same `backjump_to` discipline), so the theory
            // returns to exactly its level-0 (root) state. The learned-clause DB and
            // every `VSIDS` activity are preserved untouched, which is what makes a
            // restart help (better decisions over the accumulated clauses) and what
            // makes it verdict-invariant (the formula + clauses + root theory state
            // are unchanged, so sat/unsat cannot move). Only at a real decision
            // (`decision_level() > 0`) is there a partial assignment worth abandoning.
            if self.decision_level > 0 && self.conflicts_since_restart >= self.restart_limit() {
                self.backjump_to(theory, 0);
                self.conflicts_since_restart = 0;
                self.restart_count += 1;
                continue;
            }
            match self.pick_unassigned() {
                None => return Some(false),
                Some(var) => {
                    self.decision_level += 1;
                    self.decisions += 1;
                    theory.push();
                    // Phase saving: branch on the variable's last-settled polarity
                    // (its `saved_phase`, initialized to `true` so a never-yet-seen
                    // variable keeps the prior fixed `true`-first default). The
                    // variable choice came from VSIDS in `pick_unassigned`; only the
                    // polarity is the saved phase. Either polarity is a valid branch,
                    // so this is verdict-invariant.
                    let polarity = self.saved_phase[var];
                    if let Err(core) =
                        self.assign(theory, var, polarity, Cause::Decision, None, false)
                    {
                        let conflict = Conflict {
                            clause: Self::theory_conflict_clause(&core),
                            is_theory: true,
                        };
                        if !self.learn_and_backjump(theory, &conflict) {
                            return Some(true);
                        }
                    }
                }
            }
        }
    }

    /// Handles a conflict by 1-UIP analysis: learns the asserting clause, jumps
    /// non-chronologically to the backjump level, and enqueues the UIP literal as
    /// an implied assignment with the learned clause as its reason. `false` when
    /// the conflict is implied at level 0 (UNSAT) — there is nothing to assert.
    fn learn_and_backjump<T: TheorySolver>(&mut self, theory: &mut T, conflict: &Conflict) -> bool {
        let (learned, backjump, is_theory_lemma) =
            self.analyze_conflict(&conflict.clause, conflict.is_theory);
        // VSIDS decay: one step per conflict, so the activity recency window mirrors
        // `axeyum_cnf::proof_sat`. Heuristic only — does not affect the verdict.
        self.decay();
        // Count this conflict toward the next Luby restart. `learn_and_backjump` is
        // the single chokepoint every conflict (Boolean or theory) routes through,
        // so one bump here counts each conflict exactly once. Heuristic only.
        self.conflicts_since_restart += 1;
        self.conflicts += 1;
        #[cfg(test)]
        {
            self.diag.analyze_fires += 1;
            self.diag.conflict_len_total +=
                u64::try_from(conflict.clause.len()).expect("clause length fits u64");
        }
        if learned.is_empty() {
            return false;
        }
        #[cfg(test)]
        {
            // Only non-empty learned clauses are stored in `clauses`; keep the
            // length-total and lemma-flag streams aligned with that storage.
            self.diag.learned_len_total +=
                u64::try_from(learned.len()).expect("clause length fits u64");
            self.diag.lemma_flags.push(is_theory_lemma);
            // The level-0 atom facts the lemma rests on (analyze drops them as
            // unconditional). The conflict was analyzed against the current trail,
            // so capture the level-0 atom prefix now, before backjumping.
            let level0: Vec<(usize, bool)> = self
                .trail
                .iter()
                .filter(|&&(v, _, _)| self.level[v] == 0 && v < self.atom_count)
                .map(|&(v, val, _)| (v, val))
                .collect();
            self.diag.lemma_level0.push(level0);
        }
        self.backjump_to(theory, backjump);
        let uip = learned[0];
        let reason = if learned.len() == 1 {
            None
        } else {
            Some(learned.clone())
        };
        // The clause's LBD is the number of distinct decision levels among its
        // literals, measured *now* (post-backjump): the UIP is at `backjump` and
        // every other literal is at or below it, the standard learning-time LBD.
        let lbd = self.compute_lbd(&learned);
        let clause_id = self.clauses.len();
        // The just-pushed clause is the UIP's reason exactly when it has the other
        // literals to force it (`reason.is_some()`); a unit learned clause asserts
        // the UIP at level 0 with no reason clause, so it is never locked.
        let uip_locked_by_clause = reason.is_some();
        self.clauses.push(learned);
        self.register_learned(lbd);
        // Enqueue the UIP literal. At the backjump level its theory assertion is
        // consistent (the asserting clause is an entailed resolvent), but a
        // *theory* conflict can still surface here — re-analyze that conflict. The
        // learned clause is the UIP's reason, a theory clause iff it is a theory
        // lemma. Record the clause index as the UIP's reason clause so `reduce_db`
        // protects it while it is locked.
        let assigned = self.assign(
            theory,
            uip.var,
            uip.positive,
            Cause::Implied,
            reason,
            is_theory_lemma,
        );
        if uip_locked_by_clause {
            self.reason_clause[uip.var] = Some(clause_id);
        }
        // Database reduction (Glucose/MiniSat schedule): once the live learned
        // count exceeds the growing budget, tombstone the worst half. Sound: every
        // learned clause is a redundant resolvent, so deleting one never changes
        // sat/unsat — see `reduce_db`. Run here (after the backjump + enqueue,
        // before the next propagation) so the trail and reasons are consistent.
        if self.learned_live > self.reduce_budget() {
            self.reduce_db();
            self.reductions += 1;
        }
        match assigned {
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

    /// Literal-block distance of a learned clause: the number of distinct decision
    /// levels among its literals' current assignments. Computed at learning time,
    /// when every literal of the clause is assigned. `LBD <= GLUE_LBD` "glue"
    /// clauses are the most valuable and are kept permanently by [`Self::reduce_db`].
    fn compute_lbd(&self, clause: &[Lit]) -> usize {
        let mut levels: Vec<usize> = clause.iter().map(|lit| self.level[lit.var]).collect();
        levels.sort_unstable();
        levels.dedup();
        levels.len()
    }

    /// Registers a freshly learned clause's deletion metadata: its `LBD`, a fresh
    /// monotone activity stamp, a live (non-deleted) tombstone, and bumps the live
    /// learned count. Keeps the per-clause metadata vectors aligned with
    /// [`Self::clauses`] by index.
    fn register_learned(&mut self, lbd: usize) {
        self.lbd.push(lbd);
        self.cla_activity.push(self.cla_inc);
        self.deleted.push(false);
        self.learned_live += 1;
        // Advance the stamp so the next learned clause is strictly fresher. A tiny
        // additive step keeps the sequence deterministic and overflow-free over any
        // realistic conflict count.
        self.cla_inc += 1.0;
    }

    /// The learned-clause budget for the current reduction round (additive
    /// schedule: grows by [`REDUCE_INC`] after each reduction).
    fn reduce_budget(&self) -> usize {
        #[cfg(test)]
        let first = self.reduce_first_override.unwrap_or(REDUCE_FIRST);
        #[cfg(not(test))]
        let first = REDUCE_FIRST;
        first + REDUCE_INC * self.reductions
    }

    /// Conflicts allowed before the next [`Luby`](luby) restart, namely
    /// `luby(restart_count)` scaled by [`LUBY_UNIT`]. A pure function of
    /// `restart_count`, so the schedule — and hence the trajectory — is deterministic.
    /// Saturates on the (astronomically unreachable) overflow rather than wrapping,
    /// so a huge index never spuriously restarts.
    fn restart_limit(&self) -> usize {
        #[cfg(test)]
        let unit = self.restart_unit_override.unwrap_or(LUBY_UNIT);
        #[cfg(not(test))]
        let unit = LUBY_UNIT;
        usize::try_from(luby(self.restart_count))
            .unwrap_or(usize::MAX)
            .saturating_mul(unit)
    }

    /// Is learned clause `cid` currently *locked* — the reason for an assigned
    /// literal on the trail? A locked learned clause must not be deleted: it is
    /// needed for conflict analysis / backjump over that literal. (Reasons are
    /// stored as cloned literal vectors, so a deletion could not actually dangle a
    /// trail index, but protecting locked clauses keeps the search's implication
    /// graph re-derivable and mirrors the Glucose protocol exactly.)
    fn is_locked(&self, cid: usize) -> bool {
        self.clauses[cid].first().is_some_and(|lit| {
            self.value[lit.var].is_some() && self.reason_clause[lit.var] == Some(cid)
        })
    }

    /// Glucose/MiniSat `reduceDB`: tombstone the worst half of the deletion-eligible
    /// learned clauses, protecting originals, glue (`LBD <= GLUE_LBD`) clauses, and
    /// locked clauses (a current reason on the trail). Worst-first order is by
    /// descending `LBD` (higher = less valuable), then ascending activity (staler
    /// first), then descending clause index — a total, deterministic order (no
    /// hash-map iteration). Deletion is by tombstone (the slot is kept, not
    /// reused), so every clause index — and thus the `clauses[num_original..]`
    /// learned stream the diagnostics align with — stays stable.
    ///
    /// Soundness: every learned clause is a 1-UIP resolvent entailed by the input
    /// clauses plus the theory, so it is redundant; removing a redundant clause
    /// cannot change the formula's models, hence never flips sat/unsat. Only
    /// learned, non-locked clauses are ever removed.
    fn reduce_db(&mut self) {
        let mut candidates: Vec<usize> = (self.num_original..self.clauses.len())
            .filter(|&cid| !self.deleted[cid] && self.lbd[cid] > GLUE_LBD && !self.is_locked(cid))
            .collect();
        if candidates.is_empty() {
            return;
        }
        candidates.sort_by(|&x, &y| {
            self.lbd[y]
                .cmp(&self.lbd[x])
                .then_with(|| {
                    self.cla_activity[x]
                        .partial_cmp(&self.cla_activity[y])
                        .unwrap_or(core::cmp::Ordering::Equal)
                })
                .then_with(|| y.cmp(&x))
        });
        let to_delete = candidates.len() / 2;
        for &cid in candidates.iter().take(to_delete) {
            self.deleted[cid] = true;
            self.learned_live -= 1;
        }
    }
}

/// Tseitin encoder from the typed Boolean IR into a CNF skeleton, with the first
/// `atom_terms.len()` variables reserved for the registered LRA atoms (numbered
/// to match [`LraTheory`]).
pub(crate) struct Encoder {
    pub(crate) term_var: HashMap<TermId, usize>,
    pub(crate) var_count: usize,
    /// Which connectives this encoder is allowed to cover; see
    /// [`SkeletonEncoding`].
    encoding: SkeletonEncoding,
}

/// Which Boolean connectives the skeleton encoder covers.
///
/// A policy object rather than a fixed list because widening the encoder is a
/// **routing** change: a shape it declines sends the whole query to a different
/// engine, and the only way to attribute a measured difference to the widening
/// is to be able to run both arms from one binary. [`SkeletonEncoding::legacy`]
/// is the pre-2026-09-08 coverage exactly.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct SkeletonEncoding {
    /// Cover Boolean equality (`iff`), i.e. `(= a b)` at [`Sort::Bool`].
    pub(crate) bool_eq: bool,
}

impl SkeletonEncoding {
    /// The shipped coverage.
    pub(crate) const fn new() -> Self {
        Self { bool_eq: true }
    }

    /// The pre-2026-09-08 coverage: no Boolean equality, so every assertion
    /// containing an `iff` declines the whole online route.
    pub(crate) const fn legacy() -> Self {
        Self { bool_eq: false }
    }
}

impl Default for SkeletonEncoding {
    fn default() -> Self {
        Self::new()
    }
}

impl Encoder {
    pub(crate) fn new(atom_terms: &[TermId]) -> Self {
        Self::with_encoding(atom_terms, crate::lra_route::configured().encoding)
    }

    pub(crate) fn with_encoding(atom_terms: &[TermId], encoding: SkeletonEncoding) -> Self {
        let mut term_var = HashMap::new();
        for (i, &t) in atom_terms.iter().enumerate() {
            term_var.insert(t, i);
        }
        Self {
            term_var,
            var_count: atom_terms.len(),
            encoding,
        }
    }

    fn fresh(&mut self) -> usize {
        let v = self.var_count;
        self.var_count += 1;
        v
    }

    /// Encodes Boolean term `t`, returning the variable whose truth equals `t`,
    /// or `None` for structure outside the supported connectives (sound give-up).
    pub(crate) fn encode(
        &mut self,
        arena: &TermArena,
        t: TermId,
        clauses: &mut Vec<Vec<Lit>>,
    ) -> Option<usize> {
        if let Some(&v) = self.term_var.get(&t) {
            return Some(v);
        }
        let mut pending = vec![(t, false)];
        while let Some((current, children_ready)) = pending.pop() {
            if self.term_var.contains_key(&current) {
                continue;
            }
            let v = match arena.node(current) {
                TermNode::Symbol(_) if arena.sort_of(current) == Sort::Bool => self.fresh(),
                TermNode::BoolConst(b) => {
                    let value = *b;
                    let g = self.fresh();
                    clauses.push(vec![Lit {
                        var: g,
                        positive: value,
                    }]);
                    g
                }
                TermNode::App { args, .. } if !children_ready => {
                    pending.push((current, true));
                    pending.extend(args.iter().rev().map(|&arg| (arg, false)));
                    continue;
                }
                TermNode::App { op, args } => self.encode_app(arena, *op, args, clauses)?,
                _ => return None,
            };
            self.term_var.insert(current, v);
        }
        self.term_var.get(&t).copied()
    }

    fn encode_app(
        &mut self,
        arena: &TermArena,
        op: Op,
        args: &[TermId],
        clauses: &mut Vec<Vec<Lit>>,
    ) -> Option<usize> {
        let lits: Vec<Lit> = args
            .iter()
            .map(|a| {
                self.term_var.get(a).copied().map(|var| Lit {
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
                clauses.push(vec![gl.negate(), a.negate()]);
                clauses.push(vec![gl, *a]);
            }
            (Op::BoolAnd, [a, b]) => {
                clauses.push(vec![gl.negate(), *a]);
                clauses.push(vec![gl.negate(), *b]);
                clauses.push(vec![a.negate(), b.negate(), gl]);
            }
            (Op::BoolOr, [a, b]) => {
                clauses.push(vec![gl, a.negate()]);
                clauses.push(vec![gl, b.negate()]);
                clauses.push(vec![gl.negate(), *a, *b]);
            }
            (Op::BoolImplies, [a, b]) => {
                clauses.push(vec![gl, *a]);
                clauses.push(vec![gl, b.negate()]);
                clauses.push(vec![gl.negate(), a.negate(), *b]);
            }
            // Boolean equality (`iff`). Behind [`SkeletonEncoding::bool_eq`]
            // because it is the gap that decided a route: measured 2026-09-08,
            // ALL 22 `QF_LRA` files bound by the offline lazy-SMT loop printed
            // `online_probe=skeleton-unsupported`, and every one of them was
            // there because this arm was missing. The offline abstractor has
            // covered the same shape since it was written (`dpll_t.rs`,
            // `Op::Eq if sort_of(args[0]) == Bool`), so the two halves of one
            // route disagreed about the input language and the weaker half
            // silently took every query the stronger half could not parse.
            //
            // **A local workaround that documents a shared defect is how a bug
            // survives.** `dl_online` hit this exact missing case on the
            // `fischer` family and routed around it in its own scan — see
            // `dl_online.rs`'s `bool_eq_gates`, whose comment reads "The
            // skeleton encoder has no `Eq` case, so these carry their own
            // `XNOR` gate rather than making the query fall through". That note
            // was correct, was written down, and was left where only a reader of
            // `dl_online` would find it. The encoder was never fixed, so
            // `QF_LRA` — which had no such workaround — lost the whole
            // division's hardest family to the fallback route for as long as
            // nobody read both files. Fix the shared thing, or the next
            // consumer pays it again.
            //
            // Sort-guarded: a REAL equality is a registered atom and never
            // reaches here, and an equality at any other sort has unencodable
            // operands whose lookup already failed above. The guard is what
            // makes that an assertion rather than a coincidence.
            (Op::Eq, [a, b]) if self.encoding.bool_eq && arena.sort_of(args[0]) == Sort::Bool => {
                clauses.push(vec![gl.negate(), a.negate(), *b]);
                clauses.push(vec![gl.negate(), *a, b.negate()]);
                clauses.push(vec![gl, *a, *b]);
                clauses.push(vec![gl, a.negate(), b.negate()]);
            }
            (Op::BoolXor, [a, b]) => {
                clauses.push(vec![gl.negate(), *a, *b]);
                clauses.push(vec![gl.negate(), a.negate(), b.negate()]);
                clauses.push(vec![gl, a.negate(), *b]);
                clauses.push(vec![gl, *a, b.negate()]);
            }
            (Op::Ite, [c, x, y]) => {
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

/// Collects the distinct real order/equality atoms in `term`, in a stable
/// left-to-right scan (so atom indexing is deterministic).
pub(crate) fn collect_lra_atoms(
    arena: &TermArena,
    term: TermId,
    out: &mut Vec<TermId>,
    seen: &mut HashSet<TermId>,
) {
    // Memoize EVERY visited node (not just atoms): the assertion is a shared DAG,
    // so a subterm reachable by many paths would be re-descended once per path —
    // exponential in the sharing depth, a deadline-blind hang before the DPLL loop
    // is even entered (the same class as the str.replace×membership hole fixed in
    // `collect_lia_atoms`). Verdict-neutral: `out` still holds the distinct atoms.
    if !seen.insert(term) {
        return;
    }
    if is_lra_atom(arena, term) {
        out.push(term);
        return;
    }
    if let TermNode::App { args, .. } = arena.node(term) {
        for &a in args {
            collect_lra_atoms(arena, a, out, seen);
        }
    }
}

/// Whether `term` is a linear-real order atom (`<,<=,>,>=`) or a real equality
/// atom — the atoms this online theory abstracts.
fn is_lra_atom(arena: &TermArena, term: TermId) -> bool {
    match arena.node(term) {
        TermNode::App {
            op: Op::RealLt | Op::RealLe | Op::RealGt | Op::RealGe,
            ..
        } => true,
        TermNode::App { op: Op::Eq, args } => is_real(arena, args[0]),
        _ => false,
    }
}

/// Decides a `QF_LRA` query (an arbitrary Boolean combination of linear real
/// order/equality atoms) by the **online** `DPLL(T)` loop, returning a
/// **replay-checked** model on `sat`. The warm analogue of
/// [`crate::dpll_t::check_with_lra_dpll`].
///
/// The Boolean skeleton (over the distinct real atoms plus any Boolean leaves) is
/// searched by a self-contained `DPLL(T)` driver that keeps one backtrackable
/// [`LraTheory`] in lockstep; on a Boolean- and theory-consistent total
/// assignment it builds a candidate real model and **replays it against the
/// original assertions** — the soundness gate, so a model the incremental theory
/// cannot justify yields [`CheckResult::Unknown`], never a wrong `sat`. `unsat`
/// is a sound refutation (only ever returned at a root-level conflict).
///
/// Returns [`CheckResult::Unknown`] when there are no LRA atoms, the Boolean
/// skeleton has structure the encoder does not cover, or an arithmetic overflow
/// made the feasibility check inconclusive.
///
/// # Errors
///
/// Never returns `Err` in this slice (every give-up is a conservative
/// [`CheckResult::Unknown`]); the [`SolverError`] return type matches
/// [`crate::dpll_t::check_with_lra_dpll`] for interchange so a future stricter
/// variant can surface [`SolverError::Unsupported`].
pub fn check_qf_lra_online(
    arena: &TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<CheckResult, SolverError> {
    let deadline = config.timeout.and_then(|t| Instant::now().checked_add(t));
    // Distinct real atoms over the whole assertion set become the theory's atom
    // indices and the first `atom_count` skeleton variables.
    let mut atom_terms: Vec<TermId> = Vec::new();
    let mut seen = HashSet::new();
    for &a in assertions {
        collect_lra_atoms(arena, a, &mut atom_terms, &mut seen);
    }
    if atom_terms.is_empty() {
        return Ok(CheckResult::Unknown(unknown(
            "no linear-real atoms for the online LRA path",
        )));
    }

    let mut enc = Encoder::new(&atom_terms);
    let mut clauses: Vec<Vec<Lit>> = Vec::new();
    for &assertion in assertions {
        let Some(top) = enc.encode(arena, assertion, &mut clauses) else {
            return Ok(CheckResult::Unknown(unknown(
                "boolean skeleton outside the online LRA encoder",
            )));
        };
        clauses.push(vec![Lit {
            var: top,
            positive: true,
        }]);
    }

    let atom_count = atom_terms.len();
    let mut theory = match LraTheory::try_new_with_deadline(arena, &atom_terms, deadline) {
        Ok(theory) => theory,
        Err(LraTheoryBuildStop::Deadline) => {
            return Ok(CheckResult::Unknown(UnknownReason {
                kind: UnknownKind::Timeout,
                detail: "timeout while constructing the online LRA theory".to_owned(),
            }));
        }
        Err(LraTheoryBuildStop::ResourceLimit) => {
            return Ok(CheckResult::Unknown(UnknownReason {
                kind: UnknownKind::ResourceLimit,
                detail: "online LRA normalization node ceiling exceeded".to_owned(),
            }));
        }
        // ADR-1752: the same refusal the CDCL(T) route gives, with the numbers.
        Err(LraTheoryBuildStop::MemoryBudget {
            estimated_bytes,
            budget_bytes,
            atoms,
            vars,
        }) => {
            return Ok(CheckResult::Unknown(UnknownReason {
                kind: UnknownKind::ResourceLimit,
                detail: format!(
                    "online LRA memory budget exceeded: projected {} MiB > budget {} MiB \
                     at {atoms} atoms over {vars} variables",
                    estimated_bytes / (1024 * 1024),
                    budget_bytes / (1024 * 1024),
                ),
            }));
        }
    };

    let mut solver = Dpll::new(enc.var_count, atom_count, clauses);
    match solver.solve_with_deadline(&mut theory, deadline) {
        Some(true) => return Ok(CheckResult::Unsat),
        Some(false) => {}
        None => {
            return Ok(CheckResult::Unknown(UnknownReason {
                kind: UnknownKind::Timeout,
                detail: "timeout in the online LRA driver".to_owned(),
            }));
        }
    }
    // Theory-consistent total assignment: build a model, add any Boolean leaves
    // from the final DPLL assignment, and replay it.
    match theory.real_model() {
        Some(mut model) => {
            add_boolean_leaf_values(arena, &enc, atom_count, &solver, &mut model);
            if replays(arena, assertions, &model) {
                Ok(CheckResult::Sat(model))
            } else {
                Ok(CheckResult::Unknown(unknown(
                    "online LRA model did not replay (arithmetic outside the incremental engine)",
                )))
            }
        }
        _ => Ok(CheckResult::Unknown(unknown(
            "online LRA model did not replay (arithmetic outside the incremental engine)",
        ))),
    }
}

fn add_boolean_leaf_values(
    arena: &TermArena,
    enc: &Encoder,
    atom_count: usize,
    solver: &Dpll,
    model: &mut Model,
) {
    for (&term, &var) in &enc.term_var {
        if var < atom_count {
            continue;
        }
        if let TermNode::Symbol(symbol) = arena.node(term)
            && arena.sort_of(term) == Sort::Bool
            && let Some(value) = solver.value_of(var)
        {
            model.set(*symbol, Value::Bool(value));
        }
    }
}

/// Whether `model` satisfies every assertion under the ground evaluator. Any
/// non-`true` or evaluation error makes it not replay (→ `Unknown`, never a
/// wrong `sat`).
pub(crate) fn replays(arena: &TermArena, assertions: &[TermId], model: &Model) -> bool {
    let mut assignment = Assignment::new();
    for (symbol, value) in model.iter() {
        assignment.set(symbol, value);
    }
    assertions
        .iter()
        .all(|&a| matches!(eval(arena, a, &assignment), Ok(Value::Bool(true))))
}

/// Test-only diagnostic run of the online LRA driver over a conjunction of
/// `assertions`: returns the verdict (`true` = UNSAT), the registered atom terms,
/// the atom count, the learned 1-UIP asserting clauses, and the fires/length
/// diagnostics. Mirrors the setup of [`check_qf_lra_online`]. Used by the
/// in-source soundness tests to confirm each learned clause is entailed and that
/// 1-UIP fired and shrank the learned clauses below the full conflict cores.
#[cfg(test)]
struct OnlineDiag {
    atom_terms: Vec<TermId>,
    atom_count: usize,
    learned: Vec<Vec<Lit>>,
    /// Aligned with `learned`: whether each stored clause is a pure theory lemma.
    lemma_flags: Vec<bool>,
    /// Aligned with `learned`: the level-0 atom facts each lemma rests on.
    lemma_level0: Vec<Vec<(usize, bool)>>,
    analyze_fires: usize,
    learned_len_total: u64,
    conflict_len_total: u64,
    minimize_fires: usize,
    minimize_removed_total: u64,
}

#[cfg(test)]
fn run_online_diag(arena: &TermArena, assertions: &[TermId]) -> Option<OnlineDiag> {
    let mut atom_terms: Vec<TermId> = Vec::new();
    let mut seen = HashSet::new();
    for &a in assertions {
        collect_lra_atoms(arena, a, &mut atom_terms, &mut seen);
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
    let mut builder = AtomBuilder::default();
    let atoms: Vec<AtomKind> = atom_terms
        .iter()
        .map(|&t| builder.build(arena, t))
        .collect();
    let nvars = builder.vars.len();
    let mut atoms = atoms;
    let forms = assign_forms(&mut atoms);
    let simplex =
        build_simplex_engine(&mut atoms, nvars, TableauAdmission::DenseCells).map(RefCell::new);
    // Order-preserving scan filter for `propagate_bounds`; see the field docs.
    let propagatable = propagatable_atoms(&atoms, forms);
    let implied = implied_state(nvars, &atoms);
    let mut theory = LraTheory {
        atoms,
        nvars,
        live: Vec::new(),
        assigned: vec![None; atom_count],
        assigned_log: Vec::new(),
        trail: Vec::new(),
        vars: builder.vars,
        deadline: None,
        simplex,
        deferred_final_check: false,
        bound_lower: vec![None; forms],
        bound_upper: vec![None; forms],
        bound_log: Vec::new(),
        budget_bytes: DEFAULT_ONLINE_LRA_BUDGET_BYTES,
        propagatable,
        propagations_offered: 0,
        assert_partial_conflicts: 0,
        bound_scan_calls: 0,
        bound_scan_atoms: 0,
        final_check_conflicts: 0,
        final_check_core_literals: 0,
        final_check_core_widenings: 0,
        final_check_live_rows: 0,
        implied,
        diseq_split: false,
        split_of: BTreeMap::new(),
        pending_new_atoms: 0,
        diseq_splits: 0,
        diseq_split_conflicts: 0,
    };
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
        lemma_level0: solver.diag.lemma_level0,
        analyze_fires: solver.diag.analyze_fires,
        learned_len_total: solver.diag.learned_len_total,
        conflict_len_total: solver.diag.conflict_len_total,
        minimize_fires: solver.diag.minimize_fires,
        minimize_removed_total: solver.diag.minimize_removed_total,
    })
}

/// A classified `unknown` reason for the online LRA path.
fn unknown(detail: &str) -> UnknownReason {
    UnknownReason {
        kind: UnknownKind::Incomplete,
        detail: detail.to_owned(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    fn rconst(arena: &mut TermArena, n: i128) -> TermId {
        arena.real_const(Rational::integer(n))
    }

    fn rvar(arena: &mut TermArena, name: &str) -> TermId {
        let s = arena.declare(name, Sort::Real).expect("declare real");
        arena.var(s)
    }

    /// Every model of `clauses` over `vars` Boolean variables.
    ///
    /// Small and exhaustive on purpose: the question a Tseitin arm has to answer
    /// is what its clauses MEAN, and a semantic check over every assignment is
    /// the only form of that answer which cannot be satisfied by clauses that
    /// merely parse.
    fn models(clauses: &[Vec<Lit>], vars: usize) -> Vec<Vec<bool>> {
        (0..(1usize << vars))
            .map(|bits| (0..vars).map(|v| bits >> v & 1 == 1).collect::<Vec<bool>>())
            .filter(|assignment| {
                clauses
                    .iter()
                    .all(|clause| clause.iter().any(|lit| assignment[lit.var] == lit.positive))
            })
            .collect()
    }

    /// The encoder gap that decided a route, in both arms.
    ///
    /// `(= p q)` at [`Sort::Bool`] is what the offline abstractor has always
    /// covered (`dpll_t.rs`) and the online encoder did not, so every `QF_LRA`
    /// file containing an `iff` declined the online CDCL(T) engine and took the
    /// offline lazy-SMT loop instead. The legacy arm must still decline — it is
    /// the baseline the measurement is a ratio against — and the shipped arm
    /// must encode the connective **correctly**, which is asserted over every
    /// assignment rather than by counting clauses.
    #[test]
    fn boolean_equality_declines_on_the_legacy_arm_and_means_iff_on_the_shipped_one() {
        let mut arena = TermArena::new();
        let p = arena.declare("iff_p", Sort::Bool).expect("declare p");
        let q = arena.declare("iff_q", Sort::Bool).expect("declare q");
        let (p, q) = (arena.var(p), arena.var(q));
        let iff = arena.eq(p, q).expect("p = q");

        let mut legacy = Encoder::with_encoding(&[], SkeletonEncoding::legacy());
        let mut legacy_clauses = Vec::new();
        assert!(
            legacy.encode(&arena, iff, &mut legacy_clauses).is_none(),
            "the legacy arm must decline a Boolean equality, or it is not the baseline"
        );

        let mut shipped = Encoder::with_encoding(&[], SkeletonEncoding::new());
        let mut clauses = Vec::new();
        let top = shipped
            .encode(&arena, iff, &mut clauses)
            .expect("the shipped arm covers a Boolean equality");
        let pv = shipped.term_var[&p];
        let qv = shipped.term_var[&q];

        let models = models(&clauses, shipped.var_count);
        assert_eq!(
            models.len(),
            4,
            "the gate defines its own variable and constrains nothing else, so exactly \
             the four (p, q) rows survive: {models:?}"
        );
        for model in &models {
            assert_eq!(
                model[top],
                model[pv] == model[qv],
                "the gate variable must equal `p <-> q` at {model:?}"
            );
        }
    }

    #[test]
    fn tseitin_encoder_survives_a_deep_boolean_spine() {
        const DEPTH: usize = 100_000;

        let mut arena = TermArena::new();
        let x = rvar(&mut arena, "deep_encode_x");
        let zero = rconst(&mut arena, 0);
        let atom = arena.real_ge(x, zero).expect("x>=0");
        let mut root = atom;
        for _ in 0..DEPTH {
            root = arena.not(root).expect("deep Boolean spine");
        }

        let mut encoder = Encoder::new(&[atom]);
        let mut clauses = Vec::new();
        let top = encoder
            .encode(&arena, root, &mut clauses)
            .expect("encodable Boolean spine");
        assert_eq!(top, DEPTH);
        assert_eq!(encoder.var_count, DEPTH + 1);
        assert_eq!(clauses.len(), DEPTH * 2);
    }

    #[test]
    fn atom_normalization_ceiling_declines_and_near_miss_is_admitted() {
        let mut arena = TermArena::new();
        let vars: Vec<TermId> = (0..4).map(|i| rvar(&mut arena, &format!("x{i}"))).collect();
        let sum01 = arena.real_add(vars[0], vars[1]).expect("linear sum");
        let sum012 = arena.real_add(sum01, vars[2]).expect("linear sum");
        let sum = arena.real_add(sum012, vars[3]).expect("linear sum");
        let zero = rconst(&mut arena, 0);
        let atom = arena.real_ge(sum, zero).expect("linear atom");

        let limits = NormalizationLimits {
            nodes: 64,
            coefficient_work: 8,
            cached_coefficients: 64,
            budget_bytes: 8 * BYTES_PER_LRA_COEFFICIENT,
        };
        let mut exhausted = AtomBuilder::with_limits(None, limits);
        assert!(matches!(
            exhausted.build(&arena, atom),
            AtomKind::Unsupported
        ));
        // ADR-1752: a coefficient ceiling is a MEMORY ceiling now, so its stop
        // carries the numbers rather than being an opaque `ResourceLimit`.
        assert!(
            matches!(
                exhausted.stop,
                Some(LraTheoryBuildStop::MemoryBudget { .. })
            ),
            "coefficient exhaustion reports the budget: {:?}",
            exhausted.stop
        );

        let limits = NormalizationLimits {
            coefficient_work: 32,
            ..limits
        };
        let mut admitted = AtomBuilder::with_limits(None, limits);
        assert!(matches!(
            admitted.build(&arena, atom),
            AtomKind::Order { .. }
        ));
        assert_eq!(admitted.stop, None);
        assert!(admitted.cached_coefficients <= limits.cached_coefficients);
    }

    #[test]
    fn expired_deadline_stops_incremental_feasibility_and_model_rebuild() {
        let mut arena = TermArena::new();
        let x = rvar(&mut arena, "x");
        let zero = rconst(&mut arena, 0);
        let ge = arena.real_ge(x, zero).expect("x>=0");
        let deadline = Some(Instant::now());
        let mut theory = LraTheory::new(&arena, &[ge]).with_deadline(deadline);

        // A timed-out theory check is inconclusive, never a fabricated conflict.
        assert!(theory.assert(0, true).is_ok());
        assert!(matches!(theory.feasibility(), Feasibility::Unknown));
        assert!(theory.real_model().is_none());
        assert!(theory.propagate().is_empty());
    }

    /// The rewiring must not be inert: an ordinary `QF_LRA` atom set is decided by
    /// the **warm simplex**, not by the Fourier–Motzkin fallback. Without this the
    /// engine could silently stop being built and every measurement would be a
    /// measurement of Fourier–Motzkin again.
    #[test]
    fn ordinary_atom_sets_are_decided_by_the_warm_simplex() {
        let mut arena = TermArena::new();
        let x = rvar(&mut arena, "x");
        let y = rvar(&mut arena, "y");
        let zero = rconst(&mut arena, 0);
        let a = arena.real_ge(x, zero).expect("x>=0");
        let b = arena.real_lt(y, zero).expect("y<0");
        let theory = LraTheory::new(&arena, &[a, b]);
        assert!(
            theory.uses_simplex(),
            "the warm simplex must be the engine for a small LRA atom set"
        );
        // One row per (atom, polarity slot).
        let engine = theory.simplex.as_ref().expect("engine").borrow();
        // One row per ORDER atom (both polarities share the slack).
        assert_eq!(engine.row_atom, vec![0, 1]);
    }

    /// S4: the implied-bound tables are indexed by **linear form**, not by
    /// variable, so an asserted bound on `x + y` settles every unassigned atom
    /// bounding the same form — including one written at a different scale.
    ///
    /// Positive and negative in one test, because a propagator that emits
    /// everything passes any purely positive test: `x + y ≤ 3` must entail
    /// `2x + 2y ≤ 8` (the same form at `≤ 4`, looser) and must **not** entail
    /// `2x + 2y ≤ 4` (the same form at `≤ 2`, tighter — genuinely undecided).
    #[test]
    fn an_asserted_form_bound_entails_looser_atoms_on_that_form_and_no_others() {
        let mut arena = TermArena::new();
        let x = rvar(&mut arena, "x");
        let y = rvar(&mut arena, "y");
        let two = rconst(&mut arena, 2);
        let sum = arena.real_add(x, y).expect("x+y");
        let two_x = arena.real_mul(two, x).expect("2x");
        let two_y = arena.real_mul(two, y).expect("2y");
        let double = arena.real_add(two_x, two_y).expect("2x+2y");
        let three = rconst(&mut arena, 3);
        let eight = rconst(&mut arena, 8);
        let four = rconst(&mut arena, 4);
        // atom 0: x + y ≤ 3     atom 1: 2x + 2y ≤ 8 (⇔ x + y ≤ 4, looser)
        // atom 2: 2x + 2y ≤ 4 (⇔ x + y ≤ 2, tighter)
        let a0 = arena.real_le(sum, three).expect("x+y<=3");
        let a1 = arena.real_le(double, eight).expect("2x+2y<=8");
        let a2 = arena.real_le(double, four).expect("2x+2y<=4");

        let mut theory = LraTheory::new(&arena, &[a0, a1, a2]).with_deferred_final_check();
        assert!(theory.assert(0, true).is_ok(), "x+y<=3 alone is feasible");

        let mut queue = PropagationQueue::default();
        theory.propagate_into(&mut queue);
        let emitted: Vec<(usize, bool)> = queue
            .entries()
            .iter()
            .map(|(lit, _)| (lit.atom, lit.value))
            .collect();
        assert!(
            emitted.contains(&(1, true)),
            "x+y<=3 entails 2x+2y<=8; emitted {emitted:?}"
        );
        assert!(
            !emitted.iter().any(|&(atom, _)| atom == 2),
            "x+y<=3 does NOT decide 2x+2y<=4 either way; emitted {emitted:?}"
        );
        // The explanation must be exactly the asserted literal that holds the bound.
        let (_, reason) = queue
            .entries()
            .iter()
            .find(|(lit, _)| lit.atom == 1)
            .expect("the entailed literal is present");
        let TheoryExplanation::Eager(lits) = reason else {
            panic!("the bound propagator materialises its reason");
        };
        assert_eq!(
            lits.as_slice(),
            &[TheoryLit {
                atom: 0,
                value: true
            }],
            "the reason is the single asserted atom holding the bound"
        );
    }

    /// **This is the test the Fourier–Motzkin memory bound is pinned by**, and
    /// it exists because two admission-time projections were shipped and both
    /// were measured wrong, in opposite directions.
    ///
    /// When the dense tableau does not fit, feasibility falls back to
    /// Fourier–Motzkin, which is the one engine here with no memory bound of its
    /// own. `MAX_FM_CONSTRAINTS` caps how many constraints ONE elimination step
    /// may produce and says nothing about the bytes behind them, because every
    /// produced constraint carries a multiplier vector as long as the original
    /// system. The flat `MAX_ONLINE_LRA_ATOMS` capped atoms, which capped that
    /// length, which kept the fallback away from large systems — a protection its
    /// own doc never mentioned.
    ///
    /// Removing the cap and projecting instead was tried twice:
    ///
    /// - on the **tableau** size, which also refused
    ///   `QF_LRA/TM/p5-driverlogNumeric_s9.smt2`, decided `unsat` by the fallback
    ///   in 0.17 s at 33 MB;
    /// - on Fourier–Motzkin's **entry** cost (`n²`), which
    ///   `QF_LRA/miplib/danoint-266.smt2` passed and then aborted at **7.8 GB
    ///   after 11 s**, having previously declined in 0.04 s at 15 MB.
    ///
    /// Neither can work, and the reason is not that the constant was mistuned:
    /// how far one elimination step actually expands is a property of the data,
    /// not of the atom or variable count. So the bound lives where the allocation
    /// is, and this test drives it there — a system that must decline, and a
    /// system that must still be DECIDED, through the same fallback.
    #[test]
    fn the_fourier_motzkin_fallback_declines_on_bytes_instead_of_allocating() {
        // `count` constraints `x_i + x_{i+1} <= i` over `count + 1` variables,
        // handed to the fallback directly: the guard under test is inside
        // `solve`/`eliminate`, and driving it through a whole `LraTheory` would
        // only re-test the admission path this replaced.
        let count = 96usize;
        let nvars = count + 1;
        let mut system: Vec<Constraint> = Vec::with_capacity(count);
        for i in 0..count {
            let mut coeffs = BTreeMap::new();
            coeffs.insert(i, Rational::integer(1));
            coeffs.insert(i + 1, Rational::integer(1));
            system.push(Constraint {
                expr: LinExpr {
                    coeffs,
                    constant: Rational::integer(-i128::try_from(i).expect("small")),
                },
                strict: false,
                mult: Vec::new(),
                atom: i,
                row: None,
                form: None,
            });
        }

        // Generous: the fallback must DECIDE it. `x_i + x_{i+1} <= i` over
        // unbounded reals is satisfiable, so a decline here would mean the guard
        // is a blanket one and the test below pins nothing.
        assert!(
            matches!(
                solve(&system, nvars, None, DEFAULT_ONLINE_LRA_BUDGET_BYTES),
                Feasibility::Sat
            ),
            "the shipped budget must DECIDE the system the starved run declines"
        );

        // Starved past the ENTRY allocation (`n^2 x size_of::<Rational>()`,
        // ~295 KB here): a decline, never an allocation.
        let entry_bytes = count * count * size_of::<Rational>();
        assert!(
            matches!(
                solve(&system, nvars, None, entry_bytes / 2),
                Feasibility::Unknown
            ),
            "a fallback that cannot fit its entry multipliers must decline"
        );

        // Starved past ONE ELIMINATION STEP but not past entry — the ceiling
        // that was missing, and the one `MAX_FM_CONSTRAINTS` does not provide.
        // `eliminate` is called directly so the step is the only thing measured.
        let seeded: Vec<Constraint> = system
            .iter()
            .enumerate()
            .map(|(i, c)| Constraint {
                mult: unit_vec(count, i),
                ..c.clone()
            })
            .collect();
        let step = eliminate(&seeded, 0, None, DEFAULT_ONLINE_LRA_BUDGET_BYTES)
            .expect("one step fits the shipped budget");
        let step_bytes = step.len() * count * size_of::<Rational>();
        assert!(
            step_bytes > 0,
            "the step must produce something, else the ceiling below is vacuous"
        );
        assert!(
            eliminate(&seeded, 0, None, step_bytes / 2).is_none(),
            "an elimination step whose multiplier vectors do not fit the budget \
             must decline rather than allocate them"
        );
        assert!(
            step.len() <= MAX_FM_CONSTRAINTS,
            "the pre-existing COUNT ceiling is untouched"
        );
    }

    /// ADR-1752: the two halves of the construction's footprint must stay
    /// commensurable. The coefficient ceilings are *derived from* the byte
    /// budget, but the dense tableau's own cap is a separate constant, so
    /// nothing stops the two drifting apart until one of them silently stops
    /// binding. This pins the relation in both directions.
    #[test]
    fn the_tableau_cap_and_the_construction_budget_stay_commensurable() {
        let tableau_bytes = simplex::MAX_TABLEAU_CELLS * BYTES_PER_TABLEAU_CELL;
        assert!(
            tableau_bytes < DEFAULT_ONLINE_LRA_BUDGET_BYTES,
            "the tableau alone ({} MiB) must fit inside the construction budget \
             ({} MiB), else the budget can never be the binding constraint",
            tableau_bytes / (1024 * 1024),
            DEFAULT_ONLINE_LRA_BUDGET_BYTES / (1024 * 1024),
        );
        assert!(
            tableau_bytes * 8 > DEFAULT_ONLINE_LRA_BUDGET_BYTES,
            "the tableau ({} MiB) must be a MATERIAL share of the budget ({} MiB); \
             a budget many times the tableau cap is not accounting for it at all",
            tableau_bytes / (1024 * 1024),
            DEFAULT_ONLINE_LRA_BUDGET_BYTES / (1024 * 1024),
        );
        // ADR-2111. The assertion above is the DENSE arm's property and stays
        // exactly as it was; the sparse arm's property is the OPPOSITE one, and
        // writing them both down is what stops this test silently becoming a
        // statement about one arm after the lever exists.
        assert_eq!(
            TableauReserve::Dense.bytes(),
            tableau_bytes,
            "the dense arm must reserve byte-for-byte what the pre-ADR-2111 \
             expression reserved, or the A/B's base arm is not the baseline"
        );
        let sparse = TableauReserve::Sparse.bytes();
        assert!(
            sparse > 0,
            "the sparse reserve must be a NONZERO floor: its whole job is that a \
             small budget does not derive a zero coefficient ceiling and then \
             refuse with \"projected 0 MiB > budget 1 MiB\", which is true of nothing"
        );
        assert!(
            sparse < tableau_bytes,
            "the sparse reserve ({} MiB) must be strictly smaller than the dense \
             one ({} MiB); a lever whose two arms reserve the same bytes changes \
             no admission and cannot be measured",
            sparse / (1024 * 1024),
            tableau_bytes / (1024 * 1024),
        );
        // And it must be smaller by enough to MOVE the derived ceiling, not just
        // by a byte. The ceiling is `(budget - reserve) / BYTES_PER_LRA_COEFFICIENT`,
        // so this compares the two ceilings the two arms actually derive rather
        // than the reserves they were computed from.
        let dense_ceiling =
            (DEFAULT_ONLINE_LRA_BUDGET_BYTES - tableau_bytes) / BYTES_PER_LRA_COEFFICIENT;
        let sparse_ceiling = (DEFAULT_ONLINE_LRA_BUDGET_BYTES - sparse) / BYTES_PER_LRA_COEFFICIENT;
        assert!(
            sparse_ceiling > dense_ceiling + dense_ceiling / 10,
            "the sparse arm must raise the derived coefficient ceiling by more \
             than 10% ({dense_ceiling} -> {sparse_ceiling}), or the A/B is \
             measuring rounding"
        );
    }

    /// The reserve must be readable, stable within a process, and must DEFAULT
    /// to the pre-ADR-2111 behaviour.
    ///
    /// Stability is asserted as the identity of two reads rather than against a
    /// literal, so the test cannot drift from whatever arm the environment
    /// selected; the DEFAULT is asserted separately and only when the variable
    /// is genuinely unset, because a test that passes only under an ambient env
    /// var is a gate on one shell.
    #[test]
    fn the_tableau_reserve_is_stable_and_defaults_to_dense() {
        assert_eq!(TableauReserve::configured(), TableauReserve::configured());
        if std::env::var_os("AXEYUM_LRA_TABLEAU_RESERVE").is_none() {
            assert_eq!(
                TableauReserve::configured(),
                TableauReserve::Dense,
                "with the lever unset the reserve must be the shipped default"
            );
        }
    }

    /// **This is the test the `propagatable` scan filter is mutation-checked
    /// against.** Restricting `propagate_bounds` to atoms sharing a form is a
    /// claim of EXACT output equivalence, not of a good approximation, so the
    /// control re-derives what the full `0..atoms.len()` scan would offer and
    /// requires the two to agree literal for literal, reason for reason, in the
    /// same order.
    ///
    /// The fixture deliberately mixes both populations: three atoms on one
    /// shared form (so the filter must keep them and the propagator must still
    /// fire) and three on forms nothing else touches (so the filter must drop
    /// them, and dropping them must change nothing). A filter that kept
    /// everything would pass; a filter that dropped a *shared* atom must fail
    /// here.
    // The control re-derives the full scan body verbatim, which is what makes it
    // a control; splitting it would let the two drift.
    #[allow(clippy::too_many_lines, clippy::items_after_statements)]
    #[test]
    fn the_scan_filter_offers_exactly_what_a_full_scan_would() {
        let mut arena = TermArena::new();
        let x = rvar(&mut arena, "x");
        let y = rvar(&mut arena, "y");
        let z = rvar(&mut arena, "z");
        let w = rvar(&mut arena, "w");
        let two = rconst(&mut arena, 2);
        let sum = arena.real_add(x, y).expect("x+y");
        let two_x = arena.real_mul(two, x).expect("2x");
        let two_y = arena.real_mul(two, y).expect("2y");
        let double = arena.real_add(two_x, two_y).expect("2x+2y");
        let three = rconst(&mut arena, 3);
        let eight = rconst(&mut arena, 8);
        let four = rconst(&mut arena, 4);
        let one = rconst(&mut arena, 1);
        let seven = rconst(&mut arena, 7);
        let nine = rconst(&mut arena, 9);
        let zw = arena.real_add(z, w).expect("z+w");
        // Shared form (x + y up to positive scaling): atoms 0, 1, 2.
        let a0 = arena.real_le(sum, three).expect("x+y<=3");
        let a1 = arena.real_le(double, eight).expect("2x+2y<=8");
        let a2 = arena.real_le(double, four).expect("2x+2y<=4");
        // Forms nobody else touches: atoms 3, 4, 5.
        let a3 = arena.real_le(z, one).expect("z<=1");
        let a4 = arena.real_le(w, seven).expect("w<=7");
        let a5 = arena.real_le(zw, nine).expect("z+w<=9");
        let atoms = [a0, a1, a2, a3, a4, a5];

        // The full scan, re-derived here: the body `propagate_bounds` had before
        // the filter, over EVERY registered atom index.
        fn full_scan(theory: &LraTheory) -> Vec<(TheoryLit, Vec<TheoryLit>)> {
            let mut out = Vec::new();
            for atom in 0..theory.atoms.len() {
                if theory.assigned.get(atom).copied().flatten().is_some() {
                    continue;
                }
                let AtomKind::Order {
                    when_true,
                    when_false,
                } = &theory.atoms[atom]
                else {
                    continue;
                };
                for (constraint, value) in [(when_true, true), (when_false, false)] {
                    let Some((form, upper, bound, strict)) = LraTheory::form_bound(constraint)
                    else {
                        continue;
                    };
                    let held = if upper {
                        theory.bound_upper[form].as_ref()
                    } else {
                        theory.bound_lower[form].as_ref()
                    };
                    let Some(held) = held else { continue };
                    let Some(ordering) = held.value.checked_cmp(&bound) else {
                        continue;
                    };
                    let entailed = if upper {
                        ordering == Ordering::Less
                            || (ordering == Ordering::Equal && (held.strict || !strict))
                    } else {
                        ordering == Ordering::Greater
                            || (ordering == Ordering::Equal && (held.strict || !strict))
                    };
                    if !entailed {
                        continue;
                    }
                    let Some(reason_value) = theory.assigned.get(held.atom).copied().flatten()
                    else {
                        continue;
                    };
                    if held.atom == atom {
                        continue;
                    }
                    out.push((
                        TheoryLit { atom, value },
                        vec![TheoryLit {
                            atom: held.atom,
                            value: reason_value,
                        }],
                    ));
                    break;
                }
            }
            out
        }

        // Every single-atom assertion, so the comparison covers a bound on the
        // shared form, a bound on a solitary form, and both polarities.
        let mut compared = 0usize;
        let mut nonempty = 0usize;
        for atom in 0..atoms.len() {
            for value in [true, false] {
                let mut theory = LraTheory::new(&arena, &atoms).with_deferred_final_check();
                if theory.assert(atom, value).is_err() {
                    continue;
                }
                let want = full_scan(&theory);
                let mut queue = PropagationQueue::default();
                theory.propagate_into(&mut queue);
                let got: Vec<(TheoryLit, Vec<TheoryLit>)> = queue
                    .entries()
                    .iter()
                    .map(|(lit, reason)| {
                        let TheoryExplanation::Eager(lits) = reason else {
                            panic!("the bound propagator materialises its reason");
                        };
                        (*lit, lits.clone())
                    })
                    .collect();
                assert_eq!(got, want, "asserting atom {atom} = {value}");
                compared += 1;
                if !want.is_empty() {
                    nonempty += 1;
                }
            }
        }
        // A comparison where the reference never emits anything would pass with
        // the propagator deleted, so require that some assertion really did
        // propagate — this is the guard against a vacuous control.
        assert!(compared >= 8, "too few assertions compared: {compared}");
        assert!(
            nonempty >= 1,
            "the reference scan never emitted, so the comparison is vacuous"
        );
    }

    /// S4: two crossing bounds on the same multi-variable form are refuted by
    /// `assert`'s O(1) check, with a two-literal core and **no simplex run** —
    /// the generalization of the one-variable crossing test to a form.
    ///
    /// `x + y ≤ 3` and `2x + 2y ≥ 10` (⇔ `x + y ≥ 5`) cross. The near-miss
    /// control is the same pair at `≥ 6` against `≤ 8`, which does not.
    #[test]
    fn crossing_bounds_on_one_multi_variable_form_are_refuted_with_a_two_literal_core() {
        let mut arena = TermArena::new();
        let x = rvar(&mut arena, "x");
        let y = rvar(&mut arena, "y");
        let two = rconst(&mut arena, 2);
        let sum = arena.real_add(x, y).expect("x+y");
        let two_x = arena.real_mul(two, x).expect("2x");
        let two_y = arena.real_mul(two, y).expect("2y");
        let double = arena.real_add(two_x, two_y).expect("2x+2y");
        let three = rconst(&mut arena, 3);
        let ten = rconst(&mut arena, 10);
        let eight = rconst(&mut arena, 8);
        let six = rconst(&mut arena, 6);

        let le3 = arena.real_le(sum, three).expect("x+y<=3");
        let ge10 = arena.real_le(ten, double).expect("2x+2y>=10");
        let mut theory = LraTheory::new(&arena, &[le3, ge10]).with_deferred_final_check();
        assert!(theory.assert(0, true).is_ok());
        let Err(core) = theory.assert(1, true) else {
            panic!("x+y<=3 and x+y>=5 cross and must be refuted by the cheap check");
        };
        assert_eq!(core.len(), 2, "the crossing core is exactly two literals");
        assert!(core.iter().any(|l| l.atom == 0 && l.value));
        assert!(core.iter().any(|l| l.atom == 1 && l.value));

        // Control: `x + y ≤ 8` with `x + y ≥ 3` is satisfiable. A checker that
        // reported a crossing here would be manufacturing conflicts.
        let le8 = arena.real_le(sum, eight).expect("x+y<=8");
        let ge6 = arena.real_le(six, double).expect("2x+2y>=6");
        let mut ok = LraTheory::new(&arena, &[le8, ge6]).with_deferred_final_check();
        assert!(ok.assert(0, true).is_ok());
        assert!(
            ok.assert(1, true).is_ok(),
            "x+y<=8 and x+y>=3 is satisfiable and must not be refuted"
        );
    }

    /// **Soundness-negative through the theory API**: a *satisfiable* live set must
    /// never come back as a conflict, and the strict/non-strict boundary must be
    /// respected exactly (the δ-relaxation) — `x ≤ y ∧ y ≤ x` is satisfiable at
    /// `x = y` while `x < y ∧ y ≤ x` is not.
    #[test]
    fn strict_boundary_through_the_theory_never_refutes_a_satisfiable_set() {
        let mut arena = TermArena::new();
        let x = rvar(&mut arena, "x");
        let y = rvar(&mut arena, "y");
        let le = arena.real_le(x, y).expect("x<=y");
        let ge = arena.real_le(y, x).expect("y<=x");
        let lt = arena.real_lt(x, y).expect("x<y");

        // x ≤ y ∧ y ≤ x — satisfiable at x = y; a conflict here would be a wrong unsat.
        let mut feasible_theory = LraTheory::new(&arena, &[le, ge]);
        assert!(feasible_theory.assert(0, true).is_ok());
        assert!(
            feasible_theory.assert(1, true).is_ok(),
            "x<=y and y<=x is satisfiable at x=y and must NOT be refuted"
        );
        assert!(
            feasible_theory.real_model().is_some(),
            "a satisfiable set must reconstruct a witness"
        );

        // x < y ∧ y ≤ x — empty; the theory must refute it and name a core.
        let mut strict_theory = LraTheory::new(&arena, &[lt, ge]);
        assert!(strict_theory.assert(0, true).is_ok());
        let Err(core) = strict_theory.assert(1, true) else {
            panic!("x<y and y<=x is empty and must be refuted");
        };
        assert!(!core.is_empty(), "a refutation must name asserted literals");
    }

    #[test]
    fn expired_deadline_stops_theory_construction() {
        let mut arena = TermArena::new();
        let x = rvar(&mut arena, "x");
        let zero = rconst(&mut arena, 0);
        let ge = arena.real_ge(x, zero).expect("x>=0");

        assert!(LraTheory::new_with_deadline(&arena, &[ge], Some(Instant::now())).is_none());
    }

    #[test]
    fn infeasible_set_yields_check_with_lra_unsat_core() {
        // x > 1 and x < 0: infeasible.
        let mut arena = TermArena::new();
        let x = rvar(&mut arena, "x");
        let one = rconst(&mut arena, 1);
        let zero = rconst(&mut arena, 0);
        let gt = arena.real_gt(x, one).expect("x>1");
        let lt = arena.real_lt(x, zero).expect("x<0");

        let mut theory = LraTheory::new(&arena, &[gt, lt]);
        assert!(theory.assert(0, true).is_ok());
        let core = theory.assert(1, true).expect_err("infeasible");
        assert!(!core.is_empty(), "conflict core must be non-empty");
        // The core's atoms, asserted at their polarities, must be
        // check_with_lra-unsat.
        let core_terms: Vec<TermId> = core
            .iter()
            .map(|l| if l.atom == 0 { gt } else { lt })
            .collect();
        let verdict = crate::lra::check_with_lra(&arena, &core_terms).expect("decidable");
        assert_eq!(verdict, CheckResult::Unsat, "explained core must be unsat");
    }

    /// One `LraTheory` driven over a SEQUENCE of cubes must, at every step,
    /// agree with a theory that saw only that cube — and must keep the tableau
    /// invariant across every retract and re-assert (ADR-2125).
    ///
    /// This is the fixture the warm basis lives or dies by, and it has two
    /// halves because the two failures are independent:
    ///
    /// * **The verdict.** `warm` is reused across the whole sequence; `cold` is
    ///   rebuilt for each cube, so its basis is pristine and its tableau is
    ///   freshly constructed. That is exactly the comparison "does keeping the
    ///   basis change the answer" -- and it is run over cubes that FLIP
    ///   polarities back and forth, so the same row takes an upper bound, then a
    ///   lower one, then the upper one again. ADR-2111 records the bug this
    ///   shape catches: comparing row INDICES alone in `SimplexEngine::sync` left
    ///   the old bound in place, a stale-bound wrong `unsat`.
    /// * **The invariant.** A verdict comparison alone cannot see a basis that is
    ///   corrupt but still happens to pivot to the right answer on these inputs.
    ///   `tableau_invariant_holds` is checked after EVERY cube, and `Some(true)`
    ///   is required -- `None` (the check's own arithmetic declined) is a
    ///   failure here, not a pass, because a verifier that goes quiet under
    ///   extreme numbers passes hardest where it is needed most.
    ///
    /// The engine must also report `cold_restarts == 0` for the whole sequence:
    /// a warm engine that quietly rebuilds gives identical verdicts, identical
    /// invariants and identical retraction counts, and differs only in the clock
    /// -- so nothing else in this test could see it.
    #[test]
    fn a_warm_cube_sequence_decides_exactly_what_a_cold_one_does_and_keeps_the_invariant() {
        // Three variables, five order atoms over them, chosen so the cube space
        // contains both feasible and infeasible corners: a cube sequence whose
        // every member is feasible would exercise no refutation, and one whose
        // every member is infeasible would never materialize a witness.
        let mut arena = TermArena::new();
        let x = rvar(&mut arena, "x");
        let y = rvar(&mut arena, "y");
        let z = rvar(&mut arena, "z");
        let zero = rconst(&mut arena, 0);
        let one = rconst(&mut arena, 1);
        let two = rconst(&mut arena, 2);
        let xy = arena.real_add(x, y).expect("x+y");
        let yz = arena.real_sub(y, z).expect("y-z");
        let atoms = vec![
            arena.real_le(x, one).expect("x<=1"),
            arena.real_le(y, two).expect("y<=2"),
            arena.real_le(xy, zero).expect("x+y<=0"),
            arena.real_lt(z, zero).expect("z<0"),
            arena.real_le(yz, one).expect("y-z<=1"),
        ];

        let mut warm = LraTheory::new(&arena, &atoms);
        assert!(
            warm.has_warm_engine(),
            "this system is small enough that the warm tableau must exist; \
             without it the comparison below is between two Fourier-Motzkin \
             runs and says nothing about a basis"
        );

        // Every cube of five atoms. Exhaustive rather than sampled: 32 is small,
        // and a sampled sequence could miss the polarity flip that matters.
        let mut feasible = 0usize;
        let mut infeasible = 0usize;
        let mut declined = 0usize;
        for mask in 0u32..32 {
            let truths: Vec<bool> = (0..5).map(|i| mask & (1 << i) != 0).collect();

            let mut cold = LraTheory::new(&arena, &atoms);
            let cold_verdict = cold.cube_check(&truths);
            let warm_verdict = warm.cube_check(&truths);

            let label = |v: &CubeVerdict| match v {
                CubeVerdict::Feasible(_) => "feasible",
                CubeVerdict::Unsat(_) => "unsat",
                CubeVerdict::Decline => "decline",
            };
            assert_eq!(
                label(&warm_verdict),
                label(&cold_verdict),
                "cube {truths:?}: the warm engine disagreed with a cold solve of \
                 the same system -- a basis carried across a pop decided \
                 something a pristine one does not"
            );

            assert_eq!(
                warm.tableau_invariant_holds(),
                Some(true),
                "cube {truths:?}: the tableau invariant does not hold after the \
                 bound moves for this cube; a basic variable's value no longer \
                 equals its row, and pivoting from there is unsound rather than \
                 slow"
            );

            match warm_verdict {
                CubeVerdict::Feasible(_) => feasible += 1,
                CubeVerdict::Unsat(_) => infeasible += 1,
                CubeVerdict::Decline => declined += 1,
            }
        }

        // The population, published rather than implied. A run in which every
        // cube declined would satisfy every assertion above and establish
        // nothing whatever about a warm basis.
        assert!(
            feasible > 0 && infeasible > 0,
            "the cube space must contain BOTH a feasible and an infeasible \
             corner or this fixture compares two engines on one kind of \
             question: feasible={feasible} unsat={infeasible} decline={declined}"
        );

        let (retractions, assertions, cold_restarts, _fill_peak, _entry_nnz) =
            warm.warm_engine_churn().expect("warm engine exists");
        assert_eq!(
            cold_restarts, 0,
            "the engine restarted from a pristine basis {cold_restarts} times; \
             a warm basis that is being rebuilt gives identical verdicts and \
             identical invariants, so this counter is the only thing in this \
             test that can see it"
        );
        // The reconciliation must have RUN, and it must have moved only what
        // changed. The second half is the property `sync_cube` exists for and it
        // is asserted as a BOUND against the strawman rather than as a pinned
        // number, so it discriminates without flaking on a generator change.
        //
        // `retractions` is deliberately NOT required to be positive, and the
        // reason is a finding rather than a concession: a TOTAL cube over order
        // atoms bounds every row -- `when_true` takes the slack's upper bound and
        // `when_false` its lower, on the same row -- so a row is never left
        // unbounded and nothing is ever retracted. Requiring a retraction here
        // would be requiring the engine to do work the cube does not imply, and
        // the first version of this fixture did exactly that: it was written
        // against the prefix `sync`, which retracts the whole suffix after the
        // first flip, and it failed the moment the diff stopped doing that.
        let cubes = 32usize;
        let atoms_n = atoms.len();
        assert!(
            assertions > 0,
            "the sequence moved no bounds at all -- the cubes were installed once \
             and the reconciliation this fixture exists to check never ran"
        );
        assert!(
            usize::try_from(assertions).is_ok_and(|n| n < cubes * atoms_n),
            "the reconciliation re-asserted {assertions} bounds over {cubes} cubes \
             of {atoms_n} atoms; at or above {} it is re-installing the WHOLE cube \
             every round, which is what `sync_cube` replaced -- the warm basis \
             would then be removing a tableau build and paying for it in bound \
             moves (measured on `sc-39.base.cvc.smt2` as 1,133,095 retractions \
             over 632 checks)",
            cubes * atoms_n
        );
        let _ = retractions;
    }

    /// `sync_cube` must RETRACT a row the new system no longer bounds, and a
    /// system that was infeasible with it must come back feasible without it
    /// (ADR-2125).
    ///
    /// # Why this drives `sync_cube` directly instead of going through `cube_check`
    ///
    /// The mutation run found the retraction pass SURVIVING: all 41 tests stayed
    /// green with it disabled. That is a real finding about the CALLER, not about
    /// the guard. Measured with a probe over every order-atom shape in this
    /// module -- `le`, `lt`, `ge`, `gt`, and a scaled `2x <= 1` -- each gives its
    /// two polarities ONE shared row (ADR-1701's 4x cut: `when_false` is the
    /// exact negation of `when_true`, so the same slack takes an upper bound for
    /// one and a lower bound for the other), and an equality gives two rows that
    /// are both installed whenever it is asserted true. `cube_check` declines any
    /// cube naming an equality asserted FALSE. So **every cube `cube_check`
    /// accepts wants exactly the same row set**, and nothing is ever retracted.
    ///
    /// A guard that cannot fire, shaped like a soundness filter, is worse than no
    /// filter -- it is a line a reader counts as protection. The two honest
    /// responses are to delete it or to test it at its own contract, and deleting
    /// it would be wrong: `sync_cube` is a function with a contract of its own,
    /// and the row set stops being invariant the moment a normalizer change makes
    /// `negates` false for some atom. So this test drives the contract.
    #[test]
    fn sync_cube_retracts_a_row_the_new_system_no_longer_bounds() {
        let mut arena = TermArena::new();
        let x = rvar(&mut arena, "x");
        let zero = rconst(&mut arena, 0);
        let three = rconst(&mut arena, 3);
        // `x >= 3` and `x <= 0` are jointly infeasible and separately feasible,
        // so the retraction is the ONLY difference between the two verdicts.
        let atoms = vec![
            arena.real_ge(x, three).expect("x>=3"),
            arena.real_le(x, zero).expect("x<=0"),
        ];
        let mut theory = LraTheory::new(&arena, &atoms);
        assert!(theory.has_warm_engine(), "the warm tableau must exist here");

        // Both true: infeasible. This is what leaves both rows BOUNDED.
        assert!(
            matches!(theory.cube_check(&[true, true]), CubeVerdict::Unsat(_)),
            "x>=3 and x<=0 is infeasible; without this the second half has no \
             bound to retract and the test is vacuous"
        );

        // Now the contract: the same engine, a system naming only the FIRST
        // constraint. The second row must be retracted, and the verdict must flip.
        let live: Vec<Constraint> = theory.live[..1].to_vec();
        let dropped = theory.live[1].row.expect("registered row").0;
        let kept = live[0].row.expect("registered row").0;
        assert_ne!(
            dropped, kept,
            "the two atoms must ride DIFFERENT rows or there is nothing to retract"
        );

        let (bounded_after, verdict) = {
            let cell = theory.simplex.as_ref().expect("warm engine");
            let mut engine = cell.borrow_mut();
            assert!(
                engine.row_bounded[dropped],
                "the previous cube must have left this row bounded"
            );
            assert!(
                engine.sync_cube(&live),
                "the one-row system is representable"
            );
            let bounded = engine.row_bounded[dropped];
            (bounded, engine.inner.check(None))
        };

        assert!(
            !bounded_after,
            "row {dropped} still carries the bound the previous cube imposed; the \
             engine is deciding a system with a constraint nobody asserted, which \
             is a wrong `unsat` and not a slow one"
        );
        assert!(
            matches!(verdict, simplex::Status::Feasible),
            "x>=3 alone is satisfiable and the engine refused it -- the stale \
             bound from the previous system was not lifted"
        );
        assert_eq!(
            theory.tableau_invariant_holds(),
            Some(true),
            "the tableau invariant must survive the retraction"
        );
    }

    /// A cube naming an atom this theory cannot represent must be refused WHOLE
    /// (ADR-2125).
    ///
    /// The mutation run found this refusal SURVIVING, because no other fixture in
    /// the module hands `cube_check` an atom outside its language. The defect it
    /// guards against is quiet by construction: `Unsupported` and an equality
    /// asserted FALSE both add NO constraint, so without the refusal the engine
    /// decides a system strictly WEAKER than the cube -- and a `Feasible` on a
    /// relaxation is not a witness for the cube, while the call site reads it as
    /// one. No verdict comparison can see that, because the verdict is
    /// `Feasible` either way and only the MEANING changes.
    ///
    /// Both shapes are covered, and the arm that must still WORK is checked as
    /// well, so a refusal of everything would fail too.
    #[test]
    fn a_cube_naming_an_atom_the_theory_cannot_represent_is_refused_whole() {
        let mut arena = TermArena::new();
        let x = rvar(&mut arena, "x");
        let y = rvar(&mut arena, "y");
        let one = rconst(&mut arena, 1);
        let bv = arena.declare("b", Sort::BitVec(8)).expect("declare bv");
        let bvar = arena.var(bv);
        let k = arena.bv_const(8, 5).expect("bv const");
        let atoms = vec![
            arena.real_le(x, one).expect("x<=1"),
            arena.eq(bvar, k).expect("b=5"),
            arena.eq(y, one).expect("y=1"),
        ];
        let mut theory = LraTheory::new(&arena, &atoms);
        assert!(theory.has_warm_engine(), "the warm tableau must exist here");
        assert!(
            !theory.tracks(1),
            "the BV equality must register as Unsupported or this fixture is \
             testing the wrong thing"
        );

        // The BV atom, at BOTH polarities: it adds nothing either way.
        for value in [true, false] {
            assert!(
                matches!(
                    theory.cube_check(&[true, value, true]),
                    CubeVerdict::Decline
                ),
                "a cube naming an unrepresentable atom at polarity {value} was \
                 ANSWERED; the engine decided a system weaker than the cube"
            );
        }

        // The equality asserted FALSE is a disjunction and is refused for the
        // same reason -- a different shape reaching the same arm.
        assert!(
            matches!(
                theory.cube_check(&[true, true, false]),
                CubeVerdict::Decline
            ),
            "an equality asserted FALSE is a disjunction this conjunctive theory \
             cannot represent, and a cube naming one must be refused"
        );

        // The control, without which a refusal of EVERYTHING would pass: the
        // cube that names only representable atoms must still be answered.
        let mut ok = LraTheory::new(&arena, &atoms[..1]);
        assert!(
            matches!(ok.cube_check(&[true]), CubeVerdict::Feasible(_)),
            "x<=1 alone is satisfiable and must still be decided; a fixture whose \
             every arm declines cannot tell a refusal from a broken engine"
        );
    }

    /// A satisfiable system that a STALE basic-variable assignment, left over
    /// from a bound the previous cube imposed and this one does not, would
    /// report `unsat` (ADR-2125).
    ///
    /// The soundness-negative fixture, and it is a PAIR with the satisfiable arm
    /// SECOND for once — deliberately, because here the infeasible arm is what
    /// creates the stale state the satisfiable arm has to survive:
    ///
    /// 1. Cube A asserts `x >= 3` together with `x + y <= 1` and `y >= 0`, which
    ///    is infeasible. Deciding it drives `x`'s value up and leaves the basis
    ///    and the assignment where the refutation left them.
    /// 2. Cube B keeps `x + y <= 1` and `y >= 0` and takes the OPPOSITE polarity
    ///    on the first atom (`x < 3`), which is satisfiable (`x = 0, y = 0`).
    ///
    /// If the bound from cube A is not un-trailed — or if the basic variable
    /// carrying it keeps the value the refutation left — the engine refutes a
    /// satisfiable system: a wrong `unsat`, the one verdict this route may never
    /// produce. The witness is checked, not just the verdict token: a `Feasible`
    /// with a model that does not satisfy cube B would be the same defect
    /// wearing the right answer.
    #[test]
    fn a_stale_bound_from_a_popped_cube_would_refute_a_satisfiable_one() {
        let mut arena = TermArena::new();
        let x = rvar(&mut arena, "x");
        let y = rvar(&mut arena, "y");
        let zero = rconst(&mut arena, 0);
        let one = rconst(&mut arena, 1);
        let three = rconst(&mut arena, 3);
        let xy = arena.real_add(x, y).expect("x+y");
        let atoms = vec![
            arena.real_ge(x, three).expect("x>=3"),
            arena.real_le(xy, one).expect("x+y<=1"),
            arena.real_ge(y, zero).expect("y>=0"),
        ];

        let mut theory = LraTheory::new(&arena, &atoms);
        assert!(theory.has_warm_engine(), "the warm tableau must exist here");

        // Arm 1: infeasible, and it is what leaves the stale state behind.
        let a = theory.cube_check(&[true, true, true]);
        assert!(
            matches!(a, CubeVerdict::Unsat(_)),
            "x>=3, x+y<=1, y>=0 is infeasible; without this refutation the \
             second arm has no stale bound to survive and the fixture is vacuous"
        );

        // Arm 2: the SAME two other atoms, the first one flipped. Satisfiable.
        let b = theory.cube_check(&[false, true, true]);
        let CubeVerdict::Feasible(model) = b else {
            panic!(
                "x<3, x+y<=1, y>=0 is satisfiable (x=0, y=0) and the warm engine \
                 refused it -- the bound `x>=3` from the previous cube was not \
                 un-trailed, which is a wrong `unsat`"
            );
        };

        // The witness, not merely the token. A `Feasible` whose model violates
        // the cube is the same defect with the right label on it, and no verdict
        // comparison anywhere in this suite could tell the two apart. Checked by
        // EVALUATING the cube's literals under the model -- the same replay the
        // production path gates its `sat` on -- rather than by reading the two
        // coordinates out and re-deriving the inequalities here, which would be
        // this test agreeing with its own arithmetic.
        let mut assignment = axeyum_ir::Assignment::new();
        for (symbol, value) in model.iter() {
            assignment.set(symbol, value);
        }
        let mut checked = 0usize;
        for (index, truth) in [(0usize, false), (1, true), (2, true)] {
            let literal = if truth {
                atoms[index]
            } else {
                arena.not(atoms[index]).expect("negate")
            };
            assert_eq!(
                axeyum_ir::eval(&arena, literal, &assignment).ok(),
                Some(Value::Bool(true)),
                "the witness does not satisfy cube literal {index} at polarity                  {truth}; a `Feasible` whose model violates its own cube is the                  same defect as a wrong `unsat`, wearing the right label"
            );
            checked += 1;
        }
        assert_eq!(checked, 3, "every cube literal must be replayed, not some");
    }

    #[test]
    fn push_assert_pop_restores_feasibility() {
        // Start feasible (x >= 0). Push, add x <= -1 (infeasible), pop, feasible
        // again.
        let mut arena = TermArena::new();
        let x = rvar(&mut arena, "x");
        let zero = rconst(&mut arena, 0);
        let neg1 = rconst(&mut arena, -1);
        let ge = arena.real_ge(x, zero).expect("x>=0");
        let le = arena.real_le(x, neg1).expect("x<=-1");

        let mut theory = LraTheory::new(&arena, &[ge, le]);
        assert!(theory.assert(0, true).is_ok());
        theory.push();
        assert!(theory.assert(1, true).is_err(), "x>=0 and x<=-1 infeasible");
        theory.pop();
        // After pop, asserting the negated bound succeeds (x>=0 and not(x<=-1)).
        theory.push();
        assert!(
            theory.assert(1, false).is_ok(),
            "x>=0 and not(x<=-1) feasible"
        );
    }

    #[test]
    fn non_lra_atom_is_a_no_op() {
        // A BV equality atom registers as Unsupported (no-op), never panics.
        let mut arena = TermArena::new();
        let bv = arena.declare("b", Sort::BitVec(8)).expect("declare bv");
        let v = arena.var(bv);
        let k = arena.bv_const(8, 5).expect("bv const");
        let eq = arena.eq(v, k).expect("bv eq");

        let mut theory = LraTheory::new(&arena, &[eq]);
        assert!(!theory.tracks(0));
        theory.push();
        assert!(
            theory.assert(0, true).is_ok(),
            "no-op assert never conflicts"
        );
        // ADR-2143: the polarities are separated by a `pop` — an untracked
        // atom is still an assertion, and `a ∧ ¬a` at one level is a conflict.
        theory.pop();
        assert!(theory.assert(0, false).is_ok());
    }

    #[test]
    fn equality_atom_true_constrains() {
        // x = 3 then x < 2: infeasible.
        let mut arena = TermArena::new();
        let x = rvar(&mut arena, "x");
        let three = rconst(&mut arena, 3);
        let two = rconst(&mut arena, 2);
        let eq = arena.eq(x, three).expect("x=3");
        let lt = arena.real_lt(x, two).expect("x<2");

        let mut theory = LraTheory::new(&arena, &[eq, lt]);
        assert!(theory.tracks(0) && theory.tracks(1));
        assert!(theory.assert(0, true).is_ok());
        assert!(theory.assert(1, true).is_err(), "x=3 and x<2 infeasible");
    }

    #[test]
    fn online_decider_agrees_on_a_small_unsat() {
        // (x < y) and (y < x): unsat.
        let mut arena = TermArena::new();
        let x = rvar(&mut arena, "x");
        let y = rvar(&mut arena, "y");
        let xy = arena.real_lt(x, y).expect("x<y");
        let yx = arena.real_lt(y, x).expect("y<x");
        let verdict =
            check_qf_lra_online(&arena, &[xy, yx], &SolverConfig::default()).expect("decidable");
        assert_eq!(verdict, CheckResult::Unsat);
    }

    #[test]
    fn online_decider_sat_model_replays() {
        // (x < y) or (y < x): sat, model must replay.
        let mut arena = TermArena::new();
        let x = rvar(&mut arena, "x");
        let y = rvar(&mut arena, "y");
        let xy = arena.real_lt(x, y).expect("x<y");
        let yx = arena.real_lt(y, x).expect("y<x");
        let or = arena.or(xy, yx).expect("or");
        let verdict =
            check_qf_lra_online(&arena, &[or], &SolverConfig::default()).expect("decidable");
        match verdict {
            CheckResult::Sat(model) => assert!(replays(&arena, &[or], &model)),
            other => panic!("expected sat, got {other:?}"),
        }
    }

    #[test]
    fn online_decider_sat_model_replays_with_boolean_leaf() {
        // `p ∧ (x < y ∨ y < x)` needs the final Boolean skeleton assignment for
        // `p`; the arithmetic theory model alone is not enough to replay.
        let mut arena = TermArena::new();
        let p = arena.declare("p", Sort::Bool).expect("declare p");
        let pv = arena.var(p);
        let x = rvar(&mut arena, "x");
        let y = rvar(&mut arena, "y");
        let xy = arena.real_lt(x, y).expect("x<y");
        let yx = arena.real_lt(y, x).expect("y<x");
        let or = arena.or(xy, yx).expect("or");

        let verdict =
            check_qf_lra_online(&arena, &[pv, or], &SolverConfig::default()).expect("decidable");
        match verdict {
            CheckResult::Sat(model) => {
                assert_eq!(model.get(p), Some(Value::Bool(true)));
                assert!(replays(&arena, &[pv, or], &model));
            }
            other => panic!("expected sat, got {other:?}"),
        }
    }

    /// `VSIDS` mechanism gate: a hand-built conflict trail must (1) bump *exactly*
    /// the variables resolved through 1-UIP analysis, leaving the rest at zero
    /// activity (so the activity vector is non-uniform after a conflict), (2) make
    /// [`Dpll::pick_unassigned`] prefer a bumped variable over a lower-index
    /// un-bumped one (`VSIDS` genuinely changes the decision order from the old
    /// static lowest-index pick), and (3) be fully deterministic — the same trail
    /// analyzed twice yields byte-identical activities and the same learned clause.
    /// A no-op (`NoTheory`) theory keeps this focused on the Boolean `VSIDS` core.
    #[test]
    fn vsids_bumps_conflict_vars_and_reorders_decisions() {
        // Build the conflict scenario once on a fresh `Dpll` and return its post-
        // analysis activity vector + learned clause, so we can run it twice and
        // compare for determinism.
        fn run() -> (Vec<f64>, Vec<Lit>) {
            // Four Boolean vars; no clauses needed (we drive `analyze_conflict`
            // directly with a hand-built trail).
            let mut dpll = Dpll::new(4, 0, Vec::new());
            // Decision: v0 := true at level 1.
            dpll.decision_level = 1;
            dpll.value[0] = Some(true);
            dpll.level[0] = 1;
            dpll.trail.push((0, true, Cause::Decision));
            // Implied: v1 := true at level 1, forced by (¬v0 ∨ v1).
            dpll.value[1] = Some(true);
            dpll.level[1] = 1;
            dpll.reason[1] = Some(vec![
                Lit {
                    var: 0,
                    positive: false,
                },
                Lit {
                    var: 1,
                    positive: true,
                },
            ]);
            dpll.trail.push((1, true, Cause::Implied));
            // Conflict clause (¬v0 ∨ ¬v1): both literals false under the trail.
            let conflict = vec![
                Lit {
                    var: 0,
                    positive: false,
                },
                Lit {
                    var: 1,
                    positive: false,
                },
            ];
            let (learned, _backjump, _theory) = dpll.analyze_conflict(&conflict, false);
            (dpll.activity, learned)
        }

        let (activity, learned) = run();
        // (1) Exactly v0 and v1 (resolved through) are bumped; v2, v3 stay zero.
        // Activity only ever increases from 0.0, so "not positive" ⇔ "never bumped".
        assert!(activity[0] > 0.0, "v0 (UIP) must be bumped");
        assert!(activity[1] > 0.0, "v1 (resolved) must be bumped");
        assert!(activity[2] <= 0.0, "untouched v2 stays at zero activity");
        assert!(activity[3] <= 0.0, "untouched v3 stays at zero activity");
        // The learned 1-UIP asserting clause is the unit (¬v0).
        assert_eq!(learned.len(), 1, "1-UIP learns a unit here");
        assert_eq!(learned[0].var, 0);
        assert!(!learned[0].positive, "asserts ¬v0");

        // (2) `pick_unassigned` now prefers a bumped var over a lower-index zero one.
        // Construct a fresh `Dpll`, bump only v2 (a higher index), and confirm the
        // pick is v2 — NOT v0, which the old static lowest-index rule would return.
        let mut picker = Dpll::new(4, 0, Vec::new());
        picker.bump_var(2);
        assert_eq!(
            picker.pick_unassigned(),
            Some(2),
            "VSIDS must pick the most-active var (2), not the lowest index (0)"
        );
        // Ties (all zero) break to the lowest index — the deterministic fallback.
        let plain = Dpll::new(4, 0, Vec::new());
        assert_eq!(
            plain.pick_unassigned(),
            Some(0),
            "all-equal activities tie-break to the lowest index"
        );

        // (3) Determinism: the identical trail analyzed again is byte-identical.
        let (activity2, learned2) = run();
        assert_eq!(
            activity, activity2,
            "VSIDS activities must be deterministic"
        );
        assert_eq!(learned, learned2, "learned clause must be deterministic");
    }

    /// Self-subsuming **minimization** mechanism gate on a hand-built conflict.
    /// The 1-UIP asserting clause is `(¬v0 ∨ ¬v1 ∨ ¬v2)`, but `v2`'s reason is
    /// `(¬v1 ∨ v2)` — so `¬v2` is implied by `¬v1` (already in the clause) and is
    /// redundant. Minimization must drop it, yielding the strictly shorter
    /// `(¬v0 ∨ ¬v1)`. That shorter clause is still a valid resolvent of the
    /// pre-minimization clause against `reason(v2)` on `v2`, hence still entailed —
    /// verdict-invariant. Determinism: the identical trail analyzed twice yields the
    /// identical minimized clause. A no-op theory keeps this on the Boolean core.
    #[test]
    fn minimization_removes_a_self_subsumed_literal() {
        // Reason clauses here all contain the propagated literal as a member (the
        // `Dpll` convention), distinguishing it inside `lit_redundant` by variable.
        fn run() -> (Vec<Lit>, usize) {
            let mut dpll = Dpll::new(5, 0, Vec::new());
            // Level 1: decision v1 := true.
            dpll.decision_level = 1;
            dpll.value[1] = Some(true);
            dpll.level[1] = 1;
            dpll.trail.push((1, true, Cause::Decision));
            // Level 1: implied v2 := true by reason (¬v1 ∨ v2).
            dpll.value[2] = Some(true);
            dpll.level[2] = 1;
            dpll.reason[2] = Some(vec![
                Lit {
                    var: 1,
                    positive: false,
                },
                Lit {
                    var: 2,
                    positive: true,
                },
            ]);
            dpll.trail.push((2, true, Cause::Implied));
            // Level 2: decision v3 := true (an intervening level, unused by the
            // conflict — present so the trail spans several levels).
            dpll.decision_level = 2;
            dpll.value[3] = Some(true);
            dpll.level[3] = 2;
            dpll.trail.push((3, true, Cause::Decision));
            // Level 3 (current): decision v0 := true — the sole current-level
            // literal of the conflict, hence the 1-UIP.
            dpll.decision_level = 3;
            dpll.value[0] = Some(true);
            dpll.level[0] = 3;
            dpll.trail.push((0, true, Cause::Decision));
            // Conflict (¬v0 ∨ ¬v1 ∨ ¬v2): all three literals false under the trail.
            let conflict = vec![
                Lit {
                    var: 0,
                    positive: false,
                },
                Lit {
                    var: 1,
                    positive: false,
                },
                Lit {
                    var: 2,
                    positive: false,
                },
            ];
            let (learned, backjump, _theory) = dpll.analyze_conflict(&conflict, false);
            (learned, backjump)
        }

        let (learned, backjump) = run();
        // Minimization dropped ¬v2 (self-subsumed by ¬v1 via reason(v2)).
        assert_eq!(
            learned.len(),
            2,
            "minimized clause must be shorter than the 3-literal 1-UIP clause: {learned:?}"
        );
        // The asserting (UIP) literal ¬v0 stays at index 0 — the only current-level
        // literal, so still a valid asserting clause.
        assert_eq!(learned[0].var, 0, "UIP literal kept at index 0");
        assert!(!learned[0].positive, "asserts ¬v0");
        // The surviving non-asserting literal is ¬v1 (v2 was removed).
        assert_eq!(learned[1].var, 1, "¬v1 survives, ¬v2 removed");
        assert!(!learned[1].positive, "asserts ¬v1");
        assert!(
            !learned.iter().any(|l| l.var == 2),
            "the self-subsumed literal ¬v2 must be gone: {learned:?}"
        );
        // Backjump is recomputed from the MINIMIZED clause: only ¬v1 (level 1)
        // remains besides the UIP, so the backjump level is 1.
        assert_eq!(backjump, 1, "backjump recomputed from the minimized clause");

        // Still-entailed (resolvent) check: {¬v0, ¬v1} is the resolvent of the
        // pre-minimization {¬v0, ¬v1, ¬v2} with reason(v2) = {¬v1, v2} on v2, so it
        // is logically implied — minimization is verdict-invariant.
        // Determinism: the same hand-built trail minimizes identically.
        let (learned2, backjump2) = run();
        assert_eq!(learned, learned2, "minimized clause must be deterministic");
        assert_eq!(backjump, backjump2, "backjump must be deterministic");
    }

    /// Phase-saving mechanism gate (verdict-invariant heuristic). Three claims:
    /// (1) `saved_phase` initializes to `true` so a never-seen variable's first
    /// decision matches the prior fixed `true`-first default (the determinism
    /// baseline); (2) [`Dpll::assign`] updates `saved_phase[var]` to the assigned
    /// value on *every* assignment (decision or propagation); (3) after that
    /// polarity is recorded, a re-decision genuinely reuses the saved phase rather
    /// than the fixed default — here `false`, the opposite of the old default.
    /// With `atom_count == 0`, [`Dpll::assign`]'s `var < atom_count` guard never
    /// touches the theory, so a no-op theory keeps this on the Boolean core.
    #[test]
    fn phase_saving_updates_on_assign_and_steers_redecision() {
        /// No-op theory: every variable is a pure Boolean (no atom is mirrored,
        /// since `atom_count == 0`), so these are never called — they exist only to
        /// satisfy the [`TheorySolver`] bound.
        struct NoTheory;
        impl TheorySolver for NoTheory {
            fn assert(&mut self, _atom: usize, _value: bool) -> Result<(), Vec<TheoryLit>> {
                Ok(())
            }
            fn push(&mut self) {}
            fn pop(&mut self) {}
            fn propagate(&self) -> Vec<TheoryProp> {
                Vec::new()
            }
        }

        let mut theory = NoTheory;
        let mut dpll = Dpll::new(3, 0, Vec::new());
        // (1) Fresh init: every saved phase is the `true`-first default.
        assert_eq!(
            dpll.saved_phase,
            vec![true, true, true],
            "saved_phase initializes to the true-first default"
        );

        // (2) Assign v0 := false (as if a decision had branched false). `assign`
        // must record that polarity into saved_phase.
        dpll.decision_level = 1;
        dpll.assign(&mut theory, 0, false, Cause::Decision, None, false)
            .expect("no-theory assign cannot fail");
        assert!(
            !dpll.saved_phase[0],
            "assign must save the assigned polarity (false here)"
        );
        // A propagation polarity is saved too: v1 := false, implied.
        dpll.assign(&mut theory, 1, false, Cause::Implied, None, false)
            .expect("no-theory assign cannot fail");
        assert!(
            !dpll.saved_phase[1],
            "assign saves the polarity of propagations as well as decisions"
        );

        // (3) Unassign v0 (as a backjump would) — saved_phase must survive — then a
        // re-decision reuses the saved `false`, not the fixed `true` default.
        dpll.value[0] = None;
        assert!(
            !dpll.saved_phase[0],
            "saved_phase outlives the variable being unassigned"
        );
        let redecision_polarity = dpll.saved_phase[0];
        assert!(
            !redecision_polarity,
            "re-decision uses the saved phase (false), not the old true-first default"
        );
        // v2 was never assigned, so it would still decide at the default `true`.
        assert!(
            dpll.saved_phase[2],
            "an untouched variable still decides at the true-first default"
        );
    }

    #[test]
    fn dpll_unit_propagation_honors_expired_deadline() {
        struct NoTheory;
        impl TheorySolver for NoTheory {
            fn assert(&mut self, _atom: usize, _value: bool) -> Result<(), Vec<TheoryLit>> {
                Ok(())
            }
            fn push(&mut self) {}
            fn pop(&mut self) {}
            fn propagate(&self) -> Vec<TheoryProp> {
                Vec::new()
            }
        }

        let mut theory = NoTheory;
        let clauses = vec![vec![Lit {
            var: 0,
            positive: true,
        }]];
        let mut dpll = Dpll::new(1, 0, clauses);
        let expired = Instant::now()
            .checked_sub(Duration::from_secs(1))
            .expect("subtract one second from now");

        assert!(
            matches!(
                dpll.unit_propagate(&mut theory, Some(expired)),
                Err(PropagationStop::Timeout)
            ),
            "expired deadline should stop unit propagation before scanning clauses"
        );
        assert_eq!(dpll.value[0], None, "timeout must not assign any literal");
    }

    /// End-to-end determinism through the public driver: the same `QF_LRA` query
    /// decided twice must yield the same verdict and the same `sat` model (the
    /// `VSIDS` decision order is a deterministic function of the encoding, so the
    /// whole search trajectory — and thus the witness — is reproducible).
    #[test]
    fn driver_is_deterministic_across_repeated_runs() {
        // A mixed sat instance with disjunction (forces branching, hence VSIDS).
        let mut arena = TermArena::new();
        let x = rvar(&mut arena, "x");
        let y = rvar(&mut arena, "y");
        let zero = rconst(&mut arena, 0);
        let lt = arena.real_lt(x, y).expect("x<y");
        let ge = arena.real_ge(y, zero).expect("y>=0");
        let or = arena.or(lt, ge).expect("or");
        let cfg = SolverConfig::default();

        let first = check_qf_lra_online(&arena, &[or, ge], &cfg).expect("decidable");
        let second = check_qf_lra_online(&arena, &[or, ge], &cfg).expect("decidable");
        match (first, second) {
            (CheckResult::Sat(m1), CheckResult::Sat(m2)) => {
                assert!(replays(&arena, &[or, ge], &m1));
                assert_eq!(
                    m1.get(symbol_of(&arena, x)),
                    m2.get(symbol_of(&arena, x)),
                    "repeated runs must yield the same model for x"
                );
                assert_eq!(
                    m1.get(symbol_of(&arena, y)),
                    m2.get(symbol_of(&arena, y)),
                    "repeated runs must yield the same model for y"
                );
            }
            (a, b) => assert_eq!(a, b, "repeated runs must yield the same verdict"),
        }
    }

    /// The [`SymbolId`] backing a declared variable term (for model lookups).
    fn symbol_of(arena: &TermArena, var: TermId) -> SymbolId {
        match arena.node(var) {
            TermNode::Symbol(s) => *s,
            _ => panic!("expected a symbol term"),
        }
    }

    /// A tiny deterministic LCG (numerical-recipes constants) for the in-source
    /// 1-UIP soundness fuzz — no `rand`, no clock, reproducible from the seed.
    struct Lcg(u64);

    impl Lcg {
        fn next_u64(&mut self) -> u64 {
            self.0 = self
                .0
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            self.0
        }

        fn below(&mut self, n: u64) -> u64 {
            self.next_u64() % n
        }
    }

    /// Builds a random linear order/equality atom `Σ c_i·x_i + k REL 0` over the
    /// given real variables.
    fn random_lra_atom(arena: &mut TermArena, lcg: &mut Lcg, vars: &[TermId]) -> TermId {
        let mut expr: Option<TermId> = None;
        for &v in vars {
            let c = i128::from(lcg.below(7)) - 3;
            if c == 0 {
                continue;
            }
            let coeff = arena.real_const(Rational::integer(c));
            let term = arena.real_mul(coeff, v).expect("c*x");
            expr = Some(match expr {
                None => term,
                Some(acc) => arena.real_add(acc, term).expect("acc+term"),
            });
        }
        let k = i128::from(lcg.below(11)) - 5;
        let kconst = arena.real_const(Rational::integer(k));
        let lhs = match expr {
            None => kconst,
            Some(acc) => arena.real_add(acc, kconst).expect("acc+k"),
        };
        let zero = arena.real_const(Rational::zero());
        match lcg.below(5) {
            0 => arena.real_lt(lhs, zero).expect("lt"),
            1 => arena.real_le(lhs, zero).expect("le"),
            2 => arena.real_gt(lhs, zero).expect("gt"),
            3 => arena.real_ge(lhs, zero).expect("ge"),
            _ => arena.eq(lhs, zero).expect("eq"),
        }
    }

    /// For one solved instance: independently re-validate every **pure theory
    /// lemma** learned clause with the trusted offline decider — `¬clause` together
    /// with the level-0 facts it rests on must be `check_with_lra`-UNSAT (the
    /// clause is genuinely entailed). This runs AFTER minimization, so it certifies
    /// the *minimized* clauses are still implied. Returns how many clauses were
    /// successfully entailment-checked; panics on an unsound (non-entailed) clause.
    fn check_learned_clauses_entailed(
        arena: &mut TermArena,
        atoms: &[TermId],
        diag: &OnlineDiag,
    ) -> usize {
        let mut checked = 0_usize;
        for ((clause, &is_lemma), level0) in diag
            .learned
            .iter()
            .zip(&diag.lemma_flags)
            .zip(&diag.lemma_level0)
        {
            // Only PURE THEORY LEMMAS are entailed by the theory plus the level-0
            // facts — a 1-UIP clause that resolved (in analysis OR minimization)
            // through Boolean input clauses is entailed by formula+theory, not the
            // theory, so the conjunctive offline decider is not its oracle.
            if !is_lemma {
                continue;
            }
            // Restrict to atom-only clauses (Tseitin aux vars have no atom term to
            // negate); theory lemmas over the order/eq fragment are these.
            if clause.iter().any(|l| l.var >= diag.atom_count) {
                continue;
            }
            // ¬clause ∧ level0-facts: every clause literal falsified (atom `var`
            // asserted at `!positive`) together with the unconditional level-0 atom
            // assignments the lemma rests on — must be theory UNSAT.
            let mut neg_terms: Vec<TermId> = Vec::with_capacity(clause.len() + level0.len());
            for lit in clause {
                let atom = diag.atom_terms[lit.var];
                let term = if lit.positive {
                    arena.not(atom).expect("not")
                } else {
                    atom
                };
                neg_terms.push(term);
            }
            for &(atom_idx, value) in level0 {
                let atom = diag.atom_terms[atom_idx];
                let term = if value {
                    atom
                } else {
                    arena.not(atom).expect("not")
                };
                neg_terms.push(term);
            }
            // The offline decider may decline a negated equality (real disequality is
            // out of its conjunctive scope) — a sound skip, not a clause defect.
            match crate::lra::check_with_lra(arena, &neg_terms) {
                Ok(CheckResult::Unsat) => checked += 1,
                Ok(CheckResult::Sat(m)) => panic!(
                    "UNSOUND LEARNED CLAUSE: ¬clause is SAT\nclause={clause:?}\n\
                     assertions={atoms:?}\nmodel={m:?}"
                ),
                Ok(CheckResult::Unknown(_)) | Err(_) => {}
            }
        }
        checked
    }

    /// SOUNDNESS gate for **1-UIP theory-conflict learning + self-subsuming
    /// minimization**: over a deterministic LCG corpus of random `QF_LRA` formulas
    /// with **disjunctive** assertions (so the driver must branch and learns
    /// non-trivial asserting clauses), drive the online driver and, for EVERY
    /// learned asserting clause whose literals are all theory atoms, independently
    /// verify with the trusted offline decider that the (minimized) clause is
    /// *entailed* — i.e. `¬clause` is `check_with_lra`-UNSAT. A learned clause that
    /// isn't implied is a hard failure (an unsound lemma would corrupt the search).
    /// Also proves the 1-UIP path FIRES, that minimization FIRES (removes ≥1
    /// literal on some conflict), and that learned clauses are strictly SHORTER on
    /// average than the full `¬⋀core` conflict clauses.
    #[test]
    fn learned_clauses_are_entailed_and_shorter() {
        let mut lcg = Lcg(0x1c1c_2b2b_3c3c_4d4d);
        let mut fires_total = 0_usize;
        let mut learned_len_total = 0_u64;
        let mut conflict_len_total = 0_u64;
        let mut clauses_checked = 0_usize;
        let mut minimize_fires_total = 0_usize;
        let mut minimize_removed_total = 0_u64;

        for _ in 0..4000 {
            let mut arena = TermArena::new();
            let nvars = 2 + usize::try_from(lcg.below(2)).expect("small");
            let vars: Vec<TermId> = (0..nvars)
                .map(|i| {
                    let s = arena
                        .declare(&format!("v{i}"), Sort::Real)
                        .expect("declare");
                    arena.var(s)
                })
                .collect();
            // A pool of order/eq atoms; each assertion is a random *disjunction*
            // of two or three of them (so the driver must decide between them,
            // exercising real 1-UIP backjump learning rather than level-0 unit
            // propagation). A wider pool and wider clauses drive deeper search.
            let pool_n = 6;
            let pool: Vec<TermId> = (0..pool_n)
                .map(|_| random_lra_atom(&mut arena, &mut lcg, &vars))
                .collect();
            let pick = |lcg: &mut Lcg| pool[usize::try_from(lcg.below(pool_n)).expect("small")];
            let nclauses = 3 + usize::try_from(lcg.below(4)).expect("small");
            let atoms: Vec<TermId> = (0..nclauses)
                .map(|_| {
                    let width = 2 + usize::try_from(lcg.below(2)).expect("small"); /* 2..=3 */
                    let mut term = pick(&mut lcg);
                    for _ in 1..width {
                        let b = pick(&mut lcg);
                        term = arena.or(term, b).expect("or");
                    }
                    term
                })
                .collect();

            let Some(diag) = run_online_diag(&arena, &atoms) else {
                continue;
            };
            fires_total += diag.analyze_fires;
            learned_len_total += diag.learned_len_total;
            conflict_len_total += diag.conflict_len_total;
            minimize_fires_total += diag.minimize_fires;
            minimize_removed_total += diag.minimize_removed_total;
            clauses_checked += check_learned_clauses_entailed(&mut arena, &atoms, &diag);
        }

        eprintln!(
            "1-UIP gate: fires={fires_total}, clauses_checked={clauses_checked}, \
             learned_len_total={learned_len_total}, conflict_len_total={conflict_len_total}, \
             minimize_fires={minimize_fires_total}, minimize_removed={minimize_removed_total}"
        );
        assert!(fires_total > 50, "1-UIP analysis never meaningfully fired");
        assert!(
            clauses_checked > 20,
            "too few learned clauses entailment-checked ({clauses_checked})"
        );
        // The improvement metric: 1-UIP asserting clauses are strictly shorter
        // than the full conflict cores on average.
        assert!(
            learned_len_total < conflict_len_total,
            "learned clauses not shorter on average ({learned_len_total} vs {conflict_len_total})"
        );
        // Minimization must FIRE: at least one conflict had a 1-UIP literal removed
        // by self-subsuming minimization (and the entailment check above already
        // re-validated every learned clause is STILL implied AFTER minimization).
        assert!(
            minimize_fires_total > 0 && minimize_removed_total > 0,
            "self-subsuming minimization never removed a literal \
             (fires={minimize_fires_total}, removed={minimize_removed_total})"
        );
    }

    /// Builds a `Dpll` + `LraTheory` over a conjunction of `assertions` exactly as
    /// [`check_qf_lra_online`] does, for the in-source reduce-database tests.
    /// Returns the wired solver and theory (un-run), plus the registered atom
    /// terms, so a test can lower the reduce budget before `solve`.
    fn build_solver(arena: &TermArena, assertions: &[TermId]) -> (Dpll, LraTheory) {
        let mut atom_terms: Vec<TermId> = Vec::new();
        let mut seen = HashSet::new();
        for &a in assertions {
            collect_lra_atoms(arena, a, &mut atom_terms, &mut seen);
        }
        let mut enc = Encoder::new(&atom_terms);
        let mut clauses: Vec<Vec<Lit>> = Vec::new();
        for &assertion in assertions {
            let top = enc
                .encode(arena, assertion, &mut clauses)
                .expect("encodable");
            clauses.push(vec![Lit {
                var: top,
                positive: true,
            }]);
        }
        let atom_count = atom_terms.len();
        let mut builder = AtomBuilder::default();
        let atoms: Vec<AtomKind> = atom_terms
            .iter()
            .map(|&t| builder.build(arena, t))
            .collect();
        let nvars = builder.vars.len();
        let mut atoms = atoms;
        let forms = assign_forms(&mut atoms);
        let simplex =
            build_simplex_engine(&mut atoms, nvars, TableauAdmission::DenseCells).map(RefCell::new);
        // Order-preserving scan filter for `propagate_bounds`; see the field docs.
        let propagatable = propagatable_atoms(&atoms, forms);
        let implied = implied_state(nvars, &atoms);
        let theory = LraTheory {
            atoms,
            nvars,
            live: Vec::new(),
            assigned: vec![None; atom_count],
            assigned_log: Vec::new(),
            trail: Vec::new(),
            vars: builder.vars,
            deadline: None,
            simplex,
            deferred_final_check: false,
            bound_lower: vec![None; forms],
            bound_upper: vec![None; forms],
            bound_log: Vec::new(),
            budget_bytes: DEFAULT_ONLINE_LRA_BUDGET_BYTES,
            propagatable,
            propagations_offered: 0,
            assert_partial_conflicts: 0,
            bound_scan_calls: 0,
            bound_scan_atoms: 0,
            final_check_conflicts: 0,
            final_check_core_literals: 0,
            final_check_core_widenings: 0,
            final_check_live_rows: 0,
            implied,
            diseq_split: false,
            split_of: BTreeMap::new(),
            pending_new_atoms: 0,
            diseq_splits: 0,
            diseq_split_conflicts: 0,
        };
        let solver = Dpll::new(enc.var_count, atom_count, clauses);
        (solver, theory)
    }

    /// A Boolean-**pigeonhole** `QF_LRA` formula whose `pigeons × holes` atoms are
    /// *independent* real order atoms (`x_{p,h} < 0`, each over its own real
    /// variable — so every Boolean assignment is trivially theory-feasible and the
    /// feasibility check stays cheap). The Boolean skeleton — "each pigeon in some
    /// hole" ∧ "no two pigeons share a hole" — is purely-Boolean **UNSAT** whenever
    /// `pigeons > holes`, forcing the `Dpll` to learn many 1-UIP asserting clauses
    /// quickly. This is the cheap-theory / hard-Boolean shape that exercises
    /// [`Dpll::reduce_db`] without slow Fourier–Motzkin work. Returns the arena and
    /// the assertion list.
    fn pigeonhole_real_formula(pigeons: usize, holes: usize) -> (TermArena, Vec<TermId>) {
        let mut arena = TermArena::new();
        let zero = arena.real_const(Rational::zero());
        // atom[p][h] is `x_{p,h} < 0` over a fresh real variable.
        let mut atom = vec![vec![arena.bool_const(false); holes]; pigeons];
        for (p, row) in atom.iter_mut().enumerate() {
            for (h, slot) in row.iter_mut().enumerate() {
                let s = arena
                    .declare(&format!("x_{p}_{h}"), Sort::Real)
                    .expect("declare");
                let v = arena.var(s);
                *slot = arena.real_lt(v, zero).expect("x<0");
            }
        }
        let mut assertions: Vec<TermId> = Vec::new();
        // Each pigeon occupies at least one hole: OR over its holes.
        for row in &atom {
            let mut clause = row[0];
            for &a in &row[1..] {
                clause = arena.or(clause, a).expect("or");
            }
            assertions.push(clause);
        }
        // No two pigeons share a hole: for each pigeon pair, forbid them sharing
        // any single hole — ¬(atom[p1][h] ∧ atom[p2][h]) over the zipped columns.
        for p1 in 0..pigeons {
            for p2 in (p1 + 1)..pigeons {
                for (&a1, &a2) in atom[p1].iter().zip(&atom[p2]) {
                    let both = arena.and(a1, a2).expect("and");
                    assertions.push(arena.not(both).expect("not"));
                }
            }
        }
        (arena, assertions)
    }

    /// Cross-checks the online verdict against running the *same* `Dpll` driver
    /// with reduction disabled (the never-delete baseline) — the cleanest
    /// verdict-invariance oracle, since the formulas here are disjunctive (outside
    /// the conjunctive offline decider's scope). Deletion only forgoes pruning, so
    /// both runs must reach the same sat/unsat. Returns `(unsat, deleted_count,
    /// reductions, no_stale_reason)` for the reduced run.
    fn reduced_vs_baseline(
        arena: &TermArena,
        assertions: &[TermId],
        reduce_first: usize,
    ) -> (bool, usize, usize, bool) {
        // Baseline: no reduction (budget stays astronomically high).
        let (mut base_solver, mut base_theory) = build_solver(arena, assertions);
        base_solver.set_reduce_first_for_test(usize::MAX);
        let base_unsat = base_solver.solve(&mut base_theory);
        // Reduced: a low budget so reduce_db fires.
        let (mut solver, mut theory) = build_solver(arena, assertions);
        solver.set_reduce_first_for_test(reduce_first);
        let unsat = solver.solve(&mut theory);
        assert_eq!(
            unsat, base_unsat,
            "reduce_db FLIPPED the verdict vs the never-delete baseline \
             (reduced={unsat}, baseline={base_unsat})"
        );
        (
            unsat,
            solver.deleted_learned_count(),
            solver.reductions(),
            solver.no_deleted_active_reason(),
        )
    }

    /// `reduce_db` must FIRE on conflict-heavy instances once the learned count
    /// crosses a (lowered) budget — deletions actually happen — AND the verdict is
    /// unchanged vs the never-delete baseline (verdict invariance), AND no
    /// tombstoned clause is ever an active reason on the trail (the stale-reason
    /// guard), AND every `sat` model still replays against the original assertions.
    #[test]
    fn reduce_db_fires_and_keeps_the_verdict() {
        let mut total_deleted = 0_usize;
        let mut total_reductions = 0_usize;
        // A handful of pigeonhole sizes; each is purely-Boolean UNSAT and forces
        // many learned clauses, crossing the lowered budget repeatedly.
        for &(pigeons, holes) in &[(5_usize, 4_usize), (6, 5), (7, 6)] {
            let (arena, assertions) = pigeonhole_real_formula(pigeons, holes);
            let (unsat, deleted, reductions, no_stale) =
                reduced_vs_baseline(&arena, &assertions, 3);
            assert!(unsat, "pigeonhole {pigeons}->{holes} must be UNSAT");
            assert!(
                no_stale,
                "a deleted learned clause is still an active reason (stale reason!)"
            );
            total_deleted += deleted;
            total_reductions += reductions;
        }
        eprintln!("reduce_db gate: reductions={total_reductions}, deleted_total={total_deleted}");
        assert!(
            total_reductions > 0 && total_deleted > 0,
            "reduce_db never fired / deleted nothing (reductions={total_reductions}, \
             deleted={total_deleted})"
        );
    }

    /// Luby restarts must FIRE on conflict-heavy instances (with the unit lowered so
    /// a small fixture crosses the trigger) AND be verdict-invariant: a restart
    /// abandons only the current partial assignment, keeping every learned clause and
    /// activity, so the verdict matches the never-restart baseline. After every
    /// restart — and after the whole solve — the theory is popped back to its root
    /// (its push/pop stack is balanced: empty trail), the guard against a restart
    /// that pops too few/many theory levels and corrupts the theory.
    #[test]
    fn restarts_fire_and_keep_the_verdict() {
        let mut total_restarts = 0_u64;
        for &(pigeons, holes) in &[(5_usize, 4_usize), (6, 5), (7, 6)] {
            let (arena, assertions) = pigeonhole_real_formula(pigeons, holes);

            // Baseline: restarts disabled (the trigger is never crossed), the
            // clean never-restart verdict oracle.
            let (mut base_solver, mut base_theory) = build_solver(&arena, &assertions);
            base_solver.disable_restarts_for_test();
            let base_unsat = base_solver.solve(&mut base_theory);
            assert_eq!(
                base_solver.restarts(),
                0,
                "baseline unexpectedly restarted — the comparison is no longer clean"
            );
            assert!(
                base_theory.trail.is_empty(),
                "baseline theory push/pop imbalance ({} stray level(s))",
                base_theory.trail.len()
            );

            // Restart-enabled: lower the unit so the Luby trigger crosses repeatedly.
            let (mut solver, mut theory) = build_solver(&arena, &assertions);
            solver.force_early_restart_for_test();
            let unsat = solver.solve(&mut theory);

            assert_eq!(
                unsat, base_unsat,
                "restarts FLIPPED the verdict vs the never-restart baseline \
                 (restarted={unsat}, baseline={base_unsat}) on pigeonhole {pigeons}->{holes}"
            );
            assert!(unsat, "pigeonhole {pigeons}->{holes} must be UNSAT");
            assert!(
                solver.restarts() > 0,
                "restarts never fired on pigeonhole {pigeons}->{holes} (count={})",
                solver.restarts()
            );
            // Theory push/pop balance: after the solve returns the theory has been
            // popped back to its root state (no decision levels left on its stack).
            // A restart that popped too few/many levels would leave a residue here.
            assert!(
                theory.trail.is_empty(),
                "theory push/pop IMBALANCE after restarts: {} stray level(s) left on \
                 the theory trail (pigeonhole {pigeons}->{holes})",
                theory.trail.len()
            );
            total_restarts += solver.restarts();
        }
        eprintln!("restart gate: total_restarts={total_restarts}");
        assert!(
            total_restarts > 0,
            "Luby restarts never fired across the fixtures (total={total_restarts})"
        );
    }

    /// Determinism: the same query solved twice yields the identical verdict and the
    /// identical restart trajectory (count). The Luby schedule is a pure function of
    /// the restart index, so the restart points — and the whole search trajectory —
    /// are reproducible.
    #[test]
    fn restarts_are_deterministic() {
        let (arena, assertions) = pigeonhole_real_formula(6, 5);

        let run = || {
            let (mut solver, mut theory) = build_solver(&arena, &assertions);
            solver.force_early_restart_for_test();
            let unsat = solver.solve(&mut theory);
            (unsat, solver.restarts())
        };

        let first = run();
        let second = run();
        assert_eq!(
            first, second,
            "non-deterministic restart trajectory: \
             (unsat, restarts) {first:?} != {second:?}"
        );
        assert!(first.1 > 0, "expected restarts to fire (count={})", first.1);
    }

    // ---------------------------------------------------------------------
    // ADR-2122 — implied-bound propagation
    // ---------------------------------------------------------------------

    /// Drains one implied-bound pass into `(literal, reason)` pairs.
    ///
    /// Deliberately NOT a re-derivation of the pass: it reads what the theory
    /// actually offered the driver, which is the only thing a soundness claim
    /// about propagation can be made of.
    fn implied_pass(theory: &mut LraTheory) -> Vec<(TheoryLit, Vec<TheoryLit>)> {
        let mut queue = PropagationQueue::default();
        theory.implied_bound_pass(&mut queue);
        queue
            .entries()
            .iter()
            .map(|(lit, why)| {
                let TheoryExplanation::Eager(reason) = why else {
                    panic!("ADR-2122 offers only eager explanations");
                };
                (*lit, reason.clone())
            })
            .collect()
    }

    /// The whole point of the mechanism, as a positive control with its own
    /// negative control beside it.
    ///
    /// `x ≤ 1` and `y ≤ 2` entail `x + y ≤ 5`, and the form-level propagator
    /// **cannot see it**: the three atoms bound three different linear forms,
    /// and [`LraTheory::propagate_bounds`] only ever compares bounds on the
    /// SAME form. That is exactly the gap ADR-2111 measured as 19 propagations
    /// against 836,531 decisions, so the test asserts both halves — the new
    /// pass offers the literal, and the old scan offers nothing on the same
    /// state. A pass that fired but on something the form scan already had
    /// would be worth nothing and would pass a one-sided test.
    #[test]
    fn implied_bounds_propagate_an_atom_no_form_bound_could() {
        let mut arena = TermArena::new();
        let x = rvar(&mut arena, "x");
        let y = rvar(&mut arena, "y");
        let one = rconst(&mut arena, 1);
        let two = rconst(&mut arena, 2);
        let five = rconst(&mut arena, 5);
        let sum = arena.real_add(x, y).expect("x+y");
        let a0 = arena.real_le(x, one).expect("x<=1");
        let a1 = arena.real_le(y, two).expect("y<=2");
        let a2 = arena.real_le(sum, five).expect("x+y<=5");
        let atoms = [a0, a1, a2];

        let mut theory = LraTheory::new(&arena, &atoms)
            .with_deferred_final_check()
            .with_bound_propagation(BoundPropagation::On);
        theory.assert(0, true).expect("x<=1 is feasible");
        theory.assert(1, true).expect("y<=2 is feasible");

        let offered = implied_pass(&mut theory);
        assert_eq!(
            offered.len(),
            1,
            "exactly the one unassigned atom is entailed: {offered:?}"
        );
        assert_eq!(
            offered[0].0,
            TheoryLit {
                atom: 2,
                value: true
            },
            "x+y<=5 must be propagated TRUE"
        );
        assert_eq!(
            offered[0].1,
            vec![
                TheoryLit {
                    atom: 0,
                    value: true
                },
                TheoryLit {
                    atom: 1,
                    value: true
                }
            ],
            "the explanation names exactly the two bounds the sum used, ascending"
        );
        assert_eq!(
            LraTheory::implied_propagation_is_valid(
                &theory.atoms,
                theory.nvars,
                2,
                true,
                &offered[0].1,
                None,
            ),
            Some(true),
            "the simplex must refute the reasons together with the negation"
        );

        // The negative control, on the SAME state: the form-level scan this
        // pass sits beside offers nothing here, so the literal above is new
        // capability and not a second route to something we already had.
        let mut form_only = LraTheory::new(&arena, &atoms).with_deferred_final_check();
        form_only.assert(0, true).expect("x<=1 is feasible");
        form_only.assert(1, true).expect("y<=2 is feasible");
        let mut queue = PropagationQueue::default();
        form_only.propagate_bounds(&mut queue);
        assert!(
            queue.is_empty(),
            "the form-level scan must offer nothing on this state: {:?}",
            queue.entries()
        );
    }

    /// **The soundness-negative fixture.** A satisfiable system in which one
    /// wrong implied bound propagates a literal that makes it unsat.
    ///
    /// The one way [`unit_col_bound`] can be wrong that nothing else catches is
    /// the SIDE: `−x − 3 ≤ 0` is `x ≥ −3`, a LOWER bound, because the
    /// coefficient is negative and dividing by a negative flips the relation.
    /// Read as an upper bound it becomes `x ≤ −3`, which is false of every
    /// point the constraint actually allows.
    ///
    /// The pair is written with the **satisfiable arm first**, so the `unsat`
    /// below is read as a distinction the engine draws rather than as a blanket
    /// refusal:
    ///
    /// - `x ≥ −3 ∧ x > 0` is FEASIBLE (`x = 1`), so the propagator must not
    ///   offer anything that contradicts it;
    /// - `x ≥ −3 ∧ x ≤ −5` is INFEASIBLE, and the propagator must see it
    ///   coming: from `x ≥ −3` alone it propagates `¬(x ≤ −5)`.
    ///
    /// Under the flipped side the second propagation **disappears** — `x ≤ −3`
    /// gives `−x` no upper bound at all — so the mutation is caught by an
    /// absence, and the first arm is what shows the absence is not the whole
    /// mechanism being off.
    #[test]
    fn a_seed_bound_on_the_wrong_side_would_propagate_into_a_satisfiable_system() {
        let mut arena = TermArena::new();
        let x = rvar(&mut arena, "x");
        let zero = rconst(&mut arena, 0);
        let minus_three = rconst(&mut arena, -3);
        let minus_five = rconst(&mut arena, -5);
        // `x >= -3`, `x <= 0`, `x <= -5`.
        let a0 = arena.real_ge(x, minus_three).expect("x>=-3");
        let a1 = arena.real_le(x, zero).expect("x<=0");
        let a2 = arena.real_le(x, minus_five).expect("x<=-5");
        let atoms = [a0, a1, a2];

        // Arm 1, SATISFIABLE: `x >= -3` and `x > 0` have the model `x = 1`.
        let mut sat = LraTheory::new(&arena, &atoms)
            .with_deferred_final_check()
            .with_bound_propagation(BoundPropagation::On);
        sat.assert(0, true).expect("x>=-3");
        sat.assert(1, false).expect("x>0");
        assert!(
            matches!(sat.final_check(), FinalCheckOutcome::Sat),
            "x >= -3 and x > 0 are jointly satisfiable"
        );

        // Arm 2: from `x >= -3` alone the propagator must refute `x <= -5`, and
        // the explanation must be the one asserted literal.
        let mut probe = LraTheory::new(&arena, &atoms)
            .with_deferred_final_check()
            .with_bound_propagation(BoundPropagation::On);
        probe.assert(0, true).expect("x>=-3");
        let offered = implied_pass(&mut probe);
        let refutation = offered
            .iter()
            .find(|(lit, _)| lit.atom == 2)
            .expect("x >= -3 refutes x <= -5, so atom 2 must be propagated");
        assert!(!refutation.0.value, "atom 2 is propagated FALSE");
        assert_eq!(
            refutation.1,
            vec![TheoryLit {
                atom: 0,
                value: true
            }],
            "explained by the single bound that implies it"
        );
        for (lit, reason) in &offered {
            assert_eq!(
                LraTheory::implied_propagation_is_valid(
                    &probe.atoms,
                    probe.nvars,
                    lit.atom,
                    lit.value,
                    reason,
                    None,
                ),
                Some(true),
                "every offered explanation must be a valid implication: {lit:?} {reason:?}"
            );
        }

        // Arm 3, the distinction: asserting BOTH is infeasible, and the engine
        // says so rather than refusing everything.
        let mut unsat = LraTheory::new(&arena, &atoms)
            .with_deferred_final_check()
            .with_bound_propagation(BoundPropagation::On);
        unsat.assert(0, true).expect("x>=-3");
        let crossed = unsat.assert(2, true).is_err()
            || matches!(unsat.final_check(), FinalCheckOutcome::Conflict(_));
        assert!(crossed, "x >= -3 and x <= -5 are infeasible");
    }

    /// Strictness is where an interval argument goes wrong quietly, so both
    /// directions are pinned: a STRICT bound entails the non-strict atom at the
    /// same threshold, and a non-strict bound does **not** entail the strict
    /// one.
    #[test]
    fn strictness_at_the_boundary_entails_one_way_only() {
        for (strict_source, expect) in [(true, true), (false, false)] {
            let mut arena = TermArena::new();
            let x = rvar(&mut arena, "x");
            let y = rvar(&mut arena, "y");
            let one = rconst(&mut arena, 1);
            let zero = rconst(&mut arena, 0);
            let sum = arena.real_add(x, y).expect("x+y");
            // Source: `x < 1` or `x <= 1`; target: `x + y < 1` with `y <= 0`.
            let a0 = if strict_source {
                arena.real_lt(x, one).expect("x<1")
            } else {
                arena.real_le(x, one).expect("x<=1")
            };
            let a1 = arena.real_le(y, zero).expect("y<=0");
            let a2 = arena.real_lt(sum, one).expect("x+y<1");
            let atoms = [a0, a1, a2];
            let mut theory = LraTheory::new(&arena, &atoms)
                .with_deferred_final_check()
                .with_bound_propagation(BoundPropagation::On);
            theory.assert(0, true).expect("bound on x");
            theory.assert(1, true).expect("y<=0");
            let offered = implied_pass(&mut theory);
            let fired = offered.iter().any(|(lit, _)| lit.atom == 2 && lit.value);
            assert_eq!(
                fired, expect,
                "strict_source={strict_source}: sup(x+y-1) = 0, so only a STRICT \
                 supremum entails the strict atom; offered {offered:?}"
            );
            for (lit, reason) in &offered {
                assert_eq!(
                    LraTheory::implied_propagation_is_valid(
                        &theory.atoms,
                        theory.nvars,
                        lit.atom,
                        lit.value,
                        reason,
                        None,
                    ),
                    Some(true),
                    "offered explanation must verify: {lit:?} {reason:?}"
                );
            }
        }
    }

    /// The lever is OFF by default and the pass is then not merely quiet but
    /// **absent**: no table is allocated and the entry point returns on its
    /// first line, which is what makes "a default build is byte-identical" a
    /// property rather than a hope.
    ///
    /// The ambient variable is honoured rather than assumed away — a test that
    /// passes only under one shell's environment is a gate on that shell.
    #[test]
    fn the_implied_bound_lever_is_off_by_default_and_the_pass_is_absent() {
        assert_eq!(bound_propagation_mode(), bound_propagation_mode());
        if std::env::var_os("AXEYUM_LRA_BOUND_PROPAGATION").is_none() {
            assert_eq!(bound_propagation_mode(), BoundPropagation::Off);
            let mut arena = TermArena::new();
            let x = rvar(&mut arena, "x");
            let one = rconst(&mut arena, 1);
            let a0 = arena.real_le(x, one).expect("x<=1");
            let theory = LraTheory::new(&arena, &[a0]).with_deferred_final_check();
            assert!(
                theory.implied.is_none(),
                "the default build allocates no implied-bound table"
            );
        }
    }

    /// `Probe` builds the same table and answers the same entailment questions
    /// but offers NOTHING, which is what makes a sizing run a measurement of
    /// the search that actually happened rather than of a different one.
    #[test]
    fn probe_mode_counts_without_propagating() {
        let mut arena = TermArena::new();
        let x = rvar(&mut arena, "x");
        let y = rvar(&mut arena, "y");
        let one = rconst(&mut arena, 1);
        let two = rconst(&mut arena, 2);
        let five = rconst(&mut arena, 5);
        let sum = arena.real_add(x, y).expect("x+y");
        let atoms = [
            arena.real_le(x, one).expect("x<=1"),
            arena.real_le(y, two).expect("y<=2"),
            arena.real_le(sum, five).expect("x+y<=5"),
        ];
        let mut theory = LraTheory::new(&arena, &atoms)
            .with_deferred_final_check()
            .with_bound_propagation(BoundPropagation::Probe);
        theory.assert(0, true).expect("x<=1");
        theory.assert(1, true).expect("y<=2");
        assert!(
            implied_pass(&mut theory).is_empty(),
            "Probe offers no literal"
        );
        // ...and the ceiling counter still sees the decision it would have saved.
        theory.note_decision(2, true);
        let counters = theory.engine_counters().expect("warm engine");
        assert_eq!(counters.decisions_on_tracked_atoms, 1);
        assert_eq!(
            counters.decisions_on_implied_atoms, 1,
            "atom 2 was entailed when the search decided it"
        );
        assert_eq!(
            counters.implied_bound_propagations, 0,
            "Probe never offers, so the propagation counter stays at zero"
        );
    }

    /// A propagation is an assignment the driver has not made yet, so offering
    /// an atom the search has ALREADY assigned is not a propagation — it is a
    /// no-op the driver must re-discard, and at the pass's emission cap it
    /// crowds out real ones.
    ///
    /// This test exists because of what the mutation run said, and the reason
    /// is worth keeping: deleting the assigned-atom skip and deleting the
    /// explanation's bounds killed the **same five tests**, so no test in the
    /// suite could tell those two guards apart. Two guards with one kill set is
    /// the shape this repository has been caught by — six of seven guards in
    /// one suite were removable because they all rejected through one shared
    /// check. This one asks only about the atoms, never about the explanations,
    /// so it separates them.
    #[test]
    fn the_pass_never_offers_an_atom_the_search_has_already_assigned() {
        let mut arena = TermArena::new();
        let x = rvar(&mut arena, "x");
        let y = rvar(&mut arena, "y");
        let one = rconst(&mut arena, 1);
        let two = rconst(&mut arena, 2);
        let five = rconst(&mut arena, 5);
        let sum = arena.real_add(x, y).expect("x+y");
        let atoms = [
            arena.real_le(x, one).expect("x<=1"),
            arena.real_le(y, two).expect("y<=2"),
            arena.real_le(sum, five).expect("x+y<=5"),
        ];
        let mut theory = LraTheory::new(&arena, &atoms)
            .with_deferred_final_check()
            .with_bound_propagation(BoundPropagation::On);
        theory.assert(0, true).expect("x<=1");
        theory.assert(1, true).expect("y<=2");
        // Assign the ENTAILED atom too, so the only atoms the bounds imply are
        // ones the search already holds. A correct pass then offers NOTHING.
        theory.assert(2, true).expect("x+y<=5 is consistent");
        let offered = implied_pass(&mut theory);
        for (lit, _) in &offered {
            assert!(
                theory.assigned[lit.atom].is_none(),
                "the pass offered atom {} which the search had already assigned \
                 to {:?}: {offered:?}",
                lit.atom,
                theory.assigned[lit.atom]
            );
        }
        assert!(
            offered.is_empty(),
            "every atom this fixture entails is already assigned, so a correct \
             pass offers nothing: {offered:?}"
        );
    }

    /// Determinism is a public API promise, so the offered sequence is pinned
    /// against a second run rather than merely against the count.
    #[test]
    fn implied_bound_propagation_is_reproducible() {
        let mut arena = TermArena::new();
        let vars: Vec<TermId> = (0..4).map(|i| rvar(&mut arena, &format!("v{i}"))).collect();
        let mut atoms = Vec::new();
        for (i, &v) in vars.iter().enumerate() {
            let k = rconst(&mut arena, i128::try_from(i).expect("small") + 1);
            atoms.push(arena.real_le(v, k).expect("bound"));
        }
        let s01 = arena.real_add(vars[0], vars[1]).expect("v0+v1");
        let s23 = arena.real_add(vars[2], vars[3]).expect("v2+v3");
        let total = arena.real_add(s01, s23).expect("sum");
        let big = rconst(&mut arena, 50);
        atoms.push(arena.real_le(total, big).expect("sum<=50"));
        let run = || {
            let mut theory = LraTheory::new(&arena, &atoms)
                .with_deferred_final_check()
                .with_bound_propagation(BoundPropagation::On);
            for atom in 0..4 {
                theory.assert(atom, true).expect("feasible");
            }
            let mut queue = PropagationQueue::default();
            theory.implied_bound_pass(&mut queue);
            queue
                .entries()
                .iter()
                .map(|(lit, _)| (lit.atom, lit.value))
                .collect::<Vec<_>>()
        };
        let first = run();
        assert!(!first.is_empty(), "the fixture must propagate something");
        assert_eq!(first, run(), "the offered sequence is reproducible");
    }

    /// **The explanation checker, over a generated population.** Every literal
    /// the propagator offers on a pseudo-random linear system is handed, with
    /// its reasons and its own negation, to the simplex — which must refute
    /// them. The engine shares no arithmetic with [`extremum`], so a sign error
    /// in the interval reasoning is not a sign error in the check.
    ///
    /// The generator is a deterministic LCG, so a failure is reproducible from
    /// its seed. The test requires a NONZERO number of verified propagations:
    /// a generator that happened to produce nothing entailed would otherwise
    /// pass while checking nothing, which is the shape of an empty result from
    /// a tool that never pointed at its subject.
    #[test]
    fn every_offered_implied_bound_explanation_is_a_valid_implication() {
        /// The 64-bit LCG used elsewhere in this crate: explicit state, no
        /// clock, so the population is a function of the seed alone.
        fn next(state: &mut u64) -> u64 {
            *state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            *state >> 33
        }

        let mut verified = 0usize;
        let mut inconclusive = 0usize;
        for seed in 0..1_000u64 {
            let mut state = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(1);
            let mut arena = TermArena::new();
            let nvars = 2 + usize::try_from(next(&mut state) % 3).expect("small");
            let vars: Vec<TermId> = (0..nvars)
                .map(|i| rvar(&mut arena, &format!("x{i}")))
                .collect();
            let mut atoms: Vec<TermId> = Vec::new();
            for _ in 0..(3 + next(&mut state) % 6) {
                // A term over one, two or three variables with small integer
                // coefficients, bounded by a small integer.
                let width = 1 + usize::try_from(next(&mut state) % 3).expect("small");
                let mut expr: Option<TermId> = None;
                for _ in 0..width {
                    let v = vars[usize::try_from(next(&mut state) % nvars as u64).expect("small")];
                    let c = rconst(&mut arena, i128::from(next(&mut state) % 5) - 2);
                    let term = arena.real_mul(c, v).expect("c*v");
                    expr = Some(match expr {
                        None => term,
                        Some(e) => arena.real_add(e, term).expect("sum"),
                    });
                }
                let expr = expr.expect("non-empty");
                let rhs = rconst(&mut arena, i128::from(next(&mut state) % 9) - 4);
                atoms.push(match next(&mut state) % 4 {
                    0 => arena.real_le(expr, rhs).expect("<="),
                    1 => arena.real_lt(expr, rhs).expect("<"),
                    2 => arena.real_ge(expr, rhs).expect(">="),
                    _ => arena.real_gt(expr, rhs).expect(">"),
                });
            }
            let mut theory = LraTheory::new(&arena, &atoms)
                .with_deferred_final_check()
                .with_bound_propagation(BoundPropagation::On);
            // A random assertion prefix, so the table is built from a partial
            // assignment — the state propagation actually runs in.
            for atom in 0..atoms.len() {
                if next(&mut state).is_multiple_of(2) {
                    continue;
                }
                let value = next(&mut state).is_multiple_of(2);
                if theory.assert(atom, value).is_err() {
                    break;
                }
                let mut queue = PropagationQueue::default();
                theory.implied_bound_pass(&mut queue);
                for (lit, why) in queue.entries() {
                    let TheoryExplanation::Eager(reason) = why else {
                        panic!("ADR-2122 offers only eager explanations");
                    };
                    match LraTheory::implied_propagation_is_valid(
                        &theory.atoms,
                        theory.nvars,
                        lit.atom,
                        lit.value,
                        reason,
                        None,
                    ) {
                        Some(true) => verified += 1,
                        Some(false) => panic!(
                            "seed {seed}: the simplex SATISFIED the reasons together with \
                             the negation of {lit:?} — the explanation {reason:?} is not a \
                             valid implication"
                        ),
                        None => inconclusive += 1,
                    }
                }
            }
        }
        // A FLOOR, not the measured value. `verified > 0` alone would let a
        // propagator that went almost completely silent still pass, and a test
        // pinned to the exact count would fail on any harmless generator
        // change. Measured on this population at the time of writing:
        // verified = 904, inconclusive = 0 over 1,000 seeds.
        assert!(
            verified >= 200,
            "the generator produced too few entailed literals for this to be \
             checking anything: verified={verified} inconclusive={inconclusive}"
        );
    }

    // ------------------------------------------------------------------
    // ADR-2147: the disequality split, at the theory level.
    // ------------------------------------------------------------------

    /// `x ≠ y` alone, in the deferred mode. The warm engine's pristine point
    /// is the origin, which sits ON the hyperplane `x = y`; with the split
    /// armed the complete check must register the two strict halves rather
    /// than answer `Sat` over a point the replay gate would reject.
    #[test]
    fn a_violated_disequality_registers_its_two_strict_halves_once() {
        let mut arena = TermArena::new();
        let x = rvar(&mut arena, "x");
        let y = rvar(&mut arena, "y");
        let eq = arena.eq(x, y).expect("x=y");
        let mut theory = LraTheory::new(&arena, &[eq])
            .with_deferred_final_check()
            .with_diseq_split(true);
        assert!(theory.diseq_split_armed());
        theory.push();
        assert!(
            theory.assert(0, false).is_ok(),
            "a false equality adds nothing"
        );
        assert!(matches!(theory.final_check(), FinalCheckOutcome::Sat));
        assert_eq!(theory.take_new_atoms(), 2, "exactly the two strict halves");
        assert_eq!(
            theory.take_new_atoms(),
            0,
            "drained: a second poll is empty"
        );
        assert_eq!(theory.diseq_split_counts(), (1, 0));
        assert!(
            theory.tracks(1) && theory.tracks(2),
            "the halves are tracked atoms at the next two indices"
        );
        // A second complete check at the SAME assignment (both halves still
        // unassigned) must not register again: one split per equality, ever.
        assert!(matches!(theory.final_check(), FinalCheckOutcome::Sat));
        assert_eq!(theory.take_new_atoms(), 0, "never a second registration");
        assert_eq!(theory.diseq_split_counts(), (1, 0));
    }

    /// The trichotomy: with `x = y` false and BOTH halves false the point is
    /// still on the hyperplane and the check must answer the three-literal
    /// conflict `{¬eq, ¬lt, ¬gt}` — every literal asserted, so the clause the
    /// driver learns is `eq ∨ lt ∨ gt`, a tautology of real arithmetic.
    #[test]
    fn both_halves_false_is_the_trichotomy_conflict_and_a_true_half_is_a_model() {
        let mut arena = TermArena::new();
        let x = rvar(&mut arena, "x");
        let y = rvar(&mut arena, "y");
        let eq = arena.eq(x, y).expect("x=y");
        let mut theory = LraTheory::new(&arena, &[eq])
            .with_deferred_final_check()
            .with_diseq_split(true);
        theory.push();
        assert!(theory.assert(0, false).is_ok());
        assert!(matches!(theory.final_check(), FinalCheckOutcome::Sat));
        assert_eq!(theory.take_new_atoms(), 2);
        let (lt, gt) = (1, 2);
        theory.push();
        assert!(theory.assert(lt, false).is_ok());
        assert!(theory.assert(gt, false).is_ok());
        let FinalCheckOutcome::Conflict(TheoryExplanation::Eager(core)) = theory.final_check()
        else {
            panic!("both halves false on the hyperplane must be a conflict");
        };
        let mut atoms: Vec<(usize, bool)> = core.iter().map(|l| (l.atom, l.value)).collect();
        atoms.sort_unstable();
        assert_eq!(
            atoms,
            vec![(0, false), (lt, false), (gt, false)],
            "the core is exactly the three asserted literals"
        );
        assert_eq!(theory.diseq_split_counts(), (1, 1));
        // Backjump and take the `x < y` branch: the strict bound is live, the
        // point leaves the hyperplane, and the witness replays.
        theory.pop();
        theory.push();
        assert!(theory.assert(lt, true).is_ok());
        assert!(theory.assert(gt, false).is_ok());
        assert!(matches!(theory.final_check(), FinalCheckOutcome::Sat));
        assert_eq!(
            theory.take_new_atoms(),
            0,
            "no new registration on the split branch"
        );
        let model = theory
            .real_model()
            .expect("a feasible strict system has a witness");
        let neq = arena.not(eq).expect("x!=y");
        assert!(
            replays(&arena, &[neq], &model),
            "the witness satisfies x ≠ y"
        );
    }

    /// The two remaining trichotomy edges fire at `assert`, from the
    /// form-bound crossing, before any tableau row is bounded twice: a strict
    /// half asserted true against its equality asserted true is `{eq, half}`,
    /// and both halves true is `{lt, gt}`.
    #[test]
    fn a_strict_half_against_its_equality_conflicts_at_assert() {
        let mut arena = TermArena::new();
        let x = rvar(&mut arena, "x");
        let y = rvar(&mut arena, "y");
        let eq = arena.eq(x, y).expect("x=y");
        let mut theory = LraTheory::new(&arena, &[eq])
            .with_deferred_final_check()
            .with_diseq_split(true);
        theory.push();
        assert!(theory.assert(0, false).is_ok());
        assert!(matches!(theory.final_check(), FinalCheckOutcome::Sat));
        assert_eq!(theory.take_new_atoms(), 2);
        let (lt, gt) = (1, 2);
        theory.pop();
        // eq true, then lt true: the pair is the core.
        theory.push();
        assert!(theory.assert(0, true).is_ok());
        let core = theory.assert(lt, true).expect_err("x = y and x < y cross");
        let mut atoms: Vec<usize> = core.iter().map(|l| l.atom).collect();
        atoms.sort_unstable();
        assert_eq!(atoms, vec![0, lt]);
        theory.pop();
        // The other order: lt true, then eq true.
        theory.push();
        assert!(theory.assert(lt, true).is_ok());
        let core = theory.assert(0, true).expect_err("x < y and x = y cross");
        let mut atoms: Vec<usize> = core.iter().map(|l| l.atom).collect();
        atoms.sort_unstable();
        assert_eq!(atoms, vec![0, lt]);
        theory.pop();
        // Both halves: `x < y` and `x > y`.
        theory.push();
        assert!(theory.assert(0, false).is_ok());
        assert!(theory.assert(lt, true).is_ok());
        let core = theory.assert(gt, true).expect_err("x < y and x > y cross");
        let mut atoms: Vec<usize> = core.iter().map(|l| l.atom).collect();
        atoms.sort_unstable();
        assert_eq!(atoms, vec![lt, gt]);
        theory.pop();
        // And the SATISFIABLE neighbour of each: eq true with both halves
        // false imposes the same two bounds twice and is feasible.
        theory.push();
        assert!(theory.assert(0, true).is_ok());
        assert!(theory.assert(lt, false).is_ok());
        assert!(theory.assert(gt, false).is_ok());
        assert!(matches!(theory.final_check(), FinalCheckOutcome::Sat));
        assert!(theory.real_model().is_some());
    }

    /// The lever OFF is the route as it was: a violated disequality registers
    /// nothing, and the complete check answers `Sat` over the hyperplane point
    /// (which the route's replay gate then turns into `unknown`).
    #[test]
    fn with_the_split_off_a_violated_disequality_registers_nothing() {
        let mut arena = TermArena::new();
        let x = rvar(&mut arena, "x");
        let y = rvar(&mut arena, "y");
        let eq = arena.eq(x, y).expect("x=y");
        let mut theory = LraTheory::new(&arena, &[eq]).with_deferred_final_check();
        assert!(!theory.diseq_split_armed());
        theory.push();
        assert!(theory.assert(0, false).is_ok());
        assert!(matches!(theory.final_check(), FinalCheckOutcome::Sat));
        assert_eq!(theory.take_new_atoms(), 0, "OFF registers nothing");
        assert_eq!(theory.diseq_split_counts(), (0, 0));
        let model = theory.real_model().expect("the origin is feasible");
        let neq = arena.not(eq).expect("x!=y");
        assert!(
            !replays(&arena, &[neq], &model),
            "and the origin does NOT satisfy x ≠ y: this is the wall the lever removes"
        );
    }

    /// A disequality the point already satisfies costs nothing: `x ≠ y` with
    /// `x ≥ 1` moves the point off the hyperplane before the split is asked,
    /// so nothing is registered. Relevancy by the point, as cvc5 does it.
    #[test]
    fn a_disequality_the_point_satisfies_is_not_split() {
        let mut arena = TermArena::new();
        let x = rvar(&mut arena, "x");
        let y = rvar(&mut arena, "y");
        let one = rconst(&mut arena, 1);
        let eq = arena.eq(x, y).expect("x=y");
        let ge = arena.real_ge(x, one).expect("x>=1");
        let mut theory = LraTheory::new(&arena, &[eq, ge])
            .with_deferred_final_check()
            .with_diseq_split(true);
        theory.push();
        assert!(theory.assert(1, true).is_ok());
        assert!(theory.assert(0, false).is_ok());
        assert!(matches!(theory.final_check(), FinalCheckOutcome::Sat));
        assert_eq!(
            theory.take_new_atoms(),
            0,
            "the point is off the hyperplane"
        );
        assert_eq!(theory.diseq_split_counts(), (0, 0));
        let model = theory.real_model().expect("feasible");
        let neq = arena.not(eq).expect("x!=y");
        assert!(replays(&arena, &[neq, ge], &model));
    }

    /// Arming the split without the deferred mode is refused, not silently
    /// accepted: the eager mode has no `final_check` to split in and would
    /// reach `sync` with one row bounded twice.
    #[test]
    #[should_panic(expected = "needs the deferred final check")]
    fn the_split_refuses_the_eager_mode() {
        let mut arena = TermArena::new();
        let x = rvar(&mut arena, "x");
        let y = rvar(&mut arena, "y");
        let eq = arena.eq(x, y).expect("x=y");
        let _ = LraTheory::new(&arena, &[eq]).with_diseq_split(true);
    }

    // ------------------------------------------------------------------
    // ADR-2146: the online nonzero admission, at the theory level.
    // ------------------------------------------------------------------

    /// A system whose DENSE cell count exceeds `MAX_TABLEAU_CELLS` while its
    /// nonzero count is tiny: `k` atoms `xᵢ ≥ 0`, one variable each, so the
    /// tableau is `k` rows over `k + k` columns — `2k²` cells against `k`
    /// nonzeros. At `k = 1_500` that is 4,500,000 cells (over the 4,000,000
    /// cap) and 1,500 nonzeros.
    fn wide_shallow_atoms(arena: &mut TermArena, k: usize) -> (Vec<TermId>, Vec<TermId>) {
        let zero = rconst(arena, 0);
        let vars: Vec<TermId> = (0..k).map(|i| rvar(arena, &format!("w{i}"))).collect();
        let atoms = vars
            .iter()
            .map(|&x| arena.real_ge(x, zero).expect("x>=0"))
            .collect();
        (atoms, vars)
    }

    /// The dense admission refuses the wide-shallow system and the nonzero
    /// admission builds it — the mechanism, read from `uses_simplex`, not
    /// inferred from the source. The arithmetic of the two currencies is
    /// asserted from the constants so a moved cap fails HERE.
    #[test]
    fn the_nonzero_admission_builds_the_tableau_the_dense_cap_refuses() {
        const K: usize = 1_500;
        const _: () = assert!(2 * K * K > simplex::MAX_TABLEAU_CELLS);
        const _: () = assert!(K <= simplex::MAX_ONLINE_TABLEAU_NONZEROS);
        const _: () = assert!(K <= simplex::MAX_ONLINE_TABLEAU_ROWS);
        let mut arena = TermArena::new();
        let (atoms, _vars) = wide_shallow_atoms(&mut arena, K);
        let budget = 4096 * 1024 * 1024;
        let dense = LraTheory::try_new_with_budget_and_levers(
            &arena,
            &atoms,
            None,
            budget,
            LraOnlineLevers::off(),
        )
        .expect("built");
        assert!(
            !dense.uses_simplex(),
            "the dense-cell admission must refuse 2k² > MAX_TABLEAU_CELLS, or this \
             fixture straddles nothing"
        );
        let sparse = LraTheory::try_new_with_budget_and_levers(
            &arena,
            &atoms,
            None,
            budget,
            LraOnlineLevers {
                admit_nonzeros: true,
                diseq_split: false,
            },
        )
        .expect("built");
        assert!(
            sparse.uses_simplex(),
            "the nonzero admission must build the same system: k nonzeros is under the cap"
        );
    }

    /// Both admissions decide the same thing on the same wide-shallow system,
    /// on BOTH sides: the feasible one has a witness that replays, and the
    /// infeasible one (`x₀ ≥ 0` against `x₀ < 0`) is refuted with a core
    /// naming both atoms. The dense arm decides by Fourier–Motzkin and the
    /// sparse arm by the tableau; a wrong tableau would disagree here.
    #[test]
    fn the_two_admissions_agree_on_a_satisfiable_and_an_infeasible_system() {
        const K: usize = 1_500;
        // The DENSE arm decides by the Fourier–Motzkin fallback, whose every
        // step polls the process-global memory watchdog; a concurrent test
        // that trips it for its own purposes (`trip_watchdog_for_test`, or a
        // real 1 GiB budget under a 4-thread sweep whose resident set is
        // mostly other tests) would make this arm decline for a reason that
        // has nothing to do with the admission. Serialized the way every
        // watchdog-touching test in `lra.rs` is.
        let _lock = crate::memory_budget::WATCHDOG_LOCK
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        // ...and against the SCRIPTED resident-set probes (`sat_bv_backend`'s
        // memory tests install a real 1 GiB watchdog over scripted readings
        // that trip it), which serialize on the other lock. No test takes
        // both, so this order cannot deadlock.
        let _probe = crate::memory_budget::PROBE_LOCK
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let mut arena = TermArena::new();
        let (mut atoms, vars) = wide_shallow_atoms(&mut arena, K);
        let w0 = vars[0];
        let zero = rconst(&mut arena, 0);
        let neg = arena.real_lt(w0, zero).expect("w0<0");
        atoms.push(neg);
        let neg_index = atoms.len() - 1;
        let budget = 4096 * 1024 * 1024;
        for admit_nonzeros in [false, true] {
            let mut theory = LraTheory::try_new_with_budget_and_levers(
                &arena,
                &atoms,
                None,
                budget,
                LraOnlineLevers {
                    admit_nonzeros,
                    diseq_split: false,
                },
            )
            .expect("built")
            .with_deferred_final_check();
            assert_eq!(theory.uses_simplex(), admit_nonzeros, "mechanism per arm");
            theory.push();
            for index in 0..K {
                assert!(theory.assert(index, true).is_ok());
            }
            assert!(matches!(theory.final_check(), FinalCheckOutcome::Sat));
            let model = theory.real_model().expect("feasible");
            assert!(
                replays(&arena, &atoms[..K], &model),
                "arm admit_nonzeros={admit_nonzeros}: the witness must satisfy every atom"
            );
            theory.push();
            let outcome = match theory.assert(neg_index, true) {
                Err(core) => core,
                Ok(()) => match theory.final_check() {
                    FinalCheckOutcome::Conflict(TheoryExplanation::Eager(core)) => core,
                    other => panic!("w0 ≥ 0 and w0 < 0 must be refuted, got {other:?}"),
                },
            };
            assert!(
                outcome.iter().any(|l| l.atom == neg_index) && outcome.iter().any(|l| l.atom == 0),
                "arm admit_nonzeros={admit_nonzeros}: the core names both crossing atoms: {outcome:?}"
            );
        }
    }

    /// The nonzero ceiling is a refusal in its own right: ONE row under the row
    /// cap carrying one nonzero more than `MAX_ONLINE_TABLEAU_NONZEROS` builds
    /// no tableau, and one nonzero fewer does.
    #[test]
    fn the_online_admission_refuses_on_nonzeros_alone() {
        let over = simplex::MAX_ONLINE_TABLEAU_NONZEROS + 1;
        let row: Vec<(usize, Rational)> = (0..over).map(|j| (j, Rational::integer(1))).collect();
        assert!(
            simplex::Incremental::with_online_admission(over, vec![row]).is_none(),
            "one nonzero over the ceiling is refused"
        );
        let at = simplex::MAX_ONLINE_TABLEAU_NONZEROS;
        let row: Vec<(usize, Rational)> = (0..at).map(|j| (j, Rational::integer(1))).collect();
        assert!(
            simplex::Incremental::with_online_admission(at, vec![row]).is_some(),
            "at the ceiling it is admitted"
        );
    }

    /// The row ceiling is a refusal in its own right: a system under the
    /// nonzero cap but over `MAX_ONLINE_TABLEAU_ROWS` builds no tableau.
    #[test]
    fn the_online_admission_refuses_on_rows_alone() {
        let m = simplex::MAX_ONLINE_TABLEAU_ROWS + 1;
        let rows: Vec<Vec<(usize, Rational)>> = (0..m)
            .map(|_| vec![(0usize, Rational::integer(1))])
            .collect();
        assert!(
            rows.iter().map(Vec::len).sum::<usize>() <= simplex::MAX_ONLINE_TABLEAU_NONZEROS,
            "the fixture must be under the nonzero cap so the ROW cap is what refuses"
        );
        assert!(
            simplex::Incremental::with_online_admission(1, rows).is_none(),
            "one row over the ceiling is refused"
        );
        let rows: Vec<Vec<(usize, Rational)>> = (0..m - 1)
            .map(|_| vec![(0usize, Rational::integer(1))])
            .collect();
        assert!(
            simplex::Incremental::with_online_admission(1, rows).is_some(),
            "at the ceiling it is admitted"
        );
    }
}

#[cfg(test)]
mod step_budget_termination_tests {
    //! Termination re-verify for the shared arith online CDCL(T) driver
    //! ([`Dpll`]) under **no wall-clock deadline** — the belt that closes the
    //! `deadline == None` livelock hole (ADR-0060, mirroring `crate::cdclt`'s
    //! `DEFAULT_STEP_BUDGET` gate from ADR-0055). The driver already polls the
    //! deadline at the loop head + every propagation fixpoint, so a *deadline-set*
    //! run cannot spin; these tests pin that even a *deadline-free* run degrades to
    //! a graceful decline (`None` ⇒ `Unknown` upstream) rather than hanging, and
    //! that the belt is strictly additive (never changes a verdict it does not trip).

    use super::{Dpll, Lit};
    use crate::theory_interface::{TheoryLit, TheoryProp, TheorySolver};

    /// A trivial theory that accepts every atom: no conflicts, no propagations. Lets
    /// the driver run as a pure Boolean CDCL search so the belt is tested against a
    /// verdict-unambiguous instance (the Boolean skeleton alone decides).
    struct AcceptAll;

    impl TheorySolver for AcceptAll {
        fn assert(&mut self, _atom: usize, _value: bool) -> Result<(), Vec<TheoryLit>> {
            Ok(())
        }
        fn push(&mut self) {}
        fn pop(&mut self) {}
        fn propagate(&self) -> Vec<TheoryProp> {
            Vec::new()
        }
    }

    /// A **sound, complete-on-total** forbidding theory whose *core reporting* is
    /// non-monotone in shape: `atom 0 = true` is genuinely forbidden, so it always
    /// reports a conflict when `atom 0` is asserted true (completeness — no wrong
    /// `sat` can slip through), but it alternates between the minimal core `{0=true}`
    /// and a padded superset that also carries `atom 0 = true` twice-safe siblings —
    /// mirroring how the real combination theories return variable-shaped cores per
    /// assert. Every reported core is a genuine `¬(atom0)` lemma, so the driver's
    /// 1-UIP resolution is stressed on a hostile schedule while the verdict stays
    /// well-defined (`atom 0` must be false).
    struct ForbidZeroVaryingCore {
        toggle: bool,
    }

    impl ForbidZeroVaryingCore {
        fn new() -> Self {
            Self { toggle: false }
        }
    }

    impl TheorySolver for ForbidZeroVaryingCore {
        fn assert(&mut self, atom: usize, value: bool) -> Result<(), Vec<TheoryLit>> {
            if atom == 0 && value {
                self.toggle = !self.toggle;
                // Always a genuine `¬{0=true}` lemma (soundness + completeness on any
                // assignment that sets `atom 0` true); the padded variant repeats the
                // same forbidden literal, a sound (if redundant) superset core.
                return Err(if self.toggle {
                    vec![TheoryLit {
                        atom: 0,
                        value: true,
                    }]
                } else {
                    vec![
                        TheoryLit {
                            atom: 0,
                            value: true,
                        },
                        TheoryLit {
                            atom: 0,
                            value: true,
                        },
                    ]
                });
            }
            Ok(())
        }
        fn push(&mut self) {}
        fn pop(&mut self) {}
        fn propagate(&self) -> Vec<TheoryProp> {
            Vec::new()
        }
    }

    /// Builds the pigeonhole CNF PHP(pigeons, holes) as a `Vec<Vec<Lit>>` over
    /// variables `v(i, h) = i * holes + h`. UNSAT exactly when `pigeons > holes`; a
    /// hard-enough search that a small step budget cannot exhaust it.
    fn php(pigeons: usize, holes: usize) -> (usize, Vec<Vec<Lit>>) {
        let var = |i: usize, h: usize| i * holes + h;
        let mut clauses: Vec<Vec<Lit>> = Vec::new();
        // Each pigeon sits in at least one hole.
        for i in 0..pigeons {
            clauses.push(
                (0..holes)
                    .map(|h| Lit {
                        var: var(i, h),
                        positive: true,
                    })
                    .collect(),
            );
        }
        // No two pigeons share a hole.
        for h in 0..holes {
            for i in 0..pigeons {
                for j in (i + 1)..pigeons {
                    clauses.push(vec![
                        Lit {
                            var: var(i, h),
                            positive: false,
                        },
                        Lit {
                            var: var(j, h),
                            positive: false,
                        },
                    ]);
                }
            }
        }
        (pigeons * holes, clauses)
    }

    #[test]
    fn full_budget_decides_php_unsat_no_deadline() {
        // With the default (enormous) step budget and NO deadline, the driver decides
        // the hard PHP(5,4) instance UNSAT — the additivity anchor: the belt never
        // trips on a real query, so the verdict is the true one.
        let (nvars, clauses) = php(5, 4);
        let mut solver = Dpll::new(nvars, 0, clauses);
        let verdict = solver.solve_with_deadline(&mut AcceptAll, None);
        assert_eq!(verdict, Some(true), "PHP(5,4) is UNSAT");
        assert!(
            !solver.step_budget_hit(),
            "the default budget must not trip on a normal query"
        );
    }

    #[test]
    fn tiny_budget_declines_within_budget_no_deadline() {
        // The livelock belt: with a tiny step budget and NO deadline, the search on a
        // hard instance degrades to a graceful decline (`None`) via the budget — never
        // a hang, never a (wrong) verdict. This is the regression that pins the poll.
        let (nvars, clauses) = php(5, 4);
        let mut solver = Dpll::new(nvars, 0, clauses).with_step_budget(5);
        let verdict = solver.solve_with_deadline(&mut AcceptAll, None);
        assert_eq!(
            verdict, None,
            "the step budget must force a graceful decline"
        );
        assert!(
            solver.step_budget_hit(),
            "the decline must be attributed to the step budget, not a deadline"
        );
    }

    #[test]
    fn varying_core_theory_terminates_no_deadline() {
        // A sound theory with hostile, varying-shape conflict cores that forbids
        // `atom 0 = true`: the driver must TERMINATE (return a verdict) with the
        // default budget and NO deadline — no livelock. The clause set
        // `(0 ∨ 1) ∧ (0 ∨ 2)` with the theory's `¬0` fact is satisfiable
        // (`0=false, 1=true, 2=true`), so the sound outcome is SAT (`Some(false)`).
        let clauses = vec![
            vec![
                Lit {
                    var: 0,
                    positive: true,
                },
                Lit {
                    var: 1,
                    positive: true,
                },
            ],
            vec![
                Lit {
                    var: 0,
                    positive: true,
                },
                Lit {
                    var: 2,
                    positive: true,
                },
            ],
        ];
        let mut solver = Dpll::new(3, 3, clauses);
        let verdict = solver.solve_with_deadline(&mut ForbidZeroVaryingCore::new(), None);
        assert_eq!(
            verdict,
            Some(false),
            "the varying-core theory run must terminate with the sound SAT verdict"
        );
        assert!(
            !solver.step_budget_hit(),
            "a well-behaved (if hostile) run must finish well inside the budget"
        );
    }
}
