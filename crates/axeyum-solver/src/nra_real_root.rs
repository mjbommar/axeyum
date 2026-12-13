//! Sound, bounded NRA capability: decide a **conjunction** of single-variable
//! nonlinear-real **polynomial constraints** over one shared `Real` variable `x`
//! *exactly*, with **irrational witnesses** (ADR-0038, slice 1).
//!
//! This pass sits *in front of* the linear-abstraction NRA path
//! ([`crate::nra`]). Where that path abstracts a product `x·x` to a fresh
//! variable — losing the algebraic fact and reporting `Unknown` for `x·x = 2` —
//! this decider isolates the *real roots* of the collected polynomial(s) exactly
//! and returns a witness, which may be an exact rational ([`Value::Real`]) or a
//! real **algebraic number** ([`Value::RealAlgebraic`], e.g. `√2`).
//!
//! # Scope (deliberately narrow — correctness over reach)
//!
//! Fires *only* when the **whole** query is a conjunction `C₁ ∧ … ∧ Cₘ` (a list
//! of assertions and/or top-level `and` terms, flattened) where **every** `Cᵢ`
//! normalizes to a comparison `pᵢ(x) ⋈ᵢ 0` between a single-variable *real*
//! polynomial `pᵢ` and `0`, where each `pᵢ` collects over `{+, −, ·, neg,
//! RealConst, symbol}` with the **same** `x` the only variable across all
//! constraints. Rational coefficients are cleared to integers (multiplying
//! through by the common denominator preserves every `⋈`-relation since the
//! multiplier is positive). Everything else declines (`None`), leaving the query
//! to [`crate::nra`]:
//!
//! - more than one *distinct* variable (across all constraints), a non-`Real`
//!   sort, a non-polynomial operator (`div`, `RealToInt`, …),
//! - any non-conjunctive top-level structure (an `or`, an `=>`, …),
//! - a coefficient/degree past the [`MAX_ABS_COEFF`]/[`MAX_DEGREE`] guards, or
//!   any `i128`/`Rational` overflow during collection, denominator clearing,
//!   root isolation, or algebraic-vs-algebraic ordering.
//!
//! # The conjunction (sign-cell decomposition)
//!
//! The real roots of all `pᵢ` partition ℝ into finitely many cells on which
//! every `sign(pᵢ)` is constant. A conjunction holds on a whole cell or nowhere
//! on it, so it suffices to test a finite **candidate set**: every isolated root
//! of every `pᵢ` (the cell boundaries — where some `pᵢ = 0`) *and* one rational
//! sample strictly inside each open cell (below the least root, between adjacent
//! roots, above the greatest). A candidate α satisfies the conjunction iff for
//! **every** `i`, `sign(pᵢ(α)) ⋈ᵢ 0`. The first satisfying candidate (in
//! deterministic sorted order, preferring a rational sample so the witness stays
//! rational) → **Sat**, replay-checked against every original assertion. No
//! candidate → **Unsat** (exhaustive: roots + one-sample-per-cell cover every
//! sign pattern of the single variable). Any inability to *order* the candidates
//! exactly (an algebraic-vs-algebraic comparison that does not resolve within the
//! refinement bound, or an overflow) → **decline**, never a guessed `Unsat`.
//!
//! # Decisions
//!
//! - **`=`:** isolate the real roots of `p`. Each root is either an exact
//!   rational (→ [`Value::Real`]) or irrational (→ a [`Value::RealAlgebraic`]
//!   defined by `p` and its isolating interval). No real root ⇒ **Unsat**
//!   (exact). The witness is **replay-checked**: an algebraic witness `α` must
//!   satisfy `sign_at(p, α) = 0`; a rational witness is replayed through the
//!   ground evaluator on the original assertion.
//! - **`<, ≤, >, ≥`:** the real roots of `p` partition ℝ into sign-constant open
//!   intervals; pick a **rational** sample inside a matching-sign interval (the
//!   witness stays rational). Unsat iff no interval matches (`x·x < 0` ⇒ Unsat).
//! - **`≠`:** Sat unless `p ≡ 0`; exhibit a rational non-root.
//!
//! A wrong `sat`/`unsat` is catastrophic; declining is always sound. **No
//! floating point**: every sign test is exact over `i128`/[`Rational`].

use core::cmp::Ordering;

use crate::MonotonicInstant as Instant;
use std::collections::{BTreeMap, BTreeSet, HashMap};

use axeyum_ir::{
    Assignment, Op, Rational, RealAlgebraic, Sign, Sort, SymbolId, TermArena, TermId, TermNode,
    Value, eval,
};

use crate::backend::{CheckResult, SolverError, UnknownKind, UnknownReason};
use crate::model::Model;

/// Whether the shared wall-clock `deadline` (if any) has passed.
///
/// The sign-cell / decomposition decision below is otherwise a single un-clocked
/// computation — on a large lazy-SMT cube (100+ polynomial atoms) its root
/// isolation and cell enumeration can run many seconds past a configured budget
/// with no interception point. Polling this at the head of each expensive loop
/// lets the decision bail near the budget with a timely `Unknown` instead of
/// overrunning it. A poll that fires only turns a would-be-slow decision into
/// `Unknown`; it never changes a `sat`/`unsat` verdict, so it is soundness-neutral
/// (and, because a poll only fires when the clock is actually exhausted, it is
/// behavior-identical for any caller with a generous / absent timeout).
fn deadline_reached(deadline: Option<Instant>) -> bool {
    deadline.is_some_and(|d| Instant::now() >= d)
}

thread_local! {
    /// The active wall-clock deadline for root isolation, set for the dynamic
    /// extent of [`decide_real_poly_constraint`]. The Sturm root isolation
    /// (`isolate_roots` → `isolate_roots_sturm` → `sturm_isolate_rec`) is reached
    /// from ~20 call sites, so rather than thread `Option<Instant>` through all of
    /// them we scope it here and poll it at the isolation entry points. A fired
    /// poll only turns a would-be-slow isolation into a `None` (⇒ the caller
    /// declines to the sound grid fallback / `unknown`), never a changed verdict —
    /// so it is soundness-neutral and behavior-identical for a generous/absent
    /// deadline (task #85; the un-clocked isolation overran a per-branch budget,
    /// which in turn blocked the disjunction case-split #87).
    static ISOLATE_DEADLINE: std::cell::Cell<Option<Instant>> = const { std::cell::Cell::new(None) };
}

/// Sets [`ISOLATE_DEADLINE`] for its lifetime, restoring the previous value on
/// drop (so nested calls / recursion compose correctly).
struct IsolateDeadlineGuard(Option<Instant>);

impl IsolateDeadlineGuard {
    fn set(deadline: Option<Instant>) -> Self {
        IsolateDeadlineGuard(ISOLATE_DEADLINE.with(|c| c.replace(deadline)))
    }
}

impl Drop for IsolateDeadlineGuard {
    fn drop(&mut self) {
        ISOLATE_DEADLINE.with(|c| c.set(self.0));
    }
}

/// `true` if the thread-local root-isolation deadline has passed.
fn isolate_deadline_reached() -> bool {
    deadline_reached(ISOLATE_DEADLINE.with(std::cell::Cell::get))
}

/// The `Unknown` returned when a decision loop bails at [`deadline_reached`].
fn cad_timeout_unknown() -> CheckResult {
    CheckResult::Unknown(UnknownReason {
        kind: UnknownKind::Timeout,
        detail: "nra sign-cell decomposition: wall-clock timeout reached".to_owned(),
    })
}

/// Coefficient magnitude guard (mirrors `nia_square::MAX_ABS_COEFF`): above this
/// the pass declines to keep the exact-rational arithmetic and root isolation
/// inside `i128`.
pub(crate) const MAX_ABS_COEFF: i128 = 1i128 << 40;

/// Maximum polynomial degree the pass collects / decides; beyond it we decline.
const MAX_DEGREE: usize = 64;

/// The six real comparison shapes, oriented as `p(x) ⋈ 0`.
#[derive(Clone, Copy)]
enum Cmp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

/// Merge of the (sole, possibly absent) variable of two operands; a conflict (two
/// distinct variables) forces the collector to decline.
enum MergeVar {
    Ok(Option<SymbolId>),
    Conflict,
}

/// A single-variable polynomial with **rational** coefficients (LSB-first),
/// accumulated during collection so that `RealConst` denominators are tracked
/// exactly. Converted to an integer polynomial (denominators cleared) before
/// root isolation.
#[derive(Clone)]
struct RatPoly {
    var: Option<SymbolId>,
    coeffs: Vec<Rational>,
}

impl RatPoly {
    fn constant(r: Rational) -> Self {
        RatPoly {
            var: None,
            coeffs: vec![r],
        }
    }

    fn var_of(s: SymbolId) -> Self {
        RatPoly {
            var: Some(s),
            coeffs: vec![Rational::zero(), Rational::integer(1)],
        }
    }

    fn coeff(&self, i: usize) -> Rational {
        self.coeffs.get(i).copied().unwrap_or_else(Rational::zero)
    }

    /// Highest index with a nonzero coefficient (0 for a constant / zero poly).
    fn degree(&self) -> usize {
        let mut n = self.coeffs.len();
        while n > 1 && self.coeff(n - 1).is_zero() {
            n -= 1;
        }
        n.saturating_sub(1)
    }

    fn merge_var(a: Option<SymbolId>, b: Option<SymbolId>) -> MergeVar {
        match (a, b) {
            (None, v) | (v, None) => MergeVar::Ok(v),
            (Some(x), Some(y)) if x == y => MergeVar::Ok(Some(x)),
            _ => MergeVar::Conflict,
        }
    }

    fn neg(self) -> Option<Self> {
        let mut coeffs = Vec::with_capacity(self.coeffs.len());
        for c in &self.coeffs {
            coeffs.push(c.checked_neg()?);
        }
        Some(RatPoly {
            var: self.var,
            coeffs,
        })
    }

    fn add(self, other: &Self) -> Option<Self> {
        let MergeVar::Ok(var) = RatPoly::merge_var(self.var, other.var) else {
            return None;
        };
        let len = self.coeffs.len().max(other.coeffs.len());
        let mut coeffs = Vec::with_capacity(len);
        for i in 0..len {
            coeffs.push(self.coeff(i).checked_add(other.coeff(i))?);
        }
        Some(RatPoly { var, coeffs })
    }

    fn sub(self, other: Self) -> Option<Self> {
        self.add(&other.neg()?)
    }

    fn mul(self, other: &Self) -> Option<Self> {
        let MergeVar::Ok(var) = RatPoly::merge_var(self.var, other.var) else {
            return None;
        };
        let prod_len = self.coeffs.len() + other.coeffs.len() - 1;
        if prod_len > MAX_DEGREE + 1 {
            return None;
        }
        let mut coeffs = vec![Rational::zero(); prod_len];
        for (i, &a) in self.coeffs.iter().enumerate() {
            if a.is_zero() {
                continue;
            }
            for (j, &b) in other.coeffs.iter().enumerate() {
                if b.is_zero() {
                    continue;
                }
                let term = a.checked_mul(b)?;
                coeffs[i + j] = coeffs[i + j].checked_add(term)?;
            }
        }
        Some(RatPoly { var, coeffs })
    }

    /// Clear denominators: multiply through by the LCM of all denominators to
    /// obtain an integer polynomial (LSB-first), declining on overflow. The
    /// multiplier is positive, so it preserves every comparison `p ⋈ 0`.
    fn to_integer_poly(&self) -> Option<Vec<i128>> {
        self.to_integer_poly_bounded(MAX_ABS_COEFF)
    }

    /// As [`RatPoly::to_integer_poly`] but with the coefficient-magnitude guard
    /// left at the natural `i128` overflow bound (`max_abs_coeff = i128::MAX`).
    /// Used by the **equality-anchored** bignum-aware fallback
    /// ([`decide_anchored`]), which never isolates the roots of a big-coefficient
    /// atom (only *evaluates* its sign at an already-isolated anchor root, exactly
    /// and in bignum via [`RealAlgebraic::sign_at`]), so the tight rational
    /// coefficients of e.g. `approx-sqrt` no longer force a decline. Still returns
    /// `None` on a genuine `i128` overflow (denominators that do not fit — the
    /// caller declines soundly).
    fn to_integer_poly_unguarded(&self) -> Option<Vec<i128>> {
        // Clear denominators with a **bignum intermediate** so a large-denominator
        // coefficient (e.g. the 28-digit `approx-sqrt-unsat` rational) does not
        // overflow the i128 `numerator × lcm` product even when the *result*
        // coefficients fit i128. Only the result must fit i128 (root isolation is
        // never run on these polynomials — only exact bignum sign evaluation).
        axeyum_ir::poly::rat_to_int_poly_wide(&self.coeffs, i128::MAX)
    }

    /// Shared clearing routine: multiply through by the LCM of all denominators to
    /// obtain an integer polynomial (LSB-first), declining (`None`) on `i128`
    /// overflow or a coefficient reaching `max_abs_coeff`. The multiplier is
    /// positive, so it preserves every comparison `p ⋈ 0`.
    fn to_integer_poly_bounded(&self, max_abs_coeff: i128) -> Option<Vec<i128>> {
        // LCM of the denominators.
        let mut lcm = 1i128;
        for c in &self.coeffs {
            let d = c.denominator();
            lcm = lcm_i128(lcm, d)?;
        }
        let mut out = Vec::with_capacity(self.coeffs.len());
        for c in &self.coeffs {
            // c * lcm is an integer: (num * lcm) / den, exact since den | lcm.
            let scaled = c.numerator().checked_mul(lcm)?;
            if scaled % c.denominator() != 0 {
                return None; // should not happen (den | lcm), but stay safe
            }
            let v = scaled / c.denominator();
            if v.checked_abs()? >= max_abs_coeff {
                return None;
            }
            out.push(v);
        }
        // Trim trailing zeros so the leading coefficient is genuine.
        while out.len() > 1 && *out.last().unwrap() == 0 {
            out.pop();
        }
        Some(out)
    }
}

/// Decide a conjunction of single-variable real polynomial constraints (over one
/// shared variable) exactly, returning an irrational witness when the satisfying
/// value is algebraic.
///
/// The whole query is a conjunction: each assertion is one comparison
/// `pᵢ(x) ⋈ᵢ 0` or a top-level `and` of such comparisons (flattened). A single
/// constraint takes the original fast path; two or more share one variable and
/// are decided by sign-cell decomposition.
///
/// Returns `Some(Sat(model))` / `Some(Unsat)` for the exact pattern (every `Sat`
/// model replay-checked against **all** assertions), and `None` to decline (left
/// to [`crate::nra`]).
///
/// # Errors
///
/// Returns [`SolverError`] to match the `?`-chained dispatch contract; the
/// decision itself does not currently fail (the `Result` is part of the stable
/// call signature).
#[allow(
    clippy::unnecessary_wraps,
    reason = "signature matches the ?-chained auto.rs dispatch contract"
)]
pub fn decide_real_poly_constraint(
    arena: &TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
) -> Result<Option<CheckResult>, SolverError> {
    if assertions.is_empty() {
        return Ok(None);
    }
    // ADR-2110: one decision, one attribution slot. Cleared here rather than in
    // the decomposition so a caller that never reaches the decomposition reads
    // `not-attempted` and not the previous query's cause.
    reset_cad_decline();
    // Scope the wall-clock deadline for every root isolation reached below (#85):
    // a single huge-polynomial `isolate_roots` was the un-clocked step that overran
    // a per-branch budget. Restored on drop, so nested/recursive calls compose.
    let _isolate_guard = IsolateDeadlineGuard::set(deadline);
    // Flatten the query into the set of atomic comparisons, declining on any
    // non-conjunctive structure or non-(single-var real poly) atom. Every atom
    // must collect over the SAME variable.
    let mut atoms: Vec<Atom> = Vec::new();
    let mut var: Option<SymbolId> = None;
    let mut single_var_ok = true;
    for &a in assertions {
        if collect_conjuncts(arena, a, &mut var, &mut atoms).is_none() {
            single_var_ok = false;
            break;
        }
    }

    if single_var_ok {
        if atoms.is_empty() {
            return Ok(None);
        }
        let Some(var) = var else {
            // Every atom collected to a constant polynomial (no variable) — that is
            // exact LRA territory, not ours.
            return Ok(None);
        };

        // Single-constraint fast path: preserves the original (well-tested) behavior,
        // including the dedicated `≠` and `≤/≥`-root witnesses.
        if let [atom] = atoms.as_slice() {
            return Ok(decide_single(arena, assertions, var, atom));
        }

        // Conjunction: sign-cell decomposition over the shared variable.
        return Ok(decide_system(arena, assertions, var, &atoms, deadline));
    }

    // The single-variable collector declined. If that decline was because an atom's
    // **tight/large rational coefficient** exceeded the `i128` `MAX_ABS_COEFF` entry
    // guard (not a structural decline), try the **equality-anchored** fallback: the
    // conjunction contains an equality `p_eq(x) = 0`, so every model pins `x` to a
    // root of `p_eq`; isolate only those (small-coefficient) roots and test *all*
    // atoms — including the big-coefficient ones — by exact `sign_at` (which lifts
    // to bignum internally). This decides the algebraic-√2 rows (`approx-sqrt`)
    // without ever isolating a big-coefficient polynomial.
    if let Some(res) = decide_anchored(arena, assertions) {
        return Ok(Some(res));
    }

    // The single-variable collector declined (most often because a *second*
    // distinct variable appears). Try the sound, bounded **multivariate
    // decomposition** path (linear-substitution fixpoint + connected components
    // of single-variable sub-systems). It declines (`None`) on any genuinely
    // coupled / nonlinear-multivariate / non-polynomial / overflow shape, leaving
    // the query to the NRA layer.
    // ADR-2121: the model-constructing single-cell route, gated on the
    // `single-cell` arm of `AXEYUM_NRA_CAD`. It declines on everything outside
    // its declared slice, and its `Unsat` has already passed its own certificate
    // checker (`nra_cell_cert`), so a verdict from here is never weaker than one
    // from the enumerative path below. On the shipped arms this is one bool test.
    if cad_policy().single_cell
        && let Some(res @ (CheckResult::Unsat | CheckResult::Sat(_))) =
            crate::nra_single_cell::decide_single_cell(
                arena,
                assertions,
                deadline,
                cad_policy().emit_unsat,
                cad_policy().algebraic_witness,
            )
    {
        return Ok(Some(res));
    }

    // ADR-2126: the clause loop, offered ONLY where the conjunctive route just
    // refused for the one reason the loop exists to remove. Reading the recorded
    // cause rather than re-deriving the shape is deliberate -- the route's own
    // attribution is the authority on why it declined, and a second opinion here
    // could disagree with it.
    // ADR-2131 widened this from `Sat` to `Sat | Unsat`. The `unsat` arm is not
    // a policy choice here: `decide_clause_loop` returns `Unsat` only when
    // `nra_clause_cert::check_clause_refutation` has ACCEPTED a certificate
    // covering all three of the obligations ADR-2126 named, so a verdict from
    // here carries strictly more evidence than one from the enumerative path
    // below. A refused certificate is a decline, so this arm cannot widen what
    // is answered without also widening what is checked.
    if cad_policy().clause_loop
        && cad_decline() == CadDecline::NonConjunctive
        && let Some(res @ (CheckResult::Sat(_) | CheckResult::Unsat)) =
            crate::nra_clause_loop::decide_clause_loop(
                arena,
                assertions,
                deadline,
                cad_policy().algebraic_witness,
            )
    {
        return Ok(Some(res));
    }

    let decomposed = decompose_multivariate(arena, assertions, deadline);
    match decomposed {
        // A definitive verdict from the decomposition wins; nothing below can
        // improve on it, and re-deriving it would only cost time.
        Some(res @ (CheckResult::Unsat | CheckResult::Sat(_))) => Ok(Some(res)),
        // The decomposition declined (`None`) or could not certify
        // (`Some(Unknown)`). Either way the query is still open, so try the
        // FBBT refutation route: derive constant bounds on the nonlinear
        // component's variables from the LINEAR atoms and re-offer the
        // component to the cheap exact deciders. It can only return `Unsat`
        // (see [`crate::nra_fbbt`]), so it can only turn an open query into a
        // decided one -- it cannot overturn a verdict, because it never sees a
        // query that has one.
        other => Ok(refute_with_derived_bounds(arena, assertions, deadline)
            .map(crate::nra_fbbt::Refutation::into_check_result)
            .or(other)),
    }
}

/// Equality-anchored decision for a single-variable polynomial conjunction whose
/// tight/large rational coefficients exceed the `i128` `MAX_ABS_COEFF` CAD-entry
/// guard (e.g. `approx-sqrt`: `x²=2 ∧ x>0 ∧` three 13-digit-coefficient strict
/// inequalities).
///
/// **Soundness / completeness.** The conjunction contains an equality atom
/// `p_eq(x) = 0`. Any satisfying assignment makes `p_eq(x)` vanish, so the witness
/// set is a *subset of the real roots of `p_eq`*. We isolate **every** real root of
/// `p_eq` (exactly, via [`isolate_roots`] — Sturm/grid, exhaustive or `None` →
/// decline) and test each root against **all** atoms by exact sign evaluation
/// ([`rational_satisfies_all`] for a rational root, [`algebraic_satisfies_all`]'s
/// `sign_at` for an algebraic root — the latter evaluates the big-coefficient
/// polynomials in bignum, exactly). A root that satisfies every atom → **Sat**
/// (replay-checked against the original assertions / re-checked by `sign_at`); no
/// root satisfying every atom → **Unsat** (complete: cell interiors between the
/// roots cannot satisfy the equality). Any unresolved sign / overflow / ordering →
/// `None` (decline), never a guessed verdict.
///
/// This never isolates the roots of a big-coefficient atom, so the `i128`
/// `MAX_ABS_COEFF` guard on root isolation is not exercised for those atoms; only
/// the small-coefficient anchor equality is isolated.
/// Collect the equality-anchor polynomials of a conjunction: every `Cmp::Eq`
/// atom's polynomial, plus every polynomial `p` that appears as a **pinning pair**
/// `p ≤ 0 ∧ p ≥ 0` (the two order atoms the DPLL abstractor emits for `a = b`).
/// Each anchor forces `p(x) = 0`, so a satisfying `x` is a root of it. Comparison
/// is up to sign (`p` and `−p` denote the same zero-set); the returned polynomials
/// are as stored (LSB-first, integer-cleared).
fn anchor_polys(atoms: &[Atom]) -> Vec<Vec<i128>> {
    let mut out: Vec<Vec<i128>> = Vec::new();
    // Explicit equalities.
    for atom in atoms {
        if matches!(atom.cmp, Cmp::Eq) {
            out.push(atom.poly.clone());
        }
    }
    // Pinning pairs `p ≤ 0 ∧ p ≥ 0` (non-strict only — a strict pair `p < 0 ∧ p > 0`
    // is contradictory, not an equality). Match `p` against `p'` up to a positive
    // scaling / sign flip via [`same_zero_set`].
    for (i, ai) in atoms.iter().enumerate() {
        if !matches!(ai.cmp, Cmp::Le) {
            continue;
        }
        for aj in &atoms[i + 1..] {
            if matches!(aj.cmp, Cmp::Ge) && same_zero_set(&ai.poly, &aj.poly) {
                out.push(ai.poly.clone());
            }
        }
    }
    out
}

/// Whether two integer polynomials define the same real zero set as an
/// **equality boundary**, i.e. one is a nonzero scalar multiple of the other.
/// A conservative sufficient test: equal after dividing each by the gcd of its
/// coefficients and normalizing the leading sign. (`p` and `−p`, or `p` and `2p`,
/// all match.) `false` on any degree mismatch or the zero polynomial.
fn same_zero_set(a: &[i128], b: &[i128]) -> bool {
    match (normalize_int_poly(a), normalize_int_poly(b)) {
        (Some(na), Some(nb)) => na == nb,
        _ => false,
    }
}

/// Primitive-part normalization of an integer polynomial (LSB-first): divide by the
/// gcd of the coefficient magnitudes and flip the sign so the leading coefficient is
/// positive. `None` for the zero polynomial (no genuine leading term).
fn normalize_int_poly(p: &[i128]) -> Option<Vec<i128>> {
    // Trim trailing zeros.
    let mut end = p.len();
    while end > 0 && p[end - 1] == 0 {
        end -= 1;
    }
    let p = &p[..end];
    if p.is_empty() {
        return None;
    }
    let mut g: u128 = 0;
    for &c in p {
        g = gcd_i128(g, c.unsigned_abs());
    }
    if g == 0 {
        return None;
    }
    let g = i128::try_from(g).ok()?;
    let sign = if *p.last()? < 0 { -1 } else { 1 };
    let mut out = Vec::with_capacity(p.len());
    for &c in p {
        out.push(c.checked_div(g)?.checked_mul(sign)?);
    }
    Some(out)
}

fn decide_anchored(arena: &TermArena, assertions: &[TermId]) -> Option<CheckResult> {
    // Re-collect the conjunction with the coefficient guard relaxed to the natural
    // i128 bound. A structural decline (`or`/`=>`, a second variable, a
    // non-polynomial atom, a genuine i128 overflow) still returns `None`.
    let mut atoms: Vec<Atom> = Vec::new();
    let mut var: Option<SymbolId> = None;
    for &a in assertions {
        collect_conjuncts_unguarded(arena, a, &mut var, &mut atoms)?;
    }
    let var = var?;
    if atoms.is_empty() {
        return None;
    }

    // Only engage when at least one atom genuinely exceeds the i128 CAD-entry guard
    // — otherwise the ordinary (fully-general) `decide_system` path already applies
    // and we must not shadow it (it also decides pure-inequality conjunctions this
    // anchored path deliberately cannot).
    let exceeds_guard = atoms.iter().any(|a| {
        a.poly
            .iter()
            .any(|&c| c.checked_abs().is_none_or(|v| v >= MAX_ABS_COEFF))
    });
    if !exceeds_guard {
        return None;
    }

    // Pick an equality anchor whose (small-coefficient) polynomial isolates in i128.
    // An equality on `p` is either an explicit `Cmp::Eq` atom (the flat-conjunction
    // shape, e.g. `approx-sqrt`) OR a **pinning pair** `p ≤ 0 ∧ p ≥ 0` on the SAME
    // oriented polynomial — the shape the `check_with_nra_dpll` abstractor produces
    // when it rewrites `a = b` into `(a ≤ b) ∧ (a ≥ b)` (e.g. each cube of
    // `approx-sqrt-unsat`). Both force `p(x) = 0`, so every model pins `x` to a root
    // of `p`. Prefer a small-coefficient anchor so root isolation never trips the
    // i128 arithmetic.
    let anchors = anchor_polys(&atoms);
    let mut anchor_roots: Option<Vec<Root>> = None;
    for poly in &anchors {
        if poly
            .iter()
            .any(|&c| c.checked_abs().is_none_or(|v| v >= MAX_ABS_COEFF))
        {
            continue; // a big-coefficient equality: do not isolate it here.
        }
        if let Some(roots) = isolate_roots(poly) {
            anchor_roots = Some(roots);
            break;
        }
    }
    let roots = anchor_roots?;

    // Test every anchor root against every atom (rational sign eval / exact
    // `sign_at`), then replay a candidate before accepting `Sat`.
    for root in &roots {
        match root {
            Root::Rational(q) => {
                if rational_satisfies_all(&atoms, *q)? {
                    match replay_rational(arena, assertions, var, *q) {
                        Some(true) => {
                            let mut model = Model::new();
                            model.set(var, Value::Real(*q));
                            return Some(CheckResult::Sat(model));
                        }
                        _ => return None,
                    }
                }
            }
            Root::Algebraic(a) => {
                if algebraic_satisfies_all(&atoms, a)? && algebraic_replay_all(&atoms, a) {
                    let mut model = Model::new();
                    model.set(var, Value::RealAlgebraic(a.clone()));
                    return Some(CheckResult::Sat(model));
                }
            }
        }
    }

    // No anchor root satisfies the whole conjunction. The equality restricts the
    // witness set to exactly these roots, so the enumeration is complete ⇒ Unsat.
    // (Every sign test above resolved; an indeterminate one returned `None`.)
    Some(CheckResult::Unsat)
}

/// One atomic comparison `poly(x) ⋈ 0`, with the integer-cleared polynomial.
struct Atom {
    cmp: Cmp,
    poly: Vec<i128>,
}

/// Whether the sign `s` of `pᵢ(α)` satisfies the comparison `pᵢ ⋈ 0`.
fn sign_satisfies(cmp: Cmp, s: Sign) -> bool {
    match cmp {
        Cmp::Eq => s == Sign::Zero,
        Cmp::Ne => s != Sign::Zero,
        Cmp::Lt => s == Sign::Neg,
        Cmp::Le => s == Sign::Neg || s == Sign::Zero,
        Cmp::Gt => s == Sign::Pos,
        Cmp::Ge => s == Sign::Pos || s == Sign::Zero,
    }
}

/// Decide a single constraint `poly ⋈ 0` (the original fast path). `None`
/// declines.
fn decide_single(
    arena: &TermArena,
    assertions: &[TermId],
    var: SymbolId,
    atom: &Atom,
) -> Option<CheckResult> {
    let poly = &atom.poly;
    let verdict = decide(poly, atom.cmp)?;

    match verdict {
        Verdict::Unsat => Some(CheckResult::Unsat),
        Verdict::SatRational(q) => {
            // Replay the rational witness through the ground evaluator on ALL
            // original assertions; accept only if every one definitely holds (a
            // `None`/overflow or a definite `false` ⇒ decline, never a wrong Sat).
            if replay_rational(arena, assertions, var, q) != Some(true) {
                return None;
            }
            let mut model = Model::new();
            model.set(var, Value::Real(q));
            Some(CheckResult::Sat(model))
        }
        Verdict::SatAlgebraic(alpha) => {
            // Replay-check the algebraic witness: it must be a genuine root of the
            // collected polynomial, i.e. sign_at(p, α) = 0. (We do NOT ask the
            // evaluator to multiply algebraic numbers; the decider holds `poly`.)
            if alpha.sign_at(poly) != Some(Sign::Zero) {
                return None;
            }
            // For an equality `p = 0` the root replays by construction. For an
            // inequality we never return an algebraic witness (samples are
            // rational), so this branch is equality-only.
            let mut model = Model::new();
            model.set(var, Value::RealAlgebraic(alpha));
            Some(CheckResult::Sat(model))
        }
    }
}

/// Decide a conjunction `⋀ᵢ pᵢ(x) ⋈ᵢ 0` by sign-cell decomposition.
///
/// Candidate critical points = every isolated real root of every `pᵢ` (cell
/// boundaries) ∪ one rational sample strictly inside each open cell. A candidate
/// satisfies the conjunction iff every `pᵢ`'s sign at it satisfies `⋈ᵢ`. The
/// first satisfying candidate (deterministic order, rationals preferred) →
/// **Sat** (replay-checked against all assertions); none → **Unsat**; any
/// ordering ambiguity / overflow → decline.
fn decide_system(
    arena: &TermArena,
    assertions: &[TermId],
    var: SymbolId,
    atoms: &[Atom],
    deadline: Option<Instant>,
) -> Option<CheckResult> {
    // 1. Collect every real root of every constraint polynomial. Poll the deadline
    //    per atom: a large lazy-SMT cube (100+ atoms) can spend seconds here, so we
    //    bail to a timely `Unknown` rather than overrun the budget (soundness-neutral).
    let mut roots: Vec<Root> = Vec::new();
    for atom in atoms {
        if deadline_reached(deadline) {
            return Some(cad_timeout_unknown());
        }
        let rs = isolate_roots(&atom.poly)?; // overflow during isolation ⇒ decline
        roots.extend(rs);
    }

    // 2. Sort the roots into a deterministic ascending order. Any pair we cannot
    //    order exactly (algebraic-vs-algebraic that does not resolve) ⇒ decline.
    //    `sort_roots` polls `deadline` per outer iteration — the O(n²) exact
    //    comparator was the single un-clocked step that overran the budget (#84);
    //    a `None` on a reached deadline surfaces as a sound `unknown`.
    let Some(ordered) = sort_roots(&roots, deadline) else {
        return if deadline_reached(deadline) {
            Some(cad_timeout_unknown())
        } else {
            None // an indeterminate exact comparison ⇒ decline
        };
    };

    // 3. Build the candidate sample points strictly between/around the roots.
    //    Each is a RATIONAL preferred witness for an open cell.
    if deadline_reached(deadline) {
        return Some(cad_timeout_unknown());
    }
    let samples = cell_samples(&ordered)?;

    // 4. Test rational samples FIRST (so the model stays rational when a cell
    //    works), then the roots themselves (an equality may pin x to an
    //    irrational root). A `None` from any sign test means the candidate
    //    enumeration is *incomplete* for this query, so we must not claim Unsat
    //    — propagate the decline.
    for q in &samples {
        if deadline_reached(deadline) {
            return Some(cad_timeout_unknown());
        }
        if rational_satisfies_all(atoms, *q)? {
            // The exact integer-polynomial check already proves `q` satisfies every
            // constraint. Confirm via the original terms; a `None` (overflow ⇒ could
            // not re-eval) or a definite `false` (an inconsistency) means we cannot
            // soundly certify — DECLINE rather than continue toward a wrong `Unsat`.
            match replay_rational(arena, assertions, var, *q) {
                Some(true) => {
                    let mut model = Model::new();
                    model.set(var, Value::Real(*q));
                    return Some(CheckResult::Sat(model));
                }
                _ => return None,
            }
        }
    }
    for root in &ordered {
        if deadline_reached(deadline) {
            return Some(cad_timeout_unknown());
        }
        match root {
            Root::Rational(q) => {
                if rational_satisfies_all(atoms, *q)? {
                    match replay_rational(arena, assertions, var, *q) {
                        Some(true) => {
                            let mut model = Model::new();
                            model.set(var, Value::Real(*q));
                            return Some(CheckResult::Sat(model));
                        }
                        _ => return None,
                    }
                }
            }
            Root::Algebraic(a) => {
                // `None` (a sign decision did not resolve) ⇒ decline, never Unsat.
                if algebraic_satisfies_all(atoms, a)? {
                    // Replay-check: the witness must genuinely satisfy every
                    // constraint via exact `sign_at`. (algebraic_satisfies_all
                    // already used sign_at; this is the same gate, kept as the
                    // explicit soundness contract.)
                    if algebraic_replay_all(atoms, a) {
                        let mut model = Model::new();
                        model.set(var, Value::RealAlgebraic(a.clone()));
                        return Some(CheckResult::Sat(model));
                    }
                }
            }
        }
    }

    // No candidate (root or per-cell sample) satisfies the whole conjunction. The
    // candidate set covers every sign pattern of the single variable, so this is
    // exact Unsat — every sign test above resolved (an indeterminate one would
    // have returned `None`/declined via `?`). Reaching here means the enumeration
    // was complete.
    Some(CheckResult::Unsat)
}

/// The outcome of deciding a single-variable system **without** the
/// per-assertion replay (used by the multivariate decomposition, which replays
/// the assembled full model against all original assertions once at the end).
enum SystemVerdict {
    Unsat,
    Sat(Value),
}

/// Decide a single-variable system `⋀ᵢ pᵢ(x) ⋈ᵢ 0` and return just the witness
/// **value** (a rational [`Value::Real`] or irrational [`Value::RealAlgebraic`])
/// or `Unsat`, with **no** assertion-level replay. Same sign-cell decomposition
/// as [`decide_system`]; `None` declines (ordering ambiguity / overflow).
fn decide_system_value(atoms: &[Atom]) -> Option<SystemVerdict> {
    let mut roots: Vec<Root> = Vec::new();
    for atom in atoms {
        roots.extend(isolate_roots(&atom.poly)?);
    }
    let ordered = sort_roots(&roots, None)?;
    let samples = cell_samples(&ordered)?;

    for q in &samples {
        if rational_satisfies_all(atoms, *q)? {
            return Some(SystemVerdict::Sat(Value::Real(*q)));
        }
    }
    for root in &ordered {
        match root {
            Root::Rational(q) => {
                if rational_satisfies_all(atoms, *q)? {
                    return Some(SystemVerdict::Sat(Value::Real(*q)));
                }
            }
            Root::Algebraic(a) => {
                if algebraic_satisfies_all(atoms, a)? && algebraic_replay_all(atoms, a) {
                    return Some(SystemVerdict::Sat(Value::RealAlgebraic(a.clone())));
                }
            }
        }
    }
    Some(SystemVerdict::Unsat)
}

/// Whether the rational `q` satisfies every constraint, by exact rational sign
/// evaluation. `None` on overflow (caller declines).
fn rational_satisfies_all(atoms: &[Atom], q: Rational) -> Option<bool> {
    for atom in atoms {
        let s = Sign::of_rational(eval_rat(&atom.poly, q)?);
        if !sign_satisfies(atom.cmp, s) {
            return Some(false);
        }
    }
    Some(true)
}

/// Whether the algebraic `α` satisfies every constraint, by exact `sign_at`.
/// `None` if any sign test does not resolve (caller declines).
fn algebraic_satisfies_all(atoms: &[Atom], a: &RealAlgebraic) -> Option<bool> {
    for atom in atoms {
        let s = a.sign_at(&atom.poly)?;
        if !sign_satisfies(atom.cmp, s) {
            return Some(false);
        }
    }
    Some(true)
}

/// Explicit replay gate for an algebraic witness: re-evaluate `sign_at` against
/// every constraint and require each to satisfy its comparison. Returns `false`
/// on any indeterminate sign (treated as replay failure ⇒ decline upstream).
fn algebraic_replay_all(atoms: &[Atom], a: &RealAlgebraic) -> bool {
    atoms
        .iter()
        .all(|atom| matches!(a.sign_at(&atom.poly), Some(s) if sign_satisfies(atom.cmp, s)))
}

/// Replay a rational witness through the ground evaluator on **every** original
/// assertion; accept only if all evaluate to `Bool(true)`.
/// Replay the original assertions at `var := q`: `Some(true)` = all hold,
/// `Some(false)` = some assertion is definitely false, `None` = a replay did not
/// resolve (e.g. the exact-rational evaluation OVERFLOWED `i128` at a
/// high-denominator witness). A `None` must make the caller DECLINE — treating an
/// unresolved replay as "witness invalid" and continuing to `Unsat` was a
/// wrong-`Unsat` soundness bug (the witness genuinely satisfied the constraints by
/// the exact integer-polynomial check; only the term-level re-eval overflowed).
fn replay_rational(
    arena: &TermArena,
    assertions: &[TermId],
    var: SymbolId,
    q: Rational,
) -> Option<bool> {
    let mut asg = Assignment::new();
    asg.set(var, Value::Real(q));
    let mut all_true = true;
    for &a in assertions {
        match eval(arena, a, &asg) {
            Ok(Value::Bool(true)) => {}
            Ok(Value::Bool(false)) => return Some(false),
            _ => all_true = false, // overflow / non-Bool ⇒ inconclusive
        }
    }
    if all_true { Some(true) } else { None }
}

/// Sort isolated roots into ascending order, returning `None` if any pair cannot
/// be ordered exactly (an algebraic-vs-algebraic comparison that does not resolve
/// within the refinement bound) so the caller declines rather than guessing.
pub(crate) fn sort_roots(roots: &[Root], deadline: Option<Instant>) -> Option<Vec<Root>> {
    let mut out: Vec<Root> = roots.to_vec();
    // Insertion sort with a total, exact comparator; on any indeterminate
    // comparison return None. The comparator is exact-algebraic and can be
    // expensive, so this O(n²) loop is the single un-clocked step that overran
    // the budget on large cubes (task #84): poll the deadline per outer iteration
    // and bail with `None` (⇒ the caller declines to a sound `unknown`) — never a
    // changed verdict.
    for i in 1..out.len() {
        if deadline_reached(deadline) {
            return None;
        }
        let mut j = i;
        while j > 0 {
            match compare_roots(&out[j - 1], &out[j])? {
                Ordering::Greater => {
                    out.swap(j - 1, j);
                    j -= 1;
                }
                _ => break,
            }
        }
    }
    Some(out)
}

/// Exact comparison of two isolated roots. Rational-vs-rational and
/// rational-vs-algebraic resolve exactly; algebraic-vs-algebraic uses a rational
/// separating point derived from the disjoint isolating intervals, declining
/// (`None`) only if the intervals still overlap (which the fine isolation grid
/// makes impossible for admitted polynomials, but we never guess).
fn compare_roots(a: &Root, b: &Root) -> Option<Ordering> {
    match (a, b) {
        (Root::Rational(x), Root::Rational(y)) => x.checked_cmp(y),
        (Root::Rational(x), Root::Algebraic(y)) => Some(y.compare_rational(x)?.reverse()),
        (Root::Algebraic(x), Root::Rational(y)) => x.compare_rational(y),
        (Root::Algebraic(x), Root::Algebraic(y)) => {
            // Equal value? (same poly, overlapping intervals).
            if x == y {
                return Some(Ordering::Equal);
            }
            // Distinct algebraic numbers: their isolating intervals are disjoint
            // (or can be separated). If x's interval lies wholly below y's, x < y.
            let (xlo, xhi) = x.interval_big();
            let (ylo, yhi) = y.interval_big();
            if xhi <= ylo {
                return Some(Ordering::Less); // x ≤ xhi ≤ ylo ≤ y, and x ≠ y
            }
            if yhi <= xlo {
                return Some(Ordering::Greater);
            }
            // Intervals overlap and the values are distinct: we cannot order them
            // exactly without algebraic-vs-algebraic refinement (deferred). Decline.
            None
        }
    }
}

/// The isolating lower/upper rational bounds of a root: the true value lies in
/// `[lo, hi]` (`lo == hi` for a rational root). `None` if an algebraic root cannot
/// expose its interval.
pub(crate) fn root_bounds(r: &Root) -> Option<(Rational, Rational)> {
    match r {
        Root::Rational(q) => Some((*q, *q)),
        Root::Algebraic(a) => a.interval(),
    }
}

/// `floor(r)` as an `i128` (`den > 0` is a `Rational` invariant, so `div_euclid`
/// is the floor).
fn floor_i128(r: Rational) -> i128 {
    r.numerator().div_euclid(r.denominator())
}

/// `ceil(r)` as an `i128`. `None` on the `i128::MIN` negation edge.
fn ceil_i128(r: Rational) -> Option<i128> {
    Some(-(r.numerator().checked_neg()?.div_euclid(r.denominator())))
}

/// Depth bound for [`coarsest_rational_in`]'s denominator doublings (`2^52` finely
/// separates the roots of any admissible polynomial; beyond it the caller falls
/// back to the exact midpoint).
const COARSEN_SAMPLE_DEPTH: u32 = 52;

/// The smallest-denominator dyadic strictly inside the open interval `(a, b)`
/// (`a < b`). Tries denominators `1, 2, 4, …`, taking `m = floor(a·den)+1` (the
/// least numerator with `m/den > a`) and returning the first `m/den < b`. A
/// SIMPLE in-cell sample keeps the witness's denominator small so it evaluates
/// without `i128` overflow (a deep-bisection dyadic from `Root::locate` would
/// overflow the exact-rational replay — the wrong-`Unsat` bug). `None` on overflow
/// or if no dyadic is found within the bound.
pub(crate) fn coarsest_rational_in(a: Rational, b: Rational) -> Option<Rational> {
    let mut den: i128 = 1;
    for _ in 0..=COARSEN_SAMPLE_DEPTH {
        let scaled = a.checked_mul(Rational::integer(den))?;
        let m = floor_i128(scaled).checked_add(1)?;
        let cand = Rational::checked_new(m, den)?;
        if cand.checked_cmp(&b)? == Ordering::Less {
            return Some(cand);
        }
        den = den.checked_mul(2)?;
    }
    None
}

/// Build one rational sample strictly inside each open cell delimited by the
/// (ascending, deduplicated) roots: below the least root, between each adjacent
/// pair, and above the greatest. With no roots, a single sample (0) covers ℝ.
/// `None` on overflow.
///
/// Samples are chosen SIMPLE (small denominator): an integer below/above the
/// extreme roots, and the coarsest dyadic in the SAFE gap `(hi_i, lo_{i+1})`
/// between consecutive roots' isolating intervals — which is guaranteed strictly
/// between the two roots (`hi_i ≥ root_i`, `lo_{i+1} ≤ root_{i+1}`). This keeps
/// witnesses eval-checkable: a `Root::locate` midpoint is a depth-48 dyadic whose
/// exact-rational evaluation overflows `i128`, which previously made the replay
/// reject a valid witness and the system wrongly report `Unsat`.
pub(crate) fn cell_samples(ordered: &[Root]) -> Option<Vec<Rational>> {
    if ordered.is_empty() {
        return Some(vec![Rational::zero()]);
    }
    let bounds: Vec<(Rational, Rational)> =
        ordered.iter().map(root_bounds).collect::<Option<_>>()?;
    let mut pts = Vec::with_capacity(bounds.len() + 1);
    // Below the least root: the integer floor(lo) − 1 < root (small, eval-clean).
    pts.push(Rational::integer(floor_i128(bounds[0].0).checked_sub(1)?));
    // Between adjacent roots: the simplest rational in the safe gap (hi_i, lo_{i+1}).
    for i in 0..bounds.len() - 1 {
        let hi_i = bounds[i].1;
        let lo_j = bounds[i + 1].0;
        match hi_i.checked_cmp(&lo_j)? {
            Ordering::Less => {
                // Disjoint brackets ⇒ a guaranteed-between, simple sample exists.
                let s = match coarsest_rational_in(hi_i, lo_j) {
                    Some(s) => s,
                    None => hi_i.checked_add(lo_j)?.checked_div(Rational::integer(2))?,
                };
                pts.push(s);
            }
            Ordering::Equal => {
                // Touching brackets: the locate midpoint of the two (distinct) roots
                // still lies strictly between them.
                let (li, lj) = (ordered[i].locate(), ordered[i + 1].locate());
                if li.checked_cmp(&lj)? != Ordering::Equal {
                    pts.push(li.checked_add(lj)?.checked_div(Rational::integer(2))?);
                }
            }
            Ordering::Greater => {
                // Overlapping brackets (e.g. a shared root counted twice): skip; the
                // adjacent open cells are still sampled by their other separators.
            }
        }
    }
    // Above the greatest root: the integer ceil(hi) + 1 > root (small, eval-clean).
    pts.push(Rational::integer(
        ceil_i128(bounds[bounds.len() - 1].1)?.checked_add(1)?,
    ));
    Some(pts)
}

/// A decision plus its witness.
enum Verdict {
    Unsat,
    SatRational(Rational),
    SatAlgebraic(RealAlgebraic),
}

/// Decide `p(x) ⋈ 0` over the reals from the integer polynomial `poly`.
fn decide(poly: &[i128], cmp: Cmp) -> Option<Verdict> {
    match cmp {
        Cmp::Eq => decide_eq(poly),
        Cmp::Ne => decide_ne(poly),
        Cmp::Lt | Cmp::Le | Cmp::Gt | Cmp::Ge => decide_inequality(poly, cmp),
    }
}

/// `p(x) = 0`: isolate the real roots; return the first as a rational (if exact)
/// or algebraic witness, or **Unsat** if there are none.
fn decide_eq(poly: &[i128]) -> Option<Verdict> {
    let roots = isolate_roots(poly)?;
    match roots.into_iter().next() {
        None => Some(Verdict::Unsat),
        Some(Root::Rational(q)) => Some(Verdict::SatRational(q)),
        Some(Root::Algebraic(a)) => Some(Verdict::SatAlgebraic(a)),
    }
}

/// `p(x) ≠ 0`: Sat unless `p ≡ 0`. A nonzero degree-`n` poly has ≤ `n` roots, so
/// some small integer is a non-root; scan for one (rational witness).
fn decide_ne(poly: &[i128]) -> Option<Verdict> {
    if poly.iter().all(|&c| c == 0) {
        return Some(Verdict::Unsat); // p ≡ 0 ⇒ never ≠ 0
    }
    for k in 0..=(MAX_DEGREE as i128 + 8) {
        for cand in [k, -k] {
            let q = Rational::integer(cand);
            if !eval_rat(poly, q)?.is_zero() {
                return Some(Verdict::SatRational(q));
            }
        }
    }
    None
}

/// `p(x) ⋈ 0` for a strict/loose inequality: the roots partition ℝ into open
/// sign-constant intervals (plus the two unbounded tails); test a **rational**
/// sample in each candidate region. For `≤`/`≥` a root itself (where `p = 0`) is
/// also a witness, returned as a rational/algebraic root.
fn decide_inequality(poly: &[i128], cmp: Cmp) -> Option<Verdict> {
    let want = |s: Sign| -> bool {
        match cmp {
            Cmp::Lt => s == Sign::Neg,
            Cmp::Le => s == Sign::Neg || s == Sign::Zero,
            Cmp::Gt => s == Sign::Pos,
            Cmp::Ge => s == Sign::Pos || s == Sign::Zero,
            Cmp::Eq | Cmp::Ne => unreachable!(),
        }
    };
    let roots = isolate_roots(poly)?;

    // `≤`/`≥` accept a root directly (p = 0 there).
    if matches!(cmp, Cmp::Le | Cmp::Ge)
        && let Some(r) = roots.first()
    {
        return Some(match r {
            Root::Rational(q) => Verdict::SatRational(*q),
            Root::Algebraic(a) => Verdict::SatAlgebraic(a.clone()),
        });
    }

    // Build the rational sample points: midpoints between consecutive root
    // *interval* separators, plus one point below the lowest and above the
    // highest. We use rational endpoints that are guaranteed strictly between
    // adjacent roots (the isolating intervals are disjoint and ordered).
    let separators = root_separators(&roots);
    for s in separators {
        let sign = Sign::of_rational(eval_rat(poly, s)?);
        if want(sign) {
            return Some(Verdict::SatRational(s));
        }
    }
    Some(Verdict::Unsat)
}

/// An isolated real root: an exact rational, or an algebraic number defined by
/// `poly` and an isolating interval.
#[derive(Clone)]
pub(crate) enum Root {
    Rational(Rational),
    Algebraic(RealAlgebraic),
}

impl Root {
    /// A rational strictly-inside point representing the root's location, used to
    /// order roots and to derive sample separators. For a rational root it is the
    /// value; for an algebraic one it is the interval midpoint.
    fn locate(&self) -> Rational {
        match self {
            Root::Rational(q) => *q,
            Root::Algebraic(a) => a.approx_midpoint().unwrap_or_else(Rational::zero),
        }
    }
}

// ============================================================================
// Sturm sequences: an EXACT count of distinct real roots in an interval.
//
// Sturm's theorem: for a squarefree polynomial `p`, the number of *distinct*
// real roots in the half-open interval `(a, b]` equals `V(a) − V(b)`, where
// `V(t)` is the number of sign changes (ignoring zeros) in the Sturm chain
//
//     S₀ = p,  S₁ = p',  S_{k+1} = −rem(S_{k−1}, S_k),
//
// continued until the remainder is zero. The count is *exact*, so we use it to
// drive root isolation: subdivide the Cauchy interval until every subinterval
// holds exactly one root, then bisect it. This NEVER misses a root — unlike a
// fixed grid, which silently drops a root when two fall in one cell (their
// endpoint signs match, so the cell looks root-free).
//
// All arithmetic is exact `Rational`; every step is `checked_*`. ANY overflow
// returns `None`, and the caller falls back to the (sound) grid path. For a
// non-squarefree `p` we first divide out `gcd(p, p')` to obtain the squarefree
// part, whose roots are the SAME SET — so the distinct-root count is unchanged.
// ============================================================================

// The exact-rational polynomial + Sturm primitives now live in the dependency-free
// leaf crate `axeyum-ir::poly` (shared with the real-algebraic *value* layer's
// field arithmetic). Re-imported here; the few that take the solver's degree /
// coefficient guards are wrapped so existing call sites pass `MAX_DEGREE` /
// `MAX_ABS_COEFF` implicitly.
use axeyum_ir::poly::{
    RatVec, count_roots_in, gcd_i128, lcm_i128, rat_from_int, sylvester_determinant,
};

/// The squarefree part of `p`, bounded by [`MAX_DEGREE`]
/// ([`axeyum_ir::poly::squarefree_part`] with the solver's degree guard).
fn squarefree_part(p: &[Rational]) -> Option<RatVec> {
    axeyum_ir::poly::squarefree_part(p, MAX_DEGREE)
}

/// Clear denominators of a rational polynomial to an integer polynomial, capped
/// at [`MAX_ABS_COEFF`] ([`axeyum_ir::poly::rat_to_int_poly`] with the guard).
fn rat_to_int_poly(p: &[Rational]) -> Option<Vec<i128>> {
    axeyum_ir::poly::rat_to_int_poly(p, MAX_ABS_COEFF)
}

/// The Sturm chain of a squarefree `p`, bounded by [`MAX_DEGREE`]
/// ([`axeyum_ir::poly::sturm_chain`] with the solver's degree guard).
fn sturm_chain(p: &[Rational]) -> Option<Vec<RatVec>> {
    axeyum_ir::poly::sturm_chain(p, MAX_DEGREE)
}

/// Maximum recursion *depth* for the Sturm-driven interval subdivision. Each
/// level halves the interval; `2^SUBDIVIDE_DEPTH` cells comfortably separate the
/// roots of any admissible polynomial. Hitting the bound ⇒ decline (fall back to
/// the grid), never an incomplete result.
const STURM_SUBDIVIDE_DEPTH: u32 = 60;

/// Recursively subdivide `(lo, hi]` using the EXACT Sturm count to drive the
/// split, pushing each isolated single root into `out`. `count` is the precomputed
/// `count_roots_in(chain, lo, hi)` (passed so the parent's count is reused).
///
/// Invariant on return `Some(())`: EVERY distinct root in `(lo, hi]` is
/// represented in `out` (completeness). `None` ⇒ overflow or the depth bound was
/// hit ⇒ the whole isolation declines (the caller falls back to the grid, which
/// stays sound). This never silently drops a root.
#[allow(clippy::too_many_arguments)]
fn sturm_isolate_rec(
    int_poly: &[i128],
    chain: &[RatVec],
    lo: Rational,
    hi: Rational,
    count: usize,
    depth: u32,
    out: &mut Vec<Root>,
) -> Option<()> {
    if isolate_deadline_reached() {
        return None; // #85: bail the recursive subdivision/bisection on a huge poly
    }
    if count == 0 {
        return Some(());
    }
    if count == 1 {
        // Exactly one root in (lo, hi]. The endpoint `hi` itself may be that root
        // (the interval is half-open). Test it exactly first.
        let vhi = eval_rat(int_poly, hi)?;
        if vhi.is_zero() {
            out.push(Root::Rational(hi));
            return Some(());
        }
        // Otherwise the single root lies in the OPEN (lo, hi). But `lo` may ITSELF
        // be a root (e.g. it is the `mid` carried in from a parent split where mid
        // was a root and we recursed on `(mid, hi]`). `isolate_one` needs a
        // STRICT, opposite-sign bracket with both endpoints non-roots, so we first
        // narrow to a clean bracket via Sturm before handing off.
        out.push(sturm_isolate_single(int_poly, chain, lo, hi, depth)?);
        return Some(());
    }
    // count ≥ 2: split at the midpoint and recurse on each HALF-OPEN half. The two
    // half-open intervals `(lo, mid]` and `(mid, hi]` ALWAYS partition `(lo, hi]`
    // exactly — whether or not `mid` is a root — so `count_roots_in(lo, mid) +
    // count_roots_in(mid, hi) == count` holds unconditionally, and each child's
    // count matches its interval's exact half-open count (the recursion's
    // contract). A root exactly at `mid` belongs to the LEFT half `(lo, mid]` and
    // is recorded there by the `count == 1` leaf (`eval(hi=mid) == 0`); it must NOT
    // be recorded here, else it is double-counted while the genuine left root is
    // missed (the historical wrong-`Unsat` bug: e.g. `−3x²−3x` split at the root
    // `mid = 0` returned `{0, 0}` instead of `{−1, 0}`).
    if depth >= STURM_SUBDIVIDE_DEPTH {
        return None; // bound hit ⇒ decline (never an incomplete set)
    }
    let mid = lo.checked_add(hi)?.checked_div(Rational::integer(2))?;
    // Guard against a degenerate (collapsed) interval.
    if mid.checked_cmp(&lo)? != Ordering::Greater || mid.checked_cmp(&hi)? != Ordering::Less {
        return None;
    }
    let lo_count = count_roots_in(chain, lo, mid)?; // (lo, mid] — includes a root AT mid
    let hi_count = count_roots_in(chain, mid, hi)?; // (mid, hi]
    // The half-open halves partition (lo, hi]; their counts must sum to `count`.
    // A mismatch signals overflow/inconsistency ⇒ decline.
    if lo_count.checked_add(hi_count)? != count {
        return None;
    }
    sturm_isolate_rec(int_poly, chain, lo, mid, lo_count, depth + 1, out)?;
    sturm_isolate_rec(int_poly, chain, mid, hi, hi_count, depth + 1, out)?;
    Some(())
}

/// Isolate the SINGLE root known (by the exact Sturm count) to lie in the
/// half-open `(lo, hi]`, where `lo` MAY itself be a root (so the interval is not
/// yet a clean opposite-sign bracket). Narrow with the Sturm count until both
/// endpoints are non-roots straddling the root with opposite signs, then hand off
/// to [`isolate_one`]; an exact rational midpoint root short-circuits. `None` on
/// overflow or the depth bound (⇒ decline). The squarefree `int_poly` has only
/// SIMPLE roots, so a non-root bracket ALWAYS exhibits a strict sign change.
fn sturm_isolate_single(
    int_poly: &[i128],
    chain: &[RatVec],
    lo: Rational,
    hi: Rational,
    depth: u32,
) -> Option<Root> {
    let mut lo = lo;
    let mut hi = hi;
    let mut depth = depth;
    // We maintain the invariant: exactly one root lies in (lo, hi], and `hi` is
    // NOT a root (checked by the caller / re-established below). We bisect until
    // `lo` is also a non-root and the bracket has a strict sign change.
    loop {
        // If `lo` is non-root and `hi` is non-root with opposite signs, the open
        // (lo, hi) is a clean isolating bracket ⇒ hand off.
        let slo = Sign::of_rational(eval_rat(int_poly, lo)?);
        let shi = Sign::of_rational(eval_rat(int_poly, hi)?);
        if slo != Sign::Zero && shi != Sign::Zero && slo != shi {
            return isolate_one(int_poly, lo, hi);
        }
        if depth >= STURM_SUBDIVIDE_DEPTH {
            return None; // bound hit ⇒ decline
        }
        let mid = lo.checked_add(hi)?.checked_div(Rational::integer(2))?;
        if mid.checked_cmp(&lo)? != Ordering::Greater || mid.checked_cmp(&hi)? != Ordering::Less {
            return None; // collapsed interval ⇒ decline
        }
        if eval_rat(int_poly, mid)?.is_zero() {
            return Some(Root::Rational(mid)); // exact rational root
        }
        // The single root is in (lo, hi]; use the half-open Sturm count to keep
        // the half that contains it, discarding the (root-free) other half. This
        // also walks `lo` rightward off a root endpoint.
        let lo_count = count_roots_in(chain, lo, mid)?; // roots in (lo, mid]
        if lo_count >= 1 {
            hi = mid;
        } else {
            lo = mid;
        }
        depth += 1;
    }
}

/// Isolate **all** distinct real roots of the integer polynomial `poly` using
/// Sturm's theorem — the COMPLETE, never-miss path. Returns `Some(roots)` with
/// every distinct real root represented exactly once (ascending order not
/// guaranteed; the caller re-sorts), or `None` to DECLINE (overflow, a
/// constant/degenerate shape, or the recursion bound) so the caller falls back to
/// the sound grid scan.
///
/// Method: lift `poly` to rational, take its squarefree part `q = poly/gcd(poly,
/// poly')` (same root set, all roots simple), build the Sturm chain of `q`, count
/// the distinct roots over the Cauchy interval `(−B, B]`, and recursively
/// subdivide by exact count until each subinterval holds exactly one root, then
/// bisect it (via `isolate_one` on the ORIGINAL integer `poly`, so the returned
/// `Root::Algebraic` carries the original defining polynomial). Because the
/// count is exact, NO root is ever missed; on any overflow/bound the whole path
/// declines and the grid takes over.
fn isolate_roots_sturm(poly: &[i128]) -> Option<Vec<Root>> {
    if isolate_deadline_reached() {
        return None; // #85: bail before the O(deg²) Sturm-chain build on a huge poly
    }
    if poly.last().copied()? == 0 {
        return None;
    }
    // Squarefree part over the rationals (SAME root SET, every root now SIMPLE),
    // cleared back to an integer polynomial `sqf`. Working with `sqf` everywhere
    // below is what makes the never-miss guarantee hold even for non-squarefree
    // input: each distinct root of `poly` is a SIGN-CHANGING root of `sqf`, so
    // `isolate_one`'s bracket-and-bisect always applies (a double root of `poly`
    // would have NO sign change and defeat bracketing). The returned algebraic
    // numbers carry `sqf` as their defining polynomial — a genuine defining poly
    // for the same real value — and the caller's replay still checks the ORIGINAL
    // `poly` via `sign_at`, which vanishes at the (multiple) root too.
    let rat = rat_from_int(poly);
    let sqfree = squarefree_part(&rat)?;
    let sqf = rat_to_int_poly(&sqfree)?;
    let lead = *sqf.last()?;
    if lead == 0 {
        return None;
    }
    // Cauchy bound B = 1 + max|aᵢ|/|aₙ| of `sqf`, rounded UP to an integer ⇒ a
    // strict bound: every real root satisfies |root| < B, so ±B are NOT roots.
    let max_other = sqf[..sqf.len() - 1]
        .iter()
        .map(|c| c.unsigned_abs())
        .max()
        .unwrap_or(0);
    let bound = Rational::integer(1).checked_add(Rational::checked_new(
        i128::try_from(max_other).ok()?,
        lead.checked_abs()?,
    )?)?;
    let b_int = bound
        .numerator()
        .checked_div(bound.denominator())?
        .checked_add(1)?;
    let lo = Rational::integer(b_int.checked_neg()?);
    let hi = Rational::integer(b_int);

    // The endpoints must not be roots (strict Cauchy bound guarantees this, but
    // verify exactly — if an endpoint were a root the half-open count would be off).
    if eval_rat(&sqf, lo)?.is_zero() || eval_rat(&sqf, hi)?.is_zero() {
        return None;
    }
    let chain = sturm_chain(&sqfree)?;
    let total = count_roots_in(&chain, lo, hi)?;
    let mut out: Vec<Root> = Vec::new();
    sturm_isolate_rec(&sqf, &chain, lo, hi, total, 0, &mut out)?;
    // Completeness invariant: `out` now holds exactly `total` distinct roots — the
    // exact Sturm count over the full Cauchy interval. (Each leaf pushes exactly
    // one Root for a count-1 cell or the recorded rational root at a split point;
    // count-0 cells push none.) If this does not hold, something is inconsistent
    // ⇒ decline rather than return a possibly-incomplete set.
    if out.len() != total {
        return None;
    }
    Some(out)
}

/// The number of equal cells the root-isolation grid subdivides `[-B, B]` into
/// (a uniform first pass to separate roots into distinct cells). Bounded so the
/// scan is cheap; each cell is then bisected to isolate its single root. `1 <<
/// 14` (16384) cells over the Cauchy interval comfortably separates the roots of
/// any small-degree, `i128`-coefficient polynomial this pass admits.
const ISOLATE_GRID: i128 = 1 << 14;

/// Maximum bisection depth used to isolate / tighten a single root within one
/// sign-change cell. Each step halves the cell, so the witness interval shrinks
/// by `2^DEPTH`; 48 is far finer than any replay or comparison needs.
const ISOLATE_REFINE_DEPTH: u32 = 48;

/// Isolate **all** real roots of the integer polynomial `poly`, returned in
/// ascending order, each as a [`Root`]. Returns `None` on overflow.
///
/// Method (exact, no float): bound the roots by the Cauchy bound
/// `B = 1 + max|aᵢ| / |aₙ|`, scan a uniform rational grid over `[-B, B]`, and for
/// each consecutive pair of grid points classify the cell:
/// - an exact rational root at a grid point (`poly = 0`) is recorded directly;
/// - a strict sign change across the cell brackets exactly one root, which is
///   then **bisected** to either an exact rational root or a tightly-isolated
///   algebraic number.
///
/// The grid is fine enough that distinct roots of an admissible polynomial fall
/// in distinct cells; a cell with equal nonzero endpoint signs is treated as
/// root-free (sound for the squarefree/separated polynomials in scope — and any
/// missed witness only ever degrades a `Sat` to a sound decline upstream, never a
/// wrong verdict, because every returned `Sat` is replay-checked and `Unsat` for
/// `=` is reported only when no sign change is found anywhere on `[-B, B]`, which
/// — `B` being a true root bound — is exact for these polynomials).
///
/// COMPLETENESS: this dispatcher tries the exact **Sturm-sequence** path first
/// ([`isolate_roots_sturm`]), which provably finds EVERY distinct real root (the
/// Sturm count is exact, so two roots in one would-be grid cell are still both
/// found). Only if Sturm declines (overflow, a constant/degenerate shape, or the
/// recursion bound) do we fall back to the uniform grid scan
/// ([`isolate_roots_grid`]). The grid stays sound — a missed root only degrades a
/// `Sat` to a decline upstream — but the Sturm path removes that gap entirely for
/// every polynomial it admits. The returned set is therefore COMPLETE (every real
/// root represented) whenever Sturm succeeds, and the grid's sound behavior is
/// preserved otherwise. A whole-isolation `None` makes the caller decline.
pub(crate) fn isolate_roots(poly: &[i128]) -> Option<Vec<Root>> {
    if isolate_deadline_reached() {
        return None; // wall-clock timeout (#85) ⇒ decline (caller falls back / declines)
    }
    if let Some(mut roots) = isolate_roots_sturm(poly) {
        // Sturm yields distinct roots but not necessarily in ascending order;
        // sort to match the documented contract (callers rely on ascending order
        // for `decide_eq`'s first-root and the inequality separators). If the
        // sort cannot order a pair exactly, fall through to the grid.
        if let Some(sorted) = sort_roots(&roots, None) {
            roots = sorted;
            return Some(roots);
        }
    }
    isolate_roots_grid(poly)
}

/// The original uniform-grid root isolation (now the fallback when the exact
/// Sturm path declines). See [`isolate_roots`] for the completeness contract.
fn isolate_roots_grid(poly: &[i128]) -> Option<Vec<Root>> {
    let lead = *poly.last()?;
    if lead == 0 {
        return None;
    }
    let max_other = poly[..poly.len() - 1]
        .iter()
        .map(|c| c.unsigned_abs())
        .max()
        .unwrap_or(0);
    // Cauchy bound B = 1 + max|aᵢ|/|aₙ|, rounded up to an integer.
    let bound = Rational::integer(1).checked_add(Rational::checked_new(
        i128::try_from(max_other).ok()?,
        lead.checked_abs()?,
    )?)?;
    let b_int = bound
        .numerator()
        .checked_div(bound.denominator())?
        .checked_add(1)?;
    let lo = Rational::integer(b_int.checked_neg()?);
    let hi = Rational::integer(b_int);
    let width = hi.checked_sub(lo)?;
    let step = width.checked_div(Rational::integer(ISOLATE_GRID))?;

    let mut roots: Vec<Root> = Vec::new();
    let mut prev = lo;
    let mut prev_val = eval_rat(poly, prev)?;
    // The very first grid point may be an exact root.
    if prev_val.is_zero() {
        roots.push(Root::Rational(prev));
    }
    for k in 1..=ISOLATE_GRID {
        let cur = lo.checked_add(step.checked_mul(Rational::integer(k))?)?;
        let cur_val = eval_rat(poly, cur)?;
        let s_prev = Sign::of_rational(prev_val);
        let s_cur = Sign::of_rational(cur_val);
        if s_cur == Sign::Zero {
            // Exact rational root at this grid point.
            roots.push(Root::Rational(cur));
        } else if s_prev != Sign::Zero && s_prev != s_cur {
            // Strict sign change in (prev, cur): exactly one root — isolate it.
            roots.push(isolate_one(poly, prev, cur)?);
        }
        prev = cur;
        prev_val = cur_val;
    }
    Some(roots)
}

/// Isolate the single root of `poly` in the open interval `(lo, hi)` known to have
/// a strict endpoint sign change. Bisect: an exact rational midpoint root yields a
/// [`Root::Rational`]; otherwise, after [`ISOLATE_REFINE_DEPTH`] steps, build a
/// tightly-isolated [`Root::Algebraic`] from `poly` and the narrowed interval.
fn isolate_one(poly: &[i128], lo: Rational, hi: Rational) -> Option<Root> {
    let mut lo = lo;
    let mut hi = hi;
    // The sign of `poly` at the lower endpoint stays invariant under the updates
    // below (when we move `lo` to `mid`, `mid` had the same sign as `lo`).
    let slo = Sign::of_rational(eval_rat(poly, lo)?);
    // Bisect to tighten the bracket. Crucially, every iteration preserves the
    // invariant that `poly` takes strictly opposite, nonzero signs at `lo`/`hi`
    // (we only move an endpoint onto a midpoint whose sign we *successfully*
    // computed). So if a midpoint evaluation overflows `i128` (denominators grow
    // like `2^depth`, and Horner raises that to the polynomial degree), we cannot
    // decide which half to keep — but the *current* bracket is still a valid
    // single-root isolating interval. We therefore **stop refining** and fall
    // through to the algebraic-number construction below, rather than declining
    // the whole root. This is sound: a coarser-but-valid bracket still isolates
    // exactly one root, and the replay check (`sign_at(poly, α) = 0`) does not
    // depend on bracket width. (Before this guard, the `?` on an overflowed
    // midpoint eval lost every degree-≥3 root to a spurious decline.)
    for _ in 0..ISOLATE_REFINE_DEPTH {
        let Some(mid) = lo
            .checked_add(hi)
            .and_then(|s| s.checked_div(Rational::integer(2)))
        else {
            break;
        };
        let Some(mid_val) = eval_rat(poly, mid) else {
            break;
        };
        let smid = Sign::of_rational(mid_val);
        if smid == Sign::Zero {
            return Some(Root::Rational(mid));
        }
        if smid == slo {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    // The bracket is now tiny. If `poly` has an *exact rational* root inside it
    // (rational-root theorem: numerator | a₀, denominator | aₙ), prefer that exact
    // rational witness over an algebraic representation. Otherwise the root is
    // irrational — represent it as an isolated algebraic number.
    if let Some(q) = rational_root_in(poly, lo, hi) {
        return Some(Root::Rational(q));
    }
    Some(Root::Algebraic(RealAlgebraic::new(poly.to_vec(), lo, hi)?))
}

/// The largest `|a₀|` / `|aₙ|` for which [`rational_root_in`] enumerates divisors
/// (trial division up to the value). The coefficient guard already caps these at
/// `MAX_ABS_COEFF`; this secondary bound keeps the divisor enumeration cheap.
const RATIONAL_ROOT_BOUND: i128 = 1 << 24;

/// If `poly` has an exact rational root strictly inside `(lo, hi)`, return it
/// (rational-root theorem: a rational root `p/q` in lowest terms has `p | a₀` and
/// `q | aₙ`). Returns `None` when there is no such root in the interval **or** the
/// search declines (an overflow, or a constant/leading term too large to
/// enumerate cheaply); in every `None` case the caller soundly falls back to an
/// algebraic representation, so conflating "not found" with "declined" is safe.
fn rational_root_in(poly: &[i128], lo: Rational, hi: Rational) -> Option<Rational> {
    let leading = *poly.last()?;
    // A zero constant term means `x = 0` is a root and the polynomial is divisible
    // by `x`. Report `0` directly if it lies in the bracket, then **deflate** the
    // factor(s) of `x`: the rational-root theorem keys off the *nonzero* lowest
    // coefficient, so applying it to the original `a₀ = 0` would enumerate nothing
    // and lose every rational root of the form `±p/q` (e.g. ±1 of `x³ − x`). The
    // deflated poly `poly[m..]` (after stripping `m` leading zeros = factors of x)
    // has a nonzero constant term and the *same* nonzero rational roots.
    let mut m = 0usize;
    while m < poly.len() && poly[m] == 0 {
        m += 1;
    }
    if m > 0 {
        let zero = Rational::zero();
        if zero > lo && zero < hi {
            return Some(zero);
        }
    }
    let deflated = &poly[m..];
    let const_term = *deflated.first()?; // nonzero by construction (or empty ⇒ p ≡ 0)
    let const_abs = const_term.checked_abs()?;
    let lead_abs = leading.checked_abs()?;
    if const_abs == 0 || const_abs > RATIONAL_ROOT_BOUND || lead_abs > RATIONAL_ROOT_BOUND {
        return None; // nothing to enumerate / too large — leave as algebraic
    }
    for p in divisors(const_abs) {
        for q in divisors(lead_abs) {
            for cand in [Rational::checked_new(p, q)?, Rational::checked_new(-p, q)?] {
                if cand > lo && cand < hi && eval_rat(poly, cand)?.is_zero() {
                    return Some(cand);
                }
            }
        }
    }
    None
}

/// The positive divisors of `n > 0` (trial division). Empty for `n == 0`.
fn divisors(n: i128) -> Vec<i128> {
    let mut out = Vec::new();
    if n <= 0 {
        return out;
    }
    let mut d = 1i128;
    while d.saturating_mul(d) <= n {
        if n % d == 0 {
            out.push(d);
            if d != n / d {
                out.push(n / d);
            }
        }
        d += 1;
    }
    out
}

/// Rational sample points for the inequality sign scan: one strictly below the
/// lowest root, one strictly above the highest, and one strictly between each
/// adjacent pair of roots. With no roots, a single point (0) samples all of ℝ.
fn root_separators(roots: &[Root]) -> Vec<Rational> {
    if roots.is_empty() {
        return vec![Rational::zero()];
    }
    let locs: Vec<Rational> = roots.iter().map(Root::locate).collect();
    let mut pts = Vec::with_capacity(locs.len() + 1);
    // Below the lowest. On overflow skip this separator (a sound omission: a
    // missed sample can only degrade a `Sat` to a decline upstream, never a
    // wrong verdict — every `Sat` is replay-checked).
    if let Some(below) = locs[0].checked_sub(Rational::integer(1)) {
        pts.push(below);
    }
    // Between adjacent roots: the midpoint (the isolating intervals are disjoint,
    // so the midpoint of two distinct root locations lies strictly between them).
    for w in locs.windows(2) {
        if let Some(mid) = w[0]
            .checked_add(w[1])
            .and_then(|s| s.checked_div(Rational::integer(2)))
        {
            pts.push(mid);
        }
    }
    // Above the highest. On overflow skip (sound omission, as above).
    if let Some(above) = locs[locs.len() - 1].checked_add(Rational::integer(1)) {
        pts.push(above);
    }
    pts
}

/// Exact Horner evaluation of an LSB-first integer polynomial at a [`Rational`].
fn eval_rat(poly: &[i128], x: Rational) -> Option<Rational> {
    let mut acc = Rational::zero();
    for &c in poly.iter().rev() {
        acc = acc.checked_mul(x)?.checked_add(Rational::integer(c))?;
    }
    Some(acc)
}

// Re-export the `Sign::of_rational` helper logic locally (the IR `Sign` does not
// expose a rational constructor publicly).
trait SignOfRational {
    fn of_rational(r: Rational) -> Sign;
}

impl SignOfRational for Sign {
    fn of_rational(r: Rational) -> Sign {
        // Compare the VALUE, not `numerator()`: since ADR-1702 a `Rational` can
        // be promoted past `i128`, and `numerator()` panics on such a value
        // rather than truncate. The sign is representation-independent.
        match r.cmp(&Rational::zero()) {
            core::cmp::Ordering::Less => Sign::Neg,
            core::cmp::Ordering::Equal => Sign::Zero,
            core::cmp::Ordering::Greater => Sign::Pos,
        }
    }
}

/// Flatten a Boolean assertion into atomic single-variable real-polynomial
/// comparisons, accumulating into `atoms` and unifying the shared variable into
/// `var`. A top-level `and` recurses into its conjuncts; a single comparison
/// becomes one [`Atom`]. Returns `None` to decline on any non-conjunctive
/// structure (`or`, `=>`, `xor`, …), any atom that is not a single-variable real
/// polynomial comparison, a *distinct* second variable, a degree outside
/// `[1, MAX_DEGREE]`, or an `i128`/`Rational` overflow during integer clearing.
///
/// Returning `Some(())` means every conjunct of this assertion was admitted.
fn collect_conjuncts(
    arena: &TermArena,
    assertion: TermId,
    var: &mut Option<SymbolId>,
    atoms: &mut Vec<Atom>,
) -> Option<()> {
    collect_conjuncts_inner(arena, assertion, var, atoms, true)
}

/// As [`collect_conjuncts`] but with the `i128` `MAX_ABS_COEFF` coefficient guard
/// relaxed to the natural overflow bound (see [`RatPoly::to_integer_poly_unguarded`]).
/// Used by [`decide_anchored`], which never isolates a big-coefficient atom.
fn collect_conjuncts_unguarded(
    arena: &TermArena,
    assertion: TermId,
    var: &mut Option<SymbolId>,
    atoms: &mut Vec<Atom>,
) -> Option<()> {
    collect_conjuncts_inner(arena, assertion, var, atoms, false)
}

/// Whether a structurally valid single-variable polynomial conjunction exceeds
/// the coefficient budget of the exact root-isolation engine.
///
/// Callers use this only after [`decide_real_poly_constraint`] has exhausted its
/// exact and bignum-anchor routes. Falling through to nonlinear abstraction for
/// this shape defeats the coefficient guard and can spend unbounded time
/// expanding a high-degree product tower. Structural/non-polynomial and
/// genuinely multivariate queries return `false` and retain their existing
/// fallbacks.
pub(crate) fn single_var_poly_exceeds_coefficient_cap(
    arena: &TermArena,
    assertions: &[TermId],
) -> bool {
    let mut atoms = Vec::new();
    let mut var = None;
    if assertions.is_empty()
        || assertions.iter().any(|&assertion| {
            collect_conjuncts_unguarded(arena, assertion, &mut var, &mut atoms).is_none()
        })
        || atoms.is_empty()
    {
        return false;
    }
    atoms.iter().any(|atom| {
        atom.poly
            .iter()
            .any(|coefficient| coefficient.checked_abs().is_none_or(|c| c >= MAX_ABS_COEFF))
    })
}

fn collect_conjuncts_inner(
    arena: &TermArena,
    assertion: TermId,
    var: &mut Option<SymbolId>,
    atoms: &mut Vec<Atom>,
    guarded: bool,
) -> Option<()> {
    // Top-level `and`: flatten its conjuncts. (`BoolNot` is handled below as the
    // `≠` shape, NOT as a general negation, so we don't push De Morgan into it.)
    if let TermNode::App {
        op: Op::BoolAnd,
        args,
    } = arena.node(assertion)
    {
        for &c in args {
            collect_conjuncts_inner(arena, c, var, atoms, guarded)?;
        }
        return Some(());
    }

    // Otherwise it must be one atomic comparison.
    let (atom_var, cmp, rat) = match_real_poly_constraint(arena, assertion)?;
    // Unify the shared variable; a second distinct variable forces a decline.
    match *var {
        None => *var = Some(atom_var),
        Some(v) if v == atom_var => {}
        Some(_) => return None,
    }
    // Degree ≥ 1 required (a constant is exact LRA territory) and bounded.
    if rat.degree() == 0 || rat.degree() > MAX_DEGREE {
        return None;
    }
    let poly = if guarded {
        rat.to_integer_poly()?
    } else {
        rat.to_integer_poly_unguarded()?
    };
    if poly.len() <= 1 {
        return None;
    }
    atoms.push(Atom { cmp, poly });
    Some(())
}

/// Match a single real comparison/equality `lhs ⋈ rhs` (or `¬(lhs = rhs)` for
/// `≠`) where `lhs − rhs` collects to a single-variable real polynomial. Returns
/// `(x, cmp-as-`p ⋈ 0`, p = lhs − rhs)` or `None` to decline.
fn match_real_poly_constraint(
    arena: &TermArena,
    assertion: TermId,
) -> Option<(SymbolId, Cmp, RatPoly)> {
    let TermNode::App { op, args } = arena.node(assertion) else {
        return None;
    };

    // A negated real (in)equality dualizes to its complementary relation, so a
    // single-variable goal refutation `¬(a ⋈ b)` reaches the exact decider rather
    // than the abstraction (mirrors `match_multi_constraint`). `≠` is `¬(=)`.
    if matches!(op, Op::BoolNot) {
        let inner = args[0];
        let TermNode::App {
            op: inner_op,
            args: inner_args,
        } = arena.node(inner)
        else {
            return None;
        };
        let cmp = match inner_op {
            Op::Eq => Cmp::Ne,     // ¬(a = b) ⇔ a ≠ b
            Op::RealLt => Cmp::Ge, // ¬(a < b) ⇔ a ≥ b
            Op::RealLe => Cmp::Gt, // ¬(a ≤ b) ⇔ a > b
            Op::RealGt => Cmp::Le, // ¬(a > b) ⇔ a ≤ b
            Op::RealGe => Cmp::Lt, // ¬(a ≥ b) ⇔ a < b
            _ => return None,
        };
        let poly = collect_diff(arena, inner_args[0], inner_args[1])?;
        let var = poly.var?;
        return Some((var, cmp, poly));
    }

    let cmp = match op {
        Op::Eq => Cmp::Eq,
        Op::RealLt => Cmp::Lt,
        Op::RealLe => Cmp::Le,
        Op::RealGt => Cmp::Gt,
        Op::RealGe => Cmp::Ge,
        _ => return None,
    };
    // `Eq` must be over Real operands (an Int/BV equality is not ours).
    if matches!(op, Op::Eq) && arena.sort_of(args[0]) != Sort::Real {
        return None;
    }
    let poly = collect_diff(arena, args[0], args[1])?;
    let var = poly.var?;
    Some((var, cmp, poly))
}

/// Per-walk memo for [`collect`] / [`collect_int`], keyed on `TermId`.
///
/// `collect` recurses into BOTH operands of `RealAdd`/`RealSub`/`RealMul`, so
/// without this the walk costs the number of root-to-leaf PATHS through the
/// assertion DAG rather than the number of nodes — `2^depth` on a `let`-shared
/// chain (ADR-1940). Measured on a depth-26 shared `+` spine with a nonlinear
/// side condition, `collect` plus `RatPoly::add` were 54% of the profile in
/// `QF_NIA` and 19% in `QF_NRA`, doubling per level.
///
/// Denotation-identical without qualification: `collect` and `collect_int` are
/// pure functions of `(arena, t)` — no depth cap, no side effect, no ambient
/// state — so a repeat call always had to return the same polynomial.
///
/// One map serves both: a `TermId` has exactly one sort, so a `Real` node and
/// an `Int` node can never collide.
type PolyMemo = HashMap<TermId, Option<RatPoly>>;

/// Collect `lhs − rhs` as a single-variable real polynomial, or `None`.
fn collect_diff(arena: &TermArena, lhs: TermId, rhs: TermId) -> Option<RatPoly> {
    // ONE memo for both sides: the two operands of a comparison routinely share
    // their term DAG.
    let mut memo = PolyMemo::default();
    let l = collect(arena, lhs, &mut memo)?;
    let r = collect(arena, rhs, &mut memo)?;
    l.sub(r)
}

/// Recursively collect a `Real`-sorted term into a single-variable rational
/// polynomial over `{+, −, ·, neg, RealConst, symbol}`. Anything else declines.
///
/// Memoised on `TermId`; see [`PolyMemo`].
fn collect(arena: &TermArena, t: TermId, memo: &mut PolyMemo) -> Option<RatPoly> {
    if let Some(hit) = memo.get(&t) {
        return hit.clone();
    }
    let computed = collect_uncached(arena, t, memo);
    memo.insert(t, computed.clone());
    computed
}

fn collect_uncached(arena: &TermArena, t: TermId, memo: &mut PolyMemo) -> Option<RatPoly> {
    if arena.sort_of(t) != Sort::Real {
        return None;
    }
    match arena.node(t) {
        TermNode::RealConst(r) => Some(RatPoly::constant(*r)),
        TermNode::Symbol(s) => Some(RatPoly::var_of(*s)),
        TermNode::App { op, args } => match op {
            Op::RealNeg if args.len() == 1 => collect(arena, args[0], memo)?.neg(),
            Op::RealAdd if args.len() == 2 => {
                let a = collect(arena, args[0], memo)?;
                let b = collect(arena, args[1], memo)?;
                a.add(&b)
            }
            Op::RealSub if args.len() == 2 => {
                let a = collect(arena, args[0], memo)?;
                let b = collect(arena, args[1], memo)?;
                a.sub(b)
            }
            Op::RealMul if args.len() == 2 => {
                let a = collect(arena, args[0], memo)?;
                let b = collect(arena, args[1], memo)?;
                a.mul(&b)
            }
            // `to_real` is the exact ring embedding ℤ ↪ ℝ, so an integer
            // sub-term denotes the same real value as its collected rational
            // polynomial. Collecting through it lets an integer numeral written
            // in a real context — e.g. `(- 2)` in `(= (* a a) (- 2))`, which the
            // SMT-LIB front end parses as `(to_real (- 2))` — reach the exact
            // real decider instead of the coercion-relaxation fall-through.
            Op::IntToReal if args.len() == 1 => collect_int(arena, args[0], memo),
            _ => None,
        },
        _ => None,
    }
}

/// Recursively collect an `Int`-sorted term into a single-variable rational
/// polynomial over `{+, −, ·, neg, IntConst, symbol}`, mirroring [`collect`].
///
/// This is only ever reached under a [`Op::IntToReal`] node, whose semantics
/// are the **exact** embedding ℤ ↪ ℝ. That embedding is a ring homomorphism
/// (`to_real(a+b)=to_real a+to_real b`, `to_real(a·b)=to_real a·to_real b`,
/// `to_real(-a)=-to_real a`, `to_real k = k`), so the collected polynomial
/// denotes the same real value as `(to_real t)` — the coercion is
/// value-preserving and the resulting constraint is semantically identical.
fn collect_int(arena: &TermArena, t: TermId, memo: &mut PolyMemo) -> Option<RatPoly> {
    if let Some(hit) = memo.get(&t) {
        return hit.clone();
    }
    let computed = collect_int_uncached(arena, t, memo);
    memo.insert(t, computed.clone());
    computed
}

fn collect_int_uncached(arena: &TermArena, t: TermId, memo: &mut PolyMemo) -> Option<RatPoly> {
    if arena.sort_of(t) != Sort::Int {
        return None;
    }
    match arena.node(t) {
        TermNode::IntConst(k) => Some(RatPoly::constant(Rational::integer(*k))),
        TermNode::Symbol(s) => Some(RatPoly::var_of(*s)),
        TermNode::App { op, args } => match op {
            Op::IntNeg if args.len() == 1 => collect_int(arena, args[0], memo)?.neg(),
            Op::IntAdd if args.len() == 2 => {
                let a = collect_int(arena, args[0], memo)?;
                let b = collect_int(arena, args[1], memo)?;
                a.add(&b)
            }
            Op::IntSub if args.len() == 2 => {
                let a = collect_int(arena, args[0], memo)?;
                let b = collect_int(arena, args[1], memo)?;
                a.sub(b)
            }
            Op::IntMul if args.len() == 2 => {
                let a = collect_int(arena, args[0], memo)?;
                let b = collect_int(arena, args[1], memo)?;
                a.mul(&b)
            }
            _ => None,
        },
        _ => None,
    }
}

// ============================================================================
// Multivariate decomposition (sound, bounded): linear-substitution fixpoint +
// connected-components of single-variable sub-systems.
// ============================================================================
//
// `decide_real_poly_constraint` routes here when the single-variable collector
// declines (typically: ≥ 2 distinct variables). We re-collect the whole query
// as **multivariate** polynomial comparisons, then reduce to single-variable
// sub-problems by two sound transformations:
//
//   1. **Linear-defined-variable substitution.** An equality atom that
//      isolates one variable `y` as `y = L(other vars)` (L linear, y-free) is
//      removed and `y := L` substituted (exact Rational arithmetic) into every
//      other atom. Iterated to a fixpoint, bounded by the variable count.
//
//   2. **Connected components.** After substitution the remaining atoms are
//      partitioned by variable-sharing. If *every* component mentions exactly
//      one variable, each is a single-variable system decided by the existing
//      machinery; the witnesses combine because the components are disjoint.
//
// Anything else — a component with ≥ 2 distinct variables (genuinely coupled),
// a non-polynomial atom, a degree/coefficient/overflow guard trip — DECLINES.
// Every `Sat` is replay-checked: the assembled full model is evaluated against
// **every** original assertion (rational vars through the ground evaluator;
// for an atom containing the single algebraic var, the rational vars are
// substituted into the atom polynomial and the residual single-variable
// polynomial's sign at the algebraic value is checked exactly via `sign_at`).

/// The substitution fixpoint is bounded by the number of distinct variables;
/// this is a hard ceiling guarding against any non-termination.
const MAX_SUBST_ITERS: usize = 256;

/// A monomial: a sorted product of `var^exp` factors (empty ⇒ the constant
/// monomial `1`). Stored as a `BTreeMap` for a canonical key.
type Monomial = BTreeMap<SymbolId, u32>;

/// A multivariate polynomial with **rational** coefficients: a canonical map
/// from monomial to nonzero coefficient. The empty map is the zero polynomial.
#[derive(Clone, Default)]
pub(crate) struct MultiPoly {
    terms: BTreeMap<MonoKey, Rational>,
}

/// An orderable key for a monomial (the `BTreeMap` of a monomial is not itself
/// `Ord` in a way we can nest; we serialize it to a sorted `Vec`).
type MonoKey = Vec<(SymbolId, u32)>;

fn mono_key(m: &Monomial) -> MonoKey {
    m.iter().map(|(&s, &e)| (s, e)).collect()
}

impl MultiPoly {
    fn zero() -> Self {
        MultiPoly {
            terms: BTreeMap::new(),
        }
    }

    fn constant(r: Rational) -> Self {
        let mut p = MultiPoly::zero();
        if !r.is_zero() {
            p.terms.insert(Vec::new(), r);
        }
        p
    }

    fn var(s: SymbolId) -> Self {
        let mut p = MultiPoly::zero();
        p.terms.insert(vec![(s, 1)], Rational::integer(1));
        p
    }

    /// Insert `coeff * monomial`, merging into any existing term and dropping a
    /// resulting zero coefficient. `None` on overflow.
    fn add_term(&mut self, key: MonoKey, coeff: Rational) -> Option<()> {
        if isolate_deadline_reached() {
            return None;
        }
        if coeff.is_zero() {
            return Some(());
        }
        match self.terms.get(&key).copied() {
            None => {
                self.terms.insert(key, coeff);
            }
            Some(existing) => {
                let sum = existing.checked_add(coeff)?;
                if sum.is_zero() {
                    self.terms.remove(&key);
                } else {
                    self.terms.insert(key, sum);
                }
            }
        }
        Some(())
    }

    fn add(&self, other: &Self) -> Option<Self> {
        let mut out = self.clone();
        for (k, &c) in &other.terms {
            out.add_term(k.clone(), c)?;
        }
        Some(out)
    }

    fn neg(&self) -> Option<Self> {
        let mut out = MultiPoly::zero();
        for (k, &c) in &self.terms {
            if isolate_deadline_reached() {
                return None;
            }
            out.terms.insert(k.clone(), c.checked_neg()?);
        }
        Some(out)
    }

    fn sub(&self, other: &Self) -> Option<Self> {
        self.add(&other.neg()?)
    }

    fn mul(&self, other: &Self) -> Option<Self> {
        let mut out = MultiPoly::zero();
        for (ka, &ca) in &self.terms {
            for (kb, &cb) in &other.terms {
                if isolate_deadline_reached() {
                    return None;
                }
                let coeff = ca.checked_mul(cb)?;
                let key = mul_mono(ka, kb)?;
                // Total-degree guard.
                if mono_total_degree(&key) > MAX_DEGREE {
                    return None;
                }
                out.add_term(key, coeff)?;
            }
        }
        Some(out)
    }

    /// The set of variables actually appearing (with nonzero exponent).
    pub(crate) fn vars(&self) -> BTreeSet<SymbolId> {
        let mut s = BTreeSet::new();
        for k in self.terms.keys() {
            for &(v, _) in k {
                s.insert(v);
            }
        }
        s
    }

    /// `Some(c)` when this polynomial has NO variables (it is the constant `c`,
    /// `0` for the zero polynomial); `None` when a variable appears. A no-variable
    /// polynomial has at most one term (the empty monomial), so the value is that
    /// term's coefficient. This is exact (the term was built by checked arithmetic).
    fn as_constant(&self) -> Option<Rational> {
        if self.vars().is_empty() {
            Some(
                self.terms
                    .values()
                    .next()
                    .copied()
                    .unwrap_or_else(Rational::zero),
            )
        } else {
            None
        }
    }

    pub(crate) fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    /// Substitute `var := repl` (a polynomial) into this polynomial. Each
    /// occurrence `var^e` is replaced by `repl^e`. `None` on overflow.
    fn substitute(&self, var: SymbolId, repl: &MultiPoly) -> Option<Self> {
        let mut out = MultiPoly::zero();
        for (key, &coeff) in &self.terms {
            if isolate_deadline_reached() {
                return None;
            }
            // Split the monomial into the `var^e` factor and the rest.
            let mut exp = 0u32;
            let mut rest: MonoKey = Vec::new();
            for &(v, e) in key {
                if v == var {
                    exp = e;
                } else {
                    rest.push((v, e));
                }
            }
            // term = coeff * rest * repl^exp.
            let mut factor = MultiPoly::constant(coeff);
            if !rest.is_empty() {
                let mut rp = MultiPoly::zero();
                rp.terms.insert(rest, Rational::integer(1));
                factor = factor.mul(&rp)?;
            }
            for _ in 0..exp {
                if isolate_deadline_reached() {
                    return None;
                }
                factor = factor.mul(repl)?;
            }
            out = out.add(&factor)?;
        }
        Some(out)
    }

    /// If this polynomial is **linear** and isolates one variable with **any**
    /// nonzero coefficient so that an equality `poly = 0` rearranges to
    /// `y = L(other vars)` with `L` linear and y-free, return `(y, L)`.
    ///
    /// The polynomial is `c0 + Σ cᵢ·vᵢ`. We require it linear (every monomial
    /// degree ≤ 1) and pick a variable `y` whose coefficient `cᵧ` is nonzero.
    /// Then `poly = 0` ⇒ `y = −(poly − cᵧ·y)/cᵧ`, so each remaining term is
    /// scaled by `−1/cᵧ` via **exact rational division** — e.g. `−3·x = 0`
    /// ⇒ `x = 0`, `2·x − 6 = 0` ⇒ `x = 3`, `a·x + L(rest) = 0` ⇒ `x = −L/a`.
    ///
    /// A `±1` coefficient is *preferred* when one exists (it keeps `L` integer,
    /// minimizing denominator growth in the substitution fixpoint), but is no
    /// longer required: any nonzero coefficient yields an exact definition,
    /// which closes the cases that algebraically collapse to linear/constant.
    fn as_linear_definition(&self) -> Option<(SymbolId, MultiPoly)> {
        // Reject any nonlinear monomial.
        for k in self.terms.keys() {
            if mono_total_degree(k) > 1 {
                return None;
            }
        }
        // Prefer a variable with coefficient ±1 (keeps `L` integer); otherwise
        // fall back to the first variable with ANY nonzero coefficient. Both
        // passes iterate the canonical `BTreeMap` order, so the choice is
        // deterministic.
        let mut chosen: Option<(SymbolId, Rational)> = None;
        for (k, &c) in &self.terms {
            if let [(v, 1)] = k.as_slice()
                && (c == Rational::integer(1) || c == Rational::integer(-1))
            {
                chosen = Some((*v, c));
                break;
            }
        }
        if chosen.is_none() {
            for (k, &c) in &self.terms {
                if let [(v, 1)] = k.as_slice()
                    && !c.is_zero()
                {
                    chosen = Some((*v, c));
                    break;
                }
            }
        }
        let (y, cy) = chosen?;
        // L = −(poly − cy·y) / cy. Build `poly` with the y-term removed, then
        // scale each surviving term by `−1/cy` (exact rational division).
        let scale = Rational::integer(-1).checked_div(cy)?; // −1/cy (cy ≠ 0)
        let mut l = MultiPoly::zero();
        for (k, &c) in &self.terms {
            if k.as_slice() == [(y, 1)] {
                continue;
            }
            let nc = c.checked_mul(scale)?;
            l.add_term(k.clone(), nc)?;
        }
        // `L` must be y-free (it is, by construction) and linear (it is).
        Some((y, l))
    }

    /// Isolate `var` from the equality `self = 0` when `var` occurs ONLY as the
    /// standalone linear monomial `[(var,1)]` (never `var²`, never `var·other`):
    /// returns `var = −(self − c·var)/c`, a polynomial in the OTHER variables that
    /// may be NONLINEAR — e.g. `i² − i − 2s = 0` ⟹ `s = (i²−i)/2`. Substituting the
    /// result into another equality is denotation-preserving over ℚ, so it soundly
    /// drives a polynomial-IDENTITY refutation (an unsat over ℚ ⊇ ℤ). `None` if
    /// `var` is absent, appears to degree > 1, or is multiplied by another variable.
    fn solve_for_var(&self, var: SymbolId) -> Option<MultiPoly> {
        let mut coeff: Option<Rational> = None;
        for k in self.terms.keys() {
            if k.iter().any(|(v, _)| *v == var) {
                if k.as_slice() != [(var, 1)] {
                    return None; // var², or var·(another var) ⇒ not cleanly isolable
                }
                coeff = self.terms.get(k).copied();
            }
        }
        let cy = coeff?; // var absent ⇒ None
        let scale = Rational::integer(-1).checked_div(cy)?; // −1/cy (cy ≠ 0)
        let mut l = MultiPoly::zero();
        for (k, &c) in &self.terms {
            if k.as_slice() == [(var, 1)] {
                continue;
            }
            l.add_term(k.clone(), c.checked_mul(scale)?)?;
        }
        Some(l)
    }

    /// A definition `y = L` for elimination: [`Self::as_linear_definition`] if it
    /// applies, else a [`Self::solve_for_var`] isolation of any standalone-linear
    /// variable (`L` may be nonlinear in the others). Deterministic (canonical
    /// variable order).
    fn as_solvable_definition(&self) -> Option<(SymbolId, MultiPoly)> {
        if let Some(def) = self.as_linear_definition() {
            return Some(def);
        }
        for v in self.vars() {
            if let Some(l) = self.solve_for_var(v) {
                return Some((v, l));
            }
        }
        None
    }

    /// Reduce a single-variable multivariate polynomial to the LSB-first integer
    /// polynomial layout the single-variable decider consumes. Requires exactly
    /// one variable. `None` on overflow / coefficient guard.
    fn to_single_var_integer_poly(&self, var: SymbolId) -> Option<Vec<i128>> {
        // Gather rational coefficients by exponent.
        let mut by_exp: BTreeMap<u32, Rational> = BTreeMap::new();
        let mut max_exp = 0u32;
        for (k, &c) in &self.terms {
            let exp = match k.as_slice() {
                [] => 0,
                [(v, e)] if *v == var => *e,
                _ => return None, // not single-variable in `var`
            };
            max_exp = max_exp.max(exp);
            let slot = by_exp.entry(exp).or_insert_with(Rational::zero);
            *slot = slot.checked_add(c)?;
        }
        if usize::try_from(max_exp).ok()? > MAX_DEGREE {
            return None;
        }
        let rat: Vec<Rational> = (0..=max_exp)
            .map(|e| by_exp.get(&e).copied().unwrap_or_else(Rational::zero))
            .collect();
        rat_coeffs_to_integer(&rat)
    }
}

/// Multiply two monomial keys, summing exponents. `None` on `u32` overflow.
fn mul_mono(a: &MonoKey, b: &MonoKey) -> Option<MonoKey> {
    let mut m: Monomial = BTreeMap::new();
    for &(v, e) in a.iter().chain(b.iter()) {
        let slot = m.entry(v).or_insert(0);
        *slot = slot.checked_add(e)?;
    }
    m.retain(|_, &mut e| e != 0);
    Some(mono_key(&m))
}

/// Total degree of a monomial key (sum of exponents).
fn mono_total_degree(k: &MonoKey) -> usize {
    k.iter().map(|&(_, e)| e as usize).sum()
}

/// Clear denominators of a LSB-first rational coefficient vector to an integer
/// polynomial (multiply by the positive LCM of denominators), mirroring
/// `RatPoly::to_integer_poly`. `None` on overflow / coefficient guard.
fn rat_coeffs_to_integer(coeffs: &[Rational]) -> Option<Vec<i128>> {
    let mut lcm = 1i128;
    for c in coeffs {
        lcm = lcm_i128(lcm, c.denominator())?;
    }
    let mut out = Vec::with_capacity(coeffs.len());
    for c in coeffs {
        let scaled = c.numerator().checked_mul(lcm)?;
        if scaled % c.denominator() != 0 {
            return None;
        }
        let v = scaled / c.denominator();
        if v.checked_abs()? >= MAX_ABS_COEFF {
            return None;
        }
        out.push(v);
    }
    while out.len() > 1 && *out.last().unwrap() == 0 {
        out.pop();
    }
    Some(out)
}

/// A multivariate atomic comparison `poly(vars) ⋈ 0`.
struct MultiAtom {
    cmp: Cmp,
    poly: MultiPoly,
}

/// Drive the sound multivariate decomposition. Returns `Some(Sat/Unsat)` only
/// when the query reduces (via linear substitution + single-variable
/// components) to a decision whose full model replays against every original
/// assertion; `None` declines on any coupling / nonlinear-multivariate /
/// non-polynomial / overflow shape.
/// Decide and strip the CONSTANT atoms of a multivariate conjunction. An atom
/// whose polynomial has no variables (e.g. a polynomial identity like
/// `(x+y)² − (x²+2xy+y²)` collapses to `0`) is a constant comparison `c ⋈ 0`: a
/// FALSE one (`0 ≠ 0`, `0 < 0`, …) makes the whole conjunction UNSAT — this is
/// what *proves* a polynomial identity (its negation reduces to `0 ≠ 0`); a TRUE
/// one (`0 = 0`, `0 ≤ 0`, …) is dropped as satisfied. Exact (the constant is
/// exact) and bypasses the abstraction search entirely.
///
/// Returns `Ok(nonconstant_atoms)` for the surviving variable-bearing atoms, or
/// `Err(verdict)` to short-circuit: `Err(Some(Unsat))` for a false constant, and
/// `Err(None)` (decline) when every atom was a satisfied constant (leave the
/// variable-free sat to the existing arithmetic path).
fn fold_constant_atoms(atoms: Vec<MultiAtom>) -> Result<Vec<MultiAtom>, Option<CheckResult>> {
    let mut nonconstant: Vec<MultiAtom> = Vec::with_capacity(atoms.len());
    for atom in atoms {
        if let Some(c) = atom.poly.as_constant() {
            if !sign_satisfies(atom.cmp, Sign::of_rational(c)) {
                return Err(Some(CheckResult::Unsat));
            }
            // true constant ⇒ satisfied, drop it.
        } else {
            nonconstant.push(atom);
        }
    }
    if nonconstant.is_empty() {
        return Err(None);
    }
    Ok(nonconstant)
}

#[allow(clippy::too_many_lines)] // coherent multivariate-CAD routine; deadline polls added (#84)
fn decompose_multivariate(
    arena: &TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
) -> Option<CheckResult> {
    if isolate_deadline_reached() {
        return None; // #85: bail the multivariate CAD on wall-clock timeout
    }
    // 1. Re-collect every assertion as a multivariate comparison.
    let mut atoms: Vec<MultiAtom> = Vec::new();
    for &a in assertions {
        // ADR-2110: the exact decider takes a CONJUNCTION of polynomial
        // comparisons and nothing else, so one `or` anywhere in the query
        // ends it here -- before any projection, cell or root isolation. That
        // is a different fact from "the decomposition tried and could not
        // finish", and until this note both printed `not-applicable`.
        note(
            CadDecline::NonConjunctive,
            collect_multi_conjuncts(arena, a, &mut atoms),
        )?;
    }
    if atoms.is_empty() {
        return None;
    }
    // Every Real symbol appearing in the ORIGINAL assertion *terms* (not the
    // normalized polynomials). A variable can vanish from the normalized form yet
    // still occur in the raw term the replay evaluator reads — e.g.
    // `−2xy + 2xy + x = 0` normalizes to `x`, but `y` remains a symbol of the
    // original equality, and the ground evaluator needs every symbol bound. Such a
    // variable is genuinely unconstrained (its coefficient cancelled), so binding it
    // to `0` before replay (step 4a') yields a concrete, evaluator-checkable witness.
    let all_original_vars = real_symbols_of(arena, assertions);
    // Degree-2 SOS/PSD refutation (sound, possibly incomplete): a single STRICT
    // inequality atom whose quadratic form is globally one-signed refutes the
    // conjunction everywhere ⇒ `Unsat`. See `sos_refute_multivariate`.
    if let Some(verdict) = sos_refute_multivariate(&atoms) {
        return Some(verdict);
    }
    // Decide CONSTANT atoms directly (see `fold_constant_atoms`): a false constant
    // comparison ⇒ Unsat; a true one is dropped; an all-constant query declines.
    atoms = match fold_constant_atoms(atoms) {
        Ok(rest) => rest,
        Err(verdict) => return verdict,
    };
    // Require at least one variable in the NORMALIZED atoms. We reach
    // `decompose_multivariate` only after the single-variable collector declined
    // (`decide_real_poly_constraint`'s else branch) — typically because a *raw*
    // term mentions a second variable. After normalization that variable may
    // CANCEL, leaving a genuinely single-variable system (e.g. the single atom
    // `−2xy + 2xy + x = 0` collapses to `x = 0`, with `y` free). Such a system is
    // ours to decide — the single-var collector never saw the normalized form — so
    // we no longer decline at one variable; the component decision handles the live
    // variable and the free-variable binding (step 4a') handles any cancelled one.
    // (Zero variables means every atom folded to a constant, already handled by
    // `fold_constant_atoms` above, so this guard only rejects the empty residue.)
    let all_vars: BTreeSet<SymbolId> = atoms.iter().flat_map(|a| a.poly.vars()).collect();
    if all_vars.is_empty() {
        return None;
    }

    // 2. Substitution fixpoint. `subst[y] = L` records each eliminated variable's
    //    definition (in terms of the *remaining* variables at elimination time;
    //    back-substitution at the end resolves these to concrete values).
    let mut subst: Vec<(SymbolId, MultiPoly)> = Vec::new();
    for _ in 0..MAX_SUBST_ITERS {
        if deadline_reached(deadline) {
            return Some(cad_timeout_unknown());
        }
        // Find an equality atom that defines a variable linearly.
        let mut found: Option<(usize, SymbolId, MultiPoly)> = None;
        for (i, atom) in atoms.iter().enumerate() {
            if matches!(atom.cmp, Cmp::Eq)
                && let Some((y, l)) = atom.poly.as_linear_definition()
            {
                found = Some((i, y, l));
                break;
            }
        }
        let Some((idx, y, l)) = found else { break };
        // Substitute `y := L` into every *other* atom; drop the defining atom.
        let mut next: Vec<MultiAtom> = Vec::with_capacity(atoms.len() - 1);
        for (i, atom) in atoms.iter().enumerate() {
            if i == idx {
                continue;
            }
            let poly = atom.poly.substitute(y, &l)?;
            next.push(MultiAtom {
                cmp: atom.cmp,
                poly,
            });
        }
        atoms = next;
        // Also rewrite earlier definitions that referenced `y` (so back-subst is
        // independent of evaluation order).
        for (_, def) in &mut subst {
            *def = def.substitute(y, &l)?;
        }
        subst.push((y, l));
        if atoms.is_empty() {
            break;
        }
    }

    // 3. Connected components over the remaining (post-substitution) atoms. A
    //    constant atom (no vars) is checked directly: false ⇒ Unsat, true ⇒ drop.
    let mut live: Vec<&MultiAtom> = Vec::new();
    for atom in &atoms {
        if atom.poly.vars().is_empty() {
            // Constant comparison: evaluate its sign exactly.
            let c = atom.poly.terms.get(&Vec::new()).copied();
            let val = c.unwrap_or_else(Rational::zero);
            let s = Sign::of_rational(val);
            if !sign_satisfies(atom.cmp, s) {
                return Some(CheckResult::Unsat);
            }
            // Tautology — contributes nothing.
        } else {
            live.push(atom);
        }
    }

    // Partition `live` atoms into connected components by shared variables.
    let components = connected_components(&live);

    // Decide each component (single-variable by the sign-cell decider, or a
    // two-variable coupled component by resultant elimination), assembling the
    // model. Any in-component `Unsat`/`Unknown` short-circuits the whole query.
    let mut model = Model::new();
    for comp in &components {
        if deadline_reached(deadline) {
            return Some(cad_timeout_unknown());
        }
        match decide_component(comp)? {
            ComponentOutcome::Unsat => return Some(CheckResult::Unsat),
            ComponentOutcome::Unknown => {
                // Sound short-circuit (resultant slice committed but could not
                // certify): return `Unknown` rather than decline into a possibly
                // non-terminating NRA re-derivation of the same coupled system.
                return Some(CheckResult::Unknown(UnknownReason {
                    kind: UnknownKind::Incomplete,
                    detail: "nra: 2-variable resultant elimination could not certify \
                             (algebraic-x lift or inequality region)"
                        .to_string(),
                }));
            }
            ComponentOutcome::Sat(bindings) => {
                for (v, val) in bindings {
                    model.set(v, val);
                }
            }
        }
    }

    // 4. Back-substitute eliminated variables (reverse order). Each `y = L` with
    //    L in already-resolved variables; evaluate L under the current model.
    for (y, l) in subst.iter().rev() {
        let v = eval_multipoly_under_model(l, &model)?;
        model.set(*y, v);
    }

    // 4a'. Bind any ORIGINAL variable left free (never entered a component nor a
    //      back-substitution — e.g. `y` once `x = 0` collapses `−3xy − x = 0` to
    //      `0 = 0`) to `0`. It is genuinely unconstrained, so any value works; `0`
    //      gives a concrete witness for the evaluator-backed replay below. Sound:
    //      the choice is replay-checked against every original assertion.
    for v in &all_original_vars {
        if model.get(*v).is_none() {
            model.set(*v, Value::Real(Rational::zero()));
        }
    }

    // 4b. Coarsen every algebraic model value to a small-denominator isolating
    //     interval (value-preserving — same root), so the witness replays under the
    //     independent ground evaluator. See [`coarsen_model_algebraics`].
    coarsen_model_algebraics(&mut model);

    // 5. Replay-check the full model against EVERY original assertion. The
    //    eliminated-variable definitions (`subst`) are applied back into each atom
    //    first, so a linear *defining* equation (which couples two algebraic vars,
    //    e.g. `y = −x` with both ±√2) collapses to an identity in the surviving
    //    component variable rather than needing algebraic field arithmetic.
    if !replay_multivariate(arena, assertions, &model, &subst) {
        return None;
    }
    Some(CheckResult::Sat(model))
}

// ============================================================================
// Two-variable resultant elimination (sound, bounded coupled-system slice).
// ============================================================================
//
// A connected component with **exactly two** variables {x, y} that is genuinely
// coupled (the substitution fixpoint already failed to break it). If at least
// two of its atoms are **equalities** `p(x,y)=0`, `q(x,y)=0` that both genuinely
// mention the eliminated variable, we eliminate one variable by the **Sylvester
// resultant** `Res_y(p, q)` — a univariate integer polynomial in x whose real
// roots are *exactly* the x-coordinates at which p and q share a y-root. Thus the
// isolated real roots of the resultant are an **exhaustive** set of x-candidates
// for the common solutions of the two equalities.
//
// Pipeline: **eliminate** (Sylvester determinant over `Rational`, overflow →
// decline) → **isolate** the resultant's real x-roots (reusing `isolate_roots`)
// → **lift** each *rational* x-candidate α by substituting x:=α into p and q
// (exact rational coefficients in y) and finding a common y-root (rational or a
// single algebraic number) → **replay-check** the full (x,y) model against EVERY
// original assertion.
//
// Soundness:
// - The resultant is exact (Sylvester determinant over `Rational`; any overflow
//   declines). `Res_y(p,q)(α) = 0 ⟺ p(α,·)` and `q(α,·)` share a y-root, so the
//   x-candidates miss no common solution of the two equalities.
// - Every `Sat` is replay-checked against all original assertions, so a spurious
//   candidate fails replay → never a wrong `Sat`.
// - `Unsat` is claimed **only** when the candidate enumeration is provably
//   exhaustive for the constraint shape: every atom in the component is an
//   equality (no inequality region could escape the common-root set) AND every
//   resultant root is rational (so the lift is complete). A real x-root that is
//   algebraic, or any inequality in the component, makes the enumeration possibly
//   incomplete ⇒ we **decline** rather than risk a wrong `Unsat`.
//   - The one exact exception: if the resultant has **no** real root at all, the
//     two equalities have no common real solution ⇒ the whole system is `Unsat`,
//     regardless of any inequalities (an empty equality variety stays empty).
// - No floating point; the Sylvester matrix is a fixed determinant and isolation
//   is bounded.

/// The outcome of deciding one connected component of the multivariate query.
enum ComponentOutcome {
    /// The component is unsatisfiable ⇒ the whole query is `Unsat`.
    Unsat,
    /// The component is satisfiable; these bindings extend the shared model.
    Sat(Vec<(SymbolId, Value)>),
    /// Sound short-circuit to `Unknown` (a committed-but-uncertifiable 2-var
    /// resultant component).
    Unknown,
}

/// Decide one connected component: a single-variable component via the sign-cell
/// decider, a two-variable coupled component via resultant elimination, anything
/// larger (≥ 3 vars) declines (`None`). The bindings it returns must still be
/// replay-checked against the full original query by the caller.
fn decide_component(comp: &[&MultiAtom]) -> Option<ComponentOutcome> {
    let comp_vars: BTreeSet<SymbolId> = comp.iter().flat_map(|a| a.poly.vars()).collect();
    if comp_vars.len() == 2 {
        // Two coupled variables: the resultant-elimination slice (≥ 2 equalities ⇒
        // eliminate one variable, isolate x-candidates, lift to y, replay-check).
        return Some(match decide_two_var_component(comp, &comp_vars)? {
            TwoVarVerdict::Unsat => ComponentOutcome::Unsat,
            TwoVarVerdict::Sat(b) => ComponentOutcome::Sat(b),
            TwoVarVerdict::Unknown => ComponentOutcome::Unknown,
        });
    }
    if comp_vars.len() >= 3 {
        // ≥ 3 distinct variables that share a constraint ⇒ genuinely coupled. The
        // ALL-STRICT case is decided by the recursive N-variable cylindrical
        // decomposition (the solution set is open ⇒ rational interior samples of
        // open cells suffice at every recursion level). A definitive verdict wins;
        // any completeness doubt declines (`None`), as does any non-strict atom.
        if comp
            .iter()
            .all(|a| matches!(a.cmp, Cmp::Lt | Cmp::Gt | Cmp::Ne))
            && let Some(verdict) = decide_strict_cad_nvar(comp, &comp_vars)
        {
            return Some(match verdict {
                TwoVarVerdict::Unsat => ComponentOutcome::Unsat,
                TwoVarVerdict::Sat(b) => ComponentOutcome::Sat(b),
                TwoVarVerdict::Unknown => ComponentOutcome::Unknown,
            });
        }
        // A MIXED / NON-STRICT (at least one `=`/`≤`/`≥`) ≥3-var component is decided
        // by the recursive non-strict cylindrical decomposition, which samples both
        // the open cells AND the RATIONAL critical 0-cells at every level (a non-strict
        // solution can live exactly on a boundary section). A definitive verdict wins;
        // any completeness doubt — esp. an ALGEBRAIC critical value — declines (`None`)
        // to the outer engine, never a wrong verdict. See [`decide_nonstrict_cad_nvar`].
        if comp
            .iter()
            .any(|a| matches!(a.cmp, Cmp::Eq | Cmp::Le | Cmp::Ge))
        {
            // First the (faster) rational-critical decomposition; if it declines
            // (Unknown) — typically because some critical value is ALGEBRAIC — fall
            // back to the algebraic-capable decomposition, which DECIDES algebraic
            // critical coordinates via the `Res(min-poly, p)` elimination + exact
            // field arithmetic. The fallback can only upgrade Unknown→{Sat,Unsat}; it
            // is never consulted once the rational path returns a definite verdict, so
            // it can never flip an existing sat/unsat.
            if let Some(verdict) = decide_nonstrict_cad_nvar(comp, &comp_vars)
                .or_else(|| decide_nonstrict_cad_nvar_algebraic(comp, &comp_vars))
            {
                return Some(match verdict {
                    TwoVarVerdict::Unsat => ComponentOutcome::Unsat,
                    TwoVarVerdict::Sat(b) => ComponentOutcome::Sat(b),
                    TwoVarVerdict::Unknown => ComponentOutcome::Unknown,
                });
            }
        }
        // Any decline is left to the outer engine.
        return None;
    }
    if comp_vars.len() != 1 {
        return None;
    }
    let var = *comp_vars.iter().next().unwrap();
    // Convert this component's atoms to single-variable integer polynomials.
    let mut single_atoms: Vec<Atom> = Vec::with_capacity(comp.len());
    for atom in comp {
        let poly = atom.poly.to_single_var_integer_poly(var)?;
        if poly.len() <= 1 {
            // Degenerate (became constant after substitution): a single-variable
            // component should retain its variable; decline to stay safe.
            return None;
        }
        single_atoms.push(Atom {
            cmp: atom.cmp,
            poly,
        });
    }
    Some(match decide_system_value(&single_atoms)? {
        SystemVerdict::Unsat => ComponentOutcome::Unsat,
        SystemVerdict::Sat(v) => ComponentOutcome::Sat(vec![(var, v)]),
    })
}

/// The verdict of the two-variable resultant slice for one connected component.
enum TwoVarVerdict {
    /// The component is unsatisfiable (exhaustively, for its shape).
    Unsat,
    /// The component is satisfiable; bind these variables in the shared model.
    /// (Replay against the full original query happens once at the end.)
    Sat(Vec<(SymbolId, Value)>),
    /// Could not certify Sat or Unsat (an algebraic-x lift, or a real common root
    /// the inequalities could not be replay-confirmed against). A **sound**
    /// `Unknown` short-circuit: we have *committed* to the resultant slice
    /// (a ≥ 2-equality coupled component) and resolved the elimination, so handing
    /// the same nonlinear system to the outer NRA layer would only risk a
    /// (potentially non-terminating) re-derivation of the same indeterminacy.
    Unknown,
}

/// The outcome of lifting one x-candidate to a (keep, elim) witness.
enum LiftOutcome {
    /// A full-component-satisfying binding (replay-checked against every atom).
    Found(Vec<(SymbolId, Value)>),
    /// This x-candidate has no satisfying common y (sound — search continues).
    None,
    /// The lift could not be completed exactly (overflow): the candidate can be
    /// neither ruled in nor ruled out, so no `Unsat` may be claimed from it.
    Overflow,
}

/// Hard ceiling on the Sylvester matrix dimension (= `deg_y(p) + deg_y(q)`). The
/// determinant is now computed by exact evaluation–interpolation (`O(D · dim³)`
/// over the polynomial ring, in [`axeyum_ir::poly`]), NOT factorial Leibniz
/// expansion, so the dimension is no longer factorially constrained. The cap
/// stays a bounded-cost guard (and the underlying `i128` arithmetic still declines
/// gracefully on overflow); raised from 6 to 24 so higher-degree coupled systems
/// decide instead of declining, while a genuinely huge input still declines fast.
const MAX_SYLVESTER_DIM: usize = 24;

/// Decide a 2-variable coupled component by resultant elimination. Returns
/// `Some(verdict)` only for the in-scope shape (≥ 2 equalities, rational-x lifts,
/// replay-confirmed); `None` declines (region-only, algebraic-x lift, overflow,
/// no eliminable equality pair, any doubt).
fn decide_two_var_component(
    comp: &[&MultiAtom],
    comp_vars: &BTreeSet<SymbolId>,
) -> Option<TwoVarVerdict> {
    debug_assert_eq!(comp_vars.len(), 2);
    let mut vit = comp_vars.iter();
    let v0 = *vit.next().unwrap();
    let v1 = *vit.next().unwrap();

    // ALL-STRICT-inequality component (every atom `<`, `>`, or `≠`): the solution
    // set is OPEN in ℝ², so a complete cylindrical decomposition with one RATIONAL
    // interior sample per open x-cell decides it exactly (Sat with a rational
    // witness, or an exhaustive Unsat). See [`decide_strict_cad_two_var`]. A
    // definitive verdict wins; a decline falls through to the equality path below
    // (which itself declines for an inequality-only component).
    if comp
        .iter()
        .all(|a| matches!(a.cmp, Cmp::Lt | Cmp::Gt | Cmp::Ne))
        && let Some(verdict) = decide_strict_cad_two_var(comp, v0, v1)
    {
        return Some(verdict);
    }

    // MIXED / NON-STRICT component (at least one `=`/`≤`/`≥` atom, NOT all-equality):
    // a complete cylindrical decomposition that samples BOTH the open `keep`-cell
    // interiors AND each RATIONAL critical `keep`-value (the 0-cells where a
    // non-strict atom may hold on a boundary) decides it exactly — provided every
    // critical `keep`-value is rational (else it declines this orientation, trying
    // the other axis, then the outer layer). See [`decide_nonstrict_cad_two_var`]. A
    // definitive verdict wins; a decline falls through to the equality/resultant path
    // below. An ALL-EQUALITY component is left to the grid lift (its regression
    // anchor) — it is excluded here.
    let has_nonstrict = comp
        .iter()
        .any(|a| matches!(a.cmp, Cmp::Eq | Cmp::Le | Cmp::Ge));
    let all_eq = comp.iter().all(|a| matches!(a.cmp, Cmp::Eq));
    if has_nonstrict
        && !all_eq
        && let Some(verdict) = decide_nonstrict_cad_two_var(comp, v0, v1)
    {
        return Some(verdict);
    }

    // Gather the equality atoms of this component.
    let equalities: Vec<&MultiPoly> = comp
        .iter()
        .filter(|a| matches!(a.cmp, Cmp::Eq))
        .map(|a| &a.poly)
        .collect();
    if equalities.len() < 2 {
        // No eliminable equality pair (e.g. a region-only inequality system like
        // `x*y > 1 ∧ x > 0`): the satisfying set can be a 2-D region a resultant
        // cannot certify. Decline — the outer engine may still decide it.
        return None;
    }

    // Whether *every* atom in the component is an equality (no inequality region
    // can escape the common-root enumeration ⇒ a complete `Unsat` is possible).
    let all_equalities = comp.iter().all(|a| matches!(a.cmp, Cmp::Eq));

    // ALGEBRAIC (α, β) grid lift (the CAD/nlsat ladder, step 3). For an
    // all-equality component, decide via the grid `x-candidates × y-candidates`
    // (each axis's complete real-root candidate set, from a univariate equality or
    // a resultant) tested by exact field arithmetic — this resolves ALGEBRAIC
    // coordinates that the rational-only per-orientation lift below declines on. A
    // definitive verdict wins immediately; a decline falls through to the existing
    // path (which also handles the non-grid shapes). See `decide_grid_two_var`.
    if all_equalities
        && let Some(verdict) = decide_grid_two_var(comp, v0, v1, &equalities, all_equalities)
    {
        return Some(verdict);
    }

    // Try eliminating each variable. A definitive verdict (Sat / Unsat) from
    // either orientation wins immediately; otherwise we keep the weakest sound
    // outcome (`Unknown` if a resultant was computed but could not be certified;
    // `None`/decline if no orientation even had an eliminable pair).
    let mut soft: Option<TwoVarVerdict> = None;
    for &(elim, keep) in &[(v1, v0), (v0, v1)] {
        // Pick two equalities that both have positive degree in `elim` (so the
        // Sylvester matrix is well-formed and the elimination is meaningful).
        let mut pair: Option<(&MultiPoly, &MultiPoly)> = None;
        'outer: for i in 0..equalities.len() {
            if degree_in(equalities[i], elim) == 0 {
                continue;
            }
            for &q in equalities.iter().skip(i + 1) {
                if degree_in(q, elim) == 0 {
                    continue;
                }
                pair = Some((equalities[i], q));
                break 'outer;
            }
        }
        let Some((p, q)) = pair else { continue };

        // Eliminate `elim` → a univariate integer polynomial in `keep`.
        let Some(res_int) = resultant_univariate(p, q, elim, keep) else {
            // Overflow, dimension cap, or a degenerate (identically-zero)
            // resultant: this orientation cannot certify ⇒ remember `Unknown`,
            // try the other orientation.
            soft = Some(TwoVarVerdict::Unknown);
            continue;
        };
        if res_int.len() <= 1 {
            // The resultant collapsed to a constant. A *nonzero* constant means the
            // two equalities share no common root anywhere ⇒ Unsat. A zero constant
            // (every coefficient vanished) means a non-trivial common factor /
            // shared curve — we cannot enumerate that finitely ⇒ `Unknown`.
            if res_int.first().copied().unwrap_or(0) != 0 {
                return Some(TwoVarVerdict::Unsat);
            }
            soft = Some(TwoVarVerdict::Unknown);
            continue;
        }

        // Isolate the real x-roots of the resultant. These keep-variable values are
        // EXHAUSTIVE for the common (keep, elim) solutions of the two equalities.
        let Some(roots) = isolate_roots(&res_int) else {
            soft = Some(TwoVarVerdict::Unknown);
            continue;
        };

        if roots.is_empty() {
            // No real common x ⇒ the two equalities have no common real solution ⇒
            // the whole system is Unsat (exact: an empty equality variety stays
            // empty under any additional constraint).
            return Some(TwoVarVerdict::Unsat);
        }

        // Lift each candidate. We require RATIONAL x-candidates: an algebraic α
        // would make the substituted y-coefficients algebraic (field arithmetic,
        // deferred ⇒ skip that candidate). Track whether every candidate was a
        // clean rational lift, which is required to claim a complete `Unsat`.
        let mut all_rational_x = true;
        let mut lift_overflow = false;
        for root in &roots {
            let Root::Rational(alpha) = root else {
                all_rational_x = false;
                continue;
            };
            // Substitute keep := α into p and q ⇒ univariate polys in `elim`.
            match lift_candidate(comp, *alpha, keep, elim, p, q) {
                LiftOutcome::Found(bindings) => return Some(TwoVarVerdict::Sat(bindings)),
                LiftOutcome::None => {}
                LiftOutcome::Overflow => {
                    // Cannot rule the candidate in or out.
                    lift_overflow = true;
                }
            }
        }

        // No candidate produced a full-component-satisfying (keep, elim). This is a
        // complete enumeration ⇒ Unsat **only** when (a) the component is all
        // equalities (no inequality region can hide a solution outside the common
        // roots), (b) every x-candidate was a clean rational lift (no algebraic α
        // was skipped), and (c) no lift overflowed. Otherwise the enumeration is
        // not provably exhaustive ⇒ a sound `Unknown` short-circuit.
        if all_equalities && all_rational_x && !lift_overflow {
            return Some(TwoVarVerdict::Unsat);
        }
        soft = Some(TwoVarVerdict::Unknown);
    }

    // Either an orientation computed a resultant but could not certify (`soft`
    // holds `Unknown`), or no orientation even had an eliminable equality pair
    // (`soft` is `None` ⇒ decline back to the outer engine).
    soft
}

// ============================================================================
// Complete CAD for an ALL-STRICT-inequality 2-variable component
// (the CAD/nlsat ladder, step 3 — strict-only slice).
// ============================================================================
//
// Scope: a connected 2-variable component {x, y} in which EVERY atom is a STRICT
// inequality (`<`, `>`, or `≠`). (A component with any `=`/`≤`/`≥` is OUT of
// scope here — equalities go to the grid lift, and a mixed/non-strict component
// is left to the outer layer; this routine is only entered when all atoms are
// strict, and otherwise declines.)
//
// Why one RATIONAL interior sample per open x-cell is EXHAUSTIVE (soundness +
// completeness of both Sat and Unsat):
//
//   The solution set `S ⊆ ℝ²` of a conjunction of STRICT inequalities is OPEN:
//   each `pᵢ(x,y) < 0` / `> 0` / `≠ 0` defines an open set, and a finite
//   intersection of open sets is open. So if `S ≠ ∅` it contains an open ball,
//   hence an open box `(a,b) × (c,d) ⊆ S`. Its projection to the x-axis is the
//   open interval `(a,b)`.
//
//   PROJECTION (sign-invariance): let `Proj` be the univariate-in-x polynomials
//   — for each `p ∈ P`: its leading coefficient in y `lc_y(p)`, its discriminant
//   in y `disc_y(p) = Res_y(p, ∂p/∂y)`, and for every pair `p ≠ q` the resultant
//   `Res_y(p, q)`. Off the real zeros `α₁ < … < α_k` of `Proj` (the "critical"
//   x-values), the number and the y-order of the real y-roots of every `p ∈ P`
//   are CONSTANT (McCallum/Collins sign-invariance over a sign-invariant section:
//   lc_y ≠ 0 keeps deg_y(p) fixed, disc_y ≠ 0 keeps p's y-roots simple and
//   distinct, and Res_y(p,q) ≠ 0 keeps p and q from sharing a y-root). Hence on
//   each open x-cell `(αᵢ, αᵢ₊₁)` (and the two unbounded tails) the truth of the
//   whole strict system, as a function of y, is the SAME at every x in the cell.
//   Therefore the system is satisfiable over an open x-cell `C` iff it is
//   satisfiable at ANY single `x* ∈ C` — and because `S` is open and (if
//   nonempty) projects onto an open interval, that open interval is a union of
//   whole open x-cells, so some open x-cell carries a solution iff `S ≠ ∅`.
//
//   RATIONAL SAMPLES: a rational strictly between two consecutive critical
//   x-values (resp. below the least / above the greatest, and `0` when there are
//   none) is an interior point of an open x-cell. Choosing it RATIONAL is exact
//   (`cell_samples`, refined midpoints of disjoint isolating intervals), so the
//   substitution `x := x*` yields a conjunction of single-variable STRICT
//   constraints in y with RATIONAL coefficients — decided COMPLETELY by
//   [`decide_system_value`] (the sign-cell decider) with NO algebraic-coordinate
//   substitution.
//
//   VERDICTS:
//     • SAT — some x-sample's y-system is `Sat(y*)` ⇒ the component is Sat with
//       the binding `(x→x*, y→y*)` (the caller replay-checks the full model
//       against the ORIGINAL assertions). The sample is interior to an open
//       x-cell, so no solution hides only on a measure-zero critical x.
//     • UNSAT — EVERY open x-cell's y-system returns a definite Unsat (none
//       Unknown) ⇒ the component is Unsat, COMPLETE by the open-cell argument: a
//       strict solution would lie in an open box whose x-projection meets some
//       sampled open cell, contradicting that cell's Unsat.
//
// We DECLINE (`None`) on ANY completeness doubt: an empty/degenerate projection
// (a `p` constant in y, so its critical x-set is not captured), an incomplete
// root isolation, an unresolved sample separation, a per-cell `decide_system_value`
// that returns `None` (Unknown), or the cell cap. A sound `Unknown` always beats
// a wrong verdict; we never claim Unsat with a gap, nor Sat without a replayable
// witness.

/// Hard ceiling on the number of critical x-values (and hence open x-cells +1)
/// the strict-CAD enumerates; beyond it we decline (bounded — no OOM / hang).
const MAX_CAD_CELLS: usize = 256;

/// Decide an ALL-STRICT-inequality 2-variable component `comp` (variables
/// `v0`=x, `v1`=y; every atom `<`, `>`, or `≠`) by a complete cylindrical
/// decomposition: project onto x (sign-invariant set), isolate the critical
/// x-values, sample ONE rational interior point per open x-cell, and decide each
/// cell's rational-coefficient univariate-in-y strict system.
///
/// Returns `Some(Sat(bindings))` / `Some(Unsat)` when the decomposition is
/// provably complete, or `None` to DECLINE (any projection/isolation/sample/cell
/// indeterminacy, or the cell cap) — never a wrong verdict. Sat bindings are
/// replay-checked against the original query by the caller.
fn decide_strict_cad_two_var(
    comp: &[&MultiAtom],
    v0: SymbolId,
    v1: SymbolId,
) -> Option<TwoVarVerdict> {
    // The component must genuinely have both variables (a degenerate single-var
    // component is decided elsewhere); guard so the projection is meaningful.
    debug_assert!(
        comp.iter()
            .all(|a| matches!(a.cmp, Cmp::Lt | Cmp::Gt | Cmp::Ne))
    );

    // 1. The distinct constraint polynomials `P`, coprime-split so a shared factor
    //    does not make a pairwise resultant vanish and force a decline (the split
    //    preserves the cell arrangement and every atom's per-cell sign; the atoms are
    //    still evaluated on their ORIGINAL polynomials). See [`coprime_split`].
    let owned: Vec<MultiPoly> = comp.iter().map(|a| a.poly.clone()).collect();
    let split = coprime_split(&owned);
    let polys: Vec<&MultiPoly> = split.iter().collect();
    if polys.is_empty() {
        return None;
    }

    // 2. Try eliminating y (project onto x) AND eliminating x (project onto y),
    //    deciding along whichever axis yields a complete, in-bounds decomposition.
    //    Both orientations are sound and complete by the same open-cell argument
    //    (x and y are symmetric); trying both rescues a shape where one axis hits
    //    a `p` constant in the eliminated variable (degenerate projection ⇒ that
    //    orientation declines) while the other is clean.
    for &(elim, keep) in &[(v1, v0), (v0, v1)] {
        if let Some(v) = strict_cad_along(comp, &polys, elim, keep) {
            return Some(v);
        }
    }
    None
}

/// Project one variable from a two-variable polynomial set and return the
/// sorted, deduplicated critical values on the retained axis. The projection
/// contains each leading coefficient and discriminant in `elim`, every pairwise
/// resultant, and each polynomial that is constant in `elim` but varies in
/// `keep`. A vanished discriminant/resultant or any incomplete exact operation
/// declines.
///
/// This helper deliberately owns neither deadline policy nor cell sampling.
/// [`strict_cad_along`] retains its explicit entry poll, while the non-strict
/// caller retains its existing polling behavior; their open/section coverage
/// also remains separate.
fn two_var_critical_roots(
    polys: &[&MultiPoly],
    elim: SymbolId,
    keep: SymbolId,
) -> Option<Vec<Root>> {
    let mut proj: Vec<Vec<i128>> = Vec::new();
    for p in polys {
        if degree_in(p, elim) == 0 {
            // An elim-independent zero is still a critical locus on `keep`.
            let ipoly = p.to_single_var_integer_poly(keep)?;
            if ipoly.len() > 1 {
                proj.push(ipoly);
            }
            continue;
        }

        let pc = poly_in_elim_over_keep(p, elim, keep)?;
        let lead = pc.last()?;
        let ip = rat_coeffs_to_integer(lead)?;
        if ip.len() > 1 {
            proj.push(ip);
        }

        let dp = derivative_in(p, elim)?;
        if degree_in(&dp, elim) != 0 {
            let disc = resultant_univariate(p, &dp, elim, keep)?;
            if disc.len() > 1 {
                proj.push(disc);
            } else if disc.first().copied().unwrap_or(0) == 0 {
                return None;
            }
        }
    }

    for i in 0..polys.len() {
        for j in (i + 1)..polys.len() {
            if degree_in(polys[i], elim) == 0 || degree_in(polys[j], elim) == 0 {
                continue;
            }
            let res = resultant_univariate(polys[i], polys[j], elim, keep)?;
            if res.len() > 1 {
                proj.push(res);
            } else if res.first().copied().unwrap_or(0) == 0 {
                return None;
            }
        }
    }

    let mut roots: Vec<Root> = Vec::new();
    for pp in &proj {
        roots.extend(isolate_roots(pp)?);
    }
    let crit = dedup_sorted_roots(&roots)?;
    if crit.len() > MAX_CAD_CELLS {
        return None;
    }
    Some(crit)
}

/// One orientation of [`decide_strict_cad_two_var`]: eliminate `elim`, sample the
/// open `keep`-cells, decide each cell's univariate-in-`elim` strict system.
/// `None` declines this orientation (the caller tries the other / falls through).
fn strict_cad_along(
    comp: &[&MultiAtom],
    polys: &[&MultiPoly],
    elim: SymbolId,
    keep: SymbolId,
) -> Option<TwoVarVerdict> {
    if isolate_deadline_reached() {
        return None; // #85: bail the two-var CAD projection/lift on timeout
    }
    // 2a/2b. Project onto `keep`, isolate every projection root, and obtain the
    // sorted/deduplicated critical values. Sampling remains strict-only below.
    let crit = two_var_critical_roots(polys, elim, keep)?;

    // 2c. RATIONAL sample, one interior point per open `keep`-cell (below the
    //     least critical value, between each consecutive pair, above the greatest;
    //     `0` when there are none). `cell_samples` picks exact rationals strictly
    //     inside the open cells.
    let samples = cell_samples(&crit)?;

    // 2d. Decide each cell's univariate-in-`elim` STRICT system. Substituting a
    //     RATIONAL `keep := s` gives rational-coefficient single-variable atoms in
    //     `elim` with the SAME strict comparators. `decide_system_value` decides
    //     them completely (or returns `None` ⇒ we decline; never claim Unsat with
    //     a gap).
    for &s in &samples {
        match decide_strict_cell(comp, keep, elim, s)? {
            CellOutcome::Sat(elim_val) => {
                // Interior sample of an open cell ⇒ a genuine solution. The caller
                // replay-checks the full (keep, elim) model against the original
                // assertions.
                return Some(TwoVarVerdict::Sat(vec![
                    (keep, Value::Real(s)),
                    (elim, elim_val),
                ]));
            }
            CellOutcome::Unsat => {}
        }
    }

    // Every open `keep`-cell's strict system was definitely Unsat (an Unknown cell
    // would have declined via `?` above). By the open-cell completeness argument
    // (the solution set is open; if nonempty its x-projection contains a whole
    // open cell we sampled), the component is Unsat — EXHAUSTIVELY.
    Some(TwoVarVerdict::Unsat)
}

/// The outcome of deciding one open `keep`-cell's univariate-in-`elim` strict
/// system at the rational sample `keep := s`.
enum CellOutcome {
    /// The cell's strict system is satisfiable; bind `elim` to this witness value.
    Sat(Value),
    /// The cell's strict system is (definitely) unsatisfiable.
    Unsat,
}

/// Substitute the rational `keep := s` into every atom, preserve each atom's
/// original comparator, and decide the resulting univariate system in `elim`.
/// This is the common mechanism for strict open-cell samples and non-strict
/// rational open/section samples; the callers retain the distinct cell-coverage
/// policies. `None` declines on overflow, a degenerate residual, or an
/// indeterminate sub-decision.
fn decide_rational_cell(
    comp: &[&MultiAtom],
    keep: SymbolId,
    elim: SymbolId,
    s: Rational,
) -> Option<CellOutcome> {
    let mut subst: BTreeMap<SymbolId, Rational> = BTreeMap::new();
    subst.insert(keep, s);
    let mut single_atoms: Vec<Atom> = Vec::with_capacity(comp.len());
    for atom in comp {
        let residual = substitute_rationals(&atom.poly, &subst)?;
        if residual.vars().is_empty() {
            // A constant comparison `c ⋈ 0`: false makes the cell Unsat; true is
            // vacuous and can be dropped.
            let c = residual
                .terms
                .get(&Vec::new())
                .copied()
                .unwrap_or_else(Rational::zero);
            if !sign_satisfies(atom.cmp, Sign::of_rational(c)) {
                return Some(CellOutcome::Unsat);
            }
            continue;
        }
        let poly = residual.to_single_var_integer_poly(elim)?;
        if poly.len() <= 1 {
            return None; // residual mentions `elim` yet collapsed: decline
        }
        single_atoms.push(Atom {
            cmp: atom.cmp,
            poly,
        });
    }
    if single_atoms.is_empty() {
        // Every atom collapsed to a satisfied constant. Zero is a witness for
        // the empty residual system.
        return Some(CellOutcome::Sat(Value::Real(Rational::zero())));
    }
    match decide_system_value(&single_atoms)? {
        SystemVerdict::Unsat => Some(CellOutcome::Unsat),
        SystemVerdict::Sat(v) => Some(CellOutcome::Sat(v)),
    }
}

/// Substitute the RATIONAL `keep := s` into every atom of the strict component,
/// producing a conjunction of single-variable strict constraints in `elim`, and
/// decide it with the sign-cell decider [`decide_system_value`]. `None` declines
/// (overflow during substitution, a degenerate residual that loses `elim`, or an
/// indeterminate sub-decision ⇒ we never claim Unsat with a gap).
fn decide_strict_cell(
    comp: &[&MultiAtom],
    keep: SymbolId,
    elim: SymbolId,
    s: Rational,
) -> Option<CellOutcome> {
    decide_rational_cell(comp, keep, elim, s)
}

// ============================================================================
// Complete CAD for a MIXED / NON-STRICT 2-variable component
// (the CAD/nlsat ladder, step 5 — non-strict slice, RATIONAL critical points).
// ============================================================================
//
// Scope: a connected 2-variable component {x, y} in which AT LEAST ONE atom is
// NON-STRICT (`=`, `≤`, or `≥`) — strict atoms (`<`, `>`, `≠`) may appear
// alongside. (An ALL-STRICT component is owned by `decide_strict_cad_two_var`
// above; an ALL-EQUALITY component is owned by the grid lift; this routine is the
// remaining mixed/non-strict case, and otherwise declines.)
//
// Why a non-strict component needs MORE than open cells:
//
//   The solution set `S ⊆ ℝ²` of a conjunction that contains a non-strict atom is
//   generally NOT open: a `≤`/`≥`/`=` atom is satisfied ON the boundary where its
//   polynomial vanishes — a CRITICAL point of the projection (a 0-cell), not only
//   in an open cell's interior. So a solution can live EXACTLY on a critical
//   `keep`-value (the section over `x = α`), which the strict path (open cells
//   only) would miss ⇒ a wrong `Unsat`. We therefore additionally sample EACH
//   critical `keep`-value itself.
//
// THE COMPLETENESS ARGUMENT (soundness of BOTH Sat and Unsat):
//
//   PROJECTION (identical to the strict path): let `Proj` be the univariate-in-
//   `keep` polynomials — for each `p`: its leading coeff in `elim` `lc_elim(p)`,
//   its discriminant in `elim` `disc_elim(p) = Res_elim(p, ∂p/∂elim)`, every
//   pairwise resultant `Res_elim(p, q)`, and any `p` constant in `elim` contributed
//   as itself (its `elim`-independent zero set is still a critical `keep`-locus).
//   Off the real zeros `α₁ < … < α_k` of `Proj` (the critical `keep`-values), the
//   number and `elim`-order of the real `elim`-roots of every `p` are CONSTANT
//   (McCallum/Collins sign-invariance), so on each open `keep`-cell `(αᵢ, αᵢ₊₁)`
//   (and the two tails) the truth of the WHOLE system as a function of `elim` is
//   the same at every `keep` in the cell.
//
//   The solution set `S` is a finite union of CELLS of this decomposition: the
//   open `keep`-cells (where it is sign-invariant) AND the critical `keep`-sections
//   `keep = αᵢ` (the 0-cells where a non-strict atom may hold on a boundary).
//   Therefore `S ≠ ∅` iff SOME open `keep`-cell OR SOME critical `keep`-value
//   carries a satisfying `elim`. We sample BOTH:
//     (a) one RATIONAL interior point per open `keep`-cell (via `cell_samples`,
//         representative by sign-invariance), AND
//     (b) each RATIONAL critical `keep`-value itself (the 0-cells).
//   At each sampled rational `keep := s` the system becomes a conjunction of
//   single-variable constraints in `elim` with RATIONAL coefficients, decided
//   COMPLETELY by `decide_system_value` (which handles ALGEBRAIC `elim`-roots, so
//   the `elim` axis needs no restriction).
//
//   VERDICTS:
//     • SAT — the first sampled `keep := s` whose `elim`-system is `Sat(elim*)` ⇒
//       the component is Sat with `(keep→s, elim→elim*)`; the caller replay-checks
//       the full model against the ORIGINAL assertions. (`s` is rational; `elim*`
//       may be rational or algebraic.)
//     • UNSAT — EVERY sampled `keep := s` (open-cell points AND every rational
//       critical value) yields a definite Unsat `elim`-system, AND the
//       decomposition was complete (all critical `keep`-values RATIONAL, isolation
//       complete, within the cell cap) ⇒ the component is Unsat, EXHAUSTIVELY.
//
//   ALGEBRAIC critical `keep`-values are now DECIDED (not declined): at an algebraic
//   `α` the slice `keep = α` is decomposed along `elim` by the roots of
//   `Res_keep(m, p)` (m = α's integer min-poly), a SUPERSET of the true elim-cell
//   boundaries ⇒ sign-invariant cells; every atom's sign at `(α, β*)` is then
//   evaluated EXACTLY by algebraic field arithmetic (no substitution into a number
//   field — `α` and `β*` are bound as exact `Value`s and the poly is evaluated
//   through the field operations). See [`decide_nonstrict_cell_algebraic`].
//
// We DECLINE (`None`) on ANY completeness doubt: a degenerate projection, an
// incomplete root isolation, an unresolved separation, an algebraic min-poly /
// interval that does not fit the `i128` bound, an indeterminate field-arithmetic
// sign, a per-cell `decide_system_value` that returns `None` (Unknown), overflow,
// or the cell cap. We NEVER claim Unsat with a gap, nor Sat without a replayable
// witness.

/// Decide a MIXED / NON-STRICT 2-variable component `comp` (variables `v0`, `v1`;
/// at least one atom `=`/`≤`/`≥`) by a complete cylindrical decomposition: project
/// onto a `keep` axis, isolate the critical `keep`-values, then sample one rational
/// interior point per open `keep`-cell AND each critical `keep`-value 0-cell. A
/// RATIONAL critical value is decided by substitution; an ALGEBRAIC critical value
/// `α` is decided by the `Res_keep(m, p)` elim-decomposition + exact field
/// arithmetic (no number-field substitution).
///
/// Returns `Some(Sat(bindings))` / `Some(Unsat)` when the decomposition is provably
/// complete, or `None` to DECLINE (any projection/isolation/sample/cell
/// indeterminacy, an algebraic min-poly past the `i128` bound, an indeterminate
/// field-arithmetic sign, or the cell cap) — never a wrong verdict. Sat bindings are
/// replay-checked by the caller.
fn decide_nonstrict_cad_two_var(
    comp: &[&MultiAtom],
    v0: SymbolId,
    v1: SymbolId,
) -> Option<TwoVarVerdict> {
    // Only entered for a mixed/non-strict component; an all-strict one is owned by
    // `decide_strict_cad_two_var`, so guard against double-handling.
    debug_assert!(
        comp.iter()
            .any(|a| matches!(a.cmp, Cmp::Eq | Cmp::Le | Cmp::Ge))
    );

    // The distinct constraint polynomials, coprime-split so a shared factor does not
    // make a pairwise resultant vanish and force a decline (the split preserves the
    // cell arrangement and every atom's per-cell sign; atoms are still evaluated on
    // their ORIGINAL polynomials). See [`coprime_split`].
    let owned: Vec<MultiPoly> = comp.iter().map(|a| a.poly.clone()).collect();
    let split = coprime_split(&owned);
    let polys: Vec<&MultiPoly> = split.iter().collect();
    if polys.is_empty() {
        return None;
    }

    // Try projecting onto v0 (eliminate v1) AND onto v1 (eliminate v0). Either
    // orientation is sound and complete by the same cell argument; trying both
    // rescues a shape one orientation declines on (e.g. a degenerate projection or
    // an `i128`-overflowing algebraic critical value along one axis but not the other).
    for &(elim, keep) in &[(v1, v0), (v0, v1)] {
        if let Some(v) = nonstrict_cad_along(comp, &polys, elim, keep) {
            return Some(v);
        }
    }
    None
}

/// One orientation of [`decide_nonstrict_cad_two_var`]: eliminate `elim`, isolate
/// the critical `keep`-values (RATIONAL and ALGEBRAIC), sample the open `keep`-cells
/// AND each critical 0-cell, decide each slice — rational 0-cells by substitution
/// ([`decide_nonstrict_cell`]), algebraic 0-cells by the `Res_keep(m, p)`
/// elim-decomposition + field arithmetic ([`decide_nonstrict_cell_algebraic`]).
/// `None` declines this orientation.
fn nonstrict_cad_along(
    comp: &[&MultiAtom],
    polys: &[&MultiPoly],
    elim: SymbolId,
    keep: SymbolId,
) -> Option<TwoVarVerdict> {
    // Project onto `keep`, isolate every projection root, and obtain the
    // sorted/deduplicated critical values. Non-strict cell selection remains
    // entirely below this shared mechanical step.
    let crit = two_var_critical_roots(polys, elim, keep)?;

    // The critical `keep`-values come in two flavors. The RATIONAL 0-cells are
    // decided by substituting `keep := q` and running the existing rational cell
    // decider. The ALGEBRAIC 0-cells are decided by the `Res_keep(m, p)`
    // elim-decomposition + exact field arithmetic (see `decide_nonstrict_cell_algebraic`).
    // Both flavors, plus the open `keep`-cell interiors (always rational, from
    // `cell_samples`), together partition the WHOLE `keep`-axis — so Unsat reached
    // below is EXHAUSTIVE only if every one of them is decided definitively.
    let mut crit_rationals: Vec<Rational> = Vec::new();
    let mut crit_algebraics: Vec<&RealAlgebraic> = Vec::new();
    for r in &crit {
        match r {
            Root::Rational(q) => crit_rationals.push(*q),
            Root::Algebraic(a) => crit_algebraics.push(a),
        }
    }

    // SAMPLE: one rational interior point per open `keep`-cell (the open cells). The
    // open cells plus ALL critical 0-cells (rational and algebraic) cover EVERY
    // `keep`-cell of the decomposition.
    let open_samples = cell_samples(&crit)?;

    // Decide each open-cell interior and each RATIONAL critical 0-cell (open-cell
    // interiors first so a SAT witness stays as simple as possible).
    for &s in open_samples.iter().chain(crit_rationals.iter()) {
        match decide_nonstrict_cell(comp, keep, elim, s)? {
            CellOutcome::Sat(elim_val) => {
                // A genuine solution at the rational `keep = s` (an open-cell interior
                // or a rational critical 0-cell). The caller replay-checks the full
                // model against the ORIGINAL assertions.
                return Some(TwoVarVerdict::Sat(vec![
                    (keep, Value::Real(s)),
                    (elim, elim_val),
                ]));
            }
            CellOutcome::Unsat => {}
        }
    }

    // Decide each ALGEBRAIC critical 0-cell `keep := α` by the `Res_keep(m, p)`
    // elim-decomposition + exact field-arithmetic sign tests. A `None` here
    // (incomplete isolation / field-arithmetic indeterminacy / a bound) ⇒ DECLINE
    // the whole orientation — never claim Unsat with an undecided algebraic cell.
    for a in &crit_algebraics {
        match decide_nonstrict_cell_algebraic(comp, keep, elim, a)? {
            CellOutcome::Sat(elim_val) => {
                // A genuine solution at the algebraic `keep = α`. The witness binds
                // `keep` to the algebraic value and `elim` to the (rational or
                // algebraic) elim-sample; the caller replay-checks via the exact
                // field-arithmetic evaluator on the ORIGINAL assertions.
                return Some(TwoVarVerdict::Sat(vec![
                    (keep, Value::RealAlgebraic((*a).clone())),
                    (elim, elim_val),
                ]));
            }
            CellOutcome::Unsat => {}
        }
    }

    // Every open `keep`-cell sample, every rational critical 0-cell, AND every
    // algebraic critical 0-cell gave a definite Unsat `elim`-system (an Unknown one
    // would have declined via `?`). The keep-axis is FULLY decomposed (open cells +
    // ALL critical 0-cells, rational and algebraic), the isolation was complete, and
    // we stayed within the cap, so the decomposition is COMPLETE — by the cell
    // argument (open cells + 0-cells partition the solution set), the component is
    // Unsat, EXHAUSTIVELY.
    Some(TwoVarVerdict::Unsat)
}

/// Substitute the RATIONAL `keep := s` into every atom of the (possibly non-strict)
/// component, producing a conjunction of single-variable constraints in `elim`
/// (with their ORIGINAL comparators, strict or non-strict), and decide it COMPLETELY
/// with [`decide_system_value`]. `None` declines (overflow, a degenerate residual
/// that loses `elim`, or an indeterminate sub-decision ⇒ never Unsat with a gap).
fn decide_nonstrict_cell(
    comp: &[&MultiAtom],
    keep: SymbolId,
    elim: SymbolId,
    s: Rational,
) -> Option<CellOutcome> {
    decide_rational_cell(comp, keep, elim, s)
}

// ============================================================================
// Algebraic critical `keep`-value: decide the slice `keep = α` (α irrational).
//
// At an algebraic critical `keep`-value `α` with integer min-poly
// `m(x) = α.defining_poly()`, the elim-cell boundaries of the slice are the `β`
// with some atom `p(α, β) = 0`. Every such `β` is a root of the RATIONAL
// univariate
//
//     R_p(y) = Res_x(m(x), p(x, y))          (eliminate x = `keep`, keep y = `elim`)
//
// because a common point `(α, β)` with `m(α)=0` and `p(α,β)=0` forces
// `Res_x(m, p)(β) = 0`. `Res_x(m, p)` may carry EXTRA `β`-roots coming from `m`'s
// other (conjugate) roots — that is SOUND: a SUPERSET of the true boundaries only
// REFINES the elim-cells (each remains sign-invariant for every atom at this fixed
// `α`), it never MISSES a boundary. For a `p` CONSTANT in `keep` (it does not
// mention `α`) we take its `elim`-roots directly (`p(β) = 0`), which is the same
// boundary set without a resultant.
//
// PROCEDURE:
//   1. For each atom poly `p`, collect its `β`-boundary candidates: the real roots
//      of `R_p` (or of `p` itself if `p` is constant in `keep`).
//   2. Merge/sort/dedup all atoms' `β`-candidates ⇒ the elim-critical points at `α`.
//      Build elim-cells: one RATIONAL interior sample per open elim-cell (via the
//      existing `cell_samples` logic over these β) PLUS each β itself (the 0-cells).
//   3. For each elim-sample `β*` (rational or algebraic) evaluate the SIGN of every
//      atom poly `p` at `(keep = α, elim = β*)` EXACTLY via the algebraic field
//      arithmetic (`multipoly_sign_at`). A point satisfies the slice iff every
//      atom's sign satisfies its comparator.
//
// VERDICT: the slice is **Sat** if some elim-sample satisfies all atoms (witness
// `(α, β*)`, replay-checked by the caller), **Unsat** if none does, and DECLINES
// (`None`) if any field-arithmetic sign is indeterminate / overflows, any isolation
// is incomplete, or a bound is hit — never Unsat with a gap.
// ============================================================================

/// Decide the slice `keep = α` (α an ALGEBRAIC critical `keep`-value) of a
/// mixed/non-strict 2-variable component, via the `Res_keep(m, p)` elim-decomposition
/// plus exact field-arithmetic sign tests. `None` declines (see the module block
/// above) — never Unsat with an undecided cell, never Sat without a checkable witness.
fn decide_nonstrict_cell_algebraic(
    comp: &[&MultiAtom],
    keep: SymbolId,
    elim: SymbolId,
    alpha: &RealAlgebraic,
) -> Option<CellOutcome> {
    // α's integer min-poly, lifted into a univariate `MultiPoly` in the `keep`
    // variable so the existing `resultant_univariate(m, p, keep, elim)` (which
    // eliminates `keep` and keeps `elim`) applies directly.
    let m_i128 = alpha.defining_poly_i128()?; // i128-bound ⇒ decline (sound Unknown)
    let m_poly = univariate_multipoly(&m_i128, keep)?;
    if degree_in(&m_poly, keep) == 0 {
        return None; // α irrational ⇒ min-poly has positive keep-degree; defensive
    }

    // 1. Collect every `β`-boundary candidate (the elim-critical points at `α`).
    let mut beta_polys: Vec<Vec<i128>> = Vec::new();
    for p in distinct_polys(comp) {
        if degree_in(p, elim) == 0 {
            // `p` constant in `elim`: it imposes no `elim`-boundary (its zero set, if
            // any, is a `keep`-only condition already captured by the `keep`-axis
            // decomposition that produced `α`). Nothing to add to the elim-axis.
            continue;
        }
        if degree_in(p, keep) == 0 {
            // `p` constant in `keep` (it does not mention `α`): its `elim`-boundaries
            // are exactly the roots of `p(β)` — take them directly, no resultant.
            let ipoly = p.to_single_var_integer_poly(elim)?;
            if ipoly.len() > 1 {
                beta_polys.push(ipoly);
            }
            continue;
        }
        // Genuinely bivariate: R_p(y) = Res_x(m(x), p(x, y)), eliminating `keep`.
        // `resultant_univariate` declines (`None`) on an identically-zero resultant
        // (m and p share a `keep`-factor for all `elim` — an over-constrained
        // degeneracy we decline on rather than guess).
        let res = resultant_univariate(&m_poly, p, keep, elim)?;
        if res.len() > 1 {
            beta_polys.push(res);
        }
        // A constant nonzero resultant ⇒ no `elim`-boundary from this atom at α.
    }

    // 2. Merge the `β`-candidates → the elim-critical points; build the elim-cells:
    //    one rational interior per open cell PLUS each β as a 0-cell.
    let mut beta_roots: Vec<Root> = Vec::new();
    for bp in &beta_polys {
        beta_roots.extend(isolate_roots(bp)?); // complete-or-None
    }
    let beta_crit = dedup_sorted_roots(&beta_roots)?;
    if beta_crit.len() > MAX_CAD_CELLS {
        return None; // bounded — never OOM / hang
    }
    let beta_open = cell_samples(&beta_crit)?;

    // The α binding is fixed for the whole slice; build it once.
    let alpha_val = Value::RealAlgebraic(alpha.clone());

    // 3. Test each elim-sample (open-cell interiors first — a rational `β*` keeps the
    //    witness simpler; then the 0-cells, which a non-strict atom may need exactly).
    for q in &beta_open {
        let mut point: BTreeMap<SymbolId, Value> = BTreeMap::new();
        point.insert(keep, alpha_val.clone());
        point.insert(elim, Value::Real(*q));
        if cell_point_satisfies_all(comp, &point)? {
            return Some(CellOutcome::Sat(Value::Real(*q)));
        }
    }
    for r in &beta_crit {
        let beta_val = match r {
            Root::Rational(q) => Value::Real(*q),
            // Coarsen the algebraic `β` to a small-denominator bracket so the field
            // arithmetic does not overflow on over-refined endpoints (mirrors the
            // grid lift's `root_to_value`). `None` ⇒ decline.
            Root::Algebraic(b) => Value::RealAlgebraic(coarsen_algebraic(b)?),
        };
        let mut point: BTreeMap<SymbolId, Value> = BTreeMap::new();
        point.insert(keep, alpha_val.clone());
        point.insert(elim, beta_val.clone());
        if cell_point_satisfies_all(comp, &point)? {
            return Some(CellOutcome::Sat(beta_val));
        }
    }

    // Every elim-cell (open interiors + all β 0-cells) at this fixed `α` is
    // definitively Unsat (an indeterminate sign would have declined via `?`). The
    // elim-axis is fully decomposed by `Res_keep(m, p)`'s roots (a SUPERSET of the
    // true boundaries ⇒ sign-invariant cells), and every sign was exact, so the
    // slice is Unsat — EXHAUSTIVELY for `keep = α`.
    Some(CellOutcome::Unsat)
}

/// Whether the component holds at the (mixed rational/algebraic) `point`, by exact
/// field-arithmetic sign of every atom poly. `Some(true)` = all atoms satisfied,
/// `Some(false)` = some atom definitely violated, `None` = an indeterminate /
/// overflowing sign ⇒ the caller DECLINES (never a wrong Unsat).
fn cell_point_satisfies_all(
    comp: &[&MultiAtom],
    point: &BTreeMap<SymbolId, Value>,
) -> Option<bool> {
    for atom in comp {
        let s = multipoly_sign_at(&atom.poly, point)?;
        if !sign_satisfies(atom.cmp, s) {
            return Some(false);
        }
    }
    Some(true)
}

/// The distinct constraint polynomials of a component (deduplicated by structure).
fn distinct_polys<'a>(comp: &[&'a MultiAtom]) -> Vec<&'a MultiPoly> {
    let mut polys: Vec<&MultiPoly> = Vec::new();
    for atom in comp {
        if !polys.iter().any(|p| p.terms == atom.poly.terms) {
            polys.push(&atom.poly);
        }
    }
    polys
}

/// Lift an LSB-first integer polynomial to a univariate [`MultiPoly`] in `var`.
/// `None` on a degree past [`MAX_DEGREE`] or a coefficient/exponent overflow.
fn univariate_multipoly(poly: &[i128], var: SymbolId) -> Option<MultiPoly> {
    if poly.len().checked_sub(1)? > MAX_DEGREE {
        return None;
    }
    let mut out = MultiPoly::zero();
    for (e, &c) in poly.iter().enumerate() {
        if c == 0 {
            continue;
        }
        let key: MonoKey = if e == 0 {
            Vec::new()
        } else {
            vec![(var, u32::try_from(e).ok()?)]
        };
        out.add_term(key, Rational::integer(c))?;
    }
    Some(out)
}

// ============================================================================
// Recursive N-variable strict CAD (all-strict components, any N ≥ 2)
// (the CAD/nlsat ladder, step 4 — recursive cylindrical decomposition).
// ============================================================================
//
// Scope: a connected component of N ≥ 2 variables in which EVERY atom is a STRICT
// inequality (`<`, `>`, or `≠`). The N = 2 case is owned by the (well-tested)
// `decide_strict_cad_two_var` above; this engine is routed only for N ≥ 3
// (`decide_strict_cad_nvar`), and reuses the SAME open-cell recursion internally,
// so the cell decomposition is one implementation, not divergent code.
//
// THE SOUNDNESS FACT (carries over to every dimension):
//
//   The solution set `S ⊆ ℝ^N` of a conjunction of STRICT inequalities is OPEN:
//   each atom `pᵢ ⋈ 0` (⋈ ∈ {<, >, ≠}) defines an open subset of ℝ^N, and a
//   finite intersection of open sets is open. So if `S ≠ ∅` it contains an open
//   box, hence a point with RATIONAL coordinates. More strongly, on each open
//   cell of the cylindrical arrangement the truth of the whole strict system is
//   constant, so ONE rational interior sample per open cell decides that cell
//   exactly — AT EVERY RECURSION LEVEL. The whole decomposition therefore stays
//   rational, with NO algebraic-coordinate substitution.
//
// `open_cell_samples(polys, vars)` returns a rational sample point (one per open
// cell of the arrangement of the zero sets of `polys`, covering ℝ^|vars| off the
// projection zeros), or `None` to DECLINE on any completeness doubt:
//
//   • N == 1: isolate the real roots of all (univariate-in the sole var) polys;
//     return one rational interior point per open interval (below least / between
//     consecutive / above greatest / `0` if none) — exactly the `cell_samples`
//     logic the 2-var path uses.
//
//   • N > 1: pick an elimination variable `e`; PROJECT it out — for each `p` with
//     positive degree in `e`: its leading coefficient in `e` (a delineability
//     boundary, where deg_e(p) drops), its discriminant in `e`
//     (`Res_e(p, ∂p/∂e)`, where p gains a repeated e-root), and for every pair
//     `p ≠ q` (both of positive e-degree) the resultant `Res_e(p, q)` (where p and
//     q share an e-root) — all multivariate polynomials in `vars \ {e}`. A `p`
//     CONSTANT in `e` contributes ITSELF to the projection (its e-independent zero
//     set is still a critical locus and keeps the cover complete). Recurse:
//     `base = open_cell_samples(projected, vars\{e})`. For EACH base rational
//     sample `P`: substitute `P` into the ORIGINAL `polys` → univariate in `e`;
//     isolate its real e-roots; take rational interior samples of the open
//     e-intervals; extend `P` with each e-sample. Collect all.
//
// PROJECTION gives per-cell sign-invariance (McCallum/Collins): over a cell where
// none of the projection polynomials vanish, lc_e ≠ 0 fixes deg_e(p), disc_e ≠ 0
// keeps p's e-roots simple, and Res_e(p,q) ≠ 0 keeps p and q from sharing an
// e-root — so the number and e-order of every p's real e-roots are CONSTANT across
// the cell, and the strict system's truth as a function of e is the same at every
// `P` in the cell. Hence sampling ONE rational interior P per projected cell, then
// recursing into e, loses no cell of ℝ^N.
//
// DECLINE (`None`) — never proceed past a gap — on:
//   • an identically-zero discriminant or pairwise resultant (NULLIFICATION /
//     non-isolated coincidence ⇒ sign-invariance not guaranteed),
//   • a poly NULLIFIED at a base point (all its e-coefficients vanish there ⇒ its
//     e-degree collapses ⇒ delineability fails ⇒ decline; we never sample its e),
//   • overflow in coefficient clearing / projection / substitution,
//   • any incomplete root isolation (`isolate_roots`/`sort_roots` return `None`),
//   • a global cell-count cap [`MAX_CAD_CELLS`] counted across the WHOLE recursion.
//
// VERDICTS (`decide_strict_cad_nvar`): build the poly set, run
// `open_cell_samples(polys, all_vars)`; for each full RATIONAL sample point
// evaluate EVERY atom's sign exactly (substitute all vars → constant → sign via
// the exact rational/algebraic evaluator). If all atoms hold at some point → Sat
// with that rational binding (the caller replay-checks against the original
// assertions). If every sample point fails → Unsat (COMPLETE by the open-set
// argument: a strict solution lies in an open box that meets some sampled open
// cell, contradicting that cell's failure). Any `None` from the decomposition ⇒
// decline (Unknown).
//
// This handles ALL-STRICT components ONLY; equalities / non-strict atoms still
// route elsewhere (the grid / resultant paths) or decline. No floating point;
// every sign test is exact over `Rational` / `RealAlgebraic`. Bounded — the
// cell-count cap guards against combinatorial blow-up in N (no OOM / hang).

/// A budget for the recursive cell enumeration: a single shared counter,
/// decremented as cells are produced anywhere in the recursion. Hitting zero ⇒
/// the whole decomposition declines (bounded — no OOM / hang in higher N). Held in
/// a [`Cell`] so the recursive call and its nested visitor closure can BOTH charge
/// it through a shared reference (no `&mut` aliasing, no `unsafe`).
struct CellBudget {
    remaining: core::cell::Cell<usize>,
}

impl CellBudget {
    fn new() -> Self {
        CellBudget {
            remaining: core::cell::Cell::new(cad_policy().cell_cap),
        }
    }

    /// Charge one produced cell; `None` (decline) once the budget is exhausted.
    fn charge(&self) -> Option<()> {
        let Some(next) = self.remaining.get().checked_sub(1) else {
            return note(CadDecline::CellBudget, None);
        };
        self.remaining.set(next);
        Some(())
    }
}

// ---------------------------------------------------------------------------
// Why the N-variable decomposition declined (ADR-2110)
// ---------------------------------------------------------------------------
//
// The `nra-real-root` rung records ONE decline reason for every shape it
// refuses: `not-applicable`. Measured 2026-09-15 on the 83 QF_NRA files the
// board leaves undecided, that token appears in the trail of **78 of them** --
// so the largest single piece of routing telemetry this division produces
// distinguishes nothing, and "the exact decider was not applicable" reads the
// same whether the query had a disjunction in it, whether a projection
// overflowed `i128`, or whether the cell cap ran out three cells in.
//
// ADR-2060 is the same shape: one give-up string stood for 28 program points
// and 15 causes, and an `i128` overflow was reported as a clock expiring. This
// is that, one rung down.
//
// What follows is the smallest thing that answers the question: a thread-local
// slot, a `note` helper that records a cause when an `Option` is `None`, and
// the ~15 decline sites of the recursion wrapped in it. It cannot change a
// verdict -- `note` returns its argument unchanged and nothing reads the slot
// except the reporter.

/// The cause of the innermost decline in the cylindrical decomposition.
///
/// Recorded FIRST-WINS within one decision (see [`record_cad_decline`]): the
/// recursion unwinds through several `?` sites on its way out and the outermost
/// of them is the least informative.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub(crate) enum CadDecline {
    /// No decision has run since the last reset.
    #[default]
    NotAttempted,
    /// The query is not a conjunction of polynomial comparisons, so the exact
    /// decider never saw it. The single largest class on the 2026-09-15 census.
    NonConjunctive,
    /// The isolate-deadline guard fired mid-decomposition.
    Deadline,
    /// The global cell cap ([`cad_policy`]) ran out.
    CellBudget,
    /// One axis produced more critical values than [`MAX_CAD_CELLS`] allows.
    CriticalCountCap,
    /// A polynomial could not be cleared to `i128` integer coefficients --
    /// `MAX_ABS_COEFF` is `1 << 40` and projection multiplies coefficients.
    CoefficientRange,
    /// Real-root isolation could not be completed exactly.
    RootIsolation,
    /// Two critical values could not be ordered exactly.
    RootOrdering,
    /// The projection (discriminants / pairwise resultants) declined. Recorded
    /// by the **enumerative** decider's `project_strict` only. The single-cell
    /// route's own projection records one of the four `Projection*` causes below
    /// instead: ADR-2121 flagged this one as a bundle whose members have
    /// different fixes, so its count was an upper bound on each of them and a
    /// measurement of none (ADR-2126).
    Projection,
    /// The single-cell projection needed a resultant whose Sylvester dimension
    /// (`deg_elim(p) + deg_elim(q)`) exceeds `MAX_MULTI_SYLVESTER_DIM`.
    ///
    /// **This is the cause a fraction-free (Bareiss) determinant over the
    /// [`MultiPoly`] ring would remove**, and it is the only one of the four that
    /// it would: the cap exists only to bound the factorial cost of the exact
    /// Leibniz expansion, not because the resultant does not exist (ADR-2126).
    ProjectionSylvesterDim,
    /// The single-cell projection produced an IDENTICALLY ZERO discriminant or
    /// pairwise resultant: the two polynomials share a factor in the eliminated
    /// variable for *every* value of the remaining ones, so the projection cannot
    /// isolate where they meet. A wider determinant does not fix this; a
    /// squarefree decomposition or a content/primitive-part split would
    /// (ADR-2126).
    ProjectionResultantZero,
    /// The single-cell projection could not form `∂p/∂elim`: the coefficient
    /// multiply by the exponent overflowed (ADR-2126).
    ProjectionDerivative,
    /// The single-cell projection ran out of exact arithmetic somewhere other
    /// than the dimension cap: a degree overflow while viewing a polynomial in
    /// the eliminated variable, or a coefficient overflow inside the determinant
    /// (ADR-2126).
    ProjectionArithmetic,
    /// A polynomial was nullified at the base point, so delineability fails.
    NullifiedResidual,
    /// An algebraic critical value could not be coarsened to a safe bracket.
    AlgebraicCoarsening,
    /// An atom's sign at a complete sample point was indeterminate.
    IndeterminateSign,
    /// The query is outside the single-cell slice's declared bounds: more than
    /// [`crate::nra_single_cell::MAX_CELL_VARS`] variables, a total degree past
    /// [`crate::nra_single_cell::MAX_CELL_DEGREE`], or a source coefficient past
    /// [`MAX_ABS_COEFF`]. A REFUSAL by declaration, not a failure mid-search
    /// (ADR-2121).
    SliceBounds,
    /// The single-cell route built a refutation and its own certificate checker
    /// REJECTED it. The verdict is dropped and the route declines (ADR-2121).
    CertificateRejected,
    /// The single-cell route built a covering -- it would have gone on to check
    /// it and, if the checker accepted, answered `unsat` -- but the arm in force
    /// forbids emitting `unsat` at all, so the verdict is withheld and the query
    /// falls through to the rest of the ladder (ADR-2121, the `single-cell-sat`
    /// arm).
    ///
    /// Read this cause precisely: it means "a covering was reached and this arm
    /// does not emit `unsat`". It does **not** mean a checked refutation was
    /// discarded -- the checker is not run, because running a checker whose
    /// result is thrown away is pure cost on a default path. Whether the
    /// certificate would have been accepted is unknown at this point and must
    /// not be claimed.
    ///
    /// Renamed by ADR-2126. It was `UnsatWithheldSampledDelineability`, after
    /// the reason ADR-2121 withheld the half: the checker's delineability test
    /// was sampling. That test is now EXACT
    /// ([`crate::nra_cell_cert`] check 6a), so the old name asserted something
    /// about the checker that stopped being true. The cause is about the ARM,
    /// not about the checker, and now says so.
    UnsatWithheldByArm,
    /// The clause loop was offered a query whose Boolean structure it does not
    /// abstract: a leaf that is not a polynomial comparison (a Boolean variable,
    /// say), a connective outside `not`/`and`/`or`/`xor`/`=>`, or more than
    /// [`crate::nra_clause_loop::MAX_CLAUSE_ATOMS`] distinct atoms. A REFUSAL by
    /// declaration (ADR-2126).
    ClauseLoopShape,
    /// The clause loop ran out of its declared budget --
    /// [`crate::nra_clause_loop::MAX_CLAUSE_LOOP_ROUNDS`] theory calls, or the
    /// SAT core stopping without a verdict (ADR-2126).
    ClauseLoopBudget,
    /// The clause loop declined and recorded no cause of its own (ADR-2131).
    ///
    /// A BACKSTOP, not an outcome anything aims at. Every decline path in
    /// [`crate::nra_clause_loop`] records a cause; this exists so that a path
    /// added later which does NOT record one says so, instead of leaving the
    /// slot empty and reading in the trace exactly like "the loop was never
    /// offered this query". Those are different findings with different next
    /// increments, and an instrument that prints them identically is worse than
    /// no instrument. Seeing this in a trace means the loop has an exit that
    /// needs attributing.
    ClauseLoopUnattributed,
    /// The clause loop found a satisfying Boolean model whose theory sample
    /// could not be replayed against the ORIGINAL assertions (ADR-2131).
    ///
    /// The replay is the whole justification for this route's `sat`, so failing
    /// it is a decline and never a verdict. It means the Boolean layer and the
    /// theory agreed on something the ground evaluator does not confirm.
    ClauseLoopReplayFailed,
    /// The clause loop reached a refutation and its CERTIFICATE was refused
    /// (ADR-2131).
    ///
    /// This variant REPLACES ADR-2126's `ClauseLoopUnsatUncertified`, which said
    /// "the loop refuted the abstraction and no checker exists for that". That
    /// sentence is no longer true, and a cause no code can produce is worse than
    /// no cause: it would read as a live limitation in every table that prints
    /// the enum. See [`crate::nra_clause_cert`] for the checker that closed it.
    ///
    /// Strictly stronger than [`Self::ClauseLoopUnsatUncertified`], which means
    /// "no checker exists". This one means the checker exists, ran, and said no:
    /// a lemma's covering was rejected by
    /// [`crate::nra_cell_cert::check_cell_refutation`], the assertion walk did
    /// not match the gate table, the two SAT cores disagreed about the clause
    /// set, or the DRAT proof did not check. The verdict is DROPPED -- never
    /// weakened, never partially credited -- and the query falls through to the
    /// rest of the ladder.
    ClauseLoopCertificateRejected,
    /// A cell whose only satisfying points are ALGEBRAIC: every atom of the
    /// level holds at an irrational root, so a model exists there but the
    /// single-cell slice carries rational samples only and cannot descend into
    /// it. Distinct from [`Self::AlgebraicCoarsening`], which is a bracket that
    /// could not be narrowed -- this one is a representable answer the slice
    /// declines to represent, and it is the route's dominant cause on the real
    /// corpus (ADR-2121).
    AlgebraicWitness,
    /// An ALGEBRAIC sample was accepted by the cell scan, but replaying it
    /// through the ground evaluator against the ORIGINAL assertions did not
    /// resolve -- the evaluator reported an overflow, or an operation for which
    /// it has no exact algebraic rule (ADR-2134).
    ///
    /// Distinct from [`Self::AlgebraicReplayRefuted`], which is the evaluator
    /// deciding the assertion FALSE. This one is "we do not know"; that one is
    /// "we know, and it is wrong", and the two say different things about what
    /// would fix them.
    AlgebraicReplayUndecided,
    /// An ALGEBRAIC sample the cell scan accepted was replayed through the
    /// ground evaluator and an original assertion evaluated to `false`
    /// (ADR-2134).
    ///
    /// This is a **producer disagreement**, not a budget: the scan selected a
    /// cell in which every collected atom holds, so the assertions it was
    /// collected from must hold too. A row here means the atom collection lost
    /// something the assertion still says. The verdict is DROPPED either way --
    /// the replay is the authority and it refused -- but the cause is named
    /// apart so a nonzero count is visible as the defect it is.
    AlgebraicReplayRefuted,
}

impl CadDecline {
    /// A stable, matchable key. **Exhaustive, so a new cause does not compile
    /// until it is named here** (ADR-2060's method).
    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::NotAttempted => "not-attempted",
            Self::NonConjunctive => "non-conjunctive",
            Self::Deadline => "deadline",
            Self::CellBudget => "cell-budget",
            Self::CriticalCountCap => "critical-count-cap",
            Self::CoefficientRange => "coefficient-range",
            Self::RootIsolation => "root-isolation",
            Self::RootOrdering => "root-ordering",
            Self::Projection => "projection",
            Self::ProjectionSylvesterDim => "projection-sylvester-dim",
            Self::ProjectionResultantZero => "projection-resultant-zero",
            Self::ProjectionDerivative => "projection-derivative",
            Self::ProjectionArithmetic => "projection-arithmetic",
            Self::NullifiedResidual => "nullified-residual",
            Self::AlgebraicCoarsening => "algebraic-coarsening",
            Self::IndeterminateSign => "indeterminate-sign",
            Self::SliceBounds => "slice-bounds",
            Self::CertificateRejected => "certificate-rejected",
            Self::ClauseLoopShape => "clause-loop-shape",
            Self::ClauseLoopBudget => "clause-loop-budget",
            Self::ClauseLoopCertificateRejected => "clause-loop-certificate-rejected",
            Self::ClauseLoopUnattributed => "clause-loop-unattributed",
            Self::ClauseLoopReplayFailed => "clause-loop-replay-failed",
            Self::AlgebraicWitness => "algebraic-witness",
            Self::AlgebraicReplayUndecided => "algebraic-replay-undecided",
            Self::AlgebraicReplayRefuted => "algebraic-replay-refuted",
            Self::UnsatWithheldByArm => "unsat-withheld-by-arm",
        }
    }

    /// Every cause, for a test that derives its population from the authority
    /// rather than from a maintainer's memory.
    #[cfg(test)]
    pub(crate) const ALL: &'static [Self] = &[
        Self::NotAttempted,
        Self::NonConjunctive,
        Self::Deadline,
        Self::CellBudget,
        Self::CriticalCountCap,
        Self::CoefficientRange,
        Self::RootIsolation,
        Self::RootOrdering,
        Self::Projection,
        Self::ProjectionSylvesterDim,
        Self::ProjectionResultantZero,
        Self::ProjectionDerivative,
        Self::ProjectionArithmetic,
        Self::NullifiedResidual,
        Self::AlgebraicCoarsening,
        Self::IndeterminateSign,
        Self::SliceBounds,
        Self::CertificateRejected,
        Self::AlgebraicWitness,
        Self::AlgebraicReplayUndecided,
        Self::AlgebraicReplayRefuted,
        Self::UnsatWithheldByArm,
        Self::ClauseLoopShape,
        Self::ClauseLoopBudget,
        Self::ClauseLoopCertificateRejected,
        Self::ClauseLoopUnattributed,
        Self::ClauseLoopReplayFailed,
    ];
}

thread_local! {
    static CAD_DECLINE: core::cell::Cell<CadDecline> =
        const { core::cell::Cell::new(CadDecline::NotAttempted) };

    /// The CLAUSE LOOP's own cause, in a slot of its own.
    ///
    /// ADR-2131 measured why this is necessary and not decoration.
    /// [`CAD_DECLINE`] is STICKY -- `record_cad_decline` writes only into an
    /// empty slot -- and the clause loop runs only after
    /// `decide_single_cell` has already filled it with
    /// [`CadDecline::NonConjunctive`]. So on the `clause-loop` arm every one of
    /// the loop's own causes was recorded into a slot that could not take it and
    /// the trace reported `non-conjunctive` for all of them: the arm was
    /// observable only through its verdicts, and a sizing scan asking "what did
    /// the loop do with these files" could not be answered at all.
    ///
    /// Resetting the shared slot instead would have destroyed the single-cell
    /// route's attribution, which other tables read. Two slots costs nothing and
    /// loses neither.
    static CLAUSE_DECLINE: core::cell::Cell<CadDecline> =
        const { core::cell::Cell::new(CadDecline::NotAttempted) };
}

/// Clear the slots. Called at the top of every entry point that can attribute.
pub(crate) fn reset_cad_decline() {
    CAD_DECLINE.with(|slot| slot.set(CadDecline::NotAttempted));
    CLAUSE_DECLINE.with(|slot| slot.set(CadDecline::NotAttempted));
}

/// Record the clause loop's own cause, unless one is already recorded.
///
/// First writer wins, as in [`record_cad_decline`]: the innermost refusal is the
/// informative one.
pub(crate) fn record_clause_decline(reason: CadDecline) {
    CLAUSE_DECLINE.with(|slot| {
        if slot.get() == CadDecline::NotAttempted {
            slot.set(reason);
        }
    });
}

/// The clause loop's recorded cause, leaving the slot as it is.
pub(crate) fn clause_decline() -> CadDecline {
    CLAUSE_DECLINE.with(core::cell::Cell::get)
}

/// Record `reason`, unless a more specific (inner) one is already recorded.
pub(crate) fn record_cad_decline(reason: CadDecline) {
    CAD_DECLINE.with(|slot| {
        if slot.get() == CadDecline::NotAttempted {
            slot.set(reason);
        }
    });
}

/// The recorded cause, leaving the slot as it is.
pub(crate) fn cad_decline() -> CadDecline {
    CAD_DECLINE.with(core::cell::Cell::get)
}

/// Record `reason` when `value` is `None`, and hand `value` back unchanged.
///
/// The identity on `Some` is what makes this safe to sprinkle over a decision
/// procedure: there is no arm in which it constructs, drops or alters a value.
fn note<T>(reason: CadDecline, value: Option<T>) -> Option<T> {
    if value.is_none() {
        record_cad_decline(reason);
    }
    value
}

// ---------------------------------------------------------------------------
// The cell cap as a lever (ADR-2110)
// ---------------------------------------------------------------------------

/// The N-variable decomposition's bounded-cost policy, read once from
/// `AXEYUM_NRA_CAD`.
#[derive(Clone, Copy, Debug)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "this is a POLICY TABLE, not a state machine: each bool is one \
              named, independently-selectable dimension of an A/B arm, and the \
              lint's usual fix -- collapsing them into an enum of states -- \
              would destroy exactly the property every arm here is built on, \
              that two arms differ in EXACTLY one field"
)]
pub(crate) struct CadPolicy {
    /// The arm's name, as `AXEYUM_NRA_CAD` spells it.
    pub(crate) arm: &'static str,
    /// Total cells the whole recursion may produce.
    pub(crate) cell_cap: usize,
    /// Whether the model-constructing single-cell route (ADR-2121) runs ahead of
    /// the enumerative decomposition.
    pub(crate) single_cell: bool,
    /// Whether that route may emit `unsat`.
    ///
    /// The two halves of the route have different assurance levels and this is
    /// what separates them. A `sat` is a rational model replayed through the
    /// ground evaluator against the original assertions -- **exact**. An `unsat`
    /// is gated on `nra_cell_cert`, whose delineability test is **sampling**. So
    /// an arm can take the exact half and leave the sampled half behind, and the
    /// `single-cell-sat` arm is exactly that.
    pub(crate) emit_unsat: bool,
    /// Whether a cell whose representative point is an ALGEBRAIC root may be
    /// accepted as the FINAL coordinate of a model (ADR-2134).
    ///
    /// Off, the route refuses such a cell as [`CadDecline::AlgebraicWitness`] --
    /// measured at 7 of the pinned 200 `QF_NRA` files on the shipped default,
    /// 6 of them currently `unknown`, which is this lever's ceiling.
    ///
    /// On, it is accepted only at the LAST level, where the sample is complete
    /// and no deeper level has to substitute the coordinate into a polynomial,
    /// and only if the exact replay through the ground evaluator accepts every
    /// ORIGINAL assertion at that point. So this can only turn a decline into a
    /// `sat` whose model was checked the same way every other `sat` from this
    /// route is checked -- it emits no `unsat` and cannot flip a verdict.
    pub(crate) algebraic_witness: bool,
    /// Whether the clause loop ([`crate::nra_clause_loop`]) is offered the query
    /// when the conjunctive route declines `non-conjunctive` (ADR-2126).
    ///
    /// Strictly additive by construction: the loop runs only AFTER the
    /// conjunctive route has refused, so an arm with it on decides everything
    /// the same arm without it decides, plus possibly more. Its `unsat` is not
    /// emitted at all, so it cannot flip a verdict either.
    pub(crate) clause_loop: bool,
}

impl CadPolicy {
    /// The shipped arm: byte-identical to the pre-ADR-2110 engine.
    pub(crate) const DEFAULT: Self = Self {
        arm: "default",
        cell_cap: MAX_CAD_CELLS,
        single_cell: false,
        emit_unsat: true,
        algebraic_witness: false,
        clause_loop: false,
    };

    /// 16x the cells. Raising the cap can only let the decomposition VISIT more
    /// cells before declining, and a definite verdict is returned only after
    /// complete coverage -- so this arm can turn an `unknown` into a verdict and
    /// can never flip one. It ships OFF because the cost is unmeasured, not
    /// because the verdict is in doubt.
    pub(crate) const WIDE: Self = Self {
        arm: "wide",
        cell_cap: MAX_CAD_CELLS * 16,
        single_cell: false,
        emit_unsat: true,
        algebraic_witness: false,
        clause_loop: false,
    };

    /// ADR-2121's arm: run [`crate::nra_single_cell`] ahead of the enumerative
    /// decomposition, with the SAME cell cap as `default` so the two arms differ
    /// in exactly one thing -- whether the model-constructing route is offered
    /// the query at all. It ships OFF; the A/B is one binary and one env var.
    pub(crate) const SINGLE_CELL: Self = Self {
        arm: "single-cell",
        cell_cap: MAX_CAD_CELLS,
        single_cell: true,
        emit_unsat: true,
        algebraic_witness: false,
        clause_loop: false,
    };

    /// The **exact half only**: run the route, take its `sat` (a rational model
    /// replayed against the original assertions), and withhold its `unsat` (which
    /// is gated on a sampling delineability check) as a typed decline.
    ///
    /// This is not a weaker `single-cell`; it is a differently-assured one. It
    /// adds no verdict whose justification is a finite sample, so it can carry a
    /// default in a way the full arm cannot.
    pub(crate) const SINGLE_CELL_SAT: Self = Self {
        arm: "single-cell-sat",
        cell_cap: MAX_CAD_CELLS,
        single_cell: true,
        emit_unsat: false,
        algebraic_witness: false,
        clause_loop: false,
    };

    /// ADR-2126's arm: the shipped route PLUS the clause loop
    /// ([`crate::nra_clause_loop`]) behind it, for the queries the conjunctive
    /// route refuses as `non-conjunctive`.
    ///
    /// **ADR-2131 rebased this arm from [`Self::SINGLE_CELL_SAT`] onto
    /// [`Self::SINGLE_CELL`]** by flipping `emit_unsat` to `true`, and the reason
    /// is that the A/B was otherwise CONFOUNDED. ADR-2126 built the arm when
    /// `CAD_DEFAULT` was `SINGLE_CELL_SAT`; ADR-2126 then moved the default to
    /// `SINGLE_CELL`. From that moment an A/B of default-against-`clause-loop`
    /// differed in TWO fields -- `emit_unsat` AND `clause_loop` -- so the
    /// single-cell route's `unsat` half would have been switched OFF in the
    /// treatment arm and every verdict it contributes would have read as a loss
    /// caused by the loop.
    ///
    /// It now differs from [`Self::SINGLE_CELL`], which IS the shipped default,
    /// in exactly `clause_loop`: same cell cap, same `single_cell`, same
    /// `emit_unsat`. So an A/B between them prices the loop alone, and the loop
    /// runs only where the conjunctive route has already refused with
    /// [`CadDecline::NonConjunctive`] — strictly additive.
    ///
    /// Its `unsat` is no longer withheld. It is emitted only when
    /// [`crate::nra_clause_cert::check_clause_refutation`] accepts a certificate
    /// covering the abstraction, every theory lemma and the propositional
    /// refutation (ADR-2131), so the arm cannot widen what is answered without
    /// widening what is checked.
    pub(crate) const CLAUSE_LOOP: Self = Self {
        arm: "clause-loop",
        cell_cap: MAX_CAD_CELLS,
        single_cell: true,
        emit_unsat: true,
        algebraic_witness: false,
        clause_loop: true,
    };

    /// ADR-2134's arm: the shipped `single-cell` route PLUS the algebraic final
    /// coordinate. It differs from [`Self::SINGLE_CELL`] in exactly
    /// `algebraic_witness`: same cell cap, same `single_cell`, same
    /// `emit_unsat`, same `clause_loop`. So an A/B between the two prices the
    /// algebraic witness alone.
    ///
    /// Strictly additive: the acceptance sits on the branch that otherwise
    /// records [`CadDecline::AlgebraicWitness`] and returns `None`, so every
    /// query the shipped arm decides this arm decides identically, and the only
    /// new outcome is a `sat`. That `sat` is gated on the exact replay of every
    /// ORIGINAL assertion at the algebraic point through the ground evaluator,
    /// which is the same gate every other `sat` from this route passes -- with
    /// the coordinate evaluated by exact algebraic field arithmetic (ADR-0038)
    /// rather than rational arithmetic. No `unsat` is added, so no verdict can
    /// flip.
    pub(crate) const ALGEBRAIC_WITNESS: Self = Self {
        arm: "algebraic-witness",
        cell_cap: MAX_CAD_CELLS,
        single_cell: true,
        emit_unsat: true,
        algebraic_witness: true,
        clause_loop: false,
    };

    /// **Every arm, and the authority on what an arm is.**
    ///
    /// [`parse_cad_arm`] resolves a name by scanning this list, and
    /// `every_arm_name_is_a_value_the_parser_accepts` iterates it. So an arm
    /// added here is selectable and covered the moment it exists, and an arm NOT
    /// here is unreachable by name -- the two cannot drift apart.
    ///
    /// That is not a stylistic preference. Until ADR-2134 the coverage test held
    /// a LITERAL list of four arms, and `CLAUSE_LOOP` -- added by ADR-2126 --
    /// was not in it. The test named "every arm" was measuring the maintainer's
    /// memory, which is the one thing a test of that name must not do.
    pub(crate) const ALL: &'static [Self] = &[
        Self::DEFAULT,
        Self::WIDE,
        Self::SINGLE_CELL,
        Self::SINGLE_CELL_SAT,
        Self::CLAUSE_LOOP,
        Self::ALGEBRAIC_WITNESS,
    ];
}

/// The arm used when `AXEYUM_NRA_CAD` is unset or unrecognized.
///
/// **ADR-2126 moved this from [`CadPolicy::SINGLE_CELL_SAT`] to
/// [`CadPolicy::SINGLE_CELL`]** — the route's `unsat` half now reaches the
/// default. The reason ADR-2121 withheld it is gone: [`crate::nra_cell_cert`]'s
/// delineability test is no longer sampling (check 6a), the old probe survives
/// only as an independent cross-check (6b), and a covering whose generalisation
/// would reach past the argument is REJECTED rather than assumed (6c).
///
/// The measured basis, on two independent 200-file `QF_NRA` draws:
///
/// * pinned draw 121 → 122, and the three-pass recheck classifies every mover —
///   **2 STABLE-GAIN, 0 STABLE-LOSS, 1 BOTH-DECIDE**, exit status 0 on all 18
///   runs. The BOTH-DECIDE row is the sweep's apparent loss: arm B decides it
///   `unsat` 3 of 3 on a quiet core, and `--trace` shows BOTH arms declining it
///   at `nra-real-root` in microseconds with its `unsat` coming from a later
///   rung at 18.8 s of a 24 s budget;
/// * held-out draw (fresh 200, seeded, disjoint — checked) 109 → 109 with
///   **zero movers of any kind**;
/// * `QF_NIA` 79 → 79 and the `QF_LRA` control 107 → 107, neither moving a row;
/// * **0 `sat`↔`unsat` flips and 0 disagreements against declared `:status`
///   over 809 comparable verdicts** across all four sweeps.
///
/// Read the honest shape of the gain, because it is small and specific: the two
/// files are single-level refutations closed entirely by ATOM cells, so the
/// delineability check never runs on either. They were never gated on a sample.
/// What the exact check buys is that this arm's `unsat` can carry a default at
/// all — for that class because it needed nothing, and for every other class
/// because 6a is exact. See ADR-2126 §4.
///
/// [`CadPolicy::SINGLE_CELL_SAT`] and [`CadPolicy::DEFAULT`] both remain
/// selectable by name through EXPLICIT arms in [`parse_cad_arm`], so an A/B can
/// still ask for either.
///
/// Superseded context — **ADR-2121 moved this from [`CadPolicy::DEFAULT`] to
/// [`CadPolicy::SINGLE_CELL_SAT`]**, on a measured +4 with 0 stable losses, 0
/// flips and 0 `:status` disagreements — and, decisively, on the fact that every
/// verdict the new default adds is a `sat` replayed exactly against the original
/// assertions. The half of that route whose justification is a finite sample
/// (`unsat`, gated on `nra_cell_cert`'s sampling delineability check) is
/// withheld here as [`CadDecline::UnsatWithheldByArm`] and reaches
/// no default.
///
/// The cell cap is unchanged at [`MAX_CAD_CELLS`], so this is a route change and
/// not a budget change. `AXEYUM_NRA_CAD=default` still selects the pre-ADR-2121
/// engine, by an EXPLICIT arm in [`parse_cad_arm`] rather than by the fallback.
/// See the `CAD_DEFAULT` row of `config_registry`.
pub(crate) const CAD_DEFAULT: CadPolicy = CadPolicy::SINGLE_CELL;

/// The CAD policy in force, read once from `AXEYUM_NRA_CAD`.
pub(crate) fn cad_policy() -> CadPolicy {
    static POLICY: std::sync::OnceLock<CadPolicy> = std::sync::OnceLock::new();
    *POLICY
        .get_or_init(|| std::env::var("AXEYUM_NRA_CAD").map_or(CAD_DEFAULT, |v| parse_cad_arm(&v)))
}

/// Map an `AXEYUM_NRA_CAD` value to its arm. An unrecognised value is the
/// shipped arm, never a treatment.
///
/// Split out of [`cad_policy`] so the arm-separation tests can exercise the
/// PARSER rather than the process environment: the policy is read once per
/// process through a `OnceLock`, so a test that set the variable would measure
/// whichever test ran first.
fn parse_cad_arm(value: &str) -> CadPolicy {
    // Scanned rather than spelled out: [`CadPolicy::ALL`] is the authority on
    // what arms exist, and a hand-written `else if` chain beside it is a second
    // list that can disagree with the first.
    //
    // `default` resolves through this scan like any other arm, which is what
    // keeps `AXEYUM_NRA_CAD=default` selecting the pre-ADR-2121 engine instead
    // of falling through to whatever `CAD_DEFAULT` currently is -- without that,
    // every A/B's arm A would silently become its arm B.
    for policy in CadPolicy::ALL {
        if value.eq_ignore_ascii_case(policy.arm) {
            return *policy;
        }
    }
    // An unrecognised value is the shipped arm, never a treatment.
    CAD_DEFAULT
}

/// One rational sample point: a binding of each (already-eliminated / sampled)
/// variable to an exact rational, interior to an open cell of the arrangement.
type SamplePoint = BTreeMap<SymbolId, Rational>;

/// The outcome of visiting one full sample point in the recursive decomposition.
enum Visit {
    /// Keep enumerating cells.
    Continue,
    /// Stop the whole enumeration early (a satisfying witness was found).
    Stop,
}

/// Which rational cells a recursive CAD visitor enumerates on each axis.
#[derive(Clone, Copy)]
enum RationalCellSelection {
    /// Strict systems need only rational interiors of open cells.
    OpenOnly,
    /// Mixed/non-strict systems also need every rational critical section and
    /// decline if any critical value is algebraic.
    OpenAndRationalSections,
}

impl RationalCellSelection {
    fn samples(self, crit: &[Root]) -> Option<Vec<Rational>> {
        match self {
            RationalCellSelection::OpenOnly => cell_samples(crit),
            RationalCellSelection::OpenAndRationalSections => nonstrict_axis_samples(crit),
        }
    }
}

/// Recursive cylindrical decomposition for an ALL-STRICT system: invoke `visit`
/// once per open cell of the arrangement of the zero sets of `polys` over `vars`,
/// passing a RATIONAL interior sample point (covering ℝ^|vars| off the projection
/// zeros). Returns `Some(true)` if a visit asked to stop (witness found),
/// `Some(false)` if every cell was visited without stopping, or `None` to DECLINE
/// on any completeness doubt (see the module block above).
///
/// The visitor pattern lets the decision SHORT-CIRCUIT on the first satisfying
/// point (Sat) without materializing every cell, while still visiting EVERY cell
/// when none satisfies (the exhaustive Unsat). `vars` is the ordered set of
/// variables still to decompose (deterministic `BTreeSet` order ⇒ a fixed
/// elimination order); `partial` is the rational binding accumulated by outer
/// levels (the cells visited extend it); `budget` bounds the TOTAL cell count
/// across the whole recursion.
fn visit_open_cells(
    polys: &[MultiPoly],
    vars: &BTreeSet<SymbolId>,
    partial: &SamplePoint,
    budget: &CellBudget,
    visit: &mut dyn FnMut(&SamplePoint) -> Option<Visit>,
) -> Option<bool> {
    visit_rational_cells(
        polys,
        vars,
        partial,
        budget,
        RationalCellSelection::OpenOnly,
        visit,
    )
}

/// Shared rational recursive decomposition. Coverage is an explicit policy;
/// projection, nullification declines, variable order, budget charges, and
/// visitor short-circuiting are identical for both callers.
fn visit_rational_cells(
    polys: &[MultiPoly],
    vars: &BTreeSet<SymbolId>,
    partial: &SamplePoint,
    budget: &CellBudget,
    selection: RationalCellSelection,
    visit: &mut dyn FnMut(&SamplePoint) -> Option<Visit>,
) -> Option<bool> {
    if isolate_deadline_reached() {
        return note(CadDecline::Deadline, None);
    }
    if vars.is_empty() {
        budget.charge()?;
        return Some(matches!(visit(partial)?, Visit::Stop));
    }
    if vars.len() == 1 {
        let var = *vars.iter().next().unwrap();
        let mut roots: Vec<Root> = Vec::new();
        for p in polys {
            if isolate_deadline_reached() {
                return note(CadDecline::Deadline, None);
            }
            if degree_in(p, var) == 0 {
                continue;
            }
            let ipoly = note(
                CadDecline::CoefficientRange,
                p.to_single_var_integer_poly(var),
            )?;
            if ipoly.len() <= 1 {
                continue;
            }
            roots.extend(note(CadDecline::RootIsolation, isolate_roots(&ipoly))?);
        }
        let crit = note(CadDecline::RootOrdering, dedup_sorted_roots(&roots))?;
        let samples = note(CadDecline::CriticalCountCap, selection.samples(&crit))?;
        for s in samples {
            if isolate_deadline_reached() {
                return note(CadDecline::Deadline, None);
            }
            budget.charge()?;
            let mut pt = partial.clone();
            pt.insert(var, s);
            if matches!(visit(&pt)?, Visit::Stop) {
                return Some(true);
            }
        }
        return Some(false);
    }

    let elim = *vars.iter().next().unwrap();
    let mut rest: BTreeSet<SymbolId> = vars.clone();
    rest.remove(&elim);
    let projected = note(CadDecline::Projection, project_strict(polys, elim, &rest))?;

    visit_rational_cells(
        &projected,
        &rest,
        partial,
        budget,
        selection,
        &mut |base_pt| {
            if isolate_deadline_reached() {
                return note(CadDecline::Deadline, None);
            }
            let mut roots: Vec<Root> = Vec::new();
            for p in polys {
                if isolate_deadline_reached() {
                    return note(CadDecline::Deadline, None);
                }
                if degree_in(p, elim) == 0 {
                    continue;
                }
                let residual = note(
                    CadDecline::CoefficientRange,
                    substitute_rationals(p, base_pt),
                )?;
                if degree_in(&residual, elim) == 0 {
                    return note(CadDecline::NullifiedResidual, None);
                }
                let ipoly = note(
                    CadDecline::CoefficientRange,
                    residual.to_single_var_integer_poly(elim),
                )?;
                if ipoly.len() <= 1 {
                    return note(CadDecline::NullifiedResidual, None);
                }
                roots.extend(note(CadDecline::RootIsolation, isolate_roots(&ipoly))?);
            }
            let crit = note(CadDecline::RootOrdering, dedup_sorted_roots(&roots))?;
            let samples = note(CadDecline::CriticalCountCap, selection.samples(&crit))?;
            for s in samples {
                if isolate_deadline_reached() {
                    return note(CadDecline::Deadline, None);
                }
                budget.charge()?;
                let mut pt = base_pt.clone();
                pt.insert(elim, s);
                if matches!(visit(&pt)?, Visit::Stop) {
                    return Some(Visit::Stop);
                }
            }
            Some(Visit::Continue)
        },
    )
}

/// Sort isolated `roots` ascending and deduplicate EQUAL critical values (a shared
/// root of two polys) so cell samples land in genuinely distinct open cells. `None`
/// if any pair cannot be ordered exactly (caller declines).
pub(crate) fn dedup_sorted_roots(roots: &[Root]) -> Option<Vec<Root>> {
    let ordered = sort_roots(roots, None)?;
    let mut crit: Vec<Root> = Vec::new();
    for r in ordered {
        match crit.last() {
            Some(prev) if compare_roots(prev, &r)? == Ordering::Equal => {}
            _ => crit.push(r),
        }
    }
    Some(crit)
}

/// Project the elimination variable `elim` out of `polys`, returning the
/// projection polynomials over the remaining variables `rest`: each `p`'s leading
/// coefficient in `elim`, discriminant in `elim` (`Res_elim(p, ∂p/∂elim)`), and
/// every pairwise resultant `Res_elim(p, q)` — plus any `p` CONSTANT in `elim`
/// contributed as itself (its e-independent critical locus). `None` declines on a
/// nullified discriminant / resultant (non-isolated coincidence) or any overflow.
fn project_strict(
    polys: &[MultiPoly],
    elim: SymbolId,
    rest: &BTreeSet<SymbolId>,
) -> Option<Vec<MultiPoly>> {
    if isolate_deadline_reached() {
        return None; // #85: bail the recursive projection on timeout
    }
    // Coprime-split the projection INPUTS at every recursion level: a shared factor
    // between two of them (which arises freshly among the PROJECTED polynomials, not
    // only among the original atoms) makes their pairwise resultant vanish
    // (`Res ≡ 0`) and would force a decline. The split preserves the union of zero
    // sets — hence the whole cell arrangement — so projecting the split factors is a
    // valid (McCallum-style irreducible-factor) projection for the same arrangement,
    // never a wrong verdict. See [`coprime_split`].
    let split = coprime_split(polys);
    let polys: &[MultiPoly] = &split;
    let mut proj: Vec<MultiPoly> = Vec::new();
    for p in polys {
        if isolate_deadline_reached() {
            return None;
        }
        if degree_in(p, elim) == 0 {
            // Constant in `elim`: its zero set is e-independent and IS a critical
            // locus in `rest` (the strict atom can flip across it). Keep it whole so
            // the projected cover is complete. Skip a constant-in-EVERYTHING poly.
            if !p.vars().is_empty() {
                push_proj(&mut proj, p.clone());
            }
            continue;
        }
        // Leading coefficient of `p` in `elim` (a MultiPoly in `rest`): its zeros
        // are where deg_elim(p) drops (a delineability boundary).
        let lead = leading_coeff_in(p, elim);
        if !lead.is_zero() && !lead.vars().is_empty() {
            push_proj(&mut proj, lead);
        }
        // Discriminant of `p` in `elim` = Res_elim(p, ∂p/∂elim).
        let dp = derivative_in(p, elim)?;
        if degree_in(&dp, elim) == 0 {
            // p linear in `elim`: its single e-root never collides ⇒ no discriminant
            // boundary. Nothing to add.
        } else {
            match multi_resultant(p, &dp, elim)? {
                ResultantOutcome::Poly(disc) => push_proj(&mut proj, disc),
                ResultantOutcome::Zero => return None, // repeated e-root for all rest
                ResultantOutcome::NonzeroConstant => {}
            }
        }
    }
    // Pairwise resultants Res_elim(p, q).
    for i in 0..polys.len() {
        for j in (i + 1)..polys.len() {
            if isolate_deadline_reached() {
                return None;
            }
            if degree_in(&polys[i], elim) == 0 || degree_in(&polys[j], elim) == 0 {
                continue; // a constant-in-elim factor shares no e-root to track
            }
            match multi_resultant(&polys[i], &polys[j], elim)? {
                ResultantOutcome::Poly(res) => push_proj(&mut proj, res),
                ResultantOutcome::Zero => return None, // shared e-factor for all rest
                ResultantOutcome::NonzeroConstant => {}
            }
        }
    }
    // Every projection polynomial must live in `rest` (no `elim`, no foreign var):
    // verify so the recursion stays well-formed (defense-in-depth — the resultant
    // already eliminates `elim`, and the inputs are restricted to `vars`).
    for q in &proj {
        if isolate_deadline_reached() {
            return None;
        }
        let qv = q.vars();
        if !qv.is_subset(rest) {
            return None;
        }
    }
    Some(proj)
}

/// Add `p` to the projection set, deduplicating by structure (avoid re-isolating
/// the same critical locus). A constant `p` (no variables) is dropped — it never
/// flips sign, so it contributes no critical value.
fn push_proj(proj: &mut Vec<MultiPoly>, p: MultiPoly) {
    if p.vars().is_empty() {
        return;
    }
    if !proj.iter().any(|q| q.terms == p.terms) {
        proj.push(p);
    }
}

/// The leading coefficient of `p` viewed as a univariate polynomial in `elim`: the
/// coefficient (a [`MultiPoly`] in the other variables) of `elim^d`, `d =
/// deg_elim(p)`. The zero poly maps to the zero poly.
fn leading_coeff_in(p: &MultiPoly, elim: SymbolId) -> MultiPoly {
    let d = degree_in(p, elim);
    let mut out = MultiPoly::zero();
    for (k, &c) in &p.terms {
        // Exponent of `elim` in this monomial.
        let mut e = 0u32;
        for &(v, ex) in k {
            if v == elim {
                e = ex;
            }
        }
        if e != d {
            continue;
        }
        // Strip the `elim^d` factor; keep the rest of the monomial. Each surviving
        // `rest` key is distinct (monomials are canonical), so a plain insert is
        // exact (no merge / overflow possible — we only copy an existing coeff).
        let rest: MonoKey = k.iter().copied().filter(|&(v, _)| v != elim).collect();
        out.terms.insert(rest, c);
    }
    out
}

/// The outcome of a multivariate resultant `Res_elim(p, q)` over the remaining
/// variables.
pub(crate) enum ResultantOutcome {
    /// A genuine variable-bearing resultant polynomial in the remaining variables.
    Poly(MultiPoly),
    /// The resultant is identically zero (a shared e-factor for ALL remaining-var
    /// values) — a non-isolated coincidence ⇒ the caller must decline.
    Zero,
    /// The resultant is a nonzero constant — no critical locus in the remaining
    /// variables (p and q never share an e-root). The caller adds nothing.
    NonzeroConstant,
}

/// Hard ceiling on the Sylvester dimension (= `deg_elim(p) + deg_elim(q)`) for the
/// MULTIVARIATE resultant. The determinant is taken by exact Leibniz expansion over
/// the [`MultiPoly`] ring (no division — `MultiPoly` is not a field), which is
/// `O(dim! · dim)` ring multiplications, so the dimension must stay small. Beyond
/// it we decline (bounded — no OOM / hang). For the degree-2 conic systems this
/// slice targets, `deg_elim ≤ 2` ⇒ `dim ≤ 4` (`4! = 24` permutations).
const MAX_MULTI_SYLVESTER_DIM: usize = 6;

/// `Res_elim(p, q)` as a [`MultiPoly`] in the remaining variables, by the Sylvester
/// determinant over the [`MultiPoly`] polynomial ring (each Sylvester entry is a
/// `MultiPoly` coefficient in the remaining variables, computed exactly with no
/// division). Returns the classified [`ResultantOutcome`], or `None` on overflow /
/// the dimension cap. Both `p` and `q` must have positive degree in `elim`.
pub(crate) fn multi_resultant(
    p: &MultiPoly,
    q: &MultiPoly,
    elim: SymbolId,
) -> Option<ResultantOutcome> {
    multi_resultant_classified(p, q, elim).ok()
}

/// Why [`multi_resultant_classified`] could not produce a resultant at all.
///
/// [`multi_resultant`] collapses all three into `None`. They are kept apart here
/// because they say **different things about what would fix them**, and a bundle
/// whose members have different fixes is an upper bound on each of them rather
/// than a measurement of any (ADR-2126, splitting ADR-2121's
/// `CadDecline::Projection`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ResultantDecline {
    /// `deg_elim(p) + deg_elim(q)` exceeds [`MAX_MULTI_SYLVESTER_DIM`]. **This is
    /// the one a fraction-free (Bareiss) determinant over the [`MultiPoly`] ring
    /// would remove**, because the cap exists only to bound the factorial cost of
    /// the exact Leibniz expansion.
    SylvesterDim,
    /// One of the two arguments does not genuinely have positive degree in
    /// `elim`, so there is no Sylvester matrix to build. A caller that filtered
    /// on `degree_in(..) > 0` cannot reach this.
    Degenerate,
    /// Exact arithmetic ran out: a degree overflow while viewing a polynomial in
    /// `elim`, or a coefficient overflow inside the determinant. A wider
    /// determinant would NOT fix this one.
    Arithmetic,
}

impl ResultantDecline {
    /// A stable, matchable key. Test-only: the production path maps the decline
    /// onto a [`CadDecline`], which carries the wire name the trace prints.
    #[cfg(test)]
    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::SylvesterDim => "sylvester-dim",
            Self::Degenerate => "degenerate",
            Self::Arithmetic => "arithmetic",
        }
    }
}

/// [`multi_resultant`], but reporting **which** of the three declines fired.
///
/// The classification is the whole point: the dimension cap is a bounded-cost
/// refusal a better determinant removes, and an overflow is not.
pub(crate) fn multi_resultant_classified(
    p: &MultiPoly,
    q: &MultiPoly,
    elim: SymbolId,
) -> Result<ResultantOutcome, ResultantDecline> {
    // Vec<MultiPoly>, LSB-first in elim.
    let pc = multipoly_in_elim(p, elim).ok_or(ResultantDecline::Arithmetic)?;
    let qc = multipoly_in_elim(q, elim).ok_or(ResultantDecline::Arithmetic)?;
    let m = pc
        .len()
        .checked_sub(1)
        .ok_or(ResultantDecline::Degenerate)?; // deg_elim(p)
    let n = qc
        .len()
        .checked_sub(1)
        .ok_or(ResultantDecline::Degenerate)?; // deg_elim(q)
    if m == 0 || n == 0 {
        return Err(ResultantDecline::Degenerate); // not genuinely of positive e-degree
    }
    let dim = m.checked_add(n).ok_or(ResultantDecline::Arithmetic)?;
    if dim > MAX_MULTI_SYLVESTER_DIM {
        return Err(ResultantDecline::SylvesterDim);
    }
    // Build the (m+n) × (m+n) Sylvester matrix of `pc` (MSB-first rows) over `qc`.
    // Mirror the univariate layout: `n` shifted rows of `p`'s coefficients, then
    // `m` shifted rows of `q`'s coefficients (coefficients written MSB-first).
    let mut mat: Vec<Vec<MultiPoly>> = vec![vec![MultiPoly::zero(); dim]; dim];
    // p occupies the first `n` rows; q the next `m` rows.
    for (row, slot) in (0..n).zip(0..n) {
        for (i, c) in pc.iter().rev().enumerate() {
            mat[row][slot + i] = c.clone();
        }
    }
    for (row, slot) in (0..m).zip(0..m) {
        for (i, c) in qc.iter().rev().enumerate() {
            mat[n + row][slot + i] = c.clone();
        }
    }
    let det = multipoly_determinant(&mat).ok_or(ResultantDecline::Arithmetic)?;
    if det.is_zero() {
        return Ok(ResultantOutcome::Zero);
    }
    if det.vars().is_empty() {
        return Ok(ResultantOutcome::NonzeroConstant);
    }
    Ok(ResultantOutcome::Poly(det))
}

/// View `p` as a univariate polynomial in `elim` with [`MultiPoly`] coefficients
/// (in the other variables), LSB-first by the exponent of `elim`. `None` on a
/// degree overflow.
pub(crate) fn multipoly_in_elim(p: &MultiPoly, elim: SymbolId) -> Option<Vec<MultiPoly>> {
    let de = usize::try_from(degree_in(p, elim)).ok()?;
    let mut out: Vec<MultiPoly> = vec![MultiPoly::zero(); de + 1];
    for (k, &c) in &p.terms {
        let mut e = 0u32;
        let mut rest: MonoKey = Vec::with_capacity(k.len());
        for &(v, ex) in k {
            if v == elim {
                e = ex;
            } else {
                rest.push((v, ex));
            }
        }
        let ie = usize::try_from(e).ok()?;
        out[ie].add_term(rest, c)?;
    }
    Some(out)
}

/// Hard ceiling on the coprime-split fixpoint iterations (a bounded guard; each
/// successful split strictly lowers a polynomial's total degree or removes one, so
/// the real bound is far smaller — this only defends against a surprise loop).
const MAX_COPRIME_SPLIT_ITERS: usize = 64;

/// The total degree of a monomial key (sum of exponents).
fn mono_key_total_degree(k: &MonoKey) -> u64 {
    k.iter().map(|&(_, e)| u64::from(e)).sum()
}

/// Compare two monomial keys under the graded-lexicographic (grlex) order — an
/// ADMISSIBLE monomial order (well-ordered and multiplicative), required for
/// polynomial division to terminate and to identify the true leading term. Higher
/// total degree is larger; on a tie, the monomial with the larger exponent at the
/// first differing variable (in increasing `SymbolId` order) is larger. The raw
/// `Vec` lex order is NOT admissible (it can rank `xy < y`), so we compare by
/// explicit per-variable exponent lookup.
fn mono_key_cmp_grlex(a: &MonoKey, b: &MonoKey) -> Ordering {
    let da = mono_key_total_degree(a);
    let db = mono_key_total_degree(b);
    if da != db {
        return da.cmp(&db);
    }
    // Equal total degree: lexicographic on the exponent vector over the merged
    // variable set in increasing SymbolId. A missing variable has exponent 0.
    let mut ia = a.iter().peekable();
    let mut ib = b.iter().peekable();
    loop {
        match (ia.peek(), ib.peek()) {
            (None, None) => return Ordering::Equal,
            (Some(&&(va, ea)), Some(&&(vb, eb))) => match va.cmp(&vb) {
                Ordering::Equal => {
                    if ea != eb {
                        return ea.cmp(&eb);
                    }
                    ia.next();
                    ib.next();
                }
                // `a` has variable `va` that `b` lacks (exp 0 in b) ⇒ a larger.
                Ordering::Less => return Ordering::Greater,
                Ordering::Greater => return Ordering::Less,
            },
            // One key exhausted its remaining variables (exponent 0 for the rest);
            // the one with a remaining positive exponent is larger. (Total degrees
            // are equal, so this branch only fires when the shared prefix matched.)
            (Some(_), None) => return Ordering::Greater,
            (None, Some(_)) => return Ordering::Less,
        }
    }
}

/// The leading `(monomial, coefficient)` of `p` under grlex, or `None` for the zero
/// polynomial. Deterministic.
fn multipoly_leading_term_grlex(p: &MultiPoly) -> Option<(MonoKey, Rational)> {
    p.terms
        .iter()
        .max_by(|(ka, _), (kb, _)| mono_key_cmp_grlex(ka, kb))
        .map(|(k, &c)| (k.clone(), c))
}

/// `Some(m_a / m_b)` iff the monomial `m_b` divides `m_a` (every variable's exponent
/// in `m_b` is ≤ that in `m_a`); otherwise `None`. The quotient key is canonical
/// (sorted by `SymbolId`, zero exponents dropped).
fn mono_key_exact_divide(m_a: &MonoKey, m_b: &MonoKey) -> Option<MonoKey> {
    let mut out: MonoKey = Vec::new();
    // Exponent of each variable in `m_a`, minus its exponent in `m_b`.
    let a_map: BTreeMap<SymbolId, u32> = m_a.iter().copied().collect();
    let b_map: BTreeMap<SymbolId, u32> = m_b.iter().copied().collect();
    // Every variable of `m_b` must appear in `m_a` with a ≥ exponent.
    for (&v, &eb) in &b_map {
        let ea = a_map.get(&v).copied().unwrap_or(0);
        if ea < eb {
            return None;
        }
    }
    for (&v, &ea) in &a_map {
        let eb = b_map.get(&v).copied().unwrap_or(0);
        let e = ea - eb; // ea ≥ eb guaranteed for shared vars; b-only vars ruled out
        if e > 0 {
            out.push((v, e));
        }
    }
    Some(out)
}

/// Exact multivariate division over the rational [`MultiPoly`] ring: `Some(quotient)`
/// iff `divisor` divides `dividend` with **zero remainder**; `None` otherwise (a
/// nonzero remainder — i.e. not an exact factor — or an overflow / degree-guard trip).
/// Uses the admissible grlex leading-term order, so it terminates and, when the
/// divisor is a genuine factor, produces the exact quotient regardless of order.
fn multipoly_exact_divide(dividend: &MultiPoly, divisor: &MultiPoly) -> Option<MultiPoly> {
    let (dlead_key, dlead_coeff) = multipoly_leading_term_grlex(divisor)?;
    if dlead_coeff.is_zero() {
        return None;
    }
    let mut remainder = dividend.clone();
    let mut quotient = MultiPoly::zero();
    // Each step cancels `remainder`'s leading term; when the divisor is a true factor
    // the leading monomial strictly decreases under grlex, so the loop terminates. The
    // cap is a bounded hard stop (a non-divisor bails on the first non-dividing lead).
    for _ in 0..(MAX_DEGREE + 2)
        .saturating_mul(dividend.terms.len().max(1))
        .saturating_add(1)
    {
        if isolate_deadline_reached() {
            return None;
        }
        let Some((rlead_key, rlead_coeff)) = multipoly_leading_term_grlex(&remainder) else {
            // Remainder is zero ⇒ exact division succeeded.
            return Some(quotient);
        };
        // The divisor's leading monomial must divide the remainder's leading monomial.
        let factor_key = mono_key_exact_divide(&rlead_key, &dlead_key)?;
        let factor_coeff = rlead_coeff.checked_div(dlead_coeff)?;
        let mut term = MultiPoly::zero();
        term.add_term(factor_key, factor_coeff)?;
        quotient = quotient.add(&term)?;
        remainder = remainder.sub(&term.mul(divisor)?)?;
    }
    None
}

/// Refine a set of decomposition polynomials so no distinct pair shares a common
/// factor detectable by EXACT divisibility: whenever a non-constant `a` divides a
/// distinct non-constant `b` exactly, replace `b` by the cofactor `b / a` (of strictly
/// lower total degree), iterating to a fixpoint. Constants are dropped (a constant
/// never flips sign, so it contributes no CAD critical locus).
///
/// **Soundness.** The union of the zero sets is INVARIANT: `Z(b) = Z(a) ∪ Z(b/a)`, so
/// replacing `{a, b}` by `{a, b/a}` leaves the arrangement (and therefore every cell)
/// unchanged, while each original atom polynomial stays sign-invariant per cell
/// (`sign(b) = sign(a) · sign(b/a)`). The decision still evaluates the ORIGINAL atom
/// polynomials at each rational sample, so no verdict changes — this only lets the
/// projection proceed where a shared factor would otherwise make a pairwise resultant
/// vanish (`Res ≡ 0`) and force a decline.
fn coprime_split(polys: &[MultiPoly]) -> Vec<MultiPoly> {
    // Seed: deduplicate by structure, drop constants.
    let mut set: Vec<MultiPoly> = Vec::new();
    for p in polys {
        if p.vars().is_empty() {
            continue;
        }
        if !set.iter().any(|q| q.terms == p.terms) {
            set.push(p.clone());
        }
    }
    for _ in 0..MAX_COPRIME_SPLIT_ITERS {
        // Returning the current set is sound: every completed split preserves the
        // zero-set arrangement, while an unfinished split can only make a later
        // resultant decline on a shared factor.
        if isolate_deadline_reached() {
            return set;
        }
        let mut split_at: Option<(usize, MultiPoly)> = None;
        'search: for i in 0..set.len() {
            for j in 0..set.len() {
                if isolate_deadline_reached() {
                    return set;
                }
                if i == j {
                    continue;
                }
                // Does `set[i]` divide `set[j]` exactly?
                if let Some(quot) = multipoly_exact_divide(&set[j], &set[i]) {
                    split_at = Some((j, quot));
                    break 'search;
                }
            }
        }
        let Some((j, quot)) = split_at else {
            break; // fixpoint: no pair couples by exact divisibility
        };
        if quot.vars().is_empty() {
            // `set[j]` was a constant multiple of `set[i]` (same zero set) ⇒ drop it.
            set.remove(j);
        } else {
            set[j] = quot;
        }
        // Re-normalize (dedup + drop constants) for the next round.
        let mut fresh: Vec<MultiPoly> = Vec::new();
        for p in &set {
            if p.vars().is_empty() {
                continue;
            }
            if !fresh.iter().any(|q| q.terms == p.terms) {
                fresh.push(p.clone());
            }
        }
        set = fresh;
    }
    set
}

/// Exact determinant of a square matrix over the [`MultiPoly`] ring by Leibniz
/// permutation expansion (no division — `MultiPoly` is not a field). Bounded by the
/// caller's dimension cap. `None` on overflow during the ring arithmetic.
fn multipoly_determinant(mat: &[Vec<MultiPoly>]) -> Option<MultiPoly> {
    if isolate_deadline_reached() {
        return None;
    }
    let n = mat.len();
    if n == 0 {
        return Some(MultiPoly::constant(Rational::integer(1)));
    }
    // Heap's-style recursive permutation enumeration with sign tracking, summing
    // `sign · ∏ mat[i][perm[i]]`. Bounded by the dimension cap (≤ 6 ⇒ ≤ 720 perms).
    let mut col_used = vec![false; n];
    let mut perm = vec![0usize; n];
    let mut acc = MultiPoly::zero();
    multipoly_det_rec(mat, &mut col_used, &mut perm, 0, false, &mut acc)?;
    Some(acc)
}

/// Recursive Leibniz term accumulation for [`multipoly_determinant`]. `parity` is
/// the running permutation sign (false = even, true = odd); at depth `n` we add the
/// signed product of the chosen entries to `acc`. `None` on overflow.
fn multipoly_det_rec(
    mat: &[Vec<MultiPoly>],
    col_used: &mut [bool],
    perm: &mut [usize],
    row: usize,
    parity: bool,
    acc: &mut MultiPoly,
) -> Option<()> {
    if isolate_deadline_reached() {
        return None;
    }
    let n = mat.len();
    if row == n {
        // Product of the chosen entries along the permutation.
        let mut prod = MultiPoly::constant(Rational::integer(1));
        for (r, &c) in perm.iter().enumerate() {
            if isolate_deadline_reached() {
                return None;
            }
            // An early-zero product short-circuits (the zero MultiPoly absorbs).
            if prod.is_zero() {
                break;
            }
            prod = prod.mul(&mat[r][c])?;
        }
        if !prod.is_zero() {
            let signed = if parity { prod.neg()? } else { prod };
            *acc = acc.add(&signed)?;
        }
        return Some(());
    }
    // Count the inversions added by choosing column `col` at this row: the parity
    // flips once per already-used column with a LARGER index (standard transposition
    // parity for building a permutation left-to-right).
    for col in 0..n {
        if isolate_deadline_reached() {
            return None;
        }
        if col_used[col] {
            continue;
        }
        // A zero entry contributes a zero product ⇒ skip (sound: it adds nothing).
        if mat[row][col].is_zero() {
            continue;
        }
        // Inversions added by appending `col`: already-chosen columns with a LARGER
        // index each contribute one transposition (standard left-to-right parity).
        let mut flips = 0usize;
        for (c, &used) in col_used.iter().enumerate() {
            if used && c > col {
                flips += 1;
            }
        }
        col_used[col] = true;
        perm[row] = col;
        let next_parity = parity ^ (flips % 2 == 1);
        multipoly_det_rec(mat, col_used, perm, row + 1, next_parity, acc)?;
        col_used[col] = false;
    }
    Some(())
}

/// Decide an ALL-STRICT-inequality N ≥ 3-variable component `comp` by the recursive
/// cylindrical decomposition [`open_cell_samples`]. Every atom is `<`, `>`, or `≠`.
///
/// Returns `Some(Sat(bindings))` / `Some(Unsat)` when the decomposition is provably
/// complete (Sat carries a fully-RATIONAL witness, replay-checked by the caller;
/// Unsat is exhaustive by the open-set argument), or `None` to DECLINE on ANY
/// completeness doubt (projection / isolation / sample / nullification / overflow /
/// the cell cap) — never a wrong verdict.
fn decide_strict_cad_nvar(comp: &[&MultiAtom], vars: &BTreeSet<SymbolId>) -> Option<TwoVarVerdict> {
    debug_assert!(vars.len() >= 3);
    debug_assert!(
        comp.iter()
            .all(|a| matches!(a.cmp, Cmp::Lt | Cmp::Gt | Cmp::Ne))
    );

    // The distinct constraint polynomials, coprime-split so a shared factor does not
    // make a pairwise projection resultant vanish (`Res ≡ 0`) and force a decline. The
    // split leaves the cell arrangement unchanged (`Z(a·h) = Z(a) ∪ Z(h)`) and every
    // atom is still evaluated on its ORIGINAL polynomial at each sample, so no verdict
    // shifts — see [`coprime_split`].
    let owned: Vec<MultiPoly> = comp.iter().map(|a| a.poly.clone()).collect();
    let polys = coprime_split(&owned);
    if polys.is_empty() {
        return None;
    }

    let budget = CellBudget::new();
    let mut witness: Option<Vec<(SymbolId, Value)>> = None;

    // Visit each open cell's rational interior sample, SHORT-CIRCUITING on the first
    // point that satisfies the whole strict system. A `None` from the visitor (an
    // indeterminate sign at a complete rational point — which should not occur, but
    // we never guess) propagates as a decline. The visitor binds `witness` and
    // returns `Stop` on the first satisfying point.
    let stopped = visit_open_cells(&polys, vars, &SamplePoint::new(), &budget, &mut |pt| {
        // Defensive completeness: the sample must bind EVERY component variable.
        if vars.iter().any(|v| !pt.contains_key(v)) {
            return None;
        }
        let mut value_pt: BTreeMap<SymbolId, Value> = BTreeMap::new();
        for (&v, &q) in pt {
            value_pt.insert(v, Value::Real(q));
        }
        let mut all_hold = true;
        for atom in comp {
            // Every variable of the atom is in `vars`, so the point is complete; an
            // indeterminate sign ⇒ decline (never a gap).
            let s = note(
                CadDecline::IndeterminateSign,
                multipoly_sign_at(&atom.poly, &value_pt),
            )?;
            if !sign_satisfies(atom.cmp, s) {
                all_hold = false;
                break;
            }
        }
        if all_hold {
            witness = Some(pt.iter().map(|(&v, &q)| (v, Value::Real(q))).collect());
            Some(Visit::Stop)
        } else {
            Some(Visit::Continue)
        }
    })?;

    if stopped {
        // The first satisfying interior sample of an open cell ⇒ a genuine solution.
        return Some(TwoVarVerdict::Sat(witness?));
    }

    // Every open cell's sample failed the strict system. By the open-set argument
    // (the solution set is open; if nonempty it contains an open box meeting some
    // sampled open cell), the component is Unsat — EXHAUSTIVELY. Reaching here means
    // every sign test resolved (an indeterminate one would have declined via `?`)
    // and the decomposition was complete (no decline anywhere).
    Some(TwoVarVerdict::Unsat)
}

// ============================================================================
// Recursive N-variable MIXED / NON-STRICT CAD (any N ≥ 3)
// (the CAD/nlsat ladder, step 5 — non-strict slice, RATIONAL critical points).
// ============================================================================
//
// Scope: a connected component of N ≥ 3 variables with AT LEAST ONE non-strict
// atom (`=`/`≤`/`≥`). (The N = 2 mixed case is owned by
// `decide_nonstrict_cad_two_var`; all-strict ≥3-var is owned by
// `decide_strict_cad_nvar`.)
//
// Mirrors the strict N-var recursion (`visit_open_cells` / `project_strict`)
// EXACTLY for the projection, but the cell sampler additionally emits each RATIONAL
// critical value (the 0-cells where a non-strict atom may hold on a boundary), at
// EVERY recursion level — because a non-strict system's solution set is a finite
// union of cells (open cells + the critical sections), not an open set. So a
// solution can live exactly on a critical section, which the strict (open-only)
// sampler would miss ⇒ a wrong `Unsat`.
//
// THE RESTRICTION (soundness + tractability, mirroring the 2-var mixed decider): if
// ANY critical value at ANY level is ALGEBRAIC, the WHOLE decomposition DECLINES
// (`None`) — sampling an algebraic critical coordinate, then substituting it into
// the polys, yields number-field coefficients (the deferred hard slice). Every
// sample coordinate is therefore RATIONAL, so each leaf point is a fully-rational
// binding whose atom signs are decided exactly by the rational evaluator. We never
// claim Unsat with a gap: any decline (algebraic critical value, nullification,
// overflow, incomplete isolation, the cell cap) propagates as `None` (Unknown).

/// Rational interior samples of the open intervals PLUS each rational critical
/// value of `crit`, for the MIXED/non-strict recursion. Returns the combined
/// rational sample set, or `None` to DECLINE — specifically if ANY critical value is
/// ALGEBRAIC (the non-strict slice's restriction) or `cell_samples` overflows.
fn nonstrict_axis_samples(crit: &[Root]) -> Option<Vec<Rational>> {
    let open = cell_samples(crit)?;
    let mut out = open;
    for r in crit {
        match r {
            Root::Rational(q) => out.push(*q),
            // An algebraic critical value ⇒ decline the whole non-strict
            // decomposition (we never sample an algebraic critical coordinate).
            Root::Algebraic(_) => return None,
        }
    }
    Some(out)
}

/// Recursive cylindrical decomposition for a MIXED / NON-STRICT system: invoke
/// `visit` once per cell (open interior AND rational critical 0-cell) of the
/// arrangement of the zero sets of `polys` over `vars`, passing a fully-RATIONAL
/// sample point. Mirrors [`visit_open_cells`] but the per-axis sampler adds the
/// rational critical values and DECLINES on any algebraic critical value.
///
/// Returns `Some(true)` if a visit asked to stop (a witness was found),
/// `Some(false)` if every cell was visited without stopping, or `None` to DECLINE
/// (an algebraic critical value, nullification, overflow, incomplete isolation, or
/// the cell-budget cap).
fn visit_all_cells(
    polys: &[MultiPoly],
    vars: &BTreeSet<SymbolId>,
    partial: &SamplePoint,
    budget: &CellBudget,
    visit: &mut dyn FnMut(&SamplePoint) -> Option<Visit>,
) -> Option<bool> {
    visit_rational_cells(
        polys,
        vars,
        partial,
        budget,
        RationalCellSelection::OpenAndRationalSections,
        visit,
    )
}

/// Decide a MIXED / NON-STRICT N ≥ 3-variable component `comp` (at least one
/// `=`/`≤`/`≥` atom) by the recursive cylindrical decomposition [`visit_all_cells`],
/// which samples both open-cell interiors and RATIONAL critical 0-cells at every
/// level.
///
/// Returns `Some(Sat(bindings))` (a fully-RATIONAL witness, replay-checked by the
/// caller) / `Some(Unsat)` (exhaustive by the cell argument: a solution lies in some
/// cell we sampled) when the decomposition is provably complete, or `None` to
/// DECLINE on ANY completeness doubt (an algebraic critical value, projection /
/// isolation / nullification / overflow / the cell cap) — never a wrong verdict.
fn decide_nonstrict_cad_nvar(
    comp: &[&MultiAtom],
    vars: &BTreeSet<SymbolId>,
) -> Option<TwoVarVerdict> {
    debug_assert!(vars.len() >= 3);
    debug_assert!(
        comp.iter()
            .any(|a| matches!(a.cmp, Cmp::Eq | Cmp::Le | Cmp::Ge))
    );

    // Coprime-split the decomposition polynomials (see [`coprime_split`]): a shared
    // factor would make a pairwise projection resultant vanish and force a decline,
    // while the split preserves the cell arrangement and every atom's per-cell sign.
    let owned: Vec<MultiPoly> = comp.iter().map(|a| a.poly.clone()).collect();
    let polys = coprime_split(&owned);
    if polys.is_empty() {
        return None;
    }

    let budget = CellBudget::new();
    let mut witness: Option<Vec<(SymbolId, Value)>> = None;

    let stopped = visit_all_cells(&polys, vars, &SamplePoint::new(), &budget, &mut |pt| {
        // Defensive completeness: the sample must bind EVERY component variable.
        if vars.iter().any(|v| !pt.contains_key(v)) {
            return None;
        }
        // Every sample coordinate is rational (the sampler declines on algebraic
        // critical values), so each atom's sign is decided exactly by the rational
        // evaluator. An indeterminate sign ⇒ decline (never a gap).
        let mut value_pt: BTreeMap<SymbolId, Value> = BTreeMap::new();
        for (&v, &q) in pt {
            value_pt.insert(v, Value::Real(q));
        }
        let mut all_hold = true;
        for atom in comp {
            let s = note(
                CadDecline::IndeterminateSign,
                multipoly_sign_at(&atom.poly, &value_pt),
            )?;
            if !sign_satisfies(atom.cmp, s) {
                all_hold = false;
                break;
            }
        }
        if all_hold {
            witness = Some(pt.iter().map(|(&v, &q)| (v, Value::Real(q))).collect());
            Some(Visit::Stop)
        } else {
            Some(Visit::Continue)
        }
    })?;

    if stopped {
        return Some(TwoVarVerdict::Sat(witness?));
    }

    // Every cell's sample (open interior AND rational critical 0-cell) failed. By the
    // cell argument (the solution set is a finite union of these cells), the
    // component is Unsat — EXHAUSTIVELY. Reaching here means every sign test resolved
    // and the decomposition was complete (no decline anywhere).
    Some(TwoVarVerdict::Unsat)
}

/// The recursive non-strict decomposition that DECIDES ALGEBRAIC critical values
/// (the slice's extension): it mirrors [`decide_nonstrict_cad_nvar`] but carries a
/// VALUE base point (each variable bound to a rational OR algebraic [`Value`]) and
/// derives every fiber's boundaries via the `Res(min-poly, p)` elimination
/// ([`fiber_boundary_poly`]) instead of declining on the first algebraic critical
/// value. It is tried ONLY as a fallback after the (faster) rational path
/// [`decide_nonstrict_cad_nvar`] declines — so it can only upgrade an Unknown to a
/// definite verdict, never flip an existing one.
///
/// SOUNDNESS — identical discipline to the 2-var algebraic decider and the strict
/// N-var recursion. At each level the fiber boundaries are the real roots of a
/// RATIONAL univariate in the fiber variable, obtained by eliminating every
/// algebraic-bound earlier coordinate against its integer min-poly (a SUPERSET of
/// the true boundaries — conjugate min-poly roots only REFINE the cells, never miss
/// one), plus the rational-bound coordinates substituted directly. Every open-cell
/// interior is sampled rationally and every critical 0-cell (rational or algebraic)
/// is sampled exactly; the base case evaluates every atom's sign at the
/// fully-bound (mixed rational/algebraic) point via exact field arithmetic
/// (`multipoly_sign_at`). Any decline — overflow, a nullified residual, an
/// identically-zero / over-large resultant, incomplete isolation, a field-arithmetic
/// indeterminacy, or the cell cap — propagates as `None` (Unknown). We never claim
/// Unsat with a gap, and every Sat carries a (rational/algebraic) witness the caller
/// replay-checks via the same field arithmetic.
fn decide_nonstrict_cad_nvar_algebraic(
    comp: &[&MultiAtom],
    vars: &BTreeSet<SymbolId>,
) -> Option<TwoVarVerdict> {
    debug_assert!(vars.len() >= 3);
    debug_assert!(
        comp.iter()
            .any(|a| matches!(a.cmp, Cmp::Eq | Cmp::Le | Cmp::Ge))
    );

    let mut polys: Vec<MultiPoly> = Vec::new();
    for atom in comp {
        if !polys.iter().any(|p| p.terms == atom.poly.terms) {
            polys.push(atom.poly.clone());
        }
    }
    if polys.is_empty() {
        return None;
    }

    let budget = CellBudget::new();
    let mut witness: Option<Vec<(SymbolId, Value)>> = None;

    let empty: BTreeMap<SymbolId, Value> = BTreeMap::new();
    let stopped = visit_all_cells_value(&polys, vars, &empty, &budget, &mut |pt| {
        // Defensive completeness: the sample must bind EVERY component variable.
        if vars.iter().any(|v| !pt.contains_key(v)) {
            return None;
        }
        // Each atom's sign at the (mixed rational/algebraic) point, decided exactly by
        // the field-arithmetic evaluator. An indeterminate sign ⇒ decline (never a gap).
        let mut all_hold = true;
        for atom in comp {
            let s = multipoly_sign_at(&atom.poly, pt)?;
            if !sign_satisfies(atom.cmp, s) {
                all_hold = false;
                break;
            }
        }
        if all_hold {
            witness = Some(pt.iter().map(|(&v, val)| (v, val.clone())).collect());
            Some(Visit::Stop)
        } else {
            Some(Visit::Continue)
        }
    })?;

    if stopped {
        return Some(TwoVarVerdict::Sat(witness?));
    }

    // Every cell's sample (open interior AND critical 0-cell, rational or algebraic)
    // failed, with NO decline anywhere — so the decomposition is COMPLETE and the
    // component is Unsat, EXHAUSTIVELY (the solution set is a finite union of these
    // cells; each fiber's boundary superset only refines, never drops, a cell).
    Some(TwoVarVerdict::Unsat)
}

/// One VALUE sample point: each (already-eliminated / sampled) variable bound to an
/// exact rational or algebraic [`Value`].
type ValuePoint = BTreeMap<SymbolId, Value>;

/// The result of deriving an atom's fiber-boundary polynomial in `elim` at a value
/// base point ([`fiber_boundary_poly`]).
enum FiberBoundary {
    /// A genuine univariate (LSB-first integer) boundary poly in `elim`, `len > 1`;
    /// its real roots are a superset of `{β : p(base, β) = 0}`.
    Poly(Vec<i128>),
    /// This atom imposes NO `elim`-boundary at the base point (a nonzero-constant
    /// resultant or a residual constant in `elim`).
    None,
}

/// Compute a RATIONAL univariate (LSB-first integer poly) in `elim` whose real roots
/// are a SUPERSET of `{β : p(base, β) = 0}`, where `base` binds the earlier variables
/// (other than `elim`) to rational or algebraic [`Value`]s.
///
/// METHOD: substitute the rational-bound variables directly, then eliminate each
/// algebraic-bound variable `xᵢ` (value `αᵢ`, integer min-poly `mᵢ`) by the
/// multivariate resultant `Res_{xᵢ}(mᵢ(xᵢ), cur)` (over the remaining variables) —
/// the same `Res(min-poly, p)` elimination the 2-var algebraic cell decider uses,
/// iterated. A common point with `mᵢ(αᵢ)=0` and `p(...)=0` forces the resultant to
/// vanish, so the final univariate vanishes at every true boundary β; conjugate
/// min-poly roots may add EXTRA β (a sound superset — it only refines the elim-cells,
/// never misses a boundary).
///
/// Returns `Some(FiberBoundary::Poly(ipoly))` (a genuine univariate boundary poly,
/// `len > 1`), `Some(FiberBoundary::None)` (no `elim`-boundary from this atom at
/// `base` — a nonzero constant resultant or a residual constant in `elim`), or `None`
/// to DECLINE (overflow, an identically-zero resultant, an algebraic coordinate whose
/// min-poly does not fit `i128`, or the Sylvester-dimension cap).
fn fiber_boundary_poly(p: &MultiPoly, base: &ValuePoint, elim: SymbolId) -> Option<FiberBoundary> {
    // Partition the bound earlier variables (those `p` mentions, other than `elim`)
    // into rational and algebraic. A variable `p` does not mention needs no binding.
    let pvars = p.vars();
    let mut rationals: BTreeMap<SymbolId, Rational> = BTreeMap::new();
    let mut algebraics: Vec<(SymbolId, RealAlgebraic)> = Vec::new();
    for v in &pvars {
        if *v == elim {
            continue;
        }
        match base.get(v)? {
            Value::Real(q) => {
                rationals.insert(*v, *q);
            }
            Value::RealAlgebraic(a) => algebraics.push((*v, a.clone())),
            _ => return None,
        }
    }

    // Substitute the rational coordinates first (exact, cheap). The result still
    // mentions `elim` and any algebraic-bound variables.
    let mut cur = substitute_rationals(p, &rationals)?;

    // Eliminate each algebraic-bound variable against its integer min-poly. After all
    // are eliminated, `cur` is univariate in `elim` with rational coefficients.
    for (v, a) in &algebraics {
        if degree_in(&cur, *v) == 0 {
            // `cur` no longer mentions `v` (an earlier elimination cleared it, or `p`
            // only ever had it through a now-substituted factor) ⇒ nothing to do.
            continue;
        }
        let m_i128 = a.defining_poly_i128()?; // i128-bound ⇒ decline (sound Unknown)
        let m_poly = univariate_multipoly(&m_i128, *v)?;
        if degree_in(&m_poly, *v) == 0 {
            return None; // algebraic value with a degree-0 min-poly view ⇒ defensive decline
        }
        match multi_resultant(&m_poly, &cur, *v)? {
            ResultantOutcome::Poly(res) => cur = res,
            // No common `v`-root with the min-poly for any remaining value ⇒ this atom
            // contributes NO `elim`-boundary at `base`.
            ResultantOutcome::NonzeroConstant => return Some(FiberBoundary::None),
            // A shared `v`-factor for all remaining values ⇒ a degeneracy we decline on.
            ResultantOutcome::Zero => return None,
        }
    }

    // `cur` must now be univariate in `elim` (every other variable was substituted or
    // eliminated). A residual that lost `elim` ⇒ no boundary from this atom.
    if degree_in(&cur, elim) == 0 {
        return Some(FiberBoundary::None);
    }
    // Any surviving foreign variable would make this not a valid univariate boundary
    // ⇒ decline (defensive: should not occur, the elimination cleared them all).
    if cur.vars().iter().any(|v| *v != elim) {
        return None;
    }
    let ipoly = cur.to_single_var_integer_poly(elim)?;
    if ipoly.len() <= 1 {
        return Some(FiberBoundary::None);
    }
    Some(FiberBoundary::Poly(ipoly))
}

/// Map an isolated [`Root`] to a [`Value`] for binding into a [`ValuePoint`],
/// coarsening an algebraic root to a small-denominator bracket so downstream field
/// arithmetic does not overflow on over-refined endpoints (mirrors
/// [`decide_nonstrict_cell_algebraic`]). `None` ⇒ decline.
fn root_to_point_value(r: &Root) -> Option<Value> {
    match r {
        Root::Rational(q) => Some(Value::Real(*q)),
        Root::Algebraic(a) => Some(Value::RealAlgebraic(coarsen_algebraic(a)?)),
    }
}

/// The VALUE analogue of [`visit_all_cells`]: invoke `visit` once per cell (open
/// interior AND critical 0-cell, rational OR algebraic) of the arrangement of the
/// zero sets of `polys` over `vars`, passing a mixed rational/algebraic
/// [`ValuePoint`]. Each fiber's boundaries are derived by [`fiber_boundary_poly`]
/// (the `Res(min-poly, p)` elimination), so an algebraic earlier coordinate is
/// DECIDED, not declined.
///
/// Returns `Some(true)` if a visit asked to stop (witness found), `Some(false)` if
/// every cell was visited without stopping, or `None` to DECLINE (overflow, a
/// nullified residual, an identically-zero / over-large resultant, incomplete
/// isolation, or the cell cap).
fn visit_all_cells_value(
    polys: &[MultiPoly],
    vars: &BTreeSet<SymbolId>,
    partial: &ValuePoint,
    budget: &CellBudget,
    visit: &mut dyn FnMut(&ValuePoint) -> Option<Visit>,
) -> Option<bool> {
    if vars.is_empty() {
        budget.charge()?;
        return Some(matches!(visit(partial)?, Visit::Stop));
    }
    if vars.len() == 1 {
        let var = *vars.iter().next().unwrap();
        // The deepest level: every poly is univariate in `var` (or constant). Its real
        // roots — rational OR algebraic — are the critical values; sample the open-cell
        // interiors (rational) and each critical value (as a Value).
        let mut roots: Vec<Root> = Vec::new();
        for p in polys {
            if degree_in(p, var) == 0 {
                continue;
            }
            let ipoly = note(
                CadDecline::CoefficientRange,
                p.to_single_var_integer_poly(var),
            )?;
            if ipoly.len() <= 1 {
                continue;
            }
            roots.extend(note(CadDecline::RootIsolation, isolate_roots(&ipoly))?);
        }
        let crit = note(CadDecline::RootOrdering, dedup_sorted_roots(&roots))?;
        if crit.len() > MAX_CAD_CELLS {
            return note(CadDecline::CriticalCountCap, None);
        }
        return visit_axis_values(&crit, var, partial, budget, visit);
    }

    // N > 1: eliminate the deterministic first variable. The projection is RATIONAL
    // (identical to the strict / rational paths); only the fiber sampling changes.
    let elim = *vars.iter().next().unwrap();
    let mut rest: BTreeSet<SymbolId> = vars.clone();
    rest.remove(&elim);
    let projected = note(CadDecline::Projection, project_strict(polys, elim, &rest))?;

    visit_all_cells_value(&projected, &rest, partial, budget, &mut |base_pt| {
        // Derive the `elim`-fiber boundaries at this (possibly algebraic) base point
        // via the `Res(min-poly, p)` elimination — a SUPERSET of the true boundaries.
        let mut roots: Vec<Root> = Vec::new();
        for p in polys {
            if degree_in(p, elim) == 0 {
                continue;
            }
            if let FiberBoundary::Poly(ipoly) = note(
                CadDecline::Projection,
                fiber_boundary_poly(p, base_pt, elim),
            )? {
                roots.extend(note(CadDecline::RootIsolation, isolate_roots(&ipoly))?);
            }
        }
        let crit = note(CadDecline::RootOrdering, dedup_sorted_roots(&roots))?;
        if crit.len() > MAX_CAD_CELLS {
            return note(CadDecline::CriticalCountCap, None);
        }
        if visit_axis_values(&crit, elim, base_pt, budget, &mut |pt| visit(pt))? {
            Some(Visit::Stop)
        } else {
            Some(Visit::Continue)
        }
    })
}

/// Sample one fiber axis given its (sorted, deduped) critical roots `crit` and the
/// base [`ValuePoint`]: visit each open-cell interior (a rational sample) and each
/// critical 0-cell (rational or algebraic, as a [`Value`]). Returns `Some(true)` if a
/// visit asked to stop, `Some(false)` if all were visited, or `None` to decline.
fn visit_axis_values(
    crit: &[Root],
    var: SymbolId,
    base: &ValuePoint,
    budget: &CellBudget,
    visit: &mut dyn FnMut(&ValuePoint) -> Option<Visit>,
) -> Option<bool> {
    // Open-cell interiors first (rational ⇒ a simpler witness), then the 0-cells.
    let open = note(CadDecline::CriticalCountCap, cell_samples(crit))?;
    for q in open {
        budget.charge()?;
        let mut pt = base.clone();
        pt.insert(var, Value::Real(q));
        if matches!(visit(&pt)?, Visit::Stop) {
            return Some(true);
        }
    }
    for r in crit {
        budget.charge()?;
        let val = note(CadDecline::AlgebraicCoarsening, root_to_point_value(r))?;
        let mut pt = base.clone();
        pt.insert(var, val);
        if matches!(visit(&pt)?, Visit::Stop) {
            return Some(true);
        }
    }
    Some(false)
}

/// The partial derivative `∂p/∂v` of a [`MultiPoly`]: each monomial `c·v^e·rest`
/// maps to `(c·e)·v^(e−1)·rest` (terms with `e = 0` in `v` vanish). `None` on
/// overflow (coefficient multiply by the exponent).
pub(crate) fn derivative_in(p: &MultiPoly, v: SymbolId) -> Option<MultiPoly> {
    let mut out = MultiPoly::zero();
    for (k, &c) in &p.terms {
        // Find the exponent of `v` in this monomial.
        let mut exp = 0u32;
        for &(s, e) in k {
            if s == v {
                exp = e;
            }
        }
        if exp == 0 {
            continue; // ∂/∂v of a v-free term is 0
        }
        // New coefficient c·exp; new monomial has `v^(exp−1)`.
        let coeff = c.checked_mul(Rational::integer(i128::from(exp)))?;
        let mut nk: MonoKey = Vec::with_capacity(k.len());
        for &(s, e) in k {
            if s == v {
                if e > 1 {
                    nk.push((s, e - 1));
                }
            } else {
                nk.push((s, e));
            }
        }
        out.add_term(nk, coeff)?;
    }
    Some(out)
}

/// Substitute `keep := α` (rational) into `p` and `q`, then find a common root of
/// the two resulting univariate polynomials in `elim`. For each candidate root β
/// (rational or a single algebraic number), assemble the model `{keep→α, elim→β}`
/// and check it against **every** atom of the component. Returns `Some(Some(..))`
/// on the first satisfying binding, `Some(None)` if none of this α's β candidates
/// satisfy the component, `None` to decline (overflow / unsupported shape).
fn lift_candidate(
    comp: &[&MultiAtom],
    alpha: Rational,
    keep: SymbolId,
    elim: SymbolId,
    p: &MultiPoly,
    q: &MultiPoly,
) -> LiftOutcome {
    let mut subst: BTreeMap<SymbolId, Rational> = BTreeMap::new();
    subst.insert(keep, alpha);
    // p(α, elim) and q(α, elim) as single-variable integer polynomials in `elim`.
    let Some(p_alpha) = substitute_rationals(p, &subst) else {
        return LiftOutcome::Overflow;
    };
    let Some(q_alpha) = substitute_rationals(q, &subst) else {
        return LiftOutcome::Overflow;
    };
    let Some(p_poly) = p_alpha.to_single_var_integer_poly(elim) else {
        return LiftOutcome::Overflow;
    };
    let Some(q_poly) = q_alpha.to_single_var_integer_poly(elim) else {
        return LiftOutcome::Overflow;
    };
    // Both equalities collapsed to CONSTANTS in `elim` after fixing `keep = α`.
    // A NONZERO constant means that equality is false at α ⇒ no solution there.
    // But if BOTH are ZERO, the equalities are vacuously satisfied and the variety
    // is POSITIVE-DIMENSIONAL through α (e.g. `x*y + x = 0 ∧ x*y = 0` both become
    // `0 = 0` at `x = 0`, leaving `elim` free) — so a witness with ANY `elim` may
    // exist. Returning `None` here would let the caller wrongly conclude `Unsat`
    // (a real wrong-unsat: the system is Sat at `(0, anything)`). Decide the FULL
    // single-variable `elim`-system at `keep = α` (every atom of the component,
    // with its original comparator) completely instead.
    if p_poly.len() <= 1 && q_poly.len() <= 1 {
        return match (p_alpha.as_constant(), q_alpha.as_constant()) {
            (Some(a), Some(b)) if a.is_zero() && b.is_zero() => {
                match decide_nonstrict_cell(comp, keep, elim, alpha) {
                    Some(CellOutcome::Sat(beta)) => {
                        LiftOutcome::Found(vec![(keep, Value::Real(alpha)), (elim, beta)])
                    }
                    Some(CellOutcome::Unsat) => LiftOutcome::None, // no solution at α
                    None => LiftOutcome::Overflow,                 // indeterminate ⇒ decline
                }
            }
            // A nonzero-constant equality is false at α ⇒ no solution there.
            _ => LiftOutcome::None,
        };
    }

    // Candidate β values: the real roots of p(α,·) (or q(α,·) if p degenerated).
    let base_poly = if p_poly.len() > 1 { &p_poly } else { &q_poly };
    let other_poly = if p_poly.len() > 1 { &q_poly } else { &p_poly };
    let Some(beta_roots) = isolate_roots(base_poly) else {
        return LiftOutcome::Overflow;
    };

    for broot in &beta_roots {
        // β must also be a root of the *other* equality (the common solution).
        let beta_val = match broot {
            Root::Rational(b) => {
                // Check the other equality vanishes at β (if it is non-constant).
                if other_poly.len() > 1 {
                    match eval_rat(other_poly, *b) {
                        Some(v) if !v.is_zero() => continue,
                        Some(_) => {}
                        None => return LiftOutcome::Overflow,
                    }
                }
                Value::Real(*b)
            }
            Root::Algebraic(a) => {
                // The other equality must vanish at this algebraic β.
                if other_poly.len() > 1 {
                    match a.sign_at(other_poly) {
                        Some(Sign::Zero) => {}
                        Some(_) => continue,
                        None => return LiftOutcome::Overflow,
                    }
                }
                Value::RealAlgebraic(a.clone())
            }
        };

        // Build the candidate component model and check it against EVERY atom of
        // the component (equalities and any inequalities), exactly.
        let mut model = Model::new();
        model.set(keep, Value::Real(alpha));
        model.set(elim, beta_val.clone());
        if two_var_model_satisfies(comp, &model) {
            return LiftOutcome::Found(vec![(keep, Value::Real(alpha)), (elim, beta_val)]);
        }
    }
    LiftOutcome::None
}

/// Exact check that the (at most two-variable) `model` satisfies every atom of the
/// component, reusing the algebraic-aware single-atom replay. Returns `false` on
/// any failure or unsupported shape (the caller then keeps searching / declines).
fn two_var_model_satisfies(comp: &[&MultiAtom], model: &Model) -> bool {
    comp.iter().all(|atom| {
        let ma = MultiAtom {
            cmp: atom.cmp,
            poly: atom.poly.clone(),
        };
        replay_multi_atom(&ma, model)
    })
}

// ============================================================================
// Algebraic (α, β) grid lift (the CAD/nlsat ladder, step 3 — coupled all-equality
// 2-variable component with ALGEBRAIC coordinates, decided by exact field
// arithmetic over `RealAlgebraic`).
// ============================================================================
//
// For two equalities `p(x,y)=0 ∧ q(x,y)=0` the common real solutions `(α,β)`
// satisfy, by the resultant elimination property:
//   • α is a real root of `Res_y(p,q)`  (eliminate y, univariate in x), AND
//   • β is a real root of `Res_x(p,q)`  (eliminate x, univariate in y).
// So the GRID `roots(Res_y) × roots(Res_x)` is an **exhaustive** finite candidate
// set: every common root's coordinates appear among the grid's first/second
// components (the grid is a *superset* of the solution set — it may contain
// spurious pairs whose coordinates each solve a resultant but which together do
// not solve the system). For each grid pair we test `p(α,β)=0 ∧ q(α,β)=0` EXACTLY
// via field arithmetic on `RealAlgebraic` (no float), so an algebraic α/β no longer
// forces a decline.
//
// Each axis's candidate set ([`axis_candidates`]) is a COMPLETE superset of that
// coordinate over the whole solution set — derived either from the roots of a
// univariate equality in that variable, or, when none exists, from the resultant
// eliminating the other variable. Both are complete by the same elimination
// property (a full solution also solves the chosen equality/-ies).
//
// Soundness invariant (the algebraic `Unsat`):
//   The grid PROVABLY contains every common solution of the equalities (each
//   coordinate appears in its axis's complete candidate set). When EVERY atom of
//   the component is an equality (region-free: no inequality can hide a solution
//   outside the discrete common-root set), if NO grid pair satisfies all the
//   equalities, the component is empty ⇒ `Unsat`, EXHAUSTIVELY — and this now holds
//   even when the roots are algebraic. The completeness rests on:
//     (a) each axis-candidate source being computed exactly (overflow/cap ⇒ decline),
//     (b) every root isolation being COMPLETE (`isolate_roots` is complete-or-None;
//         a None on either side ⇒ decline — the grid might miss a coordinate),
//     (c) the bounded grid size (cap ⇒ decline rather than risk OOM/hang),
//     (d) every per-pair test resolving to a definite zero/nonzero (a `None` field
//         evaluation on ANY pair ⇒ decline — that pair could be a real solution we
//         cannot rule out).
//   If any of (a)–(d) fails for a pair or a side, we DECLINE (`Unknown`) — a sound
//   Unknown beats a wrong Unsat. We never claim `Unsat` for a component that
//   contains an inequality from the grid (a region is not captured by point
//   candidates); the only inequality-tolerant Unsat is the existing exact
//   "no real resultant root ⇒ Unsat" rule, handled in `decide_two_var_component`.
//
// Every `Sat` returns a candidate model that the caller still replay-checks against
// every ORIGINAL assertion, so a spurious grid pair can never yield a wrong `Sat`.

/// Hard ceiling on the candidate grid size `|roots(Res_y)| × |roots(Res_x)|`.
/// Each pair test is bounded field arithmetic; the cap keeps the total work
/// bounded (no OOM / hang). Beyond it we decline.
const MAX_GRID: usize = 64;

/// The exhaustive candidate set for one coordinate `target` of the common
/// solutions of an all-equality system, with the OTHER variable `other`.
///
/// Soundness — each branch yields a COMPLETE superset of `target`'s coordinate
/// over the whole solution set:
///   • If some equality `g` is **univariate** in `target` (mentions only it),
///     every solution has `target` a real root of `g` ⇒ `roots(g)` is complete.
///   • Else if two equalities both have positive degree in `other`, every common
///     solution has `target` a real root of `Res_other(p,q)` (resultant
///     elimination completeness) ⇒ `roots(Res_other)` is complete.
/// Either source is a *superset* of the full system's `target`-coordinates (a
/// full solution also solves the chosen equality/-ies), so using it loses no
/// solution. Returns the complete root set, `Some(constant_nonzero=true)` packed
/// as an empty-vec + the flag — actually a dedicated enum keeps it explicit.
enum AxisRoots {
    /// The complete, finite real-root candidate set for this coordinate.
    Roots(Vec<Root>),
    /// A nonzero constant resultant: no common root anywhere ⇒ the system is Unsat.
    NoCommonRoot,
}

/// Compute [`AxisRoots`] for `target` from the equality set. `None` declines (no
/// usable source, overflow, incomplete isolation, a vanishing resultant).
fn axis_candidates(
    equalities: &[&MultiPoly],
    target: SymbolId,
    other: SymbolId,
) -> Option<AxisRoots> {
    // Prefer a univariate equality in `target` (its roots constrain `target`
    // completely with the fewest candidates). Pick the smallest-degree such one.
    let mut best_uni: Option<&MultiPoly> = None;
    for eq in equalities {
        if degree_in(eq, target) > 0 && degree_in(eq, other) == 0 {
            match best_uni {
                Some(b) if degree_in(b, target) <= degree_in(eq, target) => {}
                _ => best_uni = Some(eq),
            }
        }
    }
    if let Some(g) = best_uni {
        let ipoly = g.to_single_var_integer_poly(target)?;
        if ipoly.len() <= 1 {
            // Degenerate after view (a nonzero constant ⇒ no root; else decline).
            if ipoly.first().copied().unwrap_or(0) != 0 {
                return Some(AxisRoots::NoCommonRoot);
            }
            return None;
        }
        let roots = isolate_roots(&ipoly)?;
        return Some(AxisRoots::Roots(roots));
    }

    // Else eliminate `other` from a bivariate-in-`other` equality pair via the
    // resultant, giving a univariate polynomial in `target`.
    let mut pair: Option<(&MultiPoly, &MultiPoly)> = None;
    'outer: for i in 0..equalities.len() {
        if degree_in(equalities[i], other) == 0 {
            continue;
        }
        for &q in equalities.iter().skip(i + 1) {
            if degree_in(q, other) == 0 {
                continue;
            }
            pair = Some((equalities[i], q));
            break 'outer;
        }
    }
    let (p, q) = pair?;
    let res = resultant_univariate(p, q, other, target)?;
    if res.len() <= 1 {
        if res.first().copied().unwrap_or(0) != 0 {
            return Some(AxisRoots::NoCommonRoot);
        }
        // Vanishing resultant: a shared curve — not finitely enumerable ⇒ decline.
        return None;
    }
    let roots = isolate_roots(&res)?;
    Some(AxisRoots::Roots(roots))
}

/// Decide a 2-variable coupled all-equality component by the algebraic (α, β)
/// grid lift. Returns `Some(verdict)` when the grid is provably exhaustive (Sat
/// with a replay-pending witness, or an exhaustive Unsat); `None` to decline (a
/// candidate source unavailable, an incomplete isolation, the grid cap, or any
/// per-pair indeterminacy) — never a wrong verdict.
///
/// `equalities` are all the component's equality polynomials; `v0`, `v1` are the
/// two component variables. The full component `comp` is checked at any Sat
/// candidate.
fn decide_grid_two_var(
    comp: &[&MultiAtom],
    v0: SymbolId,
    v1: SymbolId,
    equalities: &[&MultiPoly],
    all_equalities: bool,
) -> Option<TwoVarVerdict> {
    // The grid Unsat is only exhaustive for a region-free (all-equality) component.
    // For a component with an inequality we may still find a Sat pair, but we must
    // NOT certify Unsat from the discrete grid. We therefore only run the grid when
    // the component is all-equalities (the in-scope shape); an inequality component
    // is left to the existing decline path.
    if !all_equalities {
        return None;
    }

    // The complete x-candidate and y-candidate sets (each a superset of the
    // respective coordinate over the whole solution set).
    let x_roots = match axis_candidates(equalities, v0, v1)? {
        AxisRoots::NoCommonRoot => return Some(TwoVarVerdict::Unsat),
        AxisRoots::Roots(r) => r,
    };
    let y_roots = match axis_candidates(equalities, v1, v0)? {
        AxisRoots::NoCommonRoot => return Some(TwoVarVerdict::Unsat),
        AxisRoots::Roots(r) => r,
    };

    // No real root on either side ⇒ the equality system has no common real
    // solution ⇒ Unsat (an empty equality variety stays empty).
    if x_roots.is_empty() || y_roots.is_empty() {
        return Some(TwoVarVerdict::Unsat);
    }

    // Bound the grid (no OOM / hang). Each pair test is bounded field arithmetic.
    let grid_size = x_roots.len().checked_mul(y_roots.len())?;
    if grid_size > MAX_GRID {
        return None;
    }

    // Test every (α, β) pair EXACTLY against EVERY atom of the component (all
    // equalities here). The first pair satisfying them all is a Sat witness
    // (replay-checked by the caller). A `None` on ANY pair (overflow / indeterminate
    // sign) means we cannot rule it in OR out ⇒ the grid is no longer provably
    // exhaustive ⇒ decline (never a wrong Unsat).
    for xr in &x_roots {
        let alpha = root_to_value(xr)?;
        for yr in &y_roots {
            let beta = root_to_value(yr)?;
            let mut point: BTreeMap<SymbolId, Value> = BTreeMap::new();
            point.insert(v0, alpha.clone());
            point.insert(v1, beta.clone());
            if grid_point_satisfies(comp, &point)? {
                return Some(TwoVarVerdict::Sat(vec![(v0, alpha), (v1, beta)]));
            }
        }
    }

    // No grid pair satisfies all the equalities. Because (a) each axis-candidate
    // source was exact and COMPLETE (a superset of that coordinate over the whole
    // solution set), (b) both isolations were complete, (c) the grid was within the
    // cap, and (d) every pair resolved to a definite sign, the grid is the COMPLETE
    // common-solution candidate set and it is empty of solutions ⇒ the all-equality
    // component is unsatisfiable, EXHAUSTIVELY.
    Some(TwoVarVerdict::Unsat)
}

/// Convert an isolated [`Root`] to a [`Value`] (rational or algebraic) usable in
/// exact field arithmetic. Algebraic roots are **coarsened** ([`coarsen_algebraic`])
/// to a small-denominator isolating interval first: root isolation over-refines the
/// bracket (huge power-of-two denominators), and the `RealAlgebraic` field-arithmetic
/// combine multiplies interval endpoints — large denominators there overflow even
/// bignum and spuriously decline. Coarsening keeps the SAME root with simpler
/// endpoints. `None` if coarsening cannot find a small isolating interval (decline).
fn root_to_value(r: &Root) -> Option<Value> {
    Some(match r {
        Root::Rational(q) => Value::Real(*q),
        Root::Algebraic(a) => Value::RealAlgebraic(coarsen_algebraic(a)?),
    })
}

/// Coarsen every algebraic value in `model` to a small-denominator isolating
/// interval (value-preserving). Root isolation over-refines the bracket (huge
/// dyadic denominators); the emitted model and any independent re-evaluation of the
/// original terms (the IR ground evaluator multiplies interval endpoints during
/// algebraic field arithmetic) overflow on those endpoints. Coarsening keeps the
/// verdict sound while making the witness replay-friendly. Best-effort: a value
/// whose coarsening declines is left unchanged (still a valid in-engine witness).
fn coarsen_model_algebraics(model: &mut Model) {
    let coarse: Vec<(SymbolId, Value)> = model
        .iter()
        .filter_map(|(v, val)| match &val {
            Value::RealAlgebraic(a) => coarsen_algebraic(a).map(|c| (v, Value::RealAlgebraic(c))),
            _ => None,
        })
        .collect();
    for (v, val) in coarse {
        model.set(v, val);
    }
}

/// The cap on the dyadic denominator `2^k` used to round an algebraic number's
/// isolating interval to small-denominator endpoints. Beyond it we keep the
/// original (and let field arithmetic decline if it must) — bounded, never a hang.
const COARSEN_MAX_EXP: u32 = 40;

/// Round `q` DOWN to the nearest multiple of `1/den` (`den > 0`).
fn floor_to_den(q: Rational, den: i128) -> Option<Rational> {
    let n = q.numerator().checked_mul(den)?; // q·den = (num·den)/qden
    let qden = q.denominator();
    // floor(n / qden) with Euclidean rounding toward −∞.
    let f = n.checked_div_euclid(qden)?;
    Rational::checked_new(f, den)
}

/// Round `q` UP to the nearest multiple of `1/den` (`den > 0`).
fn ceil_to_den(q: Rational, den: i128) -> Option<Rational> {
    let n = q.numerator().checked_mul(den)?;
    let qden = q.denominator();
    // ceil(n / qden) = −floor(−n / qden).
    let neg = n.checked_neg()?;
    let c = neg.checked_div_euclid(qden)?.checked_neg()?;
    Rational::checked_new(c, den)
}

/// Re-bracket the algebraic number `a` with a small-denominator isolating interval
/// `(nlo, nhi) ⊆ (lo, hi)` that still contains its (unique-in-`(lo,hi)`) root.
///
/// Soundness: any sub-interval of an isolating interval that still brackets the
/// root (strict sign change at its endpoints, both nonzero) isolates the SAME
/// single root — `(lo,hi)` holds exactly one root, so a sub-interval with a sign
/// change holds an odd count ≤ 1, i.e. exactly that root. We try increasing dyadic
/// denominators `2^k`; the smallest one whose rounded endpoints bracket the root
/// (and lie strictly inside `(lo,hi)`) wins. If none up to the cap works, return
/// `None` (decline) — never a wrong value.
fn coarsen_algebraic(a: &RealAlgebraic) -> Option<RealAlgebraic> {
    // This coarsening runs in `i128`: if the algebraic value's defining poly or
    // isolating interval do not fit `i128`, decline (the value is kept as-is by the
    // caller — still sound). The widening below preserves the exact real value.
    let (lo, hi) = a.interval()?;
    // Squarefree integer poly (same root SET, every root SIMPLE ⇒ sign-changing) and
    // its Sturm chain, so we can EXACTLY count distinct roots in a candidate widened
    // interval. The value is the same real number; replay still checks the ORIGINAL
    // atoms via `sign_at`.
    let rat = rat_from_int(&a.defining_poly_i128()?);
    let sqfree = squarefree_part(&rat)?;
    let sqf = rat_to_int_poly(&sqfree)?;
    if sqf.last().copied()? == 0 {
        return None;
    }
    let chain = sturm_chain(&sqfree)?;

    // Widen `(lo, hi)` OUTWARD to small-denominator dyadic endpoints, then verify by
    // an EXACT Sturm count that the widened interval still holds exactly ONE root,
    // and that it is `a` (root strictly between the endpoints). Widening can only be
    // accepted once the count is exactly 1 — so no other root is ever captured.
    let mut den: i128 = 1;
    for _ in 0..=COARSEN_MAX_EXP {
        let nlo = floor_to_den(lo, den)?;
        let nhi = ceil_to_den(hi, den)?;
        if nlo.checked_cmp(&nhi)? == core::cmp::Ordering::Less
            && !eval_rat(&sqf, nlo)?.is_zero()
            && !eval_rat(&sqf, nhi)?.is_zero()
            && count_roots_in(&chain, nlo, nhi)? == 1
        {
            // Exactly one distinct root in (nlo, nhi); confirm it is `a` (root
            // strictly between the endpoints) via `a`'s own exact comparison.
            let above = a.compare_rational(&nlo)?; // root vs nlo
            let below = a.compare_rational(&nhi)?; // root vs nhi
            if above == core::cmp::Ordering::Greater && below == core::cmp::Ordering::Less {
                return RealAlgebraic::new(sqf, nlo, nhi);
            }
        }
        den = den.checked_mul(2)?;
    }
    None
}

/// Whether the component is satisfied at the grid `point` (every atom). For the
/// all-equality grid this confirms each equality vanishes; an indeterminate atom
/// (`None`) declines. Returns `Some(true/false)` or `None` to decline.
fn grid_point_satisfies(comp: &[&MultiAtom], point: &BTreeMap<SymbolId, Value>) -> Option<bool> {
    for atom in comp {
        let s = multipoly_sign_at(&atom.poly, point)?;
        if !sign_satisfies(atom.cmp, s) {
            return Some(false);
        }
    }
    Some(true)
}

/// The exact sign of `p(point)` where `point` binds every variable of `p` to a
/// rational or algebraic [`Value`]. Computed by exact field arithmetic over
/// `RealAlgebraic` (no float). `None` on overflow, an unbound variable, or any
/// field-arithmetic decline.
fn multipoly_sign_at(p: &MultiPoly, point: &BTreeMap<SymbolId, Value>) -> Option<Sign> {
    let v = eval_multipoly_value(p, point)?;
    value_sign(&v)
}

/// Evaluate a [`MultiPoly`] at `point` (each variable bound to a rational or
/// algebraic [`Value`]) by exact field arithmetic. Returns the resulting
/// [`Value`]. `None` on overflow, an unbound variable, or a field-arithmetic
/// decline (e.g. a product of two distinct high-degree algebraic numbers whose
/// resultant overflows even bignum).
fn eval_multipoly_value(p: &MultiPoly, point: &BTreeMap<SymbolId, Value>) -> Option<Value> {
    let mut acc = Value::Real(Rational::zero());
    for (k, &c) in &p.terms {
        // term = c · ∏ vᵢ^eᵢ.
        let mut term = Value::Real(c);
        for &(v, e) in k {
            let base = point.get(&v)?;
            for _ in 0..e {
                term = value_mul(&term, base)?;
            }
        }
        acc = value_add(&acc, &term)?;
    }
    Some(acc)
}

/// Lift a real-sorted [`Value`] (rational or algebraic) to a [`RealAlgebraic`].
/// `None` on overflow or a non-real value.
fn value_as_algebraic(v: &Value) -> Option<RealAlgebraic> {
    match v {
        Value::RealAlgebraic(a) => Some(a.clone()),
        Value::Real(c) => RealAlgebraic::from_rational(*c),
        _ => None,
    }
}

/// Cap on the number of divisor candidates enumerated by [`try_rationalize`]'s
/// rational-root-theorem search (per endpoint). A composite constant/leading
/// coefficient with more divisors declines the rationality check (keeping the
/// value as an algebraic — still sound, just not collapsed). Bounded ⇒ no hang.
const RATIONALIZE_MAX_DIVISORS: usize = 256;

/// Map a [`RealAlgebraic`] result back to a [`Value`]. A degree-1 defining poly
/// `q·t + r` denotes the exact rational `−r/q`. A HIGHER-degree poly may still
/// denote a rational (e.g. `√2 · 1/√2 = 1` arrives as a root of `4t² − 4`): the
/// rational-root-theorem search [`try_rationalize`] recovers it. Collapsing to a
/// [`Value::Real`] keeps arithmetic exact and prevents an avoidable field-arithmetic
/// overflow downstream; failing the check just leaves an algebraic value (still
/// sound). Detection is exact (`compare_rational == Equal`), never a wrong collapse.
fn algebraic_result_to_value(a: RealAlgebraic) -> Value {
    if let Some(c) = try_rationalize(&a) {
        return Value::Real(c);
    }
    Value::RealAlgebraic(a)
}

/// The positive divisors of `|n|` (for `n ≠ 0`), bounded by
/// [`RATIONALIZE_MAX_DIVISORS`]. `None` if `n == 0` or the divisor set exceeds the
/// cap (decline — keep the value algebraic).
fn positive_divisors(n: i128) -> Option<Vec<i128>> {
    let m = n.checked_abs()?;
    if m == 0 {
        return None;
    }
    let mut out: Vec<i128> = Vec::new();
    let mut d: i128 = 1;
    while d.checked_mul(d)? <= m {
        if m % d == 0 {
            out.push(d);
            let other = m / d;
            if other != d {
                out.push(other);
            }
            if out.len() > RATIONALIZE_MAX_DIVISORS {
                return None;
            }
        }
        d = d.checked_add(1)?;
    }
    Some(out)
}

/// If the algebraic number `a` is in fact rational, return that exact rational.
///
/// By the rational-root theorem, a rational root `p/q` (lowest terms) of `a`'s
/// integer defining polynomial has `p | a₀` (constant) and `q | aₙ` (leading). We
/// enumerate those bounded candidates lying within `a`'s isolating interval and
/// confirm exactly via `a.compare_rational(&cand) == Equal` (which refines safely).
/// `None` if `a` is irrational or the candidate enumeration overflows / exceeds the
/// cap — never a wrong rationalization (the equality check is exact).
fn try_rationalize(a: &RealAlgebraic) -> Option<Rational> {
    // Rational-root enumeration runs in `i128`: a poly or interval that does not
    // fit `i128` declines (the value stays algebraic — still sound).
    let poly = a.defining_poly_i128()?;
    let poly = poly.as_slice();
    // Trimmed degree and the (nonzero) constant + leading coefficients.
    let mut deg_plus_one = poly.len();
    while deg_plus_one > 0 && poly[deg_plus_one - 1] == 0 {
        deg_plus_one -= 1;
    }
    if deg_plus_one < 2 {
        return None; // constant or empty ⇒ not a usable root poly
    }
    let lead = poly[deg_plus_one - 1];
    let a0 = poly[0];
    if a0 == 0 {
        // 0 is a root; but a `RealAlgebraic` is irrational by construction, so this
        // does not arise. Stay safe and decline.
        return None;
    }
    let (lo, hi) = a.interval()?;
    let p_divs = positive_divisors(a0)?;
    let q_divs = positive_divisors(lead)?;
    for &p in &p_divs {
        for &q in &q_divs {
            for signed in [p, p.checked_neg()?] {
                let Some(cand) = Rational::checked_new(signed, q) else {
                    continue;
                };
                // Must lie within the isolating interval (cheap reject).
                if cand.checked_cmp(&lo)? != Ordering::Greater
                    || cand.checked_cmp(&hi)? != Ordering::Less
                {
                    continue;
                }
                if a.compare_rational(&cand)? == Ordering::Equal {
                    return Some(cand);
                }
            }
        }
    }
    None
}

/// Exact `a + b` of two real-sorted [`Value`]s (rational or algebraic). A pure
/// rational sum stays rational (exact); any algebraic operand uses
/// [`RealAlgebraic::add`]. `None` on overflow / decline.
fn value_add(a: &Value, b: &Value) -> Option<Value> {
    if let (Value::Real(x), Value::Real(y)) = (a, b) {
        return Some(Value::Real(x.checked_add(*y)?));
    }
    // A rational operand `c` added to an algebraic `α` is the exact affine image
    // `α + c` (`affine_algebraic(α, 1, c)`) — an exact, resultant-free derived
    // algebraic number. This is more precise than lifting `c` to a degree-1
    // algebraic and running the sum resultant (whose wide rational bracket can
    // capture multiple roots of the result poly and decline). Only when BOTH are
    // genuinely algebraic do we use the resultant-based `RealAlgebraic::add`.
    match (a, b) {
        (Value::Real(c), Value::RealAlgebraic(alg))
        | (Value::RealAlgebraic(alg), Value::Real(c)) => {
            return Some(algebraic_result_to_value(affine_algebraic(
                alg,
                Rational::integer(1),
                *c,
            )?));
        }
        _ => {}
    }
    let alpha = value_as_algebraic(a)?;
    let beta = value_as_algebraic(b)?;
    Some(algebraic_result_to_value(alpha.add(&beta)?))
}

/// Exact `a · b` of two real-sorted [`Value`]s. A rational-`0` operand yields the
/// exact rational `0` (a [`RealAlgebraic`] is never `0`). A pure rational product
/// stays rational; any algebraic operand uses [`RealAlgebraic::mul`]. `None` on
/// overflow / decline.
fn value_mul(a: &Value, b: &Value) -> Option<Value> {
    if matches!(a, Value::Real(c) if c.is_zero()) || matches!(b, Value::Real(c) if c.is_zero()) {
        return Some(Value::Real(Rational::zero()));
    }
    if let (Value::Real(x), Value::Real(y)) = (a, b) {
        return Some(Value::Real(x.checked_mul(*y)?));
    }
    // A (nonzero) rational operand `c` times an algebraic `α` is the exact affine
    // image `c·α` (`affine_algebraic(α, c, 0)`) — exact, resultant-free, and avoids
    // the wide-bracket decline of lifting `c` to a degree-1 algebraic and running
    // the product resultant. Only genuinely algebraic × algebraic uses the
    // resultant-based `RealAlgebraic::mul`.
    match (a, b) {
        (Value::Real(c), Value::RealAlgebraic(alg))
        | (Value::RealAlgebraic(alg), Value::Real(c)) => {
            return Some(algebraic_result_to_value(affine_algebraic(
                alg,
                *c,
                Rational::zero(),
            )?));
        }
        _ => {}
    }
    let alpha = value_as_algebraic(a)?;
    let beta = value_as_algebraic(b)?;
    Some(algebraic_result_to_value(alpha.mul(&beta)?))
}

/// The exact sign of a real-sorted [`Value`]. A rational uses its numerator's
/// sign; an algebraic number (irrational by construction, so never zero) is
/// compared exactly against `0` via its isolating interval. `None` on overflow.
fn value_sign(v: &Value) -> Option<Sign> {
    match v {
        Value::Real(q) => Some(Sign::of_rational(*q)),
        Value::RealAlgebraic(a) => match a.compare_rational(&Rational::zero())? {
            Ordering::Less => Some(Sign::Neg),
            Ordering::Equal => Some(Sign::Zero),
            Ordering::Greater => Some(Sign::Pos),
        },
        _ => None,
    }
}

/// The degree of a [`MultiPoly`] in one variable `v` (highest exponent of `v`
/// across its monomials; 0 if `v` does not appear).
pub(crate) fn degree_in(p: &MultiPoly, v: SymbolId) -> u32 {
    let mut d = 0u32;
    for k in p.terms.keys() {
        for &(s, e) in k {
            if s == v {
                d = d.max(e);
            }
        }
    }
    d
}

/// View the bivariate `p` as a univariate polynomial in `elim` whose coefficients
/// are univariate **rational** polynomials in `keep` (LSB-first). The outer `Vec`
/// is indexed by the exponent of `elim`; each inner `Vec<Rational>` is LSB-first
/// in `keep`. Returns `None` if `p` mentions any variable other than {elim, keep}
/// or on a degree overflow.
fn poly_in_elim_over_keep(
    p: &MultiPoly,
    elim: SymbolId,
    keep: SymbolId,
) -> Option<Vec<Vec<Rational>>> {
    let dy = usize::try_from(degree_in(p, elim)).ok()?;
    let dx = usize::try_from(degree_in(p, keep)).ok()?;
    let mut out: Vec<Vec<Rational>> = vec![vec![Rational::zero(); dx + 1]; dy + 1];
    for (k, &c) in &p.terms {
        let mut ey = 0u32;
        let mut ex = 0u32;
        for &(s, e) in k {
            if s == elim {
                ey = e;
            } else if s == keep {
                ex = e;
            } else {
                return None; // foreign variable
            }
        }
        let iy = usize::try_from(ey).ok()?;
        let ix = usize::try_from(ex).ok()?;
        out[iy][ix] = out[iy][ix].checked_add(c)?;
    }
    Some(out)
}

/// `Res_elim(p, q)` as a univariate **integer** polynomial in `keep`, by the
/// Sylvester determinant. Entries are univariate rational polynomials in `keep`;
/// the determinant is computed (in [`axeyum_ir::poly`]) by Leibniz permutation
/// expansion over that polynomial ring (exact, bounded by `MAX_SYLVESTER_DIM`).
/// Denominators are then cleared to integers (LSB-first). Returns `None` on a
/// foreign variable, a dimension over the cap, an identically-zero resultant, or
/// any overflow.
fn resultant_univariate(
    p: &MultiPoly,
    q: &MultiPoly,
    elim: SymbolId,
    keep: SymbolId,
) -> Option<Vec<i128>> {
    if isolate_deadline_reached() {
        return None; // #85: bail the O(atoms²) resultant loop on timeout
    }
    let pc = poly_in_elim_over_keep(p, elim, keep)?;
    let qc = poly_in_elim_over_keep(q, elim, keep)?;
    let m = pc.len() - 1; // deg_elim(p)
    let n = qc.len() - 1; // deg_elim(q)
    if m == 0 || n == 0 {
        return None; // not genuinely bivariate in `elim`; cannot eliminate
    }
    if m + n > MAX_SYLVESTER_DIM {
        return None;
    }
    // Build the (m+n)×(m+n) Sylvester matrix (shared `axeyum-ir::poly` primitive),
    // then take its determinant by Leibniz expansion (dim ≤ MAX_SYLVESTER_DIM).
    let mat = axeyum_ir::poly::sylvester_matrix(&pc, &qc)?;
    let det = sylvester_determinant(&mat)?;
    // Clear denominators → integer poly. A genuinely-zero determinant declines.
    if det.iter().all(|c| c.is_zero()) {
        return None;
    }
    rat_coeffs_to_integer(&det)
}

/// Union-find root with path-halving.
fn uf_find(parent: &mut [usize], mut x: usize) -> usize {
    while parent[x] != x {
        parent[x] = parent[parent[x]];
        x = parent[x];
    }
    x
}

/// Connected components of `atoms` under the "share a variable" relation,
/// returned as groups of atom references (deterministic order).
fn connected_components<'a>(atoms: &[&'a MultiAtom]) -> Vec<Vec<&'a MultiAtom>> {
    let n = atoms.len();
    let mut parent: Vec<usize> = (0..n).collect();
    // Union atoms that share any variable.
    let var_sets: Vec<BTreeSet<SymbolId>> = atoms.iter().map(|a| a.poly.vars()).collect();
    for i in 0..n {
        for j in (i + 1)..n {
            if !var_sets[i].is_disjoint(&var_sets[j]) {
                let ri = uf_find(&mut parent, i);
                let rj = uf_find(&mut parent, j);
                if ri != rj {
                    parent[ri] = rj;
                }
            }
        }
    }
    // Group by root, preserving first-appearance order for determinism.
    let mut order: Vec<usize> = Vec::new();
    let mut groups: BTreeMap<usize, Vec<&MultiAtom>> = BTreeMap::new();
    for (i, atom) in atoms.iter().enumerate() {
        let r = uf_find(&mut parent, i);
        if !groups.contains_key(&r) {
            order.push(r);
        }
        groups.entry(r).or_default().push(atom);
    }
    order
        .into_iter()
        .map(|r| groups.remove(&r).unwrap())
        .collect()
}

/// Evaluate a multivariate polynomial under a model that binds every variable
/// it mentions to a concrete [`Value`] (rational or algebraic). Returns the
/// resulting value. `None` on overflow, an unbound variable, or a case that
/// would require multiplying two *distinct* algebraic values (the deferred
/// field-arithmetic case).
fn eval_multipoly_under_model(p: &MultiPoly, model: &Model) -> Option<Value> {
    // Partition variables into rational-valued and algebraic-valued.
    let vars = p.vars();
    let mut rationals: BTreeMap<SymbolId, Rational> = BTreeMap::new();
    let mut algebraic: Option<SymbolId> = None;
    for v in &vars {
        match model.get(*v)? {
            Value::Real(q) => {
                rationals.insert(*v, q);
            }
            Value::RealAlgebraic(_) => {
                if algebraic.is_some() && algebraic != Some(*v) {
                    // Two distinct algebraic variables in one polynomial: the
                    // deferred algebraic-product case. Decline.
                    return None;
                }
                algebraic = Some(*v);
            }
            _ => return None,
        }
    }

    match algebraic {
        None => {
            // Fully rational: evaluate exactly.
            let q = eval_multipoly_rational(p, &rationals)?;
            Some(Value::Real(q))
        }
        Some(av) => {
            // Substitute the rational variables, leaving a single-variable
            // polynomial in `av`. If the residual is constant, the value is that
            // rational; if it is *affine* in `av` (`a·av + b`, a ≠ 0) we build the
            // exact derived algebraic value by an affine transform of `av`'s
            // defining polynomial and isolating interval (sound: it is one
            // algebraic number mapped through an affine map, not a product of two
            // distinct algebraic numbers). Anything higher-degree in `av` would
            // need genuine algebraic field arithmetic — decline.
            let alg = model.get(av)?.as_real_algebraic()?.clone();
            let residual = substitute_rationals(p, &rationals)?; // single-var in `av`
            classify_residual(&residual, av, &alg)
        }
    }
}

/// Evaluate a fully-rational multivariate polynomial. `None` on overflow.
fn eval_multipoly_rational(p: &MultiPoly, vals: &BTreeMap<SymbolId, Rational>) -> Option<Rational> {
    let mut acc = Rational::zero();
    for (k, &c) in &p.terms {
        let mut term = c;
        for &(v, e) in k {
            let base = *vals.get(&v)?;
            for _ in 0..e {
                term = term.checked_mul(base)?;
            }
        }
        acc = acc.checked_add(term)?;
    }
    Some(acc)
}

/// Substitute the rational-valued variables into `p`, returning a polynomial in
/// the remaining (algebraic) variable(s). `None` on overflow.
fn substitute_rationals(p: &MultiPoly, vals: &BTreeMap<SymbolId, Rational>) -> Option<MultiPoly> {
    let mut out = p.clone();
    for (&v, &q) in vals {
        out = out.substitute(v, &MultiPoly::constant(q))?;
    }
    Some(out)
}

/// Classify a residual single-variable polynomial (in `av`, whose value is the
/// algebraic number `alg`) into the value it denotes, for the shapes slice 1 can
/// represent exactly without algebraic *field* arithmetic:
///
/// - a constant → that rational;
/// - an **affine** form `a·av + b` (a ≠ 0) → the exact derived algebraic value
///   obtained by affine-transforming `alg` (sound: an affine image of a single
///   algebraic number, not a product/sum of two distinct algebraic numbers).
///   A degenerate affine image that lands on a rational (only possible if `alg`
///   were rational, which it is not) does not arise.
///
/// Anything of degree ≥ 2 in `av` declines (it would need field arithmetic).
fn classify_residual(residual: &MultiPoly, av: SymbolId, alg: &RealAlgebraic) -> Option<Value> {
    if residual.is_zero() {
        return Some(Value::Real(Rational::zero()));
    }
    // Constant?
    if residual.vars().is_empty() {
        let q = residual.terms.get(&Vec::new()).copied()?;
        return Some(Value::Real(q));
    }
    // Extract the affine coefficients: residual = a·av + b, rejecting any term of
    // degree ≥ 2 or in any other variable.
    let mut a = Rational::zero();
    let mut b = Rational::zero();
    for (k, &c) in &residual.terms {
        match k.as_slice() {
            [] => b = c,
            [(v, 1)] if *v == av => a = c,
            _ => return None, // nonlinear or foreign variable
        }
    }
    if a.is_zero() {
        return None;
    }
    // Build the affine image y = a·α + b as an exact algebraic number.
    affine_algebraic(alg, a, b).map(Value::RealAlgebraic)
}

/// The exact algebraic number `y = a·α + b` (`a ≠ 0`) given `α` as a
/// [`RealAlgebraic`]. If `α` is the unique root of `p(t)` in `(lo, hi)`, then `y`
/// is the unique root of `p((t − b)/a)` (denominators cleared to integers) in the
/// affine-mapped interval `(a·lo + b, a·hi + b)` (endpoints swapped when `a < 0`).
/// `None` on any overflow / coefficient-guard trip.
fn affine_algebraic(alpha: &RealAlgebraic, a: Rational, b: Rational) -> Option<RealAlgebraic> {
    // q(t) = p((t − b)/a): substitute the linear argument `(t − b)/a` into p.
    // Represent p as a single-variable MultiPoly over a placeholder, then compose
    // with the linear map, then integer-clear.
    // The affine map runs in `i128`: an algebraic input whose defining poly or
    // interval does not fit `i128` declines (a sound `Unknown`).
    let p = alpha.defining_poly_i128()?;
    let p = p.as_slice();
    // arg(t) = (1/a)·t + (−b/a).
    let inv_a = Rational::integer(1).checked_div(a)?;
    let neg_b_over_a = b.checked_neg()?.checked_div(a)?;
    // Horner-compose: q = (((pₙ·arg + pₙ₋₁)·arg + …)·arg + p₀), as rational coeffs
    // in `t` (LSB-first), where `arg = inv_a·t + neg_b_over_a`.
    let mut acc: Vec<Rational> = vec![Rational::zero()];
    for &c in p.iter().rev() {
        // acc := acc * arg + c.
        acc = poly_mul_linear(&acc, inv_a, neg_b_over_a)?;
        acc[0] = acc[0].checked_add(Rational::integer(c))?;
    }
    let qpoly = rat_coeffs_to_integer(&acc)?;
    // Map the isolating interval.
    let (lo, hi) = alpha.interval()?;
    let mlo = a.checked_mul(lo)?.checked_add(b)?;
    let mhi = a.checked_mul(hi)?.checked_add(b)?;
    let (nlo, nhi) = if mlo.checked_cmp(&mhi)? == Ordering::Less {
        (mlo, mhi)
    } else {
        (mhi, mlo)
    };
    RealAlgebraic::new(qpoly, nlo, nhi)
}

/// Multiply an LSB-first rational polynomial `acc` by the linear `(m·t + k)`,
/// returning the product coefficients. `None` on overflow.
fn poly_mul_linear(acc: &[Rational], m: Rational, k: Rational) -> Option<Vec<Rational>> {
    let mut out = vec![Rational::zero(); acc.len() + 1];
    for (i, &c) in acc.iter().enumerate() {
        // c·t^i · (m·t + k) = (c·m)·t^{i+1} + (c·k)·t^i.
        let cm = c.checked_mul(m)?;
        let ck = c.checked_mul(k)?;
        out[i + 1] = out[i + 1].checked_add(cm)?;
        out[i] = out[i].checked_add(ck)?;
    }
    Some(out)
}

/// Replay the assembled full model against every original assertion. Rational
/// vars evaluate through the ground evaluator; an assertion that mentions the
/// (at most one, after applying the eliminated-variable definitions `subst`)
/// algebraic var is checked by exact polynomial sign evaluation.
///
/// Each eliminated variable's definition `y = L` is substituted back into every
/// atom before checking. This is exactly the same algebra used to build the
/// model, so it cannot introduce error, and it guarantees no atom retains more
/// than the single component algebraic variable — sidestepping algebraic field
/// arithmetic. Returns `false` on any failure, indeterminate sign, or
/// unsupported shape (the caller then declines — never a wrong `Sat`).
fn replay_multivariate(
    arena: &TermArena,
    assertions: &[TermId],
    model: &Model,
    subst: &[(SymbolId, MultiPoly)],
) -> bool {
    // Does the model bind any variable to an algebraic value?
    let has_algebraic = model_has_algebraic(model);
    if !has_algebraic {
        // Pure-rational model: the ground evaluator decides every assertion.
        let asg = model.to_assignment();
        return assertions
            .iter()
            .all(|&a| matches!(eval(arena, a, &asg), Ok(Value::Bool(true))));
    }
    // The model has algebraic variables. Re-collect the (multivariate) atoms,
    // apply the back-substitutions (so a defining equation coupling two algebraic
    // vars collapses to its surviving component variable), and check each exactly.
    let mut atoms: Vec<MultiAtom> = Vec::new();
    for &a in assertions {
        if collect_multi_conjuncts(arena, a, &mut atoms).is_none() {
            return false;
        }
    }
    for atom in &atoms {
        // Apply every elimination definition, in elimination order, into the atom.
        let mut poly = atom.poly.clone();
        for (y, l) in subst {
            let Some(next) = poly.substitute(*y, l) else {
                return false;
            };
            poly = next;
        }
        let reduced = MultiAtom {
            cmp: atom.cmp,
            poly,
        };
        if !replay_multi_atom(&reduced, model) {
            return false;
        }
    }
    true
}

/// Whether the model binds at least one variable to an algebraic value.
fn model_has_algebraic(model: &Model) -> bool {
    model
        .iter()
        .any(|(_, v)| matches!(v, Value::RealAlgebraic(_)))
}

/// Exact replay of one multivariate atom `poly ⋈ 0` under a model. Rational
/// vars are substituted; the residual is constant (→ rational sign), single-
/// variable in one algebraic var (→ `sign_at`), or — for a genuinely coupled
/// component whose model binds TWO algebraic coordinates — evaluated exactly by
/// `RealAlgebraic` field arithmetic at the algebraic point ([`multipoly_sign_at`],
/// the grid-lift evaluator). Returns `true` iff the comparison holds; `false` on
/// any overflow / unbound var / indeterminacy (the caller then declines — never a
/// wrong `Sat`).
fn replay_multi_atom(atom: &MultiAtom, model: &Model) -> bool {
    // Collect the rational bindings for this atom's variables; detect algebraic ones.
    let vars = atom.poly.vars();
    let mut rationals: BTreeMap<SymbolId, Rational> = BTreeMap::new();
    let mut algebraic_count = 0usize;
    let mut sole_algebraic: Option<SymbolId> = None;
    for v in &vars {
        match model.get(*v) {
            Some(Value::Real(q)) => {
                rationals.insert(*v, q);
            }
            Some(Value::RealAlgebraic(_)) => {
                algebraic_count += 1;
                sole_algebraic = Some(*v);
            }
            _ => return false,
        }
    }
    if algebraic_count >= 2 {
        // Two (or more) algebraic coordinates in one atom: evaluate the FULL
        // polynomial exactly at the algebraic point by field arithmetic. Every
        // variable of the atom is bound in the model (checked above), so the point
        // is complete. A `None` (overflow / decline) ⇒ `false` (the caller
        // declines — never a wrong Sat).
        let mut point: BTreeMap<SymbolId, Value> = BTreeMap::new();
        for v in &vars {
            match model.get(*v) {
                Some(val) => {
                    point.insert(*v, val);
                }
                None => return false,
            }
        }
        return match multipoly_sign_at(&atom.poly, &point) {
            Some(s) => sign_satisfies(atom.cmp, s),
            None => false,
        };
    }
    let Some(residual) = substitute_rationals(&atom.poly, &rationals) else {
        return false;
    };
    match sole_algebraic {
        None => {
            // Constant residual: check the comparison directly.
            let q = residual
                .terms
                .get(&Vec::new())
                .copied()
                .unwrap_or_else(Rational::zero);
            sign_satisfies(atom.cmp, Sign::of_rational(q))
        }
        Some(av) => {
            // Single-variable residual in `av`: integer-clear and use `sign_at`.
            let Some(alg) = model.get(av).and_then(|v| v.as_real_algebraic().cloned()) else {
                return false;
            };
            let Some(ipoly) = residual.to_single_var_integer_poly(av) else {
                return false;
            };
            match alg.sign_at(&ipoly) {
                Some(s) => sign_satisfies(atom.cmp, s),
                None => false,
            }
        }
    }
}

/// Collect every **Real-sorted** symbol that occurs in the term `t` (transitive),
/// into `out`. Used to bind any cancelled-but-still-present free variable before
/// the ground-evaluator replay (a symbol can vanish from a normalized polynomial
/// yet remain in the raw term the evaluator reads). Only Real symbols are gathered
/// so a non-Real symbol is never mis-bound to a Real value.
fn collect_term_symbols(arena: &TermArena, t: TermId, out: &mut BTreeSet<SymbolId>) {
    let mut stack = vec![t];
    let mut seen: BTreeSet<TermId> = BTreeSet::new();
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur) {
            continue;
        }
        match arena.node(cur) {
            TermNode::Symbol(s) if arena.sort_of(cur) == Sort::Real => {
                out.insert(*s);
            }
            TermNode::App { args, .. } => stack.extend(args.iter().copied()),
            _ => {}
        }
    }
}

/// The set of all Real-sorted symbols occurring across `assertions`.
fn real_symbols_of(arena: &TermArena, assertions: &[TermId]) -> BTreeSet<SymbolId> {
    let mut out = BTreeSet::new();
    for &a in assertions {
        collect_term_symbols(arena, a, &mut out);
    }
    out
}

/// Multivariate analogue of [`collect_conjuncts`]: flatten a Boolean assertion
/// into multivariate polynomial comparisons, **allowing multiple variables**.
/// Declines (`None`) on any non-conjunctive structure or non-polynomial atom.
///
/// The `and` spine is flattened with an explicit stack, not recursion: its depth
/// is the assertion's nesting depth, which an SMT-LIB source controls directly
/// (`(and (and (and …)))`), so a recursive walk **aborted** the process with a
/// stack overflow instead of letting the solver report a first-class `unknown`
/// (the failure mode fixed in `fcc8760d`). `work` is a stack, so conjuncts are
/// still visited — and `atoms` still filled — left to right.
fn collect_multi_conjuncts(
    arena: &TermArena,
    assertion: TermId,
    atoms: &mut Vec<MultiAtom>,
) -> Option<()> {
    let mut work = vec![assertion];
    while let Some(term) = work.pop() {
        if let TermNode::App {
            op: Op::BoolAnd,
            args,
        } = arena.node(term)
        {
            work.extend(args.iter().rev().copied());
            continue;
        }
        let (cmp, poly) = match_multi_constraint(arena, term)?;
        atoms.push(MultiAtom { cmp, poly });
    }
    Some(())
}

/// Count the **distinct cross-product monomials** of the NORMALIZED polynomials
/// of `assertions`, for the deterministic OOM admission gate in
/// [`crate::nra::check_with_nra`].
///
/// A *cross-product monomial* is a nonzero-coefficient monomial mentioning **two
/// or more distinct variables** (e.g. `x·y`, `x·y·z`, `x²·y`). Pure powers of a
/// single variable (`x²`, `x³`) are squares/powers — cheap, never counted —
/// matching the raw gate's exclusion of `a == b`.
///
/// This counts over the canonical [`MultiPoly`] (like monomials collected,
/// zero-coefficient terms dropped, cancelling pairs removed), so it is **not
/// inflated** by `0·y·z` monomials or algebraically-cancelling products that the
/// raw term-tree walk over-counts. It is purely a *count* used by the gate; it
/// changes no verdict and only relaxes a conservative OOM refusal.
///
/// Returns `None` if any assertion is not a conjunction of multivariate
/// polynomial comparisons (so the caller falls back to the raw term-tree count,
/// preserving the original gate for shapes this normalizer cannot represent).
pub(crate) fn normalized_cross_product_count(
    arena: &TermArena,
    assertions: &[TermId],
) -> Option<usize> {
    let mut atoms: Vec<MultiAtom> = Vec::new();
    for &a in assertions {
        collect_multi_conjuncts(arena, a, &mut atoms)?;
    }
    let mut cross: BTreeSet<MonoKey> = BTreeSet::new();
    for atom in &atoms {
        for key in atom.poly.terms.keys() {
            // `terms` already excludes zero-coefficient monomials. A monomial with
            // ≥ 2 distinct variables is a cross-product (the `key` is a sorted list
            // of `(var, exp)` pairs, one entry per distinct variable).
            if key.len() >= 2 {
                cross.insert(key.clone());
            }
        }
    }
    Some(cross.len())
}

/// Multivariate analogue of [`match_real_poly_constraint`]: a real comparison
/// whose `lhs − rhs` collects to a multivariate polynomial.
fn match_multi_constraint(arena: &TermArena, assertion: TermId) -> Option<(Cmp, MultiPoly)> {
    let TermNode::App { op, args } = arena.node(assertion) else {
        return None;
    };
    if matches!(op, Op::BoolNot) {
        let inner = args[0];
        let TermNode::App {
            op: inner_op,
            args: inner_args,
        } = arena.node(inner)
        else {
            return None;
        };
        // Dualize a negated real (in)equality to its complementary relation, so
        // refutation queries — which arrive as `¬goal` and are usually stated as
        // `≤`/`≥`/`=` — reach the decider (including the SOS/PSD certificate) rather
        // than falling through to the abstraction search. `lhs − rhs` is the same
        // polynomial as the un-negated comparison; only the relation flips.
        let cmp = match inner_op {
            Op::Eq => {
                if arena.sort_of(inner_args[0]) != Sort::Real {
                    return None;
                }
                Cmp::Ne // ¬(a = b)  ⇔  a ≠ b
            }
            Op::RealLt => Cmp::Ge, // ¬(a < b)  ⇔  a ≥ b
            Op::RealLe => Cmp::Gt, // ¬(a ≤ b)  ⇔  a > b
            Op::RealGt => Cmp::Le, // ¬(a > b)  ⇔  a ≤ b
            Op::RealGe => Cmp::Lt, // ¬(a ≥ b)  ⇔  a < b
            _ => return None,
        };
        let poly = collect_multi_diff(arena, inner_args[0], inner_args[1])?;
        return Some((cmp, poly));
    }
    let cmp = match op {
        Op::Eq => Cmp::Eq,
        Op::RealLt => Cmp::Lt,
        Op::RealLe => Cmp::Le,
        Op::RealGt => Cmp::Gt,
        Op::RealGe => Cmp::Ge,
        _ => return None,
    };
    if matches!(op, Op::Eq) && arena.sort_of(args[0]) != Sort::Real {
        return None;
    }
    let poly = collect_multi_diff(arena, args[0], args[1])?;
    Some((cmp, poly))
}

fn collect_multi_diff(arena: &TermArena, lhs: TermId, rhs: TermId) -> Option<MultiPoly> {
    // ONE memo for both sides; see [`PolyMemo`] for why this exists.
    let mut memo = MultiPolyMemo::default();
    let l = collect_multi(arena, lhs, &mut memo)?;
    let r = collect_multi(arena, rhs, &mut memo)?;
    l.sub(&r)
}

/// Per-walk memo for [`collect_multi`], the multivariate twin of [`PolyMemo`].
type MultiPolyMemo = HashMap<TermId, Option<MultiPoly>>;

/// Recursively collect a `Real`-sorted term into a multivariate rational
/// polynomial over `{+, −, ·, neg, RealConst, symbol}`. Anything else declines.
fn collect_multi(arena: &TermArena, t: TermId, memo: &mut MultiPolyMemo) -> Option<MultiPoly> {
    if let Some(hit) = memo.get(&t) {
        return hit.clone();
    }
    let computed = collect_multi_uncached(arena, t, memo);
    memo.insert(t, computed.clone());
    computed
}

fn collect_multi_uncached(
    arena: &TermArena,
    t: TermId,
    memo: &mut MultiPolyMemo,
) -> Option<MultiPoly> {
    if arena.sort_of(t) != Sort::Real {
        return None;
    }
    match arena.node(t) {
        TermNode::RealConst(r) => Some(MultiPoly::constant(*r)),
        TermNode::Symbol(s) => Some(MultiPoly::var(*s)),
        TermNode::App { op, args } => match op {
            Op::RealNeg if args.len() == 1 => collect_multi(arena, args[0], memo)?.neg(),
            Op::RealAdd if args.len() == 2 => {
                let a = collect_multi(arena, args[0], memo)?;
                let b = collect_multi(arena, args[1], memo)?;
                a.add(&b)
            }
            Op::RealSub if args.len() == 2 => {
                let a = collect_multi(arena, args[0], memo)?;
                let b = collect_multi(arena, args[1], memo)?;
                a.sub(&b)
            }
            Op::RealMul if args.len() == 2 => {
                let a = collect_multi(arena, args[0], memo)?;
                let b = collect_multi(arena, args[1], memo)?;
                a.mul(&b)
            }
            _ => None,
        },
        _ => None,
    }
}

// ============================================================================
// Integer-aware, UNSAT-ONLY polynomial-identity refutation (QF_NIA).
// ============================================================================
//
// A class of QF_NIA unsats is genuinely INTEGER-specific — real-relaxation is
// satisfiable, so the multivariate CAD (which requires `Sort::Real`) cannot see
// them. Example (`nl-eq-infer`, unsat):
//
//     i = −2s + i²          (E1: i² − i − 2s = 0)
//     i − n ≥ 1             (E2)
//     ¬(i − n ≥ 2)          (E3: i − n < 2 ⟺ i − n ≤ 1 over ℤ)
//     ¬(n = 2s − n²)        (D:  n² + n − 2s ≠ 0)
//
// Over ℝ this is SAT (`i−n = 1.5, i = 0, s = 0` works). Over ℤ, E2 ∧ E3 pin
// `i − n = 1`, and substituting `n = i−1` and `s = (i²−i)/2` (from E1) into D's
// polynomial collapses it IDENTICALLY to `0`, so D asserts `0 ≠ 0` — UNSAT.
//
// This refutation is **UNSAT-only**: it never constructs a model, so the
// rational-coefficient substitution `s = (i²−i)/2` (from `solve_for_var`) carries
// NO wrong-sat risk — it is used solely to reduce an asserted disequality to the
// zero polynomial. Soundness: every substitution `y := L` comes from an asserted
// equality `poly = 0` (a valid ℚ-consequence at every model satisfying it), and
// each injected tight-bound equality `g = 0` follows from two asserted
// inequalities `g ≥ 0` and `−g ≥ 0`. Hence when an asserted `p ≠ 0` reduces to
// the zero polynomial, the conjunction is unsatisfiable over ℤ (indeed over ℚ).
// The ONLY integer-specific step is tightening a strict `p < 0` to `−p − 1 ≥ 0`,
// valid because the query is QF_NIA. Any non-integer / non-polynomial / overflow
// shape DECLINES (`false`), never a verdict.

/// Try to refute a `QF_NIA` conjunction by polynomial identity. Returns `true` only
/// when the assertions are proven UNSATISFIABLE (see the section comment); `false`
/// declines on every other shape and never claims sat. All arithmetic is exact
/// rational; overflow declines.
pub(crate) fn integer_algebraic_refutation_within(
    arena: &TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
) -> bool {
    let _phase = crate::phase_breadcrumb::enter("integer-algebraic-refutation");
    // 1. Collect every assertion as an integer polynomial comparison `poly ⋈ 0`.
    let mut atoms: Vec<MultiAtom> = Vec::new();
    for &a in assertions {
        if axeyum_ir::stop::past_deadline(deadline)
            || collect_int_multi_conjuncts(arena, a, &mut atoms).is_none()
        {
            return false; // non-integer / non-polynomial shape ⇒ decline
        }
    }
    // Disequality targets `p ≠ 0`. With none, there is no identity to refute.
    let mut neqs: Vec<MultiPoly> = atoms
        .iter()
        .filter(|a| matches!(a.cmp, Cmp::Ne))
        .map(|a| a.poly.clone())
        .collect();
    if neqs.is_empty() {
        return false;
    }
    // 2. Equalities to substitute: the asserted `Eq` atoms, plus integer
    //    tight-bounds. Normalize every inequality atom to `g ≥ 0` (integer-tighten
    //    strict `<`/`>`); a pair `g ≥ 0`, `−g ≥ 0` from two atoms pins `g = 0`.
    let mut eqs: Vec<MultiPoly> = Vec::new();
    for atom in &atoms {
        if matches!(atom.cmp, Cmp::Eq) {
            eqs.push(atom.poly.clone());
        }
    }
    let mut ge_polys = Vec::new();
    for atom in &atoms {
        if axeyum_ir::stop::past_deadline(deadline) {
            return false;
        }
        ge_polys.extend(atom_as_ge(atom));
    }
    for i in 0..ge_polys.len() {
        if axeyum_ir::stop::past_deadline(deadline) {
            return false;
        }
        for j in (i + 1)..ge_polys.len() {
            if j % 256 == 0 && axeyum_ir::stop::past_deadline(deadline) {
                return false;
            }
            if let Some(sum) = ge_polys[i].add(&ge_polys[j])
                && sum.is_zero()
            {
                eqs.push(ge_polys[i].clone()); // g ≥ 0 ∧ −g ≥ 0 ⇒ g = 0
            }
        }
    }
    // 4. Substitution fixpoint: eliminate a variable from an equality (`y = L`,
    //    linear or standalone-linear via `solve_for_var`) into the other equalities
    //    AND the disequalities. A disequality that reaches the ZERO polynomial is
    //    `0 ≠ 0` ⇒ UNSAT. A residual equality that reduces to a nonzero constant
    //    (`c = 0`, `c ≠ 0`) is likewise UNSAT.
    for _ in 0..MAX_SUBST_ITERS {
        if neqs.iter().any(MultiPoly::is_zero) {
            return true;
        }
        let mut found: Option<(usize, SymbolId, MultiPoly)> = None;
        for (i, p) in eqs.iter().enumerate() {
            if axeyum_ir::stop::past_deadline(deadline) {
                return false;
            }
            if let Some((y, l)) = p.as_solvable_definition() {
                found = Some((i, y, l));
                break;
            }
        }
        let Some((idx, y, l)) = found else { break };
        let mut next_eqs: Vec<MultiPoly> = Vec::with_capacity(eqs.len().saturating_sub(1));
        for (i, p) in eqs.iter().enumerate() {
            if axeyum_ir::stop::past_deadline(deadline) {
                return false;
            }
            if i == idx {
                continue;
            }
            let Some(q) = p.substitute(y, &l) else {
                return false;
            };
            // A residual equality that is a nonzero constant is a contradiction.
            if let Some(c) = q.as_constant() {
                if !c.is_zero() {
                    return true;
                }
                continue; // 0 = 0, drop
            }
            next_eqs.push(q);
        }
        eqs = next_eqs;
        for d in &mut neqs {
            if axeyum_ir::stop::past_deadline(deadline) {
                return false;
            }
            let Some(q) = d.substitute(y, &l) else {
                return false;
            };
            *d = q;
        }
    }
    neqs.iter().any(MultiPoly::is_zero)
}

/// Normalize an integer (in)equality atom `poly ⋈ 0` to an equivalent `g ≥ 0`
/// (returns `g`). Strict comparisons are integer-tightened (`p < 0 ⟺ −p − 1 ≥ 0`,
/// `p > 0 ⟺ p − 1 ≥ 0`) — the sole integer-specific step, sound for `QF_NIA`.
/// `Eq`/`Ne` atoms (and any overflow) return `None`.
fn atom_as_ge(atom: &MultiAtom) -> Option<MultiPoly> {
    let one = MultiPoly::constant(Rational::integer(1));
    match atom.cmp {
        Cmp::Ge => Some(atom.poly.clone()),    // p ≥ 0
        Cmp::Le => atom.poly.neg(),            // p ≤ 0 ⟺ −p ≥ 0
        Cmp::Gt => atom.poly.sub(&one),        // p > 0 ⟺ p − 1 ≥ 0  (ℤ)
        Cmp::Lt => atom.poly.neg()?.sub(&one), // p < 0 ⟺ −p − 1 ≥ 0 (ℤ)
        Cmp::Eq | Cmp::Ne => None,
    }
}

/// Integer analogue of [`collect_multi_conjuncts`]: flatten `and`, collect each
/// leaf as an integer polynomial comparison. `None` on any non-integer /
/// non-polynomial leaf.
///
/// The `and` spine is flattened with an explicit stack, not recursion: its depth
/// is the assertion's nesting depth, which an SMT-LIB source controls directly
/// (`(and (and (and …)))`), so a recursive walk **aborted** the process with a
/// stack overflow instead of letting the solver report a first-class `unknown`
/// (the failure mode fixed in `fcc8760d`). `work` is a stack, so conjuncts are
/// still visited — and `atoms` still filled — left to right.
fn collect_int_multi_conjuncts(
    arena: &TermArena,
    assertion: TermId,
    atoms: &mut Vec<MultiAtom>,
) -> Option<()> {
    let mut work = vec![assertion];
    while let Some(term) = work.pop() {
        if let TermNode::App {
            op: Op::BoolAnd,
            args,
        } = arena.node(term)
        {
            work.extend(args.iter().rev().copied());
            continue;
        }
        let (cmp, poly) = match_int_multi_constraint(arena, term)?;
        atoms.push(MultiAtom { cmp, poly });
    }
    Some(())
}

/// Integer analogue of [`match_multi_constraint`]: an `Int` comparison (or its
/// negation) whose `lhs − rhs` collects to a multivariate polynomial.
fn match_int_multi_constraint(arena: &TermArena, assertion: TermId) -> Option<(Cmp, MultiPoly)> {
    let TermNode::App { op, args } = arena.node(assertion) else {
        return None;
    };
    if matches!(op, Op::BoolNot) {
        let TermNode::App {
            op: inner_op,
            args: inner_args,
        } = arena.node(args[0])
        else {
            return None;
        };
        let cmp = match inner_op {
            Op::Eq => {
                if arena.sort_of(inner_args[0]) != Sort::Int {
                    return None;
                }
                Cmp::Ne // ¬(a = b) ⇔ a ≠ b
            }
            Op::IntLt => Cmp::Ge, // ¬(a < b) ⇔ a ≥ b
            Op::IntLe => Cmp::Gt, // ¬(a ≤ b) ⇔ a > b
            Op::IntGt => Cmp::Le, // ¬(a > b) ⇔ a ≤ b
            Op::IntGe => Cmp::Lt, // ¬(a ≥ b) ⇔ a < b
            _ => return None,
        };
        let poly = collect_int_multi_diff(arena, inner_args[0], inner_args[1])?;
        return Some((cmp, poly));
    }
    let cmp = match op {
        Op::Eq => Cmp::Eq,
        Op::IntLt => Cmp::Lt,
        Op::IntLe => Cmp::Le,
        Op::IntGt => Cmp::Gt,
        Op::IntGe => Cmp::Ge,
        _ => return None,
    };
    if matches!(op, Op::Eq) && arena.sort_of(args[0]) != Sort::Int {
        return None;
    }
    let poly = collect_int_multi_diff(arena, args[0], args[1])?;
    Some((cmp, poly))
}

fn collect_int_multi_diff(arena: &TermArena, lhs: TermId, rhs: TermId) -> Option<MultiPoly> {
    collect_int_multi(arena, lhs)?.sub(&collect_int_multi(arena, rhs)?)
}

/// One frame of the explicit post-order walk in [`collect_int_multi`].
enum IntMultiStep {
    /// Visit `t`: memo-hit, or schedule its children then its own combine.
    Enter(TermId),
    /// Combine `t` from children guaranteed to be in the memo already.
    Combine(TermId),
}

/// Collect an `Int`-sorted term into a multivariate rational polynomial over
/// `{+, −, ·, neg, IntConst, symbol}`. `+`/`·` are folded over all arguments
/// (n-ary tolerant); anything else declines.
///
/// # Why this is an explicit worklist and not native recursion
///
/// `integer_algebraic_refutation` runs this on every `Unknown` the
/// auto-dispatcher produces, so its walk depth is the assertion's term depth.
/// Native recursion aborted the process with a stack overflow on a deep
/// left-associated `(+ (+ (+ x 1) 1) 1)` spine — an abort, so no first-class
/// `unknown` and a harness reads a crash (the failure mode of `fcc8760d`). The
/// memo additionally collapses shared subterms, which the recursive form
/// re-collected once per parent.
fn collect_int_multi(arena: &TermArena, t: TermId) -> Option<MultiPoly> {
    let mut memo: BTreeMap<TermId, MultiPoly> = BTreeMap::new();
    let mut work = vec![IntMultiStep::Enter(t)];
    while let Some(step) = work.pop() {
        let node = match step {
            IntMultiStep::Enter(t) => {
                if memo.contains_key(&t) {
                    continue;
                }
                if arena.sort_of(t) != Sort::Int {
                    return None;
                }
                match arena.node(t) {
                    TermNode::IntConst(i) => {
                        memo.insert(t, MultiPoly::constant(Rational::integer(*i)));
                        continue;
                    }
                    TermNode::Symbol(s) => {
                        memo.insert(t, MultiPoly::var(*s));
                        continue;
                    }
                    TermNode::App {
                        op: Op::IntNeg | Op::IntSub | Op::IntAdd | Op::IntMul,
                        args,
                    } => {
                        // `Combine(t)` sits *below* its children, so every
                        // operand is in the memo by the time it pops.
                        let args: Vec<TermId> = args.to_vec();
                        work.push(IntMultiStep::Combine(t));
                        work.extend(args.into_iter().rev().map(IntMultiStep::Enter));
                        continue;
                    }
                    _ => return None,
                }
            }
            IntMultiStep::Combine(t) => t,
        };
        let TermNode::App { op, args } = arena.node(node) else {
            unreachable!("Combine is only pushed for arithmetic App nodes")
        };
        let poly = match op {
            Op::IntNeg | Op::IntSub if args.len() == 1 => memo[&args[0]].neg()?,
            Op::IntSub if args.len() == 2 => memo[&args[0]].sub(&memo[&args[1]])?,
            Op::IntAdd => {
                let mut acc = MultiPoly::zero();
                for a in args {
                    acc = acc.add(&memo[a])?;
                }
                acc
            }
            Op::IntMul => {
                let mut acc = MultiPoly::constant(Rational::integer(1));
                for a in args {
                    acc = acc.mul(&memo[a])?;
                }
                acc
            }
            _ => return None,
        };
        memo.insert(node, poly);
    }
    memo.remove(&t)
}

// ============================================================================
// Degree-2 sum-of-squares / positive-semidefinite (PSD) refutation
// (sound, possibly incomplete).
// ============================================================================
//
// A real polynomial `p` of total degree ≤ 2 in variables x₁..xₙ is a quadratic
// form and can be written `p(x) = [x;1]ᵀ M [x;1]` with the symmetric rational
// (n+1)×(n+1) Gram matrix `M`:
//
//   M[i][i] = coeff(xᵢ²)
//   M[i][j] = M[j][i] = ½·coeff(xᵢxⱼ)         (i ≠ j, both real vars)
//   M[i][n] = M[n][i] = ½·coeff(xᵢ)           (linear term)
//   M[n][n] = constant term
//
// `[x;1]ᵀ M [x;1] = p(x)` identically (expanding the symmetric quadratic form
// reproduces every coefficient). Hence:
//   • `M` PSD  ⇒ `p(x) ≥ 0 ∀x` ⇒ a STRICT `p < 0` is UNSAT,
//   • `−M` PSD ⇒ `p(x) ≤ 0 ∀x` ⇒ a STRICT `p > 0` is UNSAT.
// These are SUFFICIENT (sound) conditions; failing them ⇒ decline (no verdict).
// We deliberately do NOT decide non-strict `≤`/`≥` atoms here: PSD yields `≥ 0`,
// not `> 0`, so `p ≤ 0` can be satisfied at a zero of `p`. We never emit Sat.
//
// Soundness rests on the exact rational LDLᵀ PSD test below; any `i128` overflow
// or unresolved sign during the factorization DECLINES (returns `false`), never
// a wrong Unsat. No floating point.

/// Attempt a degree-2 PSD refutation across all atoms of the conjunction. Any
/// single STRICT inequality atom that is globally one-signed (and so refuted
/// everywhere) makes the whole conjunction `Unsat`. Returns `None` to decline
/// (no atom certifies) — never `Sat`.
fn sos_refute_multivariate(atoms: &[MultiAtom]) -> Option<CheckResult> {
    for atom in atoms {
        if sos_certificate_for_strict_atom(atom.cmp, &atom.poly).is_some() {
            return Some(CheckResult::Unsat);
        }
    }
    None
}

/// Upper bound on an integer square weight `d` that [`SosCertificate::unit_squares`]
/// expands into `d` repeated squares (the reconstructed proof is linear in `d`, so a
/// large weight is declined as a later — denominator/scaling — slice).
const SOS_MAX_SQUARE_WEIGHT: i128 = 16;

axeyum_ir::cap_lever! {
    /// The effective value of [`SOS_MAX_SQUARE_WEIGHT`]: the compiled default, or
    /// `AXEYUM_SOS_MAX_SQUARE_WEIGHT` when that variable is set.
    ///
    /// A measurement lever, not a tuning knob. With the variable unset this is
    /// exactly `SOS_MAX_SQUARE_WEIGHT`, so the shipped binary is unchanged; a malformed
    /// value is refused rather than silently defaulted. See
    /// [`axeyum_ir::config_lever`] for the contract.
    fn sos_max_square_weight() -> i128 = "AXEYUM_SOS_MAX_SQUARE_WEIGHT" or SOS_MAX_SQUARE_WEIGHT;
}

/// A self-contained, independently re-checkable sum-of-squares refutation of a
/// STRICT quadratic inequality atom. [`SosCertificate::verify`] needs no arena or
/// solver state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SosCertificate {
    /// Monomials of `p` over canonical variable indices `0..n_vars` (the atom is
    /// `p < 0` when `strict_lt`, else `p > 0`). Each `(factors, coeff)` has total
    /// degree ≤ 2.
    terms: Vec<(Vec<(usize, u32)>, Rational)>,
    n_vars: usize,
    /// `true`: atom `p < 0`, certified by `M ⪰ 0` (⇒ `p ≥ 0`). `false`: atom
    /// `p > 0`, certified by `−M ⪰ 0` (⇒ `p ≤ 0`). Either contradicts the strict
    /// atom.
    strict_lt: bool,
    /// `LDLᵀ` factors of the certified matrix (`M` if `strict_lt`, else `−M`).
    l: Vec<Vec<Rational>>,
    d: Vec<Rational>,
}

impl SosCertificate {
    /// Bind the indexed polynomial to a strict source conjunct. The sign proof
    /// is universal, so canonical variable renaming is immaterial. No LDL
    /// search is needed here. Visit shared Boolean subterms only once.
    pub(crate) fn verifies_conjunct(&self, arena: &TermArena, assertions: &[TermId]) -> bool {
        if !self.verify() {
            return false;
        }
        let mut work = assertions.to_vec();
        let mut seen = std::collections::BTreeSet::new();
        while let Some(term) = work.pop() {
            if !seen.insert(term) {
                continue;
            }
            if let TermNode::App {
                op: Op::BoolAnd,
                args,
            } = arena.node(term)
            {
                work.extend(args);
                continue;
            }
            let Some((cmp, poly)) = match_multi_constraint(arena, term) else {
                continue;
            };
            if !matches!((cmp, self.strict_lt), (Cmp::Lt, true) | (Cmp::Gt, false))
                || poly.terms.len() != self.terms.len()
            {
                continue;
            }
            let vars: Vec<_> = poly.vars().into_iter().collect();
            if vars.len() == self.n_vars
                && poly
                    .terms
                    .iter()
                    .zip(&self.terms)
                    .all(|((key, coeff), (factors, value))| {
                        coeff == value
                            && key.len() == factors.len()
                            && key.iter().zip(factors).all(|((sym, power), (i, exp))| {
                                vars.get(*i) == Some(sym) && power == exp
                            })
                    })
            {
                return true;
            }
        }
        false
    }

    /// Independently re-validate this sum-of-squares refutation. **Fully
    /// independent of the producer**: it rebuilds the Gram matrix from
    /// `SosCertificate::terms`, never trusting any matrix the producer carried,
    /// then confirms the carried `LDLᵀ` factors reconstruct the certified target
    /// (`M` for `p < 0`, `−M` for `p > 0`) with `D ≥ 0`.
    ///
    /// `Some(true)`/`true` ⇒ `target ⪰ 0` ⇒ the certified quadratic form `p` is
    /// genuinely globally `≥ 0` (or `≤ 0`), so the STRICT atom is UNSAT. Returns
    /// `false` (never panics) on any malformed dimension, degree ≥ 3 monomial, or
    /// `i128`/`Rational` overflow — when in doubt, reject.
    #[must_use]
    pub fn verify(&self) -> bool {
        // 1. Rebuild the symmetric Gram matrix from the carried indexed terms,
        //    independent of any producer state. `None` ⇒ degree ≥ 3 / overflow.
        let Some(gram) = gram_from_indexed_terms(&self.terms, self.n_vars) else {
            return false;
        };
        let dim = self.n_vars + 1;
        // 2. The target the LDLᵀ factors must reconstruct.
        let target = if self.strict_lt {
            gram
        } else {
            match negate_matrix(&gram) {
                Some(neg) => neg,
                None => return false,
            }
        };
        // 3. Dimension sanity: `l` is dim×dim, `d` is dim.
        if target.len() != dim || self.d.len() != dim || self.l.len() != dim {
            return false;
        }
        if self.l.iter().any(|row| row.len() != dim) {
            return false;
        }
        // 4. Independently reconstruct L·D·Lᵀ and confirm it equals `target` with
        //    every D[k] ≥ 0 (the sum-of-squares nonnegativity condition).
        matches!(ldlt_reconstructs(&target, &self.l, &self.d), Some(true))
    }

    /// Number of real variables `n` (the matrix is `(n+1)×(n+1)`).
    #[must_use]
    pub(crate) fn n_vars(&self) -> usize {
        self.n_vars
    }

    /// The atom is `p < 0` (`true`) or `p > 0` (`false`).
    #[must_use]
    pub(crate) fn strict_lt(&self) -> bool {
        self.strict_lt
    }

    /// The certified polynomial `p`'s monomials over canonical variable indices
    /// `0..n_vars`, as `(factors, coeff)` with each `factors` a sorted list of
    /// `(var_index, exponent)` of total degree ≤ 2 (`[]` is the constant term).
    /// This is exactly the polynomial whose SOS the certificate refutes; the
    /// reconstructor reads it to build the faithful kernel encoding of `p`.
    #[must_use]
    pub(crate) fn poly_terms(&self) -> &[(Vec<(usize, u32)>, Rational)] {
        &self.terms
    }

    /// If this certificate is a **single perfect square of a ±1-coefficient linear
    /// form** — exactly ONE nonzero `D[k]` equal to `1`, all other `D` zero, and
    /// the square `ℓₖ(x) = Σⱼ L[j][k]·xⱼ + L[n][k]` having every variable
    /// coefficient `L[j][k] ∈ {−1, 0, +1}` and a **zero** affine entry `L[n][k]` —
    /// return that square's signed variable coefficients `[(var_index, ±1); …]`
    /// (ascending by index, zeros dropped). Otherwise `None` (decline): multiple
    /// nonzero `D`, `D[k] ≠ 1`, a coefficient needing scaling, or a nonzero affine
    /// row.
    ///
    /// The returned coefficients are over the SAME canonical indices as
    /// [`SosCertificate::poly_terms`], so `(Σ cⱼ·xⱼ)² = p` holds over ℚ (the
    /// reconstructor re-asserts this before trusting it).
    #[must_use]
    pub(crate) fn single_unit_square(&self) -> Option<Vec<(usize, i128)>> {
        let dim = self.n_vars + 1;
        if self.d.len() != dim || self.l.len() != dim {
            return None;
        }
        if self.l.iter().any(|row| row.len() != dim) {
            return None;
        }
        // Exactly one nonzero D[k], and it must equal 1.
        let one = Rational::integer(1);
        let mut sq_col: Option<usize> = None;
        for (k, &dk) in self.d.iter().enumerate() {
            if dk.is_zero() {
                continue;
            }
            if dk != one || sq_col.is_some() {
                return None; // ≠1, or a second nonzero square
            }
            sq_col = Some(k);
        }
        let k = sq_col?;
        // ℓₖ = column k of L, read over rows 0..dim. The affine entry (row n) must
        // be zero; each variable entry must be ∈ {−1, 0, +1}.
        let neg_one = Rational::integer(-1);
        let n = self.n_vars;
        if !self.l[n][k].is_zero() {
            return None; // nonzero affine row — outside this slice
        }
        let mut coeffs: Vec<(usize, i128)> = Vec::new();
        for j in 0..n {
            let c = self.l[j][k];
            if c.is_zero() {
                continue;
            }
            if c == one {
                coeffs.push((j, 1));
            } else if c == neg_one {
                coeffs.push((j, -1));
            } else {
                return None; // coefficient needs scaling — outside this slice
            }
        }
        if coeffs.is_empty() {
            return None; // the zero form squares to 0, never refutes p < 0
        }
        Some(coeffs)
    }

    /// If this certificate is a **sum of perfect squares of ±1-coefficient linear
    /// forms** — EVERY nonzero `D[k]` equals `1`, and each such square's column `k`
    /// of `L` has every variable coefficient `L[j][k] ∈ {−1, 0, +1}` and a **zero**
    /// affine entry `L[n][k]` — return the list of squares' signed unit coefficient
    /// vectors `[[(var_index, ±1); …]; …]`, one inner vector per nonzero `D[k]`
    /// (in ascending column order; within each square, ascending by index, zeros
    /// dropped). Otherwise `None` (decline): some nonzero `D[k] ≠ 1`, a coefficient
    /// needing scaling, a nonzero affine row, or a square whose form is identically
    /// zero.
    ///
    /// This is the multi-square generalization of [`SosCertificate::single_unit_square`]
    /// (which is the `m = 1` special case). The returned coefficients are over the
    /// SAME canonical indices as [`SosCertificate::poly_terms`], so
    /// `Σₖ (Σⱼ cₖⱼ·xⱼ)² = p` holds over ℚ (the reconstructor re-asserts this).
    #[must_use]
    pub(crate) fn unit_squares(&self) -> Option<Vec<Vec<(usize, i128)>>> {
        let dim = self.n_vars + 1;
        if self.d.len() != dim || self.l.len() != dim {
            return None;
        }
        if self.l.iter().any(|row| row.len() != dim) {
            return None;
        }
        let one = Rational::integer(1);
        let neg_one = Rational::integer(-1);
        let n = self.n_vars;
        let mut squares: Vec<Vec<(usize, i128)>> = Vec::new();
        for (k, &dk) in self.d.iter().enumerate() {
            if dk.is_zero() {
                continue;
            }
            // Accept a positive INTEGER weight `d` by emitting the square `d` times:
            // `d·ℓ²` is reconstructed as `ℓ² + … + ℓ²` (d copies), which the
            // nonnegativity fold and the ring normalizer already handle with no new
            // machinery. `d = 1` is the common case. A rational (non-integer) weight
            // needs denominator-clearing — a later slice — so it declines. The weight
            // is bounded to keep the (linear-in-d) proof size small.
            let weight = if dk == one {
                1
            } else if dk.denominator() == 1
                && dk.numerator() >= 1
                && dk.numerator() <= sos_max_square_weight()
            {
                dk.numerator()
            } else {
                return None; // rational or too-large weight — outside this slice
            };
            // Affine entry of column k must be zero.
            if !self.l[n][k].is_zero() {
                return None;
            }
            let mut coeffs: Vec<(usize, i128)> = Vec::new();
            for j in 0..n {
                let c = self.l[j][k];
                if c.is_zero() {
                    continue;
                }
                if c == one {
                    coeffs.push((j, 1));
                } else if c == neg_one {
                    coeffs.push((j, -1));
                } else {
                    return None; // coefficient needs scaling — outside this slice
                }
            }
            if coeffs.is_empty() {
                return None; // a zero form — would not refute p < 0 by itself
            }
            for _ in 0..weight {
                squares.push(coeffs.clone());
            }
        }
        if squares.is_empty() {
            return None; // no nonzero square ⇒ nothing to refute
        }
        Some(squares)
    }

    /// The **rational** sum-of-squares decomposition `p = Σₖ dₖ·ℓₖ²` carried by the
    /// `LDLᵀ` factors, with NO ±1 / integer-weight restriction: each returned entry
    /// is `(dₖ, [(var_index, cₖⱼ); …])` where `dₖ > 0` is the rational diagonal
    /// weight and `cₖⱼ = L[j][k]` are the rational variable coefficients of the
    /// `k`-th square's linear form `ℓₖ = Σⱼ cₖⱼ·xⱼ` (zeros dropped, ascending by
    /// index). Columns with `D[k] = 0` are dropped (they contribute nothing).
    ///
    /// The coefficients are over the SAME canonical indices as
    /// [`SosCertificate::poly_terms`], so `Σₖ dₖ·(Σⱼ cₖⱼ·xⱼ)² = p` holds over ℚ
    /// (the reconstructor re-asserts this over the kernel before trusting it).
    ///
    /// Returns `None` (decline) on a malformed dimension, a **nonzero affine row**
    /// `L[n][k] ≠ 0` (see [`SosCertificate::rational_affine_squares`], which
    /// accepts it), a negative `D[k]` (never produced by a PSD factor, but
    /// rejected defensively), or a square whose form is identically zero.
    #[must_use]
    #[allow(clippy::type_complexity)]
    pub(crate) fn rational_squares(&self) -> Option<Vec<(Rational, Vec<(usize, Rational)>)>> {
        self.rational_squares_impl(false)
    }

    /// The **affine-general** rational sum-of-squares decomposition
    /// `p = Σₖ dₖ·ℓₖ²` with `ℓₖ = Σⱼ L[j][k]·xⱼ + L[n][k]` — i.e. the same
    /// decomposition [`SosCertificate::rational_squares`] returns, but WITHOUT
    /// requiring the affine row `L[n][k]` to be zero.
    ///
    /// This is the whole content of the homogeneous restriction: the Gram matrix
    /// is `(n+1)×(n+1)` over the homogenized vector `v = [x₀ … x_{n−1}; 1]`, so
    /// `p(x) = vᵀ M v` and `M = L D Lᵀ` gives
    /// `p = Σₖ dₖ·(Σᵢ L[i][k]·vᵢ)²` where the LAST coordinate `vₙ` is the
    /// constant `1`. Nothing about that identity needs `L[n][k] = 0`; the
    /// homogeneous slice existed only because the reconstructor's linear-form
    /// builder had no way to emit a constant.
    ///
    /// So the affine entry is returned under the **out-of-range index `n_vars`**,
    /// which the reconstructor maps to the ring's `one` rather than to a variable
    /// (`int_affine_lin_to_rexpr`). Every other index `j < n_vars` is a variable,
    /// exactly as in [`SosCertificate::poly_terms`]. Coefficients are ascending by
    /// index with zeros dropped, so the affine entry — when nonzero — is last.
    ///
    /// `rational_squares` is the `L[n][k] = 0` special case of this, and returns
    /// the identical vector on every certificate it accepts.
    ///
    /// Returns `None` (decline) on a malformed dimension, a negative `D[k]` (never
    /// produced by a PSD factor, but rejected defensively), or a square whose form
    /// is identically zero.
    #[must_use]
    #[allow(clippy::type_complexity)]
    pub(crate) fn rational_affine_squares(
        &self,
    ) -> Option<Vec<(Rational, Vec<(usize, Rational)>)>> {
        self.rational_squares_impl(true)
    }

    /// Shared body of [`SosCertificate::rational_squares`] (`allow_affine = false`)
    /// and [`SosCertificate::rational_affine_squares`] (`allow_affine = true`).
    #[allow(clippy::type_complexity)]
    fn rational_squares_impl(
        &self,
        allow_affine: bool,
    ) -> Option<Vec<(Rational, Vec<(usize, Rational)>)>> {
        let dim = self.n_vars + 1;
        if self.d.len() != dim || self.l.len() != dim {
            return None;
        }
        if self.l.iter().any(|row| row.len() != dim) {
            return None;
        }
        let n = self.n_vars;
        let zero = Rational::zero();
        let mut squares: Vec<(Rational, Vec<(usize, Rational)>)> = Vec::new();
        for (k, &dk) in self.d.iter().enumerate() {
            if dk.is_zero() {
                continue; // a zero-weight column contributes nothing
            }
            if dk.numerator() < 0 {
                return None; // negative weight — never PSD, reject defensively
            }
            // The affine entry of column k must be zero (homogeneous slice) unless
            // the caller asked for the affine-general decomposition.
            if !allow_affine && !self.l[n][k].is_zero() {
                return None;
            }
            let mut coeffs: Vec<(usize, Rational)> = Vec::new();
            // `n` itself is the homogenizing coordinate (the constant `1`); it is
            // included only in the affine-general mode, and only when nonzero.
            let last = if allow_affine { n + 1 } else { n };
            for j in 0..last {
                let c = self.l[j][k];
                if c == zero {
                    continue;
                }
                coeffs.push((j, c));
            }
            if coeffs.is_empty() {
                return None; // a zero form would not refute p < 0 by itself
            }
            squares.push((dk, coeffs));
        }
        if squares.is_empty() {
            return None; // no nonzero square ⇒ nothing to refute
        }
        Some(squares)
    }
}

/// Rebuild the symmetric `(n_vars+1)×(n_vars+1)` rational Gram matrix `M` from
/// monomials over canonical variable indices `0..n_vars`, so that
/// `p(x) = [x;1]ᵀ M [x;1]`. Mirrors [`quadratic_gram_matrix`]'s classification
/// over integer indices instead of [`SymbolId`]s. Returns `None` (reject) on any
/// monomial of total degree ≥ 3, an out-of-range index, or any `Rational`
/// overflow while halving an odd cross/linear coefficient.
fn gram_from_indexed_terms(
    terms: &[(Vec<(usize, u32)>, Rational)],
    n_vars: usize,
) -> Option<Vec<Vec<Rational>>> {
    let n = n_vars;
    let dim = n + 1;
    let mut gram = vec![vec![Rational::zero(); dim]; dim];
    let half = Rational::checked_new(1, 2)?;

    for (key, coeff) in terms {
        match key.as_slice() {
            // Constant term → M[n][n].
            [] => {
                gram[n][n] = gram[n][n].checked_add(*coeff)?;
            }
            // Linear term `c·xᵢ` → split ½c onto M[i][n] and M[n][i].
            [(idx, 1)] => {
                let idx = *idx;
                if idx >= n {
                    return None;
                }
                let half_c = coeff.checked_mul(half)?;
                gram[idx][n] = gram[idx][n].checked_add(half_c)?;
                gram[n][idx] = gram[n][idx].checked_add(half_c)?;
            }
            // Square term `c·xᵢ²` → M[i][i].
            [(idx, 2)] => {
                let idx = *idx;
                if idx >= n {
                    return None;
                }
                gram[idx][idx] = gram[idx][idx].checked_add(*coeff)?;
            }
            // Cross term `c·xᵢxⱼ` (i ≠ j) → split ½c onto M[i][j] and M[j][i].
            [(row, 1), (col, 1)] => {
                let (row, col) = (*row, *col);
                if row >= n || col >= n {
                    return None;
                }
                let half_c = coeff.checked_mul(half)?;
                gram[row][col] = gram[row][col].checked_add(half_c)?;
                gram[col][row] = gram[col][row].checked_add(half_c)?;
            }
            // Any monomial of total degree ≥ 3 (or an unexpected shape) ⇒ reject.
            _ => return None,
        }
    }
    Some(gram)
}

/// If the STRICT inequality atom `p ⋈ 0` (`⋈ ∈ {<, >}`) is refuted globally by a
/// degree-2 PSD certificate, return a self-contained [`SosCertificate`]; else
/// `None` (decline). `p < 0` is certified by `M ⪰ 0` (⇒ `p ≥ 0 ∀x`); `p > 0` by
/// `−M ⪰ 0` (⇒ `p ≤ 0 ∀x`). Declines for any non-strict comparison, any
/// polynomial of total degree ≥ 3, or any overflow.
///
/// The verdict is unchanged from the old boolean predicate: a certificate is
/// returned **iff** the matrix (or its negation) is exact-PSD and that PSD claim
/// independently reconstructs — so `.is_some()` is the decision the decider uses.
fn sos_certificate_for_strict_atom(cmp: Cmp, poly: &MultiPoly) -> Option<SosCertificate> {
    // Only strict `<` / `>` admit a PSD refutation (see module note).
    let strict_lt = match cmp {
        Cmp::Lt => true,  // p < 0 refuted by p ≥ 0 everywhere (M PSD)
        Cmp::Gt => false, // p > 0 refuted by p ≤ 0 everywhere (−M PSD)
        Cmp::Eq | Cmp::Ne | Cmp::Le | Cmp::Ge => return None,
    };
    // Build M (degree ≥ 3 / overflow ⇒ decline).
    let matrix = quadratic_gram_matrix(poly)?;
    // The matrix the LDLᵀ certificate is over: M for `< 0`, −M for `> 0`.
    let target = if strict_lt {
        matrix
    } else {
        negate_matrix(&matrix)?
    };
    // Run the exact LDLᵀ; only a PSD factorization that independently reconstructs
    // the target certifies the atom.
    let Ldlt::Psd { l, d } = try_ldlt(&target) else {
        return None;
    };
    if ldlt_reconstructs(&target, &l, &d) != Some(true) {
        return None;
    }
    // Remap `poly`'s monomials from `SymbolId`s to the canonical `0..n` variable
    // indices used by `quadratic_gram_matrix` (the deterministic `vars()` order),
    // so the certificate is self-contained (no `SymbolId`s leak into it).
    let vars: Vec<SymbolId> = poly.vars().into_iter().collect();
    let n_vars = vars.len();
    let mut index: BTreeMap<SymbolId, usize> = BTreeMap::new();
    for (i, &v) in vars.iter().enumerate() {
        index.insert(v, i);
    }
    let mut terms: Vec<(Vec<(usize, u32)>, Rational)> = Vec::with_capacity(poly.terms.len());
    for (key, &coeff) in &poly.terms {
        let mut factors: Vec<(usize, u32)> = Vec::with_capacity(key.len());
        for &(sym, exp) in key {
            factors.push((*index.get(&sym)?, exp));
        }
        terms.push((factors, coeff));
    }
    Some(SosCertificate {
        terms,
        n_vars,
        strict_lt,
        l,
        d,
    })
}

/// Collect a conjunction's atoms (mirroring the multivariate decomposition path)
/// and return the [`SosCertificate`] of the **first** STRICT inequality atom a
/// degree-2 PSD certificate refutes, or `None` to decline. The verdict matches
/// [`sos_refute_multivariate`]: a returned certificate proves the conjunction
/// `Unsat`. Self-contained (no `SymbolId`s leak into the certificate).
pub(crate) fn sos_refute_with_certificate(
    arena: &TermArena,
    assertions: &[TermId],
) -> Option<SosCertificate> {
    let mut atoms: Vec<MultiAtom> = Vec::new();
    for &a in assertions {
        collect_multi_conjuncts(arena, a, &mut atoms)?;
    }
    if atoms.is_empty() {
        return None;
    }
    for atom in &atoms {
        if let Some(cert) = sos_certificate_for_strict_atom(atom.cmp, &atom.poly) {
            return Some(cert);
        }
    }
    None
}

/// Build the symmetric (n+1)×(n+1) rational Gram matrix `M` of a total-degree-≤2
/// polynomial `p`, so that `p(x) = [x;1]ᵀ M [x;1]`. Returns `None` (decline) if
/// any monomial has total degree ≥ 3, or on any `i128`/`Rational` overflow while
/// halving an odd cross / linear coefficient.
///
/// The variables are ordered by their (deterministic) `SymbolId` sort order; the
/// last index `n` is the affine ("1") coordinate. Every entry is exact.
fn quadratic_gram_matrix(poly: &MultiPoly) -> Option<Vec<Vec<Rational>>> {
    // Stable, deterministic variable ordering.
    let vars: Vec<SymbolId> = poly.vars().into_iter().collect();
    let n = vars.len();
    // Index of each variable in the matrix; the affine row/column is index `n`.
    let mut index: BTreeMap<SymbolId, usize> = BTreeMap::new();
    for (i, &v) in vars.iter().enumerate() {
        index.insert(v, i);
    }
    let dim = n + 1;
    let mut gram = vec![vec![Rational::zero(); dim]; dim];
    let half = Rational::checked_new(1, 2)?;

    for (key, &coeff) in &poly.terms {
        // Classify the monomial by its (variable, exponent) structure. Anything of
        // total degree ≥ 3 declines.
        match key.as_slice() {
            // Constant term → M[n][n].
            [] => {
                gram[n][n] = gram[n][n].checked_add(coeff)?;
            }
            // Linear term `c·xᵢ` → split ½c onto M[i][n] and M[n][i].
            [(var, 1)] => {
                let idx = *index.get(var)?;
                let half_c = coeff.checked_mul(half)?;
                gram[idx][n] = gram[idx][n].checked_add(half_c)?;
                gram[n][idx] = gram[n][idx].checked_add(half_c)?;
            }
            // Square term `c·xᵢ²` → M[i][i].
            [(var, 2)] => {
                let idx = *index.get(var)?;
                gram[idx][idx] = gram[idx][idx].checked_add(coeff)?;
            }
            // Cross term `c·xᵢxⱼ` (i ≠ j) → split ½c onto M[i][j] and M[j][i].
            [(left, 1), (right, 1)] => {
                let row = *index.get(left)?;
                let col = *index.get(right)?;
                let half_c = coeff.checked_mul(half)?;
                gram[row][col] = gram[row][col].checked_add(half_c)?;
                gram[col][row] = gram[col][row].checked_add(half_c)?;
            }
            // Any monomial of total degree ≥ 3 (or an unexpected shape) ⇒ decline:
            // this is a degree-2-only certificate.
            _ => return None,
        }
    }
    Some(gram)
}

/// Negate every entry of a rational matrix, declining (`None`) on overflow.
fn negate_matrix(matrix: &[Vec<Rational>]) -> Option<Vec<Vec<Rational>>> {
    let mut out = Vec::with_capacity(matrix.len());
    for row in matrix {
        let mut neg_row = Vec::with_capacity(row.len());
        for &entry in row {
            neg_row.push(entry.checked_neg()?);
        }
        out.push(neg_row);
    }
    Some(out)
}

/// The outcome of attempting an exact symmetric `LDLᵀ` factorization of a
/// rational matrix: a positive-semidefinite witness, a definite refutation, or a
/// graceful overflow decline.
enum Ldlt {
    /// `M = L·D·Lᵀ` with `L` unit lower-triangular and `D ≥ 0` (componentwise):
    /// an explicit certificate that the associated quadratic form is a sum of
    /// squares `p(x) = Σₖ D[k]·ℓₖ(x)²` (`ℓₖ` = the k-th coordinate of `Lᵀ[x;1]`),
    /// hence globally nonnegative.
    Psd {
        l: Vec<Vec<Rational>>,
        d: Vec<Rational>,
    },
    /// The matrix is provably NOT positive semidefinite.
    NotPsd,
    /// An `i128` overflow prevented an exact factorization ⇒ the caller declines.
    Overflow,
}

/// Exact symmetric `LDLᵀ` factorization of a SYMMETRIC rational matrix, recording
/// the `L`/`D` factors so the PSD claim carries an explicit, checkable
/// sum-of-squares certificate. Standard symmetric (Gaussian) elimination, exact
/// over ℚ; process pivots `k = 0..dim` on the running reduced matrix `a`:
///   • `a[k][k] > 0`: a positive pivot `D[k]`; record the multipliers
///     `L[i][k] = a[i][k]/a[k][k]` and apply the symmetric rank-1 update
///     `a[i][j] -= L[i][k]·a[k][j]`.
///   • `a[k][k] == 0`: PSD demands the entire remaining k-th row/column be zero (a
///     zero pivot with a nonzero off-diagonal ⇒ the form takes negative values ⇒
///     NOT PSD); when zero, `D[k] = 0`, `L[i][k] = 0`, nothing to eliminate.
///   • `a[k][k] < 0`: an immediate negative direction ⇒ NOT PSD.
#[allow(
    clippy::needless_range_loop,
    reason = "the symmetric rank-1 update reads a[i][j], a[i][k], a[k][j] by index together"
)]
fn try_ldlt(matrix: &[Vec<Rational>]) -> Ldlt {
    let dim = matrix.len();
    if matrix.iter().any(|r| r.len() != dim) {
        return Ldlt::NotPsd; // a non-square matrix is not something we certify
    }
    let mut a: Vec<Vec<Rational>> = matrix.to_vec();
    let mut l = vec![vec![Rational::zero(); dim]; dim];
    let mut d = vec![Rational::zero(); dim];
    for k in 0..dim {
        l[k][k] = Rational::integer(1); // unit lower triangular
    }

    for k in 0..dim {
        let pivot = a[k][k];
        d[k] = pivot;
        match Sign::of_rational(pivot) {
            Sign::Neg => return Ldlt::NotPsd,
            Sign::Zero => {
                for j in (k + 1)..dim {
                    if !a[k][j].is_zero() || !a[j][k].is_zero() {
                        return Ldlt::NotPsd;
                    }
                }
                // L[i][k] stays 0 (no elimination for a zero pivot).
            }
            Sign::Pos => {
                for i in (k + 1)..dim {
                    let Some(factor) = a[i][k].checked_div(pivot) else {
                        return Ldlt::Overflow;
                    };
                    l[i][k] = factor;
                    if factor.is_zero() {
                        continue;
                    }
                    for j in (k + 1)..dim {
                        let Some(term) = factor.checked_mul(a[k][j]) else {
                            return Ldlt::Overflow;
                        };
                        let Some(updated) = a[i][j].checked_sub(term) else {
                            return Ldlt::Overflow;
                        };
                        a[i][j] = updated;
                    }
                }
            }
        }
    }
    Ldlt::Psd { l, d }
}

/// Independently re-validate an `LDLᵀ` certificate: reconstruct `L·D·Lᵀ` and
/// confirm it equals `matrix` exactly, with every `D[k] ≥ 0`. This is the
/// self-checking step — the elimination is sound by construction, but an explicit
/// reconstruction catches any factorization bug before a `p ≥ 0` claim (hence an
/// `unsat`) is trusted. `None` on overflow during the reconstruction (⇒ decline).
#[allow(
    clippy::needless_range_loop,
    reason = "the triple sum L[i][k]·D[k]·L[j][k] indexes three arrays in lockstep"
)]
fn ldlt_reconstructs(
    matrix: &[Vec<Rational>],
    l: &[Vec<Rational>],
    d: &[Rational],
) -> Option<bool> {
    let dim = matrix.len();
    // D ≥ 0 is the sum-of-squares nonnegativity condition.
    if d.iter().any(|&dk| Sign::of_rational(dk) == Sign::Neg) {
        return Some(false);
    }
    for i in 0..dim {
        for j in 0..dim {
            let mut acc = Rational::zero();
            for k in 0..dim {
                let lik_dk = l[i][k].checked_mul(d[k])?;
                let term = lik_dk.checked_mul(l[j][k])?;
                acc = acc.checked_add(term)?;
            }
            if acc != matrix[i][j] {
                return Some(false); // factorization does not reconstruct ⇒ reject
            }
        }
    }
    Some(true)
}

/// Self-checked exact PSD test for a SYMMETRIC rational matrix. Returns
/// `Some(true)` only when an explicit `LDLᵀ` sum-of-squares certificate exists AND
/// independently reconstructs the matrix; `Some(false)` when provably not PSD (or
/// a certificate fails its own reconstruction — a conservative reject); `None` on
/// an `i128` overflow (⇒ the caller declines). Sound for global nonnegativity of
/// the associated quadratic form.
///
/// The certificate producer ([`sos_certificate_for_strict_atom`]) inlines the same
/// `try_ldlt` + `ldlt_reconstructs` so it can *retain* the `L`/`D` factors; this
/// boolean wrapper is exercised by the PSD unit tests.
#[cfg(test)]
fn is_psd_exact(matrix: &[Vec<Rational>]) -> Option<bool> {
    match try_ldlt(matrix) {
        Ldlt::Overflow => None,
        Ldlt::NotPsd => Some(false),
        Ldlt::Psd { l, d } => ldlt_reconstructs(matrix, &l, &d),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn integer_algebraic_fallback_declines_after_deadline() {
        let script = axeyum_smtlib::parse_script(
            "(declare-const x Int) (assert (= x 1)) (assert (not (= x 1))) (check-sat)",
        )
        .unwrap();
        assert!(integer_algebraic_refutation_within(
            &script.arena,
            &script.assertions,
            None
        ));
        assert!(!integer_algebraic_refutation_within(
            &script.arena,
            &script.assertions,
            Some(Instant::now())
        ));
    }

    fn ipoly(coeffs: &[i128]) -> Vec<i128> {
        coeffs.to_vec()
    }

    /// A deep integer operand spine must not blow the stack.
    ///
    /// `integer_algebraic_refutation` runs on every `Unknown` the
    /// auto-dispatcher produces, so `collect_int_multi`'s walk depth is the
    /// assertion's term depth — which an SMT-LIB source controls directly with a
    /// left-associated `(+ (+ (+ n 1) 1) 1)` spine. A natively recursive walk
    /// aborts the process with a stack overflow instead of letting the solver
    /// report a first-class `unknown`, so a regression aborts the test binary
    /// rather than failing quietly.
    #[test]
    fn collect_int_multi_survives_a_deep_sum_spine() {
        const DEPTH: usize = 100_000;
        let mut arena = TermArena::new();
        let n = arena.declare("deep_n", Sort::Int).expect("declare n");
        let mut acc = arena.var(n);
        let one = arena.int_const(1);
        for _ in 0..DEPTH {
            acc = arena.int_add(acc, one).expect("int add");
        }

        let poly = collect_int_multi(&arena, acc).expect("a sum spine is a polynomial");
        // `n + 1 + 1 + …` is the linear polynomial `n + DEPTH`.
        assert_eq!(
            poly.terms.get(&Vec::new()),
            Some(&Rational::integer(i128::try_from(DEPTH).unwrap())),
            "constant term is the number of `+ 1` steps"
        );
        assert_eq!(poly.terms.len(), 2, "one monomial for `n`, one constant");
    }

    /// The same for the `and`-spine flattener, which sits directly above it.
    #[test]
    fn collect_int_multi_conjuncts_survives_a_deep_and_spine() {
        const DEPTH: usize = 100_000;
        let mut arena = TermArena::new();
        let n = arena.declare("deep_and_n", Sort::Int).expect("declare n");
        let nv = arena.var(n);
        let zero = arena.int_const(0);
        let leaf = arena.int_le(nv, zero).expect("n <= 0");
        let mut acc = leaf;
        for _ in 0..DEPTH {
            acc = arena.and(acc, leaf).expect("and");
        }

        let mut atoms = Vec::new();
        collect_int_multi_conjuncts(&arena, acc, &mut atoms).expect("every leaf is polynomial");
        assert_eq!(atoms.len(), DEPTH + 1);
    }

    #[test]
    fn grid_misses_two_close_roots_sturm_finds_them() {
        // p(x) = (10000x − 1)(10000x − 2) = 1e8 x² − 30000 x + 2. Its two roots
        // 1/10000 and 2/10000 fall inside ONE 2^14 grid cell — the grid scan sees
        // equal endpoint signs and reports it root-free, UNDER-counting (0 roots).
        // Sturm's exact count finds BOTH. This is the soundness-relevant gap: a
        // missed root could turn a real `sat` into a spurious `unsat` downstream.
        let poly = ipoly(&[2, -30000, 100_000_000]);
        let grid = isolate_roots_grid(&poly).unwrap();
        let sturm = isolate_roots_sturm(&poly).unwrap();
        assert_eq!(grid.len(), 0, "the coarse grid MISSES both close roots");
        assert_eq!(sturm.len(), 2, "Sturm's exact count finds both roots");
        // The dispatcher uses Sturm first ⇒ the complete set.
        assert_eq!(isolate_roots(&poly).unwrap().len(), 2);
    }

    #[test]
    fn sturm_distinct_count_nonsquarefree() {
        // (x² − 2)² has a double root at ±√2 ⇒ 2 DISTINCT roots. The squarefree
        // part (x² − 2) recovers them; the grid alone would see no sign change at
        // an even-multiplicity root and find NONE.
        let p = poly_mul_i(&[-2, 0, 1], &[-2, 0, 1]);
        let sturm = isolate_roots_sturm(&p).unwrap();
        assert_eq!(sturm.len(), 2, "(x²−2)² has 2 distinct real roots");
        for r in &sturm {
            // Each is a genuine root of the ORIGINAL (multiple-root) poly.
            match r {
                Root::Algebraic(a) => assert_eq!(a.sign_at(&p), Some(Sign::Zero)),
                Root::Rational(q) => assert!(eval_rat(&p, *q).unwrap().is_zero()),
            }
        }
    }

    fn poly_mul_i(a: &[i128], b: &[i128]) -> Vec<i128> {
        let mut out = vec![0i128; a.len() + b.len() - 1];
        for (i, &x) in a.iter().enumerate() {
            for (j, &y) in b.iter().enumerate() {
                out[i + j] += x * y;
            }
        }
        out
    }

    #[test]
    fn sturm_count_known_shapes() {
        // (chain count over the full Cauchy interval) must equal the known number
        // of distinct real roots.
        let known: &[(&[i128], usize)] = &[
            (&[-2, 0, 1], 2),    // x² − 2  → ±√2
            (&[1, 0, 1], 0),     // x² + 1  → none
            (&[0, -1, 0, 1], 3), // x³ − x  → −1, 0, 1
        ];
        for (poly, want) in known {
            let got = isolate_roots_sturm(poly).unwrap().len();
            assert_eq!(got, *want, "distinct-root count for {poly:?}");
        }
    }

    #[test]
    fn isolate_sqrt2() {
        // x² − 2: roots ±√2 (both irrational).
        let roots = isolate_roots(&ipoly(&[-2, 0, 1])).unwrap();
        assert_eq!(roots.len(), 2);
        for r in &roots {
            assert!(matches!(r, Root::Algebraic(_)));
        }
    }

    #[test]
    fn isolate_rational_roots() {
        // x² − 4: roots ±2 (both rational).
        let roots = isolate_roots(&ipoly(&[-4, 0, 1])).unwrap();
        assert_eq!(roots.len(), 2);
        for r in &roots {
            assert!(matches!(r, Root::Rational(_)));
        }
    }

    #[test]
    fn no_real_root() {
        // x² + 1: no real root.
        let roots = isolate_roots(&ipoly(&[1, 0, 1])).unwrap();
        assert!(roots.is_empty());
    }

    #[test]
    fn eq_sqrt2_is_algebraic_sat() {
        match decide_eq(&ipoly(&[-2, 0, 1])).unwrap() {
            Verdict::SatAlgebraic(a) => assert_eq!(a.sign_at(&[-2, 0, 1]), Some(Sign::Zero)),
            _ => panic!("expected algebraic sat"),
        }
    }

    #[test]
    fn lt_zero_unsat_for_square_plus() {
        // x² < 0: no negative value ⇒ Unsat. (poly = x², roots {0}.)
        match decide(&ipoly(&[0, 0, 1]), Cmp::Lt).unwrap() {
            Verdict::Unsat => {}
            _ => panic!("expected unsat"),
        }
    }

    #[test]
    fn gt_two_has_rational_witness() {
        // x² − 2 > 0: e.g. x = 2 (sign +). Witness must be rational.
        match decide(&ipoly(&[-2, 0, 1]), Cmp::Gt).unwrap() {
            Verdict::SatRational(q) => {
                assert!(eval_rat(&[-2, 0, 1], q).unwrap().numerator() > 0);
            }
            _ => panic!("expected rational sat"),
        }
    }

    #[test]
    fn le_zero_sat_at_origin() {
        // x² ≤ 0 ⇒ x = 0 (the root). Witness is the rational root 0.
        match decide(&ipoly(&[0, 0, 1]), Cmp::Le).unwrap() {
            Verdict::SatRational(q) => assert!(q.is_zero()),
            _ => panic!("expected rational sat at 0"),
        }
    }

    // --- degree ≥ 3 regression: isolation must not decline on bisection overflow.

    #[test]
    fn isolate_cubic_one_real_root() {
        // x³ − 2: a single irrational real root (∛2). Before the fix, the
        // bisection `?`-declined on midpoint overflow and this returned `None`.
        let roots = isolate_roots(&ipoly(&[-2, 0, 0, 1])).unwrap();
        assert_eq!(roots.len(), 1, "x³ − 2 has exactly one real root");
        match &roots[0] {
            Root::Algebraic(a) => {
                assert_eq!(a.sign_at(&[-2, 0, 0, 1]), Some(Sign::Zero), "∛2 is a root");
            }
            Root::Rational(q) => panic!("∛2 is irrational, got rational {q}"),
        }
    }

    #[test]
    fn isolate_quartic_four_real_roots() {
        // x⁴ − 5x² + 6: roots ±√2, ±√3 (all irrational).
        let p = ipoly(&[6, 0, -5, 0, 1]);
        let roots = isolate_roots(&p).unwrap();
        assert_eq!(roots.len(), 4, "biquadratic has four real roots");
        for r in &roots {
            match r {
                Root::Algebraic(a) => assert_eq!(a.sign_at(&p), Some(Sign::Zero)),
                Root::Rational(q) => panic!("expected irrational roots, got {q}"),
            }
        }
    }

    /// Property: every isolated *algebraic* root α of a higher-degree polynomial
    /// `p` satisfies `sign_at(p, α) = Zero` exactly (the soundness contract that
    /// gates every algebraic `Sat`). Covers several degree-≥3 shapes.
    #[test]
    fn property_isolated_algebraic_roots_are_exact_zeros() {
        let polys: &[&[i128]] = &[
            &[-2, 0, 0, 1],       // x³ − 2
            &[-3, 0, 0, 1],       // x³ − 3
            &[6, 0, -5, 0, 1],    // x⁴ − 5x² + 6
            &[-5, 0, 1, 0, 1],    // x⁴ + x² − 5
            &[-7, 0, 0, 0, 1],    // x⁴ − 7
            &[-2, 0, 0, 0, 0, 1], // x⁵ − 2
        ];
        for p in polys {
            let roots = isolate_roots(p).unwrap_or_default();
            assert!(!roots.is_empty(), "p {p:?} should have a real root");
            for r in &roots {
                if let Root::Algebraic(a) = r {
                    assert_eq!(
                        a.sign_at(p),
                        Some(Sign::Zero),
                        "isolated algebraic root of {p:?} must be an exact zero"
                    );
                }
            }
        }
    }

    // --- exact PSD / LDLᵀ unit tests ----------------------------------------

    fn rmat(rows: &[&[(i128, i128)]]) -> Vec<Vec<Rational>> {
        rows.iter()
            .map(|r| {
                r.iter()
                    .map(|&(n, d)| Rational::checked_new(n, d).unwrap())
                    .collect()
            })
            .collect()
    }

    #[test]
    fn psd_identity_is_psd() {
        let m = rmat(&[&[(1, 1), (0, 1)], &[(0, 1), (1, 1)]]);
        assert_eq!(is_psd_exact(&m), Some(true));
    }

    #[test]
    fn psd_rank_one_square_is_psd() {
        // (x − y)² ⇒ M = [[1,−1],[−1,1]], PSD (eigenvalues 0 and 2).
        let m = rmat(&[&[(1, 1), (-1, 1)], &[(-1, 1), (1, 1)]]);
        assert_eq!(is_psd_exact(&m), Some(true));
    }

    #[test]
    fn psd_negative_diagonal_is_not_psd() {
        let m = rmat(&[&[(-1, 1), (0, 1)], &[(0, 1), (1, 1)]]);
        assert_eq!(is_psd_exact(&m), Some(false));
    }

    #[test]
    fn psd_indefinite_is_not_psd() {
        // diag(1, −1): indefinite.
        let m = rmat(&[&[(1, 1), (0, 1)], &[(0, 1), (-1, 1)]]);
        assert_eq!(is_psd_exact(&m), Some(false));
    }

    #[test]
    fn psd_zero_pivot_with_offdiagonal_is_not_psd() {
        // [[0,1],[1,0]] = the form 2xy, indefinite ⇒ NOT PSD.
        let m = rmat(&[&[(0, 1), (1, 1)], &[(1, 1), (0, 1)]]);
        assert_eq!(is_psd_exact(&m), Some(false));
    }

    #[test]
    fn psd_zero_pivot_clean_is_psd() {
        // [[0,0],[0,1]] = the form y², PSD.
        let m = rmat(&[&[(0, 1), (0, 1)], &[(0, 1), (1, 1)]]);
        assert_eq!(is_psd_exact(&m), Some(true));
    }

    #[test]
    fn psd_three_var_am_gm_form_is_psd() {
        // a²+b²+c²−ab−bc−ca = ½[(a−b)²+(b−c)²+(c−a)²] ⇒ PSD Gram matrix
        // M = [[1,−½,−½],[−½,1,−½],[−½,−½,1]] (eigenvalues 0, 3/2, 3/2).
        let m = rmat(&[
            &[(1, 1), (-1, 2), (-1, 2)],
            &[(-1, 2), (1, 1), (-1, 2)],
            &[(-1, 2), (-1, 2), (1, 1)],
        ]);
        assert_eq!(is_psd_exact(&m), Some(true));
    }

    #[test]
    fn ldlt_certificate_reconstructs_the_am_gm_form() {
        // The 3-var AM–GM Gram matrix factors as L·D·Lᵀ, and that explicit
        // certificate must independently reconstruct M (the self-check that backs
        // every SOS `unsat`). D ≥ 0 throughout (the sum-of-squares condition).
        let m = rmat(&[
            &[(1, 1), (-1, 2), (-1, 2)],
            &[(-1, 2), (1, 1), (-1, 2)],
            &[(-1, 2), (-1, 2), (1, 1)],
        ]);
        let Ldlt::Psd { l, d } = try_ldlt(&m) else {
            panic!("AM–GM Gram matrix must factor as LDLᵀ");
        };
        assert!(
            d.iter().all(|&dk| Sign::of_rational(dk) != Sign::Neg),
            "every D[k] must be ≥ 0 (sum-of-squares)"
        );
        assert_eq!(
            ldlt_reconstructs(&m, &l, &d),
            Some(true),
            "L·D·Lᵀ must reconstruct M exactly"
        );
    }

    #[test]
    fn ldlt_rejects_a_tampered_certificate() {
        // A self-check must REJECT factors that do not reconstruct the matrix:
        // identity M, but a D scaled wrong ⇒ L·D·Lᵀ ≠ M ⇒ Some(false).
        let m = rmat(&[&[(1, 1), (0, 1)], &[(0, 1), (1, 1)]]);
        let ident = rmat(&[&[(1, 1), (0, 1)], &[(0, 1), (1, 1)]]);
        let bad_d = vec![Rational::integer(1), Rational::integer(2)]; // wrong
        assert_eq!(
            ldlt_reconstructs(&m, &ident, &bad_d),
            Some(false),
            "a certificate that does not reconstruct M must be rejected"
        );
    }

    #[test]
    fn sos_certificate_verify_rejects_tampered_factors() {
        // x² − 2xy + y² = (x − y)² < 0 is UNSAT (M ⪰ 0). Build a genuine,
        // self-contained certificate over canonical indices {0,1}, then tamper its
        // `d` so the carried factors no longer reconstruct the Gram matrix ⇒
        // `verify()` must return `false` (the self-check rejects bad factors), and
        // the untouched one must accept.
        let terms: Vec<(Vec<(usize, u32)>, Rational)> = vec![
            (vec![(0, 2)], Rational::integer(1)),          // x²
            (vec![(1, 2)], Rational::integer(1)),          // y²
            (vec![(0, 1), (1, 1)], Rational::integer(-2)), // −2xy
        ];
        let gram = gram_from_indexed_terms(&terms, 2).expect("Gram matrix builds");
        let Ldlt::Psd { l, d } = try_ldlt(&gram) else {
            panic!("(x − y)² Gram matrix must be PSD");
        };
        let cert = SosCertificate {
            terms,
            n_vars: 2,
            strict_lt: true,
            l,
            d,
        };
        assert!(cert.verify(), "an untampered certificate must verify");

        // Scale every D[k] by 2: L·D'·Lᵀ ≠ M ⇒ reconstruction fails ⇒ reject.
        let mut tampered = cert.clone();
        for dk in &mut tampered.d {
            *dk = dk.checked_mul(Rational::integer(2)).unwrap();
        }
        assert!(
            !tampered.verify(),
            "a tampered certificate (wrong D) must be rejected by verify()"
        );
    }

    #[test]
    fn cube_no_real_root_is_impossible_but_even_powers_are() {
        // x⁴ + 1: x⁴ ≥ 0 ⇒ no real root ⇒ Unsat for `= 0`.
        match decide_eq(&ipoly(&[1, 0, 0, 0, 1])).unwrap() {
            Verdict::Unsat => {}
            _ => panic!("x⁴ + 1 = 0 has no real root"),
        }
    }

    // === coprime-split / exact-division helpers (CAD-gate widening) ===============

    /// Three distinct fresh Real symbols `(x, y, z)` for the multivariate helpers.
    fn three_syms() -> (SymbolId, SymbolId, SymbolId) {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Real).unwrap();
        let y = arena.declare("y", Sort::Real).unwrap();
        let z = arena.declare("z", Sort::Real).unwrap();
        (x, y, z)
    }

    #[test]
    fn grlex_is_admissible_ranks_higher_degree_first() {
        let (x, y, _) = three_syms();
        // x·y (key over both) vs y (key over y alone): grlex ⇒ xy > y (deg 2 > 1).
        let xy: MonoKey = vec![(x, 1), (y, 1)];
        let just_y: MonoKey = vec![(y, 1)];
        assert_eq!(mono_key_cmp_grlex(&xy, &just_y), Ordering::Greater);
        // The raw Vec lex order gets this WRONG (it would rank xy < y); the explicit
        // per-variable comparison is why the division terminates.
        assert!(
            xy < just_y,
            "the raw Vec lex order is non-admissible (xy < y)"
        );
        // Same total degree, differing first variable: x² > xy under grlex.
        let x2: MonoKey = vec![(x, 2)];
        assert_eq!(mono_key_cmp_grlex(&x2, &xy), Ordering::Greater);
    }

    #[test]
    fn exact_divide_recovers_monotone_product_cofactor() {
        let (x, y, z) = three_syms();
        // xz − yz = z·(x − y): dividing by (x − y) yields exactly z.
        let xz_minus_yz = MultiPoly::var(x)
            .mul(&MultiPoly::var(z))
            .unwrap()
            .sub(&MultiPoly::var(y).mul(&MultiPoly::var(z)).unwrap())
            .unwrap();
        let x_minus_y = MultiPoly::var(x).sub(&MultiPoly::var(y)).unwrap();
        let quot = multipoly_exact_divide(&xz_minus_yz, &x_minus_y).unwrap();
        assert_eq!(quot.terms, MultiPoly::var(z).terms, "cofactor must be z");
        // Multiplying back reproduces the dividend exactly (a genuine factorization).
        assert_eq!(quot.mul(&x_minus_y).unwrap().terms, xz_minus_yz.terms);
    }

    #[test]
    fn exact_divide_rejects_non_factor() {
        let (x, y, z) = three_syms();
        // x + y does NOT divide x·z − y·z ⇒ no exact quotient.
        let xz_minus_yz = MultiPoly::var(x)
            .mul(&MultiPoly::var(z))
            .unwrap()
            .sub(&MultiPoly::var(y).mul(&MultiPoly::var(z)).unwrap())
            .unwrap();
        let x_plus_y = MultiPoly::var(x).add(&MultiPoly::var(y)).unwrap();
        assert!(multipoly_exact_divide(&xz_minus_yz, &x_plus_y).is_none());
    }

    #[test]
    fn exact_divide_handles_constant_scalar_multiple() {
        let (x, y, _) = three_syms();
        // 2·(x − y) ÷ (x − y) = 2 (a constant quotient).
        let x_minus_y = MultiPoly::var(x).sub(&MultiPoly::var(y)).unwrap();
        let doubled = x_minus_y
            .mul(&MultiPoly::constant(Rational::integer(2)))
            .unwrap();
        let quot = multipoly_exact_divide(&doubled, &x_minus_y).unwrap();
        assert_eq!(quot.as_constant(), Some(Rational::integer(2)));
    }

    #[test]
    fn coprime_split_breaks_shared_factor() {
        let (x, y, z) = three_syms();
        // {z, x−y, z·(x−y)} has a shared factor (x−y) between the 2nd and 3rd polys,
        // so their pairwise resultant vanishes. The split replaces the product by its
        // cofactor z ⇒ {z, x−y} (dedup), which is pairwise coprime.
        let z_poly = MultiPoly::var(z);
        let x_minus_y = MultiPoly::var(x).sub(&MultiPoly::var(y)).unwrap();
        let product = z_poly.mul(&x_minus_y).unwrap();
        let split = coprime_split(&[z_poly.clone(), x_minus_y.clone(), product]);
        assert_eq!(split.len(), 2, "product collapses to a duplicate of z");
        assert!(split.iter().any(|p| p.terms == z_poly.terms));
        assert!(split.iter().any(|p| p.terms == x_minus_y.terms));
    }

    #[test]
    fn coprime_split_drops_constants_and_is_idempotent() {
        let (x, y, _) = three_syms();
        let x_minus_y = MultiPoly::var(x).sub(&MultiPoly::var(y)).unwrap();
        let with_const = vec![x_minus_y.clone(), MultiPoly::constant(Rational::integer(7))];
        let once = coprime_split(&with_const);
        assert_eq!(once.len(), 1, "the constant is dropped");
        let twice = coprime_split(&once);
        assert_eq!(
            twice.len(),
            once.len(),
            "split is idempotent on a coprime set"
        );
    }

    #[test]
    fn two_var_projection_roots_are_exact_and_ordered() {
        let (x_symbol, y_symbol, _) = three_syms();
        // p = y² - x and q = y - 1, eliminating y. The discriminant of p
        // contributes x=0 and Res_y(p,q) contributes x=1.
        let parabola = MultiPoly::var(y_symbol)
            .mul(&MultiPoly::var(y_symbol))
            .unwrap()
            .sub(&MultiPoly::var(x_symbol))
            .unwrap();
        let horizontal = MultiPoly::var(y_symbol)
            .sub(&MultiPoly::constant(Rational::integer(1)))
            .unwrap();
        let roots = two_var_critical_roots(&[&parabola, &horizontal], y_symbol, x_symbol)
            .expect("projection decides");
        assert_eq!(roots.len(), 2);
        assert!(matches!(roots[0], Root::Rational(value) if value == Rational::zero()));
        assert!(matches!(roots[1], Root::Rational(value) if value == Rational::integer(1)));
    }

    #[test]
    fn strict_two_var_entry_poll_precedes_projection() {
        let (x, y, _) = three_syms();
        let _guard = IsolateDeadlineGuard::set(Some(Instant::now()));
        // Empty synthetic inputs isolate the caller's entry policy: without the
        // explicit poll this would reach the empty residual cell and report Sat.
        assert!(strict_cad_along(&[], &[], y, x).is_none());
    }

    // -----------------------------------------------------------------------
    // ADR-2110: the decline attribution and the `AXEYUM_NRA_CAD` lever
    // -----------------------------------------------------------------------

    /// **The soundness-negative fixture for the `wide` arm.**
    ///
    /// The arm raises the cell cap, which lets the decomposition visit MORE
    /// cells before it gives up. The danger a raised search bound always
    /// carries is that the extra search reaches a "no cell satisfied it"
    /// conclusion it has not earned. This drives a query that IS satisfiable
    /// (`x·y·z ≥ 0` has the witness the test above pins) through the
    /// decomposition with each arm's cap in force and requires that neither
    /// returns `Unsat`.
    ///
    /// It is not a round-trip of the arm selector: it calls the decision with
    /// the cap the arm defines, so deleting the `Sat`-before-`Unsat` ordering
    /// or the exhaustiveness argument in `decide_nonstrict_cad_nvar` is what
    /// it is watching, not `cad_policy`'s `match`.
    #[test]
    fn a_raised_cell_cap_never_turns_a_satisfiable_system_unsat() {
        let (x_symbol, y_symbol, z_symbol) = three_syms();
        let xyz = MultiPoly::var(x_symbol)
            .mul(&MultiPoly::var(y_symbol))
            .unwrap()
            .mul(&MultiPoly::var(z_symbol))
            .unwrap();
        let atom = MultiAtom {
            cmp: Cmp::Ge,
            poly: xyz,
        };
        let vars: BTreeSet<SymbolId> = [x_symbol, y_symbol, z_symbol].into_iter().collect();
        for policy in [CadPolicy::DEFAULT, CadPolicy::WIDE] {
            let budget = CellBudget {
                remaining: core::cell::Cell::new(policy.cell_cap),
            };
            let mut found = false;
            let polys = xyz_polys(&atom);
            let origin = SamplePoint::new();
            let mut visit = |pt: &SamplePoint| -> Option<Visit> {
                let mut value_pt: BTreeMap<SymbolId, Value> = BTreeMap::new();
                for (&v, &q) in pt {
                    value_pt.insert(v, Value::Real(q));
                }
                let sign = multipoly_sign_at(&atom.poly, &value_pt)?;
                if sign_satisfies(atom.cmp, sign) {
                    found = true;
                    return Some(Visit::Stop);
                }
                Some(Visit::Continue)
            };
            let stopped = visit_all_cells(&polys, &vars, &origin, &budget, &mut visit);
            assert_eq!(
                stopped,
                Some(true),
                "arm {} must find a satisfying cell for x*y*z >= 0, not conclude \
                 the arrangement has none",
                policy.arm
            );
            assert!(found, "arm {} bound no witness", policy.arm);
        }
    }

    /// The polynomial set a one-atom component decomposes over.
    fn xyz_polys(atom: &MultiAtom) -> Vec<MultiPoly> {
        coprime_split(std::slice::from_ref(&atom.poly))
    }

    /// The two arms differ in the cell cap and in NOTHING else.
    ///
    /// A lever whose arms differ in more than the one quantity it names is not
    /// an A/B; it is two builds with one switch. `CadPolicy` has two fields and
    /// this asserts on both, so adding a third without deciding what the arms
    /// do with it does not compile past here silently.
    #[test]
    fn the_wide_arm_only_raises_the_cap() {
        assert_eq!(CadPolicy::DEFAULT.cell_cap, MAX_CAD_CELLS);
        assert_eq!(CadPolicy::WIDE.cell_cap, MAX_CAD_CELLS * 16);
        assert_ne!(CadPolicy::DEFAULT.arm, CadPolicy::WIDE.arm);
        // The shipped arm is the pre-ADR-2110 engine, so an A/B run with the
        // env var unset is a control and not a second treatment.
        assert_eq!(CadPolicy::DEFAULT.arm, "default");
    }

    /// The `single-cell` arm differs from `default` in EXACTLY the route, and
    /// the arm string it answers to is the one the A/B sets.
    ///
    /// Two failure modes this catches, both of which produce a clean-looking
    /// null rather than an error:
    ///
    /// * the two arms carrying the same `single_cell` value — an A/B whose arms
    ///   are identical measures nothing and reports 0 movement, which reads
    ///   exactly like a real null (ADR-2110 records the same hazard for `wide`);
    /// * `cad_policy` not recognising the string the runner exports, so
    ///   `AXEYUM_NRA_CAD=single-cell` silently falls through to `default` and the
    ///   treatment arm never runs.
    ///
    /// The cap must be EQUAL across these two arms: that is what makes an A/B
    /// between them isolate the route rather than the budget.
    #[test]
    #[allow(
        clippy::too_many_lines,
        reason = "one table read with every invariant that makes an A/B on it \
                  meaningful; splitting it would separate an arm's field from \
                  the reason that field has to differ"
    )]
    fn the_single_cell_arm_differs_in_exactly_the_route() {
        // Read from [`CadPolicy::ALL`], the authority, and looked up BY NAME.
        //
        // Both of those are corrections. This test used to carry its own
        // five-entry literal list, so ADR-2134's arm was invisible to it; and it
        // indexed that list positionally, so inserting an arm anywhere but the
        // end would have silently re-pointed every assertion at a different arm
        // while still passing.
        let arms: Vec<CadPolicy> = CadPolicy::ALL.to_vec();
        let by_name = |want: &str| -> CadPolicy {
            *arms
                .iter()
                .find(|p| p.arm == want)
                .unwrap_or_else(|| panic!("no arm named {want}"))
        };

        let routed: Vec<&str> = arms
            .iter()
            .filter(|p| p.single_cell)
            .map(|p| p.arm)
            .collect();
        assert_eq!(
            routed,
            vec![
                "single-cell",
                "single-cell-sat",
                "clause-loop",
                "algebraic-witness"
            ],
            "exactly the single-cell arms turn the route on"
        );

        // ADR-2126's arm turns the clause loop on and NOTHING else does, so an
        // A/B against the shipped default prices the loop alone.
        let looping: Vec<&str> = arms
            .iter()
            .filter(|p| p.clause_loop)
            .map(|p| p.arm)
            .collect();
        assert_eq!(
            looping,
            vec!["clause-loop"],
            "exactly one arm turns the clause loop on"
        );

        // ADR-2134's arm turns the algebraic acceptance on and NOTHING else
        // does, so an A/B against the shipped default prices it alone.
        let algebraic: Vec<&str> = arms
            .iter()
            .filter(|p| p.algebraic_witness)
            .map(|p| p.arm)
            .collect();
        assert_eq!(
            algebraic,
            vec!["algebraic-witness"],
            "exactly one arm accepts an algebraic final coordinate"
        );

        // The `unsat`-withholding arms are the ONLY ones that withhold. An arm
        // that ran the route and silently kept its `unsat` would make the
        // sat-only A/B measure the full route instead.
        //
        // ADR-2131 removed `clause-loop` from this list: its `unsat` is emitted,
        // certificate-gated, and keeping it withheld would have left the arm one
        // field away from the SHIPPED DEFAULT in two directions at once.
        let withholding: Vec<&str> = arms
            .iter()
            .filter(|p| !p.emit_unsat)
            .map(|p| p.arm)
            .collect();
        assert_eq!(
            withholding,
            vec!["single-cell-sat"],
            "exactly the sat-only arm withholds `unsat`"
        );

        let default = by_name("default");
        let single = by_name("single-cell");
        let sat_only = by_name("single-cell-sat");
        let witness = by_name("algebraic-witness");

        // `clause-loop` differs from the SHIPPED DEFAULT in EXACTLY
        // `clause_loop`, and this is the assertion that keeps its A/B honest.
        //
        // ADR-2131 rebased it. It used to compare against `single-cell-sat`,
        // which WAS the default when ADR-2126 wrote it -- but ADR-2126 also
        // moved the default to `single-cell`, and from that moment an A/B of
        // default-against-`clause-loop` differed in `emit_unsat` as well. The
        // treatment arm would have had the single-cell route's `unsat` half
        // switched OFF, and every verdict that half contributes would have read
        // as a loss caused by the loop: a confounded A/B that prints a clean
        // number. So the comparison is against the arm the runner's control arm
        // actually selects, and it is read out of `CAD_DEFAULT` rather than
        // named, so repointing the default without rebasing the arm fails here.
        let shipped = *arms
            .iter()
            .find(|p| p.arm == CAD_DEFAULT.arm)
            .expect("the shipped default must be one of the arms");
        let looped = by_name("clause-loop");
        assert_eq!(shipped.cell_cap, looped.cell_cap);
        assert_eq!(shipped.single_cell, looped.single_cell);
        assert_eq!(
            shipped.emit_unsat, looped.emit_unsat,
            "the clause-loop A/B must isolate the LOOP, not the `unsat` half"
        );
        assert_ne!(shipped.clause_loop, looped.clause_loop);

        // ADR-2134's arm differs from the SHIPPED DEFAULT in exactly
        // `algebraic_witness`, and the A/B is run against that default. Same two
        // vacuity modes, and the first of them was a MEASURED hole: flipping
        // this arm's `algebraic_witness` to `false` -- which turns the treatment
        // silently into the control and makes the whole A/B report a flawless
        // null -- killed no test in this module until these four lines existed.
        // `every_arm_name_is_a_value_the_parser_accepts` cannot catch it: it
        // compares the PARSED arm against the SAME constant, so both sides move
        // together and it passes. A derived expectation cannot pin the value it
        // derives from.
        assert_eq!(witness.cell_cap, single.cell_cap);
        assert_eq!(witness.single_cell, single.single_cell);
        assert_eq!(witness.emit_unsat, single.emit_unsat);
        assert_eq!(witness.clause_loop, single.clause_loop);
        assert_ne!(witness.algebraic_witness, single.algebraic_witness);
        assert!(
            witness.algebraic_witness,
            "the `algebraic-witness` arm must have the acceptance ON, or the \
             treatment is the control"
        );
        assert!(
            !single.algebraic_witness,
            "the shipped default must have the acceptance OFF, or the lever \
             is not OFF at all"
        );
        // Read through the arm list at RUNTIME rather than asserted on the
        // constant: a const assertion is a compile-time claim about a literal
        // (clippy rejects it), and it would not fail if the default were
        // repointed at some other arm.
        let shipped_accepts: Vec<&str> = arms
            .iter()
            .filter(|p| p.arm == CAD_DEFAULT.arm)
            .filter(|p| p.algebraic_witness)
            .map(|p| p.arm)
            .collect();
        assert!(
            shipped_accepts.is_empty(),
            "ADR-2134 ships OFF: the default ({}) must not accept an algebraic \
             coordinate until an A/B says so",
            CAD_DEFAULT.arm
        );

        assert_eq!(
            single.cell_cap, default.cell_cap,
            "the single-cell A/B must isolate the ROUTE, not the cell budget"
        );
        assert_eq!(
            sat_only.cell_cap, default.cell_cap,
            "the sat-only A/B must isolate the ROUTE, not the cell budget"
        );
        // The two single-cell arms differ in EXACTLY `emit_unsat`, so an A/B
        // between them prices the `unsat` half on its own.
        assert_eq!(single.single_cell, sat_only.single_cell);
        assert_ne!(single.emit_unsat, sat_only.emit_unsat);

        let mut names: Vec<&str> = arms.iter().map(|p| p.arm).collect();
        let total = names.len();
        names.sort_unstable();
        names.dedup();
        assert_eq!(names.len(), total, "two arms share a name: {names:?}");
        assert_eq!(
            default.arm, "default",
            "the pre-ADR-2121 arm keeps its name, so an A/B can still ask for it"
        );
        // The shipped default must RUN the single-cell route and must be an arm
        // that exists in the table. Read through the arm list rather than
        // asserted on the constant: a const assertion is a compile-time claim
        // about a literal, which clippy rejects and which would not fail if the
        // default were repointed somewhere unintended.
        //
        // ADR-2121's version of this assertion required the default NOT to emit
        // `unsat`, because the checker gating it was sampling. ADR-2126 made that
        // checker exact and moved the default onto the full arm, so the
        // invariant that replaces it is the one that is still true and still
        // load-bearing: whatever arm ships, it is in the table and it routes.
        // Weakening "does not emit `unsat`" to nothing would have left the
        // default unguarded, which is why something takes its place.
        let shipped: Vec<&str> = arms
            .iter()
            .filter(|p| p.arm == CAD_DEFAULT.arm)
            .filter(|p| p.single_cell)
            .map(|p| p.arm)
            .collect();
        assert_eq!(
            shipped,
            vec![CAD_DEFAULT.arm],
            "the shipped default ({}) must be a table arm that runs the route",
            CAD_DEFAULT.arm
        );
        // And the cell cap is STILL the shipped one, so moving the default is a
        // route change and not a budget change.
        assert_eq!(
            CAD_DEFAULT.cell_cap, default.cell_cap,
            "moving the default must not move the cell budget with it"
        );
    }

    /// The string `AXEYUM_NRA_CAD` accepts for each arm is the string the A/B
    /// runner exports.
    ///
    /// Derived from the arms, not from a literal: a renamed arm that the parser
    /// no longer recognises fails here instead of silently running `default`
    /// under a treatment label.
    #[test]
    fn every_arm_name_is_a_value_the_parser_accepts() {
        // Derived from [`CadPolicy::ALL`], not from a literal list. The literal
        // version of this test omitted `CLAUSE_LOOP` for the whole of ADR-2126's
        // life: a test named "every arm" that carries its own copy of the arms
        // measures the maintainer's memory instead of the code.
        assert!(
            CadPolicy::ALL.len() >= 6,
            "the arm authority lost entries: {}",
            CadPolicy::ALL.len()
        );
        for policy in CadPolicy::ALL {
            let parsed = parse_cad_arm(policy.arm);
            assert_eq!(
                parsed.arm, policy.arm,
                "`AXEYUM_NRA_CAD={}` does not select the arm of that name",
                policy.arm
            );
            // EVERY field, so an arm that parses to the right name but the wrong
            // behaviour still fails here.
            assert_eq!(parsed.single_cell, policy.single_cell, "{}", policy.arm);
            assert_eq!(parsed.emit_unsat, policy.emit_unsat, "{}", policy.arm);
            assert_eq!(parsed.cell_cap, policy.cell_cap, "{}", policy.arm);
            assert_eq!(parsed.clause_loop, policy.clause_loop, "{}", policy.arm);
            assert_eq!(
                parsed.algebraic_witness, policy.algebraic_witness,
                "{}",
                policy.arm
            );
        }
        // Arm names are distinct, or two arms would be one.
        let mut names: Vec<&str> = CadPolicy::ALL.iter().map(|p| p.arm).collect();
        names.sort_unstable();
        let before = names.len();
        names.dedup();
        assert_eq!(before, names.len(), "two arms share a name: {names:?}");

        // An unrecognised value is the shipped arm, never a treatment.
        assert_eq!(parse_cad_arm("nonsense").arm, CAD_DEFAULT.arm);
        assert_eq!(parse_cad_arm("").arm, CAD_DEFAULT.arm);
    }

    /// Every decline cause has a distinct wire name.
    ///
    /// Derived from [`CadDecline::ALL`], which is exhaustive by construction --
    /// a new cause does not compile until it is named in `name()` AND listed
    /// there. A literal list here would measure the maintainer's memory
    /// instead, which is how a taxonomy silently grows a duplicate and two
    /// causes start counting as one.
    #[test]
    fn every_cad_decline_cause_has_its_own_name() {
        let mut names: Vec<&str> = CadDecline::ALL.iter().map(|c| c.name()).collect();
        let total = names.len();
        names.sort_unstable();
        names.dedup();
        assert_eq!(
            names.len(),
            total,
            "two CadDecline causes share a wire name: {names:?}"
        );
        assert!(total >= 12, "the taxonomy lost causes: only {total} left");
    }

    /// Every resultant decline has its own wire name (ADR-2126).
    ///
    /// The three exist because they have DIFFERENT fixes: only `SylvesterDim`
    /// is what a fraction-free determinant would remove. A shared name would
    /// re-merge exactly the bundle this ADR split.
    #[test]
    fn every_resultant_decline_has_its_own_name() {
        let all = [
            ResultantDecline::SylvesterDim,
            ResultantDecline::Degenerate,
            ResultantDecline::Arithmetic,
        ];
        let mut names: Vec<&str> = all.iter().map(|d| d.name()).collect();
        let total = names.len();
        names.sort_unstable();
        names.dedup();
        assert_eq!(
            names.len(),
            total,
            "two ResultantDecline causes share a name"
        );
    }

    /// The dimension cap is reported AS the dimension cap, and a pair inside it
    /// is not reported as a decline at all.
    ///
    /// Both halves matter. ADR-2121's `CadDecline::Projection` could not tell
    /// this apart from an overflow, so its count was an upper bound on what a
    /// better determinant would buy. The positive control is the other half: a
    /// classifier that returned `SylvesterDim` for everything would pass a
    /// negative-only test (ADR-2126).
    #[test]
    fn the_sylvester_dimension_cap_is_reported_as_itself() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Real).expect("declare x");
        let y = arena.declare("y", Sort::Real).expect("declare y");

        // `p = x^d + y`, `q = x^d - y`: Sylvester dimension in `x` is `2d`.
        let power = |d: u32| {
            let mut p = MultiPoly::zero();
            p.add_term(vec![(x, d)], Rational::integer(1)).expect("x^d");
            p
        };
        let with_y = |mut p: MultiPoly, sign: i128| {
            p.add_term(vec![(y, 1)], Rational::integer(sign))
                .expect("y term");
            p
        };

        // dim = 2*2 = 4 <= MAX_MULTI_SYLVESTER_DIM: a real resultant comes back.
        let inside = multi_resultant_classified(&with_y(power(2), 1), &with_y(power(2), -1), x);
        assert!(
            matches!(
                inside,
                Ok(ResultantOutcome::Poly(_) | ResultantOutcome::NonzeroConstant)
            ),
            "a pair inside the cap must not decline"
        );

        // dim = 2*4 = 8 > MAX_MULTI_SYLVESTER_DIM.
        let outside = multi_resultant_classified(&with_y(power(4), 1), &with_y(power(4), -1), x);
        assert_eq!(
            outside.err(),
            Some(ResultantDecline::SylvesterDim),
            "the dimension cap must be reported as the dimension cap, not as arithmetic"
        );

        // And `multi_resultant` still collapses it, so no existing caller moved.
        assert!(
            multi_resultant(&with_y(power(4), 1), &with_y(power(4), -1), x).is_none(),
            "the Option wrapper must keep its old contract"
        );
    }

    /// `note` is the identity on `Some`, and a `Some` records nothing.
    ///
    /// This is the whole soundness argument for sprinkling `note` across a
    /// decision procedure, so it is asserted rather than
    /// asserted-in-a-comment. Kept SEPARATE from the first-wins test below so
    /// the two guards inside the attribution have separate killers: one test
    /// covering both passes when either is deleted only if the other happens
    /// to fail first, which leaves the second guard unmeasured.
    #[test]
    fn note_is_the_identity_on_some() {
        reset_cad_decline();
        assert_eq!(note(CadDecline::Projection, Some(7u32)), Some(7));
        assert_eq!(
            cad_decline(),
            CadDecline::NotAttempted,
            "a `Some` must record nothing"
        );
        assert_eq!(note(CadDecline::Projection, None::<u32>), None);
        assert_eq!(cad_decline(), CadDecline::Projection);
        reset_cad_decline();
        assert_eq!(cad_decline(), CadDecline::NotAttempted);
    }

    /// The INNERMOST cause is the one kept.
    ///
    /// The recursion unwinds through several `?` sites on its way out and the
    /// outermost of them is the least informative. Without first-wins every
    /// attributed decline degrades to the outermost site and the taxonomy
    /// reports one cause for all of them.
    #[test]
    fn the_innermost_cad_decline_cause_wins() {
        reset_cad_decline();
        assert_eq!(note(CadDecline::Projection, None::<u32>), None);
        assert_eq!(note(CadDecline::CellBudget, None::<u32>), None);
        assert_eq!(
            cad_decline(),
            CadDecline::Projection,
            "a later, outer decline must not overwrite the inner cause"
        );
        reset_cad_decline();
    }

    #[test]
    fn nonstrict_nvar_rational_sections_keep_exact_witness() {
        let (x_symbol, y_symbol, z_symbol) = three_syms();
        let xyz = MultiPoly::var(x_symbol)
            .mul(&MultiPoly::var(y_symbol))
            .unwrap()
            .mul(&MultiPoly::var(z_symbol))
            .unwrap();
        let atom = MultiAtom {
            cmp: Cmp::Ge,
            poly: xyz,
        };
        let vars: BTreeSet<SymbolId> = [x_symbol, y_symbol, z_symbol].into_iter().collect();
        let Some(TwoVarVerdict::Sat(bindings)) = decide_nonstrict_cad_nvar(&[&atom], &vars) else {
            panic!("x*y*z >= 0 must have a rational N-var CAD witness");
        };
        assert_eq!(
            bindings,
            vec![
                (x_symbol, Value::Real(Rational::integer(1))),
                (y_symbol, Value::Real(Rational::integer(-1))),
                (z_symbol, Value::Real(Rational::integer(-1))),
            ],
            "non-strict N-var CAD must preserve open-before-section ordering"
        );
    }

    #[test]
    fn nonstrict_nvar_zero_cell_is_required_for_sat() {
        let (x_symbol, y_symbol, z_symbol) = three_syms();
        let xyz = MultiPoly::var(x_symbol)
            .mul(&MultiPoly::var(y_symbol))
            .unwrap()
            .mul(&MultiPoly::var(z_symbol))
            .unwrap();
        let atom = MultiAtom {
            cmp: Cmp::Eq,
            poly: xyz,
        };
        let vars: BTreeSet<SymbolId> = [x_symbol, y_symbol, z_symbol].into_iter().collect();
        let Some(TwoVarVerdict::Sat(bindings)) = decide_nonstrict_cad_nvar(&[&atom], &vars) else {
            panic!("x*y*z = 0 needs a rational critical section witness");
        };
        assert_eq!(
            bindings,
            vec![
                (x_symbol, Value::Real(Rational::zero())),
                (y_symbol, Value::Real(Rational::integer(-1))),
                (z_symbol, Value::Real(Rational::integer(-1))),
            ]
        );
    }

    #[test]
    fn simple_mono_style_all_strict_three_var_decides_unsat() {
        // z > 0 ∧ x − y > 0 ∧ xz − yz < 0. Since xz − yz = z·(x − y) > 0, the system
        // is unsat — but the shared factor makes the raw projection resultant vanish.
        // With coprime-split the strict CAD decides it. (The `simple-mono` shape.)
        let (x, y, z) = three_syms();
        let z_pos = MultiAtom {
            cmp: Cmp::Gt,
            poly: MultiPoly::var(z),
        };
        let x_gt_y = MultiAtom {
            cmp: Cmp::Gt,
            poly: MultiPoly::var(x).sub(&MultiPoly::var(y)).unwrap(),
        };
        let xz_lt_yz = MultiAtom {
            cmp: Cmp::Lt,
            poly: MultiPoly::var(x)
                .mul(&MultiPoly::var(z))
                .unwrap()
                .sub(&MultiPoly::var(y).mul(&MultiPoly::var(z)).unwrap())
                .unwrap(),
        };
        let comp: Vec<&MultiAtom> = vec![&z_pos, &x_gt_y, &xz_lt_yz];
        let vars: BTreeSet<SymbolId> = [x, y, z].into_iter().collect();
        match decide_strict_cad_nvar(&comp, &vars) {
            Some(TwoVarVerdict::Unsat) => {}
            other => panic!(
                "expected Unsat, got {:?}",
                matches!(other, Some(TwoVarVerdict::Sat(_)))
            ),
        }
    }
}

// ============================================================================
// Shared corpus: the two real-algebra engines, cross-checked.
// ============================================================================

/// The workspace has **two** Sturm implementations, and until this module they
/// had no shared test and no awareness of each other:
///
/// * this file's [`isolate_roots`] — the one the NRA decision procedure actually
///   runs: exact Sturm first ([`isolate_roots_sturm`]) with a uniform-grid
///   fallback, the solver's degree/coefficient guards, and a bisect-to-
///   `RealAlgebraic` back end;
/// * [`axeyum_cas::sturm`] — `count_real_roots_in` / `isolate_real_roots` over
///   rational coefficients, with its own `sturm_chain` and `sign_variations`.
///
/// They share only the primitives in `axeyum_ir::poly` (`squarefree_part`,
/// `rat_rem`, …); the chain construction, the Cauchy bound, the subdivision
/// strategy and the caps are independent. That makes them a genuine differential
/// pair — and it is why the fix here is a shared corpus rather than a bridge.
/// `docs/refactor-2026-08/02-composition.md` W2 measured this file at 7,684
/// lines against `sturm.rs`'s 303 and concluded the solver's is materially
/// stronger, so routing the solver at the CAS version would be a **downgrade**.
/// What was actually missing was evidence that they agree.
///
/// The checks are deliberately not "both return the same intervals": the two
/// bisect differently, so equal intervals is the wrong invariant and would make
/// the gate brittle without making it stronger. Instead each engine's answer is
/// certified against the *other's* counter, which is the property that matters —
/// a missed root is what turns a real `sat` into a spurious `unsat`.
#[cfg(test)]
mod real_algebra_parity {
    use super::*;

    /// `(description, LSB-first integer coefficients, distinct real roots)`.
    ///
    /// The counts are stated independently of both engines (they are known by
    /// factorisation), so a shared bug that moved both answers together would
    /// still be caught here.
    const CORPUS: &[(&str, &[i128], usize)] = &[
        ("x² − 2 → ±√2", &[-2, 0, 1], 2),
        ("x² + 1 → none", &[1, 0, 1], 0),
        ("x² − 4 → ±2, both rational", &[-4, 0, 1], 2),
        ("x³ − x → −1, 0, 1", &[0, -1, 0, 1], 3),
        ("x³ − 2 → one real cube root", &[-2, 0, 0, 1], 1),
        (
            "(x−1)²(x+2) = x³ − 3x + 2 → 1 (double), −2",
            &[2, -3, 0, 1],
            2,
        ),
        ("(x−1)² → 1, multiplicity collapsed", &[1, -2, 1], 1),
        ("x⁴ − 5x² + 4 = (x²−1)(x²−4) → ±1, ±2", &[4, 0, -5, 0, 1], 4),
        (
            "x⁴ − 5x² + 6 = (x²−2)(x²−3) → ±√2, ±√3",
            &[6, 0, -5, 0, 1],
            4,
        ),
        ("x⁴ + 1 → none", &[1, 0, 0, 0, 1], 0),
        ("x⁵ − x → 0, ±1", &[0, -1, 0, 0, 0, 1], 3),
        // The separation case: two roots 1/10000 apart. A fixed grid reports this
        // polynomial root-FREE (see `grid_misses_two_close_roots_sturm_finds_them`),
        // so it is the one shape where an engine can silently under-count.
        (
            "(10000x−1)(10000x−2) → two roots 1e−4 apart",
            &[2, -30000, 100_000_000],
            2,
        ),
        // Non-squarefree with irrational roots: the squarefree reduction must fire
        // in both engines or the counts diverge.
        ("(x² − 2)² → ±√2, each doubled", &[4, 0, -4, 0, 1], 2),
        // Degree 0. Kept in the corpus precisely because the engines reach the
        // same answer by different routes — see `nonzero_constants_*` below.
        ("7 → constant, no roots", &[7], 0),
        ("−7 → constant, no roots", &[-7], 0),
    ];

    fn as_rational(poly: &[i128]) -> Vec<Rational> {
        poly.iter().copied().map(Rational::integer).collect()
    }

    fn cas_isolate(poly: &[i128], name: &str) -> Vec<(Rational, Rational)> {
        axeyum_cas::sturm::isolate_real_roots(&as_rational(poly))
            .unwrap_or_else(|| panic!("cas engine declined on {name}"))
    }

    /// Layer 1: the engine the solver actually runs, the CAS engine, and the
    /// independently-known factorisation all agree on the distinct-root count.
    #[test]
    fn both_engines_agree_with_the_known_root_counts() {
        for (name, poly, expected) in CORPUS {
            let solver =
                isolate_roots(poly).unwrap_or_else(|| panic!("solver engine declined on {name}"));
            let cas = cas_isolate(poly, name);
            assert_eq!(solver.len(), *expected, "solver count for {name}");
            assert_eq!(cas.len(), *expected, "cas count for {name}");
        }
    }

    /// Degree 0, where the two engines reach the same answer by different routes.
    ///
    /// Both had to be fixed to get here. The CAS declined on a nonzero constant
    /// (its `degree == 0` branch was unreachable behind `squarefree_part(…)?`,
    /// contradicting its own documented contract); the solver's *Sturm layer*
    /// still declines for the same underlying reason, and it is the grid fallback
    /// in [`isolate_roots`] that supplies the empty answer. This corpus is what
    /// found the CAS side, by asking both engines about `7`.
    ///
    /// Asserted rather than commented because it is what a future refactor is
    /// most likely to break silently: drop or reorder the grid fallback and
    /// constants start declining again, turning a decidable sign query into
    /// `unknown` with no test to notice.
    #[test]
    fn nonzero_constants_are_answered_by_the_fallback_not_by_sturm() {
        for poly in [&[7i128][..], &[-7i128][..]] {
            assert!(
                isolate_roots_sturm(poly).is_none(),
                "the solver's Sturm layer declines at degree 0: {poly:?}"
            );
            assert_eq!(
                isolate_roots_grid(poly).map(|r| r.len()),
                Some(0),
                "the grid fallback supplies the empty root set: {poly:?}"
            );
            assert_eq!(
                isolate_roots(poly).map(|r| r.len()),
                Some(0),
                "so the dispatcher answers: {poly:?}"
            );
            assert_eq!(
                axeyum_cas::sturm::isolate_real_roots(&as_rational(poly)).map(|r| r.len()),
                Some(0),
                "and the CAS answers directly: {poly:?}"
            );
        }
    }

    /// Layer 2: every root the *solver* located lies in exactly one interval the
    /// *CAS* isolated, and every CAS interval holds exactly one root by the
    /// *solver's* Sturm chain.
    ///
    /// This is the check a shared count cannot make. Two engines can agree that a
    /// polynomial has three real roots while disagreeing about where the third
    /// one is; only cross-containment rules that out.
    #[test]
    fn each_engines_roots_land_in_the_others_intervals() {
        for (name, poly, _) in CORPUS {
            let solver = isolate_roots(poly).expect("solver engine answers");
            let cas = cas_isolate(poly, name);

            for root in &solver {
                let at = root.locate();
                // The CAS intervals are half-open `(lo, hi]` and disjoint, so a
                // root must meet exactly one. For an algebraic root the test is
                // interval OVERLAP, not containment: the two bisections stop at
                // different widths, so neither interval need contain the other —
                // but a shared root forces them to meet, and disjointness of the
                // CAS intervals still makes "exactly one" the right count.
                let hits = cas
                    .iter()
                    .filter(|(lo, hi)| match root {
                        Root::Rational(q) => *lo < *q && *q <= *hi,
                        Root::Algebraic(a) => match a.interval() {
                            Some((alo, ahi)) => alo <= *hi && *lo <= ahi,
                            None => *lo < at && at <= *hi,
                        },
                    })
                    .count();
                assert_eq!(
                    hits, 1,
                    "solver root at ~{at:?} in {name} met {hits} cas intervals"
                );
            }

            // The other direction. Degree 0 has no squarefree part to build a
            // chain over, and no intervals to check either — the loop below is
            // simply empty there.
            let Some(squarefree) = squarefree_part(&as_rational(poly)) else {
                assert!(
                    cas.is_empty(),
                    "{name} has no squarefree part but has roots"
                );
                continue;
            };
            let chain = sturm_chain(&squarefree).expect("solver chain builds");
            for (lo, hi) in &cas {
                let count = count_roots_in(&chain, *lo, *hi)
                    .unwrap_or_else(|| panic!("solver chain declined on an interval of {name}"));
                assert_eq!(
                    count, 1,
                    "cas interval ({lo:?}, {hi:?}] of {name} by the solver's chain"
                );
            }
        }
    }

    /// Layer 3: the CAS's interval counter, over a bound containing every root of
    /// the corpus, agrees with the known counts.
    ///
    /// `count_real_roots_in` is a different entry point from `isolate_real_roots`
    /// — it never subdivides — so this exercises CAS code layer 1 does not.
    #[test]
    fn the_cas_counter_agrees_over_a_bound_containing_every_root() {
        for (name, poly, expected) in CORPUS {
            let rational = as_rational(poly);
            let bound = Rational::integer(1_000_000);
            let lower = bound.checked_neg().expect("bound negates");
            let Some(count) = axeyum_cas::sturm::count_real_roots_in(&rational, lower, bound)
            else {
                // Degree 0: no squarefree part to count over. `isolate_real_roots`
                // handles it explicitly and layer 1 checks that answer.
                assert_eq!(
                    *expected, 0,
                    "cas counter declined on {name}, which has roots"
                );
                continue;
            };
            assert_eq!(count, *expected, "cas interval count for {name}");
        }
    }
}

// ============================================================================
// FBBT: refute a nonlinear component against bounds derived from the LINEAR atoms
// ============================================================================
//
// The glue between [`crate::nra_fbbt`] (the propagation and its Farkas checker,
// which know nothing about terms or `MultiPoly`) and the deciders in this file.
// Three small conversions and one loop; the soundness argument, and the reason
// this route cannot report `sat`, are in that module's docs.

/// Split `atom` into the `≥ 0` / `> 0` facts it entails, or `None` when it is not
/// linear (or is a `≠`, which entails no half-space).
///
/// An `=` yields TWO facts (`p ≥ 0` and `−p ≥ 0`), which is what lets the
/// propagation use an equation in both directions.
fn atom_as_linear_facts(atom: &MultiAtom) -> Option<Vec<crate::nra_fbbt::LinearFact>> {
    // Reject any nonlinear monomial: this is the LINEAR half of the split.
    let mut coeffs: BTreeMap<SymbolId, Rational> = BTreeMap::new();
    let mut constant = Rational::zero();
    for (k, &c) in &atom.poly.terms {
        match k.as_slice() {
            [] => constant = c,
            [(v, 1)] => {
                coeffs.insert(*v, c);
            }
            _ => return None,
        }
    }
    let neg = |m: &BTreeMap<SymbolId, Rational>| -> Option<BTreeMap<SymbolId, Rational>> {
        let mut out = BTreeMap::new();
        for (&v, &c) in m {
            out.insert(v, c.checked_neg()?);
        }
        Some(out)
    };
    Some(match atom.cmp {
        // `p ⋈ 0` is already in `≥ 0` / `> 0` orientation.
        Cmp::Ge => vec![crate::nra_fbbt::LinearFact::new(coeffs, constant, false)],
        Cmp::Gt => vec![crate::nra_fbbt::LinearFact::new(coeffs, constant, true)],
        // `p ≤ 0` ⟺ `−p ≥ 0`. Real-valued, so NO integer `−1` tightening here —
        // that is `atom_as_ge`'s job on the integer route and would be unsound on ℝ.
        Cmp::Le => vec![crate::nra_fbbt::LinearFact::new(
            neg(&coeffs)?,
            constant.checked_neg()?,
            false,
        )],
        Cmp::Lt => vec![crate::nra_fbbt::LinearFact::new(
            neg(&coeffs)?,
            constant.checked_neg()?,
            true,
        )],
        // `p = 0` entails both halves.
        Cmp::Eq => vec![
            crate::nra_fbbt::LinearFact::new(coeffs.clone(), constant, false),
            crate::nra_fbbt::LinearFact::new(neg(&coeffs)?, constant.checked_neg()?, false),
        ],
        // `p ≠ 0` entails no half-space.
        Cmp::Ne => return None,
    })
}

/// Whether every monomial of `poly` has total degree ≤ 1.
fn multipoly_is_linear(poly: &MultiPoly) -> bool {
    poly.terms.keys().all(|k| mono_total_degree(k) <= 1)
}

/// A certified constant bound as an atom this file's deciders consume:
/// `x − value ⋈ 0`, with the comparison carrying the bound's side and strictness.
fn certified_bound_as_atom(claim: crate::nra_fbbt::BoundClaim) -> Option<MultiAtom> {
    let mut poly = MultiPoly::var(claim.var);
    poly.add_term(Vec::new(), claim.value.checked_neg()?)?;
    let cmp = match (claim.side, claim.strict) {
        (crate::nra_fbbt::BoundSide::Lower, true) => Cmp::Gt,
        (crate::nra_fbbt::BoundSide::Lower, false) => Cmp::Ge,
        (crate::nra_fbbt::BoundSide::Upper, true) => Cmp::Lt,
        (crate::nra_fbbt::BoundSide::Upper, false) => Cmp::Le,
    };
    Some(MultiAtom { cmp, poly })
}

/// Try to refute `assertions` by handing a NONLINEAR connected component, plus
/// constant bounds derived from the query's LINEAR atoms, to the cheap exact
/// deciders in this file.
///
/// # Why this can only be an `unsat`
///
/// Everything handed to [`decide_component`] is entailed by `assertions`:
///
/// - the component's own nonlinear atoms are a **subset** of the query;
/// - the in-scope linear atoms (those whose variables lie inside the component)
///   are also a subset;
/// - every derived bound carries a Farkas certificate that
///   `crate::nra_fbbt::verify` checked against facts the query entails.
///
/// So `Unsat` on that set refutes the query. A `Sat` on it says nothing — a model
/// of a subset need not satisfy the atoms that were dropped — and there is
/// nowhere for one to go: the return type is `crate::nra_fbbt::Refutation`, which
/// carries no model and converts to exactly one verdict.
fn refute_with_derived_bounds(
    arena: &TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
) -> Option<crate::nra_fbbt::Refutation> {
    let policy = crate::nra_fbbt::fbbt_policy();
    if !policy.enabled || deadline_reached(deadline) || isolate_deadline_reached() {
        return None;
    }
    crate::nra_fbbt::note_consulted();

    let mut atoms: Vec<MultiAtom> = Vec::new();
    for &a in assertions {
        collect_multi_conjuncts(arena, a, &mut atoms)?;
    }

    // Split by SHAPE, not by variable count: an atom is "linear" iff every
    // monomial has total degree ≤ 1. This is the split the loss census measured —
    // 37 of 75 files carry all their nonlinear content in ≤ 2 variables while
    // declaring more, and the extras occur only on the linear side.
    let (linear, nonlinear): (Vec<&MultiAtom>, Vec<&MultiAtom>) =
        atoms.iter().partition(|a| multipoly_is_linear(&a.poly));
    if nonlinear.len() > policy.max_nonlinear_atoms {
        // Silent decline: the query goes back to whatever the decomposition
        // returned, with nothing in the result saying a cap was the reason. So
        // the crossing is RECORDED -- otherwise "how many files did this cap cost
        // us?" is unanswerable by construction, which is the gap the config
        // registry exists to close.
        crate::config_registry::note_crossed(
            "crates/axeyum-solver/src/nra_fbbt.rs::FBBT_DEFAULT",
            u64::try_from(nonlinear.len()).unwrap_or(u64::MAX),
            u64::try_from(policy.max_nonlinear_atoms).unwrap_or(u64::MAX),
        );
        return None;
    }
    if nonlinear.is_empty() || linear.is_empty() {
        return None;
    }

    let mut facts: Vec<crate::nra_fbbt::LinearFact> = Vec::new();
    for atom in &linear {
        if facts.len() > policy.max_linear_facts {
            crate::config_registry::note_crossed(
                "crates/axeyum-solver/src/nra_fbbt.rs::FBBT_DEFAULT",
                u64::try_from(facts.len()).unwrap_or(u64::MAX),
                u64::try_from(policy.max_linear_facts).unwrap_or(u64::MAX),
            );
            return None;
        }
        if let Some(fs) = atom_as_linear_facts(atom) {
            facts.extend(fs);
        }
    }
    if facts.is_empty() {
        return None;
    }
    crate::nra_fbbt::note_split_ok();

    let derived = crate::nra_fbbt::derive_bounds(&facts, &policy);
    // The propagation and its checker must AGREE on every proposal: a rejection
    // means `propose` computed a value its OWN certificate does not support,
    // which is a bug in the search, not an ordinary decline. The bound is dropped
    // either way (sound), so this must be an assertion or the disagreement is
    // invisible. Debug-only: the gates run debug, and in release a bad proposal
    // still cannot reach a verdict.
    debug_assert_eq!(
        derived.rejected, 0,
        "FBBT propagation proposed a bound its own certificate does not support"
    );
    if derived.bounds.is_empty() {
        return None;
    }
    crate::nra_fbbt::note_bounds_derived();

    // Components over the NONLINEAR atoms ALONE. This is the whole point: the
    // existing `decompose_multivariate` unions over every atom, so one linear atom
    // mentioning a third variable pushes a 1-variable nonlinear system into the
    // ≥3-variable CAD.
    for comp in &connected_components(&nonlinear) {
        if deadline_reached(deadline) || isolate_deadline_reached() {
            return None;
        }
        let comp_vars: BTreeSet<SymbolId> = comp.iter().flat_map(|a| a.poly.vars()).collect();
        if comp_vars.len() > policy.max_component_vars {
            crate::config_registry::note_crossed(
                "crates/axeyum-solver/src/nra_fbbt.rs::FBBT_DEFAULT",
                u64::try_from(comp_vars.len()).unwrap_or(u64::MAX),
                u64::try_from(policy.max_component_vars).unwrap_or(u64::MAX),
            );
            continue;
        }
        if comp_vars.is_empty() {
            continue;
        }
        // The derived bounds on this component's variables. `owned` is declared
        // before `refs` so the atoms it holds outlive the references to them.
        let mut owned: Vec<MultiAtom> = Vec::new();
        for b in &derived.bounds {
            let claim = b.claim();
            if comp_vars.contains(&claim.var)
                && let Some(atom) = certified_bound_as_atom(claim)
            {
                owned.push(atom);
            }
        }
        if owned.is_empty() {
            // No bound reaches this component; handing it over unchanged would
            // just re-run the decider that already declined.
            continue;
        }
        let derived_count = owned.len();

        let mut refs: Vec<&MultiAtom> = comp.clone();
        // Free strengthening: linear atoms already INSIDE the component's
        // variables are part of the query, so adding them keeps the subset
        // property and can only make the system harder to satisfy.
        for atom in &linear {
            let vars = atom.poly.vars();
            // A CONSTANT atom has no variables, so it is vacuously "inside" the
            // component. `decompose_multivariate` folds those out before it forms
            // components at all (`fold_constant_atoms`), and the deciders below are
            // only ever exercised on variable-bearing atoms — so this excludes
            // them rather than hand a decider a shape nothing has explored.
            if !vars.is_empty() && vars.is_subset(&comp_vars) {
                refs.push(atom);
            }
        }
        refs.extend(owned.iter());

        crate::nra_fbbt::note_component_offered();
        if matches!(decide_component(&refs), Some(ComponentOutcome::Unsat)) {
            return Some(crate::nra_fbbt::Refutation::new(
                comp.len(),
                derived_count,
                comp_vars.len(),
            ));
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Bridge to the single-cell route's certificate representation (ADR-2121)
// ---------------------------------------------------------------------------

/// Collect a query as [`crate::nra_cell_cert::CertAtom`]s.
///
/// The bridge exists so [`crate::nra_single_cell`] works entirely in the
/// certificate's plain representation — a producer that cannot even *name* a
/// polynomial the certificate does not carry cannot emit one it did not check.
/// `None` on any non-conjunctive / non-polynomial shape, recorded as
/// [`CadDecline::NonConjunctive`].
pub(crate) fn collect_cert_atoms(
    arena: &TermArena,
    assertions: &[TermId],
) -> Option<Vec<crate::nra_cell_cert::CertAtom>> {
    use crate::nra_cell_cert::{CertAtom, CertCmp};
    let mut atoms: Vec<MultiAtom> = Vec::new();
    for &a in assertions {
        if collect_multi_conjuncts(arena, a, &mut atoms).is_none() {
            record_cad_decline(CadDecline::NonConjunctive);
            return None;
        }
    }
    let mut out = Vec::with_capacity(atoms.len());
    for atom in atoms {
        let cmp = match atom.cmp {
            Cmp::Eq => CertCmp::Eq,
            Cmp::Ne => CertCmp::Ne,
            Cmp::Lt => CertCmp::Lt,
            Cmp::Le => CertCmp::Le,
            Cmp::Gt => CertCmp::Gt,
            Cmp::Ge => CertCmp::Ge,
        };
        out.push(CertAtom::new(cmp, atom.poly.terms.into_iter().collect()));
    }
    Some(out)
}

/// ONE polynomial comparison as a certificate atom, or `None` if `term` is not
/// one.
///
/// The leaf case of the clause loop's Boolean abstraction
/// ([`crate::nra_clause_loop`]): `collect_cert_atoms` walks a CONJUNCTION and
/// refuses at the first non-`and` node, which is exactly the refusal ADR-2126
/// removes, so the loop needs the single-atom match on its own (ADR-2126).
///
/// Records NO decline: a non-atom leaf is an ordinary outcome for a caller that
/// is deciding which encoding a node needs, and the caller attributes.
pub(crate) fn cert_atom_of(
    arena: &TermArena,
    term: TermId,
) -> Option<crate::nra_cell_cert::CertAtom> {
    use crate::nra_cell_cert::{CertAtom, CertCmp};
    let (cmp, poly) = match_multi_constraint(arena, term)?;
    let cmp = match cmp {
        Cmp::Eq => CertCmp::Eq,
        Cmp::Ne => CertCmp::Ne,
        Cmp::Lt => CertCmp::Lt,
        Cmp::Le => CertCmp::Le,
        Cmp::Gt => CertCmp::Gt,
        Cmp::Ge => CertCmp::Ge,
    };
    Some(CertAtom::new(cmp, poly.terms.into_iter().collect()))
}

/// A [`MultiPoly`] from the certificate representation. Both are monomial maps,
/// so this only re-keys.
pub(crate) fn multipoly_from_cert(p: &crate::nra_cell_cert::CertPoly) -> Option<MultiPoly> {
    let mut out = MultiPoly::zero();
    for (mono, coeff) in p {
        out.add_term(mono.clone(), *coeff)?;
    }
    Some(out)
}

/// The certificate representation of a [`MultiPoly`].
pub(crate) fn multipoly_to_cert(p: &MultiPoly) -> crate::nra_cell_cert::CertPoly {
    crate::nra_cell_cert::canonicalize(p.terms.iter().map(|(k, c)| (k.clone(), *c)).collect())
}

/// The coefficients of `p` viewed as a univariate polynomial in `elim`, as
/// polynomials in the remaining variables (LSB-first by the exponent of `elim`).
///
/// Every one of them goes into the single-cell projection. That is deliberately
/// more than `McCallum`'s operator asks for (which takes only the leading
/// coefficient, plus a non-vanishing witness): with **all** coefficients
/// sign-invariant on a cell, non-nullification at one point of the cell implies
/// non-nullification on the whole cell, which is the hypothesis `McCallum`'s
/// delineability theorem needs and the hole the "nullification problem" opens.
/// z3 reaches for the same escape hatch when its own witness search fails
/// (`m_add_all_coeffs`, `references/z3/src/nlsat/nlsat_explain.cpp:50`, and
/// `handle_nullified_poly`, `references/z3/src/nlsat/levelwise.cpp:268`).
pub(crate) fn coeffs_in_elim(p: &MultiPoly, elim: SymbolId) -> Option<Vec<MultiPoly>> {
    multipoly_in_elim(p, elim)
}
