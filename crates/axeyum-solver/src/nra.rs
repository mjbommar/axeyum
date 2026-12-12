//! A first nonlinear-real-arithmetic (NRA) slice by **linear abstraction +
//! replay** — the same sound relaxation pattern used for the lazy bit-vector and
//! datatype paths.
//!
//! Each genuinely nonlinear product `x·y` (a `RealMul` whose operands are *both*
//! non-constant; `c·y` stays linear) is replaced by a fresh, unconstrained real
//! variable, and the residual — now pure linear real arithmetic — is sent to the
//! LRA solver. Because the fresh variable is unconstrained, the abstraction only
//! *enlarges* the model space, so:
//!
//! - `unsat` of the abstraction ⇒ `unsat` of the original (sound): if even the
//!   relaxation has no model, neither does the original. This already decides
//!   queries where the contradiction does not need the nonlinear fact — e.g.
//!   `x·y = 5 ∧ x·y = 6` (the *same* product maps to one variable).
//! - `sat` of the abstraction is a *candidate*: it is **replayed** against the
//!   original assertions with the ground evaluator (which computes the true
//!   products), and accepted only if it genuinely satisfies them; otherwise the
//!   refinement loop adds exact point lemmas (`r = x·y` at the candidate point)
//!   and retries, finally returning `unknown` if it does not converge. So
//!   `x·y = 6 ∧ x = 2 ∧ y = 3` is `sat`.
//!
//! Beyond the bare abstraction, the relaxation is strengthened with **sound
//! product lemmas** — the sign rules `(a≥0∧b≥0)→r≥0`, … and the zero rule
//! `r=0 ⟺ a=0 ∨ b=0` — plus `McCormick` envelopes over extracted variable
//! bounds and spatial branch-and-bound. These are enough to decide many
//! sign-based queries with no model at all, e.g. `x·x < 0` is **unsat** (`x² ≥ 0`
//! follows from the sign rules since the two factors are the same `x`), and
//! `x>0 ∧ x·y<0 → y<0`.
//!
//! Sound in both directions; incomplete. `unknown` is first-class, never wrong.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use axeyum_ir::{
    Assignment, IrError, Op, Rational, Sort, TermArena, TermId, TermNode, Value, eval,
};
use axeyum_rewrite::replace_subterms;

use crate::backend::{CheckResult, SolverConfig, SolverError, UnknownKind, UnknownReason};
use crate::dpll_t::{check_with_lra_dpll_within, check_with_nra_dpll_within};
use crate::model::Model;

// Native uses the std clock; wasm uses the `web_time` drop-in (ADR-0017).
use std::time::Duration;
#[cfg(not(target_arch = "wasm32"))]
use std::time::Instant;
#[cfg(target_arch = "wasm32")]
use web_time::Instant;

/// Wall-clock budget for the cheap sign/zero refutation attempted before the
/// cross-product admission cap declines. Sign-refutable instances converge in well
/// under this; the bound keeps a *capped* instance declining promptly even when the
/// caller set no global timeout (a tighter global deadline still wins).
const SIGN_REFUTE_BUDGET: Duration = Duration::from_millis(500);

/// An `unknown` result attributed to the wall-clock timeout (a resource limit,
/// not fundamental incompleteness).
fn timed_out() -> CheckResult {
    CheckResult::Unknown(UnknownReason {
        kind: UnknownKind::ResourceLimit,
        detail: "nonlinear abstraction: wall-clock timeout reached".to_owned(),
    })
}

/// Whether `deadline` (if set) has passed.
fn past_deadline(deadline: Option<Instant>) -> bool {
    crate::portfolio::stop_or_past_deadline(deadline)
}

/// The earlier of two optional deadlines (`None` means "no bound on that side").
fn earliest_deadline(a: Option<Instant>, b: Option<Instant>) -> Option<Instant> {
    match (a, b) {
        (Some(x), Some(y)) => Some(x.min(y)),
        (Some(x), None) => Some(x),
        (None, y) => y,
    }
}

/// Bound on the incremental-linearization refinement rounds before returning
/// `unknown` (the loop adds exact point lemmas for inconsistent leaf products).
const MAX_REFINE_ROUNDS: usize = 12;

/// Maximum spatial branch-and-bound depth before a subdomain is reported
/// `unknown` (each level halves one variable's interval).
const MAX_BNB_DEPTH: usize = 6;

/// The **legacy** admission bound on distinct-operand cross-products: the count at
/// or below which this engine behaves exactly as it did before ADR-1751.
///
/// It is no longer a gate — [`admission_fits_consumer`] is (see below) — but it is
/// still a real boundary, and keeping it named is what makes the non-regression
/// argument checkable rather than empirical. Everything at or below `2` takes the
/// identical code path it always did: the full lemma set, the `McCormick`
/// envelopes, the sum-of-squares coupling and the caller's whole deadline. No file
/// this engine decides today through the abstraction can change verdict, because
/// no such file is above this line.
///
/// # What the old bound of 2 actually protected — measured, not inherited
///
/// It was introduced by `9a8b09220` (2026-06-19) as an **OOM guard**: the commit
/// records that ≥3 cross-products drove the DPLL(T)/exact-rational relaxation to
/// exhaust memory *inside a single solve call*, with the bounded variant aborting
/// at a 64 GiB cap. Re-measured 2026-09-07 on the 62 `QF_NRA` parity files the
/// 2026-09-06 loss census attributes to this bound (one binary, arms differing
/// only in an env override, 24 s / 8 GiB, `taskset -c 0-7` on an idle s6):
///
/// - **Zero memory aborts.** Every one of the 124 runs exited 0. Peak RSS over the
///   whole population was 3,315 MiB with the bound on and 3,316 MiB with it lifted
///   — a 1 MiB difference against an 8 GiB cap.
/// - **It protects wall time, not memory.** Lifting it cost +502 s over 62 files
///   (583 s → 1,085 s) and bought 2 new `sat` results, both agreeing with cvc5.
/// - **On 25 of the 62 it protects nothing at all.** Those files cost no more than
///   0.2 s extra with the bound lifted — no additional search happened, because the
///   abstraction they produce is refused immediately by
///   [`crate::lra_theory::MAX_ONLINE_LRA_ATOMS`] one layer down, in the same time
///   and the same memory. The 2026-06 blowup mechanism (the
///   refinement loop chasing an escalating witness through the exact-rational
///   simplex) also has an independent guard now — [`too_large_to_refine`], and
///   overflow-safe `Rational` (`7a323853e`) — neither of which existed when the
///   count bound was written.
///
/// Full record: `docs/research/12-performance/nra-admission-bound-2026-09-07.md`.
const LEGACY_ADMISSION_CROSS_PRODUCTS: usize = 2;

/// The share of the caller's **remaining** deadline that the relaxation may spend
/// on a query admitted *above* [`LEGACY_ADMISSION_CROSS_PRODUCTS`].
///
/// Today such a query is declined outright and receives **zero** relaxation time,
/// so any positive share is strictly more search than it gets now — this bound can
/// only add decisions, never remove one. It exists because `unknown` is a
/// fall-through for two callers, not a terminal answer:
/// [`crate::int_real_relax`] relaxes a `QF_NIA` query into this engine and tries
/// other integer routes on `unknown`, and `dispatch_uf_nra` does the same for
/// UF+NRA. A newly-admitted query that consumed the whole budget would starve
/// those routes of the time they have today.
///
/// The value is set from the measurement, not chosen: the two new `sat` results on
/// the 62-file population were found 4.4 s and 1.0 s into the relaxation, so half
/// of a 24 s protocol budget (~11 s after the upstream routes) leaves the larger of
/// them 2.5× headroom while capping the worst-case starvation at half.
const RELAXATION_DEADLINE_SHARE_ABOVE_LEGACY: u32 = 2;

/// Per-triple allowance for the `McCormick` envelope atoms that
/// [`solve_relaxation`] adds per branch-and-bound node, which the pre-solve atom
/// count cannot see. Four inequalities per product (`mccormick_lemmas`), each a
/// fresh atom, reserved as headroom so admission does not hand the consumer a
/// system that only fits before the search starts.
const MCCORMICK_ATOMS_PER_TRIPLE: usize = 4;

/// Whether the abstraction is small enough for the engine that will consume it.
///
/// **This replaces a count with the consumer's own capacity.** The old gate was a
/// cross-product count of `2`; the engine downstream —
/// [`crate::lra_theory::check_qf_lra_online_cdclt`], which
/// [`check_with_lra_dpll_within`] tries first and whose `ResourceLimit` decline is
/// terminal — meters the same query in **distinct linear-real atoms** and refuses
/// above [`crate::lra_theory::MAX_ONLINE_LRA_ATOMS`]. The two numbers were 15×
/// apart and in different units, so the tighter one was refusing work the engine
/// could have taken.
///
/// The conversion between them is not a constant, which is why this counts atoms
/// instead of scaling the cross-product count: measured across four census files
/// the atoms-per-cross-product ratio spans 13.1 to 30.3 (2,562 atoms at 96
/// cross-products, 10,620 at 396, 8,356 at 638, 23,385 at 771). Any single
/// conversion factor is wrong by up to 2.3× on real input. Counting the atoms of
/// the system actually built costs one linear walk over terms that are already
/// constructed — the sign/zero and threshold-1 lemmas in `system` are built on the
/// decline path today regardless.
///
/// Returns the projected atom count alongside the verdict so the decline message
/// can name the number it refused on.
fn admission_fits_consumer(arena: &TermArena, system: &[TermId], triples: usize) -> (bool, usize) {
    let mut atoms: Vec<TermId> = Vec::new();
    let mut seen = std::collections::HashSet::new();
    for &t in system {
        crate::lra_online::collect_lra_atoms(arena, t, &mut atoms, &mut seen);
    }
    let projected = atoms
        .len()
        .saturating_add(triples.saturating_mul(MCCORMICK_ATOMS_PER_TRIPLE));
    // ADR-1762. Two constants from two files decide one admission, which is
    // exactly the shape that hid the cross-products/atoms unit mismatch until
    // ADR-1751: nothing in either file's own text said the other existed. Both
    // are recorded so a `--trace` run names both.
    crate::config_registry::note_consulted(
        "crates/axeyum-solver/src/nra.rs::MCCORMICK_ATOMS_PER_TRIPLE",
    );
    crate::config_registry::note_consulted(
        "crates/axeyum-solver/src/lra_theory.rs::MAX_ONLINE_LRA_ATOMS",
    );
    (
        projected <= crate::lra_theory::MAX_ONLINE_LRA_ATOMS,
        projected,
    )
}

/// The admission policy in force, read once from `AXEYUM_NRA_ADMISSION`.
///
/// `capacity` (the default, ADR-1751) admits while the abstraction fits the
/// consuming engine's atom ceiling. `legacy` restores the pre-ADR-1751 gate — a
/// hard cross-product count of [`LEGACY_ADMISSION_CROSS_PRODUCTS`] — so the two
/// policies can be A/B'd in one binary and a regression can be attributed without
/// rebuilding. An integer value is read as a hard cross-product bound, which is
/// what the 2026-09-07 sweep used to establish what the old bound protected.
///
/// Read once into a `OnceLock`: determinism is a public API promise, so the policy
/// cannot change between two solves in one process. `scripts/parity-run.sh` records
/// any `AXEYUM_*` lever it sees in the ledger entry, so a swept number can never be
/// mistaken for a default-configuration one.
fn admission_policy() -> AdmissionPolicy {
    use std::sync::OnceLock;
    static POLICY: OnceLock<AdmissionPolicy> = OnceLock::new();
    *POLICY.get_or_init(|| match std::env::var("AXEYUM_NRA_ADMISSION") {
        Ok(v) if v.trim() == "legacy" => {
            AdmissionPolicy::HardCount(LEGACY_ADMISSION_CROSS_PRODUCTS)
        }
        Ok(v) if v.trim() == "unbounded" => AdmissionPolicy::HardCount(usize::MAX),
        Ok(v) => v
            .trim()
            .parse::<usize>()
            .map_or(AdmissionPolicy::Capacity, AdmissionPolicy::HardCount),
        Err(_) => AdmissionPolicy::Capacity,
    })
}

/// See [`admission_policy`].
#[derive(Clone, Copy, PartialEq, Eq)]
enum AdmissionPolicy {
    /// Admit while the abstraction fits the consuming engine's atom ceiling.
    Capacity,
    /// Admit at most this many distinct-operand cross-products (the pre-ADR-1751
    /// gate, and the measurement lever).
    HardCount(usize),
}

type Bounds = HashMap<TermId, (axeyum_ir::Rational, axeyum_ir::Rational)>;

/// One eliminated real division: `(dividend, divisor, result-var)` — the fresh
/// `!div_i` variable standing for `dividend / divisor` (see
/// [`eliminate_real_div`]).
type DivTerm = (TermId, TermId, TermId);

/// Decides a (possibly nonlinear) real-arithmetic query by linear abstraction of
/// nonlinear products, `McCormick` envelopes, spatial branch-and-bound, and replay.
///
/// This wrapper adds a **final soundness guard**: any `sat` model returned by the
/// internal engine is re-checked against the **original** assertions (with real
/// division intact) under the ground evaluator. Internal division elimination
/// rewrites `x/y` to a fresh variable constrained by `(y=0) ∨ (x=r·y)`, so a
/// candidate can satisfy the *eliminated* form via the `y=0` branch with `r` free,
/// while the original `x/0` evaluates (in the ground evaluator, the soundness trust
/// anchor) to a fixed value that does **not** satisfy the atom — a wrong `sat`.
/// Re-checking here converts any such spurious `sat` to a first-class `unknown`,
/// never a wrong verdict. (The internal engine already replays against the
/// *eliminated* form; this guard closes the gap between that form and the
/// evaluator's div-by-zero semantics.)
///
/// # Errors
///
/// Returns [`SolverError`] from the rewrite or the LRA solver.
pub fn check_with_nra(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<CheckResult, SolverError> {
    let _phase = crate::phase_breadcrumb::enter("nra:check");
    let result = check_with_nra_impl(arena, assertions, config)?;
    if let CheckResult::Sat(model) = &result {
        let assignment = model.to_assignment();
        let all_true = assertions
            .iter()
            .all(|&a| matches!(eval(arena, a, &assignment), Ok(Value::Bool(true))));
        if !all_true {
            // The candidate does not satisfy the original (division) semantics —
            // decline rather than return a wrong `sat`.
            return Ok(CheckResult::Unknown(UnknownReason {
                kind: UnknownKind::Incomplete,
                detail: "nra: sat candidate failed replay against the original \
                         (real-division) semantics"
                    .to_owned(),
            }));
        }
    }
    Ok(result)
}

/// The internal NRA engine (see [`check_with_nra`] for the final soundness guard).
// Orchestration pipeline: exact poly decider → DPLL(T) case-split → sat-witness
// probe → division elimination → linear-abstraction relaxation, each a distinct
// sound stage; splitting them further would only obscure the fall-through order.
#[allow(clippy::too_many_lines)]
fn check_with_nra_impl(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<CheckResult, SolverError> {
    // One absolute budget for the whole orchestration. Individual stages may
    // decline, but none receives a fresh timeout after an earlier stage consumed
    // the caller's budget.
    let deadline = config.timeout.and_then(|t| Instant::now().checked_add(t));

    // Cheap syntactic even-power refutation, tried FIRST: a top-level conjunct of
    // the shape `Σ tᵢ^{2kᵢ} + c < 0` (a sum of syntactic even powers plus a
    // nonnegative rational constant, right side zero) is impossible because every
    // even power is `≥ 0`, so the sum is `≥ c ≥ 0`, never `< 0`. This is a
    // from-first-principles nonnegativity fact — the matcher (`nra_even_power`) is
    // deliberately narrow and the certificate is re-scanned in the evidence route,
    // so acting on it here is sound. It fires in O(term size) and closes the whole
    // shifted-sum-of-even-powers family (`sos-strict-unsat-dN`, the `nra_degree`
    // frontier) at ANY degree — the linear-abstraction relaxation below only reaches
    // degree 4 before the McCormick/branch-and-bound search times out. Declines
    // (`None`) on every other shape, so it never weakens the search or risks an
    // unsound verdict.
    if crate::nra_even_power::nra_even_power_refutation(arena, assertions).is_some() {
        return Ok(CheckResult::Unsat);
    }

    // Cheap interval bound-propagation refutation (the `ones` class): a product /
    // polynomial atom whose interval — under the linear variable bounds — cannot
    // satisfy its own comparison (`a,b,c,d ≥ 1 ⊢ a·b·c·d ≥ 1` vs `< 1`). Sound
    // (interval over-approximation), incomplete (declines on any unhandled shape).
    if interval_refutation(arena, assertions) {
        return Ok(CheckResult::Unsat);
    }

    // Complete, exact decision for pure real-polynomial constraints (single- and
    // multi-variable), including polynomial *identities* whose negation collapses to
    // a constant comparison `0 ⋈ 0`. This is the same sound decider the `solve`
    // auto-path runs *before* falling here; hooking it at the top of the NRA engine
    // means DIRECT `check_with_nra` callers (examples, downstream consumers) get the
    // same completeness instead of grinding the abstraction search to a timeout. It
    // returns `None` (declines) on anything it cannot decide exactly. A recognized
    // single-variable polynomial above the exact engine's coefficient cap is a
    // terminal resource decline: sending that same term into nonlinear abstraction
    // defeats the cap and can expand indefinitely. Other declined shapes retain the
    // existing search below.
    if !nonlinear_products(arena, assertions).is_empty() {
        if let Some(result) =
            crate::nra_real_root::decide_real_poly_constraint(arena, assertions, deadline)?
        {
            return Ok(result);
        }
        if crate::nra_real_root::single_var_poly_exceeds_coefficient_cap(arena, assertions) {
            return Ok(CheckResult::Unknown(UnknownReason {
                kind: UnknownKind::ResourceLimit,
                detail:
                    "single-variable polynomial exceeds the exact root-isolation coefficient cap"
                        .to_owned(),
            }));
        }
    }

    // The TRUE original assertions (with real division intact) — the replay target
    // for every `sat` candidate below. Division elimination (next) rewrites `x/y`
    // to a fresh `r` constrained by `(y=0) ∨ (x=r·y)`, so a candidate can satisfy
    // the *eliminated* form via the `y=0` branch with `r` free while the original
    // `x/0` evaluates (ground evaluator) to a fixed value that does not. Replaying
    // against THIS rejects such spurious candidates and lets the search find a
    // genuine model (e.g. `1/w < 0` at `w < 0`, not the spurious `w = 0`).
    let original: Vec<TermId> = assertions.to_vec();

    // Cheap, sound sat-witness probe before the heavy relaxation (replay-gated —
    // never a wrong `sat`; see [`sat_witness_probe`]). Closes the unbounded-free-
    // variable `sat` class the branch-and-bound cannot converge on (`issue9164-2`).
    if let Some(sat @ CheckResult::Sat(_)) = sat_witness_probe(arena, &original, deadline) {
        return Ok(sat);
    }

    if past_deadline(deadline) {
        return Ok(timed_out());
    }

    // Boolean structure over nonlinear atoms (the flat-conjunction CAD above
    // declined): run the NRA lazy-SMT loop on the ORIGINAL assertions, **before**
    // division elimination, so its `finish_sat` replays against the true division
    // semantics. A cube that still contains `x/y` is non-polynomial → the CAD
    // declines it → `unknown` → we fall through to elimination + relaxation. This
    // handles original Boolean structure (e.g. `distinct`/`and` over nonlinear
    // atoms) without ever asserting a division-induced spurious model. Strictly
    // additive; `DISAGREE=0` on `nra_differential_fuzz` (incl. division) vs Z3.
    if !nonlinear_products(arena, &original).is_empty() || contains_real_div(arena, &original) {
        match check_with_nra_dpll_within(arena, &original, config, deadline)? {
            result @ (CheckResult::Sat(_) | CheckResult::Unsat) => return Ok(result),
            CheckResult::Unknown(_) => {}
        }
    }

    // Eliminate real division: `x/y → r` with `(y = 0) ∨ (x = r·y)` (+ the division
    // congruence axioms in `eliminate_real_div`). The eliminated form drives the
    // abstraction/relaxation below; every `sat` candidate is replayed against
    // `original` (with division), never the eliminated form. `div_terms` records
    // each eliminated `(x, y, r)` so a `sat` model can be enriched with the
    // free-division `/0` witness (numerator value → chosen `r`).
    let (elim, div_terms) = eliminate_real_div(arena, &original)?;
    let assertions = &elim;

    let products = nonlinear_products(arena, assertions);
    if products.is_empty() {
        // Already linear (after elimination). The LRA loop replays internally
        // against the eliminated form; enrich any `sat` with the `/0` witness so
        // the `check_with_nra` wrapper's final guard (which re-checks against
        // `original`, with division) accepts a forced `x/0` model instead of
        // rejecting it under the total `x/0 = 0` convention.
        let res = check_with_lra_dpll_within(arena, assertions, config, deadline)?;
        return Ok(attach_div_zero_witness(arena, res, &original, &div_terms));
    }

    // Abstract each distinct nonlinear product with a fresh real variable,
    // recording (operand_a, operand_b, fresh_var) for the lemmas below.
    let mut map: HashMap<TermId, TermId> = HashMap::new();
    let mut triples: Vec<(TermId, TermId, TermId)> = Vec::new();
    for (i, &product) in products.iter().enumerate() {
        let TermNode::App { args, .. } = arena.node(product) else {
            continue;
        };
        let (pa, pb) = (args[0], args[1]);
        let fresh = arena
            .declare_internal(&format!("!nra_{i}"), Sort::Real)
            .map_err(|e| SolverError::Backend(e.to_string()))?;
        let var = arena.var(fresh);
        map.insert(product, var);
        triples.push((pa, pb, var));
    }
    let mut memo: HashMap<TermId, TermId> = HashMap::new();

    // `base`: start with the abstracted assertions (each nonlinear product replaced
    // by its fresh var). Product/sign/SOS lemmas and per-box McCormick envelopes are
    // added below; the bare abstraction is a pure-linear *relaxation* of the original.
    let mut base = Vec::with_capacity(assertions.len());
    for &assertion in assertions {
        base.push(
            replace_subterms(arena, assertion, &map, &mut memo)
                .map_err(|e| SolverError::Backend(e.to_string()))?,
        );
    }

    // Cheap, sound pre-check on the bare abstraction (no product lemmas yet, so it is
    // pure linear arithmetic and cannot blow up): if even this relaxation is already
    // `unsat`, the original is `unsat` (a relaxation only enlarges the model space).
    // This decides the same-product-contradiction class (e.g. `x·y=5 ∧ x·y=6 ∧ …`)
    // for *any* number of products, so the cross-product admission bound below does
    // not cost us those easy refutations. A `sat`/`unknown` here is just a candidate
    // (the abstraction is too weak), so only `unsat` is acted on.
    if let CheckResult::Unsat = check_with_lra_dpll_within(arena, &base, config, deadline)? {
        return Ok(CheckResult::Unsat);
    }

    // Admission (ADR-1751). Distinct-operand cross-products are what carry the
    // disjunctive monotonicity lemmas and the sum-of-squares coupling, so the count
    // still decides WHICH path a query takes: at or below
    // `LEGACY_ADMISSION_CROSS_PRODUCTS` it goes straight into the full relaxation
    // exactly as before, and above it the cheap sign/threshold-1 refutations run
    // first and then `admission_fits_consumer` decides. Squares are cheap and
    // excluded, so square-only multi-variable instances stay on the direct path.
    // Count cross-products from the NORMALIZED polynomials of the assertions when
    // they are representable as multivariate polynomial comparisons (like monomials
    // collected, zero-coefficient and cancelling monomials dropped). This corrects
    // the raw term-tree over-count — e.g. `2 + 0·y·y + 0·y·z − 1 > 0` (the
    // `0·`-coefficient monomials vanish) and `−2·x·y + 2·x·y + x = 0` (the products
    // cancel to `x`). A genuinely-nonlinear instance with > 2 *distinct* normalized
    // cross-product monomials still trips the bound, so the OOM guard is intact; only
    // the inflated counts are corrected. Falls back to the raw distinct-operand count
    // for shapes the normalizer cannot represent (so the gate never weakens there).
    let cross_products = crate::nra_real_root::normalized_cross_product_count(arena, assertions)
        .unwrap_or_else(|| triples.iter().filter(|&&(pa, pb, _)| pa != pb).count());
    // The deadline the relaxation below is allowed to spend. A query at or below
    // the legacy bound keeps the caller's whole budget (byte-identical behaviour);
    // one admitted above it gets a bounded share, since `unknown` is a fall-through
    // for the QF_NIA and UF+NRA callers — see `RELAXATION_DEADLINE_SHARE_ABOVE_LEGACY`.
    let mut deadline = deadline;
    if cross_products > LEGACY_ADMISSION_CROSS_PRODUCTS {
        // Before declining, try a CHEAP sign/zero refutation. The sign and zero
        // lemmas for each `r = a·b` are small disjunctive *linear* implications
        // (`¬p ∨ q`, a handful per product) with **no** McCormick envelopes and
        // **no** sum-of-squares coupling — the parts that make the full relaxation
        // OOM. So they are safe to apply past the cross-product bound. Many capped
        // multi-variable instances are refutable by sign alone — e.g.
        // `b>0 ∧ c>0 ∧ a·b·c·d² < 0` (a positive product cannot be negative) or
        // `b,c,d ≥ 1 ∧ b·c·d < 1` (via the sign chain) — so this turns a cap
        // `unknown` into a real `unsat` without lifting the OOM guard.
        //
        // Sound: the sign/zero lemmas are valid facts about `r = a·b`, so
        // `base + sign_lemmas` is a *relaxation* of the original (every real model,
        // with `r = a·b`, satisfies them); an `unsat` of the relaxation therefore
        // transfers to the original. Only `unsat` is acted on — a `sat`/`unknown`
        // of this weak relaxation proves nothing and falls through to the decline —
        // so it can never produce a wrong verdict.
        //
        // Sign/zero refutation FIRST, on its own (the historically cheap path).
        let mut sign_base = base.clone();
        for &(pa, pb, r) in &triples {
            for lemma in sign_zero_lemmas(arena, pa, pb, r)? {
                let rewritten = replace_subterms(arena, lemma, &map, &mut memo)
                    .map_err(|e| SolverError::Backend(e.to_string()))?;
                sign_base.push(rewritten);
            }
        }
        // Bound the pre-check so a capped instance still declines promptly even with
        // no global timeout; a tighter caller deadline still wins. A hit here is a
        // sound `unknown` (never a wrong verdict), so cutting it short only forgoes a
        // possible refutation, never risks one.
        let sign_deadline =
            earliest_deadline(deadline, Instant::now().checked_add(SIGN_REFUTE_BUDGET));
        if let CheckResult::Unsat =
            check_with_lra_dpll_within(arena, &sign_base, config, sign_deadline)?
        {
            return Ok(CheckResult::Unsat);
        }

        // Second stage: augment with the **threshold-1 monotonicity** clauses
        // ([`threshold_1_lemmas`]) and retry. Kept SEPARATE from (and after) the
        // sign-only solve so the extra clauses never slow the sign refutation past
        // its budget (a 7-factor `v₁···v₇ ≠ 0 ∧ (v₁=0 ∨ v₂=0)` zero-rule refutation
        // must stay fast). Threshold-1 is the same cheap `¬p ∨ q` shape (no
        // McCormick envelopes, no SOS coupling — the OOM-prone parts stay out) and
        // refutes the *bounded-product* class sign alone cannot: the `ones`
        // benchmark `a,b,c,d ≥ 1 ∧ a·b·c·d < 1`, where the abstraction chains
        // `r₀=a·b, r₁=r₀·c, r₂=r₁·d` and each link's `(x≥1 ∧ y≥0) ⇒ x·y ≥ y`
        // propagates `r₀ ≥ b ≥ 1 ⇒ r₁ ≥ c ≥ 1 ⇒ r₂ ≥ d ≥ 1`, contradicting `r₂ < 1`.
        // Same soundness argument: valid facts about `r = a·b`, so `unsat` transfers
        // and a `sat`/`unknown` of the weak relaxation is ignored.
        let mut mono_base = sign_base;
        for &(pa, pb, r) in &triples {
            for lemma in threshold_1_lemmas(arena, pa, pb, r)? {
                let rewritten = replace_subterms(arena, lemma, &map, &mut memo)
                    .map_err(|e| SolverError::Backend(e.to_string()))?;
                mono_base.push(rewritten);
            }
        }
        let mono_deadline =
            earliest_deadline(deadline, Instant::now().checked_add(SIGN_REFUTE_BUDGET));
        if let CheckResult::Unsat =
            check_with_lra_dpll_within(arena, &mono_base, config, mono_deadline)?
        {
            return Ok(CheckResult::Unsat);
        }

        // ADMISSION (ADR-1751). The two refutations above are unchanged and ran
        // FIRST, deliberately: they are what this engine decides today on capped
        // queries, and running them before the heavier relaxation is what makes
        // "no currently-decided file can regress" a structural argument rather
        // than an empirical one. Only after they decline does the new policy get
        // a say, and its only possible effect is to turn an `unknown` into a
        // decision.
        //
        // `mono_base` is exactly `base` + the product lemmas (sign/zero plus
        // threshold-1) — the system the relaxation is about to extend — so the
        // atom count below measures the real thing at no extra construction cost.
        // The SOS lemmas add at most two atoms per cross-product on top; they are
        // included in the allowance rather than built here so a refused query
        // still never builds them.
        //
        // The atom walk is skipped entirely under `HardCount`, so the A/B lever's
        // legacy arm costs exactly what the pre-ADR-1751 engine cost.
        let (admitted, projected_atoms) = match admission_policy() {
            AdmissionPolicy::Capacity => admission_fits_consumer(
                arena,
                &mono_base,
                triples.len() + cross_products, // McCormick per triple + SOS pair atoms
            ),
            AdmissionPolicy::HardCount(n) => (cross_products <= n, 0),
        };
        if !admitted {
            // Name the number the refusal was actually made on, so a trace can
            // never attribute a decline to a bound that did not decide it — the
            // failure this lane found in the 2026-09-06 census, where every one
            // of 62 files was attributed to a cross-product bound that on 28 of
            // them was not the binding constraint.
            let detail = match admission_policy() {
                AdmissionPolicy::Capacity => format!(
                    "nonlinear abstraction: {cross_products} cross-products project to \
                     {projected_atoms} linear-real atoms, past the consuming engine's capacity \
                     of {} (this needs a nlsat/CAD engine)",
                    crate::lra_theory::MAX_ONLINE_LRA_ATOMS
                ),
                AdmissionPolicy::HardCount(n) => format!(
                    "nonlinear abstraction: {cross_products} cross-products exceed the \
                     hard admission count of {n} (AXEYUM_NRA_ADMISSION)"
                ),
            };
            return Ok(CheckResult::Unknown(UnknownReason {
                kind: UnknownKind::ResourceLimit,
                detail,
            }));
        }
        // Admitted above the legacy bound: bound the relaxation's share of the
        // caller's remaining budget so a query that used to decline in under a
        // second cannot consume a fall-through caller's whole deadline.
        deadline = earliest_deadline(
            deadline,
            Instant::now().checked_add(
                deadline.map_or(Duration::MAX, |d| {
                    d.saturating_duration_since(Instant::now())
                }) / RELAXATION_DEADLINE_SHARE_ABOVE_LEGACY,
            ),
        );
    }

    // Add the sign/zero product lemmas (valid for `r = a·b`) to `base`. McCormick
    // envelopes and interval bounds are added per branch-and-bound node, since they
    // depend on the (shrinking) variable box.
    for &(pa, pb, r) in &triples {
        for lemma in product_lemmas(arena, pa, pb, r)? {
            let rewritten = replace_subterms(arena, lemma, &map, &mut memo)
                .map_err(|e| SolverError::Backend(e.to_string()))?;
            base.push(rewritten);
        }
    }
    // Sum-of-squares lemmas coupling the per-pair products (a², b², ab). These are
    // already stated over the result vars, so they bypass the operand→var remap.
    for lemma in sos_lemmas(arena, &triples)? {
        base.push(lemma);
    }

    // Initial box: constant bounds on each product-operand *variable*, read off
    // the top-level assertions. These are assertion-implied, so the root box
    // covers every model (unbounded operands are simply left unrestricted).
    let mut bounds: Bounds = HashMap::new();
    for &(pa, pb, _) in &triples {
        for operand in [pa, pb] {
            if !matches!(arena.node(operand), TermNode::Symbol(_)) || bounds.contains_key(&operand)
            {
                continue;
            }
            if let (Some(lo), Some(hi)) = extract_bounds(arena, assertions, operand) {
                bounds.insert(operand, (lo, hi));
            }
        }
    }

    // `deadline` (derived at entry) bounds the spatial branch-and-bound, which can
    // otherwise explore ~2^depth boxes × refinement rounds, *and* is threaded into
    // each lazy-SMT solve so no single solve overruns the budget (#15).
    branch_and_bound(
        // Replay target = the TRUE original (with division), so a candidate is
        // accepted only if it satisfies the real `x/y` semantics — never the
        // div-eliminated form (which a `y=0`/free-`r` spurious model would satisfy).
        // `div_terms` lets a `sat` replay consult the free-division `/0` witness.
        arena, &base, &triples, &div_terms, &products, &map, &original, config, &bounds, 0, deadline,
    )
}

/// Spatial branch-and-bound over the variable box. Solves the `McCormick`
/// relaxation on the current box; on `unknown`, halves the widest variable's
/// interval and recurses. `sat` (a replayed model) and `unsat` (the `McCormick`
/// relaxation is itself unsat — sound, since the box's interval constraints are
/// implied by the assertions and a split's two halves exactly cover the parent's
/// range for that bounded variable) both transfer; only an undecided subdomain
/// at the depth limit yields `unknown`.
#[allow(clippy::too_many_arguments)]
fn branch_and_bound(
    arena: &mut TermArena,
    base: &[TermId],
    triples: &[(TermId, TermId, TermId)],
    div_terms: &[DivTerm],
    products: &BTreeSet<TermId>,
    abstraction: &HashMap<TermId, TermId>,
    original: &[TermId],
    config: &SolverConfig,
    bounds: &Bounds,
    depth: usize,
    deadline: Option<Instant>,
) -> Result<CheckResult, SolverError> {
    // Wall-clock bound: bail to `unknown` rather than keep exploring (#15).
    if past_deadline(deadline) {
        return Ok(timed_out());
    }
    // Hitting the (tunable) branch-and-bound depth budget is a ResourceLimit —
    // a deeper search could still decide — not fundamental incompleteness.
    let unknown = || {
        Ok(CheckResult::Unknown(UnknownReason {
            kind: UnknownKind::ResourceLimit,
            detail: "nonlinear abstraction: branch-and-bound depth budget reached".to_owned(),
        }))
    };

    match solve_relaxation(
        arena,
        base,
        triples,
        div_terms,
        products,
        abstraction,
        original,
        bounds,
        config,
        deadline,
    )? {
        CheckResult::Sat(model) => Ok(CheckResult::Sat(model)),
        CheckResult::Unsat => Ok(CheckResult::Unsat),
        CheckResult::Unknown(reason) => {
            if depth >= MAX_BNB_DEPTH {
                return unknown();
            }
            // Halve the widest splittable interval; the two halves cover it.
            let Some((var, lo, hi)) = widest_split(bounds) else {
                return Ok(CheckResult::Unknown(reason));
            };
            let Some(mid) = rat_mid(lo, hi) else {
                return Ok(CheckResult::Unknown(reason)); // overflow → cannot split
            };
            let mut any_unknown = false;
            for (sub_lo, sub_hi) in [(lo, mid), (mid, hi)] {
                let mut child = bounds.clone();
                child.insert(var, (sub_lo, sub_hi));
                match branch_and_bound(
                    arena,
                    base,
                    triples,
                    div_terms,
                    products,
                    abstraction,
                    original,
                    config,
                    &child,
                    depth + 1,
                    deadline,
                )? {
                    CheckResult::Sat(model) => return Ok(CheckResult::Sat(model)),
                    CheckResult::Unsat => {}
                    CheckResult::Unknown(_) => any_unknown = true,
                }
            }
            if any_unknown {
                unknown()
            } else {
                Ok(CheckResult::Unsat)
            }
        }
    }
}

/// Solve the `McCormick` relaxation on one box: `base` plus the interval
/// constraints and `McCormick` envelopes for `bounds`, run through the
/// point-lemma refinement loop. Returns a genuine (replayed) `sat`, a relaxation
/// `unsat`, or `unknown` for this subdomain.
///
/// `abstraction` is the product→fresh-variable map `base` was built with. Every
/// constraint pushed into `reduced` MUST be rewritten through it before it is
/// handed to the linear engine — see the point-lemma call below for the defect
/// that taught this.
#[allow(clippy::too_many_arguments)]
fn solve_relaxation(
    arena: &mut TermArena,
    base: &[TermId],
    triples: &[(TermId, TermId, TermId)],
    div_terms: &[DivTerm],
    products: &BTreeSet<TermId>,
    abstraction: &HashMap<TermId, TermId>,
    original: &[TermId],
    bounds: &Bounds,
    config: &SolverConfig,
    deadline: Option<Instant>,
) -> Result<CheckResult, SolverError> {
    let mut reduced = base.to_vec();
    // Interval constraints `lo ≤ v ≤ hi` for this box.
    for (&var, &(lo, hi)) in bounds {
        let lo_c = arena.real_const(lo);
        let hi_c = arena.real_const(hi);
        let ge = arena.real_ge(var, lo_c)?;
        let le = arena.real_le(var, hi_c)?;
        reduced.push(ge);
        reduced.push(le);
    }
    // McCormick envelopes using this box's bounds.
    for &(pa, pb, r) in triples {
        let (Some(&(a_lo, a_hi)), Some(&(b_lo, b_hi))) = (bounds.get(&pa), bounds.get(&pb)) else {
            continue;
        };
        for lemma in mccormick_lemmas(arena, pa, pb, a_lo, a_hi, b_lo, b_hi, r)? {
            reduced.push(lemma);
        }
    }

    // Rewrite memo for the point lemmas below, shared across refinement rounds
    // (the abstraction map is constant for the whole solve).
    let mut memo: HashMap<TermId, TermId> = HashMap::new();

    // Incremental-linearization refinement: solve, replay, add exact point
    // lemmas for inconsistent leaf products, re-solve. Bounded rounds → unknown.
    // `hit_round_bound` distinguishes "ran out of the (tunable) round budget"
    // (retryable → ResourceLimit) from "refinement reached a fixpoint without
    // deciding" (fundamental for this relaxation → Incomplete).
    let mut hit_round_bound = true;
    for _ in 0..MAX_REFINE_ROUNDS {
        // Wall-clock bound inside the (potentially expensive) refinement loop (#15).
        if past_deadline(deadline) {
            return Ok(timed_out());
        }
        let result = check_with_lra_dpll_within(arena, &reduced, config, deadline)?;
        let CheckResult::Sat(model) = result else {
            return Ok(result); // unsat/unknown transfer (the box is a relaxation)
        };
        let mut assignment = model.to_assignment();
        // Enrich with the free-division `/0` witness and replay against the
        // original: a verified candidate (or a conflicting-witness decline)
        // finishes here; a failed replay falls through to point-lemma refinement.
        if let Some(result) =
            replay_with_div_zero_witness(arena, &mut assignment, original, div_terms)
        {
            return Ok(result);
        }
        let mut added = false;
        for &(pa, pb, r) in triples {
            if products.contains(&pa) || products.contains(&pb) {
                continue;
            }
            // **Refine over the ABSTRACTED operands, not the original terms.**
            //
            // `pa`/`pb` are the original operands. The guard above only skips an
            // operand that *is* a collected product; one that merely *contains*
            // one (`(+ c (* x (* x k)))` — the MetiTarski/Horner shape) passes
            // it, and a lemma built from the raw term carries a live nonlinear
            // product into `reduced`. The linear engine cannot linearize that,
            // returns `Unsupported`, and `check_with_nra_impl` propagates it
            // with `?` — one un-rewritten lemma aborting the WHOLE dispatch.
            // That was the largest single cause in the 2026-09-12 QF_NRA census
            // (20 of 77 winnable files).
            //
            // The operands are rewritten HERE, before their values are read,
            // and NOT after the lemma is built. Rewriting only the finished
            // lemma is the version that looks right and is not: the premise
            // would be `â = a0` while `a0` was read off the RAW `pa`, whose
            // value under this model is the true product of the model's
            // variables — not the relaxed value the fresh variable holds. The
            // premise then fails to match the candidate, the lemma cuts
            // nothing, refinement stalls at a fixpoint, and a `sat` the search
            // used to find is lost (measured: `sin-problem-7-chunk-0353.smt2`,
            // `sat` in 1.7 s, became `unknown`). Reading `a0` off the
            // abstracted operand makes the premise true of the current
            // candidate, which is the whole point of a point lemma.
            //
            // Sound by the same argument as `product_lemmas`: in any model
            // where each fresh variable equals its product, `â` is `a`, so the
            // rewritten lemma IS the original lemma. The system stays a
            // relaxation, only its `unsat` transfers, and every `sat` is still
            // replayed against the original assertions.
            let pa = replace_subterms(arena, pa, abstraction, &mut memo)
                .map_err(|e| SolverError::Backend(e.to_string()))?;
            let pb = replace_subterms(arena, pb, abstraction, &mut memo)
                .map_err(|e| SolverError::Backend(e.to_string()))?;
            let (Some(a0), Some(b0), Some(r0)) = (
                real_value(arena, pa, &assignment),
                real_value(arena, pb, &assignment),
                real_value(arena, r, &assignment),
            ) else {
                continue;
            };
            let (Some(num), Some(den)) = (
                a0.numerator().checked_mul(b0.numerator()),
                a0.denominator().checked_mul(b0.denominator()),
            ) else {
                continue;
            };
            let prod = axeyum_ir::Rational::new(num, den);
            if r0 == prod {
                continue;
            }
            // Safety net: a refinement that chases an escalating witness can drive
            // the candidate magnitudes up until the exact-rational simplex overflows
            // `i128` (it cross-multiplies, so even sub-`i128` coefficients can blow
            // up combining). Stop refining a product once its candidate point grows
            // past a conservative bound — that product is left to `unknown` rather
            // than risking a panic. The bound is far below `√i128::MAX`, leaving the
            // simplex ample headroom.
            if too_large_to_refine(a0) || too_large_to_refine(b0) || too_large_to_refine(prod) {
                continue;
            }
            // `pa`/`pb` are the abstracted operands (rewritten above), so this
            // lemma is already free of nonlinear products.
            let lemma = point_lemma(arena, pa, a0, pb, b0, r, prod)?;
            reduced.push(lemma);
            added = true;
        }
        if !added {
            hit_round_bound = false; // refinement stalled, not out of budget
            break;
        }
    }
    let (kind, detail) = if hit_round_bound {
        (
            UnknownKind::ResourceLimit,
            "nonlinear abstraction: refinement round bound reached (raise the budget to attempt more)",
        )
    } else {
        (
            UnknownKind::Incomplete,
            "nonlinear abstraction: refinement reached a fixpoint without deciding",
        )
    };
    Ok(CheckResult::Unknown(UnknownReason {
        kind,
        detail: detail.to_owned(),
    }))
}

/// The bounded variable with the widest interval (`hi > lo`), for splitting.
fn widest_split(bounds: &Bounds) -> Option<(TermId, axeyum_ir::Rational, axeyum_ir::Rational)> {
    let mut best: Option<(TermId, axeyum_ir::Rational, axeyum_ir::Rational)> = None;
    let mut best_w: Option<axeyum_ir::Rational> = None;
    for (&var, &(lo, hi)) in bounds {
        let Some(w) = rat_width(lo, hi) else { continue };
        // Compared to zero, the cross-multiplication never overflows.
        if w <= axeyum_ir::Rational::integer(0) {
            continue; // already a point
        }
        // Overflow during the width comparison just skips this candidate as the
        // new widest (sound — splitting is heuristic; `Ord` would panic).
        let wider = best_w.is_none_or(|bw: axeyum_ir::Rational| {
            w.checked_cmp(&bw) == Some(core::cmp::Ordering::Greater)
        });
        if wider {
            best_w = Some(w);
            best = Some((var, lo, hi));
        }
    }
    best
}

/// Midpoint `(lo + hi) / 2`, `None` on i128 overflow.
fn rat_mid(lo: axeyum_ir::Rational, hi: axeyum_ir::Rational) -> Option<axeyum_ir::Rational> {
    let num = lo
        .numerator()
        .checked_mul(hi.denominator())?
        .checked_add(hi.numerator().checked_mul(lo.denominator())?)?;
    let den = lo
        .denominator()
        .checked_mul(hi.denominator())?
        .checked_mul(2)?;
    Some(axeyum_ir::Rational::new(num, den))
}

/// Interval width `hi − lo`, `None` on i128 overflow.
fn rat_width(lo: axeyum_ir::Rational, hi: axeyum_ir::Rational) -> Option<axeyum_ir::Rational> {
    let num = hi
        .numerator()
        .checked_mul(lo.denominator())?
        .checked_sub(lo.numerator().checked_mul(hi.denominator())?)?;
    let den = hi.denominator().checked_mul(lo.denominator())?;
    Some(axeyum_ir::Rational::new(num, den))
}

/// Replaces each `x / y` (`RealDiv`) with a fresh real `r` constrained by
/// `(y = 0) ∨ (x = r·y)` — the exact SMT-LIB semantics (division by zero is an
/// unspecified value, so `r` is left free there). The `r·y` term is a `RealMul`
/// the nonlinear abstraction then handles. Equisatisfiable; soundness preserved.
///
/// Also returns the `(dividend, divisor, result-var)` triple for each distinct
/// eliminated division, so a `sat` model of the eliminated form can be enriched
/// with the free-division `/0` witness (see [`div_zero_witness`]).
fn eliminate_real_div(
    arena: &mut TermArena,
    assertions: &[TermId],
) -> Result<(Vec<TermId>, Vec<DivTerm>), SolverError> {
    // Collect distinct RealDiv subterms.
    let mut divs: Vec<TermId> = Vec::new();
    let mut seen = BTreeSet::new();
    let mut stack: Vec<TermId> = assertions.to_vec();
    while let Some(t) = stack.pop() {
        if !seen.insert(t) {
            continue;
        }
        if let TermNode::App { op, args } = arena.node(t) {
            let op = *op;
            let args = args.clone();
            if op == Op::RealDiv {
                divs.push(t);
            }
            stack.extend(args);
        }
    }
    if divs.is_empty() {
        return Ok((assertions.to_vec(), Vec::new()));
    }

    let err = |e: IrError| SolverError::Backend(e.to_string());
    let zero = arena.real_const(axeyum_ir::Rational::integer(0));
    let mut map: HashMap<TermId, TermId> = HashMap::new();
    let mut constraints: Vec<TermId> = Vec::new();
    // (dividend, divisor, result-var) per distinct div term, kept so the
    // division-congruence constraints below can relate results with equal args.
    let mut div_terms: Vec<(TermId, TermId, TermId)> = Vec::new();
    for (i, div) in divs.into_iter().enumerate() {
        let TermNode::App { args, .. } = arena.node(div) else {
            continue;
        };
        let (x, y) = (args[0], args[1]);
        let fresh = arena
            .declare_internal(&format!("!div_{i}"), Sort::Real)
            .map_err(err)?;
        let r = arena.var(fresh);
        map.insert(div, r);
        // (y = 0) ∨ (x = r·y)
        let y_zero = arena.eq(y, zero).map_err(err)?;
        let ry = arena.real_mul(r, y).map_err(err)?;
        let x_eq = arena.eq(x, ry).map_err(err)?;
        constraints.push(arena.or(y_zero, x_eq).map_err(err)?);
        div_terms.push((x, y, r));
    }
    // Division congruence: `/` is a *total function*, so equal arguments give
    // equal results — `(xᵢ = xⱼ ∧ yᵢ = yⱼ) ⟹ rᵢ = rⱼ`. Without this, the
    // fresh-per-occurrence result vars are left independent when the divisor is 0
    // (both `(y=0) ∨ (x=r·y)` disjunctions are satisfied by the `y=0` branch,
    // leaving `r` free), which loses the SMT-LIB congruence
    // `x = y ⟹ (/ x 0) = (/ y 0)` and admits spurious models (e.g. the curated
    // `div.04`/`div.07`). Adding the Ackermann congruence axioms only *restricts*
    // the model space (they are valid consequences of `/`'s totality), so `unsat`
    // stays sound and a prior spurious `sat` is correctly ruled out. O(k²) in the
    // number of distinct div terms `k` (small in practice).
    for i in 0..div_terms.len() {
        for j in (i + 1)..div_terms.len() {
            let (xi, yi, ri) = div_terms[i];
            let (xj, yj, rj) = div_terms[j];
            let xe = arena.eq(xi, xj).map_err(err)?;
            let ye = arena.eq(yi, yj).map_err(err)?;
            let args_eq = arena.and(xe, ye).map_err(err)?;
            let res_eq = arena.eq(ri, rj).map_err(err)?;
            constraints.push(arena.implies(args_eq, res_eq).map_err(err)?);
        }
    }

    let mut memo: HashMap<TermId, TermId> = HashMap::new();
    let mut out = Vec::with_capacity(assertions.len() + constraints.len());
    for &a in assertions {
        out.push(replace_subterms(arena, a, &map, &mut memo).map_err(err)?);
    }
    for c in constraints {
        out.push(replace_subterms(arena, c, &map, &mut memo).map_err(err)?);
    }
    Ok((out, div_terms))
}

/// Builds the free-division `/0` witness from a model of the div-eliminated form.
///
/// SMT-LIB leaves real `(/ x 0)` unspecified (a consistent function of the
/// numerator). `eliminate_real_div` models this with a fresh `r` and the
/// division-congruence axioms, so the solved model already carries the chosen
/// `r`. For each eliminated `(x, y, r)` whose divisor `y` evaluates to `0` under
/// the model, this records `value(x) → value(r)` — the interpretation the
/// evaluator consults for `x/0`. Returns:
///
/// - `Some(map)` — a consistent witness (empty when no divisor is `0`).
/// - `None` — two occurrences with the **same** numerator value disagree on `r`.
///   The division-congruence axioms make this impossible in a real model; a hit
///   signals a broken invariant, so the caller declines to `unknown` (never
///   guesses a value).
fn div_zero_witness(
    arena: &TermArena,
    assignment: &Assignment,
    div_terms: &[DivTerm],
) -> Option<HashMap<Rational, Rational>> {
    let mut map: HashMap<Rational, Rational> = HashMap::new();
    for &(x, y, r) in div_terms {
        let Some(yv) = real_value(arena, y, assignment) else {
            continue;
        };
        if !yv.is_zero() {
            continue; // exact division; no interpretation needed
        }
        let (Some(xv), Some(rv)) = (
            real_value(arena, x, assignment),
            real_value(arena, r, assignment),
        ) else {
            continue;
        };
        match map.get(&xv) {
            Some(&prev) if prev != rv => return None, // congruence violation
            _ => {
                map.insert(xv, rv);
            }
        }
    }
    Some(map)
}

/// Enriches a `sat` candidate assignment (of the div-eliminated form) with the
/// free-division `/0` witness and replays it against the ORIGINAL
/// (real-division) assertions under the ground evaluator. Returns:
///
/// - `Some(Sat(model))` — the witness is consistent and every original
///   assertion evaluates `true`; the model omits the fresh internal vars
///   (`!nra_` product abstraction, `!div_` division elimination — the latter's
///   chosen value is exposed as the first-class `/0` witness, not a symbol)
///   and carries the witness so the outer `check_with_nra` guard (and any
///   downstream consumer) validates the original division terms.
/// - `Some(Unknown(..))` — two occurrences with the same numerator disagree on
///   the divided value (a division-congruence violation, impossible in a real
///   model): decline loudly rather than guess.
/// - `None` — the candidate genuinely fails the original semantics even with
///   the witness; the caller may keep refining.
///
/// On `Some(_)` the assignment has been enriched with the witness in place.
fn replay_with_div_zero_witness(
    arena: &TermArena,
    assignment: &mut Assignment,
    original: &[TermId],
    div_terms: &[DivTerm],
) -> Option<CheckResult> {
    let Some(witness) = div_zero_witness(arena, assignment, div_terms) else {
        return Some(CheckResult::Unknown(UnknownReason {
            kind: UnknownKind::Incomplete,
            detail: "nra: conflicting free-division /0 witness (two occurrences with the same \
                     numerator disagree on the divided value — a division-congruence violation)"
                .to_owned(),
        }));
    };
    for (&num, &q) in &witness {
        assignment.set_real_div_zero(num, q);
    }
    let all_true = original
        .iter()
        .all(|&a| matches!(eval(arena, a, &*assignment), Ok(Value::Bool(true))));
    if !all_true {
        return None;
    }
    let mut out = Model::new();
    for (symbol, name, _sort) in arena.symbols() {
        if name.starts_with("!nra_") || name.starts_with("!div_") {
            continue;
        }
        if let Some(value) = assignment.get(symbol) {
            out.set(symbol, value);
        }
    }
    for (&num, &q) in &witness {
        out.set_real_div_zero(num, q);
    }
    Some(CheckResult::Sat(out))
}

/// If `result` is a `sat` model of the div-eliminated form, enrich it with the
/// free-division `/0` witness and re-verify against the ORIGINAL (real-division)
/// assertions ([`replay_with_div_zero_witness`]); a candidate that fails even
/// with the witness becomes a first-class `unknown`, never a wrong `sat`.
/// `unsat`/`unknown` pass through unchanged. Used on the
/// linear-after-elimination path, mirroring the in-loop enrichment in
/// [`solve_relaxation`].
fn attach_div_zero_witness(
    arena: &TermArena,
    result: CheckResult,
    original: &[TermId],
    div_terms: &[DivTerm],
) -> CheckResult {
    let CheckResult::Sat(model) = result else {
        return result;
    };
    let mut assignment = model.to_assignment();
    match replay_with_div_zero_witness(arena, &mut assignment, original, div_terms) {
        Some(result) => result,
        None => CheckResult::Unknown(UnknownReason {
            kind: UnknownKind::Incomplete,
            detail: "nra: sat candidate failed replay against the original (real-division) \
                     semantics even with the free-division /0 witness"
                .to_owned(),
        }),
    }
}

/// The distinct free `Real`-sorted symbols referenced anywhere in `assertions`,
/// in ascending [`SymbolId`] order (deterministic — declaration order).
fn free_real_symbols(
    arena: &TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
) -> Option<Vec<axeyum_ir::SymbolId>> {
    let mut found: BTreeSet<axeyum_ir::SymbolId> = BTreeSet::new();
    let mut visited = BTreeSet::new();
    let mut stack: Vec<TermId> = assertions.to_vec();
    while let Some(t) = stack.pop() {
        if visited.len().is_multiple_of(256) && past_deadline(deadline) {
            return None;
        }
        if !visited.insert(t) {
            continue;
        }
        match arena.node(t) {
            TermNode::Symbol(s) if arena.symbol(*s).1 == Sort::Real => {
                found.insert(*s);
            }
            TermNode::App { args, .. } => {
                stack.extend(args.iter().copied());
            }
            _ => {}
        }
    }
    Some(found.into_iter().collect())
}

/// Bounded, sound sat-witness probe: try a small fixed grid of rational
/// assignments to the free real variables and return `Some(Sat(model))` for the
/// first that makes **every** original assertion evaluate `true` under the ground
/// evaluator.
///
/// Soundness: acceptance is a full replay of the *original* (division-intact)
/// assertions against the trusted ground evaluator, so any hit is a genuine model
/// (choosing `x/0 = 0` for any forced division-by-zero — a valid SMT-LIB witness,
/// since real `/0` is unspecified). It therefore never yields a wrong `sat`; a
/// miss returns `None` and the caller continues with the exact engine. `unsat` is
/// never inferred here (absence of a grid witness proves nothing).
///
/// Cost is bounded: `|grid|` uniform candidates for any variable count (catches
/// all-equal witnesses like the all-zero root of `(Σ vᵢ)⁴ = 0`), the full
/// `|grid|^n` product only when `n ≤ MAX_PROBE_VARS`, and — above that boundary —
/// a **bounded per-variable coordinate search** (greedy round-robin over the grid,
/// scored by satisfied-conjunct count) that reaches *decoupled* witnesses the
/// uniform fallback cannot (e.g. two independent circles `s²=1−c²` solved by
/// `c=1,s=0` per pair). Every accepted candidate still replays every original
/// assertion, so the coordinate search can only turn `unknown → sat`, never a
/// wrong verdict.
fn sat_witness_probe(
    arena: &TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
) -> Option<CheckResult> {
    const MAX_PROBE_VARS: usize = 4;
    // Small symmetric grid of low-denominator rationals: integers `0, ±1, ±2, ±3`
    // and unit fractions `±1/2, ±1/3, ±1/4`. Denser than a bare `{0, ±1, ±2, ±1/2}`
    // so the bounded full product reaches witnesses that sit at a moderate integer
    // in one coordinate and a small fraction in another (e.g. the strict degree-3
    // `arith__real2int-test`, satisfied at `x=1, sx=3, s3=1/4`). Every hit still
    // replays the *original* assertions through the ground evaluator, so a larger
    // grid can only turn `unknown → sat`, never a wrong verdict; the `|grid|^n`
    // product stays bounded (`n ≤ MAX_PROBE_VARS`, so at most `13^4`).
    let grid: [Rational; 13] = [
        Rational::integer(0),
        Rational::integer(1),
        Rational::integer(-1),
        Rational::integer(2),
        Rational::integer(-2),
        Rational::integer(3),
        Rational::integer(-3),
        Rational::new(1, 2),
        Rational::new(-1, 2),
        Rational::new(1, 3),
        Rational::new(-1, 3),
        Rational::new(1, 4),
        Rational::new(-1, 4),
    ];
    let vars = free_real_symbols(arena, assertions, deadline)?;
    if vars.is_empty() {
        return None; // pure-constant shapes are handled by the poly/linear paths
    }
    let replays = |assign: &Assignment| -> bool {
        assertions
            .iter()
            .all(|&a| matches!(eval(arena, a, assign), Ok(Value::Bool(true))))
    };
    let build_model = |assign: &Assignment| -> CheckResult {
        let mut model = Model::new();
        for &s in &vars {
            if let Some(value) = assign.get(s) {
                model.set(s, value);
            }
        }
        CheckResult::Sat(model)
    };
    // Uniform candidates (all vars = v): cheap for any variable count.
    for v in &grid {
        if past_deadline(deadline) {
            return None;
        }
        let mut assign = Assignment::new();
        for &s in &vars {
            assign.set(s, Value::Real(*v));
        }
        if replays(&assign) {
            return Some(build_model(&assign));
        }
    }
    // Full grid product for a small number of variables.
    if vars.len() <= MAX_PROBE_VARS {
        let total = grid.len().checked_pow(u32::try_from(vars.len()).ok()?)?;
        for idx in 0..total {
            if past_deadline(deadline) {
                return None;
            }
            let mut assign = Assignment::new();
            let mut k = idx;
            for &s in &vars {
                let v = &grid[k % grid.len()];
                k /= grid.len();
                assign.set(s, Value::Real(*v));
            }
            if replays(&assign) {
                return Some(build_model(&assign));
            }
        }
        return None;
    }

    // Above the full-product boundary the `|grid|^n` cross product is too large, so
    // fall back to a **bounded per-variable coordinate search** (slice 3). It
    // reaches *decoupled* witnesses (e.g. two independent circles `s²=1−c²` solved
    // by `c=1,s=0` per pair) that neither the uniform grid nor a tractable product
    // finds. Still replay-gated — a miss falls through, never a wrong `sat`.
    coordinate_witness_probe(arena, assertions, &vars, &grid, deadline)
}

/// Each trial changes just one variable. Unaffected conjuncts contribute
/// the same score to all choices. Preserve occurrence weights on a shared
/// conjunction DAG without expanding it into an exponential tree.
fn coordinate_terms(
    arena: &TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
) -> Option<BTreeMap<axeyum_ir::SymbolId, Vec<(TermId, usize)>>> {
    let mut pending = BTreeMap::<TermId, usize>::new();
    for &term in assertions {
        *pending.entry(term).or_default() += 1;
    }
    let mut by_symbol = BTreeMap::<_, Vec<_>>::new();
    // Terms are interned after their children. All parents have contributed
    // by the time we pop a term. Decline if a score cannot fit in usize.
    let mut total = 0usize;
    while let Some((term, weight)) = pending.pop_last() {
        if past_deadline(deadline) {
            return None;
        }
        if let TermNode::App { op: Op::BoolAnd, args } = arena.node(term) {
            for &child in args {
                let count = pending.entry(child).or_default();
                *count = count.checked_add(weight)?;
            }
        } else {
            total = total.checked_add(weight)?;
            for sym in free_real_symbols(arena, &[term], deadline)? {
                by_symbol.entry(sym).or_default().push((term, weight));
            }
        }
    }
    Some(by_symbol)
}

/// Bounded per-variable coordinate sat-witness search for `> MAX_PROBE_VARS` free
/// reals (slice 3), where the full `|grid|^n` product is infeasible.
///
/// From each uniform starting base, greedy round-robin coordinate descent fixes
/// every variable to the grid value maximizing the count of satisfied conjuncts
/// (scored over the flattened top-level `and`, since the whole-formula replay is
/// all-or-nothing and gives no partial-progress signal), then replay-checks the
/// full assignment against **every original assertion** through the ground
/// evaluator. It returns `Some(Sat(model))` only for an assignment that genuinely
/// satisfies the originals, so — like the grid probe — it can only turn
/// `unknown → sat`, never a wrong verdict; a miss returns `None`.
///
/// Cost is hard-bounded: at most `|grid|` bases × `MAX_COORD_ROUNDS` rounds ×
/// `n` variables × `|grid|` trials, and it declines entirely above
/// `MAX_COORD_VARS` free reals.
fn coordinate_witness_probe(
    arena: &TermArena,
    assertions: &[TermId],
    vars: &[axeyum_ir::SymbolId],
    grid: &[Rational],
    deadline: Option<Instant>,
) -> Option<CheckResult> {
    const MAX_COORD_VARS: usize = 64; // cost guard: decline unbounded variable counts
    const MAX_COORD_ROUNDS: usize = 4; // hard iteration cap per starting base
    if vars.len() > MAX_COORD_VARS {
        return None;
    }
    let by_symbol = coordinate_terms(arena, assertions, deadline)?;
    let score = |assign: &Assignment, terms: &[(TermId, usize)]| -> Option<usize> {
        let mut count = 0;
        for (i, &(term, weight)) in terms.iter().enumerate() {
            if i.is_multiple_of(64) && past_deadline(deadline) {
                return None;
            }
            if matches!(eval(arena, term, assign), Ok(Value::Bool(true))) {
                count += weight;
            }
        }
        Some(count)
    };
    let replays = |assign: &Assignment| -> bool {
        assertions
            .iter()
            .all(|&a| matches!(eval(arena, a, assign), Ok(Value::Bool(true))))
    };
    let build_model = |assign: &Assignment| -> CheckResult {
        let mut model = Model::new();
        for &s in vars {
            if let Some(value) = assign.get(s) {
                model.set(s, value);
            }
        }
        CheckResult::Sat(model)
    };
    // Try each uniform grid value as a starting base (all bounded); from each, run
    // greedy round-robin coordinate descent and replay-check after every round.
    for base in grid {
        let mut assign = Assignment::new();
        for &s in vars {
            assign.set(s, Value::Real(*base));
        }
        for _round in 0..MAX_COORD_ROUNDS {
            let mut improved = false;
            for &s in vars {
                let mut best_val = match assign.get(s) {
                    Some(Value::Real(r)) => r,
                    _ => *base,
                };
                let terms = by_symbol.get(&s)?;
                let initial = best_val;
                let mut best_score = score(&assign, terms)?;
                for g in grid {
                    if *g == initial {
                        continue;
                    }
                    assign.set(s, Value::Real(*g));
                    let sc = score(&assign, terms)?;
                    if sc > best_score {
                        best_score = sc;
                        best_val = *g;
                        improved = true;
                    }
                }
                assign.set(s, Value::Real(best_val));
            }
            if replays(&assign) {
                return Some(build_model(&assign));
            }
            if !improved {
                break; // local optimum with no full witness — try the next base
            }
        }
    }
    None
}

/// The model value of a real term, if it evaluates to a `Real`.
fn real_value(
    arena: &TermArena,
    term: TermId,
    assignment: &axeyum_ir::Assignment,
) -> Option<axeyum_ir::Rational> {
    match eval(arena, term, assignment) {
        Ok(Value::Real(r)) => Some(r),
        _ => None,
    }
}

/// The exact point lemma `(a = a0 ∧ b = b0) → r = a0·b0`.
fn point_lemma(
    arena: &mut TermArena,
    a: TermId,
    a0: axeyum_ir::Rational,
    b: TermId,
    b0: axeyum_ir::Rational,
    r: TermId,
    prod: axeyum_ir::Rational,
) -> Result<TermId, IrError> {
    let a0c = arena.real_const(a0);
    let b0c = arena.real_const(b0);
    let prodc = arena.real_const(prod);
    let a_eq = arena.eq(a, a0c)?;
    let b_eq = arena.eq(b, b0c)?;
    let r_eq = arena.eq(r, prodc)?;
    let prem = arena.and(a_eq, b_eq)?;
    let nprem = arena.not(prem)?;
    arena.or(nprem, r_eq)
}

/// The **sign and zero** lemmas about the product `r = a·b` — the cheap linear
/// core of [`product_lemmas`]. Each is a valid fact about real multiplication and,
/// crucially, a small disjunctive *linear* implication (`¬p ∨ q`): a handful per
/// product, with **no** `McCormick` envelopes and **no** sum-of-squares coupling. So
/// unlike the full relaxation they cannot blow up a single LRA/DPLL(T) solve, which
/// is why they can be applied even past the cross-product admission bound (see the
/// sign-refutation pre-check in [`check_with_nra_impl`]).
#[allow(clippy::similar_names)] // a_ge/a_le/b_ge/… mirror the sign-rule structure
fn sign_zero_lemmas(
    arena: &mut TermArena,
    a: TermId,
    b: TermId,
    r: TermId,
) -> Result<Vec<TermId>, IrError> {
    let zero = arena.real_const(axeyum_ir::Rational::integer(0));
    let a_ge = arena.real_ge(a, zero)?;
    let a_le = arena.real_le(a, zero)?;
    let b_ge = arena.real_ge(b, zero)?;
    let b_le = arena.real_le(b, zero)?;
    let r_ge = arena.real_ge(r, zero)?;
    let r_le = arena.real_le(r, zero)?;
    let a_z = arena.eq(a, zero)?;
    let b_z = arena.eq(b, zero)?;
    let r_z = arena.eq(r, zero)?;

    // implication p → q, as ¬p ∨ q.
    let imp = |arena: &mut TermArena, p: TermId, q: TermId| -> Result<TermId, IrError> {
        let np = arena.not(p)?;
        arena.or(np, q)
    };
    let mut out = Vec::new();
    // sign rules
    let pp = arena.and(a_ge, b_ge)?;
    out.push(imp(arena, pp, r_ge)?); // (a≥0 ∧ b≥0) → r≥0
    let nn = arena.and(a_le, b_le)?;
    out.push(imp(arena, nn, r_ge)?); // (a≤0 ∧ b≤0) → r≥0
    let pn = arena.and(a_ge, b_le)?;
    out.push(imp(arena, pn, r_le)?); // (a≥0 ∧ b≤0) → r≤0
    let np_ = arena.and(a_le, b_ge)?;
    out.push(imp(arena, np_, r_le)?); // (a≤0 ∧ b≥0) → r≤0
    // zero rule, both directions: r = 0 ⟺ a = 0 ∨ b = 0
    let either_z = arena.or(a_z, b_z)?;
    out.push(imp(arena, either_z, r_z)?);
    out.push(imp(arena, r_z, either_z)?);
    Ok(out)
}

/// Sound linear lemmas about the product `r = a·b`: the sign rules and the zero
/// rule ([`sign_zero_lemmas`]), plus threshold-1 monotonicity. All are valid facts
/// about real multiplication, so adding them keeps the abstraction a relaxation
/// (original models, with `r = a·b`, satisfy them) while making it strong enough to
/// decide sign-based nonlinear queries.
fn product_lemmas(
    arena: &mut TermArena,
    a: TermId,
    b: TermId,
    r: TermId,
) -> Result<Vec<TermId>, IrError> {
    // sign + zero rules (the cheap, blowup-free core).
    let mut out = sign_zero_lemmas(arena, a, b, r)?;
    // plus the threshold-1 monotonicity clauses (also small `¬p ∨ q` linear
    // implications; see `threshold_1_lemmas`).
    out.extend(threshold_1_lemmas(arena, a, b, r)?);
    Ok(out)
}

/// Threshold-1 monotonicity lemmas for the product `r = a·b` — the sound linear
/// implications relating `r` to its operands once a factor crosses `1` (grow) or
/// falls into `[0,1]` (shrink). Split out of [`product_lemmas`] so the
/// cross-product-cap pre-check ([`check_nonlinear_abstraction`]) can add them
/// *without* the `McCormick` envelopes / SOS coupling that make the full relaxation
/// OOM — they are the same cheap `¬p ∨ q` clause shape as the sign/zero rules.
///
/// Each is a valid fact about real multiplication, so the augmented system stays a
/// *relaxation* of the original (every real model with `r = a·b` satisfies them);
/// only an `unsat` of the relaxation is ever acted on, so no wrong verdict is
/// possible. They are what turns the chained abstraction of an n-ary product
/// (`a·b·c·d` → `r₀=a·b, r₁=r₀·c, r₂=r₁·d`) into a decidable refutation of e.g.
/// `a,b,c,d ≥ 1 ∧ a·b·c·d < 1` (`r₀ ≥ b ≥ 1 ⇒ r₁ ≥ c ≥ 1 ⇒ r₂ ≥ d ≥ 1`), the
/// `ones` benchmark — a chain the two-operand lemmas already express once applied
/// to every link.
///
/// Squares (`a == b`) return no clauses: for a square these reduce to `r ≥ x`,
/// which on an *unbounded* square makes the incremental-linearization refinement
/// chase a quadratically-escalating witness (and the exact-rational simplex would
/// overflow before the round bound). A square is already pinned by the sign rule
/// (`x² ≥ 0`), so it loses nothing here.
#[allow(clippy::similar_names)] // a_ge/a_le/b_ge/… mirror the sign-rule structure
fn threshold_1_lemmas(
    arena: &mut TermArena,
    a: TermId,
    b: TermId,
    r: TermId,
) -> Result<Vec<TermId>, IrError> {
    let mut out = Vec::new();
    if a == b {
        return Ok(out);
    }
    let imp = |arena: &mut TermArena, p: TermId, q: TermId| -> Result<TermId, IrError> {
        let np = arena.not(p)?;
        arena.or(np, q)
    };
    let zero = arena.real_const(axeyum_ir::Rational::integer(0));
    let a_ge = arena.real_ge(a, zero)?;
    let a_le = arena.real_le(a, zero)?;
    let b_ge = arena.real_ge(b, zero)?;
    let b_le = arena.real_le(b, zero)?;
    let one = arena.real_const(axeyum_ir::Rational::integer(1));
    let a_ge1 = arena.real_ge(a, one)?;
    let b_ge1 = arena.real_ge(b, one)?;
    let r_ge_b = arena.real_ge(r, b)?;
    let r_le_b = arena.real_le(r, b)?;
    let r_ge_a = arena.real_ge(r, a)?;
    let r_le_a = arena.real_le(r, a)?;
    let a1_bge = arena.and(a_ge1, b_ge)?;
    out.push(imp(arena, a1_bge, r_ge_b)?); // (a≥1 ∧ b≥0) → r≥b
    let a1_ble = arena.and(a_ge1, b_le)?;
    out.push(imp(arena, a1_ble, r_le_b)?); // (a≥1 ∧ b≤0) → r≤b
    let b1_age = arena.and(b_ge1, a_ge)?;
    out.push(imp(arena, b1_age, r_ge_a)?); // (b≥1 ∧ a≥0) → r≥a
    let b1_ale = arena.and(b_ge1, a_le)?;
    out.push(imp(arena, b1_ale, r_le_a)?); // (b≥1 ∧ a≤0) → r≤a

    // Shrinking at threshold 1: a factor in [0,1] moves the other operand toward 0
    // — e.g. 0≤a≤1 ∧ b≥0 ⇒ a·b ≤ 1·b = b. These need only *one* operand bounded
    // (a≤1), so they fire where the two-sided McCormick envelopes cannot, e.g.
    // `0≤x≤1 ∧ y≥0 ∧ x·y > y` (unsat: x·y ≤ y).
    let a_le1 = arena.real_le(a, one)?;
    let b_le1 = arena.real_le(b, one)?;
    let a01 = arena.and(a_ge, a_le1)?; // 0 ≤ a ≤ 1
    let b01 = arena.and(b_ge, b_le1)?; // 0 ≤ b ≤ 1
    let a01_bge = arena.and(a01, b_ge)?;
    out.push(imp(arena, a01_bge, r_le_b)?); // (0≤a≤1 ∧ b≥0) → r≤b
    let a01_ble = arena.and(a01, b_le)?;
    out.push(imp(arena, a01_ble, r_ge_b)?); // (0≤a≤1 ∧ b≤0) → r≥b
    let b01_age = arena.and(b01, a_ge)?;
    out.push(imp(arena, b01_age, r_le_a)?); // (0≤b≤1 ∧ a≥0) → r≤a
    let b01_ale = arena.and(b01, a_le)?;
    out.push(imp(arena, b01_ale, r_ge_a)?); // (0≤b≤1 ∧ a≤0) → r≥a
    Ok(out)
}

/// **Sum-of-squares lemmas** linking the abstracted products of a variable *pair*.
///
/// For operands `a`, `b` whose squares `a·a`, `b·b` and cross product `a·b` are all
/// abstracted (to result vars `r_aa`, `r_bb`, `r_ab`), the identities `(a−b)² ≥ 0`
/// and `(a+b)² ≥ 0` expand to two **sound linear facts over the abstraction vars**:
///
/// ```text
///   r_aa + r_bb − 2·r_ab ≥ 0     (from (a−b)² = a² − 2ab + b²)
///   r_aa + r_bb + 2·r_ab ≥ 0     (from (a+b)² = a² + 2ab + b²)
/// ```
///
/// They hold in *every* real model (`r_aa = a²`, etc.), so adding them keeps the
/// abstraction a relaxation — but they capture the cross-product coupling that
/// independent product abstraction throws away, so the LRA relaxation can now refute
/// AM–GM-class goals (`a²+b² ≥ 2ab`, the 2-variable Cauchy–Schwarz) that the
/// sign/monotonicity/McCormick lemmas leave `unknown`. The lemmas are over the
/// result vars already, so they need no operand→var remap.
fn sos_lemmas(
    arena: &mut TermArena,
    triples: &[(TermId, TermId, TermId)],
) -> Result<Vec<TermId>, IrError> {
    // square_of[x] = the result var abstracting x·x.
    let mut square_of: HashMap<TermId, TermId> = HashMap::new();
    for &(a, b, r) in triples {
        if a == b {
            square_of.insert(a, r);
        }
    }
    let zero = arena.real_const(axeyum_ir::Rational::integer(0));
    let mut out = Vec::new();
    for &(a, b, r_ab) in triples {
        if a == b {
            continue; // a square is its own operand; the SOS pair is a≠b
        }
        let (Some(&r_aa), Some(&r_bb)) = (square_of.get(&a), square_of.get(&b)) else {
            continue; // need both squares abstracted to state the identity
        };
        let sum = arena.real_add(r_aa, r_bb)?; // a² + b²
        let two_ab = arena.real_add(r_ab, r_ab)?; // 2·ab
        let diff_sq = arena.real_sub(sum, two_ab)?; // (a−b)²
        out.push(arena.real_ge(diff_sq, zero)?);
        let sum_sq = arena.real_add(sum, two_ab)?; // (a+b)²
        out.push(arena.real_ge(sum_sq, zero)?);
    }
    Ok(out)
}

/// The real constant a node denotes, if it is one.
fn as_real_const(arena: &TermArena, t: TermId) -> Option<axeyum_ir::Rational> {
    match arena.node(t) {
        TermNode::RealConst(r) => Some(*r),
        _ => None,
    }
}

// --- Interval bound-propagation refutation (the `ones` class) -----------------
//
// A cheap, SOUND, incomplete refutation: harvest each atom's polynomial interval
// from the linear variable bounds and refute any asserted comparison whose
// interval makes it always-false (e.g. `a,b,c,d ≥ 1 ⊢ a·b·c·d ≥ 1`, contradicting
// `a·b·c·d < 1`). Interval arithmetic is an OVER-approximation, so an
// "always-false" verdict is a genuine consequence — never a wrong `unsat`. Every
// unhandled operator / indeterminate (`0·∞`) / overflow declines to "no interval"
// (`None`), so the refutation only ever *adds* a sound `unsat`, never a verdict.

/// An extended-real endpoint: `−∞`, a finite rational, or `+∞`.
#[derive(Clone, Copy)]
enum Ext {
    NegInf,
    Fin(axeyum_ir::Rational),
    PosInf,
}

/// A closed real interval; `lo = None` is `−∞`, `hi = None` is `+∞`.
#[derive(Clone, Copy)]
struct Interval {
    lo: Option<axeyum_ir::Rational>,
    hi: Option<axeyum_ir::Rational>,
}

fn ext_cmp(x: Ext, y: Ext) -> Option<core::cmp::Ordering> {
    use core::cmp::Ordering::{Equal, Greater, Less};
    match (x, y) {
        (Ext::NegInf, Ext::NegInf) | (Ext::PosInf, Ext::PosInf) => Some(Equal),
        (Ext::NegInf, _) | (_, Ext::PosInf) => Some(Less),
        (Ext::PosInf, _) | (_, Ext::NegInf) => Some(Greater),
        (Ext::Fin(a), Ext::Fin(b)) => a.checked_cmp(&b),
    }
}

/// Product of two extended endpoints; `None` on the indeterminate `0·∞` or an
/// `i128` overflow (⇒ the caller declines to no interval — sound).
fn ext_mul(x: Ext, y: Ext) -> Option<Ext> {
    let zero = axeyum_ir::Rational::integer(0);
    let sign = |r: axeyum_ir::Rational| r.checked_cmp(&zero); // Some(Greater/Less/Equal)
    match (x, y) {
        (Ext::Fin(a), Ext::Fin(b)) => a.checked_mul(b).map(Ext::Fin),
        // 0·∞ is indeterminate — decline.
        (Ext::Fin(z), Ext::PosInf | Ext::NegInf) | (Ext::PosInf | Ext::NegInf, Ext::Fin(z))
            if z.is_zero() =>
        {
            None
        }
        (Ext::Fin(f), inf) | (inf, Ext::Fin(f)) => {
            let pos = matches!(sign(f)?, core::cmp::Ordering::Greater);
            Some(match (inf, pos) {
                (Ext::PosInf, true) | (Ext::NegInf, false) => Ext::PosInf,
                (Ext::PosInf, false) | (Ext::NegInf, true) => Ext::NegInf,
                _ => unreachable!("inf arm"),
            })
        }
        (Ext::PosInf, Ext::PosInf) | (Ext::NegInf, Ext::NegInf) => Some(Ext::PosInf),
        (Ext::PosInf, Ext::NegInf) | (Ext::NegInf, Ext::PosInf) => Some(Ext::NegInf),
    }
}

fn to_ext_lo(o: Option<axeyum_ir::Rational>) -> Ext {
    o.map_or(Ext::NegInf, Ext::Fin)
}
fn to_ext_hi(o: Option<axeyum_ir::Rational>) -> Ext {
    o.map_or(Ext::PosInf, Ext::Fin)
}
fn from_ext_lo(e: Ext) -> Option<axeyum_ir::Rational> {
    match e {
        Ext::Fin(r) => Some(r),
        _ => None, // ±∞ ⇒ unbounded
    }
}

/// `[a,b] · [c,d]` via the four corner products (min = lo, max = hi); `None` if
/// any corner is indeterminate/overflows or a pair cannot be ordered.
fn interval_mul(x: Interval, y: Interval) -> Option<Interval> {
    let corners = [
        ext_mul(to_ext_lo(x.lo), to_ext_lo(y.lo))?,
        ext_mul(to_ext_lo(x.lo), to_ext_hi(y.hi))?,
        ext_mul(to_ext_hi(x.hi), to_ext_lo(y.lo))?,
        ext_mul(to_ext_hi(x.hi), to_ext_hi(y.hi))?,
    ];
    let mut lo = corners[0];
    let mut hi = corners[0];
    for &c in &corners[1..] {
        if matches!(ext_cmp(c, lo)?, core::cmp::Ordering::Less) {
            lo = c;
        }
        if matches!(ext_cmp(c, hi)?, core::cmp::Ordering::Greater) {
            hi = c;
        }
    }
    Some(Interval {
        lo: from_ext_lo(lo),
        hi: from_ext_lo(hi),
    })
}

/// The interval of `t` under the linear variable bounds in `assertions`, or
/// `None` if any sub-term is outside the handled fragment (`+ - * neg` /
/// constants / bounded leaves). Depth-bounded so a pathological term declines.
#[allow(clippy::many_single_char_names)]
fn interval_of(
    arena: &TermArena,
    assertions: &[TermId],
    t: TermId,
    depth: u32,
) -> Option<Interval> {
    if depth > 24 {
        return None;
    }
    if let Some(c) = as_real_const(arena, t) {
        return Some(Interval {
            lo: Some(c),
            hi: Some(c),
        });
    }
    let TermNode::App { op, args } = arena.node(t) else {
        // A bare (symbol) leaf: use its asserted linear bounds.
        let (lo, hi) = extract_bounds(arena, assertions, t);
        return Some(Interval { lo, hi });
    };
    match (*op, &args[..]) {
        (Op::RealNeg, [a]) => {
            let ia = interval_of(arena, assertions, *a, depth + 1)?;
            // −[lo,hi] = [−hi, −lo].
            let neg = |o: Option<axeyum_ir::Rational>| -> Option<Option<axeyum_ir::Rational>> {
                match o {
                    None => Some(None),
                    Some(r) => axeyum_ir::Rational::integer(0).checked_sub(r).map(Some),
                }
            };
            Some(Interval {
                lo: neg(ia.hi)?,
                hi: neg(ia.lo)?,
            })
        }
        (Op::RealAdd, [a, b]) => {
            let ia = interval_of(arena, assertions, *a, depth + 1)?;
            let ib = interval_of(arena, assertions, *b, depth + 1)?;
            let add = |x: Option<axeyum_ir::Rational>, y: Option<axeyum_ir::Rational>| match (x, y)
            {
                (Some(p), Some(q)) => p.checked_add(q).map(Some),
                _ => Some(None), // unbounded end stays unbounded
            };
            Some(Interval {
                lo: add(ia.lo, ib.lo)?,
                hi: add(ia.hi, ib.hi)?,
            })
        }
        (Op::RealSub, [a, b]) => {
            let ia = interval_of(arena, assertions, *a, depth + 1)?;
            let ib = interval_of(arena, assertions, *b, depth + 1)?;
            // [la,ha] − [lb,hb] = [la − hb, ha − lb].
            let sub = |x: Option<axeyum_ir::Rational>, y: Option<axeyum_ir::Rational>| match (x, y)
            {
                (Some(p), Some(q)) => p.checked_sub(q).map(Some),
                _ => Some(None),
            };
            Some(Interval {
                lo: sub(ia.lo, ib.hi)?,
                hi: sub(ia.hi, ib.lo)?,
            })
        }
        (Op::RealMul, [a, b]) => {
            let ia = interval_of(arena, assertions, *a, depth + 1)?;
            let ib = interval_of(arena, assertions, *b, depth + 1)?;
            interval_mul(ia, ib)
        }
        _ => {
            // Unhandled op (RealDiv, …): fall back to any direct linear bound.
            let (lo, hi) = extract_bounds(arena, assertions, t);
            Some(Interval { lo, hi })
        }
    }
}

/// `true` if the asserted comparison `lhs ⋈ rhs` is unsatisfiable for EVERY value
/// in the operands' intervals (so the whole conjunction is `unsat`). Compares
/// only FINITE endpoints; an unbounded end is inconclusive (returns `false`).
#[allow(clippy::many_single_char_names)]
fn atom_interval_infeasible(
    arena: &TermArena,
    assertions: &[TermId],
    op: Op,
    l: TermId,
    r: TermId,
) -> bool {
    use core::cmp::Ordering::{Equal, Greater, Less};
    let (Some(il), Some(ir)) = (
        interval_of(arena, assertions, l, 0),
        interval_of(arena, assertions, r, 0),
    ) else {
        return false;
    };
    // `x ⋈ y` for two finite endpoints; unbounded (`None`) end ⇒ `false`.
    let rel = |a: &Option<axeyum_ir::Rational>,
               b: &Option<axeyum_ir::Rational>,
               want: &[core::cmp::Ordering]| match (a, b) {
        (Some(x), Some(y)) => x.checked_cmp(y).is_some_and(|o| want.contains(&o)),
        _ => false,
    };
    match op {
        // `l < r` false ∀ ⟺ min(l) ≥ max(r).
        Op::RealLt => rel(&il.lo, &ir.hi, &[Greater, Equal]),
        // `l ≤ r` false ∀ ⟺ min(l) > max(r).
        Op::RealLe => rel(&il.lo, &ir.hi, &[Greater]),
        // `l > r` false ∀ ⟺ max(l) ≤ min(r).
        Op::RealGt => rel(&il.hi, &ir.lo, &[Less, Equal]),
        // `l ≥ r` false ∀ ⟺ max(l) < min(r).
        Op::RealGe => rel(&il.hi, &ir.lo, &[Less]),
        _ => false,
    }
}

/// Interval bound-propagation refutation: `unsat` if any single asserted
/// comparison is interval-infeasible under the linear variable bounds. Sound
/// (interval over-approximation) and incomplete (declines otherwise).
fn interval_refutation(arena: &TermArena, assertions: &[TermId]) -> bool {
    for &asrt in assertions {
        let TermNode::App { op, args } = arena.node(asrt) else {
            continue;
        };
        if let [l, r] = &args[..]
            && matches!(op, Op::RealLt | Op::RealLe | Op::RealGt | Op::RealGe)
            && atom_interval_infeasible(arena, assertions, *op, *l, *r)
        {
            return true;
        }
    }
    false
}

/// Tightest constant lower/upper bounds on `t` read off the **top-level**
/// assertions (each of which holds unconditionally), from the direct comparison
/// forms `t ≤ c`, `c ≤ t`, `t ≥ c`, `c ≥ t` (strict variants give the same
/// non-strict bound — sound, slightly loose) and `t = c`. Returns `(lower,
/// upper)`, each `None` if unbounded. Only syntactic operand-vs-constant bounds
/// are recognised; that is enough for the common bounded-variable case and keeps
/// every bound sound.
fn extract_bounds(
    arena: &TermArena,
    assertions: &[TermId],
    t: TermId,
) -> (Option<axeyum_ir::Rational>, Option<axeyum_ir::Rational>) {
    let mut lo: Option<axeyum_ir::Rational> = None;
    let mut hi: Option<axeyum_ir::Rational> = None;
    // Overflow-safe tightening: if comparing two constants cross-multiplies out of
    // `i128` range, keep the existing bound (only loses tightness — still sound,
    // never a wrong verdict, and `Ord` would otherwise panic).
    let mut see_lo = |c: axeyum_ir::Rational| {
        lo = Some(
            lo.map_or(c, |x: axeyum_ir::Rational| match x.checked_cmp(&c) {
                Some(core::cmp::Ordering::Less) => c,
                _ => x,
            }),
        );
    };
    let mut see_hi = |c: axeyum_ir::Rational| {
        hi = Some(
            hi.map_or(c, |x: axeyum_ir::Rational| match x.checked_cmp(&c) {
                Some(core::cmp::Ordering::Greater) => c,
                _ => x,
            }),
        );
    };
    for &asrt in assertions {
        let TermNode::App { op, args } = arena.node(asrt) else {
            continue;
        };
        if args.len() != 2 {
            continue;
        }
        let (op, l, r) = (*op, args[0], args[1]);
        let (lc, rc) = (as_real_const(arena, l), as_real_const(arena, r));
        match op {
            Op::RealLe | Op::RealLt => {
                if l == t
                    && let Some(c) = rc
                {
                    see_hi(c); // t ≤ c
                }
                if r == t
                    && let Some(c) = lc
                {
                    see_lo(c); // c ≤ t
                }
            }
            Op::RealGe | Op::RealGt => {
                if l == t
                    && let Some(c) = rc
                {
                    see_lo(c); // t ≥ c
                }
                if r == t
                    && let Some(c) = lc
                {
                    see_hi(c); // c ≥ t
                }
            }
            Op::Eq => {
                if l == t
                    && let Some(c) = rc
                {
                    see_lo(c);
                    see_hi(c);
                }
                if r == t
                    && let Some(c) = lc
                {
                    see_lo(c);
                    see_hi(c);
                }
            }
            _ => {}
        }
    }
    (lo, hi)
}

/// Whether a candidate value's magnitude is large enough that feeding it to the
/// exact-rational simplex risks an `i128` overflow (the simplex cross-multiplies,
/// so even sub-`i128` coefficients can blow up when combined). The bound `2^31` is
/// far below `√i128::MAX ≈ 2^63`, leaving ample headroom; a value past it is left
/// to `unknown` instead of being refined.
fn too_large_to_refine(q: axeyum_ir::Rational) -> bool {
    const REFINE_BOUND: u128 = 1 << 31;
    q.numerator().unsigned_abs() > REFINE_BOUND || q.denominator().unsigned_abs() > REFINE_BOUND
}

/// Exact rational product, `None` on i128 overflow.
fn rat_mul(p: axeyum_ir::Rational, q: axeyum_ir::Rational) -> Option<axeyum_ir::Rational> {
    let num = p.numerator().checked_mul(q.numerator())?;
    let den = p.denominator().checked_mul(q.denominator())?;
    Some(axeyum_ir::Rational::new(num, den))
}

/// The four `McCormick` envelope inequalities for the product `r = a*b`, given
/// `a` in `[a_lo, a_hi]` and `b` in `[b_lo, b_hi]` (all valid for any such
/// operands): the two lower bounds use the matching corner products and the two
/// upper bounds use the opposite corners. Any inequality whose constant term
/// overflows the `i128` rational is skipped.
#[allow(clippy::similar_names, clippy::too_many_arguments)]
fn mccormick_lemmas(
    arena: &mut TermArena,
    a: TermId,
    b: TermId,
    a_lo: axeyum_ir::Rational,
    a_hi: axeyum_ir::Rational,
    b_lo: axeyum_ir::Rational,
    b_hi: axeyum_ir::Rational,
    r: TermId,
) -> Result<Vec<TermId>, IrError> {
    // term for `k·t`
    fn scaled(arena: &mut TermArena, k: axeyum_ir::Rational, t: TermId) -> Result<TermId, IrError> {
        let kc = arena.real_const(k);
        arena.real_mul(kc, t)
    }
    // rhs = ka·b + kb·a − const, then compare r against it (ge = `≥`, else `≤`).
    let build = |arena: &mut TermArena,
                 ka: axeyum_ir::Rational,
                 kb: axeyum_ir::Rational,
                 ge: bool|
     -> Result<Option<TermId>, IrError> {
        let Some(cst) = rat_mul(ka, kb) else {
            return Ok(None); // constant term overflowed; skip this inequality
        };
        let t1 = scaled(arena, ka, b)?;
        let t2 = scaled(arena, kb, a)?;
        let sum = arena.real_add(t1, t2)?;
        let cc = arena.real_const(cst);
        let rhs = arena.real_sub(sum, cc)?;
        let lemma = if ge {
            arena.real_ge(r, rhs)?
        } else {
            arena.real_le(r, rhs)?
        };
        Ok(Some(lemma))
    };

    let mut out = Vec::new();
    if let Some(l) = build(arena, a_lo, b_lo, true)? {
        out.push(l);
    }
    if let Some(l) = build(arena, a_hi, b_hi, true)? {
        out.push(l);
    }
    if let Some(l) = build(arena, a_hi, b_lo, false)? {
        out.push(l);
    }
    if let Some(l) = build(arena, a_lo, b_hi, false)? {
        out.push(l);
    }
    Ok(out)
}

/// Collects every `RealMul` subterm whose operands are both non-constant (a
/// genuinely nonlinear product; `const · term` is linear and left alone).
fn nonlinear_products(arena: &TermArena, roots: &[TermId]) -> BTreeSet<TermId> {
    let mut products = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let mut stack: Vec<TermId> = roots.to_vec();
    while let Some(term) = stack.pop() {
        if !seen.insert(term) {
            continue;
        }
        let TermNode::App { op, args } = arena.node(term) else {
            continue;
        };
        let op = *op;
        let args = args.clone();
        if op == Op::RealMul && args.len() == 2 {
            let a_const = is_numeric_real_constant(arena, args[0]);
            let b_const = is_numeric_real_constant(arena, args[1]);
            if !a_const && !b_const {
                products.insert(term);
            }
        }
        stack.extend(args.iter().copied());
    }
    products
}

/// Whether any reachable term contains real division. Division is handled by
/// the NRA elimination path even when its divisor is a numeric constant, so it
/// must not take the pure-LRA shortcut used for product-free formulas.
fn contains_real_div(arena: &TermArena, roots: &[TermId]) -> bool {
    let mut seen = BTreeSet::new();
    let mut stack = roots.to_vec();
    while let Some(term) = stack.pop() {
        if !seen.insert(term) {
            continue;
        }
        let TermNode::App { op, args } = arena.node(term) else {
            continue;
        };
        if *op == Op::RealDiv {
            return true;
        }
        stack.extend(args.iter().copied());
    }
    false
}

/// Whether `term` is a syntactic exact numeric constant in a real expression.
/// SMT-LIB numerals can arrive as `IntToReal(IntConst(_))`; treating that shape
/// as a variable would misclassify ordinary scalar multiplication as nonlinear.
pub(crate) fn is_numeric_real_constant(arena: &TermArena, term: TermId) -> bool {
    match arena.node(term) {
        TermNode::RealConst(_) | TermNode::IntConst(_) => true,
        TermNode::App { op, args }
            if args.len() == 1 && matches!(op, Op::RealNeg | Op::IntNeg | Op::IntToReal) =>
        {
            is_numeric_real_constant(arena, args[0])
        }
        _ => false,
    }
}


#[cfg(test)]
mod witness_tests {
    use super::*;

    #[test]
    fn shared_conjuncts_keep_their_score_and_only_touch_dependent_coordinates() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Real).unwrap();
        let y = arena.declare("y", Sort::Real).unwrap();
        let a = arena.var(x);
        let b = arena.var(y);
        let zero = arena.real_const(Rational::integer(0));
        let pos = arena.real_gt(a, zero).unwrap();
        let neg = arena.real_lt(b, zero).unwrap();
        let mut shared = pos;
        for _ in 0..28 {
            shared = arena.and(shared, shared).unwrap();
        }
        let roots = [shared, pos, neg];
        let terms = coordinate_terms(&arena, &roots, None).unwrap();
        assert_eq!(terms[&x], [(pos, (1 << 28) + 1)]);
        assert_eq!(terms[&y], [(neg, 1)]);
        assert!(coordinate_terms(&arena, &roots, Some(Instant::now())).is_none());
        assert!(sat_witness_probe(&arena, &[pos], Some(Instant::now())).is_none());
        assert!(matches!(sat_witness_probe(&arena, &[pos], None), Some(CheckResult::Sat(_))));
    }
}
