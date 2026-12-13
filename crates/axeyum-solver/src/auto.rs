//! Unified solver front door: [`solve`] decides any supported query, and
//! [`check_auto`] the quantifier-free fragment, by routing on theory features.
//!
//! Engines:
//!
//! - the **bit-blasting composition** ([`crate::check_with_all_theories`]) for
//!   Bool, bit-vectors, arrays, uninterpreted functions, and bounded integers —
//!   it handles arbitrary Boolean structure natively, since `or`/`ite`/… lower
//!   straight to CNF;
//! - the **lazy-SMT / DPLL(T)** loop ([`crate::check_with_lra_dpll`]) for linear
//!   real arithmetic, which also drives a *complete combination* of reals with
//!   the bit-blasted theories: reals share no sort with them, so the only
//!   coupling is propositional and the loop's case split suffices (no
//!   interface-equality propagation);
//! - **quantifiers** ([`check_with_quantifiers`] finite-domain expansion, with a
//!   sound [`prove_unsat_by_instantiation`] fallback for infinite domains),
//!   chained by [`solve`].
//!
//! Every `sat` is replayed through the ground evaluator against the original
//! query, so no routing or combination step can yield an unsound `sat`.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use axeyum_ir::{
    ArraySortKey, Assignment, FuncId, Op, Rational, Sort, SymbolId, TermArena, TermId, TermNode,
    Value, eval,
};
use axeyum_rewrite::{
    ModelReconstructionTrail, QuantExpandError, build_app, canonicalize_terms, expand_quantifiers,
    instantiate_universals, instantiate_with_triggers, replace_subterms,
};

use crate::backend::{CheckResult, SolverConfig, SolverError, UnknownKind, UnknownReason};
use crate::cas_poly::CasOutcome;
use crate::combined::check_with_all_theories;
use crate::dpll_lia::{check_with_arith_dpll, check_with_lia_dpll};
use crate::lia::DEFAULT_INT_WIDTH;
use crate::lra::{check_with_lia_simplex_within, check_with_lra};
use crate::model::Model;
use crate::qinst_egraph::prove_quantified_unsat_via_egraph;
use crate::quant_guarded_int::{expand_guarded_int_universals, skolemize_positive_existentials};
use crate::route_trace;
use crate::route_trace::{
    Budget, DeclineReason, Recorder, RouteTrace, UnsupportedDetail, Verdict, VerifierRejected,
    with_recorder,
};
use crate::sat_bv_backend::SatBvBackend;

// Native uses the std clock; wasm uses the `web_time` drop-in (ADR-0017).
#[cfg(not(target_arch = "wasm32"))]
use std::time::{Duration, Instant};
#[cfg(target_arch = "wasm32")]
use web_time::{Duration, Instant};

/// **Typed route ownership** (ADR-2100): whether a rung's non-decision stops the
/// ladder is a declaration on the route, not the error variant a function
/// happened to return.
///
/// # The bug this closes, five times over
///
/// A rung of [`check_auto_dispatch_inner`] has two ways to not decide:
/// `Err(SolverError::Unsupported(_))` means "not mine, keep going" and
/// `Ok(CheckResult::Unknown(_))` means "mine, tried, failed, stop". The
/// distinction is right. **It was decided per call site by which variant a
/// function returned**, with nothing checking the sites against each other, and
/// the same defect shipped five times: ADR-1927, ADR-1966, ADR-1980, ADR-2030,
/// ADR-2065.
///
/// # The rule, stated once
///
/// | the route's answer | it owns every construct in the query | it does not |
/// |---|---|---|
/// | `Sat` / `Unsat` | decides | decides |
/// | `Unknown` | terminal — the ladder stops | **decline** — the ladder continues |
/// | `Err(Unsupported)` | **reported inconsistency** | **decline** — the ladder continues |
///
/// "Owns every construct in the query" is `query ⊆ route.owns()`: only a route
/// that can in principle handle the whole fragment gets to say "mine, tried,
/// failed". A route that cannot is not entitled to end the search on behalf of
/// a route below that can.
///
/// This subsumes ADR-2065's `hand_back_unless_refuted`, which was this rule
/// hand-written for one rung. That helper's own doc comment says why it had to
/// be narrow:
///
/// > The obvious repairs … all require this route to reason about what OTHER
/// > routes can do, which it cannot do soundly and which would need re-deciding
/// > every time the ladder changes.
///
/// A declaration consulted **by the ladder** needs no route to know anything
/// about any other route, which is the whole difference.
///
/// # Soundness
///
/// Structural, not argued — the same argument ADR-1927 and ADR-1966 make.
/// Declining can only lose completeness: the ladder continues with the ORIGINAL
/// assertions, the arena is append-only during solving, and every rung it
/// reaches applies its own discipline (a `sat` is still replay-checked against
/// the original assertions at the front door; an `unsat` still comes from an
/// equisatisfiable reduction). The risk in the other direction — that running
/// more rungs manufactures a wrong `unsat` — is what the interleaved A/B's flip
/// column and the `:status` cross-check exclude.
///
/// The cost is real and is NOT confined to the queries whose refusal it
/// converts: ADR-1966's `UFLIA` control, chosen because nothing in it could
/// trigger the guard, still lost one file reproducibly because a route the
/// ladder now reaches ate the budget the deciding route needed.
pub(crate) mod route_ownership {
    use std::fmt;

    /// One class of query construct.
    ///
    /// Exactly the [`super::Features`] flags, so the declaration is stated in
    /// the same vocabulary the rung gates already use and can be checked
    /// against them.
    ///
    /// Two flags are deliberately **not** classes:
    ///
    /// - `has_bitblast` is a derived disjunction of four others, not an
    ///   independent construct. A class for it would let a route claim
    ///   ownership of `Int` by claiming `BitBlast`.
    /// - `Bool` is not a construct at all here: every route owns Boolean
    ///   structure, and a class every route declares distinguishes nothing.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
    pub(crate) enum Construct {
        /// `Sort::Real` appears (`has_real`).
        Real,
        /// `Sort::Int` appears (`has_int`).
        Int,
        /// A bit-vector, rounding-mode or float sort appears (`has_bv_or_float`).
        BvOrFloat,
        /// A datatype sort or a constructor/selector/tester op appears
        /// (`has_datatype`, ADR-0022).
        Datatype,
        /// An uninterpreted-function application appears (`has_function`).
        Function,
        /// A term of a declared uninterpreted carrier sort appears
        /// (`has_uninterpreted_sort`).
        UninterpretedSort,
        /// An array-sorted term appears (`has_array`).
        Array,
        /// An array whose index or element sort is not a bit-vector
        /// (`has_non_bv_array`).
        NonBvArray,
        /// An array whose index or element sort is outside exact Bool/BitVec
        /// theory (`has_non_bool_bv_array`).
        NonBoolBvArray,
        /// An array with a NESTED array component (`has_nested_array`,
        /// ADR-1955/ADR-1965). Owned by nobody: `Sort::array_sorts` returns
        /// `None` for such a sort, so every array route that predates nesting
        /// already refuses one, and declaring it unowned is what makes that
        /// refusal a named decline rather than an accident of a helper
        /// returning `None`.
        NestedArray,
        /// An integer constant outside the `i128` reference range
        /// (`has_wide_int`, ADR-1702 slice 2). Owned by nobody: the opt-in is
        /// per-route and nothing has opted in, which is exactly what
        /// `super::wide_int_admission` already says.
        WideInt,
    }

    impl Construct {
        /// Every class, for a test that derives its population from the
        /// authority rather than from a maintainer's memory.
        pub(crate) const ALL: &'static [Self] = &[
            Self::Real,
            Self::Int,
            Self::BvOrFloat,
            Self::Datatype,
            Self::Function,
            Self::UninterpretedSort,
            Self::Array,
            Self::NonBvArray,
            Self::NonBoolBvArray,
            Self::NestedArray,
            Self::WideInt,
        ];

        /// This class's bit in a [`ConstructSet`].
        const fn bit(self) -> u16 {
            1u16 << (self as u16)
        }

        /// A stable, matchable key. **Exhaustive, so a new class does not
        /// compile until it is named here** (ADR-2060's method).
        pub(crate) const fn name(self) -> &'static str {
            match self {
                Self::Real => "Real",
                Self::Int => "Int",
                Self::BvOrFloat => "BvOrFloat",
                Self::Datatype => "Datatype",
                Self::Function => "Function",
                Self::UninterpretedSort => "UninterpretedSort",
                Self::Array => "Array",
                Self::NonBvArray => "NonBvArray",
                Self::NonBoolBvArray => "NonBoolBvArray",
                Self::NestedArray => "NestedArray",
                Self::WideInt => "WideInt",
            }
        }

        /// The `Features` field this class reads, so a test can check the
        /// declaration against the scan rather than against a comment.
        ///
        /// Test-only: nothing at run time needs the field NAME, only the flag's
        /// value, which `Features::constructs` already reads directly. Leaving
        /// it in the shipped build would be a `&'static str` table with no
        /// consumer -- the un-failable-checker shape one level down.
        #[cfg(test)]
        pub(crate) const fn feature_field(self) -> &'static str {
            match self {
                Self::Real => "has_real",
                Self::Int => "has_int",
                Self::BvOrFloat => "has_bv_or_float",
                Self::Datatype => "has_datatype",
                Self::Function => "has_function",
                Self::UninterpretedSort => "has_uninterpreted_sort",
                Self::Array => "has_array",
                Self::NonBvArray => "has_non_bv_array",
                Self::NonBoolBvArray => "has_non_bool_bv_array",
                Self::NestedArray => "has_nested_array",
                Self::WideInt => "has_wide_int",
            }
        }
    }

    /// A set of [`Construct`]s, as a bitset so the subset test the ladder runs
    /// on every non-decision is one instruction.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
    pub(crate) struct ConstructSet(u16);

    impl ConstructSet {
        /// The empty set — what a query with no theory construct at all (pure
        /// Boolean structure) scans to, and what every route trivially owns.
        pub(crate) const EMPTY: Self = Self(0);

        /// **Every** class — the set a query is assumed to carry when the
        /// feature scan could not run (ADR-2103).
        ///
        /// Nothing owns this, so every non-decision settled against it is a
        /// DECLINE. That is the conservative direction and the only one that is
        /// safe: an unknown query assumed empty would be owned by every route
        /// and could end the ladder on a fragment no route had looked at.
        ///
        /// Spelled out rather than `Self(u16::MAX)`, which would set bits no
        /// class occupies and make `Display` and `iter` disagree with the
        /// bitset. `construct_set_every_is_the_fold_of_every_class` derives it
        /// from [`Construct::ALL`] rather than trusting this list.
        pub(crate) const EVERY: Self = Self::EMPTY
            .with(Construct::Real)
            .with(Construct::Int)
            .with(Construct::BvOrFloat)
            .with(Construct::Datatype)
            .with(Construct::Function)
            .with(Construct::UninterpretedSort)
            .with(Construct::Array)
            .with(Construct::NonBvArray)
            .with(Construct::NonBoolBvArray)
            .with(Construct::NestedArray)
            .with(Construct::WideInt);

        /// Adds one class. `const` so a route's declaration is a constant
        /// expression and cannot do work at dispatch time.
        pub(crate) const fn with(self, class: Construct) -> Self {
            Self(self.0 | class.bit())
        }

        /// Whether `class` is in this set.
        pub(crate) const fn contains(self, class: Construct) -> bool {
            self.0 & class.bit() != 0
        }

        /// **The ownership test**, in the form the ladder needs it: the
        /// constructs in `self` that `owned` does not cover.
        ///
        /// Empty means the route is complete for this query's fragment and is
        /// entitled to end the ladder on it. Non-empty is both the answer and
        /// the witness the decline records, so the trail says WHY the route
        /// could not stop the ladder rather than only that it did not. A bare
        /// `subset_of` predicate was written first and deleted: it answers the
        /// question and throws away the reason, and a decline whose reason is
        /// "the rule said so" is one a reader cannot check.
        pub(crate) const fn not_covered_by(self, owned: Self) -> Self {
            Self(self.0 & !owned.0)
        }

        /// Iterates in [`Construct::ALL`] order. Deterministic, because this is
        /// rendered into a route trail and iteration order is a public API
        /// promise here.
        pub(crate) fn iter(self) -> impl Iterator<Item = Construct> {
            Construct::ALL
                .iter()
                .copied()
                .filter(move |&class| self.contains(class))
        }

        /// Whether the set is empty.
        pub(crate) const fn is_empty(self) -> bool {
            self.0 == 0
        }
    }

    /// The wire form of a construct set: `Int|Real`, or `none` when empty —
    /// the outcome ledger's `features` column (ADR-2102) and, since ADR-2105,
    /// [`super::route_trace::RouteTrace::features`].
    ///
    /// # History: a process-global, replaced
    ///
    /// ADR-2102 recorded this scan's result in a process-global `static
    /// AtomicU32` (since removed; first writer wins by compare-exchange)
    /// because at the time there was no other route from deep inside the
    /// dispatcher back to a caller who could print it. ADR-2105 replaced that
    /// global: every dispatch call already threads a
    /// [`super::route_trace::Recorder`], so the caller
    /// (`check_auto_dispatch_inner`) now hands this rendering straight to
    /// [`super::route_trace::RouteTrace::record_features`] — which is `None`
    /// (a no-op) for exactly the calls the global's own doc comment used to
    /// worry about overwriting it: a NESTED sub-solve (`check_auto` under an
    /// armed `NestedDispatchGuard`, or under an already-outermost dispatch)
    /// never has a trace to write to at all, so first-writer-wins is now
    /// almost always a property of the call graph rather than of an atomic —
    /// [`RouteTrace::absorb`](super::route_trace::RouteTrace::absorb) still
    /// carries the same rule for the one case that remains: a SECOND
    /// genuinely-outermost dispatch sharing one thread's attribution (the
    /// front door's post-dispatch second chances).
    ///
    /// # What this is NOT, said precisely
    ///
    /// It is **not** "the file's features" and the name deliberately does not
    /// claim to be. On a quantifier-free file the first scan IS the file's
    /// query and the two coincide. On a QUANTIFIED file, `check_with_quantifiers`
    /// runs first and the quantifier-free ladder is only ever reached by a
    /// SUB-SOLVE — so what gets recorded is the fragment that sub-solve was
    /// handed, which can legitimately be the empty set where the file is full of
    /// arrays and reals. Measured on this lane's own `AUFLIRA` A/B: six of
    /// twenty arm-B rows record `none`.
    ///
    /// A top-level scan does not exist to record instead, and inventing one
    /// would mean running `Features::scan_within` on every query for the
    /// benefit of a telemetry column.
    pub(crate) fn render_query_constructs(set: ConstructSet) -> String {
        if set.is_empty() {
            return "none".to_owned();
        }
        set.iter()
            .map(Construct::name)
            .collect::<Vec<_>>()
            .join("|")
    }

    impl fmt::Display for ConstructSet {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            if self.is_empty() {
                return f.write_str("{}");
            }
            f.write_str("{")?;
            for (i, class) in self.iter().enumerate() {
                if i > 0 {
                    f.write_str(", ")?;
                }
                f.write_str(class.name())?;
            }
            f.write_str("}")
        }
    }

    /// Builds a [`ConstructSet`] from a list of classes, as a `const`
    /// expression.
    macro_rules! constructs {
        () => { ConstructSet::EMPTY };
        ($($class:ident),+ $(,)?) => {
            ConstructSet::EMPTY $(.with(Construct::$class))+
        };
    }

    /// A rung of the quantifier-free dispatch ladder
    /// ([`super::check_auto_dispatch_inner`]).
    ///
    /// # Why an enum and not the `&'static str` labels
    ///
    /// The labels are the route-trail vocabulary and stay byte-identical —
    /// [`Self::label`] is the only place they are spelled. What the enum buys
    /// is the **payload** ADR-2060's method needs: the ladder's funnel takes a
    /// `DispatchRoute` rather than a `&str`, so every call site is a type error
    /// until it names a variant, and [`Self::owns`] is an exhaustive `match`,
    /// so a rung added without an ownership declaration does not compile.
    ///
    /// # Its boundary with [`crate::route_trace::Route`] (ADR-2101)
    ///
    /// The two enums **partition** the trail's vocabulary; they do not overlap,
    /// and `every_dispatch_label_is_outside_the_declared_route_enum` checks that
    /// rather than assuming it. ADR-2101 typed the `fd:` front-door stages and
    /// the `q:` quantified rungs — the labels that were already declared as
    /// `pub const` and so had an authority to derive an enum from — and said in
    /// its own words why it stopped there:
    ///
    /// > The dispatch ladder's own rung labels (`"qf-bv"`, `"lia-dpll"`, …) are
    /// > string literals at their call sites inside `auto.rs`, not declared
    /// > constants, so there is no authority to derive an enum from; **typing
    /// > them is the ownership work (Phase 1)**, not this.
    ///
    /// This is that half. `Route::from_wire` returns `None` for every label
    /// here, by design and by test.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
    pub(crate) enum DispatchRoute {
        /// Read-over-construct folding plus the residual decision (ADR-0022
        /// step A).
        DatatypeElim,
        /// Eager tag/field expansion (ADR-0022 step B).
        DatatypeNative,
        /// Combined linear integer + real arithmetic through the lazy-SMT loop.
        LiraDpll,
        /// Eager Ackermann reduction of UF applications feeding the NRA decider.
        UfNra,
        /// The linear-abstraction nonlinear-real relaxation.
        Nra,
        /// The over-bound UF + arithmetic lazy/CEGAR probe run before the LIA
        /// routes.
        UfArithOverboundProbe,
        /// The complete blast of the linear-over-`bv2nat` integer fragment.
        Bv2NatBlast,
        /// The exact integer refuters (`bv2nat` range, div/mod elimination,
        /// simplex, Diophantine).
        IntLinearRefuters,
        /// The uninterpreted-function ladder (pigeonhole, e-graph EUF, the
        /// eager/online UF + arithmetic combination, the UFBV routes).
        UfRoutes,
        /// The online CDCL(T) array + bit-vector search.
        AbvOnlineCdclt,
        /// The lazy read-over-write / extensionality array ladder.
        ArrayFastPath,
        /// The bit-blasting composition, the ladder's tail.
        QfBv,
    }

    impl DispatchRoute {
        /// Every rung this declaration covers, for a test that derives its
        /// population from the authority.
        ///
        /// Test-only. At run time the ladder names each rung at its own call
        /// site; a list of all of them is what a TEST needs so it does not carry
        /// a literal of its own. `size-ceiling.py` reads the same population out
        /// of the source text rather than through this constant, for the same
        /// reason.
        #[cfg(test)]
        pub(crate) const ALL: &'static [Self] = &[
            Self::DatatypeElim,
            Self::DatatypeNative,
            Self::LiraDpll,
            Self::UfNra,
            Self::Nra,
            Self::UfArithOverboundProbe,
            Self::Bv2NatBlast,
            Self::IntLinearRefuters,
            Self::UfRoutes,
            Self::AbvOnlineCdclt,
            Self::ArrayFastPath,
            Self::QfBv,
        ];

        /// The route-trail label. **Byte-identical to the string literals these
        /// rungs recorded before ADR-2100**, because every committed census,
        /// board and suite reads them.
        pub(crate) const fn label(self) -> &'static str {
            match self {
                Self::DatatypeElim => "datatype-elim",
                Self::DatatypeNative => "datatype-native",
                Self::LiraDpll => "lira-dpll",
                Self::UfNra => "uf-nra",
                Self::Nra => "nra",
                Self::UfArithOverboundProbe => "uf-arith-overbound-probe",
                Self::Bv2NatBlast => "bv2nat-blast",
                Self::IntLinearRefuters => "int-linear-refuters",
                Self::UfRoutes => "uf-routes",
                Self::AbvOnlineCdclt => "abv-online-cdclt",
                Self::ArrayFastPath => "array-fast-path",
                Self::QfBv => "qf-bv",
            }
        }

        /// **The declaration.** The construct classes this route owns.
        ///
        /// # Derived, not invented
        ///
        /// Almost every rung already opens with a `Features` conjunction that
        /// returns `Ok(None)`; that conjunction IS the statement of what the
        /// route refuses, and the owned set is its complement.
        /// `super::dispatch_uf_nra` is the worked example:
        ///
        /// ```text
        /// if !features.has_real || !features.has_function
        ///     || features.has_int || features.has_array
        ///     || features.has_datatype || features.has_uninterpreted_sort
        /// { return Ok(None); }
        /// ```
        ///
        /// so `UfNra` owns exactly `{Real, Function}`. Deriving rather than
        /// inventing is what keeps the declaration from becoming a second thing
        /// that drifts, and
        /// `super::tests::every_routes_ownership_matches_its_gate` re-derives
        /// the gate conjunctions from this file's own source text rather than
        /// carrying a literal list.
        ///
        /// # What "owns" means, and what it does not
        ///
        /// It is a claim about the route's **fragment**, not about its power: a
        /// route that owns `{Int}` is saying "an integer query is mine to fail
        /// at", not "I decide every integer query". A route that owns a
        /// construct may still return `Unknown`, and that `Unknown` is then the
        /// ladder's answer — which is the point of the distinction.
        ///
        /// Being conservative here is SAFE in exactly one direction. Declaring
        /// too LITTLE makes a route decline where it used to stop the ladder:
        /// more routes run, which can cost budget but can never lose soundness.
        /// Declaring too MUCH lets a route end the search on a fragment it
        /// cannot handle, which is the defect this module exists to close. When
        /// a gate is ambiguous, declare less.
        // Several arms COINCIDE today and are kept apart on purpose: each is a
        // statement about one rung's own gate, derived independently from that
        // gate. Merging `UfNra` with `Nra` because both read `{Real, Function}`
        // would make one rung's declaration move when the other's gate changes,
        // which is the coupling this table exists to remove.
        #[allow(clippy::match_same_arms)]
        pub(crate) const fn owns(self) -> ConstructSet {
            match self {
                // `datatype_elim` folds read-over-construct and hands the
                // residual to the ordinary dispatch, so its fragment is
                // "datatypes over whatever the residual carries". It does not
                // reach arrays: `check_with_datatype_elimination` refuses a
                // datatype-sorted array component, and the array ladder below
                // owns those.
                Self::DatatypeElim => {
                    constructs![Datatype, Int, Real, BvOrFloat, Function, UninterpretedSort,]
                }
                // The eager tag/field expansion. Its four ADR-0022 refusals are
                // exactly the constructs left out here: array- and UF-sorted
                // datatype FIELDS (ADR-0022), UF applied to a datatype argument
                // (ADR-1920), and `is`/`select` over a non-variable datatype
                // term. ADR-1980 already converted this rung's refusal to a
                // decline by hand; the declaration is now what does it.
                Self::DatatypeNative => constructs![Datatype, Int, BvOrFloat],
                // `check_with_arith_dpll`: Boolean structure over linear
                // integer and real atoms. ADR-2065's opaque-real abstraction
                // lets it ADMIT an atom over another theory's sort — which is
                // precisely why it must not own that theory. See
                // `hand_back_unless_refuted`, which this replaces.
                Self::LiraDpll => constructs![Int, Real],
                Self::UfNra => constructs![Real, Function],
                // `check_with_nra` abstracts nonlinear products and otherwise
                // delegates to the pure-real LRA loop; the dispatcher's own
                // `has_function` arm is what lets a real-sorted UF application
                // fall through to the EUF + arithmetic combination.
                Self::Nra => constructs![Real, Function],
                // Gate: `has_int && !has_real && !has_array && has_function`.
                Self::UfArithOverboundProbe => constructs![Int, Function],
                // Gate: `has_bv_or_float && !has_function && !has_array
                // && !has_uninterpreted_sort && !has_datatype`, inside
                // `has_int`.
                Self::Bv2NatBlast => constructs![Int, BvOrFloat],
                // The exact integer refuters linearize integer symbols and a
                // `bv2nat` abstraction. Everything else is out of fragment.
                Self::IntLinearRefuters => constructs![Int, BvOrFloat],
                // The UF ladder is the widest rung: the eager Ackermann
                // combination reaches arrays and bit-vectors through
                // `check_with_all_theories`, and the UFBV routes own declared
                // carrier sorts.
                Self::UfRoutes => constructs![
                    Function,
                    UninterpretedSort,
                    Int,
                    Real,
                    BvOrFloat,
                    Array,
                    NonBvArray,
                ],
                // Gate: `!has_function && !has_int && !has_real
                // && !has_non_bool_bv_array && !has_uninterpreted_sort
                // && !has_datatype`.
                Self::AbvOnlineCdclt => constructs![Array, BvOrFloat],
                // Three sub-gates: the scalar ALIA/AUFLIA lazy ROW, the
                // declared-sort `QF_AX` lazy ROW, and pure `QF_ABV`.
                Self::ArrayFastPath => constructs![
                    Array,
                    NonBvArray,
                    NonBoolBvArray,
                    Int,
                    Real,
                    Function,
                    UninterpretedSort,
                    BvOrFloat,
                ],
                // The bit-blasting composition: Bool, bit-vectors, arrays,
                // uninterpreted functions, bounded integers. It hard-errors on
                // `Sort::Real`, and the dispatcher converts that error rather
                // than propagating it.
                Self::QfBv => constructs![
                    BvOrFloat,
                    Int,
                    Array,
                    NonBvArray,
                    NonBoolBvArray,
                    Function,
                    UninterpretedSort,
                ],
            }
        }

        /// Whether this route is the ladder's decision procedure for its
        /// fragment or an accelerator above one. **Exhaustive, so a rung added
        /// without a kind does not compile.**
        // Same reason as `owns`: seven arms say `Decider` and five say
        // `FastPath`, and each is one rung's own contract rather than a group's.
        #[allow(clippy::match_same_arms)]
        pub(crate) const fn kind(self) -> RouteKind {
            match self {
                // Step A of ADR-0022. Refuses BY DESIGN when free datatype
                // variables remain under `is-c`/`select`, so step B below gets
                // them; that refusal is a hand-off, not a fragment refusal.
                Self::DatatypeElim => RouteKind::FastPath,
                // Step B: the last datatype rung. Its four ADR-0022 refusals are
                // what ADR-1927's after-census named as `AUFDTLIRA`'s top
                // blockers, and ADR-1980 converted them to declines by hand.
                Self::DatatypeNative => RouteKind::Decider,
                Self::LiraDpll => RouteKind::Decider,
                // The eager Ackermann + NRA composition is strictly additive and
                // falls through for everything outside its tightly-scoped shape.
                Self::UfNra => RouteKind::FastPath,
                Self::Nra => RouteKind::Decider,
                // A bounded lazy/CEGAR PROBE run before the LIA routes, which
                // then run regardless. ADR-2030 measured it engaging on 13 of 13
                // files and the ladder continuing past it every time.
                Self::UfArithOverboundProbe => RouteKind::FastPath,
                // A complete blast of one fragment, which declines and falls
                // through unchanged for everything else.
                Self::Bv2NatBlast => RouteKind::FastPath,
                Self::IntLinearRefuters => RouteKind::Decider,
                Self::UfRoutes => RouteKind::Decider,
                // The online search above the array ladder; it already converts
                // its own `Unknown` to a decline internally, which is this
                // contract written by hand at one site.
                Self::AbvOnlineCdclt => RouteKind::FastPath,
                Self::ArrayFastPath => RouteKind::Decider,
                Self::QfBv => RouteKind::Decider,
            }
        }

        /// Whether this route is entitled to end the ladder on a query carrying
        /// `query`, and — when it is not — the constructs that say why.
        pub(crate) fn ownership_of(self, query: ConstructSet) -> Ownership {
            let missing = query.not_covered_by(self.owns());
            if missing.is_empty() {
                Ownership::Complete
            } else {
                Ownership::NotOwned(missing)
            }
        }
    }

    /// What a route's declaration says its non-decisions MEAN.
    ///
    /// # Why two kinds and not one
    ///
    /// Ownership alone gets the datatype branch wrong, and getting it wrong is
    /// instructive. `datatype-elim` (ADR-0022 step A) and `datatype-native`
    /// (step B) are two halves of one decision procedure: step A folds
    /// read-over-construct and **refuses by design** when free datatype
    /// variables remain, precisely so step B gets them. Under ownership alone
    /// that refusal reads as "a route refused a fragment it declared", which is
    /// the inconsistency report — on every `QF_DT` file, for a hand-off that is
    /// working exactly as intended.
    ///
    /// The distinction that fixes it is not "datatype is special". It is that a
    /// route is either the ladder's decision procedure for a fragment or an
    /// accelerator sitting above one, and the two have different contracts for
    /// a non-decision. ADR-1927 already found this class from the other side: it
    /// wrote a guard for `checked_quantified_fast_path`, measured it firing
    /// **0 times in 800 files**, and deleted it rather than ship an un-failable
    /// check — a fast path's refusal was never terminal there either.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub(crate) enum RouteKind {
        /// The ladder's decision procedure for the fragment it owns. On a query
        /// inside that fragment its `Unknown` **is** the answer, and an
        /// `Err(Unsupported)` from it is a declaration/code mismatch.
        Decider,
        /// An accelerator above a `Decider` for the same constructs. It can
        /// decide; it can never terminate the ladder. Both its `Unknown` and
        /// its `Unsupported` are hand-offs, so neither is ever an inconsistency.
        FastPath,
    }

    /// The ladder's verdict on whether a route may stop it.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub(crate) enum Ownership {
        /// The route owns every construct the query carries, so its `Unknown`
        /// is the ladder's answer and its `Err(Unsupported)` is an
        /// inconsistency.
        Complete,
        /// The query carries these constructs the route does not own, so
        /// whatever it returned is a decline.
        NotOwned(ConstructSet),
    }

    #[cfg(test)]
    pub(crate) use constructs;
}

/// Ownership for the **quantified** ladder in [`solve`] (ADR-2103).
///
/// # Why a second module and not a second table in the first one
///
/// [`route_ownership`] types the quantifier-free dispatch ladder
/// ([`check_auto_dispatch_inner`]). The ladder in [`solve`] is a
/// different ladder over a different vocabulary — ADR-2100 says so in its own
/// "what this ADR does not claim" — and **75 % of Tier 1's undecided mass ends
/// there**. This module applies ADR-2100's rule to it, deliberately reusing
/// [`Construct`], [`ConstructSet`], [`RouteKind`], [`Ownership`] and
/// [`DispatchError`] rather than growing a parallel mechanism: a second
/// spelling of a rule is a second thing that drifts, which is the defect the
/// first module exists to close.
///
/// What is NOT shared is the route enum, and that is the point of the split.
/// [`quant_ownership::QuantRoute`]'s `owns`/`kind` are exhaustive `match`es over the seventeen
/// quantified rungs, so a rung added to `solve` without a declaration does not
/// compile — the same guarantee [`route_ownership::DispatchRoute`] gives
/// the other ladder, and one it could not give this one.
///
/// # The sizing said the ceiling is ZERO, and that is recorded rather than hidden
///
/// Over the 482 undecided Tier 1 rows that never reach the quantifier-free
/// ladder, **not one had its ladder ended by a rung's non-decision**: 211 ran
/// out of rungs and 271 ran out of clock. So this module moves no undecided row
/// by construction, and ADR-2103 says so up front instead of implying a gain.
/// What it buys is the bug class — the sixth instance of ADR-1927's defect
/// becomes a compile error or a named trail entry — and one hand-written
/// cross-route check deleted (see [`quant_ownership::QuantRoute::Egraph`]).
pub(crate) mod quant_ownership {
    use super::route_ownership::{Construct, ConstructSet, Ownership, RouteKind};
    use crate::route_trace::Route;

    /// Builds a [`ConstructSet`] from a list of classes, as a `const`
    /// expression. A local copy of `route_ownership`'s macro: `macro_rules!`
    /// items are not in scope across sibling modules without an export, and
    /// exporting one for a four-line macro would put a second name in the
    /// crate root for no gain.
    macro_rules! constructs {
        () => { ConstructSet::EMPTY };
        ($($class:ident),+ $(,)?) => {
            ConstructSet::EMPTY $(.with(Construct::$class))+
        };
    }

    /// A rung of the quantified ladder, in the order [`super::solve`] →
    /// `finish_quantified_solve` → `finish_quantified_solve_or_induct` runs it.
    ///
    /// # Order is control flow, not source position
    ///
    /// The three functions above are one ladder; the split between them is
    /// where a helper boundary fell, not where the sequence does. ADR-2100's
    /// first sizing run read its ladder order off the SOURCE TEXT and reported
    /// 102 reachable rows against a true 0, because a `return` above a
    /// textually-lower rung makes that rung unreachable. [`Self::ALL`] is the
    /// run order, and `the_declared_ladder_order_matches_the_source` pins it
    /// against the order the rungs' `record_quant_rung_*` calls appear in.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
    pub(crate) enum QuantRoute {
        /// Refutation of the query by its unconditional ground conjuncts alone.
        GroundSubset,
        /// Refutation of the query's Boolean skeleton (ADR-2025).
        BoolSkeleton,
        /// The checked quantified fast paths (canonicalization, guard vacuity,
        /// the BV model/alternation searches).
        CheckedFastPath,
        /// Top-level existential skolemization left a quantifier-free residual,
        /// handed to the quantifier-free ladder.
        SkolemQf,
        /// Valid-universal elimination left a quantifier-free residual.
        ValidUniversalQf,
        /// Vacuous-universal elimination left a quantifier-free residual.
        VacuousUniversalQf,
        /// The exact finite equality-partition refutation (ADR-0101).
        EqPartition,
        /// The always-false single-atom universal detector.
        UnsatUniversal,
        /// Fourier-Motzkin universal elimination.
        FourierMotzkin,
        /// Bounded `∀∃` Skolem-witness synthesis.
        ForallExistsWitness,
        /// Finite quantifier expansion.
        FiniteExpansion,
        /// The bounded pure-UF finite-model-finding probe.
        UfFmfProbe,
        /// The bounded first-refusal MBQI rung.
        MbqiQuick,
        /// The e-graph instantiation refuter.
        Egraph,
        /// The full MBQI pass.
        Mbqi,
        /// The full pure-UF finite-model finder.
        UfFmfFull,
        /// ℕ-induction over a guarded negated universal.
        NatInduction,
    }

    impl QuantRoute {
        /// Every rung, **in ladder order**. The authority a test derives its
        /// population from, and the order the sizing script reads.
        ///
        /// Test-only, for the same reason `DispatchRoute::ALL` is: at run time
        /// the ladder names each rung at its own call site, and a list of all
        /// of them is what a TEST needs so it does not carry a literal.
        #[cfg(test)]
        pub(crate) const ALL: &'static [Self] = &[
            Self::GroundSubset,
            Self::BoolSkeleton,
            Self::CheckedFastPath,
            Self::SkolemQf,
            Self::ValidUniversalQf,
            Self::VacuousUniversalQf,
            Self::EqPartition,
            Self::UnsatUniversal,
            Self::FourierMotzkin,
            Self::ForallExistsWitness,
            Self::FiniteExpansion,
            Self::UfFmfProbe,
            Self::MbqiQuick,
            Self::Egraph,
            Self::Mbqi,
            Self::UfFmfFull,
            Self::NatInduction,
        ];

        /// This rung's declared [`Route`].
        ///
        /// The label bytes come from ADR-2101's enum and are not respelled
        /// here: `quant_rung::EGRAPH` is already defined as
        /// `Route::QEgraph.as_str()`, so routing this through [`Route`] keeps
        /// ONE source for the wire string. A second `&'static str` table that
        /// agrees today is the exact shape ADR-2060 found lying.
        pub(crate) const fn route(self) -> Route {
            match self {
                Self::GroundSubset => Route::QGroundSubset,
                Self::BoolSkeleton => Route::QBoolSkeleton,
                Self::CheckedFastPath => Route::QCheckedFastPath,
                Self::SkolemQf => Route::QSkolemQf,
                Self::ValidUniversalQf => Route::QValidUniversalQf,
                Self::VacuousUniversalQf => Route::QVacuousUniversalQf,
                Self::EqPartition => Route::QEqPartition,
                Self::UnsatUniversal => Route::QUnsatUniversal,
                Self::FourierMotzkin => Route::QFourierMotzkin,
                Self::ForallExistsWitness => Route::QForallExistsWitness,
                Self::FiniteExpansion => Route::QFiniteExpansion,
                Self::UfFmfProbe => Route::QUfFmfProbe,
                Self::MbqiQuick => Route::QMbqiQuick,
                Self::Egraph => Route::QEgraph,
                Self::Mbqi => Route::QMbqi,
                Self::UfFmfFull => Route::QUfFmfFull,
                Self::NatInduction => Route::QNatInduction,
            }
        }

        /// The route-trail label, byte-identical to the `quant_rung` constant.
        pub(crate) const fn label(self) -> &'static str {
            self.route().as_str()
        }

        /// **The declaration.** The construct classes this rung owns.
        ///
        /// # Derived from each rung's own contract, not invented
        ///
        /// The quantified rungs do not open with a `Features` conjunction the
        /// way the quantifier-free ones do — they gate on quantifier SHAPE, and
        /// their theory refusals come out of the sub-solve underneath. So the
        /// derivation is from the rung's own documented contract, and the three
        /// families it falls into are named here rather than case by case:
        ///
        /// * **One-directional accelerators own nothing.** A rung that can only
        ///   ever return one verdict — `GroundSubset`, `BoolSkeleton`,
        ///   `EqPartition`, `UnsatUniversal`, `Egraph` and `NatInduction` are
        ///   refutation-only; `ForallExistsWitness`, `UfFmfProbe` and
        ///   `UfFmfFull` are sat-only — is not a decision procedure for any
        ///   fragment. Its non-decision says nothing about whether a later rung
        ///   can decide, so it owns `{}` and is a [`RouteKind::FastPath`].
        ///   ADR-1927 reached the same conclusion from the other side: it wrote
        ///   a guard for `checked_quantified_fast_path`, measured it firing
        ///   **0 times in 800 files**, and deleted it.
        /// * **The four quantifier-free hand-offs own what the OTHER ladder
        ///   owns.** `SkolemQf`, `ValidUniversalQf`, `VacuousUniversalQf` and
        ///   `FourierMotzkin` each end by handing a quantifier-free residual to
        ///   [`super::check_auto`] and returning its verdict, so their
        ///   fragment is the quantifier-free ladder's fragment. That union is
        ///   NOT retyped here — `the_qf_handoffs_own_exactly_what_the_qf_ladder_owns`
        ///   re-derives it from `DispatchRoute::ALL`, so a change to the other
        ///   table moves this one or fails.
        /// * **The two engines own the fragment their sub-solve can reach.**
        ///   `FiniteExpansion` is complete for finite (Bool/BitVec) domains;
        ///   `Mbqi` instantiates over what the ground checker can decide.
        ///
        /// # Conservative in which direction
        ///
        /// Declaring too LITTLE makes a rung decline where it used to stop the
        /// ladder: more rungs run, which cannot lose soundness but CAN cost
        /// budget — and on this ladder budget is the binding constraint on 271
        /// of 482 undecided rows, so "declare less" is not free here the way
        /// ADR-2100 could treat it. Declaring too MUCH lets a rung end the
        /// search on a fragment it cannot handle. Where the contract is
        /// genuinely ambiguous this table declares the value that PRESERVES
        /// today's behaviour and ADR-2103 names the alternative as untested.
        #[allow(clippy::match_same_arms)]
        pub(crate) const fn owns(self) -> ConstructSet {
            match self {
                // Refutation-only: `ground_subset_refutes_quantified_query`
                // acts on `Ok(Unsat)` and discards every other outcome.
                Self::GroundSubset => constructs![],
                // Refutation-only: the skeleton is a WEAKENING, so only
                // `skeleton unsat => original unsat` transfers (ADR-2025).
                Self::BoolSkeleton => constructs![],
                // A bundle of decide-or-decline probes. Named a fast path in
                // the source since before ADR-1927 measured its guard at zero.
                Self::CheckedFastPath => constructs![],
                // The four quantifier-free hand-offs. See the doc above: the
                // union is pinned against `DispatchRoute::ALL` by test, and the
                // two classes nobody owns there (`NestedArray`, `WideInt`) are
                // not owned here either.
                Self::SkolemQf
                | Self::ValidUniversalQf
                | Self::VacuousUniversalQf
                | Self::FourierMotzkin => constructs![
                    Real,
                    Int,
                    BvOrFloat,
                    Datatype,
                    Function,
                    UninterpretedSort,
                    Array,
                    NonBvArray,
                    NonBoolBvArray,
                ],
                // Refutation-only, and gated on a certificate the independent
                // original-IR checker accepts (ADR-0101).
                Self::EqPartition => constructs![],
                // Refutation-only: a proven-always-false universal.
                Self::UnsatUniversal => constructs![],
                // Sat-side only and strictly one-directional: it returns `Sat`
                // for a validated witness and otherwise declines.
                Self::ForallExistsWitness => constructs![],
                // `check_with_quantifiers` is complete for FINITE domains. Its
                // own refusal sentence on this population is "quantifier over
                // non-enumerable domain Int" 516 times and "(Uninterpreted N)"
                // 278 times, which is the same statement from the other side.
                Self::FiniteExpansion => constructs![BvOrFloat],
                // Sat-side only, probe-sized, and re-gated by `check_model`.
                Self::UfFmfProbe => constructs![],
                // A bounded first-refusal probe on 1/8 of the remaining budget.
                Self::MbqiQuick => constructs![],
                // REFUTATION-ONLY, and this is the declaration that deletes a
                // hand-written cross-route check. `run_egraph_quantified_fallback`
                // asks `mbqi_source_shape_supported` — this route reasoning
                // about what ANOTHER route can do, which ADR-2065's own doc
                // comment names as the thing a route cannot do soundly. A
                // refuter that declines says nothing about whether MBQI, the
                // finite-model finder or ℕ-induction can decide.
                Self::Egraph => constructs![],
                // The ladder's quantified engine: it returns a `check_model`-ed
                // `Sat` and an instantiation `Unsat`. Its ground rounds go
                // through the bit-blasting backend, so its fragment is the one
                // that backend reaches; the declared carrier sorts and non-BV
                // arrays it refuses by name are left out.
                Self::Mbqi => constructs![Int, Real, BvOrFloat, Function],
                // Sat-side only: an independently certified model or nothing.
                Self::UfFmfFull => constructs![],
                // Refutation-only (`Unknown` -> `Unsat`, and nothing else), and
                // the ladder's last rung. Terminal BY POSITION whatever it
                // declares, which is ADR-1966's own classification of
                // `dispatch_nonlinear_int_tail` — "terminal, it is the last
                // rung" — and ADR-2100 carried it forward unchanged.
                Self::NatInduction => constructs![],
            }
        }

        /// Whether this rung is the ladder's decision procedure for its
        /// fragment or an accelerator above one. **Exhaustive, so a rung added
        /// without a kind does not compile.**
        ///
        /// Fourteen of the seventeen are [`RouteKind::FastPath`], which is not
        /// a softening: it is what a ONE-DIRECTIONAL route is. A refuter's
        /// failure to refute and a witness search's failure to find a witness
        /// are both "I did not apply", never "the query is undecidable here" —
        /// and four of the five ADRs ADR-2100 lists shipped because that
        /// distinction was made by which error variant a function returned.
        #[allow(clippy::match_same_arms)]
        pub(crate) const fn kind(self) -> RouteKind {
            match self {
                Self::GroundSubset => RouteKind::FastPath,
                Self::BoolSkeleton => RouteKind::FastPath,
                Self::CheckedFastPath => RouteKind::FastPath,
                // The hand-off IS the quantifier-free ladder's answer, and that
                // ladder is itself typed (ADR-2100). Declaring these `FastPath`
                // would give `NatInduction` — the one rung below them that
                // still consumes the ORIGINAL assertions — a turn it does not
                // get today. That is a behaviour change with NO row in the
                // 482-row population to measure it on (none of the four ever
                // probed there), so this table preserves today's behaviour and
                // ADR-2103 names it as the untested alternative.
                Self::SkolemQf => RouteKind::Decider,
                Self::ValidUniversalQf => RouteKind::Decider,
                Self::VacuousUniversalQf => RouteKind::Decider,
                Self::FourierMotzkin => RouteKind::Decider,
                Self::EqPartition => RouteKind::FastPath,
                Self::UnsatUniversal => RouteKind::FastPath,
                Self::ForallExistsWitness => RouteKind::FastPath,
                // Complete for finite domains and hand-written to fall through
                // to the MBQI family on `Unknown` since long before this ADR.
                // `FastPath` states that contract once instead of leaving it
                // written at one site and assumed everywhere else — exactly
                // what ADR-2100 found `bv2nat-blast` and `abv-online-cdclt`
                // already doing by hand on the other ladder.
                Self::FiniteExpansion => RouteKind::FastPath,
                Self::UfFmfProbe => RouteKind::FastPath,
                Self::MbqiQuick => RouteKind::FastPath,
                Self::Egraph => RouteKind::FastPath,
                Self::Mbqi => RouteKind::Decider,
                Self::UfFmfFull => RouteKind::FastPath,
                Self::NatInduction => RouteKind::FastPath,
            }
        }

        /// Whether this rung is entitled to end the ladder on a query carrying
        /// `query`, and — when it is not — the constructs that say why.
        pub(crate) fn ownership_of(self, query: ConstructSet) -> Ownership {
            let missing = query.not_covered_by(self.owns());
            if missing.is_empty() {
                Ownership::Complete
            } else {
                Ownership::NotOwned(missing)
            }
        }
    }
}

use quant_ownership::QuantRoute;
use route_ownership::{Construct, ConstructSet, DispatchRoute, Ownership, RouteKind};

/// The `q:checked-fast-path` rung: eight decide-or-decline probes over the
/// quantified query.
///
/// # ADR-2103: eight live instances of ADR-1927's defect closed here
///
/// Every probe below used to be a bare `?`. A probe refusing its own fragment
/// therefore became `solve`'s ERROR — not merely this rung's non-decision, but
/// the whole query's, with the entire quantified ladder below (finite
/// expansion, the e-graph refuter, MBQI, the finite-model finder, ℕ-induction)
/// never reached. That is precisely ADR-1927's finding, which cost four ADRs
/// and a revert on the quantifier-free ladder, and it was live at **eight**
/// sites in this one function.
///
/// The rung is a [`RouteKind::FastPath`] — a bundle of accelerators, and
/// ADR-1927 measured its guard firing **0 times in 800 files** — so under the
/// ownership rule each refusal is a named decline and the next probe runs.
/// [`quant_rung_or_decline`] is where that is decided, once, rather than eight
/// times by hand.
fn checked_quantified_fast_path(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    query: ConstructSet,
    is_quantified: bool,
) -> Result<Option<CheckResult>, DispatchError> {
    const ROUTE: QuantRoute = QuantRoute::CheckedFastPath;
    if !is_quantified {
        return Ok(None);
    }

    if quant_rung_or_decline(
        ROUTE,
        query,
        canonicalization_discharges_quantifiers(arena, assertions, config),
    )?
    .unwrap_or(false)
    {
        return Ok(Some(CheckResult::Unsat));
    }
    if let Some(result) =
        crate::quant_guard_vacuity_search::decide_quantified_guard_vacuity_sat(arena, assertions)
    {
        return Ok(Some(result));
    }
    if let Some(result) = quant_rung_or_decline(
        ROUTE,
        query,
        crate::quant_bv_model_sat_search::decide_quantified_bv_model_sat(arena, assertions, config),
    )?
    .flatten()
    {
        return Ok(Some(result));
    }
    if let Some(result) = quant_rung_or_decline(
        ROUTE,
        query,
        crate::quant_bool_model_sat::decide_quantified_by_bool_model(arena, assertions, config),
    )?
    .flatten()
    {
        return Ok(Some(result));
    }
    // The five refutation searches. Each is settled separately rather than
    // through one `||` chain of `?`s: a chain SHORT-CIRCUITS on the first
    // refusal, so a single probe declining used to skip the four below it as
    // well as the rest of the ladder. `refuted` accumulates instead, which is
    // what "a decline lets the search continue" means at this granularity.
    let mut refuted = false;
    refuted = refuted
        || quant_rung_or_decline(
            ROUTE,
            query,
            crate::quant_bv_alternation_search::find_bv_alternation_counterexample(
                arena, assertions, config,
            ),
        )?
        .flatten()
        .is_some();
    refuted = refuted
        || quant_rung_or_decline(
            ROUTE,
            query,
            crate::quant_vacuous_exists_counterexample_search::find_vacuous_exists_universal_counterexample(
                arena, assertions, config,
            ),
        )?
        .flatten()
        .is_some();
    refuted = refuted
        || quant_rung_or_decline(
            ROUTE,
            query,
            crate::quant_bv_paired_exists_search::find_bv_paired_existential_transfer(
                arena, assertions, config,
            ),
        )?
        .flatten()
        .is_some();
    refuted = refuted
        || quant_rung_or_decline(
            ROUTE,
            query,
            crate::quant_negated_exists_search::find_negated_existential_witness(
                arena, assertions, config,
            ),
        )?
        .flatten()
        .is_some();
    refuted = refuted
        || quant_rung_or_decline(
            ROUTE,
            query,
            crate::quant_bv_conjunctive_search::find_bv_conjunctive_universal_instance(
                arena, assertions, config,
            ),
        )?
        .flatten()
        .is_some();
    if refuted {
        return Ok(Some(CheckResult::Unsat));
    }
    Ok(None)
}

/// Whether denotation-preserving canonicalization alone discharges every
/// quantifier in the query **and** refutes what is left.
///
/// The word-level preprocessing pipeline is skipped on quantified queries
/// (`solve_eqs`/`elim_unconstrained` treat the assertion list as ground, and the
/// trigger/e-matching routes need the original structure). Canonicalization is
/// the one member of that pipeline that is *structurally* quantifier-aware: it
/// rebuilds `forall`/`exists` nodes with the same binder around a rewritten body
/// and never substitutes a symbol, so it cannot capture. Running it here recovers
/// the family of queries that are propositional tautologies **over** quantified
/// atoms — the quantifier-duality identities `not (forall x. P) = exists x. not
/// P` among them — which no instantiation heuristic can reach because there is
/// nothing to instantiate.
///
/// Two deliberate restrictions keep this from disturbing anything else:
///
/// * The canonicalized form is adopted **only when it is quantifier-free**. A
///   partial simplification is discarded, so every query the existing quantifier
///   portfolio handles reaches it byte-identical.
/// * Only `unsat` is propagated. Canonicalization is denotation-preserving, so
///   `sat` would transfer too, but a folded query can drop symbols the original
///   model must still bind; rather than grow a reconstruction trail for a probe,
///   a non-`unsat` outcome simply falls through to the ordinary quantified path.
///   The result is a refutation-side-only addition: it can turn `unknown` into
///   `unsat` and can turn nothing into anything else.
fn canonicalization_discharges_quantifiers(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<bool, SolverError> {
    if !config.preprocess {
        return Ok(false);
    }
    // A canonicalization failure is not an error here: this is a probe, and
    // declining leaves the ordinary quantified path in charge.
    let Ok(canonical) = canonicalize_terms(arena, assertions) else {
        return Ok(false);
    };
    let canonical = canonical.terms;
    if has_quantifier(arena, &canonical) {
        return Ok(false);
    }
    Ok(matches!(
        check_auto(arena, &canonical, config)?,
        CheckResult::Unsat
    ))
}

/// Tries a strict quantifier-free subset of a quantified conjunction before the
/// more expensive quantifier portfolio. If the unconditional ground conjuncts
/// are already inconsistent, that refutes the complete query; every other
/// outcome is ignored. The probe receives only one tenth of a finite query
/// budget, so it cannot starve the quantified routes it is meant to precede.
// dispatch-family fn: keeps `Result` for uniformity with sibling routes, and the
// const-after-statements placement is intentional (co-located with its use).
#[allow(clippy::unnecessary_wraps, clippy::items_after_statements)]
fn ground_subset_refutes_quantified_query(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<bool, SolverError> {
    let Some(total) = config.timeout else {
        return Ok(false);
    };
    let probe_budget = total / 10;
    if probe_budget.is_zero() {
        return Ok(false);
    }

    let probe_deadline = Instant::now().checked_add(probe_budget);
    let mut conjuncts = Vec::new();
    for &assertion in assertions {
        collect_top_conjuncts(arena, assertion, &mut conjuncts);
    }
    let mut ground = Vec::new();
    let mut quantified_conjuncts = 0usize;
    for conjunct in conjuncts {
        match contains_quantifier_within(arena, &[conjunct], probe_deadline) {
            Some(true) => quantified_conjuncts += 1,
            Some(false) => ground.push(conjunct),
            None => return Ok(false),
        }
    }
    // On small quantified conjunctions the established portfolio is cheap and
    // can already finish close to its deadline. Reserve this probe for large
    // axiom sets, where repeatedly scanning all quantified conjuncts dominates
    // and a strict ground core is a materially smaller problem.
    const MIN_QUANTIFIED_CONJUNCTS: usize = 32;
    if quantified_conjuncts < MIN_QUANTIFIED_CONJUNCTS || ground.is_empty() {
        return Ok(false);
    }

    let Some(probe) = config_with_remaining_timeout(config, probe_deadline) else {
        return Ok(false);
    };
    match check_auto(arena, &ground, &probe) {
        Ok(CheckResult::Unsat) => Ok(true),
        Ok(CheckResult::Sat(_) | CheckResult::Unknown(_)) | Err(SolverError::Unsupported(_)) => {
            Ok(false)
        }
        // This is an optional accelerator. It must never turn a query the
        // established portfolio can handle into an operational error.
        Err(_) => Ok(false),
    }
}

/// Whether the Boolean-skeleton refutation rung is armed.
///
/// **Polarity: ON is the shipped arm, and this INVERTED at ADR-2025.** Before
/// that commit the rung was off unless `AXEYUM_ZERO_INST_SKELETON=1`; it now
/// runs unless `AXEYUM_ZERO_INST_SKELETON=0`, and the variable is a **kill
/// switch**. Anyone reusing `bench-results/zero-inst-20260914/ab-run.sh` on a
/// later binary without noticing would measure the shipped arm in both halves
/// and report the resulting zero as a null, so the inversion is stated here,
/// in that runner's header, and in the ADR.
///
/// Why ON: measured on the 129-row `UFLIA`/`UFNIA` winnable population,
/// interleaved per file, one binary and two env values — **+9 rows, 0 losses,
/// 0 flips**, every gain carrying `q:bool-skeleton` `decided` in its route
/// trail, all 9 STABLE-GAIN over three passes per arm, all 9 agreeing with
/// `:status`, z3 and cvc5, against a same-arm noise floor of **0 of 129** and
/// at **0.93x** the wall clock.
///
/// Read through a `OnceLock` so an A/B cannot be perturbed mid-run.
fn bool_skeleton_probe_enabled() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| {
        parse_bool_skeleton_lever(std::env::var("AXEYUM_ZERO_INST_SKELETON").ok().as_deref())
    })
}

/// Parses [`bool_skeleton_probe_enabled`]'s spelling. Split out so the ON/OFF
/// polarity is testable **without touching process environment**.
///
/// Exactly `0` disables. Every other spelling — unset, empty, `1`, a typo —
/// leaves the rung ON, so a malformed kill switch fails **safe** in the sense
/// that matters after shipping: it keeps the measured behaviour rather than
/// silently reverting to the pre-ADR-2025 ladder.
fn parse_bool_skeleton_lever(raw: Option<&str>) -> bool {
    raw != Some("0")
}

/// Replaces every **maximal** quantified subterm of `assertions` by an opaque
/// Boolean atom, yielding the query's Boolean skeleton.
///
/// Returns the rewritten assertions and how many **distinct** maximal quantified
/// subterms were replaced, or `None` if the deadline passed or a helper could
/// not be minted. The count is of interned nodes, not of textual occurrences:
/// the arena is hash-consed, so two occurrences of one formula are one node and
/// are abstracted once.
///
/// # Why this is sound
///
/// The skeleton is a **weakening**: an atom is unconstrained where the formula
/// it replaced was not, so every model of the original extends to a model of the
/// skeleton. Hence `skeleton unsat ⟹ original unsat`, which is the only
/// direction the caller uses. The converse is false and is never assumed.
///
/// Two occurrences of the *same* subterm share one atom. That is sound **here**
/// and not in general: the arena is hash-consed, so one `TermId` is one formula,
/// and a *maximal* quantified subterm sits under no quantifier, so it has no
/// bound variable whose value could differ between occurrences. A text-level
/// version of this abstraction does **not** have that property — `let` can bind
/// one name to two values — and ADR-2025's reference measurement had to carry a
/// `--fresh-per-occurrence` control for exactly that reason. Here the sharing is
/// semantic.
///
/// Atoms are minted with `TermArena::declare_internal`, whose namespace is
/// disjoint from user symbols, so a benchmark that declares `qskel!7` itself
/// cannot alias an abstraction atom.
fn quantifier_boolean_skeleton(
    arena: &mut TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
) -> Option<(Vec<TermId>, usize)> {
    let mut memo: HashMap<TermId, TermId> = HashMap::new();
    let mut abstracted = 0usize;
    let mut out = Vec::with_capacity(assertions.len());

    for &root in assertions {
        let mut stack: Vec<(TermId, bool)> = vec![(root, false)];
        while let Some((term, children_done)) = stack.pop() {
            if past_deadline(deadline) {
                return None;
            }
            if memo.contains_key(&term) {
                continue;
            }
            let TermNode::App { op, args } = arena.node(term) else {
                memo.insert(term, term);
                continue;
            };
            // MAXIMALITY, named so it is one place to read and one place to
            // break. A quantifier is replaced WHOLE and its body is never
            // visited. Descending would abstract a quantifier nested under a
            // binder — replacing a formula that varies with the bound variable
            // by a constant that cannot — which is not a weakening, and so not
            // sound. `bool_skeleton_abstracts_only_the_outermost_quantifier`
            // is the test that fails if this stops being true.
            let stop_at_this_quantifier = matches!(op, Op::Forall(_) | Op::Exists(_));
            if stop_at_this_quantifier {
                let name = format!("qskel!{}", term.index());
                let symbol = arena.declare_internal(&name, Sort::Bool).ok()?;
                let atom = arena.var(symbol);
                memo.insert(term, atom);
                abstracted += 1;
                continue;
            }
            let args: Vec<TermId> = args.to_vec();
            if children_done {
                let mut rebuilt_args = Vec::with_capacity(args.len());
                for arg in &args {
                    rebuilt_args.push(*memo.get(arg)?);
                }
                let rebuilt = arena.rebuild_with_args(term, &rebuilt_args);
                memo.insert(term, rebuilt);
                continue;
            }
            stack.push((term, true));
            for arg in args {
                stack.push((arg, false));
            }
        }
        out.push(*memo.get(&root)?);
    }
    Some((out, abstracted))
}

/// Tries to refute the query's **Boolean skeleton** — every maximal quantified
/// subformula replaced by an opaque atom — before any instantiation runs.
///
/// # Why this is not [`ground_subset_refutes_quantified_query`]
///
/// That sibling **drops** every top-level conjunct that *contains* a quantifier.
/// This one **keeps** such a conjunct and abstracts only the quantified
/// subformulas *inside* it. The difference is the whole point: measured for
/// ADR-2025 on the nine `UFLIA`/`UFNIA` files cvc5 refutes with zero
/// instantiation tuples, the refutation lives inside **one** assertion — the
/// last, the negated verification condition — and that assertion contains
/// quantifiers. Dropping it throws the refutation away, which is why the ground
/// assertions alone are `sat` on 8 of those 9 (cvc5 and z3 agreeing) and the
/// sibling correctly declines.
///
/// On the 129-row winnable population, 15 files have a skeleton two independent
/// solvers refute — 11.6 %, Wilson `[7.2 %, 18.3 %]`.
///
/// Only `Unsat` is propagated; every other outcome leaves the ordinary
/// quantified ladder in charge, and the probe takes a tenth of the budget so it
/// cannot starve the routes it precedes.
// dispatch-family fn: keeps `Result` for uniformity with sibling routes.
#[allow(clippy::unnecessary_wraps)]
fn skeleton_refutes_quantified_query(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<bool, SolverError> {
    if !bool_skeleton_probe_enabled() {
        return Ok(false);
    }
    skeleton_refutes_quantified_query_armed(arena, assertions, config)
}

/// [`skeleton_refutes_quantified_query`] with the env gate already passed.
///
/// Split out for the same reason as [`parse_bool_skeleton_lever`]: the rung's
/// own guards -- the liveness floor and the quantifier-free postcondition --
/// are unreachable from a test while the OFF lever short-circuits the whole
/// function, and a guard no test can reach is decoration.
/// `mutation_controls.py` reported the liveness floor as SURVIVED before this
/// split.
// dispatch-family fn: keeps `Result` for uniformity with sibling routes.
#[allow(clippy::unnecessary_wraps)]
fn skeleton_refutes_quantified_query_armed(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<bool, SolverError> {
    let Some(total) = config.timeout else {
        return Ok(false);
    };
    let probe_budget = total / 10;
    if probe_budget.is_zero() {
        return Ok(false);
    }
    let probe_deadline = Instant::now().checked_add(probe_budget);

    let Some((skeleton, abstracted)) =
        quantifier_boolean_skeleton(arena, assertions, probe_deadline)
    else {
        return Ok(false);
    };
    // Liveness, not an assumption: abstracting zero subterms hands back the
    // original query, and refuting THAT here would be the ordinary QF route
    // wearing this rung's name. Such a run has measured nothing.
    if abstracted == 0 {
        return Ok(false);
    }
    // The skeleton is quantifier-free by construction. If it is not, the rewrite
    // missed something and the result is not the abstraction this rung's
    // soundness argument is about, so decline rather than solve it.
    if contains_quantifier_within(arena, &skeleton, probe_deadline) != Some(false) {
        return Ok(false);
    }

    let Some(probe) = config_with_remaining_timeout(config, probe_deadline) else {
        return Ok(false);
    };
    match check_auto(arena, &skeleton, &probe) {
        Ok(CheckResult::Unsat) => Ok(true),
        Ok(CheckResult::Sat(_) | CheckResult::Unknown(_)) | Err(SolverError::Unsupported(_)) => {
            Ok(false)
        }
        // An optional accelerator must never turn a query the established
        // portfolio can handle into an operational error.
        Err(_) => Ok(false),
    }
}

/// Clones a query configuration with only the wall-clock time remaining before
/// `deadline`. `None` means the shared query budget has already expired.
pub(crate) fn config_with_remaining_timeout(
    config: &SolverConfig,
    deadline: Option<Instant>,
) -> Option<SolverConfig> {
    let mut remaining = config.clone();
    if let Some(deadline) = deadline {
        let duration = deadline.checked_duration_since(Instant::now())?;
        if duration.is_zero() {
            return None;
        }
        remaining.timeout = Some(duration);
    }
    Some(remaining)
}

/// Env-gated stage tracing for the quantified portfolio (`AXEYUM_QTRACE=1`):
/// prints each dispatch stage with its wall-clock cost to stderr. Diagnostic
/// only — never alters routing, budgets, or verdicts. The flag is read once,
/// so disabled tracing costs a single cached load per call site.
pub(crate) fn qtrace(stage: &str, since: Instant, note: &str) {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    if *ENABLED.get_or_init(|| std::env::var_os("AXEYUM_QTRACE").is_some()) {
        eprintln!(
            "[qtrace] {stage} +{:.3}s {note}",
            since.elapsed().as_secs_f64()
        );
    }
}

/// The message a [`SolverError::Unsupported`] carried, as a route-trail
/// decline reason.
///
/// # Why this exists
///
/// Measured 2026-09-11: eleven sites in this file matched
/// `Err(SolverError::Unsupported(_))` — binding the message to `_` — and then
/// recorded the payload-free [`DeclineReason::Unsupported`]. The refusing
/// call's own sentence was in hand at every one of them and reached nothing, so
/// a route trail could not distinguish "this route does not do datatypes" from
/// "this route does not do *this* datatype", which is the difference between a
/// route that is irrelevant to a division and one that is one feature short of
/// deciding it.
///
/// Takes the payload rather than the whole error on purpose: `SolverError`'s
/// `Display` prefixes `"unsupported by backend: "`, and the decline reason
/// prints its own `"unsupported: "`, so passing the error would say it twice.
///
/// Telemetry only: the returned reason is recorded, never branched on.
fn unsupported_decline(message: &str) -> DeclineReason {
    DeclineReason::UnsupportedDetail(UnsupportedDetail::Backend(message.to_owned()))
}

/// **A ladder rung's `Unsupported` is a DECLINE, not the query's verdict.**
///
/// ADR-1966, generalising ADR-1927 from the quantified ladder to every ladder.
/// A rung that refuses a FRAGMENT — of the query, or of a query the rung itself
/// built by rewriting — says nothing about whether a rung BELOW it can decide
/// the original assertions. Propagating that refusal with a bare `?` makes it
/// `solve`'s return value, so the front door reports `give-up kind=Error` and
/// every remaining rung never runs. It also breaks the repository's own hard
/// rule that "`unknown` is a first-class solver result, never an error": the
/// error here is the DISPATCHER's, manufactured out of a backend's honest
/// refusal.
///
/// The refusing route's own sentence is kept on the route trail, so nothing is
/// lost — it moves from being the verdict to being telemetry, which is what it
/// always was.
///
/// Declining is sound by construction: a skipped route can only lose
/// completeness, the ladder continues with the ORIGINAL assertions, and every
/// rung it reaches applies its own soundness discipline (a `sat` is still
/// replay-checked against the original assertions; an `unsat` still comes from
/// an equisatisfiable reduction).
///
/// Written to take the rung's finished `Result` rather than a closure because
/// `rec` is already mutably borrowed by the rung's own call.
fn rung_or_decline(
    route: DispatchRoute,
    query: ConstructSet,
    outcome: Result<Option<CheckResult>, SolverError>,
    rec: &mut Recorder<'_>,
    conversion: &OwnershipConversion,
) -> Result<Option<CheckResult>, SolverError> {
    match outcome {
        Ok(None) => Ok(None),
        Ok(Some(result)) => Ok(settle_rung(route, query, result, rec, conversion)),
        Err(SolverError::Unsupported(message)) => {
            record_route_refusal(route, query, &message, rec);
            Ok(None)
        }
        Err(other) => Err(other),
    }
}

/// The ownership rule applied to a route's `Ok` outcome.
///
/// A decision (`Sat`/`Unsat`) passes through untouched — ownership never stands
/// between a route and a verdict. An `Unknown` is terminal **only if the route
/// owns every construct the query carries**; otherwise it is a decline and the
/// ladder continues, which is ADR-2065's `hand_back_unless_refuted` stated once
/// for every rung instead of by hand for one.
///
/// Nothing is recorded on the pass-through paths, so a query whose routing does
/// not change has a byte-identical route trail. The one new entry is the
/// decline this rule manufactures, and it names the missing constructs so the
/// trail says WHY the route could not stop the ladder rather than only that it
/// did not.
fn settle_rung(
    route: DispatchRoute,
    query: ConstructSet,
    result: CheckResult,
    rec: &mut Recorder<'_>,
    conversion: &OwnershipConversion,
) -> Option<CheckResult> {
    let CheckResult::Unknown(reason) = &result else {
        return Some(result);
    };
    let why = match (route.kind(), route.ownership_of(query)) {
        // The ladder's decision procedure for a fragment that covers this
        // query: its `Unknown` is the answer, which is the whole point of the
        // distinction this module draws.
        (RouteKind::Decider, Ownership::Complete) => return Some(result),
        (RouteKind::Decider, Ownership::NotOwned(missing)) => {
            format!("does not own {missing}, which this query carries")
        }
        (RouteKind::FastPath, _) => {
            "is an accelerator above the route that owns this fragment, so it never \
             terminates the ladder"
                .to_owned()
        }
    };
    let detail = format!(
        "route ownership (ADR-2100): `{}` owns {} and {why}, so its non-decision is a decline \
         and the ladder continues. Its own reason was: {}",
        route.label(),
        route.owns(),
        reason.detail,
    );
    with_recorder(rec, |t| {
        t.record_declined(
            route.label(),
            DeclineReason::UnsupportedDetail(UnsupportedDetail::OwnershipInconsistency(detail)),
        );
    });
    // ADR-2103. THIS is the conversion the budget bound exists for: a
    // non-decision that ended the ladder before ADR-2100 and now does not. The
    // rungs below it are extra work the pre-ADR-2100 ladder never did, and
    // inside a quantified rung's sub-solve that extra work is what cost
    // ADR-2100 two files.
    conversion.note();
    None
}

// How many quantified ladders are on this thread's stack (ADR-2103).
//
// WHY NOT `route_trace`'s guard. `route_trace::NestedDispatchGuard` answers the
// same question and is already armed at exactly the right place -- but it is
// GATED ON ATTRIBUTION BEING COLLECTED, so outside a `--trace` run its counter
// never moves. A BUDGET policy keyed on it would therefore take one branch
// under tracing and the other without, which makes the instrument change the
// thing it measures. This counter is maintained unconditionally; it costs one
// `Cell` read and one write per quantified solve.
thread_local! {
    static QUANTIFIED_LADDER_DEPTH: core::cell::Cell<u32> = const { core::cell::Cell::new(0) };
}

/// Arms [`QUANTIFIED_LADDER_DEPTH`] for the lifetime of a quantified ladder.
///
/// Mirrors `route_trace::NestedDispatchGuard` including its `disarm`, which the
/// quantifier-free HAND-OFF rungs call: once `q:skolem-qf` (or one of its three
/// siblings) hands a quantifier-free residual on, the dispatch that follows is
/// the ladder's answer and not a speculative sub-solve, so it must not be
/// budget-capped as one.
struct QuantifiedLadderDepth(bool);

impl QuantifiedLadderDepth {
    fn arm_if(quantified: bool) -> Self {
        if quantified {
            QUANTIFIED_LADDER_DEPTH.with(|d| d.set(d.get().saturating_add(1)));
        }
        Self(quantified)
    }

    fn disarm(&mut self) {
        if self.0 {
            QUANTIFIED_LADDER_DEPTH.with(|d| d.set(d.get().saturating_sub(1)));
            self.0 = false;
        }
    }
}

impl Drop for QuantifiedLadderDepth {
    fn drop(&mut self) {
        self.disarm();
    }
}

/// Whether this dispatch is a **sub-solve of a quantified rung** rather than the
/// ladder that answers the query.
fn inside_quantified_ladder() -> bool {
    QUANTIFIED_LADDER_DEPTH.with(core::cell::Cell::get) > 0
}

/// Whether the ownership rule has converted a would-be-terminal non-decision on
/// this ladder yet (ADR-2103).
///
/// A `Cell` rather than a `&mut bool` so it can be handed to
/// [`settle_rung`]/[`record_route_refusal`] alongside the `&mut Recorder` those
/// already hold, without a second mutable borrow at every call site.
#[derive(Debug, Default)]
struct OwnershipConversion(core::cell::Cell<bool>);

impl OwnershipConversion {
    /// Records that the rule just converted a non-decision into a decline.
    fn note(&self) {
        self.0.set(true);
    }

    fn happened(&self) -> bool {
        self.0.get()
    }
}

/// The slice of the clock a ladder CONTINUATION gets after the ownership rule
/// has converted a would-be-terminal non-decision, inside a quantified rung's
/// sub-solve (ADR-2103).
///
/// # What it is for, measured
///
/// ADR-2100 shipped the ownership rule with **2 stable losses**, both
/// reproducible 3/3, and read the mechanism off both arms' trails rather than
/// assuming it. On `AUFDTLIRA/…/Q525-025__…length_check` and
/// `AUFDTLIRA/…/R509-011__…fold-T-defqtvc` **nothing about the routing changed**:
/// `decided_by` in A and `last` in B are the same route, `q:egraph`, and
/// `bound_by` is `q:mbqi` in both, costing the same to the millisecond
/// (10,616 vs 10,599; 10,425 vs 10,428). What changed is the **price of an
/// attempt**: the same fifteen seconds bought **25** instantiation rounds
/// instead of 35 and 45, because each round's ground check — a `check_auto`
/// sub-solve — now runs the rest of the quantifier-free ladder where it used to
/// stop at a rung's terminal `Unknown`.
///
/// ADR-2100 declined to trade the rule for the two files, and was right to:
/// every narrowing of an ownership declaration puts a route back in the position
/// of deciding on another route's behalf, which is the defect. The fix is not in
/// ownership, it is in BUDGET — the continuation is still tried, so the gains
/// stay, but it cannot consume what the deciding rung needs.
///
/// # Why a quarter, and why only inside a quantified ladder
///
/// Four, the same divisor as [`UF_ARITH_LADDER_RESERVE_SHARE`],
/// `ABV_ONLINE_LADDER_RESERVE_SHARE` and `DL_LADDER_RESERVE_SHARE`, and the
/// second in this tree that GRANTS a fraction rather than withholding a reserve.
/// The bound applies **only** when [`inside_quantified_ladder`] is true. At the
/// outermost dispatch the continuation IS the answer — ADR-2100's two stable
/// gains came from it — so capping there would pay for the losses with the
/// gains, which is not a fix. Inside a quantified rung the continuation is a
/// sub-solve's speculative extra work, and the rung above it is the one with a
/// verdict to find.
const OWNERSHIP_CONTINUATION_SHARE: u32 = 4;

/// [`OWNERSHIP_CONTINUATION_SHARE`]'s env override, read once.
///
/// `off` restores the pre-ADR-2103 behaviour (the continuation takes whatever is
/// left), which is what an A/B needs as its control arm, and is the spelling
/// `AXEYUM_QUANT_VALID_UNIVERSAL_RESERVE` already uses for the same job. Any
/// other value is parsed as the divisor; `0` and `1` mean "unbounded" because a
/// share of one is the whole clock.
fn ownership_continuation_share() -> u32 {
    static SHARE: std::sync::OnceLock<u32> = std::sync::OnceLock::new();
    *SHARE.get_or_init(|| {
        parse_ownership_continuation_share(
            std::env::var("AXEYUM_OWNERSHIP_CONTINUATION_SHARE")
                .ok()
                .as_deref(),
        )
    })
}

/// Parses [`ownership_continuation_share`]'s spelling, split out so the policy
/// is testable **without touching process environment**.
///
/// `0` is the "unbounded" sentinel and is what `off` and every malformed value
/// resolve to only when they SAY so: an unset variable keeps the shipped
/// divisor, because a policy that silently reverts on a typo is the
/// `AXEYUM_ZERO_INST_SKELETON` trap from the other side.
fn parse_ownership_continuation_share(raw: Option<&str>) -> u32 {
    match raw {
        None => OWNERSHIP_CONTINUATION_SHARE,
        Some("off" | "0" | "1") => 0,
        Some(value) => value.parse().unwrap_or(OWNERSHIP_CONTINUATION_SHARE),
    }
}

/// The config the rungs BELOW a converted non-decision run under (ADR-2103).
///
/// `None` means "unchanged": either the policy is off, or this is not a
/// quantified rung's sub-solve, or there is no clock to divide.
fn ownership_continuation_config(
    config: &SolverConfig,
    deadline: Option<Instant>,
) -> Option<SolverConfig> {
    let share = ownership_continuation_share();
    if share < 2 || !inside_quantified_ladder() {
        return None;
    }
    let remaining = deadline?.checked_duration_since(Instant::now())?;
    // Through `LadderSlice`, not a bare division. `auto`'s own
    // `every_route_budget_in_this_file_goes_through_the_slice_policy` refuses a
    // hand-written timeout assignment, and it is right to: the clamp inside
    // `slice_of` is the half of this policy that is easy to get wrong, and one
    // mutation of it made NO test fail until that clamp was written to cap the
    // floor at HALF the remaining budget rather than all of it.
    //
    // (That guard scans for the assignment as TEXT, so quoting the spelling it
    // rejects in this comment made it fire on the comment. Named here in prose
    // instead -- a guard that cannot tell code from a comment about code is
    // still the guard, and arguing with it costs more than rewording.)
    Some(LadderSlice::fraction("ownership-continuation", share).apply(config, Some(remaining)))
}

/// The config a ladder rung runs under, given whether the ownership rule has
/// already converted a would-be-terminal non-decision above it (ADR-2103).
///
/// Before the first conversion this is the caller's own config and the ladder
/// is byte-identical to the pre-ADR-2103 one. After it, and only inside a
/// quantified rung's sub-solve, the rungs below share
/// `1/OWNERSHIP_CONTINUATION_SHARE` of what is left — see
/// [`OWNERSHIP_CONTINUATION_SHARE`] for the measurement that asks for it.
///
/// `get_or_init`, so the narrowed clock is computed ONCE, at the first read
/// after the conversion, rather than shrinking again at every rung below it —
/// which would be a geometric decay nobody declared and no constant names.
fn ladder_config<'a>(
    config: &'a SolverConfig,
    continuation: &'a std::cell::OnceCell<SolverConfig>,
    conversion: &OwnershipConversion,
    deadline: Option<Instant>,
) -> &'a SolverConfig {
    if !conversion.happened() {
        return config;
    }
    continuation.get_or_init(|| {
        ownership_continuation_config(config, deadline).unwrap_or_else(|| config.clone())
    })
}

/// The dispatch ladder's error channel (ADR-2100).
///
/// # Why this type exists, and why it has no `From<SolverError>`
///
/// Exit criterion 1 of this phase is that every `Err(SolverError::Unsupported)`
/// site in the ladder is reachable only from a route that does not own the
/// construct, **enumerated by the compiler**. A grep cannot produce that list.
/// ADR-1966 measured the gap: counting only `?` gave 37 sites, and adding tail
/// position and `return f(..)` took the same population to **72** — "any future
/// scan of this kind that counts only `?` is under-reporting by about half".
/// ADR-2060 measured it from the other side: a name scan found **6**
/// constructions where giving the variant a payload found the same six plus,
/// by transitive closure over the cause-erasing returns feeding them, **28
/// program points carrying 15 distinct causes**.
///
/// So the enumeration is done the way ADR-2060 did it — with a payload. This
/// type deliberately implements **no** `From<SolverError>`, so inside
/// [`check_auto_dispatch_inner`] every `?` on a route's
/// `Result<_, SolverError>` and every `return Err(..)` is a **type error**
/// until its site names the rung it belongs to. `rustc` prints the file and
/// line of each one; that list is the enumeration, and it stays produced by the
/// compiler as the ladder changes rather than being a number in a document.
///
/// # What it does NOT change
///
/// The value. [`check_auto_dispatch`] converts it back to the same
/// `SolverError` the site produced, byte for byte, so the ladder's outward
/// behaviour is identical and the route it carries is telemetry for the
/// enumeration rather than a new branch condition. A diagnosis change that
/// quietly moved a route would be a capability change wearing a diagnosis
/// change's commit message (ADR-2060's own words).
/// Which ladder a [`DispatchError`] came out of, and which of its rungs.
///
/// The quantifier-free ladder ([`check_auto_dispatch_inner`], ADR-2100) and the
/// quantified one ([`solve_inner`], ADR-2103) are different ladders over
/// different route vocabularies. Carrying both in one field as a `&'static str`
/// would be the untyped channel these two ADRs exist to remove, so the field is
/// this enum and each ladder's sites name their own kind.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LadderRung {
    /// A rung of the quantifier-free dispatch ladder.
    Qf(DispatchRoute),
    /// A rung of the quantified ladder in [`solve`].
    Quant(QuantRoute),
}

#[derive(Debug)]
struct DispatchError {
    /// The rung this came out of, or `None` for the ladder's own machinery —
    /// the `ite` lift and the feature scan, which belong to no route.
    ///
    /// Recorded rather than discarded because "which frame propagated it" is
    /// the question ADR-1980 needed three call frames of reading to answer:
    /// **a refusal message names the rung that PRODUCED the sentence, never the
    /// rung that decided to propagate it**, and on a ladder those are routinely
    /// different frames.
    #[allow(dead_code)]
    route: Option<LadderRung>,
    error: SolverError,
}

impl DispatchError {
    /// An error out of a named rung.
    fn at(route: DispatchRoute, error: SolverError) -> Self {
        Self {
            route: Some(LadderRung::Qf(route)),
            error,
        }
    }

    /// An error out of a named rung of the QUANTIFIED ladder (ADR-2103).
    ///
    /// Separate constructor, one `DispatchError`: the two ladders are different
    /// ladders over different vocabularies, and a single `route` field that
    /// could hold either spelling as a string is the stringly-typed channel
    /// this type exists to replace.
    fn at_quant(route: QuantRoute, error: SolverError) -> Self {
        Self {
            route: Some(LadderRung::Quant(route)),
            error,
        }
    }

    /// An error out of the ladder's own machinery, which belongs to no rung.
    fn ladder(error: SolverError) -> Self {
        Self { route: None, error }
    }
}

/// The greppable marker an ADR-2100 ownership inconsistency carries on the
/// route trail.
///
/// A census, a corpus sweep and `tests/route_ownership.rs` all key on this one
/// string rather than on a prose shape, so the checker cannot silently stop
/// matching what the producer emits — which is how ADR-2075 lost twelve files
/// and ADR-2020 truncated its own largest bucket.
pub(crate) const OWNERSHIP_INCONSISTENCY_MARKER: &str = "route-ownership inconsistency (ADR-2100)";

/// Records a rung's `Err(SolverError::Unsupported)`.
///
/// # The two cases, and why only one of them is a bug
///
/// A route that does NOT own the query's constructs is refusing a fragment it
/// never claimed, which is exactly what `Unsupported` is for: the refusal is
/// telemetry and the ladder continues. That is ADR-1966's rule and it is
/// unchanged.
///
/// A route that DOES own them has refused a fragment it declared as its own.
/// That is an inconsistency between [`DispatchRoute::owns`] and the route's
/// code — one of the two is wrong — and the ladder says so on the trail instead
/// of falling through silently, because a silent fall-through here is precisely
/// how the defect shipped five times. The behaviour stays a decline: turning a
/// declaration mismatch into a verdict would be a worse failure than the one it
/// reports, and a decline can only lose completeness.
fn record_route_refusal(
    route: DispatchRoute,
    query: ConstructSet,
    message: &str,
    rec: &mut Recorder<'_>,
) {
    // ADR-2103 DELIBERATELY DOES NOT mark an ownership conversion here, and the
    // first draft did. An `Err(Unsupported)` from a ladder rung was ALREADY a
    // decline before ADR-2100 -- ADR-1966's rule, landed by ADR-1980 -- so the
    // rungs below one are not work ADR-2100 added and must not be charged its
    // narrowed clock.
    //
    // The draft marked a conversion for every `FastPath` refusal on the theory
    // that a fast path refusing a declared fragment used to stop the ladder. It
    // does not, and the counter-example is the commonest refusal in the tree:
    // `datatype-elim` is a `FastPath` that refuses BY DESIGN on essentially
    // every datatype file (ADR-0022 step A handing to step B) and has continued
    // to `datatype-native` since long before ADR-2100. Charging that a
    // quarter-clock would have slowed `AUFDTLIRA` and `UFDTLIRA` -- two of the
    // nine divisions this lane measures -- for a hand-off working exactly as
    // intended, and the A/B would have read the cost as this ADR's.
    let reason = match (route.kind(), route.ownership_of(query)) {
        (RouteKind::FastPath, _) | (RouteKind::Decider, Ownership::NotOwned(_)) => {
            unsupported_decline(message)
        }
        (RouteKind::Decider, Ownership::Complete) => {
            DeclineReason::UnsupportedDetail(UnsupportedDetail::OwnershipInconsistency(format!(
                "{OWNERSHIP_INCONSISTENCY_MARKER}: `{}` declares it owns {}, which covers this \
                 query's {}, and then refused the fragment anyway. Either the declaration or \
                 the route is wrong. Refusal: {message}",
                route.label(),
                route.owns(),
                query,
            )))
        }
    };
    with_recorder(rec, |t| t.record_declined(route.label(), reason));
}

/// The greppable marker an ADR-2103 QUANTIFIED-ladder ownership inconsistency
/// carries on the route trail.
///
/// Distinct from [`OWNERSHIP_INCONSISTENCY_MARKER`] so a census can tell the two
/// ladders apart without parsing the route name out of the sentence — the
/// "split on a string that also appears inside the field" defect ADR-2020
/// measured. Both are fixed literals that `tests/quant_ladder_ownership.rs` and
/// the corpus sweep key on, never a prose shape.
pub(crate) const QUANT_OWNERSHIP_INCONSISTENCY_MARKER: &str =
    "quant-route-ownership inconsistency (ADR-2103)";

/// The construct classes a quantified query carries.
///
/// # Why the scan can fail, and what is assumed when it does
///
/// `Features::scan_within` returns `None` when the deadline passes mid-scan. The
/// ladder is then about to time out anyway, but the ownership rule still has to
/// answer, and the answer is [`ConstructSet::EVERY`]: nothing owns it, so every
/// non-decision becomes a decline. Declining can only lose completeness; the
/// other default — assuming the query carries nothing — would be owned by every
/// rung and could end the ladder on a fragment no rung had looked at.
fn quantified_query_constructs(
    arena: &TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
) -> ConstructSet {
    Features::scan_within(arena, assertions, deadline)
        .map_or(ConstructSet::EVERY, |features| features.constructs())
}

/// The ownership rule applied to a QUANTIFIED rung's `Ok` outcome (ADR-2103).
///
/// The same rule [`settle_rung`] applies to the other ladder, against
/// [`quant_ownership::QuantRoute`]'s declarations and recording through the
/// `q:` vocabulary. A decision passes through untouched; an `Unknown` is
/// terminal **only if the rung owns every construct the query carries** and is
/// a [`RouteKind::Decider`].
///
/// # What this changes on the shipped ladder, measured rather than assumed
///
/// Fourteen of the seventeen rungs are `FastPath`, and all but one of those
/// already converted their own `Unknown` to a decline by hand. The exception is
/// `q:egraph`'s retained-finite-unknown return, which this rule replaces — see
/// `run_egraph_quantified_fallback`. Everywhere else the trail is
/// byte-identical, because nothing is recorded on the pass-through paths.
fn settle_quant_rung(route: QuantRoute, query: ConstructSet, result: CheckResult) -> QuantSettled {
    let CheckResult::Unknown(reason) = &result else {
        return QuantSettled::Terminal(result);
    };
    let why = match (route.kind(), route.ownership_of(query)) {
        (RouteKind::Decider, Ownership::Complete) => return QuantSettled::Terminal(result),
        // Deliberately NOT byte-identical to `settle_rung`'s sentence one
        // ladder over. Two copies of one string in one file make a mutation
        // anchor AMBIGUOUS, and `mutation_controls.py --check-anchors` said so
        // the moment this arm was written as a copy: an anchor that matches two
        // places mutates whichever the scan reaches first, so the kill it
        // reports is not the kill it names.
        (RouteKind::Decider, Ownership::NotOwned(missing)) => {
            format!("does not own {missing}, which this quantified query carries")
        }
        (RouteKind::FastPath, _) => {
            "is one-directional — it can decide but never conclude that the query is \
             undecidable — so it never terminates the ladder"
                .to_owned()
        }
    };
    let detail = format!(
        "quant-route ownership (ADR-2103): `{}` owns {} and {why}, so its non-decision is a \
         decline and the ladder continues. Its own reason was: {}",
        route.label(),
        route.owns(),
        reason.detail,
    );
    route_trace::record_quant_rung_declined(
        route.label(),
        DeclineReason::UnsupportedDetail(
            crate::route_trace::UnsupportedDetail::QuantOwnershipDecline(detail),
        ),
    );
    QuantSettled::Declined(result)
}

/// What [`settle_quant_rung`] decided about a rung's `Ok` outcome.
///
/// Both variants carry the result: a DECLINE does not discard the rung's
/// `unknown`, it only strips its authority to be the ladder's last word. The
/// caller still ends on it if nothing below decides, which is why this is an
/// enum rather than an `Option` — an `Option` would have forced a `clone` of a
/// `CheckResult` (which can carry a whole model) at every call site to keep the
/// fall-through value.
enum QuantSettled {
    /// The rung owns this query's fragment and is a `Decider`: its answer ends
    /// the ladder.
    Terminal(CheckResult),
    /// The rung may not end the ladder on this query. The result is handed back
    /// so the caller can still return it if nothing below decides.
    Declined(CheckResult),
}

/// `q:nat-induction` alone, run for a quantifier-free hand-off whose verdict the
/// ownership rule declined (ADR-2103).
///
/// # Why only this one rung
///
/// `q:skolem-qf` and its three siblings return a quantifier-free residual's
/// verdict, so the rungs between them and the bottom of the ladder — the
/// witness search, finite expansion, the MBQI family — have nothing to do with
/// a query that no longer has quantifiers, and re-entering
/// `finish_quantified_solve` would re-dispatch the same residual through
/// `check_with_quantifiers` for nothing. `q:nat-induction` is the exception: it
/// reads the **original** assertions, and
/// [`finish_quantified_solve_or_induct`]'s own doc says why that matters —
/// skolemization has already destroyed the negated universal the recogniser
/// matches on, which is exactly the shape this rung consumes.
fn nat_induction_after_declined_handoff(
    arena: &mut TermArena,
    original_assertions: &[TermId],
    config: &SolverConfig,
    query: ConstructSet,
    deadline: Option<Instant>,
    declined: CheckResult,
) -> CheckResult {
    let Some(induction_config) = config_with_remaining_timeout(config, deadline) else {
        return declined;
    };
    let induced = quant_rung_or_decline(
        QuantRoute::NatInduction,
        query,
        crate::nat_induction::prove_by_nat_induction(
            arena,
            original_assertions,
            &induction_config,
            check_auto,
        ),
    )
    .unwrap_or(None)
    .flatten();
    if matches!(induced, Some(CheckResult::Unsat)) {
        route_trace::record_quant_rung_result(
            route_trace::quant_rung::NAT_INDUCTION,
            &CheckResult::Unsat,
        );
        return CheckResult::Unsat;
    }
    route_trace::record_quant_rung_declined(
        route_trace::quant_rung::NAT_INDUCTION,
        DeclineReason::NotApplicable,
    );
    declined
}

/// Records a QUANTIFIED rung's `Err(SolverError::Unsupported)` (ADR-2103).
///
/// The two cases, and why only one is a bug, are [`record_route_refusal`]'s and
/// are not restated: a rung that does not own the query's constructs is
/// refusing a fragment it never claimed, and the refusal is telemetry; a rung
/// that DOES own them has refused a fragment it declared, which is an
/// inconsistency between [`quant_ownership::QuantRoute::owns`] and the rung's
/// code. The behaviour stays a decline either way — turning a declaration
/// mismatch into a verdict would be a worse failure than the one it reports.
/// Records that a quantified rung RAN and did not apply (ADR-2103).
///
/// The rungs this serves — `q:eq-partition` and `q:unsat-universal` — have no
/// error channel at all: they return `Option` / `bool` and cannot refuse a
/// fragment, so [`record_quant_route_refusal`]'s ownership branch has nothing
/// to decide. What they DID lack is any record on the declining path, so their
/// absence from a trail meant "ran and declined" and "never reached" alike.
fn record_quant_route_refusal_as_not_applicable(route: QuantRoute) {
    route_trace::record_quant_rung_declined(route.label(), DeclineReason::NotApplicable);
}

fn record_quant_route_refusal(route: QuantRoute, query: ConstructSet, message: &str) {
    let reason = match (route.kind(), route.ownership_of(query)) {
        (RouteKind::FastPath, _) | (RouteKind::Decider, Ownership::NotOwned(_)) => {
            unsupported_decline(message)
        }
        (RouteKind::Decider, Ownership::Complete) => DeclineReason::UnsupportedDetail(
            crate::route_trace::UnsupportedDetail::QuantOwnershipInconsistency(format!(
                "{QUANT_OWNERSHIP_INCONSISTENCY_MARKER}: `{}` declares it owns {}, which \
                 covers this query's {}, and then refused the fragment anyway. Either the \
                 declaration or the rung is wrong. Refusal: {message}",
                route.label(),
                route.owns(),
                query,
            )),
        ),
    };
    route_trace::record_quant_rung_declined(route.label(), reason);
}

/// A quantified rung's finished `Result`, settled by the ownership rule
/// (ADR-2103).
///
/// `Ok(None)` is a **decline**: the rung refused a fragment, the rule says that
/// refusal cannot end the ladder, and the caller continues to the next rung.
/// Any other error is an operational failure and propagates on the typed
/// channel, naming this rung.
///
/// This is [`rung_or_decline`] for the other vocabulary. Written to take the
/// finished `Result` for the same reason: the rung's own call has already run.
fn quant_rung_or_decline<T>(
    route: QuantRoute,
    query: ConstructSet,
    outcome: Result<T, SolverError>,
) -> Result<Option<T>, DispatchError> {
    match outcome {
        Ok(value) => Ok(Some(value)),
        Err(SolverError::Unsupported(message)) => {
            record_quant_route_refusal(route, query, &message);
            Ok(None)
        }
        Err(other) => Err(DispatchError::at_quant(route, other)),
    }
}

fn pending_quantified_timeout(stage: &str) -> CheckResult {
    CheckResult::Unknown(timeout_reason(format!(
        "quantified solve time budget exhausted after {stage}"
    )))
}

fn quantified_timeout(stage: &str) -> CheckResult {
    record_quantified_timeout(pending_quantified_timeout(stage))
}

fn record_quantified_timeout(result: CheckResult) -> CheckResult {
    // One sink for every budget exit of the ladder, so a file whose whole
    // budget went to the quantified rungs is attributed to them rather than to
    // whichever quantifier-free sub-route a probe last touched.
    route_trace::record_quant_rung_result(route_trace::quant_rung::TIMEOUT, &result);
    result
}

/// Retains an already-classified finite-expansion `unknown` so narrower
/// quantified fallbacks cannot replace it with an operational shape error.
/// A genuinely unsupported finite front door remains an error unless a later
/// route decides the query.
fn retained_finite_unknown(result: Result<CheckResult, SolverError>) -> Option<CheckResult> {
    match result {
        Ok(result @ CheckResult::Unknown(_)) => Some(result),
        Err(SolverError::Unsupported(_)) => None,
        _ => unreachable!("finite-result pattern admits only unknown or unsupported"),
    }
}

fn egraph_deadline_result(reason: &UnknownReason, deadline: Option<Instant>) -> Option<CheckResult> {
    deadline.filter(|&deadline| Instant::now() >= deadline)?;
    Some(CheckResult::Unknown(timeout_reason(format!(
        "quantified solve time budget exhausted after e-matching; the refuter returned [{:?}] {}",
        reason.kind, reason.detail
    ))))
}

fn run_egraph_quantified_fallback(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    query: ConstructSet,
    deadline: Option<Instant>,
    started: Instant,
) -> Result<Option<CheckResult>, DispatchError> {
    let Some(remaining_config) = config_with_remaining_timeout(config, deadline) else {
        return Ok(Some(pending_quantified_timeout("finite quantifier expansion")));
    };
    let egraph_config = quant_egraph_budget(&remaining_config);
    match prove_quantified_unsat_via_egraph(arena, assertions, &egraph_config) {
        Ok(CheckResult::Unsat) => {
            qtrace("egraph", started, "unsat");
            route_trace::record_quant_rung_result(
                route_trace::quant_rung::EGRAPH,
                &CheckResult::Unsat,
            );
            Ok(Some(CheckResult::Unsat))
        }
        // Roadmap item 1.8's one deliberately-out-of-scope line, closed here:
        // this arm recorded `NotApplicable` — a placeholder meaning "the probe
        // said this route does not match" — for a route that RAN a full
        // instantiation loop and returned its own classified `UnknownReason`.
        // The loop's reason is the answer to "why did the refuter not refute",
        // and it was being discarded one line before the only place that asks.
        // `Sat` stays `NotApplicable`: the e-graph refuter is refutation-only,
        // so a `Sat` from it is not a verdict and carries no reason to lift.
        Ok(CheckResult::Unknown(reason)) => {
            qtrace("egraph", started, "declined");
            route_trace::record_quant_rung_declined(
                route_trace::quant_rung::EGRAPH,
                DeclineReason::from_unknown(&reason),
            );
            Ok(egraph_deadline_result(&reason, deadline))
        }
        Ok(CheckResult::Sat(_)) => {
            qtrace("egraph", started, "declined");
            route_trace::record_quant_rung_declined(
                route_trace::quant_rung::EGRAPH,
                DeclineReason::NotApplicable,
            );
            Ok(None)
        }
        // ADR-2103. This arm used to branch on `mbqi_source_shape_supported`
        // and, when that said no, return a RETAINED finite-expansion `Unknown`
        // as the query's answer — ending the ladder before MBQI, the full
        // finite-model finder and ℕ-induction had run. Two of its three
        // branches already declined; the third was the exception.
        //
        // That predicate is **this route reasoning about what ANOTHER route can
        // do**, which ADR-2065's own doc comment names as the thing a route
        // cannot do soundly "and which would need re-deciding every time the
        // ladder changes". `q:egraph` is refutation-ONLY, so it owns nothing
        // and is a `FastPath`: under the ownership rule its refusal is a
        // decline, and no cross-route predicate is consulted at all.
        //
        // `finite_unknown` is not lost. `finish_quantified_solve` still holds
        // it and still ends on it when nothing below decides; what changed is
        // that declaring it final is no longer this rung's authority.
        Err(SolverError::Unsupported(message)) => {
            qtrace("egraph", started, "unsupported->decline");
            record_quant_route_refusal(QuantRoute::Egraph, query, &message);
            Ok(None)
        }
        Err(error) => Err(DispatchError::at_quant(QuantRoute::Egraph, error)),
    }
}

fn lift_quantified_handoff(
    arena: &TermArena,
    original: &[TermId],
    result: CheckResult,
    query: ConstructSet,
    deadline: Option<Instant>,
) -> CheckResult {
    match result {
        CheckResult::Sat(model) if query.contains(Construct::UninterpretedSort) => {
            crate::uf_fmf::lift_ground_model(arena, original, model, deadline)
        }
        other => other,
    }
}

/// Record a decline only for the finder that ran. Unsupported errors
/// already have an entry from `quant_rung_or_decline`. The caller records
/// successful replay in order with any deferred MBQI attempt.
fn checked_uf_finder(
    arena: &TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    query: ConstructSet,
    route: QuantRoute,
    cap: usize,
    started: Instant,
) -> Result<Option<Model>, DispatchError> {
    let stage = route.label().trim_start_matches("q:");
    let Some(candidate) = quant_rung_or_decline(
        route,
        query,
        crate::uf_fmf::find_uf_finite_model(arena, assertions, config, cap),
    )?
    else {
        qtrace(stage, started, "declined");
        return Ok(None);
    };
    let reason = match candidate {
        Err(reason) => reason,
        Ok(model) => match quant_rung_or_decline(
            route,
            query,
            crate::check_model(arena, assertions, &model),
        )? {
            Some(true) => return Ok(Some(model)),
            None => {
                qtrace(stage, started, "declined");
                return Ok(None);
            }
            Some(false) => DeclineReason::VerifierRejected(VerifierRejected::Backend(
                "UF finite model failed original assertion replay".to_owned(),
            )),
        },
    };
    qtrace(stage, started, "declined");
    route_trace::record_quant_rung_declined(route.label(), reason);
    Ok(None)
}

// A dispatch ladder's ORDER is its meaning: each rung is tried only because the
// ones above it declined, and the `q:` route records added for roadmap item 1.8
// must appear at the rung that decided, not at a helper's boundary. Splitting
// this into per-rung helpers would hide that sequence behind call sites and make
// the recording harder to audit, which is the opposite of what 1.8 was for.
// Kept flat deliberately; the lint's 100-line default does not fit this shape.
#[allow(clippy::too_many_lines)]
fn finish_quantified_solve(
    arena: &mut TermArena,
    assertions: &[TermId],
    original_assertions: &[TermId],
    config: &SolverConfig,
    query: ConstructSet,
    deadline: Option<Instant>,
) -> Result<CheckResult, DispatchError> {
    let t0 = Instant::now();
    let Some(witness_config) = config_with_remaining_timeout(config, deadline) else {
        return Ok(pending_quantified_timeout("quantifier normalization"));
    };
    if let Some(result) = quant_rung_or_decline(
        QuantRoute::ForallExistsWitness,
        query,
        crate::quant_exists_witness::decide_forall_exists_by_witness(
            arena,
            assertions,
            &witness_config,
        ),
    )?
    .flatten()
    {
        qtrace("forall-exists-witness", t0, "decided");
        route_trace::record_quant_rung_result(
            route_trace::quant_rung::FORALL_EXISTS_WITNESS,
            &result,
        );
        return Ok(result);
    }
    qtrace("forall-exists-witness", t0, "declined");
    route_trace::record_quant_rung_declined(
        route_trace::quant_rung::FORALL_EXISTS_WITNESS,
        DeclineReason::NotApplicable,
    );

    let Some(finite_config) = config_with_remaining_timeout(config, deadline) else {
        return Ok(pending_quantified_timeout("forall-exists witness search"));
    };
    match check_with_quantifiers(arena, assertions, &finite_config) {
        finite_result @ (Ok(CheckResult::Unknown(_)) | Err(SolverError::Unsupported(_))) => {
            // Derived before the move: `retained_finite_unknown` consumes the
            // result and drops the `Unsupported` message, and `NotApplicable`
            // (what this recorded) claims the probe never ran — which is the
            // opposite of what happened.
            let declined = match &finite_result {
                Ok(CheckResult::Unknown(reason)) => DeclineReason::from_unknown(reason),
                Err(SolverError::Unsupported(message)) => unsupported_decline(message),
                _ => DeclineReason::NotApplicable,
            };
            let finite_unknown = retained_finite_unknown(finite_result);
            qtrace("finite-expansion", t0, "declined");
            route_trace::record_quant_rung_declined(
                route_trace::quant_rung::FINITE_EXPANSION,
                declined,
            );
            // Pure-UF finite model finding, probed BEFORE the refutation
            // family on half the remaining budget (the `uf_fmf_probe_budget`
            // pattern): the refutation loops below reliably consume their
            // entire budget on satisfiable pure-UF queries, so a post-only
            // placement would starve. The finder applies only to the pure-UF
            // fragment (everything else declines in one cheap scan), returns
            // only an independently certified model, and is re-gated by the
            // standard `check_model` — it can only turn an eventual `unknown`
            // into a checked `sat`, never `unsat`. The certificates bind to
            // the ORIGINAL assertions, which is why it runs on those. The
            // probe-sized instance cap keeps this call from ever building a
            // ground round big enough to starve the refutation family below
            // (a measured failure mode: a 3 s ground refutation of a large
            // declared-unsat file became a wall-clock kill when the probe
            // was allowed full-sized rounds).
            // The finder runs on a THROWAWAY CLONE of the arena: its bounded
            // expansions intern thousands of encoding symbols and selector
            // terms, and letting those leak into the shared arena measurably
            // derailed the e-graph refutation downstream (a 3 s ground
            // refutation of a large declared-unsat file became `unknown`
            // with the polluted arena, and refuted again the moment the
            // probe was skipped). Term/symbol IDs coincide between the clone
            // and the original, so the returned model and its certificates
            // bind to the original assertions, and `check_model` re-gates
            // against the ORIGINAL arena.
            if let Some(probe_config) = config_with_remaining_timeout(config, deadline)
                && let Some(model) = checked_uf_finder(
                    arena,
                    original_assertions,
                    &uf_fmf_probe_budget(&probe_config),
                    query,
                    QuantRoute::UfFmfProbe,
                    crate::uf_fmf::UF_FMF_PROBE_SOLVE_ASSERTIONS,
                    t0,
                )?
            {
                qtrace("uf-fmf-probe", t0, "sat");
                let result = CheckResult::Sat(model);
                route_trace::record_quant_rung_result(
                    route_trace::quant_rung::UF_FMF_PROBE,
                    &result,
                );
                return Ok(result);
            }
            // Effort ladder (budget-monotone dispatch, after cvc5's
            // QuantifiersEngine effort passes): the model-based refuter is a
            // few *milliseconds* when its first ground candidate already
            // violates a universal, while the e-graph instantiation loop
            // reliably consumes every second it is given. Handing the e-graph
            // the full remaining budget therefore made mid-range budgets
            // strictly worse than small ones (measured: the same UF file is
            // `unsat` in 0.5 s at a 500 ms budget and `unsat` at 24 s, but
            // `unknown` at 2/5/10 s — the e-graph ate the whole window,
            // whether the 13 ms MBQI refutation ever ran depended on the
            // e-graph's own round-forecast quirks, and at 2-10 s it never did).
            // The fix is a bounded **first-refusal MBQI rung on 1/8 of the
            // remaining budget** before the e-graph pass. The e-graph then
            // keeps its established full-remaining-budget slice, so every
            // verdict it finds today it still finds; the quick rung only
            // spends a bounded fraction. The slice is a *fraction of the
            // remaining budget*, so a larger total budget gives the rung at
            // least as much time — a verdict found at budget B is not lost at
            // B' > B by rung starvation.
            if let Some(result) = quant_rung_or_decline(
                QuantRoute::MbqiQuick,
                query,
                mbqi_first_refusal(arena, assertions, original_assertions, config, deadline),
            )?
            .flatten()
            {
                return Ok(result);
            }
            if let Some(result) =
                run_egraph_quantified_fallback(arena, assertions, config, query, deadline, t0)?
            {
                return Ok(result);
            }
            let Some(mbqi_config) = config_with_remaining_timeout(config, deadline) else {
                return Ok(pending_quantified_timeout("e-matching"));
            };
            // `refused_fragment` is the TYPED half of `retained_finite_unknown`'s
            // job (ADR-2103). That helper exists so "a narrower quantified
            // fallback cannot replace an already-classified finite-expansion
            // `unknown` with an operational shape error", and the shape error it
            // means is the one the next arm manufactures. Before ADR-2103 the
            // preference was applied by `q:egraph` RETURNING the retained value
            // and ending the ladder; it is applied at the END now, where it
            // costs no rung below its turn. A flag, not a scan of the
            // `detail` string: reading a classification back out of prose is
            // ADR-2060's defect exactly.
            let mut refused_fragment = false;
            // ADR-2114: telemetry only, never a branch condition. It decides
            // one SUFFIX on the refusal sentence below and nothing else.
            let mut mbqi_entered_loop = false;
            let mbqi_result = match prove_unsat_by_mbqi_reporting(
                arena,
                assertions,
                &mbqi_config,
                &mut mbqi_entered_loop,
            ) {
                Ok(result) => result,
                // GUARD, the same rule as the e-graph rung above: MBQI refusing
                // this query's FRAGMENT is not a verdict on the query. Carry the
                // message as a first-class `unknown` so the full finite-model
                // rung below still runs and the trail still names the refusal,
                // instead of ending the ladder with an error.
                Err(SolverError::Unsupported(message)) => {
                    refused_fragment = true;
                    // ADR-2114. The sentence up to and including `{message}` is
                    // BYTE-IDENTICAL to what it was, because four committed
                    // censuses match on this prefix and on the datatype
                    // sentences inside `{message}`. The correction is appended,
                    // so a census that matched before still matches and one
                    // that wants the truth can read past it.
                    let note = mbqi_loop_note(mbqi_entered_loop);
                    CheckResult::Unknown(UnknownReason {
                        kind: UnknownKind::Incomplete,
                        detail: format!("mbqi declined an unsupported fragment: {message}{note}"),
                    })
                }
                Err(other) => return Err(DispatchError::at_quant(QuantRoute::Mbqi, other)),
            };
            qtrace("mbqi", t0, "returned");
            // ADR-1907. MBQI's route record is deliberately deferred to the end
            // of this arm so the trail's LAST WORD is MBQI rather than a
            // declined finite-model probe -- but the route trail charges a
            // segment to whoever records NEXT, so deferring the record also
            // deferred the COST, and `q:mbqi` read 0 ms on every file while its
            // seconds were billed to `q:uf-fmf-full`. Take the segment here,
            // where it is unambiguously MBQI's, and re-attach it to the record
            // below. A move, not a copy: the clock restarts, so the full
            // finite-model rung's own record ticks only its own segment and
            // `total_elapsed()` is unchanged. A no-op (not even a clock read)
            // when attribution is off.
            let mbqi_elapsed = route_trace::take_attribution_open_segment();
            match mbqi_result {
                CheckResult::Sat(model)
                    if quant_rung_or_decline(
                        QuantRoute::Mbqi,
                        query,
                        crate::check_model(arena, original_assertions, &model),
                    )?
                    .unwrap_or(false) =>
                {
                    let result = CheckResult::Sat(model);
                    // MBQI's own pass plus the `check_model` gate that ran
                    // between the take above and this record — the same total
                    // this record used to tick, now split off explicitly so the
                    // taken segment is given back rather than dropped
                    // (ADR-1907).
                    let elapsed = mbqi_elapsed + route_trace::take_attribution_open_segment();
                    route_trace::record_quant_rung_result_with_elapsed(
                        route_trace::quant_rung::MBQI,
                        &result,
                        elapsed,
                    );
                    Ok(result)
                }
                CheckResult::Sat(_) => {
                    let elapsed = mbqi_elapsed + route_trace::take_attribution_open_segment();
                    route_trace::record_quant_rung_declined_with_elapsed(
                        route_trace::quant_rung::MBQI,
                        DeclineReason::VerifierRejected(VerifierRejected::MbqiCandidateUnchecked),
                        elapsed,
                    );
                    Ok(CheckResult::Unknown(UnknownReason {
                        kind: UnknownKind::Incomplete,
                        detail:
                            "MBQI candidate lacks a checked model for the original assertion sequence"
                                .to_owned(),
                    }))
                }
                other => {
                    // Pure-UF finite model finding, the SAT-side complement of
                    // the refutation family above. Every route so far —
                    // finite expansion, the e-graph refuter, MBQI, and its
                    // terminal E-matching/instantiation fallbacks (including
                    // the "instantiation is satisfiable" decline) — has ended
                    // in `unknown`. The finder runs on the ORIGINAL
                    // assertions (so its closure axioms see every free
                    // symbol, and its certificates bind to the exact source
                    // terms), returns only an independently certified model
                    // or nothing, and the standard `check_model` gate
                    // re-validates before the verdict is emitted. It can only
                    // turn this `unknown` into a checked `sat` — never
                    // `unsat`, never an unchecked model.
                    // Same throwaway-clone isolation as the probe above: the
                    // arena outlives this solve, so the caller's next queries
                    // must not inherit the expansion junk either.
                    if matches!(other, CheckResult::Unknown(_))
                        && let Some(fmf_config) = config_with_remaining_timeout(config, deadline)
                        && let Some(model) = checked_uf_finder(
                            arena,
                            original_assertions,
                            &fmf_config,
                            query,
                            QuantRoute::UfFmfFull,
                            crate::uf_fmf::UF_FMF_FULL_SOLVE_ASSERTIONS,
                            t0,
                        )?
                    {
                        qtrace("uf-fmf-full", t0, "sat");
                        let result = CheckResult::Sat(model);
                        // The finder DECIDED, so it — not MBQI — is the trail's
                        // last word here, and the deferral below does not
                        // apply. MBQI's declined attempt is recorded first,
                        // carrying its own taken cost; this record then ticks
                        // and picks up exactly the finder's own segment
                        // (ADR-1907).
                        route_trace::record_quant_rung_result_with_elapsed(
                            route_trace::quant_rung::MBQI,
                            &other,
                            mbqi_elapsed,
                        );
                        route_trace::record_quant_rung_result(
                            route_trace::quant_rung::UF_FMF_FULL,
                            &result,
                        );
                        return Ok(result);
                    }
                    // The ladder is out of rungs above ℕ-induction; record the
                    // MBQI family's own `unknown` against MBQI rather than
                    // leaving the trail's last word to a declined probe. The
                    // record is deferred, its COST is not: `mbqi_elapsed` was
                    // taken at the pass's return, so MBQI keeps the last word
                    // AND its seconds (ADR-1907).
                    route_trace::record_quant_rung_result_with_elapsed(
                        route_trace::quant_rung::MBQI,
                        &other,
                        mbqi_elapsed,
                    );
                    // The preference `retained_finite_unknown` was written for:
                    // MBQI's own outcome here is the OPERATIONAL SHAPE ERROR it
                    // manufactured from an `Unsupported`, and the finite
                    // expansion's classified `unknown` says more. Applied only
                    // when the flag says MBQI refused a fragment, so a genuine
                    // instantiation `unknown` is never overwritten.
                    Ok(match (refused_fragment, finite_unknown) {
                        (true, Some(retained)) => retained,
                        _ => other,
                    })
                }
            }
        }
        other => {
            qtrace("finite-expansion", t0, "decided");
            if let Ok(result) = &other {
                route_trace::record_quant_rung_result(
                    route_trace::quant_rung::FINITE_EXPANSION,
                    result,
                );
            }
            // This arm is reached only on a DECISION or a non-`Unsupported`
            // error: the `Unknown` / `Unsupported` pair is matched above, which
            // is `q:finite-expansion`'s `FastPath` contract written by hand
            // long before this ADR named it.
            other.map_err(|e| DispatchError::at_quant(QuantRoute::FiniteExpansion, e))
        }
    }
}

/// `memory_limit_mb` at a front door, or `None` when it is not set or not
/// exceeded.
///
/// `SatBvBackend` probes its own three phase boundaries, but these front doors
/// reach routes that never bit-blast (simplex, strings, e-matching, the
/// quantified ladder), and those would otherwise ignore the field entirely. One
/// probe (~9.4 us) bounds every one of them to "did not arrive already over".
///
/// What happens *inside* a rung is **not** bounded by this, and
/// [`crate::memory_budget`] says so rather than implying otherwise: a faithful
/// bound needs a global allocator hook, which is an ADR-sized decision.
fn memory_budget_decline(config: &SolverConfig, phase: &str) -> Option<CheckResult> {
    crate::memory_budget::MemoryBudget::from_config(config)
        .and_then(|budget| budget.exceeded(phase))
        .map(CheckResult::Unknown)
}

/// The unified front door: decides any supported query — quantifier-free or
/// quantified, over any combination of the supported theories.
///
/// - A **quantifier-free** query is dispatched by [`check_auto`].
/// - A **quantified** query is first decided by finite-domain expansion
///   ([`check_with_quantifiers`], complete for `Bool`/`BitVec` domains); if a
///   quantifier ranges over an infinite domain (`Int`/`Real`), it falls back to
///   sound enumerative instantiation ([`prove_unsat_by_instantiation`], which
///   establishes `unsat` and otherwise reports `unknown`).
///
/// # Errors
///
/// Returns [`SolverError`] from the chosen engine; constructs outside the
/// supported fragment surface as [`SolverError::Unsupported`].
// The memory-budget probe put this at 103 lines against a 100 limit. It was at
// exactly 100 before, so the honest options were an `allow` or a refactor of a
// front door for three lines' worth of budget; five other functions in this
// module already carry the same `allow`.
pub fn solve(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<CheckResult, SolverError> {
    // ADR-2103: the quantified ladder's typed channel is converted back to the
    // caller's `SolverError` HERE and nowhere else, and to the SAME value the
    // site produced. The rung it carries exists so the compiler can enumerate
    // the sites (see [`DispatchError`]); it is not a branch condition, and
    // folding it into the message would move strings that committed censuses
    // read. This mirrors `check_auto_dispatch`'s boundary for the other ladder.
    solve_inner(arena, assertions, config).map_err(|e| e.error)
}

/// [`solve`]'s body, over the quantified ladder's **typed error channel**
/// (ADR-2103).
///
/// # Why the split
///
/// [`DispatchError`] deliberately implements no `From<SolverError>`, so inside
/// this function every `?` on a rung's `Result<_, SolverError>` and every
/// `return Err(..)` is a **type error** until its site names the rung it
/// belongs to. `rustc` prints the file and line of each one; that list is the
/// enumeration ADR-2103's exit criterion 2 asks for, and it stays produced by
/// the compiler as the ladder changes rather than being a number in a document.
///
/// ADR-2100 established the method on the other ladder and measured what a
/// scan misses: ADR-1966 counting only `?` found 37 sites where tail position
/// and `return f(..)` took the same population to 72, and warned that "any
/// future scan of this kind that counts only `?` is under-reporting by about
/// half". Nothing here counts.
#[allow(clippy::too_many_lines)]
fn solve_inner(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<CheckResult, DispatchError> {
    let deadline = config
        .timeout
        .and_then(|timeout| Instant::now().checked_add(timeout));
    if let Some(decline) = memory_budget_decline(config, "solve entry") {
        return Ok(decline);
    }
    // Arms the sampling watchdog for the whole call. The entry probe above only
    // answers "did this query ARRIVE over budget"; the watchdog is what makes
    // the field bind while a route allocates. Nested `solve`/`check_auto` calls
    // see a nonzero install depth and leave the outermost budget alone.
    let _memory_watchdog = crate::memory_budget::MemoryWatchdog::install(config);
    let is_quantified = has_quantifier(arena, assertions);
    // ITEM 1.8. The quantified ladder below sits ABOVE `check_auto`, not inside
    // it, so `with_outermost_dispatch`'s depth counter does not cover it: every
    // speculative sub-solve a rung makes (a validity check, a witness
    // validation, an MBQI ground round, an induction base/step query) used to
    // enter the attribution as an OUTERMOST dispatch and publish its whole QF
    // route trail. The file was then attributed to whichever QF route one of
    // those probes decided — on six of the twelve `uflia_induction` corpus
    // files, to a route recorded as `sat` on a file whose verdict is `unknown`.
    // Arming the guard makes those sub-solves nested in fact as well as intent;
    // the rungs below record themselves instead.
    let mut quant_ladder = route_trace::NestedDispatchGuard::arm_if(is_quantified);
    // ADR-2103's unconditional twin of the guard above; see
    // `QuantifiedLadderDepth` for why the attribution-gated one cannot carry a
    // budget policy.
    let mut quant_depth = QuantifiedLadderDepth::arm_if(is_quantified);
    // ADR-2103: the query's construct set, scanned ONCE for the whole ladder.
    // `Features::scan_within` is what every quantifier-free rung already gates
    // on, so the two ladders' declarations are stated in one vocabulary and a
    // test can check each against the scan rather than against a comment.
    //
    // Scanned only when the query is quantified: on a quantifier-free query
    // this whole ladder is skipped and the scan would be pure cost. On a
    // deadline miss the scan returns `None` and the fallback is
    // `ConstructSet::EVERY` — nothing owns it, so every non-decision declines,
    // which is the direction that can only lose completeness.
    let query = if is_quantified {
        quantified_query_constructs(arena, assertions, deadline)
    } else {
        ConstructSet::EVERY
    };
    if is_quantified {
        if quant_rung_or_decline(
            QuantRoute::GroundSubset,
            query,
            ground_subset_refutes_quantified_query(arena, assertions, config),
        )?
        .unwrap_or(false)
        {
            route_trace::record_quant_rung_result(
                route_trace::quant_rung::GROUND_SUBSET,
                &CheckResult::Unsat,
            );
            return Ok(CheckResult::Unsat);
        }
        route_trace::record_quant_rung_declined(
            route_trace::quant_rung::GROUND_SUBSET,
            DeclineReason::NotApplicable,
        );
        if quant_rung_or_decline(
            QuantRoute::BoolSkeleton,
            query,
            skeleton_refutes_quantified_query(arena, assertions, config),
        )?
        .unwrap_or(false)
        {
            route_trace::record_quant_rung_result(
                route_trace::quant_rung::BOOL_SKELETON,
                &CheckResult::Unsat,
            );
            return Ok(CheckResult::Unsat);
        }
        route_trace::record_quant_rung_declined(
            route_trace::quant_rung::BOOL_SKELETON,
            DeclineReason::NotApplicable,
        );
    }
    if let Some(result) =
        checked_quantified_fast_path(arena, assertions, config, query, is_quantified)?
    {
        if is_quantified {
            route_trace::record_quant_rung_result(
                route_trace::quant_rung::CHECKED_FAST_PATH,
                &result,
            );
        }
        return Ok(result);
    }
    if deadline.is_some_and(|deadline| Instant::now() >= deadline) {
        return Ok(quantified_timeout("checked fast paths"));
    }
    let original_assertions = assertions.to_vec();

    // Expose the exact counterexample form `not (A => B)` as `A` plus `not B`,
    // and push that negation through a leading quantifier prefix. This turns a
    // theorem-negation benchmark into the ordinary conjunction of source
    // universals and existential counterexample witnesses that the established
    // skolemization/e-matching pipeline handles. The rewrite is logical
    // equivalence; all other assertion shapes remain byte-identical.
    // `DispatchError::ladder`, not a rung: this rewrite and the skolemization
    // below prepare the assertion list for EVERY rung underneath, so a failure
    // here is not any one rung's fragment refusal. ADR-2100 classified
    // `lift_arith_ite` the same way for the same reason.
    let normalized = normalize_top_level_quantified_counterexamples(arena, assertions)
        .map_err(DispatchError::ladder)?;

    // Skolemize top-level existential assertions: `∃x. body` is equisatisfiable
    // with `body[x := fresh]` (the solver picks the witness), so this is exact and
    // — unlike finite expansion — decides infinite-domain existentials too.
    let elimination =
        eliminate_top_existentials(arena, &normalized).map_err(DispatchError::ladder)?;
    let single_witness = match elimination.witnesses.as_slice() {
        [introduced] if introduced.len() == 1 => Some(introduced[0]),
        _ => None,
    };
    drop(elimination.witnesses);
    let assertions = &elimination.assertions;

    // Lazy bit-blasting strategy (P2.1, opt-in via `SolverConfig::lazy_bv`):
    // abstract heavy BV gadgets and CEGAR-refine instead of eager-blasting the
    // multiplier "mountain" up front. Quantifier-free path only; the inner
    // abstraction solves run with the flag cleared so this hook is not re-entered,
    // and it is a safe no-op (just the heavy-op scan) when none are present.
    if config.lazy_bv && !has_quantifier(arena, assertions) {
        let result = crate::lazy_bv::solve_until(arena, assertions, config, deadline)
            .map_err(DispatchError::ladder)?
            .result;
        if is_quantified {
            let result = retain_int_witness(arena, &original_assertions, single_witness, result);
            let lifted =
                lift_quantified_handoff(arena, &original_assertions, result, query, deadline);
            route_trace::record_quant_rung_result(route_trace::quant_rung::SKOLEM_QF, &lifted);
            return Ok(lifted);
        }
        return Ok(result);
    }

    if !has_quantifier(arena, assertions) {
        let Some(remaining) = config_with_remaining_timeout(config, deadline) else {
            return Ok(quantified_timeout("existential skolemization"));
        };
        // The residual is quantifier-free and this dispatch IS the answer, so
        // the ladder guard comes off and the QF routes publish their own trail.
        // The rung then closes the trail (below), which is what makes
        // `decided_by` name the rung while the QF detail stays underneath it.
        if is_quantified {
            route_trace::record_quant_rung_probe(
                route_trace::quant_rung::SKOLEM_QF,
                "quantified input skolemized to a quantifier-free residual",
            );
        }
        quant_ladder.disarm();
        quant_depth.disarm();
        // ADR-2103 CORRECTION, and `dt_uf_gate::terminates_on_an_array_of_datatypes`
        // is what said so. This `check_auto` is the quantifier-free LADDER, not
        // a rung of this one, so an `Unsupported` out of it is that ladder's
        // terminal answer and there is nothing below to hand it to. Routing it
        // through `quant_rung_or_decline` turned ADR-1980's `propagate` lever
        // into a decline AND replaced its sentence with an invented
        // "budget exhausted" -- a message that is simply false about what
        // happened. ADR-2100 classified its own two tails the same way for the
        // same reason: "declining there would return `Ok(None)` to a ladder with
        // nothing below it and force the dispatcher to manufacture a second
        // `unknown` that says strictly less than the one it discarded".
        let result = check_auto(arena, assertions, &remaining)
            .map_err(|e| DispatchError::at_quant(QuantRoute::SkolemQf, e))?;
        let result = retain_int_witness(arena, &original_assertions, single_witness, result);
        let certified =
            certify_skolemized_negated_universals(arena, &original_assertions, result, &remaining);
        let certified = if is_quantified {
            lift_quantified_handoff(arena, &original_assertions, certified, query, deadline)
        } else {
            certified
        };
        if is_quantified {
            route_trace::record_quant_rung_result(route_trace::quant_rung::SKOLEM_QF, &certified);
        }
        // ADR-2103. The ownership rule decides whether this hand-off's verdict
        // ends the ladder. `q:skolem-qf` is declared a `Decider` over the
        // quantifier-free ladder's whole fragment, so on almost every query
        // this is `Terminal` and the behaviour is byte-identical. It declines
        // only when the query carries a class NOBODY owns — `NestedArray` or
        // `WideInt` — and then `q:nat-induction`, the one rung below that still
        // reads the ORIGINAL assertions, gets the turn it never had.
        return Ok(
            match settle_quant_rung(QuantRoute::SkolemQf, query, certified) {
                QuantSettled::Terminal(result) => result,
                QuantSettled::Declined(result) => nat_induction_after_declined_handoff(
                    arena,
                    &original_assertions,
                    config,
                    query,
                    deadline,
                    result,
                ),
            },
        );
    }

    // Valid-universal elimination (sat-side universal-closure validity check):
    // a top-level `∀x. body` with a quantifier-free body is *valid* (hence the
    // assertion is satisfiable) iff `¬body[x := c]` is UNSAT for a fresh
    // constant `c`. Proven-valid universals are replaced by `true` — exact (a
    // valid universal is true in every model) and strictly additive (a universal
    // we cannot prove valid is left untouched, so the problem is never weakened).
    // This decides standalone valid universals over Int/Real/UF that the
    // instantiation/MBQI fallback — which can only conclude `unsat`/`unknown` —
    // never reaches. The sub-checks dispatch to the quantifier-free decider only,
    // so this hook cannot re-enter itself.
    let Some(valid_config) = config_with_remaining_timeout(config, deadline) else {
        return Ok(quantified_timeout("existential skolemization"));
    };
    // The pass runs one quantifier-free SUB-SOLVE per top-level universal, each
    // handed whatever is left, so a single hard sub-query spends the ladder's
    // entire clock and every rung below it never runs. `quant_valid_universal_budget`
    // is the reserve that bounds it, and it SHIPS ON at `share = 4` (ADR-1975):
    // a quarter of what is left is held back for the rungs below. This line said
    // "under the shipped default it is the identity", which was true for the 41
    // minutes between `727c6dac5` landing the lever OFF and `55b1e5443` flipping
    // the default after the A/B, and false afterwards. The identity is now
    // `AXEYUM_QUANT_VALID_UNIVERSAL_RESERVE=off`, which is the pre-ADR-1975 code.
    let valid_config = quant_valid_universal_budget(&valid_config);
    let eliminated = match crate::quant_valid_universal::eliminate_valid_universals(
        arena,
        assertions,
        &valid_config,
    ) {
        Ok(eliminated) => eliminated,
        // GUARD. This rung proves a universal valid by a SUB-SOLVE of
        // `not body[x := c]`, so its error is about that sub-query's fragment,
        // not about this one. Propagating it ended the whole ladder.
        Err(SolverError::Unsupported(what)) => {
            route_trace::record_quant_rung_declined(
                route_trace::quant_rung::VALID_UNIVERSAL_QF,
                unsupported_decline(&what),
            );
            (assertions.clone(), false)
        }
        Err(other) => return Err(DispatchError::at_quant(QuantRoute::ValidUniversalQf, other)),
    };
    if deadline.is_some_and(|deadline| Instant::now() >= deadline) {
        return Ok(quantified_timeout("valid-universal elimination"));
    }
    let assertions: &[TermId] = &eliminated.0;
    // If every universal was eliminated, the residual is quantifier-free and the
    // ordinary QF dispatch decides it directly.
    if eliminated.1 && !has_quantifier(arena, assertions) {
        let Some(remaining) = config_with_remaining_timeout(config, deadline) else {
            return Ok(quantified_timeout("valid-universal elimination"));
        };
        route_trace::record_quant_rung_probe(
            route_trace::quant_rung::VALID_UNIVERSAL_QF,
            "every universal proven valid; quantifier-free residual",
        );
        quant_ladder.disarm();
        quant_depth.disarm();
        // The quantifier-free ladder's terminal answer; see `q:skolem-qf` above.
        let result = check_auto(arena, assertions, &remaining)
            .map_err(|e| DispatchError::at_quant(QuantRoute::ValidUniversalQf, e))?;
        let result = lift_quantified_handoff(arena, &original_assertions, result, query, deadline);
        route_trace::record_quant_rung_result(route_trace::quant_rung::VALID_UNIVERSAL_QF, &result);
        // Same hand-off shape as `q:skolem-qf` above; see the note there.
        return Ok(
            match settle_quant_rung(QuantRoute::ValidUniversalQf, query, result) {
                QuantSettled::Terminal(result) => result,
                QuantSettled::Declined(result) => nat_induction_after_declined_handoff(
                    arena,
                    &original_assertions,
                    config,
                    query,
                    deadline,
                    result,
                ),
            },
        );
    }

    // Vacuous-universal elimination: a top-level `∀x. body` (QF body) in which the
    // bound variable `x` is *truth-irrelevant* — every arithmetic atom mentioning
    // `x` has net `x`-coefficient `0` after linear normalization, and `x` appears
    // nowhere else — is logically equivalent to `body[x := 0]`. This decides the
    // residual `∀x. x + c >= x` (⟺ `c >= 0`) that skolemizing `∃y.∀x. x + y >= x`
    // leaves, which the *valid*-universal pass cannot (it is not valid). Exact
    // (changes no model) and strictly additive (a universal not proven vacuous is
    // left untouched), so it never weakens the problem nor risks a wrong verdict.
    // A rung's own refusal, so under the ownership rule it is a decline -- and
    // the value a decline carries is the UN-ELIMINATED assertion list, which is
    // what the `q:valid-universal-qf` GUARD one rung above has always returned.
    // Returning a manufactured `quantified_timeout` here instead would report a
    // clock that had not run out.
    let vacuous = quant_rung_or_decline(
        QuantRoute::VacuousUniversalQf,
        query,
        crate::quant_vacuous_universal::eliminate_vacuous_universals(arena, assertions),
    )?
    .unwrap_or_else(|| (assertions.to_vec(), false));
    let assertions: &[TermId] = &vacuous.0;
    if vacuous.1 && !has_quantifier(arena, assertions) {
        let Some(remaining) = config_with_remaining_timeout(config, deadline) else {
            return Ok(quantified_timeout("vacuous-universal elimination"));
        };
        route_trace::record_quant_rung_probe(
            route_trace::quant_rung::VACUOUS_UNIVERSAL_QF,
            "every universal truth-irrelevant in its binder; quantifier-free residual",
        );
        quant_ladder.disarm();
        quant_depth.disarm();
        // The quantifier-free ladder's terminal answer; see `q:skolem-qf` above.
        let result = check_auto(arena, assertions, &remaining)
            .map_err(|e| DispatchError::at_quant(QuantRoute::VacuousUniversalQf, e))?;
        let result = lift_quantified_handoff(arena, &original_assertions, result, query, deadline);
        route_trace::record_quant_rung_result(
            route_trace::quant_rung::VACUOUS_UNIVERSAL_QF,
            &result,
        );
        // Same hand-off shape as `q:skolem-qf` above; see the note there.
        return Ok(
            match settle_quant_rung(QuantRoute::VacuousUniversalQf, query, result) {
                QuantSettled::Terminal(result) => result,
                QuantSettled::Declined(result) => nat_induction_after_declined_handoff(
                    arena,
                    &original_assertions,
                    config,
                    query,
                    deadline,
                    result,
                ),
            },
        );
    }

    // Exact finite equality partition (ADR-0101): a closed Bool/Int formula in
    // which every Int binder is observed only through equality to explicit
    // constants has finitely many behavioral cells. Search returns a verdict
    // only after the independent original-IR checker accepts its certificate.
    if crate::quant_eq_partition_search::equality_partition_refutation(arena, assertions).is_some()
    {
        route_trace::record_quant_rung_result(
            route_trace::quant_rung::EQ_PARTITION,
            &CheckResult::Unsat,
        );
        return Ok(CheckResult::Unsat);
    }
    // ADR-2103. This rung recorded ONLY when it decided, so its absence from a
    // trail meant "declined" and "never ran" indistinguishably. This lane's own
    // sizing script had to exclude six such rungs by name (`SILENT_ON_DECLINE`)
    // before it could tell a skipped rung from a silent one, and a consumer
    // that did not know to would read every quantified row as a candidate.
    // The record is free when attribution is off -- `record_quant_rung_declined`
    // tests one `Cell<bool>` and returns.
    record_quant_route_refusal_as_not_applicable(QuantRoute::EqPartition);

    // Unsatisfiable-universal detection: a top-level `∀x. (c·x ⋈ t)` whose body
    // is a *single* linear arithmetic atom in which `x` genuinely appears (net
    // coefficient `c ≠ 0`), `t` is `x`-free, and `⋈ ∈ {<, ≤, >, ≥, =}` (never
    // `≠`) is **false in every model** — an unbounded linear function of `x`
    // cannot satisfy a one-sided bound or an equality for *all* `x`. So such an
    // assertion makes the whole query `unsat`. This runs *after* the vacuous
    // pass so the complementary `c = 0` case is already rewritten away (no
    // overlap), and decides standalone `∀x. x > 0`, `∀x. 2·x = 5`, `∀x. x ≤ y`,
    // and the residual of `∃y.∀x. x ≤ y` (after `∃`-skolemization). Strictly
    // additive: only ever `unknown` → `unsat` for the proven-always-false shape.
    if crate::quant_unsat_universal::detect_unsatisfiable_universal(arena, assertions) {
        route_trace::record_quant_rung_result(
            route_trace::quant_rung::UNSAT_UNIVERSAL,
            &CheckResult::Unsat,
        );
        return Ok(CheckResult::Unsat);
    }
    // Same silent-decline gap as `q:eq-partition` above.
    record_quant_route_refusal_as_not_applicable(QuantRoute::UnsatUniversal);

    // Single-variable real Fourier-Motzkin: a top-level `∀x:Real. φ` with a
    // quantifier-free body over linear real atoms is decided *exactly* by
    // eliminating `x` from `¬φ` (since `∀x. φ ⟺ ¬∃x. ¬φ`, and real FM is exact).
    // This decides the *multi-atom* real universals the vacuous and
    // unsat-single-atom passes above decline — e.g. `∀x. (x ≥ 0 ∧ x ≤ 10)`
    // (false ⇒ unsat) and `∀x. (x ≤ 0 ∨ x > 0)` (valid ⇒ rewrites to `true`).
    // Per-assertion: an `unsat` result decides the whole query; a `Rewrite`
    // replaces the universal with an equivalent `x`-free term that re-dispatches.
    // Strictly additive — every shape outside the exactly-eliminable real
    // fragment declines and is left byte-identical.
    //
    // Integer universals get a *sound one-directional* extension: a top-level
    // `∀x:Int. φ` is run through the same FM core treating `x` as a real, and
    // rewritten to `true` *iff* the real relaxation `∀x:Real. φ` is **valid**
    // (`Int ⊆ Real`, so a real-valid universal is integer-valid). This is the
    // ONLY verdict the integer path may act on: a real-`unsat` or a non-trivial
    // real-residual would be *unsound* on `ℤ` (the integer universal can still
    // hold in the gaps between integers, e.g. `∀x:Int. (x ≤ 0 ∨ x ≥ 1)`), so
    // those decline and the integer universal is left to the other passes. The
    // integer path runs *after* `quant_unsat_universal` above, so an
    // integer-false *single-atom* universal (`∀x:Int. x > 0`) is already
    // decided `unsat` there and never reaches here. Strictly additive: only
    // ever `unknown` → `true`-rewrite, never an `unsat`, never a wrong `sat`.
    let mut fm_rewritten: Vec<TermId> = Vec::with_capacity(assertions.len());
    let mut fm_changed = false;
    for &assertion in assertions {
        let outcome = crate::quant_fourier_motzkin::eliminate_real_universal(arena, assertion)
            // The real path declines `Sort::Int` universals. For a *closed*
            // integer universal (body mentions only `x`), the exact integer-
            // emptiness decision below decides BOTH verdicts — including the
            // inter-integer-gap cases the real relaxation declines (e.g.
            // `∀x:Int. (x ≤ 0 ∨ x ≥ 1)` is real-invalid but integer-valid).
            .or_else(|| {
                crate::quant_fourier_motzkin::eliminate_int_universal_closed(arena, assertion)
            })
            // On a decline from the closed path (an *open* integer universal,
            // whose bounds are symbolic), fall back to the sound one-directional
            // relaxation (valid-only ⇒ `true`-rewrite) the open case still needs.
            .or_else(|| {
                crate::quant_fourier_motzkin::eliminate_int_universal_valid(arena, assertion)
            })
            // Finally, the open *constant-width-gap* path: an `∀x:Int. φ` whose
            // `¬φ` clauses are symbolic intervals `[L, U]` of *constant* width
            // `U − L` over *integer-valued* endpoints. Integer content of such an
            // interval is translation-invariant, so it is the same for every
            // (integer) parameter assignment — decided exactly from the width and
            // strictness. Decides the gap the closed and relaxation paths both
            // decline, e.g. `∀x:Int. (x ≤ y ∨ x ≥ y + 2)` (open `(y, y + 2)`,
            // width 2, always holds `y + 1`) ⇒ `unsat`; `∀x:Int. (x ≤ y ∨ x ≥
            // y + 1)` (open `(y, y + 1)`, width 1, no integer) ⇒ `true`-rewrite.
            // Strictly additive: only ever `unknown` → a provably-correct verdict;
            // any clause outside the constant-width / integer-valued fragment (a
            // symbolic-width interval like `(y, z + 2)` with distinct params)
            // declines and is left byte-identical.
            .or_else(|| {
                crate::quant_fourier_motzkin::eliminate_int_universal_open_gap(arena, assertion)
            });
        match outcome {
            Some(crate::quant_fourier_motzkin::FmOutcome::Unsat) => {
                route_trace::record_quant_rung_result(
                    route_trace::quant_rung::FOURIER_MOTZKIN,
                    &CheckResult::Unsat,
                );
                return Ok(CheckResult::Unsat);
            }
            Some(crate::quant_fourier_motzkin::FmOutcome::Rewrite(chi)) => {
                fm_changed = true;
                fm_rewritten.push(chi);
            }
            None => fm_rewritten.push(assertion),
        }
    }
    let fm_assertions: &[TermId] = if fm_changed {
        &fm_rewritten
    } else {
        assertions
    };
    if fm_changed && !has_quantifier(arena, fm_assertions) {
        let Some(remaining) = config_with_remaining_timeout(config, deadline) else {
            return Ok(quantified_timeout("Fourier-Motzkin elimination"));
        };
        route_trace::record_quant_rung_probe(
            route_trace::quant_rung::FOURIER_MOTZKIN,
            "universals eliminated by Fourier-Motzkin; quantifier-free residual",
        );
        quant_ladder.disarm();
        quant_depth.disarm();
        // The quantifier-free ladder's terminal answer; see `q:skolem-qf` above.
        let result = check_auto(arena, fm_assertions, &remaining)
            .map_err(|e| DispatchError::at_quant(QuantRoute::FourierMotzkin, e))?;
        route_trace::record_quant_rung_result(route_trace::quant_rung::FOURIER_MOTZKIN, &result);
        // Same hand-off shape as `q:skolem-qf` above; see the note there.
        return Ok(
            match settle_quant_rung(QuantRoute::FourierMotzkin, query, result) {
                QuantSettled::Terminal(result) => result,
                QuantSettled::Declined(result) => nat_induction_after_declined_handoff(
                    arena,
                    &original_assertions,
                    config,
                    query,
                    deadline,
                    result,
                ),
            },
        );
    }
    let assertions = fm_assertions;

    // Bounded `∀∃` witness synthesis (sat-side, one-directional): a prenex
    // `∀x⃗. ∃z. body` query whose inner existential `z` (Int/Real) is bounded by
    // clean `±1`-coefficient linear atoms is decided **Sat** by synthesizing a
    // Skolem witness `z := g(x⃗)`. The checked identity subclass also admits an
    // exact same-width BV universal witness. This decides
    // `∀x:Int. ∃z:Int. z > x` (g = x + 1), `issue4328-nqe` (b = a), and similar
    // shapes the finite-expansion / MBQI / e-matching fallbacks — which have no
    // sat-side ∀∃ decision — only ever report `unknown`.
    // Strictly additive and strictly one-directional: it returns `Sat` only for a
    // validated witness and otherwise declines (never `unsat`, never a wrong `sat`),
    // so it is safe to try before the refutation fallbacks. The validity sub-check
    // dispatches to the quantifier-free decider only, so it cannot re-enter here.
    finish_quantified_solve_or_induct(
        arena,
        assertions,
        &original_assertions,
        config,
        query,
        deadline,
    )
}

/// [`finish_quantified_solve`], then the last rung of the quantified ladder:
/// ℕ-induction over a guarded negated universal
/// ([`crate::nat_induction::prove_by_nat_induction`]).
///
/// Placed last because it is the most expensive thing here that is not a search
/// loop — it discharges two whole sub-queries through [`check_auto`] — and
/// because everything above it decides strictly more shapes. It is also the only
/// route in `solve` that can reach a goal pinned *only* by recursion equations:
/// `f(0) = 0` plus `∀k ≥ 0. f(k+1) = f(k) + 2` does not entail `∀n ≥ 0. f(n) = 2n`
/// by any finite instantiation, so the finite-expansion / e-graph / MBQI family
/// above cannot refute its negation and reports `unknown` — which is exactly the
/// input this rung consumes.
///
/// # Why `original_assertions`
///
/// **Not** the `assertions` the caller has been threading through the pipeline.
/// By this point `normalize_top_level_quantified_counterexamples` has turned
/// every `¬∀n. body` into `∃n. ¬body` and `eliminate_top_existentials` has turned
/// *that* into a ground `¬body[n := !sk_0]`. The negated universal the recogniser
/// matches on no longer exists in `assertions`; handed those, the route finds
/// nothing and declines on every input. The raw assertion sequence still carries
/// the shape, and the route's own soundness argument is stated against it.
///
/// # One direction only
///
/// `Unknown` → `Unsat`, and nothing else. A `sat` or an `unsat` already formed
/// upstream is returned untouched, so no verdict this function sees can change.
/// A backend error from the sub-queries is swallowed rather than propagated: the
/// caller already has a well-formed `unknown`, and losing it to an error raised
/// by a speculative rung would be a regression, not a report.
fn finish_quantified_solve_or_induct(
    arena: &mut TermArena,
    assertions: &[TermId],
    original_assertions: &[TermId],
    config: &SolverConfig,
    query: ConstructSet,
    deadline: Option<Instant>,
) -> Result<CheckResult, DispatchError> {
    let result = finish_quantified_solve(
        arena,
        assertions,
        original_assertions,
        config,
        query,
        deadline,
    )?;
    if !matches!(result, CheckResult::Unknown(_)) {
        return Ok(result);
    }
    let Some(induction_config) = config_with_remaining_timeout(config, deadline) else {
        // ADR-2103 FOUND THIS BY SIZING, not by reading. This is the ONE budget
        // exit in the quantified ladder that did not record anything: every
        // other one goes through `quantified_timeout`, which records
        // `q:timeout`. So a file whose clock ran out exactly here was invisible
        // to the sink that exists to catch it, and the lane's own ceiling
        // script read 53 of 482 rows as "a rung stopped the ladder" when all 53
        // were at the 24 s budget (24,015-24,950 ms of trail time). That is
        // 11 % of the population and 48 of `UF`'s 108 — a census keyed on
        // `q:timeout` under-reported the ladder's budget exits by that much.
        // The inner ladder may already have identified the expiring
        // stage. Publish once here and never credit stages it did not run.
        if matches!(&result, CheckResult::Unknown(reason) if reason.kind == UnknownKind::Timeout) {
            return Ok(record_quantified_timeout(result));
        }
        return Ok(quantified_timeout("quantified search before induction"));
    };
    let t0 = Instant::now();
    // The route's only verdict is `unsat`, and it is spelled out here rather
    // than passed through, so a future widening of its return type cannot start
    // emitting `sat` from this rung without this line changing too.
    // ADR-2103. The outcome used to be matched with `if let Ok(Some(Unsat))`,
    // which SWALLOWS every error: a refusal by this rung left no trace at all,
    // and ADR-2060 measured what that costs (one give-up string standing for 28
    // program points). `quant_rung_or_decline` names the rung, records the
    // refusal, and -- because `q:nat-induction` is refutation-only and owns
    // nothing -- still declines, so the caller's already-formed `unknown` is
    // returned exactly as before. The `?` is safe: only a NON-`Unsupported`
    // error reaches it, and that was never a verdict.
    let induced = quant_rung_or_decline(
        QuantRoute::NatInduction,
        query,
        crate::nat_induction::prove_by_nat_induction(
            arena,
            original_assertions,
            &induction_config,
            check_auto,
        ),
    )
    .unwrap_or(None)
    .flatten();
    if matches!(induced, Some(CheckResult::Unsat)) {
        qtrace("nat-induction", t0, "unsat");
        route_trace::record_quant_rung_result(
            route_trace::quant_rung::NAT_INDUCTION,
            &CheckResult::Unsat,
        );
        return Ok(CheckResult::Unsat);
    }
    qtrace("nat-induction", t0, "declined");
    route_trace::record_quant_rung_declined(
        route_trace::quant_rung::NAT_INDUCTION,
        DeclineReason::NotApplicable,
    );
    Ok(result)
}

/// Extracts a **minimal unsatisfiable core** of `assertions`: the indices of a
/// jointly-unsatisfiable subset in which every member is necessary (dropping any
/// one makes the rest satisfiable or undecided). Theory-agnostic — it works for
/// any query [`solve`] can decide.
///
/// The algorithm is deletion-based: starting from the full (unsat) set, it tries
/// removing each assertion in turn and keeps the removal only when the remainder
/// is still **definitively** `unsat` (an `unknown` remainder is conservatively
/// kept, so the result is always a genuine core). It costs `O(n)` solver calls
/// for `n` assertions and re-decides the final core as a defensive self-check.
///
/// Returns `Ok(None)` when the whole set is satisfiable or could not be decided
/// (`unknown`), so there is no core to report.
///
/// # Errors
///
/// Returns [`SolverError::Unsupported`] for queries outside the supported
/// fragment, or [`SolverError`] from the underlying engine, including a
/// [`SolverError::Backend`] if the extracted core fails to re-decide as `unsat`.
pub fn unsat_core(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<Option<Vec<usize>>, SolverError> {
    // Only an unsatisfiable query has a core.
    if !matches!(solve(arena, assertions, config)?, CheckResult::Unsat) {
        return Ok(None);
    }

    // Deletion-based minimization over the assertion indices, in a fixed order
    // for determinism. `core` always denotes an unsatisfiable subset.
    let mut core: Vec<usize> = (0..assertions.len()).collect();
    for candidate in 0..assertions.len() {
        if !core.contains(&candidate) {
            continue;
        }
        let trial: Vec<TermId> = core
            .iter()
            .filter(|&&i| i != candidate)
            .map(|&i| assertions[i])
            .collect();
        // Keep the removal only if the smaller set is *definitively* unsat; an
        // `unknown` remainder cannot justify dropping the assertion.
        if !trial.is_empty() && matches!(solve(arena, &trial, config)?, CheckResult::Unsat) {
            core.retain(|&i| i != candidate);
        }
    }

    // Defensive self-check: the minimized subset must still be unsat.
    let subset: Vec<TermId> = core.iter().map(|&i| assertions[i]).collect();
    if !matches!(solve(arena, &subset, config)?, CheckResult::Unsat) {
        return Err(SolverError::Backend(
            "unsat-core self-check failed: extracted core is not unsatisfiable".to_owned(),
        ));
    }
    Ok(Some(core))
}

// With just one directly quantified assertion its binder cannot occur
// free elsewhere. Preserve the actual Skolem value under that binder,
// without relying on symbol names or changing any free assignment.
fn retain_int_witness(
    arena: &TermArena,
    original: &[TermId],
    fresh: Option<SymbolId>,
    mut result: CheckResult,
) -> CheckResult {
    if let (Some(fresh), [assertion], CheckResult::Sat(model)) = (fresh, original, &mut result)
        && let Some(value @ Value::Int(_)) = model.get(fresh)
        && let Some((binder, _, _)) = crate::quant_sat_cert::int_witness_body(arena, *assertion)
    {
        model.set(binder, value);
    }
    result
}

/// Attaches a checked BV certificate after top-level skolemization.
///
/// `∃x. B` is replaced by `B[x := s]` for a fresh constant, which is
/// equisatisfiable and lets the quantifier-free dispatch decide it. The model
/// that comes back interprets `s`, so it *is* the existential witness — but it
/// is a model of the **skolemized** query, and `check_model` replays against the
/// **original**. For a directly negated universal `¬∀x. B` (the normalized form
/// of a counterexample query) that replay has to enumerate `x`'s whole domain,
/// which is fine at 8 or 16 bits and impossible at 32. The verdict and the model
/// were both correct; only the evidence was missing, so a caller could not tell
/// an unverifiable `sat` from a verified one.
///
/// This re-derives the witness through the same checked route the certified
/// search uses, so the returned `sat` carries evidence `check_model` accepts at
/// every width. It is strictly additive: a shape that does not match, or a
/// witness that fails its own check, leaves the result exactly as it was.
fn certify_skolemized_negated_universals(
    arena: &TermArena,
    original_assertions: &[TermId],
    result: CheckResult,
    config: &SolverConfig,
) -> CheckResult {
    let CheckResult::Sat(mut model) = result else {
        return result;
    };
    let assignment = model.to_assignment();
    for &assertion in original_assertions {
        if model
            .quantified_bv_model_sat_certificate(assertion)
            .is_some()
            || crate::quant_bv_model_sat_cert::direct_negated_universal(arena, assertion).is_none()
        {
            continue;
        }
        let Some(free) = crate::quant_bv_model_sat_cert::admitted_free_bv_symbols(arena, assertion)
        else {
            continue;
        };
        let Some(free_values) = free
            .iter()
            .map(|&symbol| assignment.get(symbol).map(|value| (symbol, value)))
            .collect::<Option<Vec<_>>>()
        else {
            continue;
        };
        // The witness search pins exactly these free values, so `all_values` and
        // `free_values` coincide here; the certified search passes a wider
        // candidate assignment.
        // A declined or failed witness search is not a soundness event: the
        // verdict stands on skolemization, which is trusted. Leave the model as
        // it was rather than weakening a correct answer.
        if let Ok(Some(certificate)) =
            crate::quant_bv_model_sat_search::find_negated_universal_witness(
                arena,
                assertion,
                free_values.clone(),
                &free_values,
                config,
            )
        {
            model.set_quantified_bv_model_sat_certificate(certificate);
        }
    }
    CheckResult::Sat(model)
}

/// What a top-level existential elimination did, recorded **without any
/// `TermId` of its own product**.
///
/// A certificate for a refutation of the *skolemized* query has to explain the
/// difference between that query and the caller's, and it cannot do so with
/// ids: the skolemized assertions and the witness terms are created during the
/// producing solve, so their ids name nothing in a checker's arena (which is a
/// fresh parse of the same file, deliberately — see
/// [`crate::quant_instance_set_cert`]). What *is* portable is the shape of the
/// elimination: assertion `i` lost `witnesses[i].len()` existential binders,
/// outermost first. A checker re-runs [`eliminate_top_existentials`] on the
/// caller's assertions, obtains its **own** `assertions` and its **own**
/// witnesses at the same positions, and reads the certificate's positional
/// references against those.
///
/// Freshness — the soundness condition for eliminating `∃` — needs no recording
/// for the same reason: whoever runs this function introduces the witnesses
/// itself, into its own arena, through the unused-name probe below.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct SkolemElimination {
    /// The skolemized assertions, positionally parallel to the input.
    pub(crate) assertions: Vec<TermId>,
    /// Witness symbols introduced for each input assertion, outermost binder
    /// first. Empty for an assertion with no top-level existential, which is
    /// the overwhelmingly common case and leaves that assertion untouched.
    pub(crate) witnesses: Vec<Vec<axeyum_ir::SymbolId>>,
}

/// Replace each top-level existential with a fresh constant and report
/// the introduced symbols per assertion. See [`SkolemElimination`].
pub(crate) fn eliminate_top_existentials(
    arena: &mut TermArena,
    assertions: &[TermId],
) -> Result<SkolemElimination, SolverError> {
    let err = |e: axeyum_ir::IrError| SolverError::Backend(e.to_string());
    let mut out = Vec::with_capacity(assertions.len());
    let mut witnesses = Vec::with_capacity(assertions.len());
    let mut k = 0u32;
    for &a in assertions {
        let mut current = a;
        let mut introduced = Vec::new();
        #[allow(clippy::while_let_loop)] // explicit loop reads clearer with the let-else below
        loop {
            let TermNode::App {
                op: Op::Exists(sym),
                args,
            } = arena.node(current)
            else {
                break;
            };
            let (sym, body) = (*sym, args[0]);
            let sort = arena.symbol(sym).1;
            // `k` restarts on every call while `declare_internal` persists for the
            // life of the arena, so a second call over the same arena would reuse
            // `!sk_3` — hard-erroring when the sorts differ, and silently making
            // two unrelated existentials share one witness when they match. Probe
            // for an unused name instead; this stays deterministic because it
            // depends only on the arena contents and the traversal order. The
            // probe must be `find_internal_symbol` -- `find_symbol` only sees
            // user-declared names, so it is blind to everything declared here.
            let skolem = loop {
                let candidate = format!("!sk_{k}");
                k += 1;
                if arena.find_internal_symbol(&candidate).is_none() {
                    break arena.declare_internal(&candidate, sort).map_err(err)?;
                }
            };
            let bound = arena.var(sym);
            let fresh = arena.var(skolem);
            introduced.push(skolem);
            let mut map: HashMap<TermId, TermId> = HashMap::new();
            map.insert(bound, fresh);
            let mut memo: HashMap<TermId, TermId> = HashMap::new();
            current = replace_subterms(arena, body, &map, &mut memo).map_err(err)?;
        }
        out.push(current);
        witnesses.push(introduced);
    }
    Ok(SkolemElimination {
        assertions: out,
        witnesses,
    })
}

fn normalize_top_level_quantified_counterexamples(
    arena: &mut TermArena,
    assertions: &[TermId],
) -> Result<Vec<TermId>, SolverError> {
    let err = |e: axeyum_ir::IrError| SolverError::Backend(e.to_string());
    let mut out = Vec::with_capacity(assertions.len() + 1);
    for &assertion in assertions {
        let implication = match arena.node(assertion) {
            TermNode::App {
                op: Op::BoolNot,
                args,
            } => Some(args[0]),
            _ => None,
        };
        let Some(implication) = implication else {
            out.push(assertion);
            continue;
        };
        let sides = match arena.node(implication) {
            TermNode::App {
                op: Op::BoolImplies,
                args,
            } if args.len() == 2 => Some((args[0], args[1])),
            _ => None,
        };
        let Some((antecedent, consequent)) = sides else {
            if matches!(
                arena.node(implication),
                TermNode::App {
                    op: Op::Forall(_) | Op::Exists(_),
                    ..
                }
            ) {
                out.push(negate_quantifier_prefix(arena, implication).map_err(err)?);
            } else {
                out.push(assertion);
            }
            continue;
        };
        out.push(antecedent);
        out.push(negate_quantifier_prefix(arena, consequent).map_err(err)?);
    }
    Ok(out)
}

fn negate_quantifier_prefix(
    arena: &mut TermArena,
    mut term: TermId,
) -> Result<TermId, axeyum_ir::IrError> {
    let mut prefix = Vec::new();
    loop {
        match arena.node(term) {
            TermNode::App {
                op: Op::Forall(symbol),
                args,
            } => {
                prefix.push((true, *symbol));
                term = args[0];
            }
            TermNode::App {
                op: Op::Exists(symbol),
                args,
            } => {
                prefix.push((false, *symbol));
                term = args[0];
            }
            _ => break,
        }
    }
    let mut negated = arena.not(term)?;
    for (was_forall, symbol) in prefix.into_iter().rev() {
        negated = if was_forall {
            arena.exists(symbol, negated)?
        } else {
            arena.forall(symbol, negated)?
        };
    }
    Ok(negated)
}

/// Whether any assertion contains a quantifier.
fn has_quantifier(arena: &TermArena, assertions: &[TermId]) -> bool {
    let mut seen = std::collections::BTreeSet::new();
    let mut stack = assertions.to_vec();
    while let Some(term) = stack.pop() {
        if !seen.insert(term) {
            continue;
        }
        if let TermNode::App { op, args } = arena.node(term) {
            if matches!(op, Op::Forall(_) | Op::Exists(_)) {
                return true;
            }
            stack.extend(args.iter().copied());
        }
    }
    false
}

/// Decides any supported quantifier-free query, dispatching to the appropriate
/// engine: the lazy-SMT loop when reals are present (combined with the
/// bit-blasted theories), the bit-blasting composition otherwise. Integer
/// reasoning uses the default bounded bit-blasting width ([`DEFAULT_INT_WIDTH`]);
/// use the specific entry points for finer control.
///
/// # Errors
///
/// Returns [`SolverError::Unsupported`] for queries outside the supported
/// fragment, or [`SolverError`] from the chosen engine.
pub fn check_auto(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<CheckResult, SolverError> {
    // Front-door route attribution (ADR-1760), opt-in and OFF by default. When a
    // `RouteAttributionGuard` is live on this thread, the OUTERMOST `check_auto`
    // takes its result from `check_auto_explained` and publishes that call's
    // trace into the thread-local attribution, so the shipped front door
    // (`solve_smtlib`, as `smtcomp_cli` runs it) can say which route decided the
    // file. It does NOT change the answer: `check_auto_explained` returning the
    // same verdict as `check_auto` for every query is exactly the invariant
    // `route_trace` exists to uphold and `tests/route_trace.rs` pins.
    //
    // Nested `check_auto` calls (a route solving a sub-query — IMC, PDR,
    // quantifier instantiation, the refuters) take the plain path unchanged;
    // their dispatch is internal detail of the route that made them, and
    // publishing them would bury the top-level decision under whichever route
    // recursed the most.
    //
    // With the guard off this is one thread-local `Cell<bool>` read.
    //
    // Guard before delegation. The attributed path calls the private parts
    // function, so it shares this watchdog and never samples entry RSS twice.
    if let Some(decline) = memory_budget_decline(config, "check_auto entry") {
        return Ok(decline);
    }
    // Same reason as in `solve`, and it has to be here TOO rather than only
    // there: `check_auto` is a front door in its own right (the SMT-LIB path,
    // every `-p axeyum-solver` consumer that skips the quantifier ladder), so a
    // watchdog armed only in `solve` would leave those callers exactly as
    // unbounded as before.
    let _memory_watchdog = crate::memory_budget::MemoryWatchdog::install(config);
    if let Some(attributed) = route_trace::with_outermost_dispatch(|outermost| {
        if !outermost {
            return None;
        }
        // Absorbed on BOTH paths. `Result::inspect` was used here, which does
        // not run on `Err`, so a dispatch that errored published nothing at
        // all — measured 2026-09-11 as the reason 70 of the 81 `QF_DT`
        // addressable-gap files printed a route trail holding one `fd:parse`
        // probe and no route. See `check_auto_explained_parts`.
        let (result, trace) = check_auto_explained_parts(arena, assertions, config);
        route_trace::absorb_dispatch_trace(&trace);
        Some(result)
    }) {
        return attributed;
    }
    // Thin wrapper: the *same* dispatch as `check_auto_explained`, with no trace
    // recorder. The recorder is a pure side effect at the existing decide/decline
    // sites — it never participates in a branch condition — so this returns
    // byte-for-byte the verdict `check_auto_explained` does (verdict invariance,
    // pinned by `tests/route_trace.rs`).
    // The caller's budget is a WALL-CLOCK deadline for the whole call, not a fresh
    // allowance per fallback rung (see `fallback_deadline`).
    // (The `memory_budget_decline` entry guard that used to sit here now runs
    // ABOVE the attribution branch, so BOTH paths are gated by it rather than
    // only this one — see the comment there.)
    let deadline = fallback_deadline(config);
    let result = check_auto_with_recorder(arena, assertions, config, &mut None)?;
    if matches!(result, CheckResult::Unknown(_)) {
        // Integer-algebraic identity refutation (QF_NIA): cheap, exact, unsat-only.
        if crate::nra_real_root::integer_algebraic_refutation_within(arena, assertions, deadline) {
            return Ok(CheckResult::Unsat);
        }
        if let Some(unsat) = try_conjunct_refutation(arena, assertions, config, deadline)? {
            return Ok(unsat);
        }
        if let Some(verdict) = try_disjunct_refutation(arena, assertions, config, deadline)? {
            return Ok(verdict);
        }
        if let Some(verdict) = try_finite_domain_split(arena, assertions, config, deadline)? {
            return Ok(verdict);
        }
    }
    Ok(result)
}

/// The wall-clock deadline the post-dispatch fallback chain
/// ([`try_conjunct_refutation`], [`try_disjunct_refutation`],
/// [`try_finite_domain_split`]) must respect, taken at ENTRY so it covers the main
/// dispatch too.
///
/// Each rung used to read `config.timeout` directly, i.e. to award itself a FRESH
/// full budget after the main solve had already spent one — and the rungs recurse
/// into `check_auto`, which re-enters the chain. Measured, a caller asking for 24 s
/// could burn well over 60 s (one file took 400 s) while a sibling front end that
/// enforced its own limit finished on time. `check_auto`/`check_auto_explained` are
/// public API, so every consumer inherited the overrun. This is the same defect
/// class as a phase ignoring the caller's parse deadline, and the fix is the same:
/// one deadline, taken once, threaded down.
///
/// The per-rung SHARE is still sized from the caller's original budget (so a rung
/// reached with plenty of time left behaves exactly as before), but every
/// individual sub-solve is additionally clamped to what remains before the
/// deadline, and the chain stops the moment it passes. Bounding the total instead
/// of shrinking the share is what keeps the rungs' existing solving power.
///
/// `None` (an unbounded query) keeps the existing behaviour: the rungs decline
/// outright rather than launch unbounded sub-solves.
fn fallback_deadline(config: &SolverConfig) -> Option<Instant> {
    config.timeout.and_then(|t| Instant::now().checked_add(t))
}

/// The budget still available before `deadline`, or `None` when it has passed (or
/// was never set). Every fallback sub-solve is clamped to this, so the chain as a
/// whole cannot outlive the caller's request.
fn remaining_before(deadline: Option<Instant>) -> Option<Duration> {
    let remaining = deadline?.checked_duration_since(Instant::now())?;
    if remaining.is_zero() {
        None
    } else {
        Some(remaining)
    }
}

/// Last-resort refutation for a `unknown` verdict: flatten the top-level
/// conjuncts and solve each ALONE with a small budget. If any single conjunct is
/// `unsat`, the whole conjunction is `unsat` — sound, because the dropped
/// conjuncts only ADD constraints (an unsat sub-system stays unsat under more
/// constraints). Only fires with ≥ 2 conjuncts (nothing to gain otherwise) under
/// a finite budget; the recursion terminates because a single-conjunct sub-solve
/// re-enters here, sees `< 2`, and stops. A `sat` conjunct is ignored (it says
/// nothing about the conjunction). Decides `issue3480`-style queries where one
/// conjunct (`a = 7 − a²`, no integer root) is alone unsat but buried in an `and`
/// beside constraints that route the whole query to `unknown`.
fn try_conjunct_refutation(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    deadline: Option<Instant>,
) -> Result<Option<CheckResult>, SolverError> {
    let Some(total) = config.timeout else {
        return Ok(None); // unbounded ⇒ skip (avoid runaway sub-solves)
    };
    if remaining_before(deadline).is_none() {
        return Ok(None); // the caller's budget (plus grace) is already gone
    }
    let mut conjuncts: Vec<TermId> = Vec::new();
    for &a in assertions {
        collect_top_conjuncts(arena, a, &mut conjuncts);
    }
    conjuncts.sort_unstable();
    conjuncts.dedup();
    if conjuncts.len() < 2 || conjuncts.len() > 64 {
        return Ok(None);
    }
    // Split HALF the budget across the conjuncts: the fallback adds ≤ ~50%
    // wall-clock over the (already-`unknown`) main solve.
    let n = u32::try_from(conjuncts.len()).unwrap_or(64);
    let per = total / (2 * n);
    if per.is_zero() {
        return Ok(None);
    }
    for &c in &conjuncts {
        // Each sub-solve keeps its per-conjunct share, additionally clamped to what
        // is left of the caller's deadline — so the CHAIN is bounded even though the
        // share itself is sized from the original budget.
        let Some(left) = remaining_before(deadline) else {
            return Ok(None); // out of the caller's budget ⇒ stop, never overrun
        };
        let sub = config.clone().with_timeout(per.min(left));
        if matches!(check_auto(arena, &[c], &sub)?, CheckResult::Unsat) {
            return Ok(Some(CheckResult::Unsat));
        }
    }
    Ok(None)
}

/// Last-resort refutation for a `unknown` verdict: flatten the top-level
/// conjuncts and solve each top-level disjunction *alone* with a small budget.
/// If every branch of every disjunction is unsat, the whole conjunction is unsat.
/// A satisfiable branch is returned only when its model canonically replays against
/// the untouched original assertions.
fn try_disjunct_refutation(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    deadline: Option<Instant>,
) -> Result<Option<CheckResult>, SolverError> {
    let Some(total) = config.timeout else {
        return Ok(None); // unbounded ⇒ skip (avoid runaway sub-solves)
    };
    if remaining_before(deadline).is_none() {
        return Ok(None); // the caller's budget is already gone
    }
    let mut conjuncts: Vec<TermId> = Vec::new();
    for &a in assertions {
        collect_top_conjuncts(arena, a, &mut conjuncts);
    }
    let mut disjunctions: Vec<Vec<TermId>> = Vec::new();
    let mut rest: Vec<TermId> = Vec::new();
    for &c in &conjuncts {
        match as_disjunction(arena, c) {
            Some(ds) => disjunctions.push(ds),
            None => rest.push(c),
        }
    }
    if disjunctions.is_empty() {
        return Ok(None);
    }
    let mut branches: u64 = 1;
    for d in &disjunctions {
        branches = branches.saturating_mul(d.len() as u64);
        if branches > MAX_DISJUNCTIVE_BRANCHES {
            return Ok(None);
        }
    }
    if branches < 2 {
        return Ok(None);
    }
    let n = u32::try_from(branches).unwrap_or(u32::MAX);
    let per = total / (2 * n);
    if per.is_zero() {
        return Ok(None);
    }
    let mut idx = vec![0usize; disjunctions.len()];
    let mut all_unsat = true;
    loop {
        let mut branch: Vec<TermId> = Vec::with_capacity(disjunctions.len() + rest.len());
        for (di, d) in disjunctions.iter().enumerate() {
            branch.push(d[idx[di]]);
        }
        branch.extend_from_slice(&rest);
        // Out of the caller's budget with branches unexplored: those branches are
        // UNDECIDED, so `all_unsat` is not established — decline.
        let Some(left) = remaining_before(deadline) else {
            return Ok(None);
        };
        let sub = config.clone().with_timeout(per.min(left));
        match check_auto(arena, &branch, &sub)? {
            CheckResult::Sat(model) => {
                if matches!(crate::check_model(arena, assertions, &model), Ok(true)) {
                    return Ok(Some(CheckResult::Sat(model)));
                }
                all_unsat = false;
            }
            CheckResult::Unsat => {}
            CheckResult::Unknown(_) => all_unsat = false,
        }
        let mut pos = 0;
        loop {
            idx[pos] += 1;
            if idx[pos] < disjunctions[pos].len() {
                break;
            }
            idx[pos] = 0;
            pos += 1;
            if pos == disjunctions.len() {
                return Ok(if all_unsat {
                    Some(CheckResult::Unsat)
                } else {
                    None
                });
            }
        }
    }
}

/// Upper bound on the cartesian-product branch count of a finite-domain
/// case-split ([`try_finite_domain_split`]). Past this the fan-out is left to the
/// (unchanged) width ladder rather than spawning a large sub-solve fleet.
const MAX_DISJUNCTIVE_BRANCHES: u64 = 32;

fn as_disjunction(arena: &TermArena, term: TermId) -> Option<Vec<TermId>> {
    let TermNode::App {
        op: Op::BoolOr,
        args,
    } = arena.node(term)
    else {
        return None;
    };
    if args.len() < 2 {
        return None;
    }
    Some(args.to_vec())
}

const MAX_FINITE_DOMAIN_BRANCHES: u64 = 64;

/// If `term` is a disjunction `(or d₁ … dₖ)` (k ≥ 2) whose every disjunct is an
/// equality `(= a b)`, returns the disjuncts; else `None`. Equality disjuncts are
/// what make the case-split ([`try_finite_domain_split`]) pay: each chosen
/// equality is unconditional in its branch, so the branch's own preprocessing
/// propagates it (a `(< x 5)`-style region disjunct would not, and splitting it
/// only multiplies work — hence the equality restriction).
fn as_equality_disjunction(arena: &TermArena, term: TermId) -> Option<Vec<TermId>> {
    let TermNode::App {
        op: Op::BoolOr,
        args,
    } = arena.node(term)
    else {
        return None;
    };
    if args.len() < 2 {
        return None;
    }
    let args = args.to_vec();
    if args
        .iter()
        .all(|&d| matches!(arena.node(d), TermNode::App { op: Op::Eq, .. }))
    {
        Some(args)
    } else {
        None
    }
}

/// Case-split a `unknown` query on its top-level FINITE-DOMAIN disjunctions —
/// conjuncts `(or (= v e₁) … (= v eₖ))` whose every disjunct is an equality.
///
/// `D₁ ∧ … ∧ Dₘ ∧ rest` is satisfiable **iff** some choice of one equality from
/// each `Dᵢ`, conjoined with `rest`, is satisfiable. So:
/// - every branch `unsat` ⇒ the whole query is `unsat`;
/// - any branch `sat` ⇒ the whole query is `sat` — that branch's model satisfies
///   every `Dᵢ` (its chosen equality is a disjunct of `Dᵢ`, so `Dᵢ` holds) and
///   `rest` (included verbatim), hence the original conjunction;
/// - otherwise (some branch `unknown`, none `sat`) we cannot conclude ⇒ decline.
///
/// Restricting to EQUALITY disjuncts keeps each branch cheap (see
/// [`as_equality_disjunction`]): e.g. `rewriting-sums` (`x∈{5,7,9}`, `y∈{x+1,x+2}`,
/// `z∈{y+5,y+10}`, `z²>10⁹`) splits into 12 branches, each of which propagates to
/// a concrete `z` and refutes `z²>10⁹`. The bounded route runs before nonlinear
/// dispatch so an honestly enforced shared deadline cannot starve it, and remains
/// available as a post-dispatch fallback for callers that reach it with budget
/// left. It fires only for a small branch product; each branch re-enters
/// `check_auto` with no equality-disjunction left, so the recursion bottoms out.
/// Sound: it never emits a wrong `unsat` (a branch it cannot decide forces a
/// decline) and its `sat` is a genuine model of the original.
fn try_finite_domain_split(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    deadline: Option<Instant>,
) -> Result<Option<CheckResult>, SolverError> {
    let Some(total) = config.timeout else {
        return Ok(None); // unbounded ⇒ skip (avoid runaway sub-solves)
    };
    if remaining_before(deadline).is_none() {
        return Ok(None); // the caller's budget is already gone
    }
    let mut conjuncts: Vec<TermId> = Vec::new();
    for &a in assertions {
        collect_top_conjuncts(arena, a, &mut conjuncts);
    }
    // Partition into finite-domain (all-equality) disjunctions and the rest.
    let mut disjunctions: Vec<Vec<TermId>> = Vec::new();
    let mut rest: Vec<TermId> = Vec::new();
    for &c in &conjuncts {
        match as_equality_disjunction(arena, c) {
            Some(ds) => disjunctions.push(ds),
            None => rest.push(c),
        }
    }
    if disjunctions.is_empty() {
        return Ok(None); // nothing to case-split
    }
    // Bound the branch product; a large fan-out declines to the width ladder.
    let mut branches: u64 = 1;
    for d in &disjunctions {
        branches = branches.saturating_mul(d.len() as u64);
        if branches > MAX_FINITE_DOMAIN_BRANCHES {
            return Ok(None);
        }
    }
    if branches < 2 {
        return Ok(None);
    }
    // Split HALF the budget across the branches (bounded fallback overhead over
    // the already-`unknown` main solve).
    let n = u32::try_from(branches).unwrap_or(u32::MAX);
    let per = total / (2 * n);
    if per.is_zero() {
        return Ok(None);
    }
    // Enumerate the cartesian product via a mixed-radix index vector.
    let mut idx = vec![0usize; disjunctions.len()];
    let mut all_unsat = true;
    loop {
        let mut branch: Vec<TermId> = Vec::with_capacity(disjunctions.len() + rest.len());
        for (di, d) in disjunctions.iter().enumerate() {
            branch.push(d[idx[di]]);
        }
        branch.extend_from_slice(&rest);
        // Out of the caller's budget with branches unexplored: those branches are
        // UNDECIDED, so `all_unsat` is not established — decline.
        let Some(left) = remaining_before(deadline) else {
            return Ok(None);
        };
        let sub = config.clone().with_timeout(per.min(left));
        match check_auto(arena, &branch, &sub)? {
            CheckResult::Sat(model) => {
                if matches!(crate::check_model(arena, assertions, &model), Ok(true)) {
                    return Ok(Some(CheckResult::Sat(model)));
                }
                all_unsat = false;
            }
            CheckResult::Unsat => {}
            CheckResult::Unknown(_) => all_unsat = false,
        }
        // Advance the mixed-radix counter; wrapping past the last position ends it.
        let mut pos = 0;
        loop {
            idx[pos] += 1;
            if idx[pos] < disjunctions[pos].len() {
                break;
            }
            idx[pos] = 0;
            pos += 1;
            if pos == disjunctions.len() {
                return Ok(if all_unsat {
                    Some(CheckResult::Unsat)
                } else {
                    None // some branch unknown, none sat ⇒ cannot conclude
                });
            }
        }
    }
}

/// Like [`check_auto`], but additionally returns a [`RouteTrace`]: the ordered
/// record of which dispatch routes were tried and why each declined, with the
/// decisive route last. This is purely additive telemetry — the returned
/// [`CheckResult`] is **identical** to the one [`check_auto`] returns for the
/// same query (the trace is captured at the same branch points that already
/// exist; nothing is re-decided).
///
/// # Errors
///
/// Returns the same [`SolverError`] as [`check_auto`].
pub fn check_auto_explained(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<(CheckResult, RouteTrace), SolverError> {
    // Direct callers bypass check_auto. Apply its resource policy before
    // even the fast refuters, which can finish without another RSS probe.
    if let Some(decline) = memory_budget_decline(config, "check_auto entry") {
        let mut trace = RouteTrace::new();
        trace.record_result("dispatch-early-exit", &decline);
        return Ok((decline, trace));
    }
    let _memory_watchdog = crate::memory_budget::MemoryWatchdog::install(config);
    let (result, trace) = check_auto_explained_parts(arena, assertions, config);
    result.map(|result| (result, trace))
}

/// [`check_auto_explained`]'s body, handing back the trace **even when the
/// dispatch returns an error**.
///
/// # Why this split exists
///
/// `check_auto_explained` used to build its `RouteTrace` and then reach the
/// dispatch through `?`. On an error that `?` dropped the trace on the floor,
/// so every decline recorded on the way to the error was destroyed at the one
/// moment a reader most needs it — and `check_auto`'s absorption is
/// `Result::inspect`, which does not run on `Err` either, so nothing reached
/// the thread-local attribution.
///
/// Measured 2026-09-11 on the 81-file `QF_DT` addressable gap: **70 files end
/// in a dispatch error**, and the route trail for every one of them contained a
/// single `fd:parse` probe — no route, no decline, no reason — while
/// `datatype-elim` had in fact recorded a decline naming the exact construct.
/// Handing the trace back on the error path is what makes those records
/// survive.
///
/// Telemetry only: `result` is returned exactly as the dispatch produced it.
fn check_auto_explained_parts(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> (Result<CheckResult, SolverError>, RouteTrace) {
    let mut trace = RouteTrace::new();
    let outcome = check_auto_explained_into(arena, assertions, config, &mut trace);
    if let Err(error) = &outcome {
        // A terminal entry so the trail ends in something, rather than
        // stopping wherever the last route happened to record. The detail is
        // the error's own `Display` — derived, never a classification we
        // invented for it.
        trace.record_declined(
            "dispatch-error",
            DeclineReason::UnsupportedDetail(UnsupportedDetail::Backend(error.to_string())),
        );
    }
    (outcome, trace)
}

fn check_auto_explained_into(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    trace: &mut RouteTrace,
) -> Result<CheckResult, SolverError> {
    // One deadline for the whole call, taken at entry — see `fallback_deadline`.
    let deadline = fallback_deadline(config);
    let result = check_auto_with_recorder(arena, assertions, config, &mut Some(trace))?;
    // Conjunct-split refutation fallback (mirrors `check_auto` for verdict
    // invariance), recorded as a `Decided` route so the trace's terminal entry
    // matches the upgraded `unsat`. Run BEFORE the invariant block so it sees the
    // final verdict.
    let result = if matches!(result, CheckResult::Unknown(_))
        && crate::nra_real_root::integer_algebraic_refutation_within(arena, assertions, deadline)
    {
        trace.record_decided("integer-algebraic-refutation", Verdict::Unsat);
        CheckResult::Unsat
    } else if matches!(result, CheckResult::Unknown(_))
        && let Some(unsat) = try_conjunct_refutation(arena, assertions, config, deadline)?
    {
        trace.record_decided("conjunct-refutation", Verdict::Unsat);
        unsat
    } else if matches!(result, CheckResult::Unknown(_))
        && let Some(verdict) = try_disjunct_refutation(arena, assertions, config, deadline)?
    {
        let recorded = if matches!(verdict, CheckResult::Sat(_)) {
            Verdict::Sat
        } else {
            Verdict::Unsat
        };
        trace.record_decided("disjunct-refutation", recorded);
        verdict
    } else if matches!(result, CheckResult::Unknown(_))
        && let Some(verdict) = try_finite_domain_split(arena, assertions, config, deadline)?
    {
        let v = if matches!(verdict, CheckResult::Sat(_)) {
            Verdict::Sat
        } else {
            Verdict::Unsat
        };
        trace.record_decided("finite-domain-split", v);
        verdict
    } else {
        result
    };
    // Structural trace invariant: an `Unknown` verdict always ends in a
    // Declined entry. Individual early-exit paths (an ultra-tight budget can
    // expire between any two recorded attempts — feature scans, lifting,
    // preprocessing) each try to record their own decline, but the invariant
    // is enforced here at the boundary so no present or future early return
    // can leave a probe-only trace (a slow-runner-only gap the route-trace
    // tests caught twice).
    if let CheckResult::Unknown(reason) = &result
        && !trace
            .attempts()
            .iter()
            .any(|a| matches!(a.outcome, crate::route_trace::RouteOutcome::Declined(_)))
    {
        trace.record_declined("dispatch-early-exit", DeclineReason::from_unknown(reason));
    }
    Ok(result)
}

/// The shared dispatch for [`check_auto`] / [`check_auto_explained`]. `rec` is an
/// optional [`RouteTrace`] recorder, threaded down the single dispatch path;
/// recording is a side effect only, so the verdict is independent of `rec`.
/// The route-boundary admission check for integer constants outside `i128`
/// (ADR-1702 slice 2). `None` admits; `Some(reason)` is a first-class
/// `unknown` naming why.
///
/// **Why a check and not just per-route decline.** Every route already fails
/// closed on a `WideIntConst` — the LIA/LRA linearizers' wildcard arm returns
/// `Unsupported`, `int_blast` returns `WideConstantOutOfRange`, the certificate
/// emitters decline — so this guard changes no verdict. What it changes is the
/// COST and the EXPLANATION. Without it a 15 MB Certora file walks the whole
/// dispatch ladder before every rung declines for the same reason: measured on
/// `3106_1c933134166dbad31f79_38_QF_UFLIA.smt2`, that is the full 24 s budget
/// instead of a fast, named `unknown`. And a trace that ends in a dozen
/// unrelated declines does not tell the next reader that ONE thing was missing.
///
/// **Why it is not permanent.** This is ADR-1702's opt-in-per-route discipline,
/// transplanted from `Rational` to the literal: promotion is a route's decision,
/// not a property of the type. A route that gains an exact wide path — the
/// exact-rational simplex is the obvious first candidate, since its tableau is
/// already `Rational` and `Rational` already has `wide_*` — is named here and
/// then runs. Nothing is opted in today, and ADR-0376's ablation (re-measured
/// 2026-09-06: 6/6 still `unknown` with every wide literal *removed*) says why
/// opting one in would decide nothing on the `QF_UFLIA` population: the binding
/// constraint there is the decision procedure, not the literal type.
fn wide_int_admission(features: &Features) -> Option<UnknownReason> {
    if !features.has_wide_int {
        return None;
    }
    Some(UnknownReason {
        kind: UnknownKind::Incomplete,
        detail: "query contains an integer literal outside the i128 reference range; \
                 no route has opted into wide integer constants (ADR-1702 slice 2)"
            .to_owned(),
    })
}

/// [`wide_int_admission`] plus the trace entry, so the dispatcher spends three
/// lines on it rather than six.
fn wide_int_decline(features: &Features, rec: &mut Recorder<'_>) -> Option<CheckResult> {
    let reason = wide_int_admission(features)?;
    with_recorder(rec, |t| {
        t.record_declined("wide-int-admission", DeclineReason::from_unknown(&reason));
    });
    Some(CheckResult::Unknown(reason))
}

// 102 lines, three of them the ADR-1702 wide-integer admission guard added on
// 2026-09-06; the function was at 99 before it. Splitting a dispatch ladder to
// satisfy a line count would scatter the ordering that IS the logic, so the
// lint is allowed here as it already is at six other sites in this file.
#[allow(clippy::too_many_lines)]
fn check_auto_with_recorder(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    rec: &mut Recorder<'_>,
) -> Result<CheckResult, SolverError> {
    // Probe: classify the quantifier-free fragment and record the planned route
    // ordering as the trace's first entry, so the trail explains the dispatch.
    let deadline = config.timeout.and_then(|t| Instant::now().checked_add(t));
    let Some(has_quantifier) = contains_quantifier_within(arena, assertions, deadline) else {
        return Ok(CheckResult::Unknown(timeout_reason(
            "auto-dispatch timeout while scanning quantifiers",
        )));
    };
    let Some(features) = Features::scan_within(arena, assertions, deadline) else {
        return Ok(CheckResult::Unknown(timeout_reason(
            "auto-dispatch timeout while scanning theory features",
        )));
    };
    record_probe(&features, has_quantifier, rec);
    if let Some(result) = wide_int_decline(&features, rec) {
        return Ok(result);
    }
    if crate::term_identity::term_identity_refutation(arena, assertions).is_some() {
        with_recorder(rec, |t| {
            t.record_decided("term-identity-refuter", Verdict::Unsat);
        });
        return Ok(CheckResult::Unsat);
    }
    if let Some(result) = dispatch_cas_refuters(arena, assertions, &features, rec) {
        return Ok(result);
    }
    if features.has_array
        && let Some(model) = crate::array_fifo::fifo_ia04_sat_model(arena, assertions)
    {
        with_recorder(rec, |t| {
            t.record_decided("fifo-ia04-sat-witness", Verdict::Sat);
        });
        return Ok(CheckResult::Sat(model));
    }
    if features.has_array
        && let Some(result) = dispatch_array_unsat_refuters(arena, assertions, config)?
    {
        with_recorder(rec, |t| t.record_result("array-unsat-refuter", &result));
        return Ok(result);
    }
    if features.has_int && !has_quantifier {
        let _phase = crate::phase_breadcrumb::enter("int-box:early-probe");
        if !contains_smtlib_unspecified_arith(arena, assertions)
            && let Some(result) = decide_bounded_int_box_by_evaluation(arena, assertions, deadline)
        {
            with_recorder(rec, |t| t.record_result("int-box-eval", &result));
            return Ok(result);
        }
        if axeyum_ir::stop::past_deadline(deadline) {
            let result = CheckResult::Unknown(timeout_reason(
                "integer-box bound proving exceeded the deadline",
            ));
            with_recorder(rec, |t| t.record_result("int-box-eval", &result));
            return Ok(result);
        }
    }

    // A finite-domain fallback placed only *after* nonlinear dispatch is
    // unreachable when that dispatch honestly consumes the caller's shared
    // absolute deadline. Run this already-bounded route first for genuinely
    // nonlinear integer products only. The restriction avoids intercepting
    // partially modeled mixed-theory front ends (notably word/Int coupling),
    // while covering the starvation case this placement repairs. It spends at
    // most half of the original budget across a capped branch product; following
    // work receives only the time left before this entry's deadline.
    if features.has_int
        && !has_quantifier
        && crate::nia_linearize::has_nonlinear_int_product(arena, assertions)
    {
        if let Some(end) = deadline {
            let now = Instant::now();
            let slice = INTEGER_ALGEBRAIC_PROBE_SLICE.slice_of(end.saturating_duration_since(now));
            let probe_deadline = now.checked_add(slice).unwrap_or(end);
            if crate::nra_real_root::integer_algebraic_refutation_within(
                arena,
                assertions,
                Some(probe_deadline),
            ) {
                with_recorder(rec, |t| {
                    t.record_decided("integer-algebraic-refutation", Verdict::Unsat);
                });
                return Ok(CheckResult::Unsat);
            }
        }
        if let Some(verdict) = try_finite_domain_split(arena, assertions, config, deadline)? {
            let recorded = if matches!(verdict, CheckResult::Sat(_)) {
                Verdict::Sat
            } else {
                Verdict::Unsat
            };
            with_recorder(rec, |t| {
                t.record_decided("finite-domain-split", recorded);
            });
            return Ok(verdict);
        }
    }

    // The early finite-domain probe is part of this call's wall-clock budget.
    // Clamp preprocessing and ordinary dispatch to what remains rather than
    // silently handing either path a fresh copy of `config.timeout`.
    let remaining_config = config_with_remaining_deadline(config, deadline);
    let config = &remaining_config;

    // Word-level preprocessing (P1.2) is owned here, at the default-path entry, when
    // `config.preprocess` is set; otherwise dispatch directly. The full model-sound
    // pipeline (not just canonicalization) is what moves the public QF_BV number —
    // it shrinks formulas below the bit-blast-size ceiling (ADR-0037; fair p4dfa
    // measurement: 3 s 2→4, 20 s 3→7 decided, DISAGREE=0).
    // The word-level pipeline (`solve_eqs`/`elim_unconstrained`) is a
    // quantifier-free transform — it treats the assertion list as ground. On a
    // query carrying a quantifier it is skipped (the quantifier path needs the
    // original structure for trigger/e-matching); only quantifier-free queries are
    // preprocessed.
    if config.preprocess && !has_quantifier {
        // Best-effort: if *any* step of the preprocessed path fails — a reduction
        // pass (e.g. canonicalize cannot fold an uninterpreted-function application)
        // or the reduced solve / model reconstruction — fall back to solving the
        // ORIGINAL unreduced query. Preprocessing is only ever an optimization, never
        // a correctness dependency, so a failure must degrade, not propagate.
        // The reduction itself lives in `preprocess::reduce_to_fixpoint` (ADR-1811:
        // one home for word-level preprocessing). The cap stays **1** here: the
        // `reduction_shrinks_encoding` guard below was calibrated against a
        // one-round reduction (its measured rows at `:2209` are one-round numbers,
        // and on `062-bench_2195` the term DAG shrank while the AIG grew 46 %).
        // More rounds substitute more, which is the exact mechanism those rows
        // measure — raising the cap is a separate, measured step (ADR-1811 §5).
        let preprocessed =
            match crate::preprocess::reduce_to_fixpoint(arena, assertions, deadline, 1) {
                Ok(Some((reduced, trail)))
                    if reduction_shrinks_encoding(arena, assertions, &reduced, deadline) =>
                {
                    dispatch_reduced(arena, assertions, &reduced, &trail, config, deadline, rec)
                }
                // The reduction made the *encoding* bigger, so solve the original
                // instead. See `reduction_shrinks_encoding`.
                Ok(Some(_)) => check_auto_dispatch(
                    arena,
                    assertions,
                    &config_with_remaining_deadline(config, deadline),
                    rec,
                ),
                Ok(None) => {
                    // Telemetry: record the budget decline so a trace never ends
                    // with only the probe entry under an ultra-tight budget.
                    with_recorder(rec, |t| {
                        t.record_declined(
                            "preprocess",
                            DeclineReason::from_unknown(&timeout_reason(
                                "preprocessing timeout before reduced dispatch",
                            )),
                        );
                    });
                    return Ok(CheckResult::Unknown(timeout_reason(
                        "preprocessing timeout before reduced dispatch",
                    )));
                }
                Err(error) => Err(error),
            };
        match preprocessed {
            Ok(result) => Ok(result),
            // The error said WHICH construct the preprocessed path could not
            // handle and was discarded here, leaving a note that a path
            // "errored" and nothing about what it hit. Measured 2026-09-11:
            // this entry appears on 58 of the 81 `QF_DT` addressable-gap files.
            Err(error) => {
                with_recorder(rec, |t| {
                    t.record_declined(
                        "preprocess",
                        DeclineReason::Incomplete(reduced_fallback(&error)),
                    );
                });
                check_auto_inner(arena, assertions, config, rec)
            }
        }
    } else {
        check_auto_inner(arena, assertions, config, rec)
    }
}

/// The [`UnknownReason`] recorded when the preprocessed path errors and dispatch
/// degrades to the original unreduced query (a route note, not a verdict).
fn reduced_fallback(error: &SolverError) -> UnknownReason {
    UnknownReason {
        kind: UnknownKind::Incomplete,
        detail: format!("preprocessed path errored; degraded to the original query: {error}"),
    }
}

/// Records the probe preamble — the detected quantifier-free fragment and the
/// planned route ordering — as the trace's first entry. Cheap and deterministic;
/// reuses the existing [`Features`] scan and quantifier detection, adding no new
/// fragment-detection engine.
fn record_probe(features: &Features, has_quantifier: bool, rec: &mut Recorder<'_>) {
    with_recorder(rec, |trace| {
        let mut tags: Vec<&str> = Vec::new();
        if has_quantifier {
            tags.push("quant");
        }
        if features.has_datatype {
            tags.push("datatype");
        }
        if features.has_real {
            tags.push("real");
        }
        if features.has_int {
            tags.push("int");
        }
        if features.has_function || features.has_uninterpreted_sort {
            tags.push("uf");
        }
        if features.has_array {
            tags.push("array");
        }
        if features.has_bitblast
            && !features.has_int
            && !features.has_array
            && !features.has_function
            && !features.has_uninterpreted_sort
        {
            tags.push("bv");
        }
        if tags.is_empty() {
            tags.push("bool");
        }
        trace.record_probe(format!("fragment {{{}}}", tags.join(",")));
    });
}

fn timeout_reason(detail: impl Into<String>) -> UnknownReason {
    UnknownReason {
        kind: UnknownKind::Timeout,
        detail: detail.into(),
    }
}

fn config_with_remaining_deadline(
    config: &SolverConfig,
    deadline: Option<Instant>,
) -> SolverConfig {
    let Some(deadline) = deadline else {
        return config.clone();
    };
    let mut out = config.clone();
    out.timeout = Some(deadline.saturating_duration_since(Instant::now()));
    out
}

// ---------------------------------------------------------------------------
// One ladder, one clock: how much of it each route may spend
// ---------------------------------------------------------------------------

/// The floor on any route's slice of a ladder's clock, capped at **half** the
/// remaining budget by [`LadderSlice::slice_of`].
///
/// It replaces a branch that handed the route the WHOLE budget when its share
/// rounded to zero, in the two places that divided rather than reserved:
/// `int_real_relax_budget` returned `config` unchanged when `timeout / 6` was
/// zero, and `pre_lia_uf_probe_budget` returned the full `timeout` when
/// `timeout / 10` was. The first is recorded as a FINDING against
/// `INT_REAL_RELAX_BUDGET_SHARE` in [`crate::config_registry`]; the second was
/// found by this lane looking for more of the same shape.
///
/// **How reachable that was, corrected.** The FINDING says the policy is
/// bypassed "at exactly the small-budget end where starvation matters most",
/// and this lane repeated that before measuring it. `Duration` division is in
/// NANOSECONDS: `Duration::from_millis(5) / 6` is 833 µs, not zero. `is_zero()`
/// there needs a budget under **six nanoseconds**, so the band the old branch
/// actually inverted on is six nanoseconds wide and no caller has ever been in
/// it. The defect was structural, not behavioural, and saying otherwise is the
/// kind of claim this file's own rules exist to stop. Removing the special case
/// is still right — a branch that returns the unshared budget is one edit away
/// from being reachable — but it bought no measured behaviour.
///
/// A millisecond is chosen because it is the smallest slice any route in this
/// tree can act on, and because the alternative — skipping the route entirely
/// when its share underflows — is a *different* policy that changes which routes
/// run, not just how long they run for. The **half** cap is the load-bearing
/// half: without it this constant recreates the very inversion it replaced on
/// every budget under a millisecond, which is a band a hundred thousand times
/// wider than the one it closed. That is not hypothetical — it is what the first
/// version of this code did, and the mutation that restores the old branch is
/// what found it, by making no test fail at all.
const MIN_LADDER_SLICE: Duration = Duration::from_millis(1);

/// The shape of one route's claim on a ladder's remaining wall clock.
///
/// The tree grew three hand-rolled versions of this arithmetic before it grew a
/// name for it (`dl_probe_budget`, `cegar_probe_budget`, `int_real_relax_budget`),
/// and a fourth was needed for `abv-online-cdclt` — the route that took
/// `config.timeout` in FULL on every array query, declined, and left the array
/// ladder underneath it nothing. Measured on the committed 50-file `QF_ABV`
/// span-log sweep: on four files it spent 24.009 s of a 24 s budget and
/// `array-fast-path` then decided the file in 0.007–0.174 s.
///
/// The distinction the two variants draw is the one the `QF_UFLIA` measurement
/// paid four files to learn (see [`UF_ARITH_LADDER_RESERVE_SHARE`]): a route
/// that decides most of what it is given needs a **reserve** (it keeps
/// everything but a slice), while a route that is speculative insurance takes a
/// **fraction** (it keeps only a slice). Halving a budget is the worst of both
/// — it starves the deciding route without buying the ladder anything it
/// needed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SliceShape {
    /// The route keeps everything except `1/reserve_share` of what is left,
    /// with that reserve itself capped at `reserve_ceiling` when present.
    AllButReserve {
        /// Divisor of the remaining budget that is held back for the ladder.
        reserve_share: u32,
        /// Ceiling on the held-back slice, for budgets large enough that a flat
        /// reserve is cheaper insurance than a proportional one.
        reserve_ceiling: Option<Duration>,
    },
    /// The route may spend `1/share` of what is left; the ladder keeps the rest.
    Fraction {
        /// Divisor of the remaining budget granted to the route.
        share: u32,
        /// Ceiling on the granted slice, when the route is a quick screen whose
        /// usefulness does not scale with the clock.
        ceiling: Option<Duration>,
    },
}

/// One route's slice of a ladder's clock, as a named policy rather than a
/// divisor written at the call site.
///
/// **A route that runs before others must leave them something.** Every field
/// here is a policy statement about one route, and every constructed value in
/// this file is a `const` with a dated justification in
/// [`crate::config_registry`], so "why does this route get 18 s of a 24 s
/// budget" is answerable from the registry rather than from a literal in an
/// expression.
///
/// The type deliberately does **not** own a clock. It converts a *remaining*
/// budget the caller measured into a slice, so a caller that has a dispatch
/// deadline passes what is left of it (one clock for the whole ladder) and a
/// caller that only has `config.timeout` passes that. Which one a call site
/// uses is a property of that ladder, not of this policy.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct LadderSlice {
    /// The route this policy governs, spelled as it appears in the route trail.
    /// Carried so a reader of the constant can find the attribution rows it
    /// explains; nothing branches on it.
    pub(crate) route: &'static str,
    /// How much of what is left this route may spend.
    pub(crate) shape: SliceShape,
}

impl LadderSlice {
    /// The route keeps everything but `1/reserve_share` of the remaining budget.
    pub(crate) const fn all_but_reserve(route: &'static str, reserve_share: u32) -> Self {
        Self {
            route,
            shape: SliceShape::AllButReserve {
                reserve_share,
                reserve_ceiling: None,
            },
        }
    }

    /// As [`Self::all_but_reserve`], with the reserve capped at a flat ceiling.
    pub(crate) const fn all_but_capped_reserve(
        route: &'static str,
        reserve_share: u32,
        reserve_ceiling: Duration,
    ) -> Self {
        Self {
            route,
            shape: SliceShape::AllButReserve {
                reserve_share,
                reserve_ceiling: Some(reserve_ceiling),
            },
        }
    }

    /// The route may spend `1/share` of the remaining budget.
    pub(crate) const fn fraction(route: &'static str, share: u32) -> Self {
        Self {
            route,
            shape: SliceShape::Fraction {
                share,
                ceiling: None,
            },
        }
    }

    /// As [`Self::fraction`], with the granted slice capped at a flat ceiling.
    pub(crate) const fn capped_fraction(
        route: &'static str,
        share: u32,
        ceiling: Duration,
    ) -> Self {
        Self {
            route,
            shape: SliceShape::Fraction {
                share,
                ceiling: Some(ceiling),
            },
        }
    }

    /// The slice this policy grants out of `remaining`.
    ///
    /// Never zero unless `remaining` is (see [`MIN_LADDER_SLICE`]), and never
    /// more than `remaining`: a policy that hands a route more clock than the
    /// ladder has is the bug this type exists to make unwritable.
    pub(crate) fn slice_of(self, remaining: Duration) -> Duration {
        let want = match self.shape {
            SliceShape::AllButReserve {
                reserve_share,
                reserve_ceiling,
            } => {
                let mut reserve = remaining / reserve_share.max(1);
                if let Some(ceiling) = reserve_ceiling {
                    reserve = reserve.min(ceiling);
                }
                remaining.saturating_sub(reserve)
            }
            SliceShape::Fraction { share, ceiling } => {
                let mut slice = remaining / share.max(1);
                if let Some(ceiling) = ceiling {
                    slice = slice.min(ceiling);
                }
                slice
            }
        };
        // The floor is capped at HALF the remaining budget, not at the whole of
        // it. `MIN_LADDER_SLICE.min(remaining)` was written first and is wrong
        // in the direction this whole type exists to prevent: on any budget
        // under a millisecond it resolves to `remaining`, so the clamp hands
        // the route the entire clock and the ladder nothing — the same
        // inversion as the code it replaced, with a band a hundred thousand
        // times wider. Caught by the mutation that restores the old
        // `share.is_zero()` branch and found it made NO test fail.
        want.clamp(MIN_LADDER_SLICE.min(remaining / 2), remaining)
    }

    /// What the ladder below this route keeps out of `remaining`.
    ///
    /// Exposed so a test can assert the reserve directly rather than by
    /// subtracting two numbers it also computed.
    #[cfg(test)]
    pub(crate) fn reserved_from(self, remaining: Duration) -> Duration {
        remaining.saturating_sub(self.slice_of(remaining))
    }

    /// `config` with this route's slice of `remaining` as its timeout.
    ///
    /// `remaining == None` (an unbounded caller budget) stays unbounded: there
    /// is no clock to share, and both the route and the ladder below it then
    /// decline only on their deterministic size guards. This only ever divides
    /// an existing budget, never invents one.
    pub(crate) fn apply(self, config: &SolverConfig, remaining: Option<Duration>) -> SolverConfig {
        let Some(remaining) = remaining else {
            return config.clone();
        };
        let mut sliced = config.clone();
        sliced.timeout = Some(self.slice_of(remaining));
        sliced
    }
}

/// Whether an [`UnknownKind`] is a **resource/budget** decline (wall-clock,
/// deterministic resource, memory, translation-node, or CNF-size cap) rather than a
/// logical incompleteness. A budget `Unknown` from a route that ran out of its
/// configured budget mid-decision must NOT be silently swallowed by a later,
/// strictly-less-capable fallback that then reports a *logical* `Unknown` — that
/// would mask the true (budget) cause and look like a capability regression to a
/// fresh-budget caller. Returning the budget `Unknown` verbatim keeps the honest,
/// first-class result; `unknown` is never an error and never a wrong verdict.
fn is_budget_unknown_kind(kind: UnknownKind) -> bool {
    matches!(
        kind,
        UnknownKind::Timeout
            | UnknownKind::ResourceLimit
            | UnknownKind::MemoryLimit
            | UnknownKind::NodeBudget
            | UnknownKind::EncodingBudget
    )
}

/// Whether any declared uninterpreted function has an `Int`/`Real` parameter or
/// result — the signal to route through EUF + arithmetic combination
/// ([`crate::check_with_uf_arithmetic`]) rather than the bit-blasting fallback.
fn has_arithmetic_function(arena: &TermArena) -> bool {
    let is_arith = |s: &axeyum_ir::Sort| matches!(s, axeyum_ir::Sort::Int | axeyum_ir::Sort::Real);
    arena
        .functions()
        .any(|(_func, _name, params, result)| params.iter().any(is_arith) || is_arith(&result))
}

/// Whether any assertion's term tree contains a `forall`/`exists` binder.
fn contains_quantifier_within(
    arena: &TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
) -> Option<bool> {
    let mut stack: Vec<TermId> = assertions.to_vec();
    let mut seen: BTreeSet<TermId> = BTreeSet::new();
    while let Some(t) = stack.pop() {
        if past_deadline(deadline) {
            return None;
        }
        if !seen.insert(t) {
            continue;
        }
        if let TermNode::App { op, args } = arena.node(t) {
            if matches!(op, Op::Forall(_) | Op::Exists(_)) {
                return Some(true);
            }
            for &arg in &**args {
                if past_deadline(deadline) {
                    return None;
                }
                stack.push(arg);
            }
        }
    }
    Some(false)
}

/// Whether the reduced query is worth dispatching, judged by the size it
/// **bit-blasts to** rather than by its term count.
///
/// `solve_eqs` and `elim_unconstrained` substitute terms, and substitution
/// duplicates structure the term DAG was *sharing*. The bit-blaster then pays for
/// every copy, so a reduction that looks free at the term level can hand the SAT
/// backend a much larger circuit.
///
/// Measured on three files the raw `SatBvBackend` path decides and the reduced
/// dispatch does not:
///
/// | benchmark | term DAG | AIG nodes |
/// |---|---|---|
/// | `021-bench_11651` | 148 → 179 | 2 939 → 3 563 (+21 %) |
/// | `062-bench_2195` | 1 375 → **1 215** | 35 329 → 51 724 (+46 %) |
/// | `058-bench_165` | — | 1 223 291 → 1 887 781 (+54 %) |
///
/// Note `062`: the term DAG **shrank** while the AIG grew 46 %. The term count is
/// not merely a weak proxy, it points the wrong way — which is why this compares
/// lowered sizes and nothing else.
///
/// Cost is one extra lowering (0.36 ms for `021`) against a 24 s timeout on the
/// files this rescues. When either side cannot be lowered (not a pure bit-vector
/// query) the reduction is kept, preserving the previous behaviour: the
/// reduction genuinely helps some queries — `025-bench_250` is decided by the
/// reduced path and *not* by the raw backend — so this only declines to use it
/// when it demonstrably inflates the circuit.
fn reduction_shrinks_encoding(
    arena: &mut TermArena,
    original: &[TermId],
    reduced: &[TermId],
    deadline: Option<Instant>,
) -> bool {
    // `lower_terms` does not return an error for a non-bit-vector query — it
    // PANICS (`unreachable!("integer terms are rejected before bit lowering
    // (ADR-0014)")`, axeyum-bv/src/lib.rs:1890). So the query has to be screened
    // for bit-blastability first; a `let Ok(..) else` guard is not protection.
    // Five arithmetic tests died on exactly that.
    let bit_blastable = |terms: &[TermId]| {
        Features::scan_within(arena, terms, deadline).is_some_and(|f| {
            !f.has_int
                && !f.has_real
                && !f.has_datatype
                && !f.has_function
                && !f.has_uninterpreted_sort
                && !f.has_array
                // Use the lowerer's sort authority too: theory flags alone do
                // not cover sequence sorts produced by typed/native consumers.
                && axeyum_bv::first_unsupported_sort(arena, terms).is_none()
        })
    };
    if !bit_blastable(original) || !bit_blastable(reduced) {
        return true;
    }
    // This optional cost comparison must not construct circuits the backend
    // itself refuses before lowering. Keep the reduction and let normal
    // dispatch decide/refuse it, preserving its model reconstruction trail.
    if [original, reduced].into_iter().any(|terms| {
        crate::sat_bv_backend::estimate_blast_clauses(arena, terms)
            > crate::sat_bv_backend::ABSOLUTE_CLAUSE_CEILING
    }) {
        return true;
    }
    let Ok(reduced_lowering) = axeyum_bv::lower_terms_with_deadline(arena, reduced, deadline)
    else {
        return true;
    };
    let Ok(original_lowering) = axeyum_bv::lower_terms_with_deadline(arena, original, deadline)
    else {
        return true;
    };
    reduced_lowering.aig().node_count() <= original_lowering.aig().node_count()
}

/// Dispatch the `reduced` query through [`check_auto_inner`] (preprocessing
/// cleared), and on `sat` reconstruct the eliminated variables via `trail` and
/// replay against the **original** assertions — the checkable-`sat` discipline of
/// [`crate::check_with_preprocessing`]. `unsat` of the equisatisfiable reduction
/// transfers directly.
fn dispatch_reduced(
    arena: &mut TermArena,
    assertions: &[TermId],
    reduced: &[TermId],
    trail: &ModelReconstructionTrail,
    config: &SolverConfig,
    deadline: Option<Instant>,
    rec: &mut Recorder<'_>,
) -> Result<CheckResult, SolverError> {
    let inner_config = {
        let mut c = config_with_remaining_deadline(config, deadline);
        c.preprocess = false;
        c
    };
    let result = check_auto_inner(arena, reduced, &inner_config, rec)?;
    // A DEFINITE verdict (Sat/Unsat) from the reduced solve is valid regardless of
    // the wall clock — the deadline is a resource budget, not a correctness gate.
    // Discarding a decided (and, for Sat, about-to-be-replay-checked) verdict just
    // because the budget expired *during the deciding route* needlessly throws away
    // a real answer: measured, `nia-bounded-blast` decides bounded nonlinear SATs
    // like `nia-pythagorean` a hair past the budget, and the old unconditional
    // `past_deadline` gate below turned that decided `sat` into `unknown`. Only an
    // UNDECIDED (`Unknown`) result degrades to the timeout reason.
    let CheckResult::Sat(model) = result else {
        // **Carry the reduced solve's own reason.** This relabel used to
        // REPLACE it, and the generic sentence it substituted is the single
        // largest named `Timeout` detail on the board — 41 of 110 censused
        // `QF_NIA` files, 30 of the 260 `unknown`s across eleven divisions, and
        // the leading class in this lane's `QF_NRA` census. Every one of those
        // rows had a specific reason in hand at this line (which route gave up,
        // and on what bound) and dropped it, so the census that consumed them
        // could only say "it ran out of time" for a third of a division. The
        // budget verdict is unchanged — the kind stays `Timeout`, the prefix
        // stays byte-identical so existing consumers still match — and the
        // discarded half is appended instead of thrown away.
        if let CheckResult::Unknown(inner) = &result
            && past_deadline(deadline)
        {
            return Ok(CheckResult::Unknown(timeout_reason(format!(
                "preprocessed dispatch timeout after reduced solve; the reduced \
                 solve's own reason was [{:?}] {}",
                inner.kind, inner.detail
            ))));
        }
        return Ok(result);
    };

    // Reconstruct eliminated variables, then replay against the ORIGINAL
    // assertions, and build the returned model from ALL THREE witness kinds
    // (symbols, uninterpreted-function interpretations, free-division `/0`).
    //
    // This is one call into `preprocess::replay_preprocessed_model` (ADR-1811).
    // It used to be a second, hand-maintained copy here; the two copies drifted
    // for two months — `auto` gained the function-interpretation carry on
    // 2026-07-02 and `preprocess` never did — with nothing announcing it.
    //
    // No `past_deadline` bail here or inside the replay: the reduced solve
    // already produced a DEFINITE `Sat`, and reconstruction + replay are bounded,
    // cheap O(term-size) validation passes — abandoning them on an expired budget
    // would throw away a real, checkable answer (measured: `nia-bounded-blast`
    // decides bounded nonlinear SATs a hair past the budget, and the old bails
    // turned that decided `sat` into `unknown`). The deadline bounds SEARCH, not
    // the final linear validation of an already-decided model.
    crate::preprocess::replay_preprocessed_model(arena, assertions, trail, &model.to_assignment())
}

/// The core auto-dispatcher (coercion handling + theory routing), preprocessing
/// already applied by [`check_auto`]. Callers must not rely on `config.preprocess`
/// here; it is cleared by [`check_auto_preprocessed`] before dispatch.
fn check_auto_inner(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    rec: &mut Recorder<'_>,
) -> Result<CheckResult, SolverError> {
    let deadline = config.timeout.and_then(|t| Instant::now().checked_add(t));
    // Cheap syntactic even-power refutation, tried BEFORE the int↔real coercion
    // handling. A top-level conjunct of the shape `Σ tᵢ^{2kᵢ} + c < 0` or the
    // equality analogue `Σ tᵢ^{2kᵢ} = c` with `c < 0` is impossible (a sum of
    // even powers is `≥ 0`). The matcher (`nra_even_power`) sees through a
    // `to_real(<int const>)` right side, so it refutes e.g.
    // `(= (* a a) (- 2))` — parsed as `(= (* a a) (to_real (- 2)))` — that
    // otherwise reaches only the (incomplete) Nelson-Oppen coercion relaxation
    // below and returns `unknown`. It is deliberately narrow, re-scannable
    // against the original assertions, and only ever concludes `unsat`, so it
    // never risks a wrong verdict and never reroutes a satisfiable query.
    if crate::nra_even_power::nra_even_power_refutation(arena, assertions).is_some() {
        with_recorder(rec, |t| t.record_decided("nra-even-power", Verdict::Unsat));
        return Ok(CheckResult::Unsat);
    }

    // `to_real` is a ring homomorphism, so fold `to_real(a) ± to_real(b)` into
    // `to_real(a ± b)` (bottom-up): a linear combination of coerced integers
    // collapses to one coercion, which the comparison rewrites below can then
    // eliminate exactly (e.g. `to_real(x) + to_real(y) ≤ 10`).
    let folded = fold_to_real_sums(arena, assertions)?;
    // A `to_real(i)` compared to a rational constant is order-isomorphic to an
    // integer comparison (`to_real(i) ≤ c ⟺ i ≤ ⌊c⌋`, etc.), so rewrite those
    // *exactly* to pure-integer atoms — eliminating the coercion completely (no
    // relaxation, no `unknown`) for the common "coerced int vs literal" pattern.
    // Dually, `to_int(r) = ⌊r⌋` compared to an integer constant rewrites to a
    // pure-real comparison (`to_int(r) ≤ c ⟺ r < c+1`, etc.).
    let r1 = eliminate_to_real_const_compare(arena, &folded)?;
    let assertions = &eliminate_to_int_const_compare(arena, &r1)?;

    // Int↔Real coercions (`to_real`/`to_int`/`is_int`) couple the int and real
    // theories; a complete decision needs Nelson-Oppen. We relax each coercion to
    // a fresh variable of its result sort — shared per distinct term, so a
    // contradiction on the *same* coerced value (e.g. `to_real(i) > 5 ∧
    // to_real(i) < 5`) is still proven — dispatch the decoupled query, and replay
    // any `sat` candidate against the *original* (where the evaluator computes the
    // true coercion). `unsat` of the relaxation is sound; a candidate whose
    // coupling fails on replay is `unknown`.
    let (relaxed, had_coercion) = relax_coercions(arena, assertions)?;
    if !had_coercion {
        if past_deadline(deadline) {
            return Ok(CheckResult::Unknown(timeout_reason(
                "auto-dispatch timeout during arithmetic normalization",
            )));
        }
        let dispatch_config = config_with_remaining_deadline(config, deadline);
        return check_auto_dispatch(arena, assertions, &dispatch_config, rec);
    }
    // A `to_real` coercion couples the integer and real theories. Before the
    // (sound but incomplete) relaxation above, try exact mixed-integer linear
    // branch-and-bound: solve the LP relaxation with the Farkas-checked LRA
    // engine and branch on any coerced integer that comes back fractional. This
    // is *complete* for the linear mixed fragment — `unsat` is anchored by the
    // per-node Farkas certificate and `sat` by replay against the original. Out
    // of that fragment (or on the node budget) it returns `unknown`, and we fall
    // through to the relaxation.
    match check_with_milp(arena, assertions) {
        Ok(CheckResult::Sat(model)) => {
            with_recorder(rec, |t| t.record_decided("milp", Verdict::Sat));
            return Ok(CheckResult::Sat(model));
        }
        Ok(CheckResult::Unsat) => {
            with_recorder(rec, |t| t.record_decided("milp", Verdict::Unsat));
            return Ok(CheckResult::Unsat);
        }
        Ok(CheckResult::Unknown(reason)) => {
            with_recorder(rec, |t| {
                t.record_declined("milp", DeclineReason::from_unknown(&reason));
            });
        }
        // Any error, not only `Unsupported` — so the reason carries the error's
        // own `Display` (which names its variant) rather than asserting a
        // fragment mismatch that a `Backend` failure would not be.
        Err(error) => {
            with_recorder(rec, |t| {
                t.record_declined(
                    "milp",
                    DeclineReason::UnsupportedDetail(UnsupportedDetail::Backend(error.to_string())),
                );
            });
        }
    }
    if past_deadline(deadline) {
        return Ok(CheckResult::Unknown(timeout_reason(
            "auto-dispatch timeout after mixed-integer normalization",
        )));
    }
    let dispatch_config = config_with_remaining_deadline(config, deadline);
    match check_auto_dispatch(arena, &relaxed, &dispatch_config, rec)? {
        CheckResult::Sat(model) => {
            let assignment = model.to_assignment();
            if assertions
                .iter()
                .all(|&a| matches!(eval(arena, a, &assignment), Ok(Value::Bool(true))))
            {
                with_recorder(rec, |t| t.record_decided("coercion-relax", Verdict::Sat));
                Ok(CheckResult::Sat(model))
            } else {
                with_recorder(rec, |t| {
                    t.record_declined(
                        "coercion-relax",
                        DeclineReason::VerifierRejected(
                            VerifierRejected::CoercionRelaxCouplingFailed,
                        ),
                    );
                });
                Ok(CheckResult::Unknown(UnknownReason {
                    kind: UnknownKind::Incomplete,
                    detail: "int↔real coercion relaxation: candidate fails the original coupling"
                        .to_owned(),
                }))
            }
        }
        other => Ok(other), // Unsat (sound) or Unknown — already recorded by dispatch
    }
}

/// Node budget for the mixed-integer branch-and-bound; on exhaustion the result
/// is `unknown` (and `check_auto` falls back to the coercion relaxation).
const MAX_MILP_NODES: u32 = 2_000;

/// Decides a conjunctive mixed integer/real (`QF_LIRA`) query — with `to_real`
/// coercions intact — by mixed-integer linear branch-and-bound.
///
/// The query is lowered to an all-real LP by mapping every integer symbol to a
/// fresh real symbol and `to_real(i)` to that same symbol (so the coupling is
/// exact, not relaxed); the integer symbols are remembered as the integrality
/// constraints. Each branch-and-bound node solves the LP with the
/// Farkas-checked [`check_with_lra`] engine: `unsat` at a node is sound
/// (the LP relaxation has *more* solutions than the original), and a `sat` leaf
/// whose integer columns are all integral is **replayed against the original**
/// mixed query through the ground evaluator. Anything outside the linear mixed
/// fragment (nonlinear, `to_int`/`is_int`, bit-vectors, …) or the node budget
/// yields `unknown`, so the caller falls back to the sound relaxation.
fn check_with_milp(
    arena: &mut TermArena,
    assertions: &[TermId],
) -> Result<CheckResult, SolverError> {
    let mut lower = LiraLower::default();
    let mut real_assertions = Vec::with_capacity(assertions.len());
    for &a in assertions {
        real_assertions.push(lower.lower(arena, a)?);
    }
    // The fresh real symbols that must take integer values (former int symbols),
    // paired with the original integer symbol for model projection.
    let int_cols: Vec<(SymbolId, SymbolId)> =
        lower.int_to_real.iter().map(|(&i, &r)| (r, i)).collect();
    let mut budget = MAX_MILP_NODES;
    milp_bnb(arena, &real_assertions, &int_cols, assertions, &mut budget)
}

/// One branch-and-bound subtree over the all-real lowering `real_assertions`.
/// `int_cols` pairs each integrality-constrained real symbol with its original
/// integer symbol; `original` is the untouched mixed query (for `sat` replay).
fn milp_bnb(
    arena: &mut TermArena,
    real_assertions: &[TermId],
    int_cols: &[(SymbolId, SymbolId)],
    original: &[TermId],
    budget: &mut u32,
) -> Result<CheckResult, SolverError> {
    if *budget == 0 {
        // A deterministic search budget was hit (retryable with a larger budget),
        // not fundamental incompleteness — report ResourceLimit consistently with
        // the NRA branch-and-bound / refinement bounds.
        return Ok(CheckResult::Unknown(UnknownReason {
            kind: UnknownKind::ResourceLimit,
            detail: format!("MILP branch-and-bound exceeded {MAX_MILP_NODES} nodes"),
        }));
    }
    *budget -= 1;
    let model = match check_with_lra(arena, real_assertions)? {
        CheckResult::Unsat => return Ok(CheckResult::Unsat), // LP relaxation unsat ⇒ MILP unsat
        CheckResult::Unknown(r) => return Ok(CheckResult::Unknown(r)),
        CheckResult::Sat(model) => model,
    };
    // Find an integrality-constrained variable with a fractional LP value.
    for &(real_sym, _) in int_cols {
        let Some(Value::Real(q)) = model.get(real_sym) else {
            continue;
        };
        if q.is_integer() {
            continue;
        }
        let floor = q.numerator().div_euclid(q.denominator());
        let var = arena.var(real_sym);
        let err = |e: axeyum_ir::IrError| SolverError::Backend(e.to_string());
        // Left branch: var ≤ floor.
        let le_c = arena.real_const(Rational::integer(floor));
        let le = arena.real_le(var, le_c).map_err(err)?;
        let mut left = real_assertions.to_vec();
        left.push(le);
        let left_res = milp_bnb(arena, &left, int_cols, original, budget)?;
        if let CheckResult::Sat(m) = left_res {
            return Ok(CheckResult::Sat(m));
        }
        // Right branch: var ≥ floor + 1.
        let ge_c = arena.real_const(Rational::integer(floor + 1));
        let ge = arena.real_ge(var, ge_c).map_err(err)?;
        let mut right = real_assertions.to_vec();
        right.push(ge);
        let right_res = milp_bnb(arena, &right, int_cols, original, budget)?;
        // The two half-spaces var≤floor / var≥floor+1 cover every integer value,
        // so: sat if either branch is sat; unsat only if *both* are unsat; else
        // unknown (a branch hit the budget).
        return Ok(match (left_res, right_res) {
            (_, CheckResult::Sat(m)) | (CheckResult::Sat(m), _) => CheckResult::Sat(m),
            (CheckResult::Unsat, CheckResult::Unsat) => CheckResult::Unsat,
            (CheckResult::Unknown(r), _) | (_, CheckResult::Unknown(r)) => CheckResult::Unknown(r),
        });
    }
    // All integrality columns are integral: a genuine MILP candidate. Replay it
    // against the *original* mixed query through the ground evaluator.
    let mut assignment = axeyum_ir::Assignment::new();
    let mut projected = Model::new();
    for &(real_sym, int_sym) in int_cols {
        let value = match model.get(real_sym) {
            Some(Value::Real(q)) if q.is_integer() => Value::Int(q.numerator()),
            _ => return Ok(milp_unknown()),
        };
        assignment.set(int_sym, value.clone());
        projected.set(int_sym, value);
    }
    // Carry the genuine real variables straight through.
    for (sym, value) in model.iter() {
        if int_cols.iter().any(|&(r, _)| r == sym) {
            continue; // integer column, already projected to its int symbol
        }
        assignment.set(sym, value.clone());
        projected.set(sym, value);
    }
    for &a in original {
        match eval(arena, a, &assignment) {
            Ok(Value::Bool(true)) => {}
            _ => return Ok(milp_unknown()),
        }
    }
    Ok(CheckResult::Sat(projected))
}

fn milp_unknown() -> CheckResult {
    CheckResult::Unknown(UnknownReason {
        kind: UnknownKind::Incomplete,
        detail: "MILP candidate failed replay against the original query".to_owned(),
    })
}

/// Lowers a mixed integer/real query to an all-real one for the MILP LP oracle:
/// each integer symbol becomes a fresh real symbol, `to_real(i)` becomes that
/// symbol, and the integer linear operators map to their real counterparts.
#[derive(Default)]
struct LiraLower {
    /// Original integer symbol → fresh real symbol.
    int_to_real: std::collections::BTreeMap<SymbolId, SymbolId>,
    memo: HashMap<TermId, TermId>,
}

impl LiraLower {
    fn real_of_int(
        &mut self,
        arena: &mut TermArena,
        int_sym: SymbolId,
    ) -> Result<TermId, SolverError> {
        if let Some(&r) = self.int_to_real.get(&int_sym) {
            return Ok(arena.var(r));
        }
        let name = format!("!milp.{}", int_sym.index());
        let r = arena
            .declare_internal(&name, Sort::Real)
            .map_err(|e| SolverError::Backend(e.to_string()))?;
        self.int_to_real.insert(int_sym, r);
        Ok(arena.var(r))
    }

    #[allow(clippy::too_many_lines)]
    fn lower(&mut self, arena: &mut TermArena, t: TermId) -> Result<TermId, SolverError> {
        if let Some(&c) = self.memo.get(&t) {
            return Ok(c);
        }
        let err = |e: axeyum_ir::IrError| SolverError::Backend(e.to_string());
        let node = arena.node(t).clone();
        let out = match node {
            TermNode::BoolConst(_) | TermNode::RealConst(_) => t,
            // Bit-vectors (and any other leaf) are outside the mixed LIA/LRA
            // fragment this oracle lowers.
            TermNode::BvConst { .. } | TermNode::WideBvConst(_) => {
                return Err(milp_out_of_fragment());
            }
            TermNode::IntConst(n) => arena.real_const(Rational::integer(n)),
            // An integer constant outside `i128` has no `Rational::integer`
            // image (ADR-1702 keeps promotion opt-in), so it leaves this
            // fragment rather than being narrowed.
            TermNode::WideIntConst(_) => return Err(milp_out_of_fragment()),
            TermNode::Symbol(s) => match arena.sort_of(t) {
                Sort::Int => self.real_of_int(arena, s)?,
                Sort::Real | Sort::Bool => t,
                _ => return Err(milp_out_of_fragment()),
            },
            TermNode::App { op, args } => {
                // `to_real(i)` collapses to the lowered (real) integer operand.
                if matches!(op, Op::IntToReal) {
                    let inner = self.lower(arena, args[0])?;
                    self.memo.insert(t, inner);
                    return Ok(inner);
                }
                let mut low = Vec::with_capacity(args.len());
                for &a in &args {
                    low.push(self.lower(arena, a)?);
                }
                match op {
                    Op::IntNeg => arena.real_neg(low[0]).map_err(err)?,
                    Op::IntAdd => arena.real_add(low[0], low[1]).map_err(err)?,
                    Op::IntSub => arena.real_sub(low[0], low[1]).map_err(err)?,
                    Op::IntMul => arena.real_mul(low[0], low[1]).map_err(err)?,
                    Op::IntLt => arena.real_lt(low[0], low[1]).map_err(err)?,
                    Op::IntLe => arena.real_le(low[0], low[1]).map_err(err)?,
                    Op::IntGt => arena.real_gt(low[0], low[1]).map_err(err)?,
                    Op::IntGe => arena.real_ge(low[0], low[1]).map_err(err)?,
                    Op::Eq
                    | Op::BoolAnd
                    | Op::BoolOr
                    | Op::BoolNot
                    | Op::BoolXor
                    | Op::BoolImplies
                    | Op::Ite
                    | Op::RealNeg
                    | Op::RealAdd
                    | Op::RealSub
                    | Op::RealMul
                    | Op::RealLt
                    | Op::RealLe
                    | Op::RealGt
                    | Op::RealGe => build_app(arena, op, &low).map_err(err)?,
                    // to_int/is_int, integer div/mod/abs, bit-vectors, arrays, …
                    // are outside the linear mixed fragment this oracle handles.
                    _ => return Err(milp_out_of_fragment()),
                }
            }
        };
        self.memo.insert(t, out);
        Ok(out)
    }
}

fn milp_out_of_fragment() -> SolverError {
    SolverError::Unsupported("term outside the linear mixed integer/real fragment".to_owned())
}

/// Tries to refute an out-of-range `bv2nat` constraint (G2). Abstracts each
/// distinct `bv2nat(b)` to a fresh `Int` variable with its true range bound
/// `0 <= n <= 2^W - 1` and runs the exact integer refuters on the relaxation; an
/// `unsat` of the (range-bounded) relaxation transfers soundly to the original
/// (every model induces one of the relaxation, taking `n := bv2nat(b)`).
///
/// Returns `Ok(true)` only when the original is **provably** `unsat`; `Ok(false)`
/// for "no abstractable `bv2nat`" or "could not refute" (the caller proceeds on
/// the original assertions, where the bit-blaster handles `bv2nat` natively).
///
/// The abstraction declares fresh `!bv2nat.*` symbols and is only ever used to
/// derive `unsat`, so it runs on an isolated **clone** of the arena: the original
/// assertion `TermId`s are index-stable in the clone, and nothing (no fresh
/// symbol, no rewritten term) leaks back into the caller's arena or any sat model.
fn refute_bv2nat_out_of_range(
    arena: &TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<bool, SolverError> {
    let deadline = config.timeout.and_then(|limit| Instant::now().checked_add(limit));
    let mut scratch = arena.clone();
    let Some(relaxed) =
        crate::bv2nat_bound::abstract_bv2nat_for_refutation(&mut scratch, assertions)?
    else {
        return Ok(false);
    };
    // Only `unsat` is taken from this route, and every mode of the elimination is a
    // relaxation, so `unsat` transfers at any zero-divisor group count (ADR-1730).
    let lin = axeyum_rewrite::eliminate_int_divmod(&mut scratch, &relaxed)
        .map_err(|e| SolverError::Backend(e.to_string()))?
        .into_assertions();
    Ok(
        crate::lia_gcd::prove_lia_unsat_by_diophantine_within(&scratch, &lin, deadline)
            || matches!(
                check_with_lia_simplex_within(
                    &scratch,
                    &lin,
                    deadline,
                ),
                Ok(CheckResult::Unsat)
            )
            || matches!(
                check_with_lia_dpll(&mut scratch, &lin, config),
                Ok(CheckResult::Unsat)
            ),
    )
}

/// Declines a `sat` that came out of a zero-divisor relaxation the elimination did
/// not congruence-close (ADR-1730).
///
/// `eliminate_int_divmod` maps each `div a 0` / `mod a 0` group to a fresh
/// unconstrained variable — SMT-LIB leaves the value underspecified — and ties the
/// groups together with pairwise congruence lemmas so that a satisfying assignment
/// induces a genuine total `div(·, 0)`. Above `MAX_CONGRUENCE_GROUPS` those lemmas
/// are skipped. Dropping conjuncts only ENLARGES the model set, so `unsat` and
/// `unknown` pass through untouched at every group count; a `sat`, however, may
/// give two provably-equal dividends different free values, which no total function
/// can produce. That is a wrong `sat`, so it becomes a first-class `unknown` whose
/// detail names the group count and the bound.
fn guard_zero_divisor_sat(
    result: CheckResult,
    congruence: axeyum_rewrite::ZeroDivisorCongruence,
) -> CheckResult {
    if congruence.sat_transfers() {
        return result;
    }
    match result {
        CheckResult::Sat(_) => CheckResult::Unknown(UnknownReason {
            kind: UnknownKind::Incomplete,
            detail: format!(
                "int div/mod-by-zero relaxation was not congruence-closed \
                 ({} distinct zero-divisor dividends exceeds the {} bound), so a \
                 `sat` of the relaxation need not be a model of the original",
                congruence.groups(),
                axeyum_rewrite::MAX_CONGRUENCE_GROUPS,
            ),
        }),
        other => other,
    }
}

/// What the int-linear routes need in order to decide whether a `sat` of the
/// div/mod-**eliminated** form is a certificate for the **original** query.
///
/// The three routes below (`lia-simplex`, `lia-dpll`, and the fused group) all
/// solve `lin` — the output of [`axeyum_rewrite::eliminate_int_divmod`] — and
/// return the verdict *and the model* as the answer for the caller's original
/// assertions. That is sound for the verdict and **not** sound for the model:
/// see [`replay_int_linear_sat`].
struct IntLinearSatGuard<'a> {
    /// The caller's assertions, before elimination.
    original: &'a [TermId],
    /// The fresh symbols standing for the eliminated `div`/`mod`/`abs` terms.
    /// Taken from the producer's own record — used only for *which symbol is
    /// internal*, never for what its value should be.
    internal: BTreeSet<SymbolId>,
    congruence: axeyum_rewrite::ZeroDivisorCongruence,
}

impl<'a> IntLinearSatGuard<'a> {
    /// Captures what the routes will need before `into_assertions` consumes the
    /// elimination.
    fn from_elimination(
        original: &'a [TermId],
        elimination: &axeyum_rewrite::IntDivModElimination,
    ) -> Self {
        Self {
            original,
            internal: elimination.replacements().iter().map(|&(_, s)| s).collect(),
            congruence: elimination.congruence(),
        }
    }
}

/// Declines an int-linear `sat` whose model is not a model of the **original**
/// assertions, and strips the elimination's internal symbols from the one that
/// is (roadmap 2.10).
///
/// `eliminate_int_divmod` replaces each `div a 0` / `mod a 0` with a fresh
/// unconstrained `!divmod_k`, because SMT-LIB leaves those values
/// underspecified. The ground evaluator does **not**: `eval` pins `div a 0 = 0`
/// and `mod a 0 = a` (`axeyum-ir/src/eval.rs`). `Model` has no component for an
/// integer division-at-zero interpretation — the way it has `real_div_zero` for
/// the real case — so when a route picks `!divmod_0 = 5` for `(div x 0)`, that
/// choice is **structurally unrepresentable** in the certificate the caller
/// receives. The caller's replay then falls back to the evaluator's convention
/// and the assertion evaluates `false`.
///
/// Measured, not hypothesised. Before this guard,
/// `(= x 3) ∧ (= (div x 0) 5)` returned `Sat` from both `check_auto` and the
/// public `solve_smtlib` front door with the model `x = 3, !divmod_0 = 5`:
/// a model that leaks an internal symbol the caller never declared, omits any
/// representation of the choice that made the query satisfiable, and replays
/// `false` at assertion #1. `sat` was the correct **verdict** (SMT-LIB leaves
/// `div`-by-zero free) and the **certificate** was wrong, which is exactly the
/// SOUND-1 shape (`c41dd4264`) one theory over.
///
/// So this is a certificate guard, not a verdict guard, and it degrades to a
/// first-class `unknown` rather than emitting a `sat` that cannot be checked —
/// the repository's standing rule that every `sat` must be checkable by
/// evaluating the *original* term against the lifted model.
fn replay_int_linear_sat(
    arena: &TermArena,
    guard: &IntLinearSatGuard<'_>,
    result: CheckResult,
) -> CheckResult {
    // ADR-1730's congruence guard first: it rejects a strictly different class
    // (a `sat` that gives provably-equal dividends different free values) and
    // keeps its own tests.
    let result = guard_zero_divisor_sat(result, guard.congruence);
    let CheckResult::Sat(model) = result else {
        return result;
    };
    if guard.internal.is_empty() {
        // Nothing was eliminated, so `lin` IS the original and the model the
        // routes already replay is already the caller's. Returning here keeps
        // the overwhelmingly common integer query on exactly the path it has
        // always taken.
        return CheckResult::Sat(model);
    }
    // The fresh symbols are the elimination's scratch state, not part of the
    // caller's vocabulary. Emitting them is a leak in its own right: the caller
    // gets a binding for a symbol it never declared.
    let mut emitted = Model::new();
    for (symbol, value) in model.iter() {
        if !guard.internal.contains(&symbol) {
            emitted.set(symbol, value);
        }
    }
    for (func, value) in model.functions() {
        emitted.set_function(func, value.clone());
    }
    for (numerator, quotient) in model.real_div_zeros() {
        emitted.set_real_div_zero(numerator, quotient);
    }

    // The replay that decides it, against the ORIGINAL assertions and against
    // the exact artifact the caller receives — not against `lin`, and not
    // against the richer internal state the routes solved over.
    let assignment = emitted.to_assignment();
    for &assertion in guard.original {
        if !matches!(eval(arena, assertion, &assignment), Ok(Value::Bool(true))) {
            return CheckResult::Unknown(UnknownReason {
                kind: UnknownKind::Incomplete,
                detail: format!(
                    "int div/mod elimination produced a `sat` of the eliminated form whose \
                     model is not a model of the original query (assertion #{} does not \
                     replay); the chosen value of a div/mod-at-zero term is not \
                     representable in `Model`, so the certificate cannot carry it",
                    assertion.index()
                ),
            });
        }
    }
    CheckResult::Sat(emitted)
}

/// The exact integer linear-refuter chain (bv2nat-range → Diophantine →
/// LIA-simplex → LIA-DPLL), split from [`check_auto_dispatch`] for length. Each
/// is a sound refuter / complete decider over the linear integer fragment;
/// anything outside it declines (`Unsupported`) and `Ok(None)` is returned so the
/// dispatcher falls through to the nonlinear/bit-blasting tail. Verdict logic is
/// verbatim the inlined original; `rec` only annotates the existing sites.
#[allow(clippy::too_many_lines)]
fn dispatch_int_linear_refuters(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    features: &Features,
    dispatch_deadline: Option<Instant>,
    rec: &mut Recorder<'_>,
) -> Result<Option<CheckResult>, SolverError> {
    let _phase = crate::phase_breadcrumb::enter("int-linear:dispatch");
    // `bv2nat(b)` finite-range refutation (G2): abstract each distinct `bv2nat(b)`
    // to a fresh range-bounded `Int` var and try the exact refuters; an `unsat` of
    // the relaxation transfers soundly. Only ever turns `unknown` into `unsat`.
    if refute_bv2nat_out_of_range(
        arena,
        assertions,
        &config_with_remaining_deadline(config, dispatch_deadline),
    )? {
        with_recorder(rec, |t| t.record_decided("bv2nat-range", Verdict::Unsat));
        return Ok(Some(CheckResult::Unsat));
    }
    // `div`/`mod`-by-constant and `abs` are first eliminated into exact linear
    // constraints (equisatisfiable), so the *complete* simplex/DPLL path decides
    // them for both `sat` and `unsat` — not just the sat-only bit-blaster.
    let elim = axeyum_rewrite::eliminate_int_divmod(arena, assertions)
        .map_err(|e| SolverError::Backend(e.to_string()))?;
    // ADR-1730. Above `MAX_CONGRUENCE_GROUPS` the zero-divisor Ackermann lemmas are
    // NOT emitted, and the mode used to be invisible here. It is a relaxation, so
    // `unsat` transfers at every group count — but this route does not only refute:
    // the simplex and DPLL verdicts below are returned as the answer for the
    // ORIGINAL query, `Sat` included, and a `sat` of a relaxation that is not
    // congruence-closed need not be a model of the original. `guard_zero_divisor_sat`
    // turns exactly that case into a first-class `unknown` naming the group count.
    // A decline is a legal discharge (ADR-1721); a silent `sat` is not.
    // Captured before `into_assertions` consumes the elimination: the three
    // routes below solve `lin` and hand the caller the result *for the original
    // query*, so each needs the original assertions and the internal-symbol set
    // to check that the model it is about to emit is a model of what was asked
    // (roadmap 2.10). The symbol set is empty for the overwhelming majority of
    // integer queries, where `replay_int_linear_sat` short-circuits.
    let sat_guard = IntLinearSatGuard::from_elimination(assertions, &elim);
    let lin = elim.into_assertions();
    // Diophantine system refutation: integer (fraction-free) row reduction of the
    // *system* of top-level integer equalities — a sound refutation that decides
    // even *unbounded* systems the simplex/B&B cannot terminate on.
    if crate::lia_gcd::prove_lia_unsat_by_diophantine_within(arena, &lin, dispatch_deadline) {
        with_recorder(rec, |t| t.record_decided("lia-diophantine", Verdict::Unsat));
        return Ok(Some(CheckResult::Unsat));
    }
    if axeyum_ir::stop::past_deadline(dispatch_deadline) {
        let result = CheckResult::Unknown(timeout_reason(
            "Diophantine elimination exceeded the deadline",
        ));
        with_recorder(rec, |t| t.record_result("lia-diophantine", &result));
        return Ok(Some(result));
    }
    // Deadline-aware: branch-and-bound on an unbounded integer difference
    // constraint (`c > y ∧ c < y+1`) grinds toward the node budget, so honor
    // `config.timeout` here rather than spinning past it.
    match check_with_lia_simplex_within(arena, &lin, dispatch_deadline) {
        Ok(result) => {
            let result = replay_int_linear_sat(arena, &sat_guard, result);
            with_recorder(rec, |t| t.record_result("lia-simplex", &result));
            return Ok(Some(result));
        }
        Err(SolverError::Unsupported(message)) => {
            with_recorder(rec, |t| {
                t.record_declined("lia-simplex", unsupported_decline(&message));
            });
        }
        Err(other) => return Err(other),
    }
    if should_route_uf_arith_before_lia_dpll(arena, assertions, features) {
        let pairs = crate::euf::ackermann_congruence_pairs(arena, assertions);
        with_recorder(rec, |t| {
            t.record_declined(
                "lia-dpll",
                DeclineReason::from_unknown(&UnknownReason {
                    kind: UnknownKind::ResourceLimit,
                    detail: format!(
                        "generic LIA DPLL skipped for overbound non-array integer \
                         UF+arithmetic query (ackermann_pairs={pairs}); route the single \
                         large function-free arithmetic abstraction through the UF-aware \
                         lazy CEGAR path instead"
                    ),
                }),
            );
        });
        return Ok(None);
    }
    let mut group: Option<IntLinearGroup> = None;
    // Both modes share the dispatch deadline. A difference-logic probe
    // can spend 21 s of a 24 s budget before either mode starts.
    let remaining = config_with_remaining_deadline(config, dispatch_deadline);
    if int_linear_portfolio_workers() > 1 {
        group = Some(run_int_linear_group(
            arena, &lin, &remaining, &sat_guard, rec,
        )?);
        if let Some(group) = &mut group
            && let Some(decided) = group.decided_by_a_later_arm.take()
        {
            return Ok(Some(decided));
        }
    }
    // `lia-dpll` is the group's FIRST arm, so when the group ran it has already
    // been run -- on the group's clock, on its own arena clone, and recorded.
    // Calling it again here would run the ladder's main integer route TWICE per
    // query and put two `lia-dpll` rows in the trail. Taking the group's result
    // is not an optimisation; it is the difference between one dispatch and two.
    let already_recorded = group.is_some();
    let lia_result = match group {
        Some(group) => group.first_arm,
        None => check_with_lia_dpll(arena, &lin, &remaining)
            .map(|result| replay_int_linear_sat(arena, &sat_guard, result)),
    };
    match lia_result {
        Ok(mut result) => {
            // The group already projected and replayed every SAT arm.
            if let CheckResult::Unknown(reason) = &result
                && features.has_function
                && is_budget_unknown_kind(reason.kind)
            {
                result =
                    CheckResult::Unknown(annotate_lia_budget_before_uf(arena, assertions, reason));
            }
            if !already_recorded {
                with_recorder(rec, |t| t.record_result("lia-dpll", &result));
            }
            match &result {
                CheckResult::Unknown(reason)
                    if features.has_function && !is_budget_unknown_kind(reason.kind) =>
                {
                    Ok(None)
                }
                _ => Ok(Some(result)),
            }
        }
        Err(SolverError::Unsupported(message)) => {
            if !already_recorded {
                with_recorder(rec, |t| {
                    t.record_declined("lia-dpll", unsupported_decline(&message));
                });
            }
            Ok(None)
        }
        Err(other) => Err(other),
    }
}

/// The default worker count for the integer-linear fused group.
///
/// `1` is the sequential ladder: [`dispatch_int_linear_refuters`] does not even
/// construct a group at this setting, so the single-threaded path is the
/// pre-portfolio path unchanged rather than a re-derivation of it.
const DEFAULT_INT_LINEAR_PORTFOLIO_WORKERS: usize = 1;

/// How many workers the integer-linear fused group may use.
///
/// Read once per process from `AXEYUM_PORTFOLIO_WORKERS`. A resource decision
/// belongs to the operator, not to the query: the arms of this group each want
/// a whole core for most of a competition budget, and how many cores exist is
/// not something the dispatcher can read off the formula.
fn int_linear_portfolio_workers() -> usize {
    static RESOLVED: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    if let Some(workers) = INT_LINEAR_PORTFOLIO_WORKERS_OVERRIDE.with(std::cell::Cell::get) {
        return workers;
    }
    *RESOLVED.get_or_init(|| {
        std::env::var("AXEYUM_PORTFOLIO_WORKERS")
            .ok()
            .and_then(|value| value.trim().parse::<usize>().ok())
            .unwrap_or(DEFAULT_INT_LINEAR_PORTFOLIO_WORKERS)
    })
}

std::thread_local! {
    /// Per-thread override of [`int_linear_portfolio_workers`].
    ///
    /// The env-var reading is a process-wide `OnceLock`, which makes an
    /// in-process A/B between one worker and two impossible -- and that A/B is
    /// the only way to test a scheduling change against the schedule it
    /// replaced. Thread-local rather than global for the same reason lane
    /// identity is: a test binary runs its cases in parallel, and a global
    /// would let one case decide another case's policy.
    static INT_LINEAR_PORTFOLIO_WORKERS_OVERRIDE: std::cell::Cell<Option<usize>> =
        const { std::cell::Cell::new(None) };
}

/// Sets the integer-linear group's worker count on this thread until dropped.
///
/// Restores the previous value rather than clearing it, so nesting is safe.
///
/// Dropping this guard restores thread-local state on its installing thread.
///
/// ```compile_fail,E0277
/// fn transferable<T: Send>() {}
/// transferable::<axeyum_solver::IntLinearPortfolioWorkersGuard>();
/// ```
#[derive(Debug)]
pub struct IntLinearPortfolioWorkersGuard(Option<usize>, core::marker::PhantomData<*const ()>);

impl IntLinearPortfolioWorkersGuard {
    /// Overrides the worker count on this thread.
    #[must_use]
    pub fn set(workers: usize) -> Self {
        Self(
            INT_LINEAR_PORTFOLIO_WORKERS_OVERRIDE.with(|cell| cell.replace(Some(workers))),
            core::marker::PhantomData,
        )
    }
}

impl Drop for IntLinearPortfolioWorkersGuard {
    fn drop(&mut self) {
        INT_LINEAR_PORTFOLIO_WORKERS_OVERRIDE.with(|cell| cell.set(self.0));
    }
}

/// The arms of the integer-linear fused group, in priority order.
///
/// **Why these two.** On the committed loss population, four files are decided
/// alone at the competition budget by the bounded integer blast -- 8.5 s to
/// 17.3 s -- while the ladder spends the same clock inside `lia-dpll` (or
/// arrives with 2.6 s left, having spent 21 s in `dl-online`). No reservation
/// collects them: on `QF_LIA/.../182-incremental_scheduling-17280-0` the whole
/// 24 s is *inside* `lia-dpll`, so any slice large enough for the blast is a
/// slice taken from the route that decides the rest of the division. Two arms,
/// two cores, both get the whole budget.
///
/// `lia-dpll` is first because it is the ladder's own next route and decides
/// the overwhelming majority of this fragment; the declared order is also the
/// tie-break, so the group's verdict on a query both arms decide is
/// `lia-dpll`'s -- the verdict the sequential ladder would have returned.
///
/// The blast arm is the tree's existing width ladder, not a fresh call to
/// `check_with_all_theories`: with integers present the combined path reports
/// `Unknown` for an in-range `unsat`, so only the width ladder's
/// replay-checked `Sat` and integer-free `Unsat` are sound here, and a second
/// hand-rolled copy of that reasoning is how a wrong `unsat` gets shipped.
const INT_LINEAR_PORTFOLIO_ARMS: [crate::portfolio::Arm; 2] = [
    crate::portfolio::Arm {
        route: "lia-dpll",
        weight: 3,
        run: check_with_lia_dpll,
    },
    crate::portfolio::Arm {
        route: "int-blast-ladder",
        weight: 1,
        run: dispatch_int_blast_width_ladder,
    },
];

/// What the integer-linear fused group produced.
///
/// Split into the first arm and the rest because the caller's handling of
/// `lia-dpll`'s own result is established behaviour -- the `has_function`
/// fall-through, the budget annotation, the zero-divisor guard -- and belongs to
/// that route, not to the group.
struct IntLinearGroup {
    /// `lia-dpll`'s result, for the caller's established handling.
    first_arm: Result<CheckResult, SolverError>,
    /// A verdict from an arm AFTER `lia-dpll`, when one decided.
    decided_by_a_later_arm: Option<CheckResult>,
}

/// Runs the integer-linear fused group over `lin` (the div/mod-eliminated
/// assertions -- **one query**, which is what makes the group's cross-arm
/// disagreement gate meaningful).
///
/// Records every arm it ran, in **declared** order: the trail's contents depend
/// on the race but its shape must not.
///
/// # Errors
///
/// Propagates a cross-arm disagreement from
/// [`crate::portfolio::FusedGroup::run`] as a [`SolverError`]: two routes
/// contradicting each other on one query is a soundness defect and must not be
/// resolved into a verdict.
fn run_int_linear_group(
    arena: &TermArena,
    lin: &[TermId],
    config: &SolverConfig,
    sat_guard: &IntLinearSatGuard<'_>,
    rec: &mut Recorder<'_>,
) -> Result<IntLinearGroup, SolverError> {
    let group = crate::portfolio::FusedGroup::new(
        &INT_LINEAR_PORTFOLIO_ARMS,
        int_linear_portfolio_workers(),
    );
    let outcome = group.run(arena, lin, config)?;
    let winner = outcome.winner;
    let mut first_arm = Ok(CheckResult::Unknown(UnknownReason {
        kind: UnknownKind::Other,
        detail: String::from("portfolio first arm produced no outcome"),
    }));
    let mut decided_by_a_later_arm = None;
    for (index, arm) in outcome.arms.into_iter().enumerate() {
        let route = arm.route;
        // `labelled` is what puts "stopped because another arm decided" into a
        // cancelled arm's `unknown`. Without it a reader of the trail sees a
        // plain budget `unknown` and concludes the route ran out of time, which
        // is the opposite of what happened.
        match arm.labelled() {
            Ok(result) => {
                let result = replay_int_linear_sat(arena, sat_guard, result);
                with_recorder(rec, |t| t.record_result(route, &result));
                if index == 0 {
                    first_arm = Ok(result);
                } else if winner == Some(index) {
                    decided_by_a_later_arm = Some(result);
                }
            }
            Err(SolverError::Unsupported(message)) => {
                with_recorder(rec, |t| {
                    t.record_declined(route, unsupported_decline(&message));
                });
                if index == 0 {
                    first_arm = Err(SolverError::Unsupported(message));
                }
            }
            Err(other) => return Err(other),
        }
    }
    Ok(IntLinearGroup {
        first_arm,
        decided_by_a_later_arm,
    })
}

fn should_route_uf_arith_before_lia_dpll(
    arena: &TermArena,
    assertions: &[TermId],
    features: &Features,
) -> bool {
    features.has_int
        && !features.has_real
        && !features.has_array
        && features.has_function
        && has_arithmetic_function(arena)
        && crate::euf::ackermann_congruence_pairs(arena, assertions)
            > crate::euf::MAX_ACKERMANN_CONGRUENCE_PAIRS
}

fn annotate_lia_budget_before_uf(
    arena: &TermArena,
    assertions: &[TermId],
    reason: &UnknownReason,
) -> UnknownReason {
    UnknownReason {
        kind: reason.kind,
        detail: format!(
            "{}; downstream UF-aware routes were not reached because the generic LIA DPLL \
             route exhausted its budget first (arithmetic_function={}, ackermann_pairs={})",
            reason.detail,
            has_arithmetic_function(arena),
            crate::euf::ackermann_congruence_pairs(arena, assertions)
        ),
    }
}

const MAX_PRE_LIA_UF_PROBE_ASSERTIONS: usize = 256;

fn dispatch_arith_uf_overbound_probe_before_lia(
    arena: &TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    features: &Features,
    rec: &mut Recorder<'_>,
) -> Result<Option<CheckResult>, SolverError> {
    if !features.has_int
        || features.has_real
        || features.has_array
        || !features.has_function
        || !has_arithmetic_function(arena)
    {
        return Ok(None);
    }
    let pairs = crate::euf::ackermann_congruence_pairs(arena, assertions);
    if pairs <= crate::euf::MAX_ACKERMANN_CONGRUENCE_PAIRS {
        return Ok(None);
    }
    if assertions.len() > MAX_PRE_LIA_UF_PROBE_ASSERTIONS {
        with_recorder(rec, |t| {
            t.record_declined(
                "uf-arith-lazy-overbound-pre-lia",
                DeclineReason::from_unknown(&UnknownReason {
                    kind: UnknownKind::ResourceLimit,
                    detail: format!(
                        "pre-LIA UF+arithmetic probe skipped for generated query with {} \
                         assertions > {MAX_PRE_LIA_UF_PROBE_ASSERTIONS} (ackermann_pairs={pairs}); \
                         avoid duplicating the large function-free arithmetic skeleton solve",
                        assertions.len()
                    ),
                }),
            );
        });
        return Ok(None);
    }

    // Run on a clone so an inconclusive probe cannot enlarge the caller's arena
    // before the existing generic LIA fallback. Original SymbolId/FuncId values
    // are stable across the clone, so a returned model is still over the original
    // query surface.
    let mut scratch = arena.clone();
    let probe_config = pre_lia_uf_probe_budget(config);
    let probe = crate::euf::try_lazy_arith_for_overbound(
        &mut scratch,
        assertions,
        &probe_config,
        "UF+arithmetic pre-LIA probe",
    );
    let Some(result) = (match probe {
        Ok(result) => result,
        Err(SolverError::Unsupported(message)) => {
            with_recorder(rec, |t| {
                t.record_declined(
                    "uf-arith-lazy-overbound-pre-lia",
                    unsupported_decline(&message),
                );
            });
            return Ok(None);
        }
        Err(SolverError::Backend(detail)) => {
            with_recorder(rec, |t| {
                t.record_declined(
                    "uf-arith-lazy-overbound-pre-lia",
                    DeclineReason::VerifierRejected(VerifierRejected::Backend(detail)),
                );
            });
            return Ok(None);
        }
        Err(other) => return Err(other),
    }) else {
        return Ok(None);
    };

    with_recorder(rec, |t| match &result {
        CheckResult::Sat(_) => {
            t.record_decided("uf-arith-lazy-overbound-pre-lia", Verdict::Sat);
        }
        CheckResult::Unsat => {
            t.record_decided("uf-arith-lazy-overbound-pre-lia", Verdict::Unsat);
        }
        CheckResult::Unknown(reason) => t.record_declined(
            "uf-arith-lazy-overbound-pre-lia",
            DeclineReason::from_unknown(reason),
        ),
    });

    match result {
        CheckResult::Sat(_) | CheckResult::Unsat => Ok(Some(result)),
        CheckResult::Unknown(_) => Ok(None),
    }
}

/// How the dispatcher spends its budget when the eager Ackermann admission
/// bound (`crate::euf::MAX_ACKERMANN_CONGRUENCE_PAIRS`, `64`) fires on a
/// UF+arithmetic query.
///
/// # Why this is a policy and not a constant
///
/// `try_lazy_arith_for_overbound` returns `Some(..)` **exactly when** the eager
/// bound would have fired, and `dispatch_uf_fast_paths` used to return that
/// result unconditionally — *including its `Unknown`*. So on any non-array
/// UF+arithmetic query with more than 64 congruence pairs, every route below it
/// in the ladder was unreachable: `euf-online`, `euf-offline`, and
/// `dispatch_uf_arith_online` — the online model-based EUF+LIA combination,
/// which is the architecture Z3 (`setup_QF_UFLIA` registers `theory_lra` over
/// native congruence closure) and cvc5 (`--ackermann` is expert-only, default
/// false, and force-disabled when UF is present) actually use for this logic.
/// Neither reference solver Ackermannizes UFLIA at all.
///
/// Selected by `AXEYUM_UF_ARITH_OVERBOUND` (`terminal` / `probe` / `skip`) so
/// the three arms can be A/B-ed on one binary; the default is
/// [`Self::CegarProbe`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UfArithOverboundPolicy {
    /// The lazy CEGAR receives the whole wall-clock budget and its result —
    /// `Unknown` included — is the dispatcher's final answer. This is the
    /// behaviour that made the routes below unreachable; kept as a named arm so
    /// the change can be measured against it rather than only remembered.
    CegarTerminal,
    /// The lazy CEGAR receives the remaining budget **less the ladder's
    /// reserve** (`1/``UF_ARITH_LADDER_RESERVE_SHARE`) as a probe; a decided
    /// verdict is returned, and an `Unknown` declines the route so the ladder
    /// below runs on the reserve. Default.
    CegarProbe,
    /// The lazy CEGAR does not run at all. A measurement arm: it reports what
    /// the routes underneath decide on their own, with no budget split to
    /// confound the comparison.
    SkipCegar,
}

/// The fraction of the remaining wall-clock budget held back from the lazy
/// CEGAR for the ladder underneath it, under
/// [`UfArithOverboundPolicy::CegarProbe`]. The CEGAR gets everything else, and
/// the ladder runs against the dispatcher's *entry* deadline, so the two
/// together stay inside the caller's budget rather than re-spending it.
///
/// **A RESERVE, not a split, and the difference is measured.** The first
/// version of this constant halved the budget, copying [`uf_arith_online_probe_budget`]'s
/// precedent. On the committed 200-file `QF_UFLIA` list that cost **four** files
/// we previously decided, all of them files the CEGAR needs more than half the
/// budget for: `hash_sat_05_14` (12.7 s), `xs_23_33` (13.3 s),
/// `hash_uns_05_17` (15.5 s), `hash_uns_05_20` (23.7 s). It bought nothing for
/// that, because the routes the change unblocks do not need half the clock: on
/// the nine files it wins, the ladder decides in **307–625 ms** (the `skip`
/// arm's wall clock, where no CEGAR runs at all). A half-budget split spent
/// twelve seconds to buy four hundred milliseconds of work.
///
/// `4` is chosen against **both** bounds the measurement gives, which is why it
/// is neither the largest nor the smallest defensible value:
///
/// - it leaves the CEGAR 18 s of a 24 s budget, above **three of the four**
///   regressing files' requirements (12.7 / 13.3 / 15.5 s);
/// - it gives the ladder 6 s, about **ten times** the largest ladder time
///   observed (625 ms).
///
/// The fourth, `hash_uns_05_20` at 23.7 s of a 24 s budget, is not recoverable
/// by any reserve at all: a route that needs 99% of the clock cannot share it.
/// That file is the honest, named cost of making the ladder reachable, not an
/// oversight.
///
/// A bigger reserve starves the CEGAR on files it still decides; a smaller one
/// leaves the ladder's 0.4 s of work sitting behind 21 s of CEGAR on a 24 s
/// budget, where contention alone can eat the difference. Neither failure is
/// hypothetical: the half-budget version cost four files, and the 1/8-reserve
/// version was rejected before it shipped for the second reason.
/// Measurement: `docs/research/12-performance/uf-arith-overbound-2026-09-08.md`.
///
/// An unbounded configuration (`timeout == None`) is left unbounded: there is
/// no clock to share, and both arms then decline only on their deterministic
/// size guards.
const UF_ARITH_LADDER_RESERVE_SHARE: u32 = 4;

impl UfArithOverboundPolicy {
    /// The short name this policy is selected by and reported as.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::CegarTerminal => "terminal",
            Self::CegarProbe => "probe",
            Self::SkipCegar => "skip",
        }
    }
}

std::thread_local! {
    /// A per-thread override of the process policy, set by
    /// [`UfArithOverboundPolicyGuard`]. It exists because the process policy is
    /// read once from the environment: without it, the three arms could only be
    /// A/B-ed across separate processes, and no test could exercise more than
    /// one of them.
    static UF_ARITH_OVERBOUND_OVERRIDE: std::cell::Cell<Option<UfArithOverboundPolicy>> =
        const { std::cell::Cell::new(None) };
}

/// Forces `policy` on this thread for the lifetime of the guard, restoring the
/// previous setting on drop.
pub struct UfArithOverboundPolicyGuard(Option<UfArithOverboundPolicy>);

impl UfArithOverboundPolicyGuard {
    /// Overrides the process policy on this thread.
    #[must_use]
    pub fn set(policy: UfArithOverboundPolicy) -> Self {
        UfArithOverboundPolicyGuard(UF_ARITH_OVERBOUND_OVERRIDE.with(|c| c.replace(Some(policy))))
    }
}

impl Drop for UfArithOverboundPolicyGuard {
    fn drop(&mut self) {
        UF_ARITH_OVERBOUND_OVERRIDE.with(|c| c.set(self.0));
    }
}

/// The [`UfArithOverboundPolicy`] in force on this thread: a live
/// [`UfArithOverboundPolicyGuard`]'s choice, else the process policy resolved
/// once from `AXEYUM_UF_ARITH_OVERBOUND`. An unset or unrecognised environment
/// value is the default, so a typo degrades to the shipped behaviour rather
/// than to an arm nobody chose.
fn uf_arith_overbound_policy() -> UfArithOverboundPolicy {
    static RESOLVED: std::sync::OnceLock<UfArithOverboundPolicy> = std::sync::OnceLock::new();
    if let Some(policy) = UF_ARITH_OVERBOUND_OVERRIDE.with(std::cell::Cell::get) {
        return policy;
    }
    *RESOLVED.get_or_init(
        || match std::env::var("AXEYUM_UF_ARITH_OVERBOUND").as_deref() {
            Ok("terminal") => UfArithOverboundPolicy::CegarTerminal,
            Ok("skip") => UfArithOverboundPolicy::SkipCegar,
            _ => UfArithOverboundPolicy::CegarProbe,
        },
    )
}

std::thread_local! {
    /// Whether over-bound UF+arithmetic dispatch counters are being collected on
    /// this thread. See [`UfArithOverboundStatsGuard`].
    static COLLECT_UF_ARITH_OVERBOUND_STATS: std::cell::Cell<bool> =
        const { std::cell::Cell::new(false) };
    /// The counters accumulated since the active guard was created.
    static UF_ARITH_OVERBOUND_STATS: std::cell::Cell<UfArithOverboundStats> =
        const { std::cell::Cell::new(UfArithOverboundStats::ZERO) };
}

/// Clock-free counters for the over-bound UF+arithmetic decision point: how
/// often the eager Ackermann bound fired, what the lazy CEGAR did with the
/// query, and whether the ladder below it got to run.
///
/// Every field is a count, never a duration — timing for this decision point is
/// already carried by [`crate::RouteTrace`]'s per-attempt `bound_by`/`bound_ms`,
/// and a second clock here would only give a reader two numbers to reconcile.
/// What the route trail cannot say is *why* the route stopped: `cegar_unknown`
/// split from `cegar_decided`, and `fell_through` split from `terminal_unknown`,
/// is the difference between "the CEGAR could not decide this" and "the CEGAR
/// could not decide this **and nothing else was allowed to try**".
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
#[non_exhaustive]
pub struct UfArithOverboundStats {
    /// Queries on which the eager Ackermann bound fired, so this decision point
    /// was reached at all.
    pub engaged: u32,
    /// Of those, the ones on which the lazy CEGAR was skipped entirely
    /// ([`UfArithOverboundPolicy::SkipCegar`]).
    pub cegar_skipped: u32,
    /// Of those, the ones the lazy CEGAR decided (`sat` or `unsat`).
    pub cegar_decided: u32,
    /// Of those, the ones on which the lazy CEGAR returned `Unknown`.
    pub cegar_unknown: u32,
    /// `Unknown`s returned as the dispatcher's final answer, with the ladder
    /// below never entered. A nonzero count here on a division we lose is the
    /// signal this counter exists for.
    pub terminal_unknown: u32,
    /// `Unknown`s after which the ladder below (`euf-online`, `euf-offline`,
    /// `uf-arith-online`, eager `uf-arithmetic`) was allowed to run.
    pub fell_through: u32,
    /// Queries refused **before** the CEGAR by the secondary (pathological)
    /// lazy bounds — pair count above `MAX_LAZY_ACKERMANN_CONGRUENCE_PAIRS`,
    /// DAG above `MAX_LAZY_DAG_NODES`, or depth above `MAX_LAZY_DEPTH`. These
    /// stay terminal under every policy: they are the inputs on which the
    /// routes below would blow up exactly as the eager route would, which is
    /// what the bound exists for. Counted separately so "we refused" is never
    /// read as "the CEGAR tried and failed".
    pub pathological_refusals: u32,
}

impl UfArithOverboundStats {
    /// The all-zero counters, so the thread-local can be a `const` initializer.
    const ZERO: Self = Self {
        engaged: 0,
        cegar_skipped: 0,
        cegar_decided: 0,
        cegar_unknown: 0,
        terminal_unknown: 0,
        fell_through: 0,
        pathological_refusals: 0,
    };

    /// One `;`-prefixed `--trace` line, in the `key=value` shape every other
    /// instrument in this tree prints.
    #[must_use]
    pub fn trace_line(&self) -> String {
        format!(
            "; uf-overbound policy={} engaged={} cegar_skipped={} cegar_decided={} \
             cegar_unknown={} terminal_unknown={} fell_through={} pathological_refusals={}",
            uf_arith_overbound_policy().name(),
            self.engaged,
            self.cegar_skipped,
            self.cegar_decided,
            self.cegar_unknown,
            self.terminal_unknown,
            self.fell_through,
            self.pathological_refusals
        )
    }
}

/// Enables over-bound UF+arithmetic counter collection on this thread for the
/// lifetime of the guard, resetting the counters on construction and restoring
/// the previous setting on drop. Same opt-in, off-by-default convention as
/// [`crate::FrontDoorStatsGuard`] and [`crate::BvLayerStatsGuard`]: with no
/// guard live, the recording path reads one thread-local `Cell<bool>` and
/// returns.
pub struct UfArithOverboundStatsGuard(bool);

impl UfArithOverboundStatsGuard {
    /// Enables collection for the lifetime of the returned guard.
    #[must_use]
    pub fn enable() -> Self {
        let previous = COLLECT_UF_ARITH_OVERBOUND_STATS.with(|c| c.replace(true));
        UF_ARITH_OVERBOUND_STATS.with(|c| c.set(UfArithOverboundStats::ZERO));
        UfArithOverboundStatsGuard(previous)
    }
}

impl Drop for UfArithOverboundStatsGuard {
    /// Restores the previous setting and publishes the finished counters.
    ///
    /// The only COMPLETE publish point this instrument has: like
    /// [`crate::LiaCounters`], its fields accumulate across the whole solve
    /// rather than being lifted at a stage boundary, so the guard's drop is the
    /// only moment at which they stop moving.
    fn drop(&mut self) {
        COLLECT_UF_ARITH_OVERBOUND_STATS.with(|c| c.set(self.0));
        crate::live_instruments::publish_live(
            crate::live_instruments::instrument::UF_OVERBOUND,
            UF_ARITH_OVERBOUND_STATS.with(std::cell::Cell::get),
            crate::live_instruments::Sampled::Complete,
        );
    }
}

/// The counters accumulated on this thread since the active
/// [`UfArithOverboundStatsGuard`] (or the most recently dropped one) was
/// created. All-zero means either "collection was never enabled" or "the eager
/// Ackermann bound never fired on this thread" — the caller knows which, because
/// it decides whether to construct the guard.
#[must_use]
pub fn last_uf_arith_overbound_stats() -> UfArithOverboundStats {
    UF_ARITH_OVERBOUND_STATS.with(std::cell::Cell::get)
}

/// Applies `f` to this thread's counters when collection is enabled; otherwise
/// reads one `Cell<bool>` and returns.
fn note_uf_arith_overbound(f: impl FnOnce(&mut UfArithOverboundStats)) {
    if !COLLECT_UF_ARITH_OVERBOUND_STATS.with(std::cell::Cell::get) {
        return;
    }
    let stats = UF_ARITH_OVERBOUND_STATS.with(|c| {
        let mut stats = c.get();
        f(&mut stats);
        c.set(stats);
        stats
    });
    // Mirrored on EVERY recording rather than through a handle on a cadence,
    // because this decision point is reached a handful of times per query and
    // never inside a loop: there is no cadence to amortize, and republishing a
    // 28-byte `Copy` snapshot is cheaper than the `Arc` and `Mutex` a handle
    // would need. Reached only when collection is already on, so a default run
    // never gets here.
    crate::live_instruments::publish_live(
        crate::live_instruments::instrument::UF_OVERBOUND,
        stats,
        // Partial: the query has not returned, so the ladder below this
        // decision point may still run and change every field but `engaged`.
        crate::live_instruments::Sampled::InFlight,
    );
}

/// What the over-bound UF+arithmetic decision point concluded for one query.
enum OverboundOutcome {
    /// The eager Ackermann bound did not fire (or this query is not
    /// UF+arithmetic): in-bound dispatch, unchanged.
    NotEngaged,
    /// This is the dispatcher's answer.
    Answer(CheckResult),
    /// The ladder below this decision point should run.
    FallThrough,
}

/// The lazy CEGAR's probe configuration: the *remaining* budget at `deadline`,
/// less the ladder's reserve of `1/``UF_ARITH_LADDER_RESERVE_SHARE` of it.
/// Falls back to `config.timeout` when the caller set no deadline; an unbounded
/// configuration stays unbounded.
fn cegar_probe_budget(config: &SolverConfig, deadline: Option<Instant>) -> SolverConfig {
    let remaining = deadline
        .map(|d| d.saturating_duration_since(Instant::now()))
        .or(config.timeout);
    UF_ARITH_CEGAR_SLICE.apply(config, remaining)
}

/// The lazy CEGAR's slice: everything but the ladder's quarter.
const UF_ARITH_CEGAR_SLICE: LadderSlice =
    LadderSlice::all_but_reserve("uf-arith-lazy-overbound", UF_ARITH_LADDER_RESERVE_SHARE);

/// Runs the over-bound UF+arithmetic decision point under the resolved
/// [`UfArithOverboundPolicy`], recording both the route attempt and the
/// clock-free counters.
///
/// `deadline` is the dispatcher's **entry** deadline, so the probe arm's budget
/// and the ladder's remaining budget come out of one clock rather than two.
///
/// # Soundness
///
/// Every arm returns either a verdict the lazy CEGAR produced (its `sat` is
/// replayed against the original assertions inside
/// `check_with_function_consistency`, its `unsat` is a relaxation refutation) or
/// declines. Falling through cannot produce a wrong verdict: the routes below
/// re-derive their own answers, and the eager `check_with_uf_arithmetic` route
/// re-applies `refuse_oversized_ackermann` at its own entry (`combined.rs:86`),
/// so the O(k²) blow-up the bound exists to prevent is still refused.
///
/// # Errors
///
/// Propagates [`SolverError`] from the lazy route's IR builders / dispatcher.
fn dispatch_uf_arith_overbound(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    features: &Features,
    deadline: Option<Instant>,
    rec: &mut Recorder<'_>,
) -> Result<OverboundOutcome, SolverError> {
    if crate::euf::ackermann_probe_enabled() {
        let pairs = crate::euf::ackermann_congruence_pairs(arena, assertions);
        crate::euf::ackermann_probe(
            "auto.rs:4068",
            pairs,
            pairs <= crate::euf::MAX_ACKERMANN_CONGRUENCE_PAIRS,
            &format!(
                "has_function={} has_arith_function={} engaged={}",
                features.has_function,
                has_arithmetic_function(arena),
                features.has_function
                    && has_arithmetic_function(arena)
                    && pairs > crate::euf::MAX_ACKERMANN_CONGRUENCE_PAIRS,
            ),
        );
    }
    if !(features.has_function && has_arithmetic_function(arena)) {
        return Ok(OverboundOutcome::NotEngaged);
    }
    if crate::euf::refuse_oversized_ackermann(arena, assertions, "UF+arithmetic").is_none() {
        // In-bound: unchanged dispatch, and the decision point is not "engaged"
        // so no counter moves.
        return Ok(OverboundOutcome::NotEngaged);
    }
    // The secondary (pathological-input) bounds are TERMINAL under every policy.
    // They are the case the eager bound exists for — a pair count above two
    // million, a DAG above two million nodes, or a term deeper than 65 536 — and
    // the ladder below recurses over the same assertion, so letting these fall
    // through would reintroduce exactly the blow-up the guard prevents. Falling
    // through is for the CEGAR's own inconclusive `Unknown`, not for a refusal
    // taken before it ran.
    if let Some(refusal) =
        crate::euf::refuse_pathological_for_lazy(arena, assertions, "UF+arithmetic")
    {
        note_uf_arith_overbound(|s| {
            s.engaged += 1;
            s.pathological_refusals += 1;
            s.terminal_unknown += 1;
        });
        with_recorder(rec, |t| match &refusal {
            CheckResult::Unknown(reason) => t.record_declined(
                "uf-arith-lazy-overbound",
                DeclineReason::from_unknown(reason),
            ),
            _ => unreachable!("refuse_pathological_for_lazy only ever refuses"),
        });
        return Ok(OverboundOutcome::Answer(refusal));
    }
    let policy = uf_arith_overbound_policy();
    if policy == UfArithOverboundPolicy::SkipCegar {
        note_uf_arith_overbound(|s| {
            s.engaged += 1;
            s.cegar_skipped += 1;
            s.fell_through += 1;
        });
        with_recorder(rec, |t| {
            t.record_declined("uf-arith-lazy-overbound", DeclineReason::NotApplicable);
        });
        return Ok(OverboundOutcome::FallThrough);
    }

    // `CegarTerminal` keeps the caller's arena (byte-identical to the behaviour
    // that arm names). `CegarProbe` runs on a CLONE, for the same reason
    // `dispatch_uf_arith_online` does: the CEGAR appends abstraction symbols and
    // congruence lemmas, and leaving them in the caller's arena would enlarge
    // every route the fall-through then runs. A `sat` model is keyed by
    // `SymbolId`, which the clone preserves, so returning it is sound.
    let terminal = policy == UfArithOverboundPolicy::CegarTerminal;
    let cegar_config = if terminal {
        config.clone()
    } else {
        cegar_probe_budget(config, deadline)
    };
    let mut scratch;
    let cegar_arena: &mut TermArena = if terminal {
        arena
    } else {
        scratch = arena.clone();
        &mut scratch
    };
    let Some(result) = crate::euf::try_lazy_arith_for_overbound(
        cegar_arena,
        assertions,
        &cegar_config,
        "UF+arithmetic",
    )?
    else {
        return Ok(OverboundOutcome::NotEngaged);
    };
    note_uf_arith_overbound(|s| s.engaged += 1);
    with_recorder(rec, |t| match &result {
        CheckResult::Sat(_) => t.record_decided("uf-arith-lazy-overbound", Verdict::Sat),
        CheckResult::Unsat => {
            t.record_decided("uf-arith-lazy-overbound", Verdict::Unsat);
        }
        CheckResult::Unknown(reason) => t.record_declined(
            "uf-arith-lazy-overbound",
            DeclineReason::from_unknown(reason),
        ),
    });
    if !matches!(result, CheckResult::Unknown(_)) {
        note_uf_arith_overbound(|s| s.cegar_decided += 1);
        return Ok(OverboundOutcome::Answer(result));
    }
    note_uf_arith_overbound(|s| s.cegar_unknown += 1);
    // An array query already fell through before this change; keep that, and add
    // the probe arm's fall-through for everything else.
    if features.has_array || !terminal {
        note_uf_arith_overbound(|s| s.fell_through += 1);
        return Ok(OverboundOutcome::FallThrough);
    }
    note_uf_arith_overbound(|s| s.terminal_unknown += 1);
    Ok(OverboundOutcome::Answer(result))
}

/// The uninterpreted-function fast paths (online CDCL(T) EUF → offline EUF
/// enumeration → EUF + linear-arithmetic combination), split from
/// [`check_auto_dispatch`] for length. Returns `Some(verdict)` when one decides
/// the query (or the real-sorted-UF `Unknown` that must short-circuit), else
/// `Ok(None)` so the dispatcher falls through to the array / bit-blast tail.
/// Verdict logic is verbatim the inlined original; `rec` only annotates the
/// existing sites.
// 107/100 lines: a cohesive verbatim-inlined UF fast-path dispatcher; splitting
// it would obscure the fall-through verdict logic. (solver lane: refactor if desired.)
#[allow(clippy::too_many_lines)]
fn dispatch_uf_fast_paths(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    features: &Features,
    rec: &mut Recorder<'_>,
) -> Result<Option<CheckResult>, SolverError> {
    // ONE deadline for this whole dispatcher, taken at entry. The over-bound
    // UF+arithmetic probe below and the ladder after it both derive their
    // remaining budget from it, so a probe that spends half the budget leaves the
    // ladder the other half instead of restarting the clock (which is what
    // computing this after the probe would do).
    let entry_deadline = config.timeout.and_then(|t| Instant::now().checked_add(t));

    // Deterministic admission bound (graceful `unknown`, never an unbounded
    // hang/OOM) for **UF + arithmetic** instances, applied *before* any of the
    // recursive e-graph / arithmetic passes below. The eager UF+arithmetic route
    // these instances eventually reach expands each function's `k` applications to
    // `k·(k−1)/2` Ackermann congruence constraints, whose O(k²) construction and
    // unbounded downstream LIA/IDL solve neither honor `config.timeout`; and the
    // upstream e-graph passes themselves recurse over the (often deeply-nested)
    // assertion and can stack-overflow before any deadline check fires.
    //
    // When the eager bound `MAX_ACKERMANN_CONGRUENCE_PAIRS` would fire, we DO NOT
    // enter those passes. Instead we first try the **lazy/CEGAR** UF+arithmetic
    // route (`try_lazy_arith_for_overbound`), which abstracts each application and
    // refines congruence on demand under the real `config` deadline — deciding many
    // over-bound instances without the eager blowup — and degrades to a sound
    // `Unknown` only if that route also declines / hits its deadline (pathological
    // huge / deeply-nested inputs are refused fast inside, before any recursive
    // build). Gated on an arithmetic-sorted function being **actually applied in the
    // assertions** (`features.has_function`, not merely *declared*): the lazy route
    // recursively solves its abstraction with `check_auto`, and the abstraction has
    // no `Op::Apply` nodes, so without this `has_function` guard that recursive
    // `check_auto` would re-enter this very block (the function is still declared) and
    // loop on a pure-arithmetic query that the LIA refuters below already decide. So
    // pure-`QF_UF` (no arith function) and post-abstraction pure-arithmetic queries
    // are both byte-identically unaffected. SOUNDNESS: this only ever replaces a
    // would-be hang with a decided verdict or a sound `Unknown`; no verdict changes
    // (a query with no applied arith function has zero congruence pairs, so the eager
    // bound never fired for it anyway).
    //
    // WHAT HAPPENS TO ITS `Unknown` IS NOW A POLICY, NOT A CONSTANT
    // ([`UfArithOverboundPolicy`]). Returning it unconditionally — the historical
    // behaviour, kept as [`UfArithOverboundPolicy::CegarTerminal`] — made every
    // route below this point unreachable on any non-array UF+arithmetic query
    // with more than 64 congruence pairs, `dispatch_uf_arith_online` (our online
    // model-based EUF+LIA combination) included. See that enum's docs for the
    // measurement.
    match dispatch_uf_arith_overbound(arena, assertions, config, features, entry_deadline, rec)? {
        OverboundOutcome::NotEngaged | OverboundOutcome::FallThrough => {}
        OverboundOutcome::Answer(result) => return Ok(Some(result)),
    }

    // Eliminate uninterpreted-sort `ite` *only for the e-graph deciders* (which
    // treat `ite` opaquely): equisatisfiable, so verdicts are unchanged. Confined
    // to **pure-UF** instances (no arithmetic) so the UF+arithmetic dispatch path
    // — which tries the e-graph first before its combination route — never pays
    // the lift's cost (provably zero impact on its wall-clock budget).
    let lifted_euf;
    let euf_assertions: &[TermId] = if features.has_int || features.has_real {
        assertions
    } else {
        lifted_euf = lift_uninterpreted_sort_ite(arena, assertions)?;
        &lifted_euf
    };

    // One shared deadline for this UF ladder: each route below derives its own
    // internal deadline from its config's `timeout`, so passing the entry
    // config to consecutive routes re-spends the same wall-clock budget once
    // per route (measured at 2-3x the intended budget on large predicate
    // skeletons). Re-deriving the remaining timeout before each heavy route
    // keeps the whole ladder inside the caller's budget. It is the dispatcher's
    // ENTRY deadline, so an over-bound probe that already ran comes out of the
    // same budget rather than restarting the clock.
    let ladder_deadline = entry_deadline;

    // Try the **online** CDCL(T) decider on the backtrackable e-graph first: it
    // keeps one incremental congruence graph across the Boolean search and honors
    // the caller's timeout. Both its `sat` (replay-checked) and `unsat`
    // (congruence-conflict-derived) verdicts are sound. On `unknown` fall through
    // to the offline enumeration, then bit-blast.
    let Some(euf_online_config) = config_with_remaining_timeout(config, ladder_deadline) else {
        return Ok(None);
    };
    match crate::euf_egraph::check_qf_uf_online_cdclt(arena, euf_assertions, &euf_online_config) {
        CheckResult::Sat(model) => {
            with_recorder(rec, |t| t.record_decided("euf-online", Verdict::Sat));
            return Ok(Some(CheckResult::Sat(model)));
        }
        CheckResult::Unsat => {
            with_recorder(rec, |t| t.record_decided("euf-online", Verdict::Unsat));
            return Ok(Some(CheckResult::Unsat));
        }
        CheckResult::Unknown(reason) => {
            with_recorder(rec, |t| {
                t.record_declined("euf-online", DeclineReason::from_unknown(&reason));
            });
        }
    }
    // Scalar UFBV: combine the same online e-graph with the warm incremental BV
    // solver through canonical CdclT. The route starts from the abstraction-only
    // function rewrite and case-splits explicit argument/result interface
    // equalities; it never constructs eager Ackermann implications. Decided
    // results are replay-gated inside. Logical/shape incompleteness falls through
    // to offline EUF and eager elimination; a real budget exhaustion is terminal
    // so a later fallback cannot mask its cause.
    if let Some(result) = dispatch_ufbv_online(arena, assertions, config, features, rec)? {
        return Ok(Some(result));
    }
    let Some(euf_offline_config) = config_with_remaining_timeout(config, ladder_deadline) else {
        return Ok(None);
    };
    match crate::euf_egraph::check_qf_uf_with_config(arena, euf_assertions, &euf_offline_config) {
        CheckResult::Sat(model) => {
            with_recorder(rec, |t| t.record_decided("euf-offline", Verdict::Sat));
            return Ok(Some(CheckResult::Sat(model)));
        }
        CheckResult::Unsat => {
            with_recorder(rec, |t| t.record_decided("euf-offline", Verdict::Unsat));
            return Ok(Some(CheckResult::Unsat));
        }
        CheckResult::Unknown(reason) => {
            with_recorder(rec, |t| {
                t.record_declined("euf-offline", DeclineReason::from_unknown(&reason));
            });
        }
    }
    // Ackermann elimination removes every `Apply` node but can leave a genuinely
    // mixed carrier-equality + LIA formula: its congruence implications relate
    // declared-sort argument equalities to integer result equalities. That is
    // still QF_UFLIA and the online combination handles it directly. Requiring
    // an applied arithmetic function here made the reduced query fall through to
    // an impossible carrier bit-blast. SAT remains replay-checked inside the
    // combination.
    if features.has_int
        && features.has_uninterpreted_sort
        && !features.has_function
        && let Some(result) =
            dispatch_uf_arith_online(arena, assertions, config, features, ladder_deadline, rec)?
    {
        return Ok(Some(result));
    }
    // Arithmetic-sorted uninterpreted functions (QF_UFLIA / QF_UFLRA): decide them
    // by EUF + linear-arithmetic combination. Sound either way — its `unsat` is a
    // relaxation refutation, its `sat`/`unknown` fall through.
    //
    // Gated on the arithmetic function being **actually applied** (`features.has_function`),
    // not merely declared: a query (or a lazy-abstraction sub-query) whose assertions
    // contain no `Op::Apply` is pure arithmetic and must fall through to the LIA
    // refuters below — re-entering the eager UF+arithmetic route here on such a query
    // would recurse on the same function-free assertions and loop. A query with no
    // applied function has no congruence pairs, so this narrowing is verdict-preserving.
    if features.has_function && has_arithmetic_function(arena) {
        // FIRST attempt: the **online** EUF + linear-arithmetic combination
        // (warm, equality-sharing `Nelson–Oppen`), in place of eager Ackermann as
        // the normal mixed-theory answer (gap-analysis keystone). Its `sat` is
        // replay-checked inside; its `unsat` is the differentially-validated,
        // verify-guarded online refutation; on `unknown` (any cap / unsupported
        // shape) we FALL THROUGH to the eager `check_with_uf_arithmetic` route
        // below, byte-unchanged. Strictly additive: it only ever turns the eager
        // route's would-be result into the same verdict sooner, or declines.
        if let Some(result) =
            dispatch_uf_arith_online(arena, assertions, config, features, ladder_deadline, rec)?
        {
            return Ok(Some(result));
        }
        // The REMAINING budget, not the original one. Every other rung of this
        // ladder derives its config from `ladder_deadline`
        // (`euf_online_config`, `euf_offline_config`, `dispatch_uf_arith_online`
        // at its two call sites); this one took the caller's `config`
        // unchanged, so a query that had already spent 18 s of a 24 s budget in
        // `uf-arith-lazy-overbound` above handed the eager route a fresh 24 s.
        // With ~6 s of wall clock left and a 24 s deadline in hand, that route
        // cannot stop in time and the harness watchdog kills the worker —
        // measured 2026-09-12 on `QF_UFLRA`'s
        // `cpachecker-induction.minepump_spec1_product56…`, whose trail ended
        // `uf-arith-lazy-overbound declined (budget, 17998 ms)`, `euf-online
        // declined (6 ms)`, and then 6 s of nothing.
        //
        // `None` means the budget is already gone, which is the same answer the
        // `euf-offline` rung gives it: fall through rather than start a route
        // with nothing to spend.
        let Some(eager_config) = config_with_remaining_timeout(config, ladder_deadline) else {
            return Ok(None);
        };
        // **The eager route's refusal names the route BELOW it** (ADR-1966).
        // `check_with_uf_arithmetic` runs `eliminate_functions`, which refuses
        // an array-VALUED uninterpreted function with the sentence
        // "eager Ackermann elimination does not admit array-valued function
        // results; **use canonical AUFBV combination**" — and the canonical
        // AUFBV combination is `dispatch_abv_online` / `dispatch_array_fast_paths`
        // / `check_with_all_theories`, every one of which sits AFTER this rung
        // in `check_auto_dispatch`. A bare `?` here made that sentence the
        // file's verdict (`give-up kind=Error`, an error that is not a verdict)
        // and the routes it points at were never reached.
        //
        // A refused FRAGMENT is this rung's decline. Turn it into the same
        // first-class `unknown` the route already produces for a shape it
        // cannot settle, and let the arms below carry it onward — deliberately
        // NOT a budget kind, so the budget arm (which is terminal on purpose)
        // cannot swallow it and the "genuinely logical eager `Unknown` — fall
        // through" arm is the one that fires.
        let eager = match crate::check_with_uf_arithmetic(arena, assertions, &eager_config) {
            Ok(result) => result,
            Err(SolverError::Unsupported(message)) => CheckResult::Unknown(UnknownReason {
                kind: UnknownKind::Incomplete,
                detail: format!("eager UF+arithmetic route declined: {message}"),
            }),
            Err(other) => return Err(other),
        };
        match eager {
            CheckResult::Sat(model) => {
                with_recorder(rec, |t| t.record_decided("uf-arithmetic", Verdict::Sat));
                return Ok(Some(CheckResult::Sat(model)));
            }
            CheckResult::Unsat => {
                with_recorder(rec, |t| t.record_decided("uf-arithmetic", Verdict::Unsat));
                return Ok(Some(CheckResult::Unsat));
            }
            // A *real*-sorted arithmetic UF cannot be bit-blasted by the eager
            // fallback below (it errors on `Real`), so the combination's `Unknown`
            // is the best available result — return it rather than fall through to a
            // Real-incompatible path. An *integer*-only arithmetic UF can still fall
            // through to the int-blast + Ackermann fallback.
            // NOTE (ADR-1960): this is the same defect shape as the pure-real
            // branch's `Err(Unsupported)` arm — an arithmetic route returning
            // its own refusal as the query's verdict, above a ladder that owns
            // the construct it refused. It is left ALONE because no query could
            // be built that reaches it: `bench-results/array-real-gate-20260913/`
            // `probes/r1`, `r6` and `r7` are three UF + Real + array shapes
            // aimed at exactly this rung, and `uf-arithmetic` or `lia-dpll`
            // DECIDES all three. Relaxing it would be an unmeasured route-order
            // change, and the mutation control for this file records the
            // corresponding guard as SURVIVED rather than pretending otherwise.
            CheckResult::Unknown(reason) if features.has_real => {
                with_recorder(rec, |t| {
                    t.record_declined("uf-arithmetic", DeclineReason::from_unknown(&reason));
                });
                return Ok(Some(CheckResult::Unknown(reason)));
            }
            // A *budget* `Unknown` (wall-clock / resource / memory / node / CNF cap)
            // means the eager EUF + arithmetic route ran out of its configured budget
            // mid-decision. For non-array integer-only UF+arith, the later int-blast +
            // Ackermann fallback is not a different, more-capable procedure here: it is
            // bounded-width-incomplete and only masks the true budget cause. For mixed
            // array+UF queries, however, the downstream lazy ROW/extensionality CEGAR is
            // a genuinely different route, so let those fall through.
            CheckResult::Unknown(reason)
                if is_budget_unknown_kind(reason.kind) && !features.has_array =>
            {
                with_recorder(rec, |t| {
                    t.record_declined("uf-arithmetic", DeclineReason::from_unknown(&reason));
                });
                return Ok(Some(CheckResult::Unknown(reason)));
            }
            // A genuinely *logical* (non-budget) eager `Unknown` (a shape the EUF +
            // arithmetic combination cannot settle) may still decide via the complete
            // int-blast + Ackermann path: fall through to it.
            CheckResult::Unknown(reason) => {
                with_recorder(rec, |t| {
                    t.record_declined("uf-arithmetic", DeclineReason::from_unknown(&reason));
                });
            }
        }
    }
    if let Some(result) =
        dispatch_declared_sort_ufbv_lazy(arena, assertions, config, features, rec)?
    {
        return Ok(Some(result));
    }
    Ok(None)
}

fn dispatch_ufbv_online(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    features: &Features,
    rec: &mut Recorder<'_>,
) -> Result<Option<CheckResult>, SolverError> {
    if !features.has_function
        || (!features.has_bv_or_float && !features.has_array)
        || features.has_int
        || features.has_real
        || features.has_non_bool_bv_array
        || features.has_uninterpreted_sort
        || features.has_datatype
    {
        return Ok(None);
    }
    let route = if features.has_array {
        "aufbv-online-cdclt"
    } else {
        "ufbv-online-cdclt"
    };
    let result = if features.has_array {
        let mut online_arena = arena.clone();
        crate::ufbv_online::check_qf_aufbv_online_cdclt(&mut online_arena, assertions, config)
    } else {
        crate::ufbv_online::check_qf_ufbv_online_cdclt(arena, assertions, config)
    };
    match result {
        Ok(CheckResult::Sat(model)) => {
            with_recorder(rec, |t| {
                t.record_decided(route, Verdict::Sat);
            });
            Ok(Some(CheckResult::Sat(model)))
        }
        Ok(CheckResult::Unsat) => {
            with_recorder(rec, |t| {
                t.record_decided(route, Verdict::Unsat);
            });
            Ok(Some(CheckResult::Unsat))
        }
        Ok(CheckResult::Unknown(reason)) => {
            with_recorder(rec, |t| {
                t.record_declined(route, DeclineReason::from_unknown(&reason));
            });
            if is_budget_unknown_kind(reason.kind) && !features.has_array {
                Ok(Some(CheckResult::Unknown(reason)))
            } else {
                Ok(None)
            }
        }
        Err(SolverError::Unsupported(message)) => {
            with_recorder(rec, |t| {
                t.record_declined(route, unsupported_decline(&message));
            });
            Ok(None)
        }
        Err(error) => Err(error),
    }
}

fn dispatch_declared_sort_ufbv_lazy(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    features: &Features,
    rec: &mut Recorder<'_>,
) -> Result<Option<CheckResult>, SolverError> {
    if !features.has_function
        || !features.has_uninterpreted_sort
        || features.has_int
        || features.has_real
        || features.has_array
        || features.has_datatype
    {
        return Ok(None);
    }

    let mut backend = SatBvBackend::new();
    // This dispatcher is the TERMINAL rung of `dispatch_uf_fast_paths` for a
    // declared-sort, function-carrying, arithmetic-free query: `euf-online`,
    // `dispatch_ufbv_online` and `euf-offline` have all declined above it, and
    // nothing runs after it. So the congruence-pair bound whose whole purpose is
    // to stop this route stealing an enclosing search's budget has no enclosing
    // search to protect here, and the wall-clock budget it refuses to spend is
    // discarded rather than handed on (measured: 214 ms of 24 s on the QF_UF
    // parity losses). Pass the terminal-rung bound; the loop's own shared
    // deadline is what bounds its time.
    match crate::euf::check_qf_ufbv_lazy_with_pair_bound(
        &mut backend,
        arena,
        assertions,
        config,
        crate::euf::DECLARED_SORT_CEGAR_PAIRS_TERMINAL_RUNG,
    ) {
        Ok(result) => {
            with_recorder(rec, |t| match &result {
                CheckResult::Sat(_) => t.record_decided("ufbv-declared-sort-lazy", Verdict::Sat),
                CheckResult::Unsat => {
                    t.record_decided("ufbv-declared-sort-lazy", Verdict::Unsat);
                }
                CheckResult::Unknown(reason) => t.record_declined(
                    "ufbv-declared-sort-lazy",
                    DeclineReason::from_unknown(reason),
                ),
            });
            Ok(Some(result))
        }
        Err(SolverError::Unsupported(message)) => {
            with_recorder(rec, |t| {
                t.record_declined("ufbv-declared-sort-lazy", unsupported_decline(&message));
            });
            Ok(Some(CheckResult::Unknown(UnknownReason {
                kind: UnknownKind::Incomplete,
                detail: format!(
                    "declared-sort QF_UFBV lazy route is outside the current abstraction: {message}"
                ),
            })))
        }
        Err(error) => Err(error),
    }
}

/// The configuration for the **UF+arithmetic online** probe: a copy of `config`
/// with any wall-clock `timeout` halved, so the probe consumes at most half the
/// configured budget before the eager fallback (which computes its own fresh
/// deadline at entry) runs with the full budget. `timeout == None` is left
/// unbounded — there is no wall-clock budget to split, and both routes then
/// decline only on their deterministic size guards, so the online combination
/// keeps its full power.
fn uf_arith_online_probe_budget(config: &SolverConfig) -> SolverConfig {
    UF_ARITH_ONLINE_PROBE_SLICE.apply(config, config.timeout)
}

/// Divisor of the caller's budget the `QF_UFLIA` / `QF_UFLRA` online probe in
/// [`dispatch_uf_arith_online`] may spend. A HALF, not a reserve, and
/// deliberately left as one: the eager fallback below it computes a fresh
/// deadline at entry, so this is a split across two clocks rather than a share
/// of one. The `QF_UFLIA` measurement behind [`UF_ARITH_LADDER_RESERVE_SHARE`]
/// says a half-budget split is the wrong shape when the two routes share ONE
/// clock; whether it is wrong here is unmeasured.
///
/// **This constant and [`UF_FMF_PROBE_SHARE`] were one constant until
/// 2026-09-10, named `UFBV_ONLINE_PROBE_SHARE`, and that name described a route
/// that never used it.** `dispatch_ufbv_online` passes `config` through
/// unsliced; the helper's two callers were this route and the pure-UF
/// finite-model probe in the quantified ladder, which borrowed it in `c36e3ee33`
/// (2026-07-31), six weeks before the naming commit `aaa5c2862` (2026-09-08).
/// They are split because they are not the same policy question: retuning the
/// quantified ladder's probe for a UF reason silently changed the probe budget
/// of the route `UF_ARITH_LADDER_RESERVE_SHARE`'s dated +9-file measurement
/// rests on. Both keep the value they shared, so this split moves no verdict.
///
/// The split is recorded in
/// `docs/research/03-measurements/where-the-uf-clock-goes-2026-09-10.md`. That
/// measurement is on the pure-UF quantified ladder and says **nothing** about
/// this route, so **this** constant stays undated in the registry: inheriting
/// the sibling's date is the error the split exists to prevent.
const UF_ARITH_ONLINE_PROBE_SHARE: u32 = 2;

/// The UF+arithmetic online probe's slice: half the caller's clock.
const UF_ARITH_ONLINE_PROBE_SLICE: LadderSlice =
    LadderSlice::fraction("uf-arith-online-probe", UF_ARITH_ONLINE_PROBE_SHARE);

/// The configuration for the quantified ladder's **pure-UF finite-model probe**:
/// a copy of `config` with any wall-clock `timeout` halved. See
/// [`UF_FMF_PROBE_SHARE`] for why the half is not the thing that bounds this
/// rung.
fn uf_fmf_probe_budget(config: &SolverConfig) -> SolverConfig {
    UF_FMF_PROBE_SLICE.apply(config, config.timeout)
}

/// Divisor of the remaining budget the pure-UF finite-model **probe** rung of
/// [`finish_quantified_solve`] may spend before the refutation family runs.
///
/// Retuning this was measured on 2026-09-10 and is **not** warranted
/// (`docs/research/03-measurements/where-the-uf-clock-goes-2026-09-10.md`):
///
/// - It is not what bounds the rung. The half grants ~12 000 ms of a 24 000 ms
///   budget, and on 13 of the 32 `UF` parity-loss files the probe **spends
///   more** — up to 19 478 ms, 162% of its grant — because a round inside
///   `find_uf_finite_model` runs past the shared deadline.
/// - Turning the probe down does not turn finite model finding off, it defers
///   it: [`crate::route_trace::quant_rung::UF_FMF_FULL`] is the same producer at
///   a terminal placement, and it picks up most of what the probe stops finding.
///   Measured on the 24 files only we solve: at 1/16 all 24 still decide but
///   PAR-2 goes 19.8 s → 36.1 s, and with the probe effectively off one file is
///   lost outright and PAR-2 goes to 241.6 s.
/// - The gain side is empty at its own ceiling: with the probe effectively off —
///   which is strictly more clock than any larger divisor can hand the refuters
///   — the 32 declared-`unsat` losses decide the same set.
const UF_FMF_PROBE_SHARE: u32 = 2;

/// The pure-UF finite-model probe's slice: half of what is left.
const UF_FMF_PROBE_SLICE: LadderSlice = LadderSlice::fraction("uf-fmf-probe", UF_FMF_PROBE_SHARE);

/// The first-refusal MBQI rung of the quantified effort ladder: 1/8 of the
/// remaining wall budget. Returns `None` for unbounded configurations — with no
/// clock to share there is no starvation to prevent, and the established
/// engine order (e-graph loop first) keeps byte-identical behavior.
fn mbqi_first_refusal_budget(config: &SolverConfig) -> Option<SolverConfig> {
    let timeout = config.timeout?;
    Some(MBQI_FIRST_REFUSAL_SLICE.apply(config, Some(timeout)))
}

/// Divisor of the remaining budget the first-refusal MBQI rung may spend.
const MBQI_FIRST_REFUSAL_SHARE: u32 = 8;

/// The first-refusal MBQI rung's slice: an eighth of what is left.
const MBQI_FIRST_REFUSAL_SLICE: LadderSlice =
    LadderSlice::fraction("mbqi-quick", MBQI_FIRST_REFUSAL_SHARE);

/// Divisor of the remaining budget the incremental e-graph quantifier retry may
/// spend, so the callers' later SAT-only stages are not starved.
const QINST_EGRAPH_RETRY_SHARE: u32 = 2;

/// The incremental e-graph quantifier retry's slice: half of what is left.
///
/// Prefer [`qinst_egraph_retry_slice`] on the dispatch path; this is the
/// shipped default the lever degrades to.
const QINST_EGRAPH_RETRY_SLICE: LadderSlice =
    LadderSlice::fraction("qinst-egraph-retry", QINST_EGRAPH_RETRY_SHARE);

thread_local! {
    /// Test-scoped override of the Skolemized e-graph retry's share; see
    /// [`QinstEgraphRetryShareGuard`].
    static QINST_EGRAPH_RETRY_SHARE_OVERRIDE: std::cell::Cell<Option<u32>> =
        const { std::cell::Cell::new(None) };
}

/// Sets the Skolemized e-graph retry's share for the current thread, restoring
/// the previous setting on drop.
///
/// Exists so a test can drive both arms without setting a process-wide
/// environment variable — a test that passes only under an ambient env var is a
/// gate on one shell.
pub struct QinstEgraphRetryShareGuard(Option<u32>);

impl QinstEgraphRetryShareGuard {
    /// Overrides the process share on this thread.
    #[must_use]
    pub fn set(share: u32) -> Self {
        QinstEgraphRetryShareGuard(
            QINST_EGRAPH_RETRY_SHARE_OVERRIDE.with(|c| c.replace(Some(share))),
        )
    }
}

impl Drop for QinstEgraphRetryShareGuard {
    fn drop(&mut self) {
        QINST_EGRAPH_RETRY_SHARE_OVERRIDE.with(|c| c.set(self.0));
    }
}

/// Parses `AXEYUM_QINST_EGRAPH_RETRY_SHARE`.
///
/// `off`, `0`, an empty value, a non-integer and an absent variable all resolve
/// to [`QINST_EGRAPH_RETRY_SHARE`], so a typo degrades to the shipped behaviour
/// rather than to an arm nobody chose — the same vocabulary as
/// `AXEYUM_QUANT_EGRAPH_RESERVE`. `whole` and `1` both select the whole
/// remaining budget, which is the one-way CEILING arm: no budget policy on this
/// rung can grant the loop more than the root deadline it already sits inside.
fn parse_qinst_egraph_retry_share(value: Option<&str>) -> u32 {
    match value {
        None | Some("" | "off") => QINST_EGRAPH_RETRY_SHARE,
        Some("whole") => 1,
        Some(text) => match text.parse::<u32>() {
            Ok(0) | Err(_) => QINST_EGRAPH_RETRY_SHARE,
            Ok(share) => share,
        },
    }
}

/// The Skolemized e-graph retry's share in force on this thread: a live
/// [`QinstEgraphRetryShareGuard`]'s choice, else the process share resolved once
/// from `AXEYUM_QINST_EGRAPH_RETRY_SHARE`.
fn qinst_egraph_retry_share() -> u32 {
    static RESOLVED: std::sync::OnceLock<u32> = std::sync::OnceLock::new();
    if let Some(share) = QINST_EGRAPH_RETRY_SHARE_OVERRIDE.with(std::cell::Cell::get) {
        return share;
    }
    *RESOLVED.get_or_init(|| {
        parse_qinst_egraph_retry_share(
            std::env::var("AXEYUM_QINST_EGRAPH_RETRY_SHARE")
                .ok()
                .as_deref(),
        )
    })
}

/// The slice [`skolemized_egraph_retry`] applies: [`QINST_EGRAPH_RETRY_SLICE`]
/// under the shipped default, a different fraction under the lever.
fn qinst_egraph_retry_slice() -> LadderSlice {
    let share = qinst_egraph_retry_share();
    if share == QINST_EGRAPH_RETRY_SHARE {
        QINST_EGRAPH_RETRY_SLICE
    } else {
        LadderSlice::fraction("qinst-egraph-retry", share)
    }
}

thread_local! {
    /// The budget the most recent [`skolemized_egraph_retry`] on this thread
    /// actually handed the loop; see [`last_qinst_egraph_retry_budget`].
    static LAST_QINST_EGRAPH_RETRY_BUDGET: std::cell::Cell<Option<Duration>> =
        const { std::cell::Cell::new(None) };
}

/// The budget the most recent Skolemized e-graph retry on this thread handed
/// the instantiation loop, or `None` if the rung has not run on this thread.
///
/// Diagnostic only: nothing branches on it and no verdict depends on it. It
/// exists because a test of `qinst_egraph_retry_slice` alone cannot fail when
/// the DISPATCH SITE stops consulting it — reverting
/// `skolemized_egraph_retry` to apply the bare `QINST_EGRAPH_RETRY_SLICE`
/// constant leaves every arithmetic test green while making the lever inert,
/// which is exactly the shape of "a test that does not consume the declaration
/// it names". Reading the applied budget back closes that.
#[must_use]
pub fn last_qinst_egraph_retry_budget() -> Option<Duration> {
    LAST_QINST_EGRAPH_RETRY_BUDGET.with(std::cell::Cell::get)
}

/// Clears [`last_qinst_egraph_retry_budget`] on this thread, so a test can tell
/// "the rung did not run" from "the rung ran in an earlier test on this
/// thread". Diagnostic only.
pub fn reset_last_qinst_egraph_retry_budget() {
    LAST_QINST_EGRAPH_RETRY_BUDGET.with(|c| c.set(None));
}

/// How much of the quantified ladder's remaining wall clock the e-graph
/// instantiation rung (`q:egraph`) may spend before the rungs below it run.
///
/// # Why this exists
///
/// `finish_quantified_solve`'s own comment already records the measured
/// behaviour of this rung: *"the e-graph instantiation loop reliably consumes
/// every second it is given"*. The fix applied there was a bounded
/// first-refusal MBQI rung ABOVE it (`MBQI_FIRST_REFUSAL_SLICE`); the rungs
/// BELOW it -- full MBQI, the full pure-UF finite-model finder -- were left
/// with whatever the loop returns, which on a clock-bound file is nothing. A
/// file in that state ends the ladder at `quantified_timeout("e-matching")`,
/// and that give-up string is the largest classified family in the `UFNIA`
/// census (ADR-1970).
///
/// This is the same shape as `ABV_ONLINE_LADDER_RESERVE_SHARE` and
/// `UF_ARITH_LADDER_RESERVE_SHARE`, and it is selected the same way: by an
/// env var, so both arms come out of ONE binary and an A/B cannot accidentally
/// compare two builds.
///
/// **The default is [`WholeBudget`](QuantEgraphReservePolicy::WholeBudget) --
/// byte-identical to the behaviour before this type existed.** It ships off
/// because a reserve is worth nothing unless a rung below the e-graph would
/// decide the file, and that is a measurement, not a guess. `share = 1` hands
/// the loop `MIN_LADDER_SLICE` and the ladder essentially everything, which
/// is the one-way CEILING arm: strictly more clock to the lower rungs than any
/// real reserve can give, so a file it does not decide is out of reach of every
/// reserve.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QuantEgraphReservePolicy {
    /// The historical behaviour: `q:egraph` receives the whole remaining
    /// budget. Kept as a named arm so the change can be measured against it
    /// rather than only remembered.
    WholeBudget,
    /// `q:egraph` receives the remaining budget less `1/share` of it, and the
    /// rungs below run on that reserve, out of the same clock.
    LadderReserve {
        /// Divisor of the remaining budget held back for the rungs below.
        share: u32,
    },
}

thread_local! {
    /// Test-scoped override of [`QuantEgraphReservePolicy`]; see
    /// [`QuantEgraphReservePolicyGuard`].
    static QUANT_EGRAPH_RESERVE_OVERRIDE: std::cell::Cell<Option<QuantEgraphReservePolicy>> =
        const { std::cell::Cell::new(None) };
}

/// Sets the [`QuantEgraphReservePolicy`] for the current thread, restoring the
/// previous setting on drop.
///
/// Exists so a test can drive both arms without setting a process-wide
/// environment variable -- a test that passes only under an ambient env var is
/// a gate on one shell.
pub struct QuantEgraphReservePolicyGuard(Option<QuantEgraphReservePolicy>);

impl QuantEgraphReservePolicyGuard {
    /// Overrides the process policy on this thread.
    #[must_use]
    pub fn set(policy: QuantEgraphReservePolicy) -> Self {
        QuantEgraphReservePolicyGuard(
            QUANT_EGRAPH_RESERVE_OVERRIDE.with(|c| c.replace(Some(policy))),
        )
    }
}

impl Drop for QuantEgraphReservePolicyGuard {
    fn drop(&mut self) {
        QUANT_EGRAPH_RESERVE_OVERRIDE.with(|c| c.set(self.0));
    }
}

/// Divisor of the quantified ladder's remaining budget that would be held back
/// for the rungs below `q:egraph` **if the reserve were turned on**.
///
/// MEASURED AND NOT WARRANTED (ADR-1970). `4` is the value
/// [`ABV_ONLINE_LADDER_RESERVE_SHARE`] and [`UF_ARITH_LADDER_RESERVE_SHARE`]
/// settled on for the same shape, and it is what `AXEYUM_QUANT_EGRAPH_RESERVE=on`
/// selects. It ships unused: the CEILING arm (`= 1`, the rung gets
/// [`MIN_LADDER_SLICE`] and the ladder below essentially the whole clock,
/// strictly more than any real reserve can give) is worth **+4 / −2 over 400
/// files** across `UFNIA` and `UFLIA`, with `UFLIA` net zero and a quantified
/// `AUFLIA` control flat at 0/0 — inside the 3-file ambient band the same run
/// measures on itself. No smaller reserve can beat its own ceiling, so this
/// constant exists to make the arm runnable, not to be turned on.
const QUANT_EGRAPH_LADDER_RESERVE_SHARE: u32 = 4;

/// Parses `AXEYUM_QUANT_EGRAPH_RESERVE`.
///
/// `off`, `0`, an empty value, a non-integer and an absent variable all resolve
/// to [`QuantEgraphReservePolicy::WholeBudget`], so a typo degrades to the
/// shipped behaviour rather than to an arm nobody chose. `on` selects
/// [`QUANT_EGRAPH_LADDER_RESERVE_SHARE`], matching `AXEYUM_ABV_ONLINE_RESERVE`'s
/// `off`/`on` vocabulary; any integer `n >= 1` reserves `1/n` instead, which is
/// how the `share = 1` ceiling arm is reached.
fn parse_quant_egraph_reserve(value: Option<&str>) -> QuantEgraphReservePolicy {
    match value {
        None | Some("" | "off") => QuantEgraphReservePolicy::WholeBudget,
        Some("on") => QuantEgraphReservePolicy::LadderReserve {
            share: QUANT_EGRAPH_LADDER_RESERVE_SHARE,
        },
        Some(text) => match text.parse::<u32>() {
            Ok(0) | Err(_) => QuantEgraphReservePolicy::WholeBudget,
            Ok(share) => QuantEgraphReservePolicy::LadderReserve { share },
        },
    }
}

/// The [`QuantEgraphReservePolicy`] in force on this thread: a live
/// [`QuantEgraphReservePolicyGuard`]'s choice, else the process policy resolved
/// once from `AXEYUM_QUANT_EGRAPH_RESERVE`.
fn quant_egraph_reserve_policy() -> QuantEgraphReservePolicy {
    static RESOLVED: std::sync::OnceLock<QuantEgraphReservePolicy> = std::sync::OnceLock::new();
    if let Some(policy) = QUANT_EGRAPH_RESERVE_OVERRIDE.with(std::cell::Cell::get) {
        return policy;
    }
    *RESOLVED.get_or_init(|| {
        parse_quant_egraph_reserve(std::env::var("AXEYUM_QUANT_EGRAPH_RESERVE").ok().as_deref())
    })
}

/// The budget handed to `q:egraph`: under the default policy the caller's whole
/// remaining budget, unchanged; under a reserve policy, that budget less the
/// ladder's share of it.
///
/// `config` is ALREADY the remaining-budget config computed at the rung's entry
/// deadline, so the slice and the reserve come out of one clock rather than
/// two -- the property that makes a route which spends its share unable to also
/// spend the ladder's.
fn quant_egraph_budget(config: &SolverConfig) -> SolverConfig {
    match quant_egraph_reserve_policy() {
        QuantEgraphReservePolicy::WholeBudget => config.clone(),
        QuantEgraphReservePolicy::LadderReserve { share } => {
            LadderSlice::all_but_reserve("q:egraph", share).apply(config, config.timeout)
        }
    }
}

/// Whether valid-universal elimination receives the quantified ladder's whole
/// remaining budget, or keeps a reserve for the rungs below it.
///
/// The same shape as [`QuantEgraphReservePolicy`], for the same reason and with
/// the same discipline. The rung is measured (ADR-1975) to hold the ENTIRE 24 s
/// clock and then decline on **69 of `UFDTNIRA`'s 200** pinned files — the
/// single largest blocker family on any datatype division — so it is the
/// textbook case for a reserve. A reserve is nonetheless worth nothing unless a
/// rung below would decide the file, and that is a measurement, not a guess:
/// `share = 1` hands the pass `MIN_LADDER_SLICE` and the ladder essentially
/// everything, which is the one-way CEILING arm. A file the ceiling arm does not
/// decide is out of reach of every smaller reserve.
///
/// Bounding the pass is sound at any budget because the pass is **strictly
/// additive**: `crate::quant_valid_universal::eliminate_valid_universals`
/// leaves untouched every universal it did not prove valid, and its own
/// per-assertion loop already stops on a spent deadline and copies the
/// remaining assertions through unchanged. A smaller budget therefore
/// eliminates FEWER universals; it can never eliminate one that is not valid,
/// so no budget setting can change a verdict from `unsat` to `sat` or back.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QuantValidUniversalReservePolicy {
    /// The HISTORICAL behaviour, and no longer the default: the pass receives
    /// the whole remaining budget. Kept as a named arm, and reachable by
    /// `AXEYUM_QUANT_VALID_UNIVERSAL_RESERVE=off`, so the shipped reserve can
    /// still be measured against the code it replaced rather than only
    /// remembered.
    WholeBudget,
    /// The pass receives the remaining budget less `1/share` of it, and the
    /// rungs below run on that reserve, out of the same clock. **This is the
    /// shipped default at `share = QUANT_VALID_UNIVERSAL_LADDER_RESERVE_SHARE`**
    /// (ADR-1975).
    LadderReserve {
        /// Divisor of the remaining budget held back for the rungs below.
        share: u32,
    },
}

thread_local! {
    /// Test-scoped override of [`QuantValidUniversalReservePolicy`]; see
    /// [`QuantValidUniversalReservePolicyGuard`].
    static QUANT_VALID_UNIVERSAL_RESERVE_OVERRIDE:
        std::cell::Cell<Option<QuantValidUniversalReservePolicy>> =
        const { std::cell::Cell::new(None) };
}

/// Sets the [`QuantValidUniversalReservePolicy`] for the current thread,
/// restoring the previous setting on drop.
///
/// Exists so a test can drive both arms without setting a process-wide
/// environment variable — a test that passes only under an ambient env var is a
/// gate on one shell.
pub struct QuantValidUniversalReservePolicyGuard(Option<QuantValidUniversalReservePolicy>);

impl QuantValidUniversalReservePolicyGuard {
    /// Overrides the process policy on this thread.
    #[must_use]
    pub fn set(policy: QuantValidUniversalReservePolicy) -> Self {
        QuantValidUniversalReservePolicyGuard(
            QUANT_VALID_UNIVERSAL_RESERVE_OVERRIDE.with(|c| c.replace(Some(policy))),
        )
    }
}

impl Drop for QuantValidUniversalReservePolicyGuard {
    fn drop(&mut self) {
        QUANT_VALID_UNIVERSAL_RESERVE_OVERRIDE.with(|c| c.set(self.0));
    }
}

/// Divisor of the quantified ladder's remaining budget held back for the rungs
/// below valid-universal elimination. **SHIPPED, not inert.**
///
/// `4` is the value [`UF_ARITH_LADDER_RESERVE_SHARE`] and
/// [`ABV_ONLINE_LADDER_RESERVE_SHARE`] settled on for the same shape, and here
/// it is MEASURED rather than inherited (ADR-1975). It ships ON because the
/// one-way CEILING arm (`share = 1`, the pass gets [`MIN_LADDER_SLICE`]) and
/// this value gain the **identical 19 files** on `UFDTNIRA` — so the gain is
/// not an artefact of an extreme setting — while the `UF` control separates
/// them: the ceiling arm loses **2** files there, reproducibly at three runs
/// per arm, and `share = 4` loses **0**. The ceiling was the right sizing
/// instrument and the wrong thing to ship.
const QUANT_VALID_UNIVERSAL_LADDER_RESERVE_SHARE: u32 = 4;

/// Parses `AXEYUM_QUANT_VALID_UNIVERSAL_RESERVE`.
///
/// An absent variable, an empty value, `on` and an unparseable value all
/// resolve to the SHIPPED default — [`QuantValidUniversalReservePolicy::LadderReserve`]
/// at [`QUANT_VALID_UNIVERSAL_LADDER_RESERVE_SHARE`] — so a typo degrades to
/// the shipped behaviour rather than to an arm nobody chose. `off` and `0`
/// select the historical [`QuantValidUniversalReservePolicy::WholeBudget`],
/// which is what an A/B against the pre-ADR-1975 code runs; any integer
/// `n >= 1` reserves `1/n` instead, which is how the `share = 1` ceiling arm is
/// reached.
///
/// Note the direction. While the lever shipped OFF, an unrecognised value
/// resolved to `WholeBudget`; it now resolves to the reserve. The rule is
/// **"unknown input means what we ship"**, not "unknown input means no
/// reserve", and the two stopped coinciding the moment the measurement came in.
fn parse_quant_valid_universal_reserve(value: Option<&str>) -> QuantValidUniversalReservePolicy {
    let shipped = QuantValidUniversalReservePolicy::LadderReserve {
        share: QUANT_VALID_UNIVERSAL_LADDER_RESERVE_SHARE,
    };
    match value {
        None | Some("" | "on") => shipped,
        Some("off") => QuantValidUniversalReservePolicy::WholeBudget,
        Some(text) => match text.parse::<u32>() {
            Ok(0) => QuantValidUniversalReservePolicy::WholeBudget,
            Err(_) => shipped,
            Ok(share) => QuantValidUniversalReservePolicy::LadderReserve { share },
        },
    }
}

/// The [`QuantValidUniversalReservePolicy`] in force on this thread: a live
/// [`QuantValidUniversalReservePolicyGuard`]'s choice, else the process policy
/// resolved once from `AXEYUM_QUANT_VALID_UNIVERSAL_RESERVE`.
fn quant_valid_universal_reserve_policy() -> QuantValidUniversalReservePolicy {
    static RESOLVED: std::sync::OnceLock<QuantValidUniversalReservePolicy> =
        std::sync::OnceLock::new();
    if let Some(policy) = QUANT_VALID_UNIVERSAL_RESERVE_OVERRIDE.with(std::cell::Cell::get) {
        return policy;
    }
    *RESOLVED.get_or_init(|| {
        parse_quant_valid_universal_reserve(
            std::env::var("AXEYUM_QUANT_VALID_UNIVERSAL_RESERVE")
                .ok()
                .as_deref(),
        )
    })
}

/// The budget handed to valid-universal elimination: under the shipped policy
/// the caller's remaining budget less the ladder's quarter of it; under
/// `AXEYUM_QUANT_VALID_UNIVERSAL_RESERVE=off`, the whole of it, unchanged,
/// which is the pre-ADR-1975 code.
///
/// `config` is ALREADY the remaining-budget config computed at the rung's entry
/// deadline, so the slice and the reserve come out of one clock rather than
/// two -- the property that makes a route which spends its share unable to also
/// spend the ladder's.
fn quant_valid_universal_budget(config: &SolverConfig) -> SolverConfig {
    match quant_valid_universal_reserve_policy() {
        QuantValidUniversalReservePolicy::WholeBudget => config.clone(),
        QuantValidUniversalReservePolicy::LadderReserve { share } => {
            LadderSlice::all_but_reserve(route_trace::quant_rung::VALID_UNIVERSAL_QF, share)
                .apply(config, config.timeout)
        }
    }
}

/// Runs the bounded first-refusal MBQI rung. `Ok(Some(_))` carries only a
/// fully anchored verdict (a replay-checked `sat` or the refuter's `unsat`);
/// every other outcome — including an unsupported shape — declines with
/// `Ok(None)` so the established rungs below run unchanged.
/// Reports whether the first-refusal MBQI rung was entered, and on what slice,
/// under `AXEYUM_QPROBE`. Diagnostic only. Paired with `mbqi_shape_probe`: this
/// says the rung ran, that one says what the rung actually did.
fn mbqi_rung_probe(state: &str, budget: Option<Duration>) {
    if std::env::var_os("AXEYUM_QPROBE").is_some() {
        let ms = budget.map_or(-1i64, |d| i64::try_from(d.as_millis()).unwrap_or(i64::MAX));
        eprintln!("[mbqi-rung] state={state} budget_ms={ms}");
    }
}

fn mbqi_first_refusal(
    arena: &mut TermArena,
    assertions: &[TermId],
    original_assertions: &[TermId],
    config: &SolverConfig,
    deadline: Option<Instant>,
) -> Result<Option<CheckResult>, SolverError> {
    let t0 = Instant::now();
    let Some(quick_config) = config_with_remaining_timeout(config, deadline) else {
        mbqi_rung_probe("no-remaining-budget", None);
        return Ok(None);
    };
    let Some(quick_config) = mbqi_first_refusal_budget(&quick_config) else {
        mbqi_rung_probe("unbounded-config", None);
        return Ok(None);
    };
    mbqi_rung_probe("entered", quick_config.timeout);
    // THROWAWAY CLONE isolation (same rationale as the uf_fmf probe above):
    // MBQI interns skolems and instantiation terms, and letting that traffic
    // leak into the shared arena measurably derails the e-graph refutation
    // downstream (measured: a 3.5 s e-graph `unsat` on a scored UF file became
    // a 24 s `unknown` with the polluted arena). Term/symbol IDs coincide
    // between the clone and the original, so an `unsat` on the clone refutes
    // the same assertion set, and a `sat` model is re-checked against the
    // ORIGINAL arena before it is accepted.
    match prove_unsat_by_mbqi(&mut arena.clone(), assertions, &quick_config) {
        Ok(CheckResult::Sat(model)) if crate::check_model(arena, original_assertions, &model)? => {
            qtrace("mbqi-quick", t0, "sat");
            let result = CheckResult::Sat(model);
            route_trace::record_quant_rung_result(route_trace::quant_rung::MBQI_QUICK, &result);
            Ok(Some(result))
        }
        Ok(CheckResult::Unsat) => {
            qtrace("mbqi-quick", t0, "unsat");
            route_trace::record_quant_rung_result(
                route_trace::quant_rung::MBQI_QUICK,
                &CheckResult::Unsat,
            );
            Ok(Some(CheckResult::Unsat))
        }
        // A first-refusal pass must not fail the whole solve: an unsupported
        // shape or an unchecked candidate falls through to the established
        // rungs.
        //
        // These were ONE arm recording `DeclineReason::NotApplicable`, and
        // three different things reach it — none of them "the probe said this
        // route does not match". An `Unknown` carries the pass's own reason, an
        // `Unsupported` carries the refusing call's message, and a `Sat` here is
        // a candidate the guarded arm above rejected when it re-checked the
        // model against the ORIGINAL arena: a verifier rejection.
        Ok(CheckResult::Unknown(reason)) => {
            qtrace("mbqi-quick", t0, "declined");
            route_trace::record_quant_rung_declined(
                route_trace::quant_rung::MBQI_QUICK,
                DeclineReason::from_unknown(&reason),
            );
            Ok(None)
        }
        Err(SolverError::Unsupported(message)) => {
            qtrace("mbqi-quick", t0, "declined");
            route_trace::record_quant_rung_declined(
                route_trace::quant_rung::MBQI_QUICK,
                unsupported_decline(&message),
            );
            Ok(None)
        }
        Ok(CheckResult::Sat(_)) => {
            qtrace("mbqi-quick", t0, "declined");
            route_trace::record_quant_rung_declined(
                route_trace::quant_rung::MBQI_QUICK,
                DeclineReason::VerifierRejected(VerifierRejected::MbqiQuickReplayFailed),
            );
            Ok(None)
        }
        Err(error) => Err(error),
    }
}

// Small early share for identities that otherwise wait behind bounded search.
const INTEGER_ALGEBRAIC_PROBE_CEILING: Duration = Duration::from_millis(50);
const INTEGER_ALGEBRAIC_PROBE_SHARE: u32 = 10;
const INTEGER_ALGEBRAIC_PROBE_SLICE: LadderSlice = LadderSlice::capped_fraction(
    "integer-algebraic-refutation",
    INTEGER_ALGEBRAIC_PROBE_SHARE,
    INTEGER_ALGEBRAIC_PROBE_CEILING,
);

/// Ceiling on the pre-LIA UF probe's slice: it is a quick screen, so its
/// usefulness does not scale with the clock.
const PRE_LIA_UF_PROBE_CEILING: Duration = Duration::from_millis(250);

/// Divisor of the caller's budget the pre-LIA UF probe may spend, before
/// [`PRE_LIA_UF_PROBE_CEILING`] caps it.
const PRE_LIA_UF_PROBE_SHARE: u32 = 10;

/// The pre-LIA UF probe's slice: `min(t/10, 250 ms)`.
const PRE_LIA_UF_PROBE_SLICE: LadderSlice = LadderSlice::capped_fraction(
    "uf-arith-overbound-pre-lia",
    PRE_LIA_UF_PROBE_SHARE,
    PRE_LIA_UF_PROBE_CEILING,
);

/// **Behaviour change, 2026-09-08**, the same one [`int_real_relax_budget`]
/// carries: a `timeout / 10` that rounded to zero used to hand this probe the
/// FULL timeout, which is the sharing policy inverted. It now clamps to
/// [`MIN_LADDER_SLICE`], differing from the old behaviour only under 10 ms.
fn pre_lia_uf_probe_budget(config: &SolverConfig) -> SolverConfig {
    PRE_LIA_UF_PROBE_SLICE.apply(config, config.timeout)
}

/// The **online** EUF + linear-arithmetic combination, tried *before* the eager
/// Ackermann route in `dispatch_uf_fast_paths`. Routes by sort — reals present
/// ⇒ [`crate::check_qf_uflra_online`] (`QF_UFLRA`), otherwise
/// [`crate::check_qf_uflia_online`] (`QF_UFLIA`) — and returns:
///
/// - `Ok(Some(Sat))` — the online combination's model, already replayed against
///   the original assertions inside the decider;
/// - `Ok(Some(Unsat))` — the online combination's (verify-guarded) refutation;
/// - `Ok(None)` — the online decider declined (`unknown`: any cap / unsupported
///   shape), so the caller FALLS THROUGH to the unchanged eager
///   [`crate::check_with_uf_arithmetic`] route.
///
/// Recording: a decided run is logged at `"uf-arith-online"`; a decline is logged
/// at the same route with the carried [`UnknownReason`] before the eager fallback
/// records itself. Purely additive — it never produces a verdict the eager route
/// would not also reach, only the same one sooner (the in-tree differential
/// `uf_arith_dispatch_differential` is the load-bearing gate on this invariant).
fn dispatch_uf_arith_online(
    arena: &TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    features: &Features,
    ladder_deadline: Option<Instant>,
    rec: &mut Recorder<'_>,
) -> Result<Option<CheckResult>, SolverError> {
    // Run the online attempt on a CLONE of the arena, never the caller's, so that
    // when it declines and we fall through, the eager `check_with_uf_arithmetic`
    // route sees a pristine arena — byte-identical to running eager alone. The
    // online deciders append skolems / lowered terms; left in the caller's arena
    // they enlarge the eager fallback's work and, on a few queries, push it over
    // the shared per-query wall-clock cap (a real capability regression). The Sat
    // model is keyed by `SymbolId` (which the clone preserves), so it is sound to
    // return a model produced against the clone. The clone is bounded by the
    // (small) mixed-UF query and is the cost of keeping the fallback regression-free.
    let mut scratch = arena.clone();
    // Bound the online PROBE's share of a wall-clock budget so it cannot starve the
    // eager fallback. The eager route computes its own fresh deadline at entry, so a
    // small probe cap leaves it the full configured budget — without this, the probe
    // grinding a hard query to the shared cap left the fallback timing out where
    // running eager alone would have decided (a capability regression). When no
    // wall-clock budget is set (`timeout == None`) there is nothing to split — both
    // routes decline only on their deterministic size guards, identically — so the
    // probe runs unbounded and the online combination keeps its full power.
    //
    // The share is taken out of what is LEFT at `ladder_deadline`, not out of the
    // caller's original timeout: an over-bound query may already have spent half
    // its budget in the lazy-CEGAR probe above, and halving the original timeout
    // again there would let this route run past the caller's deadline.
    let probe_config = uf_arith_online_probe_budget(
        &config_with_remaining_timeout(config, ladder_deadline).unwrap_or_else(|| config.clone()),
    );
    // Int vs Real detection mirrors the surrounding dispatch: a real-sorted term
    // anywhere routes to the `QF_UFLRA` decider, otherwise the integer one.
    let online = if features.has_real {
        crate::check_qf_uflra_online(&mut scratch, assertions, &probe_config)?
    } else {
        crate::check_qf_uflia_online(&mut scratch, assertions, &probe_config)?
    };
    match online {
        CheckResult::Sat(model) => {
            with_recorder(rec, |t| t.record_decided("uf-arith-online", Verdict::Sat));
            Ok(Some(CheckResult::Sat(model)))
        }
        CheckResult::Unsat => {
            with_recorder(rec, |t| t.record_decided("uf-arith-online", Verdict::Unsat));
            Ok(Some(CheckResult::Unsat))
        }
        CheckResult::Unknown(reason) => {
            with_recorder(rec, |t| {
                t.record_declined("uf-arith-online", DeclineReason::from_unknown(&reason));
            });
            Ok(None)
        }
    }
}

/// Whether any assertion contains a **genuinely nonlinear real** subterm: a
/// `RealMul` (or `RealDiv`) whose *two* operands are both non-constant — e.g.
/// `x·x`, `f(x)·f(x)`, `x·y`, `f(x)·x`. A `2·x` (one constant operand) is linear
/// and returns `false`, so the linear `QF_UFLRA` combination keeps every query it
/// already decides; only the truly nonlinear shapes are routed to [`dispatch_uf_nra`].
/// Over-approximates safely (any product of two non-constants counts, even if it
/// cancels): a `false` positive only routes an already-linear-decidable query
/// through the NRA decider, which decides it too; it never changes a verdict.
fn has_nonlinear_real(arena: &TermArena, assertions: &[TermId]) -> bool {
    let mut seen: BTreeSet<TermId> = BTreeSet::new();
    let mut stack = assertions.to_vec();
    while let Some(term) = stack.pop() {
        if !seen.insert(term) {
            continue;
        }
        if let TermNode::App { op, args } = arena.node(term) {
            if matches!(op, Op::RealMul | Op::RealDiv)
                && args.len() == 2
                && !crate::nra::is_numeric_real_constant(arena, args[0])
                && !crate::nra::is_numeric_real_constant(arena, args[1])
            {
                return true;
            }
            stack.extend(args.iter().copied());
        }
    }
    false
}

/// The dedicated **UF × NRA** decide route (P1.6 slice): the conservative, sound
/// composition of eager Ackermann congruence reduction with the NRA decider for
/// mixed uninterpreted-function + nonlinear-real queries — the `issue5836-2` /
/// `issue5396` shape family the pure-real routes below decline on any `Op::Apply`.
///
/// **Scope (feature-gate).** Fires only for `has_real ∧ has_function ∧
/// nonlinear-real`, with `¬has_int ∧ ¬has_array ∧ ¬has_datatype ∧
/// ¬has_uninterpreted_sort` — i.e. `Real → Real` uninterpreted functions over
/// nonlinear real arithmetic, no other theory mixed in. Every out-of-scope query
/// (linear `QF_UFLRA`, arrays, integers, datatypes, uninterpreted carrier sorts)
/// returns `None` and falls through to the existing routes unchanged, so the
/// load-bearing linear UF+arithmetic combination and its `uf_arith_dispatch_differential`
/// budget balance are untouched.
///
/// **Mechanism.** Eager Ackermann (`eliminate_functions`, the same machinery the
/// `QF_UFLIA`/`QF_UFLRA` path uses) rewrites every application to a fresh result
/// variable and asserts the congruence constraints `(⋀ argsᵢ = argsⱼ) ⇒ resultᵢ =
/// resultⱼ` up front; the function-free, nonlinear-real residual is fed straight
/// to [`crate::nra::check_with_nra`].
///
/// **Soundness.**
/// - `unsat` transfers by **reduction validity**: eager Ackermann elimination is
///   equisatisfiable, so an `unsat` residual witnesses `unsat` of the original.
/// - `sat` is accepted **only after** the projected model replays against the
///   ORIGINAL assertions through the ground evaluator (the trust anchor, inside
///   [`crate::euf::project_replay_build`]); a non-replaying candidate declines to
///   `Unknown`, never a wrong `sat`.
///
/// **Boundedness / deadline.** The eager `O(k²)` construction is refused above the
/// shared [`crate::euf::MAX_ACKERMANN_CONGRUENCE_PAIRS`] admission bound (→ `None`,
/// so the downstream lazy/CEGAR over-bound route in `dispatch_uf_fast_paths` still
/// runs). `check_with_nra` honors `config.timeout` internally; the remaining
/// deadline is threaded end-to-end and an expiry anywhere yields `Unknown`, never a
/// hang or a wrong verdict.
///
/// **Boundary (what stays out of this slice).** No online interface-equality DFS —
/// the UF interface here is discharged eagerly, up front; the online model-based
/// combination is a later slice. Multi-variable nonlinear beyond the NRA
/// cross-product admission bound, and nested arithmetic applications whose model
/// projection cannot be reconstructed, stay `Unknown` (a sound decline).
fn dispatch_uf_nra(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    features: &Features,
    rec: &mut Recorder<'_>,
) -> Result<Option<CheckResult>, SolverError> {
    // Scope gate: Real→Real UF over nonlinear real arithmetic, no other theory.
    if !features.has_real
        || !features.has_function
        || features.has_int
        || features.has_array
        || features.has_datatype
        || features.has_uninterpreted_sort
    {
        return Ok(None);
    }
    // Linear QF_UFLRA is left to the existing (online + eager) combination.
    if !has_nonlinear_real(arena, assertions) {
        return Ok(None);
    }

    let deadline = config.timeout.and_then(|t| Instant::now().checked_add(t));
    if past_deadline(deadline) {
        with_recorder(rec, |t| {
            t.record_declined(
                "uf-nra",
                DeclineReason::from_unknown(&timeout_reason(
                    "uf-nra: past deadline before eager \
                     Ackermann reduction",
                )),
            );
        });
        return Ok(Some(CheckResult::Unknown(timeout_reason(
            "uf-nra: past deadline before eager Ackermann reduction",
        ))));
    }

    // Deterministic admission bound (graceful, no O(k²) blowup): refuse the eager
    // construction above the shared bound and fall through so the downstream
    // lazy/CEGAR over-bound route in `dispatch_uf_fast_paths` gets its chance.
    if crate::euf::ackermann_congruence_pairs(arena, assertions)
        > crate::euf::MAX_ACKERMANN_CONGRUENCE_PAIRS
    {
        return Ok(None);
    }

    // Eager Ackermann reduction (reuse the shared machinery). An out-of-fragment
    // construct declines to `None` (fall through) rather than erroring — `unknown`
    // is never an error and the downstream routes may still decide it.
    let Ok(elimination) = axeyum_rewrite::eliminate_functions(arena, assertions) else {
        return Ok(None);
    };
    let eliminated = elimination.assertions().to_vec();

    if past_deadline(deadline) {
        with_recorder(rec, |t| {
            t.record_declined(
                "uf-nra",
                DeclineReason::from_unknown(&timeout_reason(
                    "uf-nra: deadline after eager Ackermann reduction",
                )),
            );
        });
        return Ok(Some(CheckResult::Unknown(timeout_reason(
            "uf-nra: deadline after eager Ackermann reduction",
        ))));
    }

    // Feed the function-free nonlinear-real residual to the NRA decider under the
    // remaining deadline.
    //
    // **A refusal of the RESIDUAL is this rung's decline, not the query's
    // verdict** (ADR-1966, generalising ADR-1927). `eliminated` is a query this
    // rung BUILT — the eager Ackermann reduction of the caller's assertions —
    // so an `Unsupported` from the NRA decider is a sentence about the
    // reduction's fragment, not about the assertions the dispatcher was given.
    // Propagating it with a bare `?` ended `check_auto_dispatch` and skipped
    // every rung below this one: the exact-real-root decider, the CAS ideal
    // combination, and `check_with_nra` on the ORIGINAL (un-Ackermannised)
    // assertions, which has its own `has_function` decline arm for precisely
    // this case. The guard three statements above already declines when
    // `eliminate_functions` refuses, with the comment "`unknown` is never an
    // error and the downstream routes may still decide it"; this is the same
    // contract one statement later.
    let nra_config = config_with_remaining_deadline(config, deadline);
    let result = match crate::nra::check_with_nra(arena, &eliminated, &nra_config) {
        Ok(result) => result,
        Err(SolverError::Unsupported(message)) => {
            with_recorder(rec, |t| {
                t.record_declined("uf-nra", unsupported_decline(&message));
            });
            return Ok(None);
        }
        Err(other) => return Err(other),
    };
    match result {
        CheckResult::Unsat => {
            // Reduction validity: eager Ackermann is equisatisfiable.
            with_recorder(rec, |t| t.record_decided("uf-nra", Verdict::Unsat));
            Ok(Some(CheckResult::Unsat))
        }
        CheckResult::Sat(model) => {
            // `sat` only after the projected model replays against the ORIGINAL
            // assertions (the trust anchor); a non-replaying candidate declines.
            let assignment = model.to_assignment();
            let replayed =
                crate::euf::project_replay_build(arena, &elimination, assertions, &assignment);
            with_recorder(rec, |t| match &replayed {
                CheckResult::Sat(_) => t.record_decided("uf-nra", Verdict::Sat),
                CheckResult::Unsat => t.record_decided("uf-nra", Verdict::Unsat),
                CheckResult::Unknown(reason) => {
                    t.record_declined("uf-nra", DeclineReason::from_unknown(reason));
                }
            });
            Ok(Some(replayed))
        }
        CheckResult::Unknown(reason) => {
            with_recorder(rec, |t| {
                t.record_declined("uf-nra", DeclineReason::from_unknown(&reason));
            });
            Ok(Some(CheckResult::Unknown(reason)))
        }
    }
}

/// The **difference-logic** probe (`QF_IDL` / `QF_RDL`): when every relational
/// atom is a difference constraint `x - y ⋈ c` the query is decidable in
/// polynomial time by negative-cycle detection, and a negative cycle is a
/// *minimal* explanation — exactly what the generic linear-arithmetic cores do
/// badly here (measured: thousands of blocking rounds with cores in the
/// hundreds of literals on the `QF_IDL` residuals). It runs ahead of the
/// LIRA / NRA / LIA-DPLL chain because on its own fragment it dominates them.
///
/// **Conservative by construction.** [`crate::dl_online::try_check_qf_dl`]
/// returns `None` — leaving every route below to run byte-identically — unless
/// the *whole* query is single-sorted numeric plus a propositional skeleton the
/// encoder covers and every atom normalizes to `x - y ⋈ c` with unit
/// coefficients. A non-unit coefficient, a product, a `div`/`mod`, a mixed
/// `Int`/`Real` query, an uninterpreted application, a connective outside the
/// skeleton encoder, or any normalization overflow all decline. Every `sat` it
/// returns is replayed against the ORIGINAL assertions, and every theory
/// conflict is re-checked by `FarkasCertificate::verify` before it can become a
/// lemma.
///
/// Returns `Some(verdict)` only for a decision; a budget-exhausted or
/// non-replaying run returns `None` so the established routes still get their
/// reserved slice of the budget (see [`dl_probe_budget`]).
fn dispatch_difference_logic(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    rec: &mut Recorder<'_>,
) -> Option<CheckResult> {
    // Stage timing for the `--trace` `; dl-online …` line (opt-in — see
    // `crate::dl_online::DlOnlineStatsGuard`): the whole call is timed from
    // this single choke point rather than inside `try_check_qf_dl` itself,
    // so every one of its several early-return paths (a `?` on `scan_dl`, a
    // budget-exhausted `Some(timeout_result(..))`, …) is covered without
    // touching them individually. `QF_IDL`/`QF_RDL` route here as their
    // dominant engine and never enter the generic CDCL(T) driver at all
    // (docs/research/12-performance/bench-divisions-2026-09-07.md,
    // "First finding"), so this is currently their only stage instrument.
    let dl_start = crate::dl_online::dl_online_stats_collecting().then(Instant::now);
    let dl_result = crate::dl_online::try_check_qf_dl(
        arena,
        assertions,
        &dl_probe_budget(config),
        extended_dl_probe_timeout(config),
    );
    if let Some(start) = dl_start {
        crate::dl_online::record_dl_online_time(start.elapsed());
    }
    match dl_result {
        Some(result) => {
            with_recorder(rec, |t| t.record_result("dl-online", &result));
            match &result {
                CheckResult::Sat(_) | CheckResult::Unsat => return Some(result),
                // A budget-exhausted or non-replaying difference-logic run still
                // falls through to the established routes: the probe only ever
                // adds decisions.
                CheckResult::Unknown(_) => {}
            }
        }
        None => {
            with_recorder(rec, |t| {
                t.record_declined("dl-online", DeclineReason::NotApplicable);
            });
        }
    }
    None
}

/// The budget handed to the difference-logic probe: the caller's, minus a
/// reserved slice, so a probe that runs out of time still leaves the routes
/// *below* it enough budget to decide the query.
///
/// Without this reservation the probe is not a probe — it is a commitment. It
/// runs ahead of the whole linear-arithmetic chain, and a query that is
/// difference-shaped but hard for negative-cycle search would burn the entire
/// budget and hand the established routes zero milliseconds. That is measured,
/// not hypothetical: `QF_IDL/sal/lpsat/lpsat-goal-18` is decided `unsat` by
/// `lia-dpll` in 4.2 s, and an unreserved probe turned it into `unknown`.
///
/// The default reserve is `min(timeout / 4, 6 s)`: a quarter on tight budgets,
/// and a flat 6 s once the budget is large enough that a fixed slice is the
/// cheaper insurance. [`crate::dl_online::try_check_qf_dl`] may shorten that
/// maximum probe budget for a preregistered equality-heavy shape, but it may
/// never exceed it. The dispatcher therefore stays *strictly additive*.
pub(crate) fn dl_probe_budget(config: &SolverConfig) -> SolverConfig {
    DL_PROBE_SLICE.apply(config, config.timeout)
}

/// Ceiling on the slice held back for the routes below the difference-logic
/// probe.
const DL_FALLBACK_RESERVE: Duration = Duration::from_secs(6);

/// Divisor of the caller's budget held back for the routes below the
/// difference-logic probe, before [`DL_FALLBACK_RESERVE`] caps it. Named rather
/// than written as a `/ 4` at the call site so the registry can key an entry on
/// it: it is the same policy number as [`UF_ARITH_LADDER_RESERVE_SHARE`] and
/// `ABV_ONLINE_LADDER_RESERVE_SHARE`, and three copies of a quarter that
/// cannot be found by name is how a fourth gets hand-rolled.
const DL_LADDER_RESERVE_SHARE: u32 = 4;

/// The difference-logic probe's slice: everything but `min(t/4, 6 s)`.
const DL_PROBE_SLICE: LadderSlice =
    LadderSlice::all_but_capped_reserve("dl-online", DL_LADDER_RESERVE_SHARE, DL_FALLBACK_RESERVE);

/// Larger DL slice available only after the route's standard-budget scan
/// proves the query is in the preregistered large equality-heavy class.
pub(crate) fn extended_dl_probe_timeout(config: &SolverConfig) -> Option<Duration> {
    config.timeout.map(|t| DL_EXTENDED_PROBE_SLICE.slice_of(t))
}

/// Ceiling on the slice held back from the *extended* difference-logic probe.
const DL_EXTENDED_FALLBACK_RESERVE: Duration = Duration::from_secs(3);

/// Divisor of the caller's budget held back from the extended difference-logic
/// probe, before [`DL_EXTENDED_FALLBACK_RESERVE`] caps it.
const DL_EXTENDED_LADDER_RESERVE_SHARE: u32 = 8;

/// The extended difference-logic probe's slice: everything but `min(t/8, 3 s)`.
const DL_EXTENDED_PROBE_SLICE: LadderSlice = LadderSlice::all_but_capped_reserve(
    "dl-online-extended",
    DL_EXTENDED_LADDER_RESERVE_SHARE,
    DL_EXTENDED_FALLBACK_RESERVE,
);

/// What `check_auto_dispatch` does with `check_with_datatype_native`'s
/// `Unsupported` refusal (ADR-1980).
///
/// # Why this is a named arm rather than a rewrite
///
/// [ADR-1966] enumerated 72 rung-to-sub-solve refusal-propagation sites and
/// identified this one as the largest — thirteen rungs sit below it — measured
/// the conversion at **+22 / −2 files on `AUFDTLIRA`**, and then reverted it
/// because it turned seven assertions in four other ADRs' pre-push suites red.
/// Both arms therefore have to stay runnable **from one binary**: an A/B that
/// compares two builds can compare two different trees by accident, and the
/// four suites that own the old behaviour need to keep asserting it rather than
/// having it deleted out from under them.
///
/// Neither arm changes what `datatype_native` itself will encode. The exactness
/// preconditions ([ADR-1920] / [ADR-1935] / [ADR-1942] / [ADR-1946]) fire on
/// exactly the same queries under both, so the wrong `unsat` [ADR-1930] shipped
/// stays impossible by construction. The only thing that differs is whether the
/// dispatcher treats one route's refusal as the whole query's verdict.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DatatypeNativeRefusalPolicy {
    /// The HISTORICAL behaviour, and no longer the default: the datatype rung's
    /// `Unsupported` leaves `solve` as an ERROR, so the front door prints
    /// `give-up kind=Error` and the rungs below the datatype branch never run.
    /// Kept as a named arm, and reachable by
    /// `AXEYUM_DATATYPE_NATIVE_REFUSAL=propagate`, so the shipped conversion can
    /// be measured against the code it replaced rather than only remembered.
    Propagate,
    /// [ADR-1966]'s rule: a route refusing a construct is a DECLINE, not the
    /// query's verdict, so the rungs below get their turn. The refusal's own
    /// sentence is carried out to whatever the ladder ends on by
    /// `relabel_with_datatype_refusal`, so the DT blocker census still reads
    /// it. **This is the shipped default** (ADR-1980).
    Decline,
}

thread_local! {
    /// Test-scoped override of [`DatatypeNativeRefusalPolicy`]; see
    /// [`DatatypeNativeRefusalPolicyGuard`].
    static DATATYPE_NATIVE_REFUSAL_OVERRIDE:
        std::cell::Cell<Option<DatatypeNativeRefusalPolicy>> =
        const { std::cell::Cell::new(None) };
}

/// Sets the [`DatatypeNativeRefusalPolicy`] for the current thread, restoring
/// the previous setting on drop.
///
/// Exists so a test can drive both arms without setting a process-wide
/// environment variable — a test that passes only under an ambient env var is a
/// gate on one shell.
pub struct DatatypeNativeRefusalPolicyGuard(Option<DatatypeNativeRefusalPolicy>);

impl DatatypeNativeRefusalPolicyGuard {
    /// Overrides the process policy on this thread.
    #[must_use]
    pub fn set(policy: DatatypeNativeRefusalPolicy) -> Self {
        DatatypeNativeRefusalPolicyGuard(
            DATATYPE_NATIVE_REFUSAL_OVERRIDE.with(|c| c.replace(Some(policy))),
        )
    }
}

impl Drop for DatatypeNativeRefusalPolicyGuard {
    fn drop(&mut self) {
        DATATYPE_NATIVE_REFUSAL_OVERRIDE.with(|c| c.set(self.0));
    }
}

/// Parses `AXEYUM_DATATYPE_NATIVE_REFUSAL`.
///
/// An absent variable, an empty value, `decline` and an unparseable value all
/// resolve to the SHIPPED default — [`DatatypeNativeRefusalPolicy::Decline`] —
/// so a typo degrades to the shipped behaviour rather than to an arm nobody
/// chose. `propagate`, `off` and `0` select the historical
/// [`DatatypeNativeRefusalPolicy::Propagate`], which is what an A/B against the
/// pre-ADR-1980 code runs.
fn parse_datatype_native_refusal(value: Option<&str>) -> DatatypeNativeRefusalPolicy {
    match value {
        Some("propagate" | "off" | "0") => DatatypeNativeRefusalPolicy::Propagate,
        _ => DatatypeNativeRefusalPolicy::Decline,
    }
}

/// The [`DatatypeNativeRefusalPolicy`] in force on this thread: a live
/// [`DatatypeNativeRefusalPolicyGuard`]'s choice, else the process policy
/// resolved once from `AXEYUM_DATATYPE_NATIVE_REFUSAL`.
fn datatype_native_refusal_policy() -> DatatypeNativeRefusalPolicy {
    static RESOLVED: std::sync::OnceLock<DatatypeNativeRefusalPolicy> = std::sync::OnceLock::new();
    if let Some(policy) = DATATYPE_NATIVE_REFUSAL_OVERRIDE.with(std::cell::Cell::get) {
        return policy;
    }
    *RESOLVED.get_or_init(|| {
        parse_datatype_native_refusal(
            std::env::var("AXEYUM_DATATYPE_NATIVE_REFUSAL")
                .ok()
                .as_deref(),
        )
    })
}

/// The theory dispatcher (coercions already relaxed away by [`check_auto`]).
/// `rec` records each route attempt + outcome at the existing decide/decline
/// sites; it is a side effect only, never a branch condition (verdict invariance).
fn check_auto_dispatch(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    rec: &mut Recorder<'_>,
) -> Result<CheckResult, SolverError> {
    let mut datatype_refusal: Option<String> = None;
    // ADR-2100: the ladder's typed channel is converted back to the caller's
    // `SolverError` here, and to the SAME value the site produced. The route it
    // carries exists so the compiler can enumerate the sites (see
    // [`DispatchError`]); it is not a branch condition, and folding it into the
    // message would move the strings the DT blocker census reads.
    let out = check_auto_dispatch_inner(arena, assertions, config, rec, &mut datatype_refusal)
        .map_err(|e| e.error);
    relabel_with_datatype_refusal(out, datatype_refusal)
}

/// Puts the datatype rung's own sentence back in front of a terminal refusal
/// (ADR-1980).
///
/// # Why this exists
///
/// [ADR-1966] identified `check_auto_dispatch` → `check_with_datatype_native`
/// as the largest instance of its defect shape — a rung propagating a sub-solve
/// refusal as the query's verdict, so the thirteen rungs below never run — and
/// measured the conversion at **+22 files on `AUFDTLIRA`**. It reverted it, and
/// named ONE prerequisite:
///
/// > Moving the terminal refusal to the bit-blast tail replaces
/// > "array/UF datatype fields are not yet supported (ADR-0022)" with
/// > "unsupported pure-Rust BV operator `DtTest(…)`", which names the wrong
/// > thing. **Converting this site requires carrying the datatype rung's own
/// > sentence into the final `unknown` first.**
///
/// That is what this does. When the datatype rung declined and no rung below
/// decided either, the refusal the caller sees LEADS with the datatype rung's
/// message, so the DT blocker census — which reads exactly these strings, and
/// which is the reason ADR-1920 required the message to "name the actual
/// missing capability rather than a sort list" — reads the same sentence it read
/// before the conversion. The tail's own message is appended rather than
/// dropped, because a census that cannot see where the query actually ended is
/// the un-failable checker this repository keeps deleting.
///
/// A DECIDED result is returned untouched: the whole point of the conversion is
/// that a rung below may now answer, and a verdict is never relabelled by a
/// route that declined.
fn relabel_with_datatype_refusal(
    out: Result<CheckResult, SolverError>,
    datatype_refusal: Option<String>,
) -> Result<CheckResult, SolverError> {
    let Some(datatype_message) = datatype_refusal else {
        return out;
    };
    match out {
        Err(SolverError::Unsupported(tail)) => Err(SolverError::Unsupported(format!(
            "{datatype_message}; and no rung below the datatype route decided it either: {tail}"
        ))),
        Ok(CheckResult::Unknown(reason)) => Ok(CheckResult::Unknown(UnknownReason {
            kind: reason.kind,
            detail: format!(
                "{datatype_message}; and no rung below the datatype route decided it either: {}",
                reason.detail
            ),
        })),
        other => other,
    }
}

/// The dispatcher body. See [`check_auto_dispatch`], which wraps it so the
/// datatype rung's refusal message survives a fall-through (ADR-1980).
#[allow(clippy::too_many_lines)]
fn check_auto_dispatch_inner(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    rec: &mut Recorder<'_>,
    datatype_refusal: &mut Option<String>,
) -> Result<CheckResult, DispatchError> {
    // Lift Int/Real `ite` to the Boolean level (`ite(c,a,b)` → fresh `t` with
    // `c→t=a ∧ ¬c→t=b`) so the arithmetic linearizers, which only accept linear
    // arith terms, see a plain variable. An exact (equisatisfiable) rewrite, so
    // the dispatched result transfers directly. (BV `ite` is left for the
    // bit-blaster, which handles it natively.)
    let lifted = lift_arith_ite(arena, assertions).map_err(DispatchError::ladder)?;
    let assertions = &lifted;
    let dispatch_deadline = config.timeout.and_then(|t| Instant::now().checked_add(t));
    // ADR-2103. Set by `settle_rung` / `record_route_refusal` the first time the
    // ownership rule converts a non-decision that the pre-ADR-2100 ladder would
    // have ended on. While it is clear the ladder runs on the caller's config,
    // byte-identically; `ladder_config` below is what reads it.
    let conversion = OwnershipConversion::default();
    let continuation: std::cell::OnceCell<SolverConfig> = std::cell::OnceCell::new();
    // Every rung below reads its config through this. Before a conversion it is
    // the caller's, byte-identically; after one it is the narrowed clock.
    macro_rules! ladder_config {
        () => {
            ladder_config(config, &continuation, &conversion, dispatch_deadline)
        };
    }
    let Some(features) = Features::scan_within(arena, assertions, dispatch_deadline) else {
        // Telemetry: an ultra-tight budget can expire during the feature scan
        // itself — record the budget decline so a trace never ends with only a
        // probe entry (a slow-runner-only gap the route-trace tests caught).
        with_recorder(rec, |t| {
            t.record_declined(
                "feature-scan",
                DeclineReason::from_unknown(&timeout_reason(
                    "auto-dispatch timeout while scanning lifted theory features",
                )),
            );
        });
        return Ok(CheckResult::Unknown(timeout_reason(
            "auto-dispatch timeout while scanning lifted theory features",
        )));
    };
    // ADR-2100. The query's construct set, taken ONCE from the scan the
    // dispatcher already ran, and handed to every rung funnel below. Whether a
    // rung's non-decision stops the ladder is decided by comparing this against
    // the rung's own `DispatchRoute::owns` declaration, never by which error
    // variant the rung happened to return.
    let query = features.constructs();
    // ADR-2105. The outcome ledger's `features` column, taken from the scan
    // that just ran rather than re-derived from the `.smt2` text in Python --
    // a second authority that drifts from this one is the shape five
    // instruments failed in last week. Handed straight to the RECORDER
    // (`RouteTrace::record_features`, first writer wins) rather than to a
    // process-global: `with_recorder` no-ops when `rec` is `None`, which is
    // every NESTED sub-solve (a route's own `check_auto` call under an armed
    // `NestedDispatchGuard`, or under an already-outermost dispatch), so a
    // sub-solve's scan is never even offered a trace to overwrite. See
    // `RouteTrace::features`'s own docs for what this does and does not name
    // on a quantified query.
    with_recorder(rec, |t| {
        t.record_features(route_ownership::render_query_constructs(query));
    });
    if features.has_datatype {
        // Datatype structural axioms (acyclicity / distinctness / injectivity):
        // a forced containment cycle (`x = cons(h, x)`), two constructors on one
        // value (`x = nil ∧ x = cons(…)`), or an injectivity-vs-disequality clash
        // (`cons(h,x) = cons(h,y) ∧ x ≠ y`) is `unsat` — sound refutations the eager
        // tag/field expansion misses. Cheap; only ever fast-paths a correct `unsat`.
        if crate::datatype_acyclicity::prove_datatype_unsat_structurally(arena, assertions) {
            with_recorder(rec, |t| {
                t.record_decided("datatype-acyclicity", Verdict::Unsat);
            });
            return Ok(CheckResult::Unsat);
        }
        // Datatypes: first fold read-over-construct and decide the residual
        // (ADR-0022 step A). If free datatype variables remain (under `is-c`/
        // `select`), that path reports `Unsupported`; decide those natively by
        // eager tag/field expansion (ADR-0022 step B).
        let elim = crate::datatype_elim::check_with_datatype_elimination(arena, assertions, config);
        // ADR-2100. `datatype-elim` is a `FastPath` above `datatype-native`, so
        // its `Unknown` is a decline and its `Unsupported` is a documented
        // hand-off rather than an ownership inconsistency. The `record_result`
        // entry below is unchanged, so a query whose routing does not move has
        // a byte-identical trail.
        match elim {
            Ok(result) => {
                with_recorder(rec, |t| t.record_result("datatype-elim", &result));
                if let Some(result) =
                    settle_rung(DispatchRoute::DatatypeElim, query, result, rec, &conversion)
                {
                    return Ok(result);
                }
            }
            Err(SolverError::Unsupported(message)) => {
                record_route_refusal(DispatchRoute::DatatypeElim, query, &message, rec);
                // `datatype-elim` did not decide; the shared
                // `datatype-native` rung below runs for BOTH of this
                // match's non-deciding arms.
            }
            Err(other) => return Err(DispatchError::at(DispatchRoute::DatatypeElim, other)),
        }
        // **THE SITE ADR-1966 SIZED AND DID NOT TAKE. TAKEN HERE
        // (ADR-1980).**
        //
        // `check_with_datatype_native` is the last datatype rung, and
        // its ADR-0022 refusals — array/UF-sorted datatype FIELDS, UF
        // applied to a datatype argument (ADR-1920), `is`/`select` over
        // a non-variable datatype term, a datatype-sorted term that
        // survives tag/field expansion — are exactly the four ADR-1927's
        // own after-census measured as the top blockers of `AUFDTLIRA`
        // (70 + 32 + 13 + 1 of 200). Until ADR-1980 this was a bare `?`,
        // which sent every one of them out of `solve` as an ERROR, so
        // the front door printed `give-up kind=Error` and the thirteen
        // rungs below this branch never ran.
        //
        // **WHAT THIS CHANGE IS NOT.** The exactness guards inside
        // `datatype_native` (ADR-1920/1935/1942/1946) are untouched and
        // still fire on exactly the same queries. An inexact tag/field
        // expansion is still never emitted, so the wrong `unsat`
        // ADR-1930 shipped is still impossible by construction. What
        // changes is only what the DISPATCHER does with that refusal:
        // a route declining is not the query's verdict (ADR-1966's
        // rule), so the rungs below now get their turn. Every `sat`
        // they return is replay-checked against the ORIGINAL assertions
        // at the front door, and no rung below can reach the encoding
        // this branch just refused.
        //
        // The refusal MESSAGE is not lost either, which was ADR-1966's
        // one named prerequisite: it is carried out to whatever terminal
        // refusal or `unknown` the ladder ends on, by
        // `relabel_with_datatype_refusal`, so the DT blocker census
        // reads the same sentence it read before.
        match crate::datatype_native::check_with_datatype_native(
            arena,
            assertions,
            ladder_config!(),
        ) {
            Ok(result) => {
                with_recorder(rec, |t| t.record_result("datatype-native", &result));
                if let Some(result) = settle_rung(
                    DispatchRoute::DatatypeNative,
                    query,
                    result,
                    rec,
                    &conversion,
                ) {
                    return Ok(result);
                }
            }
            Err(SolverError::Unsupported(native_message)) => {
                match datatype_native_refusal_policy() {
                    // The pre-ADR-1980 arm, kept runnable from the same
                    // binary so the four suites that own this behaviour
                    // keep asserting it and the A/B cannot compare two
                    // builds by accident. Byte-equivalent to the bare
                    // `?` it replaced, RECORDER INCLUDED: the `?` never
                    // reached `record_result`, so neither does this.
                    DatatypeNativeRefusalPolicy::Propagate => {
                        return Err(DispatchError::at(
                            DispatchRoute::DatatypeNative,
                            SolverError::Unsupported(native_message),
                        ));
                    }
                    DatatypeNativeRefusalPolicy::Decline => {
                        record_route_refusal(
                            DispatchRoute::DatatypeNative,
                            query,
                            &native_message,
                            rec,
                        );
                        // Fall through to the rungs below. The datatype
                        // rung's message is the specific capability
                        // sentence the DT blocker census reads, so it —
                        // not `datatype-elim`'s outer one — is what is
                        // carried out.
                        *datatype_refusal = Some(native_message);
                    }
                }
            }
            Err(other) => return Err(DispatchError::at(DispatchRoute::DatatypeNative, other)),
        }
    }
    // The existing feature walk covers every term visited by numeric_mode.
    // A query without either numeric sort cannot enter the difference solver.
    if features.has_int || features.has_real {
        if let Some(result) = dispatch_difference_logic(arena, assertions, ladder_config!(), rec) {
            return Ok(result);
        }
    } else {
        with_recorder(rec, |t| {
            t.record_declined("dl-online", DeclineReason::NotApplicable);
        });
    }
    if features.has_real && features.has_int {
        // Combined linear arithmetic (QF_LIRA): the lazy-SMT loop theory-checks
        // integer and real atoms with their exact simplices independently (they
        // share no sort). Falls back to the real loop on non-arithmetic atoms
        // (mixed BV/array), which bit-blasts them.
        match check_with_arith_dpll(arena, assertions, ladder_config!()) {
            Ok(result) => {
                with_recorder(rec, |t| t.record_result("lira-dpll", &result));
                // ADR-2100, and this is the site that replaces ADR-2065's
                // `hand_back_unless_refuted`. The opaque-real abstraction lets
                // this route ADMIT an atom over a sort it does not own, so
                // without the ownership test its `Unknown` was terminal and
                // `array-fast-path` — which decided the same query in 2 ms —
                // was never reached.
                if let Some(result) =
                    settle_rung(DispatchRoute::LiraDpll, query, result, rec, &conversion)
                {
                    return Ok(result);
                }
            }
            Err(SolverError::Unsupported(message)) => {
                record_route_refusal(DispatchRoute::LiraDpll, query, &message, rec);
            }
            Err(other) => return Err(DispatchError::at(DispatchRoute::LiraDpll, other)),
        }
    }
    if features.has_real {
        // **UF × NRA** (P1.6 slice): a mixed uninterpreted-function + nonlinear-real
        // query (`f(x)·f(x) = 2`, `x = y ∧ f(x) = x·x ∧ f(y) > y·y + 1`, …) is
        // decided by the dedicated composition — eager Ackermann reduction of the UF
        // applications feeding the NRA decider — *before* the pure-real routes below
        // (which decline on any `Op::Apply`). Strictly additive and self-contained:
        // it returns `Some(decided/unknown)` only for the tightly-scoped nonlinear-UF
        // shape (leaving the linear QF_UFLRA online/eager combination and every
        // non-UF real route byte-identical), and `None` — falling through unchanged —
        // for everything else (linear UF, over the eager admission bound, or an
        // out-of-fragment elimination).
        let real_config = config_with_remaining_deadline(ladder_config!(), dispatch_deadline);
        let uf_nra = dispatch_uf_nra(arena, assertions, &real_config, &features, rec);
        if let Some(result) = rung_or_decline(DispatchRoute::UfNra, query, uf_nra, rec, &conversion)
            .map_err(|e| DispatchError::at(DispatchRoute::UfNra, e))?
        {
            return Ok(result);
        }
        // Conjunction of single-variable nonlinear-real polynomial constraints
        // over one shared variable (`⋀ᵢ pᵢ(x) ⋈ᵢ 0`): an exact, bounded NRA
        // decision with **irrational witnesses** (ADR-0038). The linear-
        // abstraction NRA path below abstracts a product like `x·x` to a fresh
        // variable and so only ever reports `Unknown` for `x·x = 2`; this pass
        // isolates the real roots of the collected polynomial(s) exactly and, for
        // a conjunction, sign-cell-decomposes ℝ (roots ∪ one rational sample per
        // open cell) to return a witness — e.g. `√2` (a `Value::RealAlgebraic`)
        // for `x·x = 2 ∧ x > 0`, or a rational for `x³ > 1 ∧ x < 2`. The whole
        // assertion list (and any top-level `and`) is flattened to the conjunction
        // of atoms; every other shape (≥ 2 distinct variables, a non-Real sort, a
        // non-polynomial operator, a non-conjunctive top-level `or`/`=>`) declines
        // (`None`) and is left to the NRA layer. Every `Sat` is replay-checked
        // against ALL assertions (an algebraic witness via `sign_at(pᵢ, α) ⋈ᵢ 0`,
        // a rational witness via the ground evaluator) and every `Unsat` is exact
        // by exhaustive sign-cell coverage of the single variable, so it can never
        // produce a wrong verdict; strictly additive (`Unknown` → decision).
        if has_nonlinear_real(arena, assertions)
            && let Some(result) = crate::nra_real_root::decide_real_poly_constraint(
                arena,
                assertions,
                dispatch_deadline,
            )
            .map_err(|e| DispatchError::at(DispatchRoute::Nra, e))?
        {
            // A `Some(Unknown)` from the exact real-root decider ends this branch
            // — `nra` below is never reached. That is deliberate (the decider has
            // already spent the work), but it also means an `unknown` it reports
            // is terminal for the real branch, so the ideal combination gets its
            // turn here rather than never. Strictly additive: only an `unknown`
            // is ever replaced, and only by a certificate-checked `unsat`.
            if matches!(result, CheckResult::Unknown(_))
                && let Some(decided) = dispatch_cas_ideal(arena, assertions, rec)
            {
                return Ok(decided);
            }
            with_recorder(rec, |t| t.record_result("nra-real-root", &result));
            return Ok(result);
        }
        // ADR-2110. This rung's decline used to be `not-applicable` for every
        // shape it refuses, and that token appears in the trail of **78 of the
        // 83** QF_NRA files the 2026-09-15 board leaves undecided -- the
        // largest single piece of routing telemetry the division produces,
        // distinguishing nothing. `nra_real_root::cad_decline()` is the
        // decomposition's own record of which guard stopped it; when it says
        // the decider never ran, the rung keeps the payload-free token it
        // always had.
        let cad = crate::nra_real_root::cad_decline();
        with_recorder(rec, |t| {
            if cad == crate::nra_real_root::CadDecline::NotAttempted {
                t.record_declined("nra-real-root", DeclineReason::NotApplicable);
            } else {
                t.record_declined(
                    "nra-real-root",
                    DeclineReason::Incomplete(UnknownReason {
                        kind: UnknownKind::Incomplete,
                        // The arm is in the text so a capture says which side
                        // of the A/B produced it; the two arms differ only in
                        // the cell cap, which is invisible from a verdict.
                        detail: format!(
                            "exact real-polynomial decider declined: {} (cad-arm={}){}",
                            cad.name(),
                            crate::nra_real_root::cad_policy().arm,
                            // ADR-2131: the clause loop's own cause, when it
                            // ran. Appended rather than substituted -- the
                            // single-cell cause is what other tables key on, and
                            // the loop only ever runs AFTER that cause is
                            // `non-conjunctive`, so both are informative and
                            // neither replaces the other.
                            match crate::nra_real_root::clause_decline() {
                                crate::nra_real_root::CadDecline::NotAttempted => String::new(),
                                c => format!(" clause-loop={}", c.name()),
                            }
                        ),
                    }),
                );
            }
        });
        // The exact real-root decider handles one shared variable exactly and a
        // two-variable component by resultants; a system of coupled multivariate
        // equations is past it. Try the ideal combination before handing the
        // query to the linear-abstraction relaxation, whose own decline text says
        // "this needs a nlsat/CAD engine".
        if let Some(result) = dispatch_cas_ideal(arena, assertions, rec) {
            return Ok(result);
        }
        // Reals plus (optionally) the bit-blasted theories: the lazy-SMT loop
        // abstracts the real atoms and lets the bit-blasting backend decide the
        // rest. Reals share no sort with those theories, so the only coupling is
        // propositional and this is a complete combination. Routed through the
        // NRA layer, which abstracts any nonlinear products (relaxation + replay,
        // ADR-pending) and otherwise delegates straight to the LRA loop.
        //
        // A *real-sorted uninterpreted function* application (`f(x) : Real`) is
        // outside the pure-real linearizer and surfaces as `Unsupported`. Mirror
        // the integer branch below: when a function is present, fall through to the
        // EUF + linear-arithmetic combination (`check_with_uf_arithmetic`, which
        // decides QF_UFLRA the same way it does QF_UFLIA) instead of propagating the
        // error — upholding "`unknown` is never an error" and unlocking EUF+LRA.
        if past_deadline(dispatch_deadline) {
            return Ok(CheckResult::Unknown(timeout_reason(
                "auto-dispatch timeout after exact real-polynomial route",
            )));
        }
        let nra_config = config_with_remaining_deadline(ladder_config!(), dispatch_deadline);
        match crate::nra::check_with_nra(arena, assertions, &nra_config) {
            Ok(result) => {
                with_recorder(rec, |t| t.record_result("nra", &result));
                if let Some(result) =
                    settle_rung(DispatchRoute::Nra, query, result, rec, &conversion)
                {
                    return Ok(result);
                }
            }
            Err(SolverError::Unsupported(message)) if features.has_function => {
                with_recorder(rec, |t| {
                    t.record_declined("nra", unsupported_decline(&message));
                });
            }
            // **A pure-real `Unsupported` is a DECLINE, not an error.**
            // `unknown` is a first-class solver result and never an error, but
            // until this arm existed the `has_function` guard above was the only
            // conversion: a query with no uninterpreted function that reached an
            // `Unsupported` inside the NRA engine propagated it out of
            // `solve`, so the front door printed
            // `give-up kind=Error detail=unsupported by backend: QF_LRA:
            // nonlinear real multiplication` — an *error* whose text names the
            // linear backend rather than the nonlinear boundary that actually
            // refused, and which skipped every route after this one. Record the
            // decline with the engine's own message and hand back `unknown`.
            Err(SolverError::Unsupported(message)) => {
                with_recorder(rec, |t| {
                    t.record_declined("nra", unsupported_decline(&message));
                });
                // ...**unless a non-bit-vector array is present**, in which case
                // the array ladder further down is a genuinely different
                // procedure and this return was hiding it from the whole
                // population (ADR-1960, gate 1 of 3).
                //
                // `(Array Int Real)` is AUFLIRA's and AUFNIRA's leaf sort, and a
                // flat read-over-write over it never reached `array-fast-path` at
                // all: `check_with_nra` refuses the `select` subterm with
                // `QF_LRA: non-linear or non-real subterm in a constraint` and
                // this arm turned that refusal into the query's verdict. The
                // route trail for `probes/p5-row-real.smt2` at `57bd22d37` ends
                // `nra declined (unsupported)` and never records
                // `array-fast-path` — which is why
                // [ADR-1955](../../../docs/research/09-decisions/adr-1955-the-nested-array-sort-is-the-first-of-three-gates-and-the-only-one-the-ir-owns.md)
                // attributed the refusal to `scalar_alia_auflia_arrays_supported`
                // when that predicate was never consulted.
                //
                // The fall-through is bounded: `has_non_bv_array` is exactly the
                // population the array branch below terminates itself, at its own
                // `non-bit-vector array sorts are represented in IR` `Unknown`.
                // So a Real query can never fall past it into
                // `check_with_all_theories`, which hard-errors on `Sort::Real`.
                if !features.has_non_bv_array {
                    return Ok(CheckResult::Unknown(UnknownReason {
                        kind: UnknownKind::Incomplete,
                        detail: format!("nonlinear real route declined: {message}"),
                    }));
                }
            }
            Err(e) => return Err(DispatchError::at(DispatchRoute::Nra, e)),
        }
    }
    let overbound = dispatch_arith_uf_overbound_probe_before_lia(
        arena,
        assertions,
        ladder_config!(),
        &features,
        rec,
    );
    if let Some(result) = rung_or_decline(
        DispatchRoute::UfArithOverboundProbe,
        query,
        overbound,
        rec,
        &conversion,
    )
    .map_err(|e| DispatchError::at(DispatchRoute::UfArithOverboundProbe, e))?
    {
        return Ok(result);
    }
    if features.has_int {
        // Complete blast of the linear-over-`bv2nat` integer fragment (the
        // `str.len` gap, P2.7 A.2): the bounded string front-end lowers
        // `str.len` to `bv2nat(len_field)`, so a string query's integer atoms
        // are linear constraints over `bv2nat` terms and constants with no free
        // `Int` symbols. On that fragment every integer value is provably
        // bounded, so the atoms rewrite to **equivalent** pure-BV comparisons
        // at an overflow-safe width (same symbols, no fresh declarations) and
        // the SAT path decides BOTH directions — closing the `str.len`-unsat
        // BV+LIA combination gap the range refuter below cannot (it never sees
        // the BV-side facts). Out-of-fragment queries decline (`None`) and fall
        // through unchanged. Every `sat` is replay-checked against the original
        // assertions (equivalence makes it pass; a failure is converted to a
        // decline, never a wrong `sat`).
        if features.has_bv_or_float
            && !features.has_function
            && !features.has_array
            && !features.has_uninterpreted_sort
            && !features.has_datatype
            && let Some(blasted) = crate::bv2nat_blast::blast_bv2nat_linear(arena, assertions)
                .map_err(|e| DispatchError::at(DispatchRoute::Bv2NatBlast, e))?
        {
            let mut backend = SatBvBackend::new();
            match check_with_all_theories(&mut backend, arena, &blasted, DEFAULT_INT_WIDTH, config)
            {
                Ok(CheckResult::Sat(model)) => {
                    let assignment = model.to_assignment();
                    let all_true = assertions
                        .iter()
                        .all(|&a| matches!(eval(arena, a, &assignment), Ok(Value::Bool(true))));
                    if all_true {
                        with_recorder(rec, |t| {
                            t.record_decided(DispatchRoute::Bv2NatBlast.label(), Verdict::Sat);
                        });
                        return Ok(CheckResult::Sat(model));
                    }
                    // Should be unreachable (the blast is an equivalence); a
                    // replay failure is a loud decline, never a wrong `sat`.
                    with_recorder(rec, |t| {
                        t.record_declined(
                            DispatchRoute::Bv2NatBlast.label(),
                            DeclineReason::from_unknown(&UnknownReason {
                                kind: UnknownKind::Incomplete,
                                detail: "bv2nat-blast sat candidate failed replay against the \
                                         original assertions"
                                    .to_owned(),
                            }),
                        );
                    });
                }
                Ok(CheckResult::Unsat) => {
                    with_recorder(rec, |t| {
                        t.record_decided(DispatchRoute::Bv2NatBlast.label(), Verdict::Unsat);
                    });
                    return Ok(CheckResult::Unsat);
                }
                Ok(CheckResult::Unknown(reason)) => {
                    with_recorder(rec, |t| {
                        t.record_declined(
                            DispatchRoute::Bv2NatBlast.label(),
                            DeclineReason::from_unknown(&reason),
                        );
                    });
                }
                Err(e) => return Err(DispatchError::at(DispatchRoute::Bv2NatBlast, e)),
            }
        }
        // `bv2nat(b)` finite-range refutation (G2): a `bv2nat(b)` of a `W`-bit
        // vector is in `[0, 2^W - 1]`, but the exact integer refuters below only
        // linearize integer *symbols* and reject a raw `bv2nat` subterm, so an
        // unsatisfiable range constraint (`bv2nat(b) >= 2^W`, `bv2nat(b) = k` with
        // `k >= 2^W`, …) never becomes `unsat` here — it degrades to the bounded
        // bit-blaster's `unknown`. Abstract each distinct `bv2nat(b)` to a fresh
        // `Int` var plus its true range bound and try the exact refuters on the
        // relaxation: an `unsat` of the (range-bounded) relaxation transfers
        // soundly to the original (every model induces one of the relaxation). A
        // non-`unsat` outcome is discarded — the original query (with `bv2nat`
        // intact, which the bit-blaster handles natively) decides sat below. This
        // is strictly additive: it only ever turns a prior `unknown` into `unsat`.
        let int_refuters = dispatch_int_linear_refuters(
            arena,
            assertions,
            config,
            &features,
            dispatch_deadline,
            rec,
        );
        if let Some(result) = rung_or_decline(
            DispatchRoute::IntLinearRefuters,
            query,
            int_refuters,
            rec,
            &conversion,
        )
        .map_err(|e| DispatchError::at(DispatchRoute::IntLinearRefuters, e))?
        {
            return Ok(result);
        }
    }
    // Uninterpreted functions: try the lazy EUF path on the e-graph first. It
    // decides the equality/UF structure with congruence (no Ackermann blow-up) and
    // returns a replay-checked `sat`, a congruence `unsat`, or `unknown` for
    // base-sort semantics outside congruence, which falls through to bit-blasting.
    let uf_routes = dispatch_uf_routes(
        arena,
        assertions,
        ladder_config!(),
        &features,
        dispatch_deadline,
        rec,
    );
    if let Some(result) =
        rung_or_decline(DispatchRoute::UfRoutes, query, uf_routes, rec, &conversion)
            .map_err(|e| DispatchError::at(DispatchRoute::UfRoutes, e))?
    {
        return Ok(result);
    }
    if features.has_array {
        let abv_online = dispatch_abv_online(
            arena,
            assertions,
            ladder_config!(),
            &features,
            dispatch_deadline,
            rec,
        );
        if let Some(result) = rung_or_decline(
            DispatchRoute::AbvOnlineCdclt,
            query,
            abv_online,
            rec,
            &conversion,
        )
        .map_err(|e| DispatchError::at(DispatchRoute::AbvOnlineCdclt, e))?
        {
            return Ok(result);
        }
        // ONE CLOCK for the array ladder. `abv-online-cdclt` above now keeps
        // all but a reserve of the dispatcher's entry deadline, and this route
        // runs on what is left of that same deadline rather than on a fresh
        // copy of the caller's full timeout. Handing it `config` unchanged is
        // what made the four measured `QF_ABV` files finish only inside the
        // harness watchdog's grace period: 24 s spent above plus a fresh 24 s
        // budget here is 48 s of a 24 s promise, and a hard external limit
        // would have taken all four.
        //
        // The `off` arm keeps the ORIGINAL config here, not the remaining
        // deadline, because it exists to reproduce the historical behaviour
        // exactly. An arm that gave the online route the whole budget AND then
        // handed this route what was left of it would leave the ladder zero
        // milliseconds — strictly worse than the code it is meant to be a
        // control for, and a mislabelled arm is a measurement of nothing.
        let ladder_config = match abv_online_reserve_policy() {
            AbvOnlineReservePolicy::WholeBudget => ladder_config!().clone(),
            AbvOnlineReservePolicy::LadderReserve => {
                config_with_remaining_deadline(ladder_config!(), dispatch_deadline)
            }
        };
        let array_fast = dispatch_array_fast_paths(arena, assertions, &ladder_config, &features);
        if let Some(result) = rung_or_decline(
            DispatchRoute::ArrayFastPath,
            query,
            array_fast,
            rec,
            &conversion,
        )
        .map_err(|e| DispatchError::at(DispatchRoute::ArrayFastPath, e))?
        {
            with_recorder(rec, |t| t.record_result("array-fast-path", &result));
            return Ok(result);
        }
        with_recorder(rec, |t| {
            t.record_declined("array-fast-path", DeclineReason::NotApplicable);
        });
        if features.has_non_bv_array {
            return Ok(CheckResult::Unknown(UnknownReason {
                kind: UnknownKind::Incomplete,
                detail: "non-bit-vector array sorts are represented in IR, but this shape is \
                         outside the current Bool/Int lazy array route"
                    .to_owned(),
            }));
        }
    }

    if features.has_int {
        return dispatch_nonlinear_int_tail(
            arena,
            assertions,
            ladder_config!(),
            dispatch_deadline,
            rec,
        )
        .map_err(DispatchError::ladder);
    }

    let mut backend = SatBvBackend::new();
    // ADR-2100: the bit-blast tail is **terminal by position**, so its `Unknown`
    // is not run through `settle_rung`. ADR-1966's own classification of
    // `dispatch_nonlinear_int_tail` is the same one — "terminal — it is the last
    // rung" — and the reason is not a preference: declining here would return
    // `Ok(None)` to a ladder with nothing below it, so the dispatcher would have
    // to manufacture a second `unknown` that says strictly less than the one it
    // just discarded. `DispatchRoute::QfBv::owns` is declared anyway, because the
    // sizing analysis reads it to ask whether a route below a refusing rung would
    // own the query, and the tail is the bottom of that ladder.
    match check_with_all_theories(
        &mut backend,
        arena,
        assertions,
        DEFAULT_INT_WIDTH,
        ladder_config!(),
    ) {
        Ok(result) => {
            with_recorder(rec, |t| {
                t.record_result(DispatchRoute::QfBv.label(), &result);
            });
            Ok(result)
        }
        // The pure-BV bit-blaster cannot represent an uninterpreted carrier sort.
        // When such a term reaches this fallback (the e-graph path above already
        // declined — e.g. an `ite`/`=` over an uninterpreted sort whose semantics
        // the congruence closure did not capture) the bit-blaster hard-errors.
        // Convert *only that error* to an honest `Unknown`: `check_auto` must never
        // error on a valid quantifier-free instance. Decisions are unaffected (this
        // is the `Err` arm), so decide-rate cannot regress; other errors propagate.
        Err(e) if features.has_uninterpreted_sort => {
            let result = CheckResult::Unknown(UnknownReason {
                kind: UnknownKind::Incomplete,
                detail: format!(
                    "uninterpreted-sort term not bit-blastable by the pure-BV backend \
                     (no Ackermann route engaged): {e}"
                ),
            });
            with_recorder(rec, |t| {
                t.record_result("qf-bv-uninterpreted-decline", &result);
            });
            Ok(result)
        }
        // Array elimination can refuse a shape the lazy ROW/extensionality path
        // also declined — the canonical case being a **wide-index array equality**
        // (`store-chain = store-chain` over a 32-/64-bit index) that bounded
        // extensionality cannot enumerate. That surfaces here as a backend error;
        // convert it to an honest `Unknown` (same soundness floor: never error on a
        // valid instance). `Err`-arm only, so no decided array instance regresses.
        Err(e) if features.has_array => {
            let result = CheckResult::Unknown(UnknownReason {
                kind: UnknownKind::Incomplete,
                detail: format!(
                    "array shape left undecided by the lazy ROW/extensionality path and \
                     refused by bounded array elimination: {e}"
                ),
            });
            with_recorder(rec, |t| t.record_result("qf-abv-array-decline", &result));
            Ok(result)
        }
        Err(e) => Err(DispatchError::ladder(e)),
    }
}

/// The fraction of the remaining wall-clock budget held back from
/// `abv-online-cdclt` for the array ladder underneath it.
///
/// **The route it governs used to take `config.timeout` in FULL.** It is the
/// first route every array query tries, and `array-fast-path` — the route
/// immediately below it — never saw a millisecond on any file the online search
/// could not decide. Measured 2026-09-08 over the committed 50-file `QF_ABV`
/// span-log sweep (`docs/research/12-performance/span-log-sweep-2026-09-08.md`,
/// shard `QF_ABV.json`), 24 s per file:
///
/// - on **four** files `abv-online-cdclt` spent 24.001–24.011 s of a 24 s budget,
///   declined, and `array-fast-path` then decided the file `sat` in
///   **0.007–0.174 s**. Those four are decided today only because the harness
///   watchdog's grace period outlasts the budget; under a hard external limit
///   they are losses;
/// - the ladder below never needed more than **2.898 s** on any file in the
///   sweep (the slowest `array-fast-path` decision), and its median decision
///   took 168 ms;
/// - `abv-online-cdclt` itself decided 24 of 47 files it entered, and its
///   **slowest decision was 5.723 s** — 8 of the 24 took over one second.
///
/// `4` is chosen against both of those bounds, the method
/// [`UF_ARITH_LADDER_RESERVE_SHARE`] paid four files to establish:
///
/// - it leaves the online route 18 s of a 24 s budget, **above every decision it
///   made** in the sweep (5.7 s, the slowest);
/// - it gives the ladder 6 s, about **twice** the slowest ladder decision
///   observed (2.9 s) and thirty-five times the median.
///
/// A reserve cannot recover a route that needs 99% of the clock, and nothing in
/// this population does — unlike `QF_UFLIA`, where `hash_uns_05_20` at 23.7 s of
/// 24 s was the named cost of the same change. If such a file exists outside
/// this sample it is the cost here too, and
/// [`AbvOnlineReservePolicy::WholeBudget`] is the arm that measures it.
const ABV_ONLINE_LADDER_RESERVE_SHARE: u32 = 4;

/// `abv-online-cdclt`'s slice: everything but the array ladder's quarter.
const ABV_ONLINE_SLICE: LadderSlice =
    LadderSlice::all_but_reserve("abv-online-cdclt", ABV_ONLINE_LADDER_RESERVE_SHARE);

/// What `abv-online-cdclt` is allowed to spend before the array ladder runs.
///
/// Selected by `AXEYUM_ABV_ONLINE_RESERVE` (`off` / `on`) so both arms are
/// runnable from one binary — the A/B protocol
/// `docs/research/12-performance/uf-arith-overbound-2026-09-08.md` had to
/// establish after an unpinned baseline mixed two binaries in one sweep.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AbvOnlineReservePolicy {
    /// The historical behaviour: the online route receives the caller's whole
    /// wall-clock budget and the array ladder below it runs on whatever the
    /// harness's grace period leaves. Kept as a named arm so the change can be
    /// measured against it rather than only remembered.
    WholeBudget,
    /// The online route receives the remaining budget less the ladder's reserve
    /// (`1/``ABV_ONLINE_LADDER_RESERVE_SHARE`), and the ladder below runs on
    /// the reserve, out of the same clock. Default.
    LadderReserve,
}

impl AbvOnlineReservePolicy {
    /// The short name this policy is selected by and reported as.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::WholeBudget => "off",
            Self::LadderReserve => "on",
        }
    }
}

std::thread_local! {
    /// A per-thread override of the process policy, set by
    /// [`AbvOnlineReservePolicyGuard`]. The process policy is read once from the
    /// environment, so without this no test could exercise more than one arm.
    static ABV_ONLINE_RESERVE_OVERRIDE: std::cell::Cell<Option<AbvOnlineReservePolicy>> =
        const { std::cell::Cell::new(None) };
}

/// Forces `policy` on this thread for the lifetime of the guard, restoring the
/// previous setting on drop.
pub struct AbvOnlineReservePolicyGuard(Option<AbvOnlineReservePolicy>);

impl AbvOnlineReservePolicyGuard {
    /// Overrides the process policy on this thread.
    #[must_use]
    pub fn set(policy: AbvOnlineReservePolicy) -> Self {
        AbvOnlineReservePolicyGuard(ABV_ONLINE_RESERVE_OVERRIDE.with(|c| c.replace(Some(policy))))
    }
}

impl Drop for AbvOnlineReservePolicyGuard {
    fn drop(&mut self) {
        ABV_ONLINE_RESERVE_OVERRIDE.with(|c| c.set(self.0));
    }
}

/// The [`AbvOnlineReservePolicy`] in force on this thread: a live
/// [`AbvOnlineReservePolicyGuard`]'s choice, else the process policy resolved
/// once from `AXEYUM_ABV_ONLINE_RESERVE`. An unset or unrecognised value is the
/// default, so a typo degrades to the shipped behaviour rather than to an arm
/// nobody chose.
fn abv_online_reserve_policy() -> AbvOnlineReservePolicy {
    static RESOLVED: std::sync::OnceLock<AbvOnlineReservePolicy> = std::sync::OnceLock::new();
    if let Some(policy) = ABV_ONLINE_RESERVE_OVERRIDE.with(std::cell::Cell::get) {
        return policy;
    }
    *RESOLVED.get_or_init(
        || match std::env::var("AXEYUM_ABV_ONLINE_RESERVE").as_deref() {
            Ok("off") => AbvOnlineReservePolicy::WholeBudget,
            _ => AbvOnlineReservePolicy::LadderReserve,
        },
    )
}

/// The budget handed to `abv-online-cdclt`: the remaining clock at `deadline`
/// less the array ladder's reserve, or the caller's whole budget under
/// [`AbvOnlineReservePolicy::WholeBudget`].
///
/// `deadline` is the dispatcher's **entry** deadline, so this route's slice and
/// the ladder's remainder come out of one clock rather than two — the same
/// property `cegar_probe_budget` keeps, and the reason a route that spends its
/// share cannot also spend the ladder's.
fn abv_online_probe_budget(config: &SolverConfig, deadline: Option<Instant>) -> SolverConfig {
    if abv_online_reserve_policy() == AbvOnlineReservePolicy::WholeBudget {
        return config.clone();
    }
    let remaining = deadline
        .map(|d| d.saturating_duration_since(Instant::now()))
        .or(config.timeout);
    ABV_ONLINE_SLICE.apply(config, remaining)
}

fn dispatch_abv_online(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    features: &Features,
    deadline: Option<Instant>,
    rec: &mut Recorder<'_>,
) -> Result<Option<CheckResult>, SolverError> {
    if features.has_function
        || features.has_int
        || features.has_real
        || features.has_non_bool_bv_array
        || features.has_uninterpreted_sort
        || features.has_datatype
    {
        return Ok(None);
    }
    let online_config = abv_online_probe_budget(config, deadline);
    let mut online_arena = arena.clone();
    match crate::ufbv_online::check_qf_aufbv_online_cdclt(
        &mut online_arena,
        assertions,
        &online_config,
    ) {
        Ok(result @ (CheckResult::Sat(_) | CheckResult::Unsat)) => {
            with_recorder(rec, |t| t.record_result("abv-online-cdclt", &result));
            Ok(Some(result))
        }
        Ok(CheckResult::Unknown(reason)) => {
            with_recorder(rec, |t| {
                t.record_declined("abv-online-cdclt", DeclineReason::from_unknown(&reason));
            });
            Ok(None)
        }
        Err(SolverError::Unsupported(message)) => {
            with_recorder(rec, |t| {
                t.record_declined("abv-online-cdclt", unsupported_decline(&message));
            });
            Ok(None)
        }
        Err(error) => Err(error),
    }
}

fn dispatch_uf_routes(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    features: &Features,
    dispatch_deadline: Option<Instant>,
    rec: &mut Recorder<'_>,
) -> Result<Option<CheckResult>, SolverError> {
    if !features.has_function && !features.has_uninterpreted_sort {
        return Ok(None);
    }
    // The pre-LIA UF probe and integer refuters already spent part of
    // this dispatch. Starting the UF ladder with the original duration
    // gives it that time again. Keep any narrower ownership slice too.
    let remaining;
    let config = if let Some(deadline) = dispatch_deadline {
        let Some(left) = config_with_remaining_timeout(config, Some(deadline)) else {
            let result = CheckResult::Unknown(timeout_reason("dispatch timeout before UF routes"));
            with_recorder(rec, |t| t.record_result("uf-routes", &result));
            return Ok(Some(result));
        };
        remaining = left;
        if config.timeout.is_some() && config.timeout < remaining.timeout {
            config
        } else {
            &remaining
        }
    } else {
        config
    };
    if let Some(result) = dispatch_uf_pigeonhole(arena, assertions, rec) {
        return Ok(Some(result));
    }
    dispatch_uf_fast_paths(arena, assertions, config, features, rec)
}

fn dispatch_uf_pigeonhole(
    arena: &TermArena,
    assertions: &[TermId],
    rec: &mut Recorder<'_>,
) -> Option<CheckResult> {
    crate::ufbv_finite::finite_domain_pigeonhole_refutation(arena, assertions)?;
    with_recorder(rec, |t| {
        t.record_decided("uf-finite-domain-pigeonhole", Verdict::Unsat);
    });
    Some(CheckResult::Unsat)
}

/// The two CAS refutation routes (ADR-0386), tried immediately after
/// `term-identity-refuter` and before any theory engine runs.
///
/// Both are exact, deterministic, and bounded by node/monomial ceilings rather
/// than a clock, and both hand their certificate to the independent checker in
/// [`crate::cas_certificate`] before returning — so they are cheap enough to sit
/// on the fast path and cannot return an unchecked `unsat`.
///
/// Declines are recorded, not silent, but **only when the route actually had a
/// candidate shape to work on** ([`CasOutcome::NoCandidate`] records nothing).
/// That keeps the trail diagnosable exactly where diagnosis is wanted — the past
/// bug this discipline comes from is the one documented on
/// [`record_nia_decline`], where an undecided `QF_NIA` query's trace showed only
/// `int-blast-ladder` — without appending two entries to the trace of every
/// unrelated query.
fn dispatch_cas_refuters(
    arena: &TermArena,
    assertions: &[TermId],
    features: &Features,
    rec: &mut Recorder<'_>,
) -> Option<CheckResult> {
    // Polynomial normalization only has purchase on integer/real arithmetic; a
    // pure Bool/BV/string query never enters, so the fast path pays one check.
    if !(features.has_int || features.has_real) {
        return None;
    }
    match crate::cas_poly::cas_identity_refutation(arena, assertions) {
        CasOutcome::Refuted(_) => {
            with_recorder(rec, |t| {
                t.record_decided("cas-identity-refuter", Verdict::Unsat);
            });
            return Some(CheckResult::Unsat);
        }
        CasOutcome::NoCandidate => {}
        CasOutcome::NotRefuted(why) => {
            record_cas_decline(
                rec,
                "cas-identity-refuter",
                DeclineReason::Incomplete(incomplete_reason(why)),
            );
        }
        CasOutcome::VerifierRejected => {
            record_cas_decline(
                rec,
                "cas-identity-refuter",
                DeclineReason::VerifierRejected(VerifierRejected::CasNormalFormDisagreement),
            );
        }
    }
    match crate::cas_poly::cas_int_units_refutation(arena, assertions) {
        CasOutcome::Refuted(_) => {
            with_recorder(rec, |t| {
                t.record_decided("cas-int-units", Verdict::Unsat);
            });
            Some(CheckResult::Unsat)
        }
        CasOutcome::NoCandidate => None,
        CasOutcome::NotRefuted(why) => {
            record_cas_decline(
                rec,
                "cas-int-units",
                DeclineReason::Incomplete(incomplete_reason(why)),
            );
            None
        }
        CasOutcome::VerifierRejected => {
            record_cas_decline(
                rec,
                "cas-int-units",
                DeclineReason::VerifierRejected(VerifierRejected::CasDivisibilityCertificateFailed),
            );
            None
        }
    }
}

/// The multivariate ideal / positivity refuter (ADR-0387).
///
/// Unlike the two ADR-0386 routes this one does **not** sit on the fast
/// pre-theory path. It computes a Gröbner basis, which costs milliseconds where
/// those routes cost microseconds, and it was measured taking over queries that
/// `nra-real-root` and `int-real-relax` already decide **faster** — `x + y = 3
/// ∧ x·y = 5` over `Real` was 0.96 ms via `nra-real-root` and 3.96 ms through
/// this route. So it is placed where those engines have already declined: after
/// `nra-real-root` on the real branch, and after `nia-bounded-blast` on the
/// nonlinear-integer tail, immediately before the width ladder whose answer on
/// these shapes is "no model within the bounded integer width", i.e. `unknown`.
///
/// The placement is the whole of the performance story: a query the existing
/// engines decide never reaches this route, and a query that reaches it was
/// going to be `unknown`.
fn dispatch_cas_ideal(
    arena: &TermArena,
    assertions: &[TermId],
    rec: &mut Recorder<'_>,
) -> Option<CheckResult> {
    match crate::cas_poly::cas_ideal_refutation(arena, assertions) {
        CasOutcome::Refuted(_) => {
            with_recorder(rec, |t| {
                t.record_decided("cas-ideal-refuter", Verdict::Unsat);
            });
            Some(CheckResult::Unsat)
        }
        CasOutcome::NoCandidate => None,
        CasOutcome::NotRefuted(why) => {
            record_cas_decline(
                rec,
                "cas-ideal-refuter",
                DeclineReason::Incomplete(incomplete_reason(why)),
            );
            None
        }
        CasOutcome::VerifierRejected => {
            record_cas_decline(
                rec,
                "cas-ideal-refuter",
                DeclineReason::VerifierRejected(VerifierRejected::CasIdealCombinationFailed),
            );
            None
        }
    }
}

/// An [`UnknownReason`] carrying a CAS route's decline text.
fn incomplete_reason(detail: &str) -> UnknownReason {
    UnknownReason {
        kind: UnknownKind::Incomplete,
        detail: detail.to_owned(),
    }
}

/// Records a CAS route decline. Telemetry only — `rec` never participates in a
/// branch, so the verdict is independent of it.
fn record_cas_decline(rec: &mut Recorder<'_>, route: &'static str, reason: DeclineReason) {
    with_recorder(rec, |t| t.record_declined(route, reason));
}

/// Records that a `QF_NIA` route declined, with the reason the route reported.
///
/// Before this hook existed the three nonlinear-integer routes (`nia-square`,
/// `nia-linearize`, `nia-bounded-blast`) declined **silently**: a route trace on
/// an undecided `QF_NIA` query showed only `int-blast-ladder`, so diagnosing why the
/// query was never refuted took a dedicated route-tracing pass. Telemetry only —
/// `rec` never participates in a branch, so the verdict is unchanged.
fn record_nia_decline(rec: &mut Recorder<'_>, route: &'static str, why: Option<DeclineReason>) {
    let reason = why.unwrap_or(DeclineReason::NotApplicable);
    with_recorder(rec, |t| t.record_declined(route, reason));
}

/// The share of the caller's wall clock the real-relaxation refuter
/// (`int_real_relax::refute_int_via_real_relaxation`) is asked to stay inside:
/// **one sixth**, leaving the remaining five sixths for the nonlinear routes that
/// follow it. `None` (an unbounded caller budget) stays `None` — this only ever
/// divides an existing budget, never invents one.
const INT_REAL_RELAX_BUDGET_SHARE: u32 = 6;

/// The real-relaxation refuter's slice: one sixth of the caller's clock.
const INT_REAL_RELAX_SLICE: LadderSlice =
    LadderSlice::fraction("int-real-relax", INT_REAL_RELAX_BUDGET_SHARE);

/// `config` with the real-relaxation refuter's budget share applied.
///
/// **Behaviour change, 2026-09-08.** This used to return the caller's config
/// UNCHANGED — the full, unshrunk timeout — whenever `timeout / 6` rounded to
/// zero, so the sharing policy inverted itself at exactly the small-budget end
/// where starvation matters most (recorded as a FINDING against
/// `INT_REAL_RELAX_BUDGET_SHARE` in [`crate::config_registry`]). It now clamps
/// to [`MIN_LADDER_SLICE`], which differs from the old behaviour only for
/// budgets under 6 ms.
fn int_real_relax_budget(config: &SolverConfig) -> SolverConfig {
    INT_REAL_RELAX_SLICE.apply(config, config.timeout)
}

/// **The nonlinear-integer tail's rung ORDER** (ADR-2106), stated as a table
/// rather than as the sequence of statements in one function body.
///
/// # Why this module exists
///
/// Phase 4 of the dispatch-and-instrumentation plan asks for one thing: for a
/// feature class where the ledger shows one route deciding a large majority of
/// what gets decided while a different route is tried first, the ladder's order
/// for that class should come from the table rather than from the order someone
/// wrote the `if let` blocks in.
///
/// `QF_NIA` / `Int` is that class, measured on 199 pinned Tier 1 rows
/// (`bench-results/ledger/t1-QF_NIA-db31113fa.tsv`, ADR-2102's ledger):
///
/// | rung | decides | of attempts | rate | median winning clock |
/// |---|---:|---:|---:|---:|
/// | `int-blast-ladder` | 65 | 177 | 0.367 | 339 ms |
/// | `nia-linearize` | 19 | 198 | 0.096 | 788 ms |
/// | `cas-ideal-refuter` | 0 | 115 | 0.000 | 0 ms |
/// | `nia-bounded-blast` | 0 | 179 | 0.000 | 0 ms |
/// | `nia-square` | 0 | 199 | 0.000 | 0 ms |
/// | `int-real-relax` | 0 | 198 | 0.000 | 4,020 ms |
///
/// The two rungs that decide anything on this class are LAST and THIRD in the
/// hand order, and the rung that decided nothing in 198 attempts
/// (`int-real-relax`) is SECOND and costs a median of four seconds. Summed over
/// the 65 files `int-blast-ladder` decided, the rungs above it inside this
/// window spent **628,792 ms — 9,674 ms per file** of a 24,000 ms budget.
///
/// # What this is worth, stated before the change rather than after
///
/// **A time saving, not a gain.** The 628,792 ms is spent on files that already
/// decide; reordering makes them decide sooner, it cannot make them decide. The
/// ceiling in FILES — undecided rows where `int-blast-ladder` was never reached
/// or got less than its median winning clock, minus the rows whose refusal is
/// not a clock at all — is **3 of 115 undecided rows**. 42 of the 47 rows the
/// raw test flags declined with `estimated 130191180 CNF clauses before
/// lowering exceeds budget 64000000`, a CNF-SIZE refusal that renders through
/// the same `DeclineReason::Budget` word as a clock expiry (ADR-2060's defect in
/// miniature), and two more are a bounded-width refusal. Neither is bought with
/// seconds. `bench-results/derived-order-20260915/` carries the per-row list.
///
/// # Why a table and not a reordered function body
///
/// Because the A/B needs both arms out of ONE binary. Two binaries cannot be
/// interleaved per file against the same ambient load, and this repository has
/// measured the same binary scoring 77, 79 and 85 on one division in one day
/// from load alone. So the hand order stays as [`HAND`], the derived order is
/// [`DERIVED`], and `AXEYUM_LADDER_ORDER` selects between them.
///
/// # The one behavioural subtlety
///
/// In the hand order `int-blast-ladder` is the TAIL: its result is returned
/// whatever it is, so its `Unknown` is the tail's answer. A reorder that moves
/// it off the bottom must not silently promote its `Unknown` to the query's
/// verdict. [`super::dispatch_nonlinear_int_tail`] therefore treats a rung's
/// `Unknown` as a decline and RETAINS `int-blast-ladder`'s as the fallback,
/// returning it only when every rung has run. Under [`HAND`] that is
/// byte-identical to the old control flow — same verdict, same reason string —
/// which is what makes the A/B's control arm a real control.
pub(crate) mod int_tail_order {
    /// One reorderable rung of the nonlinear-integer tail.
    ///
    /// An enum and not a `&'static str` for the same reason
    /// [`super::route_ownership::DispatchRoute`] is one: [`Self::label`] is the
    /// only place the trail vocabulary is spelled, and [`Self::ALL`] plus the
    /// exhaustive `match`es mean a rung added to the tail without a position in
    /// both orders does not compile.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
    pub(crate) enum IntTailRoute {
        /// Single-variable integer square constraint (`x*x ⋈ c`), exact.
        NiaSquare,
        /// Real-relaxation refutation: integer solutions ⊆ real solutions.
        IntRealRelax,
        /// Product/sign-lemma abstraction plus Euclidean `div`/`mod`
        /// linearization over the integer DPLL(T).
        NiaLinearize,
        /// Exact blast at a box-covering width, gated on an all-bounded proof.
        NiaBoundedBlast,
        /// The CAS ideal-membership refuter.
        CasIdeal,
        /// The bounded integer bit-blast WIDTH ladder — the hand order's tail.
        IntBlastLadder,
    }

    impl IntTailRoute {
        /// Every rung, for tests that derive their population from the
        /// authority rather than carrying a list of their own.
        ///
        /// Test-only, like [`super::route_ownership::DispatchRoute::ALL`]: at
        /// run time the order tables ARE the population, and a second list with
        /// no consumer is the un-failable-checker shape one level down.
        #[cfg(test)]
        pub(crate) const ALL: &'static [Self] = &[
            Self::NiaSquare,
            Self::IntRealRelax,
            Self::NiaLinearize,
            Self::NiaBoundedBlast,
            Self::CasIdeal,
            Self::IntBlastLadder,
        ];

        /// The route-trail label. **Byte-identical to the string literals these
        /// rungs recorded before ADR-2106**, because every committed census,
        /// board, ledger sweep and suite reads them.
        pub(crate) const fn label(self) -> &'static str {
            match self {
                Self::NiaSquare => "nia-square",
                Self::IntRealRelax => "int-real-relax",
                Self::NiaLinearize => "nia-linearize",
                Self::NiaBoundedBlast => "nia-bounded-blast",
                Self::CasIdeal => "cas-ideal-refuter",
                Self::IntBlastLadder => "int-blast-ladder",
            }
        }

        /// The deadline message the hand order checked immediately AFTER this
        /// rung, or `None` where it checked nothing there.
        ///
        /// Attaching the check to the rung it FOLLOWED, rather than to a fixed
        /// position, is what keeps [`HAND`] byte-identical: run the rungs in
        /// hand order and the three checks land at exactly the three points
        /// they landed at before, carrying exactly the three strings they
        /// carried. Under a reorder the message travels with its rung, so it
        /// keeps naming the work that actually just happened — a fixed-position
        /// message would start lying about which route ate the clock, which is
        /// the ADR-2060 failure shape.
        ///
        /// One inherited oddity, kept rather than quietly fixed: the message
        /// after [`Self::CasIdeal`] names the *bounded integer blast*, which is
        /// the rung before it. That mismatch predates this module. Correcting
        /// the string here would move bytes in a control arm that exists to be
        /// byte-identical, so it is recorded and left.
        pub(crate) const fn deadline_note(self) -> Option<&'static str> {
            match self {
                Self::NiaSquare | Self::NiaBoundedBlast | Self::IntBlastLadder => None,
                Self::IntRealRelax => {
                    Some("auto-dispatch timeout after nonlinear integer real relaxation")
                }
                Self::NiaLinearize => {
                    Some("auto-dispatch timeout after nonlinear integer linearization")
                }
                Self::CasIdeal => Some("auto-dispatch timeout after exact bounded integer blast"),
            }
        }
    }

    /// The order the source shipped before ADR-2106, retained as the A/B's
    /// control arm and as the record of what the derived order is derived
    /// AGAINST.
    pub(crate) const HAND: [IntTailRoute; 6] = [
        IntTailRoute::NiaSquare,
        IntTailRoute::IntRealRelax,
        IntTailRoute::NiaLinearize,
        IntTailRoute::NiaBoundedBlast,
        IntTailRoute::CasIdeal,
        IntTailRoute::IntBlastLadder,
    ];

    /// The order `bench-results/derived-order-20260915/derive.py` computed from
    /// the ledger: (decision rate descending, median elapsed ascending, name
    /// ascending — a total order, so the computation is deterministic).
    ///
    /// `derived_order_matches_the_committed_ledger_derivation` re-reads the
    /// committed `derived-order.tsv` and checks this array against it, so this
    /// literal cannot drift from the data it claims to come from.
    pub(crate) const DERIVED: [IntTailRoute; 6] = [
        IntTailRoute::IntBlastLadder,
        IntTailRoute::NiaLinearize,
        IntTailRoute::CasIdeal,
        IntTailRoute::NiaBoundedBlast,
        IntTailRoute::NiaSquare,
        IntTailRoute::IntRealRelax,
    ];

    /// **The shipped order**, with nothing set in the environment.
    ///
    /// One named constant, so the ship decision is one edit: ADR-2106's rule is
    /// that a derived order ships only with 0 stable losses, and lands pointing
    /// at [`HAND`] otherwise with the measurement published.
    ///
    /// # It points at [`HAND`], and the measurement that decided that
    ///
    /// The plan's ordering key is "(decision rate, then median elapsed)". It
    /// does not say WHOSE elapsed, and the two readings are not close on this
    /// class. Measured over the same 199 ledger rows the order was derived
    /// from (`bench-results/derived-order-20260915/cost-when-declining.py`):
    ///
    /// | rung | wins | losses | median WIN | median LOSS | p90 LOSS |
    /// |---|---:|---:|---:|---:|---:|
    /// | `nia-square` | 0 | 199 | — | 0 ms | 0 ms |
    /// | `int-real-relax` | 0 | 198 | — | 4,020 ms | 4,195 ms |
    /// | `nia-linearize` | 19 | 179 | 788 ms | 6,680 ms | 6,959 ms |
    /// | `nia-bounded-blast` | 0 | 179 | — | 0 ms | 8 ms |
    /// | `cas-ideal-refuter` | 0 | 115 | — | 0 ms | 1 ms |
    /// | `int-blast-ladder` | 65 | 112 | **339 ms** | **12,566 ms** | 14,297 ms |
    ///
    /// [`DERIVED`] promotes `int-blast-ladder` from the ladder's TAIL to its
    /// HEAD on a 339 ms median winning clock. On the 112 attempts of 177 where
    /// it does not decide it costs **12,566 ms median, 23,189 ms at worst** —
    /// and at the head that is paid out of every rung below it, on exactly the
    /// population that still needs one. Its position at the tail is not an
    /// oversight; it is what makes it the rung that soaks up the remainder.
    ///
    /// This is not a prediction. Five committed capability fixtures in
    /// `hypothesis_min::tests` go red under [`DERIVED`] at their own 2 s budget
    /// — the minimiser's small nonlinear-integer subsets stop being refuted
    /// because `nia-linearize` and `int-real-relax` no longer get the clock —
    /// and every one of them passes under [`HAND`]. A fixture is not weakened
    /// to let a lever ship.
    ///
    /// So the key as the plan states it is **under-specified**, and applied
    /// literally to this class it produces an order the existing suite refutes
    /// before any A/B runs. [`DERIVED`] is retained, exactly as derived, as the
    /// A/B's treatment arm and as the record of what the key yields.
    pub(crate) const SHIPPED: &[IntTailRoute; 6] = &HAND;
}

use int_tail_order::IntTailRoute;

/// The environment variable that selects the nonlinear-integer tail's rung
/// order (ADR-2106). `derived` / `hand`; anything else, including unset, is
/// [`int_tail_order::SHIPPED`].
const LADDER_ORDER_ENV: &str = "AXEYUM_LADDER_ORDER";

/// [`LADDER_ORDER_ENV`]'s value, read once per process.
fn int_tail_order() -> &'static [IntTailRoute; 6] {
    static ORDER: std::sync::OnceLock<&'static [IntTailRoute; 6]> = std::sync::OnceLock::new();
    ORDER.get_or_init(|| parse_ladder_order(std::env::var(LADDER_ORDER_ENV).ok().as_deref()))
}

/// Parses [`LADDER_ORDER_ENV`]'s spelling, split out so the policy is testable
/// **without touching process environment** — a test that only passes under an
/// ambient variable is a gate on one shell.
///
/// Unset keeps the shipped order byte for byte, which is `config_lever`'s
/// standing contract. A value nobody recognises ALSO keeps it, deliberately: a
/// typo must never select an arm nobody chose, which is the
/// `AXEYUM_ZERO_INST_SKELETON` trap ADR-2103 names.
fn parse_ladder_order(raw: Option<&str>) -> &'static [IntTailRoute; 6] {
    match raw.map(str::trim) {
        Some("hand") => &int_tail_order::HAND,
        Some("derived") => &int_tail_order::DERIVED,
        _ => int_tail_order::SHIPPED,
    }
}

/// Runs one rung of the nonlinear-integer tail.
///
/// `Ok(Some(verdict))` decides the query. `Ok(None)` is a decline and the tail
/// continues. A rung's `Unknown` is a decline here — see `fallback`.
///
/// `fallback` retains [`IntTailRoute::IntBlastLadder`]'s `Unknown`, which in the
/// hand order WAS the tail's answer. Without this the reorder would either drop
/// that reason (returning a manufactured `unknown` that says strictly less) or
/// promote it to a verdict from the middle of the ladder. Neither is what the
/// hand order did, and the control arm has to be what the hand order did.
fn run_int_tail_rung(
    route: IntTailRoute,
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    deadline: Option<Instant>,
    rec: &mut Recorder<'_>,
    fallback: &mut Option<CheckResult>,
) -> Result<Option<CheckResult>, SolverError> {
    match route {
        // Single-variable integer SQUARE constraint (`x*x ⋈ c`, constant `c`): an
        // exact, bounded NIA decision. The bounded bit-blast width ladder and the
        // real relaxation both only ever report `Unknown` for a non-perfect-square
        // equality (`x*x = 2` ⇒ should be Unsat). This pass fires *only* when the
        // whole query is exactly one such square constraint over one `Int` variable
        // and an integer constant — every other shape (`x*y`, `x*x*x`, `x*x + x =
        // c`, `x*x = y`, a Real square, or any extra assertion constraining `x`)
        // declines (`None`) and is left to the engines below. Every `Sat` it returns
        // is replay-checked against the original assertion, and its `Unsat` is exact
        // by the perfect-square / sign analysis, so it can never produce a wrong
        // verdict; strictly additive (`Unknown` → decision).
        IntTailRoute::NiaSquare => {
            let mut why = None;
            if let Some(result) = crate::nia_square::decide_int_square_constraint_explained(
                arena, assertions, &mut why,
            )? {
                with_recorder(rec, |t| t.record_result(route.label(), &result));
                return Ok(Some(result));
            }
            record_nia_decline(rec, route.label(), why);
            Ok(None)
        }
        // Real-relaxation refutation (G3): the integers are a subset of the reals,
        // so an integer query has *no model* whenever its faithful real relaxation
        // has none. Integer-nonlinear goals that are unsat for sign reasons (`x*x <
        // 0`, `x*x + 1 <= 0`) — and, with commutative-operand canonicalization,
        // commutativity goals like `a*b ≠ b*a` (both products relax to the *same*
        // real term, so the disequality becomes `p ≠ p`, i.e. `false`) — are refuted
        // by the NRA layer over that relaxation, which the bounded bit-blast width
        // ladder only ever reports as `Unknown` (and, for the multiplier-equivalence
        // shape, only after a slow per-width blast). The relaxation maps every `Int`
        // var/const/op faithfully onto the reals; `unsat` of it transfers soundly to
        // the integer query (integer solutions ⊆ real solutions), and it *only* ever
        // returns `Unsat` (a real model need not be integral) — returning `false`
        // for sat/unknown, which then fall to the ladder. So running it before the
        // ladder is sound and changes nothing for the sat cases (`x*x = 4`, …) the
        // ladder still decides; it only fast-paths (and avoids hanging on) the
        // real-refutable cases. The relaxation runs on a clone of the arena and
        // never leaks a symbol or term back.
        //
        // BUDGET SHARE. This refuter is a *fast path*, not the decider of record —
        // when it declines, `check_with_nia` is the route that can actually decide
        // the query, and it needs wall clock to do it. Handing the refuter the
        // caller's whole `config.timeout` means a declining file spends 100% of its
        // budget here and `check_with_nia` is never entered at all; that is what it
        // did on 9 of the 12 `QF_NIA` parity files measured at the standard 24 s
        // budget. One sixth is what the probe lane measured as the point where the
        // refuter still lands its `unsat`s and the tail gets a usable remainder.
        //
        // ADR-0377 makes this a share of the caller's REMAINING absolute deadline,
        // not a fresh allowance. The NRA/CAD inner loops poll the same deadline;
        // after a decline the boundary check below prevents a subsequent route from
        // resetting the clock. ADR-2106 changes this rung's POSITION and not its
        // share: `INT_REAL_RELAX_BUDGET_SHARE` is still one sixth, now of whatever
        // remains where the rung sits.
        IntTailRoute::IntRealRelax => {
            let remaining_config = config_with_remaining_deadline(config, deadline);
            let relax_config = int_real_relax_budget(&remaining_config);
            let mut relax_why = None;
            if crate::int_real_relax::refute_int_via_real_relaxation(
                arena,
                assertions,
                &relax_config,
                &mut relax_why,
            )? {
                with_recorder(rec, |t| t.record_decided(route.label(), Verdict::Unsat));
                return Ok(Some(CheckResult::Unsat));
            }
            // Recorded on the DECLINE too. A trace attempt's `elapsed` runs from the
            // previous recorded attempt, so without this row every second this route
            // spends is charged to the rung after it — measured at 4.04 s of the
            // 10.73 s `nia-linearize` was credited with on `QF_NIA` file 34,
            // 2026-09-08.
            record_nia_decline(rec, route.label(), relax_why);
            Ok(None)
        }
        // **Integer nonlinear decider** (Phase E first slice): linearize
        // variable-divisor `div`/`mod` into their `≠0`-guarded Euclidean form,
        // abstract each integer product with valid sign/zero lemmas, and solve over
        // the integer DPLL(T). In the hand order this runs *before* the width ladder
        // so a case like `div.03` (`n>0 ∧ x≥n ∧ (div x n)<1`, unsat over ℤ but sat
        // over ℝ) decides by linearization rather than blowing up the bounded blast.
        // Strictly additive: `unsat` transfers soundly from the relaxation, `sat` is
        // accepted only after replay against the original, and it declines (`None`)
        // on everything else — so it is order-independent for SOUNDNESS, and the
        // ordering question is which of the two gets the clock first.
        IntTailRoute::NiaLinearize => {
            let mut why = None;
            let nia_config = config_with_remaining_deadline(config, deadline);
            if let Some(result) =
                crate::nia_linearize::check_with_nia(arena, assertions, &nia_config, &mut why)?
            {
                with_recorder(rec, |t| t.record_result(route.label(), &result));
                return Ok(Some(result));
            }
            record_nia_decline(rec, route.label(), why);
            Ok(None)
        }
        // **Bound-aware EXACT int-blast** (closes the QF_NIA UNSAT blind spot):
        // when every free `Int` variable is provably confined to a finite box,
        // blasting at a box-covering width is EXACT, so a bit-vector `Unsat` is a
        // genuine integer `Unsat` — the one thing the width ladder never trusts.
        // Gated on the all-bounded proof; see `decide_bounded_int_blast`.
        IntTailRoute::NiaBoundedBlast => {
            let mut why = None;
            let bounded_config = config_with_remaining_deadline(config, deadline);
            if let Some(result) =
                decide_bounded_int_blast_explained(arena, assertions, &bounded_config, &mut why)?
            {
                with_recorder(rec, |t| t.record_result(route.label(), &result));
                return Ok(Some(result));
            }
            record_nia_decline(rec, route.label(), why);
            Ok(None)
        }
        // The last EXACT route in the hand order before the width ladder, whose
        // answer on an unbounded nonlinear system is "no model within the bounded
        // integer width 32", i.e. `unknown`. The ideal combination needs no box at
        // all. It records its own trail entries (`dispatch_cas_ideal`), including
        // the two decline shapes, so nothing is recorded for it here.
        IntTailRoute::CasIdeal => Ok(dispatch_cas_ideal(arena, assertions, rec)),
        // The bounded integer bit-blast WIDTH ladder. In the hand order this is the
        // tail and its result is the tail's answer whatever it is; here its
        // `Unknown` is RETAINED as the fallback and the tail continues, so the two
        // orders agree on the verdict AND on its reason string.
        IntTailRoute::IntBlastLadder => {
            let ladder_config = config_with_remaining_deadline(config, deadline);
            let result = dispatch_int_blast_width_ladder(arena, assertions, &ladder_config)?;
            with_recorder(rec, |t| t.record_result(route.label(), &result));
            if matches!(result, CheckResult::Unknown(_)) {
                *fallback = Some(result);
                return Ok(None);
            }
            Ok(Some(result))
        }
    }
}

/// The pure-integer nonlinear tail of [`check_auto_dispatch`] (`features.has_int`
/// after the EUF/array fast paths).
///
/// The rung bodies are verbatim the inlined originals; ADR-2106 moved them
/// behind [`IntTailRoute`] so the ORDER is a table
/// ([`int_tail_order::HAND`] / [`int_tail_order::DERIVED`]) rather than the
/// sequence of statements, and both arms of an interleaved A/B come out of one
/// binary. `rec` only annotates the existing sites.
fn dispatch_nonlinear_int_tail(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    deadline: Option<Instant>,
    rec: &mut Recorder<'_>,
) -> Result<CheckResult, SolverError> {
    // `IntBlastLadder`'s `Unknown`, retained so the tail's answer is the same
    // sentence in both orders. `every_order_runs_every_rung_exactly_once` is
    // what makes this `Some` by the time the loop ends.
    let mut fallback: Option<CheckResult> = None;
    for &route in int_tail_order() {
        if let Some(result) = run_int_tail_rung(
            route,
            arena,
            assertions,
            config,
            deadline,
            rec,
            &mut fallback,
        )? {
            return Ok(result);
        }
        if let Some(note) = route.deadline_note()
            && past_deadline(deadline)
        {
            return Ok(CheckResult::Unknown(timeout_reason(note)));
        }
    }
    // Reached only if `IntBlastLadder` never ran, which no order permits — the
    // invariant is pinned by a test rather than left to this branch to notice.
    Ok(fallback.unwrap_or_else(|| {
        CheckResult::Unknown(timeout_reason(
            "nonlinear integer tail exhausted every rung without a verdict",
        ))
    }))
}

/// Array fast paths, tried before the eager read-over-write + Ackermann
/// composition. Returns `Some(verdict)` when one decides the query, else `None`.
fn dispatch_array_unsat_refuters(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<Option<CheckResult>, SolverError> {
    let deadline = array_refuter_deadline(config);
    if crate::abv::prove_unsat_by_symmetric_swap_chain_within(arena, assertions, deadline) {
        return Ok(Some(CheckResult::Unsat));
    }
    if let Some(cert) =
        crate::abv::const_array_default_mismatch_refutation_within(arena, assertions, deadline)
        && cert.recheck(arena, assertions)
    {
        return Ok(Some(CheckResult::Unsat));
    }
    if let Some(cert) =
        crate::abv::store_chain_readback_refutation_within(arena, assertions, deadline)
        && cert.recheck(arena, assertions)
    {
        return Ok(Some(CheckResult::Unsat));
    }
    if crate::abv::prove_unsat_by_two_store_same_target_split_within(arena, assertions, deadline)? {
        return Ok(Some(CheckResult::Unsat));
    }
    if let Some(cert) = crate::array_finite::bool_array_read_collapse_refutation(arena, assertions)
        && cert.recheck(arena, assertions)
    {
        return Ok(Some(CheckResult::Unsat));
    }
    if past_deadline(deadline) {
        return Ok(None);
    }
    // Array extensionality as congruence: `a = b ⇒ select(a, i) = select(b, i)`.
    // `prove_unsat_by_congruence` treats `select`/`store` as uninterpreted, so it
    // soundly refutes extensionality conflicts (e.g. `a = b ∧ select(a,i) ≠
    // select(b,i)`) — including **wide-index array equality** the eager array
    // elimination rejects outright. Congruence is valid for arrays, so this only
    // ever fast-paths a correct `unsat`; otherwise it falls through.
    if crate::euf_egraph::prove_unsat_by_congruence(arena, assertions).is_some() {
        return Ok(Some(CheckResult::Unsat));
    }
    Ok(None)
}

fn array_refuter_deadline(config: &SolverConfig) -> Option<Instant> {
    const TIMED_ARRAY_REFUTER_SLICE: Duration = Duration::from_millis(250);
    config.timeout.and_then(|timeout| {
        let slice = timeout.min(TIMED_ARRAY_REFUTER_SLICE);
        Instant::now().checked_add(slice)
    })
}

fn dispatch_array_fast_paths(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    features: &Features,
) -> Result<Option<CheckResult>, SolverError> {
    // Scalar arithmetic-array routes: non-BV arrays whose scalar abstraction is
    // Bool/linear-arithmetic (QF_ALIA, and since ADR-1960 the Real and mixed
    // `QF_ALIRA` element sorts the LIRA backend already decided) or
    // Bool/linear-Int+UF (QF_AUFLIA) reuse the lazy ROW/extensionality CEGAR
    // with the matching scalar backend. Other non-BV mixes still decline
    // explicitly below.
    if features.has_non_bv_array && scalar_alia_auflia_arrays_supported(features) {
        let result = if features.has_function {
            crate::abv::check_qf_auflia_lazy_row(arena, assertions, config)
        } else {
            crate::abv::check_qf_alia_lazy_row(arena, assertions, config)
        };
        return match result {
            Ok(result) => Ok(Some(result)),
            Err(SolverError::Unsupported(_)) => Ok(None),
            Err(error) => Err(error),
        };
    }
    // Pure declared-sort arrays (`QF_AX`): after select/store abstraction the
    // scalar side is Bool + equality over uninterpreted carrier tokens. Reuse
    // the same lazy ROW/extensionality CEGAR with the replaying EUF backend.
    if features.has_non_bv_array && scalar_qf_ax_declared_arrays_supported(features) {
        return match crate::abv::check_qf_ax_declared_sort_lazy_row(arena, assertions, config) {
            Ok(result) => Ok(Some(result)),
            Err(SolverError::Unsupported(_)) => Ok(None),
            Err(error) => Err(error),
        };
    }
    // Pure `QF_ABV` (no int/real/UF): the lazy read-over-write (ROW) path, which
    // delegates to the eager elimination for the cases it accepts and decides the
    // wide-index store shapes it refuses (`dispatch_pure_qf_abv`).
    if !features.has_int && !features.has_real && !features.has_function {
        return dispatch_pure_qf_abv(arena, assertions, config);
    }
    Ok(None)
}

/// Whether the scalar-array lazy ROW/extensionality route admits this query.
///
/// **`!features.has_real` used to be the first clause, and it was stale
/// conservatism rather than a soundness fence** (ADR-1960, gate 3 of 3). It was
/// introduced by `c093fa911` together with the route itself, in a checkpoint
/// commit whose whole message is `feat(solver): checkpoint dominance audit and
/// ABV array certs`; no ADR, commit message, or comment anywhere in the tree
/// ever argued for it, and `git blame` shows it was never edited afterwards.
///
/// Three things make it stale rather than load-bearing:
///
/// * The scalar backend behind it is not integer-only. `check_qf_alia_lazy_row`
///   runs [`crate::dpll_lia::check_with_arith_dpll`], whose own documentation is
///   "integer, real, or combined `QF_LIRA`" — it has had exact-rational simplex
///   since long before this clause was written.
/// * The CEGAR engine is element-sort-agnostic: `RowCtx::resolve_select` reads
///   `element_sort` out of `Sort::array_sorts()` and declares a fresh symbol at
///   that sort. Nothing in it branches on `Int`.
/// * The soundness argument does not mention element sorts at all, because it
///   does not depend on one. The abstraction is a *relaxation*, so its `unsat`
///   transfers to the original; every `sat` is projected back to array values
///   and **replayed against the original assertions** with the ground evaluator,
///   which has a `Sort::Real` case. A replay failure is a decline, never a
///   verdict.
///
/// The clauses that remain are capability statements about routes that do not
/// exist: bit-vector/float elements belong to the `QF_ABV` arm above,
/// uninterpreted carriers to the `QF_AX` arm, and datatypes to neither.
fn scalar_alia_auflia_arrays_supported(features: &Features) -> bool {
    !features.has_bv_or_float && !features.has_uninterpreted_sort && !features.has_datatype
}

fn scalar_qf_ax_declared_arrays_supported(features: &Features) -> bool {
    !features.has_real
        && !features.has_int
        && !features.has_bv_or_float
        && !features.has_function
        && features.has_uninterpreted_sort
        && !features.has_datatype
}

/// Pure `QF_ABV` dispatch via the lazy read-over-write (ROW) path (P2.2). It
/// delegates to the eager elimination + lazy select-congruence whenever that path
/// accepts the query (so every case the eager path already decides is unchanged),
/// and otherwise — the canonical refused case being a *wide-index array equality
/// involving a store*, `b = store(a, i, v)`, which bounded extensionality declines
/// above its index cap — adds the ROW axiom on demand (CEGAR) to decide it without
/// enumerating index equalities. Its `sat` is replay-checked against the originals
/// and its `unsat` transfers from the relaxation, so it never returns a wrong
/// verdict; an unmodelled shape degrades to `unknown` (returned as `None`) and the
/// caller falls through to the eager composition.
fn dispatch_pure_qf_abv(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<Option<CheckResult>, SolverError> {
    // One backend and one WARM bit-blaster for the whole query. The lazy-ROW
    // CEGAR loop only ever appends lemmas, so round n+1 reuses round n's
    // lowering and CNF instead of re-blasting the abstraction from scratch
    // (roadmap item 1.1). `backend` stays live as the loop's fallback for any
    // round the warm engine refuses, so no verdict the cold form decides
    // becomes unreachable.
    let mut backend = SatBvBackend::new();
    match crate::abv::check_qf_abv_lazy_row_warm(&mut backend, arena, assertions, config)? {
        CheckResult::Sat(model) => Ok(Some(CheckResult::Sat(model))),
        CheckResult::Unsat => Ok(Some(CheckResult::Unsat)),
        CheckResult::Unknown(reason) if is_budget_unknown_kind(reason.kind) => {
            Ok(Some(CheckResult::Unknown(reason)))
        }
        CheckResult::Unknown(_) => Ok(None),
    }
}

/// Whether `deadline` (if set) has passed.
fn past_deadline(deadline: Option<Instant>) -> bool {
    crate::portfolio::stop_or_past_deadline(deadline)
}

// ===========================================================================
// Bounded EXACT integer bit-blast (closes the QF_NIA UNSAT blind spot).
// ===========================================================================
//
// The width ladder above is sound for `Sat` only: it never trusts a bit-vector
// `Unsat` for an integer query, because at a fixed width the bit-vector search
// missed any model living above `2^w`. This pass earns the right to trust a
// blast-`Unsat` by first PROVING the whole query lives in a finite integer box,
// then blasting at a width that encodes that box (and every intermediate value)
// EXACTLY — no wraparound is possible, so a bit-vector `Unsat` is a genuine
// integer `Unsat`.

/// A closed integer interval `[lo, hi]` (inclusive). Used to track provable
/// ranges of variables and subterms during the bound proof.
#[derive(Clone, Copy, Debug)]
struct IntInterval {
    lo: i128,
    hi: i128,
}

impl IntInterval {
    fn point(v: i128) -> Self {
        IntInterval { lo: v, hi: v }
    }

    /// The largest absolute value any member can take (for width sizing).
    fn max_abs(self) -> u128 {
        self.lo.unsigned_abs().max(self.hi.unsigned_abs())
    }
}

/// Saturating-checked interval addition; `None` on `i128` overflow (→ decline).
fn iv_add(a: IntInterval, b: IntInterval) -> Option<IntInterval> {
    Some(IntInterval {
        lo: a.lo.checked_add(b.lo)?,
        hi: a.hi.checked_add(b.hi)?,
    })
}

/// Checked interval subtraction (`a - b`); `None` on overflow.
fn iv_sub(a: IntInterval, b: IntInterval) -> Option<IntInterval> {
    Some(IntInterval {
        lo: a.lo.checked_sub(b.hi)?,
        hi: a.hi.checked_sub(b.lo)?,
    })
}

/// Checked interval negation.
fn iv_neg(a: IntInterval) -> Option<IntInterval> {
    Some(IntInterval {
        lo: a.hi.checked_neg()?,
        hi: a.lo.checked_neg()?,
    })
}

/// Checked interval multiplication: the product range is the min/max over the
/// four corner products. `None` on any `i128` overflow.
fn iv_mul(a: IntInterval, b: IntInterval) -> Option<IntInterval> {
    let corners = [
        a.lo.checked_mul(b.lo)?,
        a.lo.checked_mul(b.hi)?,
        a.hi.checked_mul(b.lo)?,
        a.hi.checked_mul(b.hi)?,
    ];
    let lo = *corners.iter().min().expect("four corners");
    let hi = *corners.iter().max().expect("four corners");
    Some(IntInterval { lo, hi })
}

/// Per-walk memo for [`interval_of_memo`], keyed on `TermId`.
///
/// Same shape and same reason as [`LinFormMemo`]: `interval_of` recurses into
/// BOTH children of `IntAdd`/`IntSub`/`IntMul`, so on a `let`-shared DAG the
/// call count is the number of root-to-leaf PATHS, and the `depth > 256` guard
/// bounds path length rather than path count (ADR-1940).
///
/// **Only valid while `bounds` is unchanged.** A symbol's interval is read from
/// `bounds`, so an entry computed under one bound map says nothing under
/// another; every construction site here creates a fresh memo after `bounds`
/// has reached its fixpoint.
#[derive(Default)]
struct IntervalMemo {
    map: HashMap<TermId, Option<IntInterval>>,
    /// Memo misses, i.e. nodes actually expanded. The falsifiable form of the
    /// performance claim — see [`LinFormMemo::expansions`].
    expansions: u64,
}

/// Evaluates the integer interval of `term` given known variable bounds in
/// `bounds`. Returns `None` (decline) for any construct whose range is not
/// computable here: an unbounded integer variable, a non-`Int`-arithmetic op
/// (`div`/`mod`/`abs`/comparisons/`ite`/uninterpreted), or an `i128` overflow.
/// `bv2nat` is the one bit-vector bridge admitted — its result is structurally in
/// `[0, 2^w)` (the `iand` desugaring path). Recognizing FEWER shapes is always
/// sound — it only declines.
///
/// Memoising wrapper over [`interval_of_uncached`]. A caller evaluating many
/// terms under ONE `bounds` map holds a single [`IntervalMemo`] so sharing
/// across terms is exploited too.
///
/// Cannot change an answer on any term the unmemoised walk could answer: the
/// interval of a term depends only on that term and on `bounds` (fixed for the
/// memo's lifetime), and the `depth > 256` guard is re-checked here BEFORE the
/// memo, so a too-deep occurrence still declines. The one behaviour that does
/// change is on a term of arithmetic height above 256, where the old walk
/// always declined for stack safety and this one may now answer from a subterm
/// cached at a shallower occurrence — an exact interval by the same
/// construction, so the exactness argument step 5 relies on is unchanged.
fn interval_of_memo(
    arena: &TermArena,
    term: TermId,
    bounds: &BTreeMap<SymbolId, IntInterval>,
    depth: u32,
    memo: &mut IntervalMemo,
) -> Option<IntInterval> {
    // Cap recursion so a pathologically deep term cannot blow the stack.
    if depth > 256 {
        return None;
    }
    if let Some(&hit) = memo.map.get(&term) {
        return hit;
    }
    memo.expansions += 1;
    let computed = interval_of_uncached(arena, term, bounds, depth, memo);
    memo.map.insert(term, computed);
    computed
}

/// The structural interval evaluation itself; every recursive call goes back
/// through [`interval_of_memo`].
fn interval_of_uncached(
    arena: &TermArena,
    term: TermId,
    bounds: &BTreeMap<SymbolId, IntInterval>,
    depth: u32,
    memo: &mut IntervalMemo,
) -> Option<IntInterval> {
    // A `WideIntConst` falls through to the `None` arm below: `IntInterval` is
    // an `i128` pair, a wider bound has no point in it, and saturating one would
    // be a WRONG bound rather than a coarse one (ADR-1702 slice 2).
    match arena.node(term) {
        TermNode::IntConst(value) => Some(IntInterval::point(*value)),
        TermNode::Symbol(sym) => {
            if arena.sort_of(term) == Sort::Int {
                bounds.get(sym).copied()
            } else {
                None
            }
        }
        TermNode::App { op, args } => {
            // Only the *total* linear/multiplicative integer arithmetic that the
            // exact bit-blast encoding preserves verbatim is interval-evaluated
            // here; `div`/`mod`/`abs` (and everything else) decline.
            let args = args.clone();
            match op {
                Op::IntAdd => iv_add(
                    interval_of_memo(arena, args[0], bounds, depth + 1, memo)?,
                    interval_of_memo(arena, args[1], bounds, depth + 1, memo)?,
                ),
                Op::IntSub => iv_sub(
                    interval_of_memo(arena, args[0], bounds, depth + 1, memo)?,
                    interval_of_memo(arena, args[1], bounds, depth + 1, memo)?,
                ),
                Op::IntNeg => iv_neg(interval_of_memo(arena, args[0], bounds, depth + 1, memo)?),
                Op::IntMul => iv_mul(
                    interval_of_memo(arena, args[0], bounds, depth + 1, memo)?,
                    interval_of_memo(arena, args[1], bounds, depth + 1, memo)?,
                ),
                // `(bv2nat x)` of a width-`w` bit-vector is ALWAYS the unsigned
                // value in `[0, 2^w - 1]`, independent of `x`'s structure. This is
                // the integer bridge behind the SMT-LIB `((_ iand k) a b)`
                // desugaring `bv2nat(bvand(int2bv k a, int2bv k b))`, whose value is
                // structurally in `[0, 2^k)`. Recognizing this exact interval lets
                // the finite-box proof cover an `iand`-bearing query. Decline (sound)
                // if the width does not fit `i128` (`w >= 127` ⇒ `2^w` overflows).
                Op::Bv2Nat => {
                    let inner = *args.first()?;
                    let Sort::BitVec(w) = arena.sort_of(inner) else {
                        return None;
                    };
                    if w >= 127 {
                        return None;
                    }
                    let hi = (1i128 << w).checked_sub(1)?;
                    Some(IntInterval { lo: 0, hi })
                }
                // `int.pow2(x)` on a bounded exponent has an EXACTLY computable
                // interval under cvc5's total semantics (`2^x` for `x ≥ 0`, `0` for
                // `x < 0`): `pow2` is `0` for negative `x` and monotone increasing
                // for `x ≥ 0`, so for `x ∈ [lo, hi]` the value lies in
                // `[pow2(max(lo, 0)) (or 0 if any x < 0 is possible), pow2(hi)]`.
                // Recognizing it lets the finite-box proof cover a `pow2`-bearing
                // query (the exact enumeration then evaluates it via the ground
                // evaluator). Decline (sound) when `hi` is too large for `2^hi` to
                // stay in the safe `i128` table range.
                Op::IntPow2 => {
                    // Largest exponent whose `2^hi` we admit (keeps the covering
                    // width and enumeration modest; larger declines to other routes).
                    const MAX_EXP: i128 = 62;
                    let xi = interval_of_memo(arena, args[0], bounds, depth + 1, memo)?;
                    if xi.hi > MAX_EXP {
                        return None;
                    }
                    let hi_val = if xi.hi < 0 { 0 } else { 1i128 << xi.hi };
                    let lo_val = if xi.lo < 0 { 0 } else { 1i128 << xi.lo };
                    Some(IntInterval {
                        lo: lo_val,
                        hi: hi_val,
                    })
                }
                _ => None,
            }
        }
        TermNode::BoolConst(_)
        | TermNode::BvConst { .. }
        | TermNode::WideBvConst(_)
        | TermNode::WideIntConst(_)
        | TermNode::RealConst(_) => None,
    }
}

/// Bound side, used while collecting variable bounds from top-level conjuncts.
#[derive(Clone, Copy)]
enum BoundKind {
    /// `var >= c` (lower).
    Lower(i128),
    /// `var <= c` (upper).
    Upper(i128),
}

/// If `term` is exactly a single `Int` variable, returns its symbol.
fn as_int_var(arena: &TermArena, term: TermId) -> Option<SymbolId> {
    match arena.node(term) {
        TermNode::Symbol(sym) if arena.sort_of(term) == Sort::Int => Some(*sym),
        _ => None,
    }
}

/// If `term` is an integer constant, returns its value.
fn as_int_const(arena: &TermArena, term: TermId) -> Option<i128> {
    match arena.node(term) {
        TermNode::IntConst(v) => Some(*v),
        _ => None,
    }
}

/// Recognizes an atomic top-level bound literal `var ⋈ const` (or `const ⋈
/// var`) on an `Int` variable and reports the implied half-bound. Only the
/// **total** order relations `<`, `<=`, `>`, `>=` and equality produce a bound;
/// strict bounds are tightened to the integer-inclusive form (`x < c` ⇒ `x <=
/// c-1`). Returns `(symbol, BoundKind)` pairs (equality yields both halves).
///
/// SOUNDNESS: the caller only feeds atoms that hold UNCONDITIONALLY (top-level
/// conjuncts, never under `or`/`not`/`ite`/`=>`), so each reported half-bound is
/// a fact about every model. A shape not matched here simply yields no bound.
fn atom_bounds(arena: &TermArena, term: TermId, out: &mut Vec<(SymbolId, BoundKind)>) {
    let TermNode::App { op, args } = arena.node(term) else {
        return;
    };
    if args.len() != 2 {
        return;
    }
    let (a, b) = (args[0], args[1]);
    // Normalize to `var ⋈ const`; the flipped orientation swaps the relation.
    let (sym, c, flipped) =
        if let (Some(s), Some(c)) = (as_int_var(arena, a), as_int_const(arena, b)) {
            (s, c, false)
        } else if let (Some(c), Some(s)) = (as_int_const(arena, a), as_int_var(arena, b)) {
            (s, c, true)
        } else {
            return;
        };
    // `op` relates (var, const) when not flipped, else (const, var).
    match op {
        // var == const, or const == var: both bounds.
        Op::Eq => {
            out.push((sym, BoundKind::Lower(c)));
            out.push((sym, BoundKind::Upper(c)));
        }
        // var <= const   (or const >= var)
        Op::IntLe if !flipped => out.push((sym, BoundKind::Upper(c))),
        Op::IntGe if flipped => out.push((sym, BoundKind::Upper(c))),
        // var >= const   (or const <= var)
        Op::IntGe if !flipped => out.push((sym, BoundKind::Lower(c))),
        Op::IntLe if flipped => out.push((sym, BoundKind::Lower(c))),
        // var < const ⇒ var <= const-1   (or const > var)
        Op::IntLt if !flipped => {
            if let Some(d) = c.checked_sub(1) {
                out.push((sym, BoundKind::Upper(d)));
            }
        }
        Op::IntGt if flipped => {
            if let Some(d) = c.checked_sub(1) {
                out.push((sym, BoundKind::Upper(d)));
            }
        }
        // var > const ⇒ var >= const+1   (or const < var)
        Op::IntGt if !flipped => {
            if let Some(d) = c.checked_add(1) {
                out.push((sym, BoundKind::Lower(d)));
            }
        }
        Op::IntLt if flipped => {
            if let Some(d) = c.checked_add(1) {
                out.push((sym, BoundKind::Lower(d)));
            }
        }
        _ => {}
    }
}

/// If `term` is an equality `(= x c)` / `(= c x)` between exactly one `Int`
/// variable and one `Int` constant, returns `(symbol, value)`; else `None`.
fn as_var_eq_const(arena: &TermArena, term: TermId) -> Option<(SymbolId, i128)> {
    let TermNode::App { op: Op::Eq, args } = arena.node(term) else {
        return None;
    };
    if args.len() != 2 {
        return None;
    }
    let (a, b) = (args[0], args[1]);
    if let (Some(s), Some(c)) = (as_int_var(arena, a), as_int_const(arena, b)) {
        Some((s, c))
    } else if let (Some(c), Some(s)) = (as_int_const(arena, a), as_int_var(arena, b)) {
        Some((s, c))
    } else {
        None
    }
}

/// Flattens a (possibly left-associative-nested binary) top-level `or` tree
/// rooted at `term` into its disjunct leaves. SMT-LIB n-ary `(or e1 … ek)` is
/// built as nested binary `(or (or … e_{k-1}) e_k)`, so we recurse through every
/// `BoolOr` node; a non-`or` node is a leaf disjunct.
fn flatten_disjuncts(arena: &TermArena, term: TermId, out: &mut Vec<TermId>) {
    // N-ary and unconditional, so this is a straight delegation; the shared
    // walker also drops the per-node `args.clone()` the recursive form needed to
    // release the arena borrow before recursing.
    crate::term_walk::flatten_op_spine(arena, term, out, Op::BoolOr);
}

/// Recognizes a **disjunctive finite-value-set bound**: a top-level
/// unconditional conjunct that is a disjunction `(or (= x c1) … (= x ck))` where
/// every disjunct equates the SAME single `Int` variable `x` to an `Int`
/// CONSTANT `cᵢ`. Such a conjunct holds in every model, so `x ∈ {c1,…,ck} ⊆
/// [min cᵢ, max cᵢ]` — a sound box bound. Emits `Lower(min cᵢ)` and `Upper(max
/// cᵢ)` for `x`. The disjunction itself stays in the formula, so the bit-vector
/// search is restricted to the actual `{cᵢ}`, never the full `[min, max]`.
///
/// SOUNDNESS / CONSERVATIVE DECLINE: only a flat disjunction whose EVERY leaf is
/// `var = const` on ONE COMMON variable counts. A disjunct that is not such an
/// equality, or that names a DIFFERENT variable (e.g. `(or (= x 1) (= y 2))`),
/// yields NO bound. Only `BoolAnd`-flattened top-level conjuncts reach here, so a
/// disjunction nested under `not`/`ite`/`=>` is never offered (its truth is not
/// guaranteed) — it bounds nothing. Over-recognizing a non-bound would be a
/// wrong-`unsat`; recognizing fewer shapes is always sound (it just declines).
fn disjunctive_value_set_bounds(
    arena: &TermArena,
    term: TermId,
    out: &mut Vec<(SymbolId, BoundKind)>,
) {
    // Must be a disjunction at the top of this conjunct.
    if !matches!(arena.node(term), TermNode::App { op: Op::BoolOr, .. }) {
        return;
    }
    let mut disjuncts = Vec::new();
    flatten_disjuncts(arena, term, &mut disjuncts);
    if disjuncts.is_empty() {
        return;
    }
    // Every disjunct must pin the SAME variable to a constant.
    let mut common: Option<SymbolId> = None;
    let mut min_c = i128::MAX;
    let mut max_c = i128::MIN;
    for &d in &disjuncts {
        let Some((sym, c)) = as_var_eq_const(arena, d) else {
            // A disjunct that is not `var = const` (a comparison, a different
            // shape, a nested term) breaks the finite-value-set form: decline.
            return;
        };
        match common {
            None => common = Some(sym),
            Some(prev) if prev == sym => {}
            // A disjunct over a DIFFERENT variable (e.g. `(or (= x 1) (= y 2))`)
            // bounds NEITHER variable to a finite set: decline.
            Some(_) => return,
        }
        min_c = min_c.min(c);
        max_c = max_c.max(c);
    }
    if let Some(sym) = common {
        out.push((sym, BoundKind::Lower(min_c)));
        out.push((sym, BoundKind::Upper(max_c)));
    }
}

/// Collects the top-level **unconditional** conjuncts of `assertions` into
/// `out`, flattening `and` and the assertion list itself. A conjunct under any
/// other connective (`or`/`not`/`ite`/`=>`) is NOT unconditional and is skipped
/// (its truth is not guaranteed in every model), so every collected term is a
/// fact — the soundness basis for reading bounds off them.
///
/// # Why this is an explicit worklist and not native recursion
///
/// The `and` spine's depth is the source's: an SMT-LIB assertion written
/// `(and (and (and …) p) q)` nests once per conjunct, and the front door
/// reproduces that verbatim. A recursive flattener therefore **aborted** the
/// process with a stack overflow, which is strictly worse than an `unknown` —
/// the solver cannot report a first-class `unknown` and a harness reads the exit
/// as a crash (the failure mode fixed in `fcc8760d`). `work` is a stack, so
/// conjuncts are still collected left to right.
fn collect_top_conjuncts(arena: &TermArena, term: TermId, out: &mut Vec<TermId>) {
    let mut work = vec![term];
    while let Some(t) = work.pop() {
        match arena.node(t) {
            TermNode::App {
                op: Op::BoolAnd,
                args,
            } => work.extend(args.iter().rev().copied()),
            _ => out.push(t),
        }
    }
}

/// Walks `term` collecting every free `Int` variable symbol that appears.
fn collect_int_vars(arena: &TermArena, term: TermId, out: &mut BTreeSet<SymbolId>) {
    let mut stack = vec![term];
    let mut seen = BTreeSet::new();
    while let Some(t) = stack.pop() {
        if !seen.insert(t) {
            continue;
        }
        match arena.node(t) {
            TermNode::Symbol(sym) if arena.sort_of(t) == Sort::Int => {
                out.insert(*sym);
            }
            TermNode::App { args, .. } => stack.extend(args.iter().copied()),
            _ => {}
        }
    }
}

/// Case-count cap for the *pre-blast* enumeration probe. Exhaustive
/// evaluation costs ~µs per case while the exact blast decides these boxes in
/// tens of ms, so past ~10^4 cases enumeration loses to the blast — measured:
/// the `nia_unsat` frontier family fell 40 → 23 (per-instance 20-30× slower)
/// when the 10^6-case probe ran ahead of the blast. Small boxes stay on the
/// evaluation route: it is trusted-by-construction and beats blast setup cost.
const INT_BOX_ENUM_FAST_CASES: u128 = 10_000;

/// Cap for the *post-decline* enumeration fallback: once the blast itself has
/// declined (covering width or CNF too large — e.g. a few cases at huge
/// magnitudes), exhaustive evaluation is the only remaining decider for the
/// proven box, so it may spend the full budget.
const MAX_INT_BOX_ENUM_CASES: u128 = 1_000_000;

/// Proves a finite integer box for every free `Int` variable of `assertions`,
/// then bit-blasts at a width that encodes the box (and every intermediate
/// value) EXACTLY, returning a TRUSTED `Sat`/`Unsat` — or `None` (decline) when
/// the all-bounded proof, the covering width, or the exact-encoding guarantee
/// cannot be established (the query falls through to the sat-only width ladder
/// unchanged).
///
/// SOUNDNESS — why a returned `Unsat` is sound. The bounds are read only off
/// UNCONDITIONAL top-level conjuncts, so each `lo_v ≤ v ≤ hi_v` holds in every
/// model of the original. With a derived bound (via an equality), the same is
/// true: a top-level equality `e₁ = e₂` holds in every model, so a variable it
/// pins to a bounded interval is bounded in every model. We then require an
/// interval analysis to bound EVERY subterm of EVERY assertion (declining
/// otherwise), and pick a width whose signed range strictly contains every such
/// interval. At that width two's-complement arithmetic equals integer
/// arithmetic on every subterm (no `bvadd`/`bvsub`/`bvmul` wraps), so the blast
/// is a *faithful* encoding of the box. Conjoining the explicit clamp `lo ≤ v ≤
/// hi` forces the bit-vector search to stay in the box. Hence: bit-vector
/// `Unsat` ⇒ no model in the box ⇒ (no model can leave the box) ⇒ original
/// `Unsat`. A `Sat` is independently replay-checked against the *original*
/// assertions by `check_with_all_theories`, so a mis-analysis can only cause a
/// declined `Unknown`, never a wrong verdict.
fn decide_bounded_int_blast_explained(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    why: &mut Option<DeclineReason>,
) -> Result<Option<CheckResult>, SolverError> {
    // Steps 1–6: prove a finite, exactly-encodable box for every free Int
    // variable (shared with the certificate emitter `certify_bounded_int_blast`).
    let deadline = config
        .timeout
        .and_then(|limit| Instant::now().checked_add(limit));
    let proven = match prove_int_box_within(arena, assertions, deadline) {
        IntBoxProof::Box(b) => b,
        // Contradictory direct bounds (`lo > hi`): UNSAT on these literals alone.
        IntBoxProof::TriviallyUnsat => return Ok(Some(CheckResult::Unsat)),
        IntBoxProof::Decline => {
            *why = Some(if axeyum_ir::stop::past_deadline(deadline) {
                DeclineReason::Budget(Budget::Timeout(
                    "integer-box bound proof exceeded the deadline".into(),
                ))
            } else {
                DeclineReason::NotApplicable
            });
            return Ok(None);
        }
    };

    if let Some(result) =
        decide_int_box_by_evaluation(arena, assertions, &proven, INT_BOX_ENUM_FAST_CASES)
    {
        return Ok(Some(result));
    }

    // 7. Conjoin the explicit clamp `lo ≤ v ≤ hi` for every variable so the
    //    bit-vector search is forced to stay inside the proven box (the encoding
    //    is exact there). Build on the real arena (clones inside the blast).
    let clamped = clamp_to_box(arena, assertions, &proven)?;

    // 8. Solve the clamped, exactly-encoded box at the covering width. When the
    //    box is small enough to enumerate EXHAUSTIVELY as a trusted fallback
    //    (step 9), give the blast only HALF the budget: it decides the UNSAT
    //    family in milliseconds (so a half-budget never regresses `nia_unsat` —
    //    the frontier the 10^4 pre-blast cap protects), but a *bounded nonlinear*
    //    sat like `x²+y²=z²` can burn the whole budget in the blast's multiplier
    //    search and starve the enumeration that would decide it instantly.
    //    Reserving half guarantees the exact, trusted enumeration below still runs
    //    IN-budget. A box too large to enumerate keeps the full budget on the
    //    blast (its only decider).
    let enumerable = int_box_case_count(&proven).is_some_and(|c| c <= MAX_INT_BOX_ENUM_CASES);
    let blast_config = match (enumerable, config.timeout) {
        (true, Some(t)) => config.clone().with_timeout(t / 2),
        _ => config.clone(),
    };
    let blasted = solve_exact_bounded_box(arena, &clamped, proven.width, &blast_config)?;
    if blasted.is_some() {
        return Ok(blasted);
    }

    // 9. The blast declined (covering width, CNF too large, or the reserved
    //    half-budget expired on a hard nonlinear box) — the exact exhaustive
    //    evaluation is the trusted last decider for the proven box, and now has
    //    the reserved budget to finish.
    let enumerated =
        decide_int_box_by_evaluation(arena, assertions, &proven, MAX_INT_BOX_ENUM_CASES);
    if enumerated.is_none() {
        *why = Some(DeclineReason::Budget(Budget::IntBoxEnumerationCapExceeded));
    }
    Ok(enumerated)
}

fn decide_bounded_int_box_by_evaluation(
    arena: &TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
) -> Option<CheckResult> {
    let proven = {
        let _phase = crate::phase_breadcrumb::enter("int-box:prove-bounds");
        prove_int_box_within(arena, assertions, deadline)
    };
    match proven {
        // The early-dispatch probe uses the FAST cap: larger boxes fall
        // through to the exact blast route, which decides them 20-30× faster
        // (the full-budget enumeration only runs after the blast declines).
        IntBoxProof::Box(proven) => {
            decide_int_box_by_evaluation(arena, assertions, &proven, INT_BOX_ENUM_FAST_CASES)
        }
        IntBoxProof::TriviallyUnsat => Some(CheckResult::Unsat),
        IntBoxProof::Decline => None,
    }
}

fn decide_int_box_by_evaluation(
    arena: &TermArena,
    assertions: &[TermId],
    proven: &BoundedBox,
    max_cases: u128,
) -> Option<CheckResult> {
    if int_box_case_count(proven)? > max_cases {
        return None;
    }
    let vars = proven
        .bounds
        .iter()
        .map(|(&symbol, &interval)| (symbol, interval))
        .collect::<Vec<_>>();
    let mut assignment = Assignment::new();
    let mut values = Vec::with_capacity(vars.len());
    let mut declined = false;
    if let Some(model) = enumerate_int_box_model(
        arena,
        assertions,
        &vars,
        0,
        &mut assignment,
        &mut values,
        &mut declined,
    ) {
        return Some(CheckResult::Sat(model));
    }
    if declined {
        None
    } else {
        Some(CheckResult::Unsat)
    }
}

fn int_box_case_count(proven: &BoundedBox) -> Option<u128> {
    let mut cases = 1u128;
    for interval in proven.bounds.values() {
        let width = interval.hi.checked_sub(interval.lo)?.checked_add(1)?;
        let width = u128::try_from(width).ok()?;
        cases = cases.checked_mul(width)?;
    }
    Some(cases)
}

fn enumerate_int_box_model(
    arena: &TermArena,
    assertions: &[TermId],
    vars: &[(SymbolId, IntInterval)],
    index: usize,
    assignment: &mut Assignment,
    values: &mut Vec<i128>,
    declined: &mut bool,
) -> Option<Model> {
    if index == vars.len() {
        for &assertion in assertions {
            match eval(arena, assertion, assignment) {
                Ok(Value::Bool(true)) => {}
                Ok(Value::Bool(false)) => return None,
                Ok(_) | Err(_) => {
                    *declined = true;
                    return None;
                }
            }
        }
        let mut model = Model::new();
        for ((symbol, _), value) in vars.iter().zip(values.iter().copied()) {
            model.set(*symbol, Value::Int(value));
        }
        return Some(model);
    }

    let (symbol, interval) = vars[index];
    let mut value = interval.lo;
    loop {
        assignment.set(symbol, Value::Int(value));
        values.push(value);
        if let Some(model) = enumerate_int_box_model(
            arena,
            assertions,
            vars,
            index + 1,
            assignment,
            values,
            declined,
        ) {
            return Some(model);
        }
        values.pop();
        if *declined || value == interval.hi {
            break;
        }
        value = value.checked_add(1)?;
    }
    None
}

fn contains_smtlib_unspecified_arith(arena: &TermArena, assertions: &[TermId]) -> bool {
    let mut seen = BTreeSet::new();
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

/// A proven finite integer box: a closed interval per free `Int` variable
/// (deterministic `BTreeMap` order) plus the signed bit-width whose range
/// strictly contains every `Int`-arithmetic subterm's interval, so the
/// two's-complement bit-blast at that width is an EXACT encoding (no wraparound).
#[derive(Clone, Debug)]
struct BoundedBox {
    /// Per-variable proven `[lo, hi]` bound, in stable symbol order.
    bounds: BTreeMap<SymbolId, IntInterval>,
    /// The covering width: every Int subterm's `|value| ≤ max_abs < 2^(w-1)`.
    width: u32,
    /// The witnessed bound on every Int subterm's magnitude (`max_abs`); the
    /// covering-width invariant is `max_abs < 2^(width-1)`, re-checkable cheaply.
    max_abs: u128,
}

/// Outcome of the bound proof (`decide_bounded_int_blast` steps 1–6).
enum IntBoxProof {
    /// A finite, exactly-encodable box was proven for every free Int variable.
    Box(BoundedBox),
    /// Direct bounds are already contradictory (`lo > hi`) — UNSAT on the bound
    /// literals alone, no blast needed.
    TriviallyUnsat,
    /// The all-bounded proof / covering width / exactness could not be
    /// established; the caller falls through unchanged.
    Decline,
}

/// Proves a finite, exactly-encodable integer box for every free `Int` variable
/// of `assertions` (steps 1–6 of the bounded int-blast). Pure analysis: reads
/// the arena, never mutates it, so it is replayable by an independent re-checker.
///
/// SOUNDNESS — see [`decide_bounded_int_blast`]. Bounds are read only off
/// UNCONDITIONAL top-level conjuncts (and equalities pinning a variable to a
/// bounded interval), so each `lo_v ≤ v ≤ hi_v` holds in every model; the width
/// strictly contains every Int subterm's interval, so the blast is faithful.
fn prove_int_box(arena: &TermArena, assertions: &[TermId]) -> IntBoxProof {
    prove_int_box_within(arena, assertions, None)
}

fn prove_int_box_within(
    arena: &TermArena,
    assertions: &[TermId],
    deadline: Option<Instant>,
) -> IntBoxProof {
    // 1. Free Int variables and the unconditional top-level conjuncts.
    let mut int_vars = BTreeSet::new();
    let mut conjuncts = Vec::new();
    for &a in assertions {
        if axeyum_ir::stop::past_deadline(deadline) {
            return IntBoxProof::Decline;
        }
        collect_int_vars(arena, a, &mut int_vars);
        collect_top_conjuncts(arena, a, &mut conjuncts);
    }
    if int_vars.is_empty() {
        return IntBoxProof::Decline;
    }

    // 2. Direct constant half-bounds from top-level conjuncts: atomic order
    //    literals (`atom_bounds`) AND disjunctive finite-value-set bounds
    //    (`disjunctive_value_set_bounds` — a `(or (= x c1) … (= x ck))` conjunct
    //    confines `x` to `[min cᵢ, max cᵢ]`). Both read only UNCONDITIONAL
    //    top-level conjuncts, so each half-bound is a fact about every model.
    let mut raw_bounds: Vec<(SymbolId, BoundKind)> = Vec::new();
    for &c in &conjuncts {
        if axeyum_ir::stop::past_deadline(deadline) {
            return IntBoxProof::Decline;
        }
        atom_bounds(arena, c, &mut raw_bounds);
        disjunctive_value_set_bounds(arena, c, &mut raw_bounds);
    }
    let mut lo: HashMap<SymbolId, i128> = HashMap::new();
    let mut hi: HashMap<SymbolId, i128> = HashMap::new();
    for (sym, kind) in raw_bounds {
        match kind {
            BoundKind::Lower(c) => {
                let e = lo.entry(sym).or_insert(c);
                *e = (*e).max(c);
            }
            BoundKind::Upper(c) => {
                let e = hi.entry(sym).or_insert(c);
                *e = (*e).min(c);
            }
        }
    }

    // 2b. Enrich the half-bounds by linear bound propagation over the
    //     UNCONDITIONAL top-level (in)equality conjuncts, to a fixpoint. From
    //     `x + y ≤ 32 ∧ y ≥ 0` this derives `x ≤ 32` (and symmetrically `y ≤ 32`)
    //     — a variable bounded only inside a linear relation, which the
    //     atomic-literal (step 2) and single-equality (step 3) passes miss. Each
    //     derived half-bound is a logical consequence (interval propagation over
    //     facts holding in every model), so conjoining `lo ≤ v ≤ hi` later in
    //     `clamp_to_box` is equisatisfiability-preserving. It only tightens the
    //     half-bound maps; a resulting `lo > hi` is caught by the existing
    //     contradiction check below (→ `TriviallyUnsat`).
    if !propagate_linear_bounds(arena, &conjuncts, &mut lo, &mut hi, deadline) {
        return IntBoxProof::Decline;
    }

    let mut bounds: BTreeMap<SymbolId, IntInterval> = BTreeMap::new();
    for &v in &int_vars {
        if axeyum_ir::stop::past_deadline(deadline) {
            return IntBoxProof::Decline;
        }
        if let (Some(&l), Some(&h)) = (lo.get(&v), hi.get(&v)) {
            if l <= h {
                bounds.insert(v, IntInterval { lo: l, hi: h });
            } else {
                // Contradictory direct bounds (`lo > hi`): the conjunction is
                // already UNSAT on these literals alone.
                return IntBoxProof::TriviallyUnsat;
            }
        }
    }

    // 3. Derive bounds for still-unbounded variables from top-level EQUALITIES,
    //    to a fixpoint. For an `Int` equality `e₁ = e₂` with exactly one
    //    still-unbounded variable `v` appearing AFFINELY (coefficient `k ≠ 0`),
    //    we have `k·v = interval(e₂ − e₁ with v dropped)`, so `v` is bounded.
    if !derive_int_box_equality_bounds(arena, &int_vars, &conjuncts, &mut bounds, deadline) {
        return IntBoxProof::Decline;
    }

    // 4. Every free Int variable must now be bounded; otherwise decline.
    if int_vars.iter().any(|v| !bounds.contains_key(v)) {
        return IntBoxProof::Decline;
    }

    // 5. Interval-analyze EVERY subterm of EVERY assertion. The covering width
    //    must contain every Int-arithmetic subterm's interval; a subterm whose
    //    interval is not computable (an integer `div`/`mod`/`abs`, a `bv2nat`, an
    //    unbounded var — impossible here — or an `i128` overflow) means we cannot
    //    PROVE the encoding is exact, so we decline.
    let mut max_abs: u128 = 1;
    // ONE walk state across every assertion: `bounds` is final by this point,
    // and the assertions of one script share most of their term DAG.
    let mut walk = MaxAbsWalk::default();
    for &a in assertions {
        if axeyum_ir::stop::past_deadline(deadline) {
            return IntBoxProof::Decline;
        }
        if !accumulate_max_abs(arena, a, &bounds, &mut max_abs, 0, &mut walk) {
            return IntBoxProof::Decline;
        }
    }

    // 6. Width to cover signed `[-max_abs-?, max_abs]`: bits for the magnitude
    //    plus a sign bit. `bits(n)` is the smallest `w` with `n < 2^(w-1)`, i.e.
    //    `n` fits in signed `w` bits. Decline beyond `MAX_INT_BLAST_WIDTH`.
    let width = match covering_width(max_abs) {
        Some(w) if w <= axeyum_rewrite::MAX_INT_BLAST_WIDTH => w,
        _ => return IntBoxProof::Decline,
    };

    IntBoxProof::Box(BoundedBox {
        bounds,
        width,
        max_abs,
    })
}

fn derive_int_box_equality_bounds(
    arena: &TermArena,
    int_vars: &BTreeSet<SymbolId>,
    conjuncts: &[TermId],
    bounds: &mut BTreeMap<SymbolId, IntInterval>,
    deadline: Option<Instant>,
) -> bool {
    let int_eqs: Vec<(TermId, TermId)> = conjuncts
        .iter()
        .filter_map(|&c| match arena.node(c) {
            TermNode::App { op: Op::Eq, args } if args.len() == 2 => {
                let (a, b) = (args[0], args[1]);
                if arena.sort_of(a) == Sort::Int && arena.sort_of(b) == Sort::Int {
                    Some((a, b))
                } else {
                    None
                }
            }
            _ => None,
        })
        .collect();

    let mut changed = true;
    while changed {
        changed = false;
        for &v in int_vars {
            if axeyum_ir::stop::past_deadline(deadline) {
                return false;
            }
            if bounds.contains_key(&v) {
                continue;
            }
            for &(e1, e2) in &int_eqs {
                if axeyum_ir::stop::past_deadline(deadline) {
                    return false;
                }
                if let Some(iv) = derive_var_bound(arena, v, e1, e2, bounds) {
                    bounds.insert(v, iv);
                    changed = true;
                    break;
                }
            }
        }
    }
    true
}

/// Conjoins the explicit clamp `lo ≤ v ≤ hi` for every proven variable onto
/// `assertions`, on `arena`, so the bit-vector search is forced to stay inside
/// the proven box. Deterministic clause order (stable `BTreeMap` iteration).
fn clamp_to_box(
    arena: &mut TermArena,
    assertions: &[TermId],
    proven: &BoundedBox,
) -> Result<Vec<TermId>, SolverError> {
    let mut clamped: Vec<TermId> = assertions.to_vec();
    for (&v, iv) in &proven.bounds {
        let var = arena.var(v);
        let lo_c = arena.int_const(iv.lo);
        let hi_c = arena.int_const(iv.hi);
        let ge = arena
            .int_ge(var, lo_c)
            .map_err(|e| SolverError::Backend(e.to_string()))?;
        let le = arena
            .int_le(var, hi_c)
            .map_err(|e| SolverError::Backend(e.to_string()))?;
        clamped.push(ge);
        clamped.push(le);
    }
    Ok(clamped)
}

// ===========================================================================
// Bound-coverage CERTIFICATE for the bounded int-blast UNSAT (narrows the
// `TrustId::IntBlast` hole for this sub-case).
// ===========================================================================
//
// `decide_bounded_int_blast` returns a TRUSTED integer `Unsat`: the BV layer
// carries DRAT (`check_drat`), but the Int→BV *reduction* itself — that the
// query lives in a finite box and the width encodes it EXACTLY — is the
// `IntBlast` trust hole. This certificate makes that reduction step
// INDEPENDENTLY RE-CHECKABLE: it bundles the per-variable proven bounds, the
// covering width, the witnessed `max_abs`, and the DRAT of the bit-blasted
// (clamped) CNF, and its `recheck` re-derives ALL THREE soundness conditions
// from the ORIGINAL assertions with no trust in the emitter:
//
//   (i)   each variable's `[lo, hi]` is re-derived by `prove_int_box` from the
//         unconditional top-level conjuncts of the original assertions, and must
//         equal the stored bound;
//   (ii)  the covering-width invariant `max_abs < 2^(width-1)` is re-verified by
//         interval-evaluating every Int subterm (so two's-complement arithmetic
//         equals integer arithmetic — no wraparound);
//   (iii) `check_drat` independently accepts the DRAT over the stored DIMACS.
//
// (i)+(ii) witness that the no-overflow side-constraints the blaster conjoins
// (the one thing that makes a *plain* `blast_integers` UNSAT not transfer to the
// original) are VALID over the box, so the box-UNSAT IS the original UNSAT. With
// all three re-checked, this particular integer `Unsat` carries no residual
// `IntBlast` trust.

/// A re-checkable certificate that a *bounded* `QF_NIA` query is `Unsat`: the
/// proven per-variable integer box, the exact covering width, and a DRAT
/// refutation of the bit-blasted clamped CNF. See [`BoundedIntBlastCertificate::recheck`].
#[derive(Debug, Clone)]
pub struct BoundedIntBlastCertificate {
    /// Per-variable proven `[lo, hi]` bound `(symbol, lo, hi)`, in stable order.
    per_var_bounds: Vec<(SymbolId, i128, i128)>,
    /// The covering width used for the exact two's-complement encoding.
    covering_width: u32,
    /// The witnessed magnitude bound on every Int subterm (`max_abs`); the
    /// covering-width invariant is `max_abs < 2^(covering_width-1)`.
    max_abs: u128,
    /// DRAT (+ DIMACS) refutation of the bit-blasted, clamped, exactly-encoded
    /// CNF, independently re-checkable by `check_drat`.
    bv_proof: crate::proof::UnsatProof,
}

impl BoundedIntBlastCertificate {
    /// The proven per-variable box `(symbol, lo, hi)` in stable order.
    #[must_use]
    pub fn per_var_bounds(&self) -> &[(SymbolId, i128, i128)] {
        &self.per_var_bounds
    }

    /// The exact covering width.
    #[must_use]
    pub fn covering_width(&self) -> u32 {
        self.covering_width
    }

    /// The bit-blasted-CNF DRAT certificate.
    #[must_use]
    pub fn bv_proof(&self) -> &crate::proof::UnsatProof {
        &self.bv_proof
    }

    /// **Independently re-validates** the whole Int→BV reduction plus the BV
    /// refutation, from the ORIGINAL `assertions` and this certificate's stored
    /// data, trusting nothing the emitter computed:
    ///
    ///  1. re-runs the bound proof (`prove_int_box`) on `assertions` and requires
    ///     it to prove the SAME box (same per-variable bounds), same width, same
    ///     `max_abs`;
    ///  2. re-verifies the covering invariant `max_abs < 2^(width-1)` (exactness:
    ///     no two's-complement wraparound on any subterm);
    ///  3. regenerates the clamped bounded-int blast and requires its DIMACS to
    ///     match the stored proof's DIMACS;
    ///  4. re-checks the DRAT over the stored DIMACS via `check_drat` (RUP/RAT).
    ///
    /// Returns `Ok(true)` only when all three hold. A `false`/`Err` means the
    /// certificate does not establish the `Unsat` and must not be trusted.
    ///
    /// # Errors
    ///
    /// Returns [`SolverError::Backend`] if the stored DRAT/DIMACS is unparseable.
    pub fn recheck(&self, arena: &TermArena, assertions: &[TermId]) -> Result<bool, SolverError> {
        // (1) Re-derive the box from the ORIGINAL assertions; it must match.
        let IntBoxProof::Box(reproven) = prove_int_box(arena, assertions) else {
            return Ok(false);
        };
        if reproven.width != self.covering_width || reproven.max_abs != self.max_abs {
            return Ok(false);
        }
        let mut reproven_bounds: Vec<(SymbolId, i128, i128)> = reproven
            .bounds
            .iter()
            .map(|(&s, iv)| (s, iv.lo, iv.hi))
            .collect();
        reproven_bounds.sort_unstable();
        let mut stored = self.per_var_bounds.clone();
        stored.sort_unstable();
        if reproven_bounds != stored {
            return Ok(false);
        }

        // (2) Re-verify the exactness invariant `max_abs < 2^(width-1)`: the
        //     signed range of `covering_width` bits strictly contains every Int
        //     subterm's magnitude, so no `bvadd`/`bvsub`/`bvmul` wraps.
        if self.covering_width == 0 || self.covering_width > 128 {
            return Ok(false);
        }
        // `2^(w-1)` fits in u128 for `w <= 128` (w-1 <= 127). Equality fails the
        // STRICT bound, so a value exactly at `2^(w-1)` is rejected.
        if (self.covering_width - 1) >= 128 {
            // w == 129 would overflow; already excluded above, but keep total.
            return Ok(false);
        }
        let limit: u128 = 1u128 << (self.covering_width - 1);
        if self.max_abs >= limit {
            return Ok(false);
        }

        // (3) Bind the stored DRAT/DIMACS back to this exact original query:
        //     regenerate the clamped, exactly-encoded bounded-int blast and require
        //     the DIMACS text to match before checking the refutation. Without this
        //     step, a malicious certificate could carry an unrelated UNSAT DIMACS.
        let regenerated_dimacs = bounded_int_blast_dimacs(arena, assertions, &reproven)?;
        if regenerated_dimacs != self.bv_proof.dimacs {
            return Ok(false);
        }

        // (4) Independently re-check the BV refutation.
        self.bv_proof.recheck()
    }
}

fn bounded_int_blast_dimacs(
    arena: &TermArena,
    assertions: &[TermId],
    proven: &BoundedBox,
) -> Result<String, SolverError> {
    let mut scratch = arena.clone();
    let clamped = clamp_to_box(&mut scratch, assertions, proven)?;
    let blast = axeyum_rewrite::blast_integers(&mut scratch, &clamped, proven.width)
        .map_err(|e| SolverError::Backend(format!("int-blast failed: {e}")))?;
    let bv_assertions = blast.assertions().to_vec();
    let lowering = axeyum_bv::lower_terms(&scratch, &bv_assertions)
        .map_err(|error| SolverError::Backend(format!("bit-blasting failed: {error}")))?;
    let roots = lowering
        .roots()
        .iter()
        .map(|root| root.bits()[0])
        .collect::<Vec<_>>();
    let encoding = axeyum_cnf::tseitin_encode(lowering.aig(), &roots)
        .map_err(|error| SolverError::Backend(format!("CNF encoding failed: {error}")))?;
    Ok(encoding.formula().to_dimacs())
}

/// Attempts to produce a fully re-checkable [`BoundedIntBlastCertificate`] for
/// `assertions`: proves the finite box, bit-blasts the clamped query at the
/// covering width, and — if the bit-blasted CNF is `Unsat` — emits the DRAT.
/// Returns `Ok(None)` when the bound proof declines, the box is `Sat`, or the
/// proof core stays inconclusive (the verdict path is unchanged; this only adds
/// a certificate when one cleanly exists).
///
/// This is the **certifying** entry point for bounded `QF_NIA` `Unsat`: a returned
/// certificate, re-checked by [`BoundedIntBlastCertificate::recheck`] against the
/// same `assertions`, establishes the `Unsat` with no residual `IntBlast` trust.
///
/// # Errors
///
/// Returns [`SolverError::Backend`] on an internal encoding/blast failure.
pub fn certify_bounded_int_blast(
    arena: &TermArena,
    assertions: &[TermId],
) -> Result<Option<BoundedIntBlastCertificate>, SolverError> {
    let proven = match prove_int_box(arena, assertions) {
        IntBoxProof::Box(b) => b,
        // A trivially-contradictory direct-bound query has no blasted CNF to
        // certify here; the verdict path still reports it `Unsat`. We decline a
        // certificate rather than fabricate one.
        IntBoxProof::TriviallyUnsat | IntBoxProof::Decline => return Ok(None),
    };

    // Blast the clamped, exactly-encoded box on a scratch arena (additive).
    let mut scratch = arena.clone();
    let clamped = clamp_to_box(&mut scratch, assertions, &proven)?;
    let blast = match axeyum_rewrite::blast_integers(&mut scratch, &clamped, proven.width) {
        Ok(blast) => blast,
        // A DECLINE, not a failure — the same distinction the `IntBoxProof` match
        // above already draws. `int_blast` rejects an operator it has no faithful
        // finite encoding for (`int.pow2`, whose value is exponential in its
        // operand) *precisely so* the query falls through to a route that does
        // handle it, and it says so at the rejection site.
        //
        // Mapping every `IntBlastError` to a backend error turned that
        // fall-through into a hard stop. Measured on
        // `QF_NIA/cvc5-regress-clean/cli__regress0__nl__pow2-native-{2,7}.smt2`,
        // both declared `unsat` and both decided `unsat` by `check_auto` in
        // 0.13ms via `int-box-eval`: `produce_evidence` returned
        // `backend failure: int-blast failed: ... does not support operator IntPow2`.
        // The dominance audit recorded that as `solver-error` and
        // `smtcomp_cli --evidence` rendered it `unknown` — so a missing
        // CERTIFICATE was costing a verdict the solver already had.
        //
        // Other `IntBlastError`s stay errors: a constant that does not fit the
        // chosen width, or an invalid width, are wrong-configuration bugs here,
        // not statements that this route does not apply.
        Err(axeyum_rewrite::IntBlastError::UnsupportedOp(_)) => return Ok(None),
        Err(error) => {
            return Err(SolverError::Backend(format!("int-blast failed: {error}")));
        }
    };
    let bv_assertions = blast.assertions().to_vec();

    // Emit + self-check the DRAT of the bit-blasted CNF. The blaster's
    // no-overflow side-constraints are conjoined, so this refutes the GUARDED
    // CNF; the bound proof (re-checked by `recheck`) is what licenses treating
    // that as the original UNSAT — the guards are valid over the exact box.
    match crate::proof::export_qf_bv_unsat_proof(&scratch, &bv_assertions)? {
        crate::proof::UnsatProofOutcome::Proved(bv_proof) => {
            let per_var_bounds = proven
                .bounds
                .iter()
                .map(|(&s, iv)| (s, iv.lo, iv.hi))
                .collect();
            Ok(Some(BoundedIntBlastCertificate {
                per_var_bounds,
                covering_width: proven.width,
                max_abs: proven.max_abs,
                bv_proof,
            }))
        }
        crate::proof::UnsatProofOutcome::Satisfiable
        | crate::proof::UnsatProofOutcome::Inconclusive => Ok(None),
    }
}

/// Solves the clamped, exactly-encoded box query (`decide_bounded_int_blast`
/// step 8) at the proven covering `width`, returning a TRUSTED verdict or
/// `None` (decline). `check_with_all_theories` replays a `Sat` against the
/// originals (sound `Sat`); for `Unsat` it conservatively returns `Unknown`
/// because it cannot tell the blast was exact — but the caller HAS proven the
/// box and the width covers every subterm, so we re-blast directly and trust the
/// raw bit-vector `Unsat`. The no-overflow side-constraints the blaster adds are
/// then valid (no product wraps in the box), so the raw `Unsat` is a genuine
/// integer `Unsat`. A raw `Sat` from the re-blast is NOT trusted here (the
/// combined path already had its replay-checked say), so anything but `Unsat`
/// declines.
fn solve_exact_bounded_box(
    arena: &TermArena,
    clamped: &[TermId],
    width: u32,
    config: &SolverConfig,
) -> Result<Option<CheckResult>, SolverError> {
    let deadline = config.timeout.and_then(|t| Instant::now().checked_add(t));
    if past_deadline(deadline) {
        return Ok(None);
    }

    // 8a. SAT side via the replay-checked combined path.
    let mut scratch = arena.clone();
    let mut backend = SatBvBackend::new();
    match check_with_all_theories(&mut backend, &mut scratch, clamped, width, config)? {
        sat @ CheckResult::Sat(_) => return Ok(Some(sat)),
        // No integers in the clamped query — impossible here, but a definite
        // `Unsat` transfers regardless.
        CheckResult::Unsat => return Ok(Some(CheckResult::Unsat)),
        CheckResult::Unknown(_) => {}
    }

    // 8b. UNSAT side: re-blast directly to read the RAW bit-vector verdict.
    if past_deadline(deadline) {
        return Ok(None);
    }
    let mut scratch = arena.clone();
    let Ok(blast) = axeyum_rewrite::blast_integers(&mut scratch, clamped, width) else {
        return Ok(None);
    };
    let mut backend = SatBvBackend::new();
    match crate::backend::SolverBackend::check(&mut backend, &scratch, blast.assertions(), config)?
    {
        CheckResult::Unsat => Ok(Some(CheckResult::Unsat)),
        _ => Ok(None),
    }
}

/// If `v` appears affinely (coefficient `k ≠ 0`, no nonlinear occurrence) in
/// `e1 - e2` and every OTHER variable in `e1`/`e2` is already bounded, returns
/// the derived interval for `v` from `k·v = (e2 − e1 without v)`. Otherwise
/// `None` (cannot derive here — decline this variable for now).
fn derive_var_bound(
    arena: &TermArena,
    v: SymbolId,
    e1: TermId,
    e2: TermId,
    bounds: &BTreeMap<SymbolId, IntInterval>,
) -> Option<IntInterval> {
    // Linearize `e1 - e2` as `k·v + rest`, where `rest` is `v`-free. `affine_in`
    // returns `(k, rest_interval)`; it declines (`None`) if `v` occurs
    // non-affinely (e.g. `v·v`, `v·w`) or any `v`-free part is not boundable.
    // ONE memo for both sides: `v` and `bounds` are fixed for this call, and
    // `e1`/`e2` of one equality routinely share their term DAG.
    let mut memo = AffineMemo::default();
    let (k1, rest1) = affine_in(arena, e1, v, bounds, 0, &mut memo)?;
    let (k2, rest2) = affine_in(arena, e2, v, bounds, 0, &mut memo)?;
    let k = k1.checked_sub(k2)?;
    if k == 0 {
        return None;
    }
    // rest = rest1 - rest2 ; equation: k·v + rest = 0  ⇒  v = -rest / k.
    let rest = iv_sub(rest1, rest2)?;
    let neg_rest = iv_neg(rest)?;
    // Divide the interval by `k` and round INWARD to integers (a sound superset
    // of the true integer solutions: any integer `v` with `k·v ∈ neg_rest` lies
    // in `[ceil(neg_rest.lo/k), floor(neg_rest.hi/k)]`).
    let (dlo, dhi) = if k > 0 {
        (div_ceil(neg_rest.lo, k)?, div_floor(neg_rest.hi, k)?)
    } else {
        // Negative `k` flips the order.
        (div_ceil(neg_rest.hi, k)?, div_floor(neg_rest.lo, k)?)
    };
    if dlo <= dhi {
        Some(IntInterval { lo: dlo, hi: dhi })
    } else {
        // Empty derived interval ⇒ the equality is infeasible given the other
        // bounds; declining keeps this path conservative (the UNSAT, if any, is
        // still found by the exact blast once all vars are bounded — here we
        // simply cannot bound `v`, so we leave it).
        None
    }
}

/// Linearizes `term` as `k·v + rest` in the single variable `v`: returns
/// `(k, interval(rest))` where `rest` is `v`-free, or `None` if `v` occurs
/// non-affinely or any `v`-free subterm is not interval-boundable. `k` is an
/// exact integer coefficient.
fn affine_in(
    arena: &TermArena,
    term: TermId,
    v: SymbolId,
    bounds: &BTreeMap<SymbolId, IntInterval>,
    depth: u32,
    memo: &mut AffineMemo,
) -> Option<(i128, IntInterval)> {
    if depth > 256 {
        return None;
    }
    if let Some(&hit) = memo.map.get(&term) {
        return hit;
    }
    memo.expansions += 1;
    let computed = affine_in_uncached(arena, term, v, bounds, depth, memo);
    memo.map.insert(term, computed);
    computed
}

/// Per-walk memo for [`affine_in`], keyed on `TermId`.
///
/// Same shape and same reason as [`LinFormMemo`] (ADR-1940): `affine_in`
/// recurses into BOTH children of `IntAdd`/`IntSub`/`IntMul`, so the unmemoised
/// call count is the number of root-to-leaf PATHS.
///
/// **Only valid for one fixed `(v, bounds)` pair** — the result names `v`'s
/// coefficient and reads other symbols' intervals out of `bounds`, so every
/// construction site is inside one [`derive_var_bound`] call.
#[derive(Default)]
struct AffineMemo {
    map: HashMap<TermId, Option<(i128, IntInterval)>>,
    /// Memo misses — see [`LinFormMemo::expansions`].
    expansions: u64,
}

/// The structural linearization itself; every recursive call goes back through
/// [`affine_in`].
fn affine_in_uncached(
    arena: &TermArena,
    term: TermId,
    v: SymbolId,
    bounds: &BTreeMap<SymbolId, IntInterval>,
    depth: u32,
    memo: &mut AffineMemo,
) -> Option<(i128, IntInterval)> {
    match arena.node(term) {
        TermNode::IntConst(c) => Some((0, IntInterval::point(*c))),
        TermNode::Symbol(sym) => {
            if *sym == v {
                Some((1, IntInterval::point(0)))
            } else if arena.sort_of(term) == Sort::Int {
                bounds.get(sym).copied().map(|iv| (0, iv))
            } else {
                None
            }
        }
        TermNode::App { op, args } => {
            let args = args.clone();
            match op {
                Op::IntAdd => {
                    let (k1, r1) = affine_in(arena, args[0], v, bounds, depth + 1, memo)?;
                    let (k2, r2) = affine_in(arena, args[1], v, bounds, depth + 1, memo)?;
                    Some((k1.checked_add(k2)?, iv_add(r1, r2)?))
                }
                Op::IntSub => {
                    let (k1, r1) = affine_in(arena, args[0], v, bounds, depth + 1, memo)?;
                    let (k2, r2) = affine_in(arena, args[1], v, bounds, depth + 1, memo)?;
                    Some((k1.checked_sub(k2)?, iv_sub(r1, r2)?))
                }
                Op::IntNeg => {
                    let (k, r) = affine_in(arena, args[0], v, bounds, depth + 1, memo)?;
                    Some((k.checked_neg()?, iv_neg(r)?))
                }
                Op::IntMul => {
                    let (k1, r1) = affine_in(arena, args[0], v, bounds, depth + 1, memo)?;
                    let (k2, r2) = affine_in(arena, args[1], v, bounds, depth + 1, memo)?;
                    // The product is affine in `v` only if at least one factor is
                    // `v`-free (a constant coefficient). `v·v` (both `k≠0`) is
                    // nonlinear ⇒ decline.
                    match (k1, k2) {
                        (0, 0) => Some((0, iv_mul(r1, r2)?)),
                        // (k1·v + r1)·r2  with k2 = 0: factor-2 is `v`-free.
                        (k1, 0) => {
                            let c = const_of(r2)?;
                            Some((k1.checked_mul(c)?, iv_mul(r1, IntInterval::point(c))?))
                        }
                        // r1·(k2·v + r2) with k1 = 0: factor-1 is `v`-free.
                        (0, k2) => {
                            let c = const_of(r1)?;
                            Some((k2.checked_mul(c)?, iv_mul(IntInterval::point(c), r2)?))
                        }
                        _ => None,
                    }
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// A point interval's value, or `None` if it is not a single integer (a true
/// non-constant coefficient cannot be folded into a linear term soundly).
fn const_of(iv: IntInterval) -> Option<i128> {
    if iv.lo == iv.hi { Some(iv.lo) } else { None }
}

/// `ceil(a / b)` for nonzero `b`, with the true mathematical rounding; `None` on
/// overflow.
fn div_ceil(a: i128, b: i128) -> Option<i128> {
    if b == 0 {
        return None;
    }
    let q = a.checked_div(b)?;
    let r = a.checked_rem(b)?;
    if r != 0 && ((r > 0) == (b > 0)) {
        q.checked_add(1)
    } else {
        Some(q)
    }
}

/// `floor(a / b)` for nonzero `b`, with the true mathematical rounding; `None` on
/// overflow.
fn div_floor(a: i128, b: i128) -> Option<i128> {
    if b == 0 {
        return None;
    }
    let q = a.checked_div(b)?;
    let r = a.checked_rem(b)?;
    if r != 0 && ((r > 0) != (b > 0)) {
        q.checked_sub(1)
    } else {
        Some(q)
    }
}

/// A normalized affine integer form `sum coeffs[v]·v + constant`. Used by the
/// linear bound propagator; declines (never constructed) for any non-linear
/// subterm, so every form it carries is exact.
#[derive(Clone, Debug, Default)]
struct LinForm {
    coeffs: BTreeMap<SymbolId, i128>,
    constant: i128,
}

impl LinForm {
    fn constant(c: i128) -> Self {
        LinForm {
            coeffs: BTreeMap::new(),
            constant: c,
        }
    }

    fn symbol(s: SymbolId) -> Self {
        let mut coeffs = BTreeMap::new();
        coeffs.insert(s, 1);
        LinForm {
            coeffs,
            constant: 0,
        }
    }

    /// `self - other`, or `None` on `i128` overflow.
    fn sub(&self, other: &LinForm) -> Option<LinForm> {
        let mut coeffs = self.coeffs.clone();
        for (&s, &c) in &other.coeffs {
            let e = coeffs.entry(s).or_insert(0);
            *e = e.checked_sub(c)?;
        }
        Some(LinForm {
            coeffs,
            constant: self.constant.checked_sub(other.constant)?,
        })
    }

    /// `self + other`, or `None` on `i128` overflow.
    fn add(&self, other: &LinForm) -> Option<LinForm> {
        let mut coeffs = self.coeffs.clone();
        for (&s, &c) in &other.coeffs {
            let e = coeffs.entry(s).or_insert(0);
            *e = e.checked_add(c)?;
        }
        Some(LinForm {
            coeffs,
            constant: self.constant.checked_add(other.constant)?,
        })
    }

    /// `-self`, or `None` on `i128` overflow.
    fn neg(&self) -> Option<LinForm> {
        let mut coeffs = BTreeMap::new();
        for (&s, &c) in &self.coeffs {
            coeffs.insert(s, c.checked_neg()?);
        }
        Some(LinForm {
            coeffs,
            constant: self.constant.checked_neg()?,
        })
    }

    /// `self · c` (scalar), or `None` on `i128` overflow.
    fn scale(&self, c: i128) -> Option<LinForm> {
        let mut coeffs = BTreeMap::new();
        for (&s, &k) in &self.coeffs {
            coeffs.insert(s, k.checked_mul(c)?);
        }
        Some(LinForm {
            coeffs,
            constant: self.constant.checked_mul(c)?,
        })
    }
}

/// Per-walk memo for [`lin_form_memo`]: the exact affine form already computed
/// for a term, so a subterm reachable by many paths through the assertion
/// **DAG** is linearized once rather than once per path.
///
/// Without it the recursion is a *tree* walk over a DAG. `IntAdd`/`IntSub`/
/// `IntMul` each recurse into BOTH children, so on a `let`-shared chain of
/// depth `d` the number of root-to-leaf paths — and therefore of calls — is
/// `2^d`. The `depth > 256` guard below is **not** protection against this:
/// a depth cap bounds path LENGTH, not path COUNT, and at sharing depth 30
/// every one of the `2^30` calls sits at depth ≤ 30, so the cap never fires
/// (ADR-1940). Measured on `(let ((v0 (+ x 1))) (let ((v1 (+ v0 v0))) …))`
/// before this memo: 0.33 s at depth 21 doubling to 10.41 s at depth 26 and
/// `unknown` at 27 against a 10 s budget, where z3 and cvc5 answer `sat` in
/// 0.04 s at depth 40.
///
/// This is the fifth instance of the shape: `dpll_t::Abstractor` (`c4046c2d6`),
/// `dpll_lia::ArithAbstractor` (`8860e2a60`), `term_identity::identity_normal_form`
/// (ADR-1936), and now this one.
#[derive(Default)]
struct LinFormMemo {
    /// Term → its affine form, or `None` for a structural decline.
    map: HashMap<TermId, Option<LinForm>>,
    /// How many times the walk has EXPANDED a node (a memo miss), over the
    /// whole [`propagate_linear_bounds`] call.
    ///
    /// The memo is a *performance* claim, and a performance claim that nothing
    /// counts is a comment. This is the falsifiable form: with the memo the
    /// walk is linear in the DAG, so this stays within a small multiple of the
    /// number of distinct nodes, and
    /// `lin_form_expands_a_shared_dag_once_per_node` fails on the COUNT rather
    /// than on a wall time — a timing assertion on a loaded box is a coin flip,
    /// not a guard.
    expansions: u64,
}

/// Linearizes an `Int`-sorted `term` as an exact affine [`LinForm`], or `None`
/// if any subterm is non-linear (a product of two non-constant factors,
/// `div`/`mod`/`abs`/`bv2nat`/uninterpreted, …). Declining is always sound: no
/// bound is then derived from the atom containing it.
///
/// Memoising wrapper over [`lin_form_uncached`].
///
/// See [`LinFormMemo`] for why this exists. It cannot change an answer on any
/// term the unmemoised walk could answer at all: the affine form of a term
/// depends only on that term, and the `depth > 256` guard is re-checked here,
/// BEFORE the memo, so a too-deep occurrence still declines. The one behaviour
/// that does change is on a term whose arithmetic height exceeds 256 — there
/// the old walk always declined (the guard is a stack guard, not a semantic
/// one) and this one may now answer, from a subterm cached at a shallower
/// occurrence. That answer is exact by the same construction as every other:
/// only `checked_*` arithmetic over the four total linear operators, so
/// [`propagate_linear_bounds`]'s soundness argument is unchanged.
fn lin_form_memo(
    arena: &TermArena,
    term: TermId,
    depth: u32,
    memo: &mut LinFormMemo,
) -> Option<LinForm> {
    if depth > 256 {
        return None;
    }
    if let Some(hit) = memo.map.get(&term) {
        return hit.clone();
    }
    memo.expansions += 1;
    let computed = lin_form_uncached(arena, term, depth, memo);
    memo.map.insert(term, computed.clone());
    computed
}

/// The structural linearization itself; every recursive call goes back through
/// [`lin_form_memo`].
fn lin_form_uncached(
    arena: &TermArena,
    term: TermId,
    depth: u32,
    memo: &mut LinFormMemo,
) -> Option<LinForm> {
    match arena.node(term) {
        TermNode::IntConst(c) => Some(LinForm::constant(*c)),
        TermNode::Symbol(sym) if arena.sort_of(term) == Sort::Int => Some(LinForm::symbol(*sym)),
        TermNode::App { op, args } => {
            let args = args.clone();
            match op {
                Op::IntAdd => lin_form_memo(arena, args[0], depth + 1, memo)?.add(&lin_form_memo(
                    arena,
                    args[1],
                    depth + 1,
                    memo,
                )?),
                Op::IntSub => lin_form_memo(arena, args[0], depth + 1, memo)?.sub(&lin_form_memo(
                    arena,
                    args[1],
                    depth + 1,
                    memo,
                )?),
                Op::IntNeg => lin_form_memo(arena, args[0], depth + 1, memo)?.neg(),
                Op::IntMul => {
                    let a = lin_form_memo(arena, args[0], depth + 1, memo)?;
                    let b = lin_form_memo(arena, args[1], depth + 1, memo)?;
                    // Affine only if at least one factor is a pure constant.
                    if a.coeffs.is_empty() {
                        b.scale(a.constant)
                    } else if b.coeffs.is_empty() {
                        a.scale(b.constant)
                    } else {
                        None
                    }
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// Normalizes a top-level relational conjunct `l ⋈ r` (`⋈ ∈ {≤, <, ≥, >, =}` on
/// `Int`) into one or two `form ≤ 0` [`LinForm`] constraints, pushed onto `out`.
/// A non-relational or non-linear conjunct contributes nothing (sound). Integer
/// strictness is tightened exactly (`l < r ⇔ l − r + 1 ≤ 0`).
fn collect_le_zero_forms(
    arena: &TermArena,
    term: TermId,
    out: &mut Vec<LinForm>,
    memo: &mut LinFormMemo,
) {
    let TermNode::App { op, args } = arena.node(term) else {
        return;
    };
    if args.len() != 2 {
        return;
    }
    let (l, r) = (args[0], args[1]);
    if arena.sort_of(l) != Sort::Int || arena.sort_of(r) != Sort::Int {
        return;
    }
    let (Some(lf), Some(rf)) = (
        lin_form_memo(arena, l, 0, memo),
        lin_form_memo(arena, r, 0, memo),
    ) else {
        return;
    };
    // `diff = lin(l) - lin(r)` represents `l - r`.
    let Some(diff) = lf.sub(&rf) else {
        return;
    };
    // Push `form ≤ 0` for the requested relation. Strict `<`/`>` add 1 to the
    // constant (integers). `=` yields BOTH `diff ≤ 0` and `-diff ≤ 0`.
    let plus_one = |f: &LinForm| -> Option<LinForm> { f.add(&LinForm::constant(1)) };
    match op {
        Op::IntLe => out.push(diff),
        Op::IntGe => {
            if let Some(f) = diff.neg() {
                out.push(f);
            }
        }
        Op::IntLt => {
            if let Some(f) = plus_one(&diff) {
                out.push(f);
            }
        }
        Op::IntGt => {
            if let Some(f) = diff.neg().and_then(|n| plus_one(&n)) {
                out.push(f);
            }
        }
        Op::Eq => {
            out.push(diff.clone());
            if let Some(f) = diff.neg() {
                out.push(f);
            }
        }
        _ => {}
    }
}

/// The maximum of `c_v · v`'s upper bound over a `form ≤ 0` constraint, isolating
/// `v`: `c_v·v ≤ -k - Σ_{w≠v} min(c_w·w)`. Returns the numeric right-hand-side
/// upper bound, or `None` if a needed half-bound of some other variable is
/// missing or `i128` overflows.
fn constraint_rhs_max(
    form: &LinForm,
    v: SymbolId,
    lo: &HashMap<SymbolId, i128>,
    hi: &HashMap<SymbolId, i128>,
) -> Option<i128> {
    let mut acc = form.constant.checked_neg()?; // -k
    for (&w, &cw) in &form.coeffs {
        if w == v || cw == 0 {
            continue;
        }
        // min(c_w · w): positive coeff uses w's LOWER bound, negative its UPPER.
        let min_term = if cw > 0 {
            cw.checked_mul(*lo.get(&w)?)?
        } else {
            cw.checked_mul(*hi.get(&w)?)?
        };
        acc = acc.checked_sub(min_term)?;
    }
    Some(acc)
}

/// Deterministic iteration cap for the linear bound-propagation fixpoint.
const MAX_BOUND_PROP_ROUNDS: u32 = 256;

/// Tightens the `lo`/`hi` half-bound maps by interval bound propagation over the
/// linear `form ≤ 0` constraints extracted from `conjuncts`, to a fixpoint (round
/// cap [`MAX_BOUND_PROP_ROUNDS`]). All arithmetic is `checked_*` — an overflow
/// simply skips that derivation (sound decline). Every tightening is a valid
/// consequence of the (unconditional) conjuncts, so it can only prune models
/// that violate them, never a real one.
fn propagate_linear_bounds(
    arena: &TermArena,
    conjuncts: &[TermId],
    lo: &mut HashMap<SymbolId, i128>,
    hi: &mut HashMap<SymbolId, i128>,
    deadline: Option<Instant>,
) -> bool {
    let mut constraints: Vec<LinForm> = Vec::new();
    // ONE memo across every conjunct: `let`-sharing in an SMT-LIB file is
    // typically shared BETWEEN atoms as well as within one, and a per-atom memo
    // would re-expand the common spine once per atom.
    let mut memo = LinFormMemo::default();
    for &c in conjuncts {
        if axeyum_ir::stop::past_deadline(deadline) {
            return false;
        }
        collect_le_zero_forms(arena, c, &mut constraints, &mut memo);
    }
    if constraints.is_empty() {
        return true;
    }
    for _ in 0..MAX_BOUND_PROP_ROUNDS {
        let mut changed = false;
        for form in &constraints {
            if axeyum_ir::stop::past_deadline(deadline) {
                return false;
            }
            for (&v, &cv) in &form.coeffs {
                if cv == 0 {
                    continue;
                }
                let Some(rhs_max) = constraint_rhs_max(form, v, lo, hi) else {
                    continue;
                };
                if cv > 0 {
                    // c_v·v ≤ rhs_max, c_v > 0  ⇒  v ≤ floor(rhs_max / c_v).
                    if let Some(new_hi) = div_floor(rhs_max, cv) {
                        match hi.get(&v).copied() {
                            Some(cur) if new_hi >= cur => {}
                            _ => {
                                hi.insert(v, new_hi);
                                changed = true;
                            }
                        }
                    }
                } else {
                    // c_v·v ≤ rhs_max, c_v < 0  ⇒  v ≥ ceil(rhs_max / c_v).
                    if let Some(new_lo) = div_ceil(rhs_max, cv) {
                        match lo.get(&v).copied() {
                            Some(cur) if new_lo <= cur => {}
                            _ => {
                                lo.insert(v, new_lo);
                                changed = true;
                            }
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    true
}

/// Scratch state for [`accumulate_max_abs`]: the nodes already folded in, and
/// the interval memo shared across every node of the walk.
///
/// The walk recurses into EVERY argument of every `App`, so on a `let`-shared
/// DAG it is exponential in the sharing twice over — once in its own recursion
/// and again in the per-node `interval_of`, which is itself a branching walk
/// (ADR-1940). `visited` makes the outer walk linear in DISTINCT nodes;
/// `intervals` makes the inner one linear.
///
/// Revisiting a node is denotation-free for the outer walk: `max_abs` is a
/// max-fold, so a second visit to the same node can only re-contribute a
/// magnitude already folded in. Skipping it therefore yields the same
/// `max_abs` and the same `true`/`false`.
///
/// **Only valid while `bounds` is unchanged** — see [`IntervalMemo`].
#[derive(Default)]
struct MaxAbsWalk {
    visited: HashSet<TermId>,
    intervals: IntervalMemo,
    /// Memo misses of the OUTER walk: distinct nodes actually folded.
    expansions: u64,
}

/// Folds the maximum absolute value over every `Int`-arithmetic subterm of
/// `term` into `max_abs`. Returns `false` (caller declines) if any `Int`
/// subterm's interval is not computable — the exactness guarantee then cannot be
/// established. Non-`Int` subterms (Bool/BV structure, comparisons) are walked
/// for their `Int` children but contribute no magnitude themselves.
fn accumulate_max_abs(
    arena: &TermArena,
    term: TermId,
    bounds: &BTreeMap<SymbolId, IntInterval>,
    max_abs: &mut u128,
    depth: u32,
    walk: &mut MaxAbsWalk,
) -> bool {
    if depth > 1024 {
        return false;
    }
    // A node already folded in contributes nothing new to a max-fold. Checked
    // AFTER the depth guard so a too-deep occurrence still declines exactly as
    // before.
    if !walk.visited.insert(term) {
        return true;
    }
    walk.expansions += 1;
    if arena.sort_of(term) == Sort::Int {
        // Every Int subterm carries a width-`w` value at blast time, so EACH must
        // have a computable interval that the chosen width covers — a deeply
        // nested product (e.g. `x*x` inside `(x*x) - (x*x)`) can dominate even when
        // its parent's interval is tiny. So we record this node's magnitude AND
        // keep recursing into its children (rather than trusting the parent
        // interval to dominate).
        let Some(iv) = interval_of_memo(arena, term, bounds, 0, &mut walk.intervals) else {
            return false;
        };
        *max_abs = (*max_abs).max(iv.max_abs());
    }
    match arena.node(term) {
        TermNode::App { args, .. } => {
            let args = args.clone();
            for arg in args {
                if !accumulate_max_abs(arena, arg, bounds, max_abs, depth + 1, walk) {
                    return false;
                }
            }
            true
        }
        _ => true,
    }
}

/// Smallest signed bit-width whose range `[-2^(w-1), 2^(w-1) - 1]` strictly
/// contains every value of magnitude `≤ max_abs`, i.e. the smallest `w` with
/// `max_abs < 2^(w-1)`. `None` if no width `≤ 128` suffices.
fn covering_width(max_abs: u128) -> Option<u32> {
    // Need `2^(w-1) > max_abs`  ⇒  `w - 1 > log2(max_abs)`  ⇒
    // `w = bit_length(max_abs) + 1` (the extra bit is the sign). Guard the
    // `max_abs` magnitude so the strict-greater holds even at a power of two.
    let bits = 128 - max_abs.leading_zeros(); // bit_length(max_abs); 0 ⇒ 0
    let w = bits.checked_add(1)?; // + sign bit
    if w > 128 { None } else { Some(w.max(1)) }
}

/// Smallest integer bit-blast width tried by the ladder. A narrow width leaves no
/// room for a wraparound witness, so a small genuine solution (e.g. `x = 2` for
/// `x*x = 4`) is the only model and replays exactly.
const INT_BLAST_MIN_WIDTH: u32 = 4;

/// Top of the **dense** part of the ladder: every width in `[MIN, DENSE_MAX]` is
/// tried. Small witnesses (and the constants/products around them) live here —
/// e.g. `x = 5` for `x*x = 25` first replays at width 8 — so the dense range must
/// reach comfortably past the small-witness cases while staying cheap (the
/// multiplier blast grows steeply with width).
const INT_BLAST_DENSE_MAX_WIDTH: u32 = 16;

/// Largest integer bit-blast width tried by the ladder — a deterministic work cap.
/// Above [`INT_BLAST_DENSE_MAX_WIDTH`] only a couple of coarse widths are tried
/// (the wide-width multiplier solves are the expensive ones). A genuinely large or
/// unbounded nonlinear integer goal degrades to `Unknown` here rather than blasting
/// an ever-wider (and ever-heavier) multiplier mountain.
const INT_BLAST_MAX_WIDTH: u32 = DEFAULT_INT_WIDTH;

/// Top of the **escalation tail**: the widths tried ONLY after every rung up to
/// [`INT_BLAST_MAX_WIDTH`] has failed to produce a replaying model.
///
/// **Shipped equal to [`INT_BLAST_MAX_WIDTH`], so the tail is empty and the
/// ladder is byte-for-byte the ladder that shipped before ADR-1921.** This
/// constant exists to make the escalation *measurable*, not to perform it.
///
/// Why it is a lever and not a raise. The most common single reason `QF_NIA`
/// declines a file another solver decides is `bounded integer model overflowed
/// at width 32`: the ladder found a model, replayed it at exact precision,
/// found it false, and correctly refused. The textbook remedy is a wider rung.
/// Measured 2026-09-12 by lane QF-NIA-WIDTH, that remedy **does not pay on this
/// population** — the widened rungs mostly overflow again at 64, and the ones
/// that do not cost more budget than the division has. ADR-1921 records the
/// numbers; the lever is what lets the next lane re-run the experiment on a
/// different population without editing this file.
///
/// The tail can never slow a query the ladder already decides: the loop returns
/// on its FIRST replay-checked `Sat`, which by construction happens at a width
/// at or below [`INT_BLAST_MAX_WIDTH`], before any tail rung is built.
///
/// It is clamped by [`int_blast_ladder_widths`] to
/// [`axeyum_rewrite::MAX_INT_BLAST_WIDTH`] (64) because the blaster reads models
/// back through `i128` and returns a hard `InvalidWidth` **error** — not an
/// `unknown` — above that. 128-bit escalation is therefore not reachable at all
/// without a bigint model read-back; see ADR-1921.
const INT_BLAST_ESCALATION_MAX_WIDTH: u32 = INT_BLAST_MAX_WIDTH;

axeyum_ir::cap_lever! {
    /// The effective escalation-tail top: [`INT_BLAST_ESCALATION_MAX_WIDTH`],
    /// or `AXEYUM_INT_BLAST_ESCALATION_MAX_WIDTH`.
    ///
    /// Unset is the shipped ladder. Set it to `64` to arm the escalation tail
    /// (`AXEYUM_INT_BLAST_ESCALATION_MAX_WIDTH=64`) for an A/B without a
    /// rebuild. Values above [`axeyum_rewrite::MAX_INT_BLAST_WIDTH`] are
    /// clamped by [`int_blast_ladder_widths`] rather than passed to the
    /// blaster, which would be a hard error.
    fn int_blast_escalation_max_width() -> u32 =
        "AXEYUM_INT_BLAST_ESCALATION_MAX_WIDTH" or INT_BLAST_ESCALATION_MAX_WIDTH;
}

/// The ladder's width sequence, in the order it is tried.
///
/// Deterministic, finite: a dense narrow range (small witnesses, cheap blasts),
/// a sparse coarse tail up to `INT_BLAST_MAX_WIDTH = DEFAULT_INT_WIDTH` (always
/// reached, so the previous single-width-32 behaviour is preserved), then the
/// ADR-1921 **escalation tail** up to `escalation_top`. The middle is
/// intentionally thinned and the old `36`/`40` tail dropped — the wide
/// multiplier solves dominate the cost.
///
/// `escalation_top` is clamped to [`axeyum_rewrite::MAX_INT_BLAST_WIDTH`]:
/// above it `blast_integers` returns `IntBlastError::InvalidWidth`, which every
/// caller maps to a hard [`SolverError`] rather than to `unknown`. Separated
/// from the solve loop so the sequence itself is testable without a solve.
fn int_blast_ladder_widths(escalation_top: u32) -> Vec<u32> {
    let mut widths: Vec<u32> = (INT_BLAST_MIN_WIDTH..=INT_BLAST_DENSE_MAX_WIDTH).collect();
    let mut w = INT_BLAST_DENSE_MAX_WIDTH + 8;
    while w <= INT_BLAST_MAX_WIDTH {
        widths.push(w);
        w += 8;
    }
    // `DEFAULT_INT_WIDTH` must always be in the ladder (it is the historical single
    // width); add it if the coarse stride skipped it.
    if !widths.contains(&DEFAULT_INT_WIDTH) {
        widths.push(DEFAULT_INT_WIDTH);
    }
    // ESCALATION TAIL (ADR-1921), entered only after every rung above failed to
    // produce a replaying model — so a query the ladder already decides never
    // reaches it and cannot be slowed by it.
    let top = escalation_top.min(axeyum_rewrite::MAX_INT_BLAST_WIDTH);
    let mut w = INT_BLAST_MAX_WIDTH + 8;
    while w <= top {
        if !widths.contains(&w) {
            widths.push(w);
        }
        w += 8;
    }
    widths
}

/// The smallest ladder width at which `blast_integers` can admit `assertions`
/// at all, read from the query's own integer literals.
///
/// `encode_constant` (`axeyum-rewrite/src/int_blast.rs:603`) rejects the WHOLE
/// blast with `IntBlastError::ConstantOutOfRange` when a single integer literal
/// falls outside the signed range of the requested width. So every ladder rung
/// below the width of the query's largest literal is a decided failure before
/// it runs — and it is not free, because each rung clones the whole term DAG
/// first ([ADR-2030] measured 105–309 identical refusals per file, each behind
/// its own `arena.clone()`).
///
/// Returns `None` when no width this route accepts can hold the query: a
/// `WideIntConst` is outside `i128` entirely, and `MAX_INT_BLAST_WIDTH` is 64.
///
/// # Direction of error
///
/// The scan runs on the assertions as the ladder receives them, BEFORE the
/// array/function eliminations that `check_with_all_theories` performs inside
/// each rung. Those passes rewrite and add; they do not constant-fold. If one
/// ever did remove the largest literal, this floor would be too HIGH and would
/// skip a rung that could have been admitted — a completeness loss, never a
/// wrong verdict, and one the A/B's loss column is what gates.
fn ladder_admissible_width_floor(arena: &TermArena, assertions: &[TermId]) -> Option<u32> {
    use axeyum_ir::TermNode;

    let mut floor = INT_BLAST_MIN_WIDTH;
    let mut visited: std::collections::HashSet<TermId> = std::collections::HashSet::new();
    let mut stack: Vec<TermId> = assertions.to_vec();
    while let Some(term) = stack.pop() {
        if !visited.insert(term) {
            continue;
        }
        match arena.node(term) {
            // The same two's-complement range test `encode_constant` applies.
            TermNode::IntConst(value) => {
                let value = *value;
                let mut width = floor;
                loop {
                    let min = -(1_i128 << (width - 1));
                    let max = (1_i128 << (width - 1)) - 1;
                    if value >= min && value <= max {
                        break;
                    }
                    width += 1;
                    if width > axeyum_rewrite::MAX_INT_BLAST_WIDTH {
                        return None;
                    }
                }
                floor = floor.max(width);
            }
            // Outside `i128`: `WideConstantOutOfRange` at every width.
            TermNode::WideIntConst(_) => return None,
            TermNode::App { args, .. } => {
                for &arg in &**args {
                    stack.push(arg);
                }
            }
            _ => {}
        }
    }
    Some(floor)
}

/// ADR-2112's admissible-width floor, SHIPPED DISARMED.
///
/// `0` is the shipped arm and leaves [`int_blast_ladder_widths`]'s sequence
/// byte-identical; `AXEYUM_INT_BLAST_WIDTH_FLOOR=1` arms it. Anything but an
/// exact `1` is the shipped arm, so a typo cannot select an arm nobody chose.
///
/// It is a lever and not a default because the value it buys is a TIME saving
/// on rungs that cannot decide, and ADR-2106 measured the neighbouring time
/// saving on this same ladder at a ceiling of 3 files out of 115 undecided.
/// Nothing ships armed here until an interleaved A/B says what it is worth.
const INT_BLAST_WIDTH_FLOOR_ARMED: u32 = 0;

axeyum_ir::cap_lever! {
    /// [`INT_BLAST_WIDTH_FLOOR_ARMED`], or `AXEYUM_INT_BLAST_WIDTH_FLOOR`.
    fn int_blast_width_floor_enabled() -> u32 =
        "AXEYUM_INT_BLAST_WIDTH_FLOOR" or INT_BLAST_WIDTH_FLOOR_ARMED;
}

/// [`int_blast_ladder_widths`] with the rungs the query's literals have already
/// decided against removed, when the floor lever is armed.
///
/// **The last rung is always retained.** When the floor removes everything, the
/// ladder still runs one rung, so the `Unknown` a caller reads is produced by
/// the same code that produces it today rather than reconstructed here — a
/// reconstructed message is how a blocker census silently starts reading a
/// different string ([ADR-1980]). With the floor disarmed this returns
/// `widths` unchanged.
fn apply_admissible_width_floor(
    arena: &TermArena,
    assertions: &[TermId],
    widths: Vec<u32>,
    enabled: bool,
) -> Vec<u32> {
    if !enabled || widths.is_empty() {
        return widths;
    }
    // `None` is "no width can hold it": every rung would refuse, so keep the
    // last one and let it say so in its own words.
    let Some(floor) = ladder_admissible_width_floor(arena, assertions) else {
        return vec![widths[widths.len() - 1]];
    };
    let kept: Vec<u32> = widths.iter().copied().filter(|&w| w >= floor).collect();
    if kept.is_empty() {
        vec![widths[widths.len() - 1]]
    } else {
        kept
    }
}

/// Decides a pure-integer-arithmetic fallback query (the LIA engines above could
/// not settle it) by **iterating the bounded bit-blast width** over a deterministic,
/// trimmed ladder, returning the first replay-checked `Sat`.
///
/// The ladder is the dense range `[INT_BLAST_MIN_WIDTH, INT_BLAST_DENSE_MAX_WIDTH]`
/// (where small witnesses live and the narrow-width blast is cheap) followed by a
/// short coarse tail up to [`INT_BLAST_MAX_WIDTH`] (`= DEFAULT_INT_WIDTH`, always
/// reached, preserving the previous single-width default), then the **escalation
/// tail** up to [`INT_BLAST_ESCALATION_MAX_WIDTH`] (ADR-1921). The wide-width
/// multiplier solves are the expensive ones, so both tails are intentionally
/// sparse — this is the difference between a few-second bound and the old `~31`-width
/// multiplier-mountain hang.
///
/// The escalation tail is what a query reaches when every rung at or below the
/// historical single width produced a model that **failed exact-integer replay**
/// — the correct refusal whose only remedy is a wider bound. It cannot slow a
/// query the ladder already decides: the loop returns on the FIRST replay-checked
/// `Sat`, so a decided query never builds a tail rung at all.
///
/// When `config.timeout` is set, a wall-clock **deadline** is checked *before* each
/// width's solve; an exceeded deadline returns a graceful `Unknown(ResourceLimit)`
/// rather than spinning (the per-width multiplier blast can run far past the budget
/// otherwise — the timeout-honouring guarantee).
///
/// Soundness: [`check_with_all_theories`] only ever returns `Sat` after replaying
/// the projected model against the **original** assertions through the ground
/// evaluator, so accepting the first `Sat` from any width is sound regardless of
/// where it came from. A definite `Unsat` (only possible when no integers are
/// present, which is not this branch) transfers; an `Unknown` at every width
/// (including the genuinely-unbounded / no-integer-root cases like `x*x = 2`)
/// leaves the result `Unknown` — never a wrong `unsat`. The width set is fixed and
/// finite, so the work is deterministically bounded (no OOM-risking unbounded
/// widening).
///
/// ADR-2030 hoists the **width-independent** part of the per-rung admission test
/// out of the loop; see [`ladder_width_independent_admission_refusal`].
///
/// ONE BINARY, TWO ENV VALUES. `AXEYUM_BLAST_LADDER_ADMISSION=1` turns the hoist
/// ON; **unset is the shipped arm**. It fails closed: anything but an exact `1`
/// leaves the loop byte-identical.
fn blast_ladder_admission_hoist_enabled() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| {
        parse_blast_ladder_admission_hoist(
            std::env::var("AXEYUM_BLAST_LADDER_ADMISSION")
                .ok()
                .as_deref(),
        )
    })
}

/// The hoist lever's PARSE, split from the env lookup so the fail-closed guard
/// is a pure unit test. A `OnceLock`-backed reader resolves once per process, so
/// a test that sets the variable after any other test has already read it
/// measures the wrong arm and still passes — a guard that cannot fail.
fn parse_blast_ladder_admission_hoist(raw: Option<&str>) -> bool {
    raw.is_some_and(|value| value.trim() == "1")
}

/// The part of [`check_with_all_theories`]'s admission test that is decided
/// **before `width` is ever read** — array elimination, then the eager Ackermann
/// congruence-pair bound — evaluated ONCE for the whole ladder.
///
/// # Why this exists
///
/// [ADR-2020] ranked `combined theories: eager Ackermann bound of 64` the
/// **second** largest binding cause of our `UFLIA`/`UFNIA` ground-check failures
/// (17 of 78 replays, 21.8 %) and read it as a missing fallback: the same
/// constant selects a route at `auto.rs:4068` and hard-declines at
/// `combined.rs:86`, so "the lazy fallback that already exists for the other
/// caller is simply not offered to them".
///
/// The ordered `ACKPROBE` log refutes that reading. On all 13 files behind those
/// 17 replays the selector at `auto.rs:4068` **does** engage on the same term set
/// (12–23 engagements per file) and the lazy CEGAR **does** get its shot; it is
/// only after that route falls through that the query descends here. What the
/// census was ranking is not a cause at all — it is this ladder consulting a
/// width-independent admission test once per width rung and reporting the last
/// rung's refusal as the query's verdict. Measured per file: **105 to 309**
/// `combined.rs:86` refusals, every one of them identical, and each one preceded
/// by `let mut scratch = arena.clone();` — a copy of the whole file's term DAG
/// (14,235 nodes for a held set of 11, [ADR-2020] §5).
///
/// So the loop was not merely re-deriving a constant: it was paying an arena
/// clone and an array elimination per rung for an answer that cannot change with
/// `width`. This runs the two reductions once, on one clone, and stops.
///
/// # Carrying the message out
///
/// [ADR-1980]'s named prerequisite: a rung that converts another rung's refusal
/// must carry **that rung's own sentence** to whatever the ladder ends on, or a
/// blocker census silently starts reading a different string. The returned
/// `Unknown` therefore names THIS rung as the one that gave up, states how many
/// widths were skipped and why they could not have differed, and appends the
/// refusing bound's verbatim detail.
///
/// # Soundness
///
/// Width-independence is structural, not empirical: `check_with_all_theories`
/// binds `width` only at reduction 3, after both steps replicated here. So a
/// refusal at any rung is a refusal at every rung, and returning it up front can
/// only replace N identical `Unknown`s with one. The probe runs on a **clone**,
/// so no symbol or term it declares reaches the caller's arena. An
/// `eliminate_arrays` error is NOT interpreted here — the loop's own error
/// mapping is left to produce it — so the only behavioural difference is which
/// of two `Unknown`s a caller sees: a later rung could previously time out inside
/// reduction 1 and report `combined-theory timeout after array elimination`
/// instead. Both are `Unknown`; no verdict moves.
fn ladder_width_independent_admission_refusal(
    arena: &TermArena,
    assertions: &[TermId],
    widths: &[u32],
) -> Option<CheckResult> {
    ladder_width_independent_admission_refusal_with(
        arena,
        assertions,
        widths,
        blast_ladder_admission_hoist_enabled(),
    )
}

/// [`ladder_width_independent_admission_refusal`] with the lever passed in, so
/// both arms are reachable from one test binary without touching the process
/// environment (a `OnceLock` would pin whichever arm ran first).
fn ladder_width_independent_admission_refusal_with(
    arena: &TermArena,
    assertions: &[TermId],
    widths: &[u32],
    enabled: bool,
) -> Option<CheckResult> {
    if !enabled {
        return None;
    }
    let mut probe = arena.clone();
    let array_elim = axeyum_rewrite::eliminate_arrays(&mut probe, assertions).ok()?;
    let after_arrays = array_elim.assertions().to_vec();
    let CheckResult::Unknown(reason) =
        crate::euf::refuse_oversized_ackermann(&probe, &after_arrays, "combined theories")?
    else {
        return None;
    };
    Some(CheckResult::Unknown(UnknownReason {
        kind: reason.kind,
        detail: format!(
            "integer bit-blast width ladder: no width is attemptable — the admission test that \
             guards every rung is decided before `width` is read, so all {} rungs refuse \
             identically (each would have cloned the whole term DAG first). The refusing rung \
             said: {}",
            widths.len(),
            reason.detail
        ),
    }))
}

fn dispatch_int_blast_width_ladder(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<CheckResult, SolverError> {
    let widths = apply_admissible_width_floor(
        arena,
        assertions,
        int_blast_ladder_widths(int_blast_escalation_max_width()),
        int_blast_width_floor_enabled() == 1,
    );

    // Wall-clock deadline (only when a timeout is configured): each per-width
    // multiplier blast can otherwise run far past the configured budget. Checked
    // before each solve so the loop always terminates near the deadline with a
    // graceful `Unknown(ResourceLimit)` instead of hanging (mirrors nra.rs).
    let deadline = config.timeout.and_then(|t| Instant::now().checked_add(t));

    let mut last = CheckResult::Unknown(UnknownReason {
        kind: UnknownKind::Incomplete,
        detail: "bounded integer bit-blasting found no replaying model within the width ladder; \
                 widen the bound"
            .to_owned(),
    });
    if let Some(refusal) = ladder_width_independent_admission_refusal(arena, assertions, &widths) {
        return Ok(refusal);
    }
    for width in widths {
        if past_deadline(deadline) {
            return Ok(CheckResult::Unknown(UnknownReason::interrupted(
                "integer bit-blast width ladder: wall-clock timeout reached",
            )));
        }
        // Each width's bit-blast declares fresh `!int_bv_*` bit-vector symbols, whose
        // names collide across widths if reused on the same arena. Run every width on
        // an isolated **clone** of the arena: the original assertion `TermId`s and the
        // original (pre-clone) symbol `SymbolId`s are index-stable in the clone, so a
        // returned `Sat` model — keyed only by the originals — is valid in the caller's
        // arena unchanged.
        let mut scratch = arena.clone();
        let mut backend = SatBvBackend::new();
        // Bound each per-width solve by the budget REMAINING to the shared deadline,
        // not a fresh full `config.timeout`: a width entered just before the deadline
        // must not run a further full timeout past it. The between-width check above
        // then catches the loop promptly (mirrors the NRA path's remaining-deadline
        // sub-solves).
        let width_config = config_with_remaining_deadline(config, deadline);
        match check_with_all_theories(&mut backend, &mut scratch, assertions, width, &width_config)?
        {
            // Replay-checked by `check_with_all_theories`: a sound `Sat`.
            sat @ CheckResult::Sat(_) => return Ok(sat),
            // A definite `Unsat` (no integers present) transfers immediately. With
            // integers, the combined path reports `Unknown` for an in-range `unsat`,
            // so this arm only fires for the integer-free residue and is exact.
            CheckResult::Unsat => return Ok(CheckResult::Unsat),
            // Out of range at this width / overflowed replay: remember and widen.
            other @ CheckResult::Unknown(_) => last = other,
        }
    }
    Ok(last)
}

/// Decides a (possibly quantified) query by **finite-domain quantifier
/// expansion** (ADR-0016) followed by [`check_auto`].
///
/// Every quantifier over a finite domain is expanded to its conjunction/
/// disjunction of instances, the quantifier-free result is dispatched, and a
/// `sat` model is **replayed against the original quantified formula** through
/// the enumerating ground evaluator (the trust anchor — an expansion bug cannot
/// yield an unsound `sat`).
///
/// # Errors
///
/// Returns [`CheckResult::Unknown`] when a mathematically finite quantifier
/// domain exceeds the eager expansion budget. Returns
/// [`SolverError::Unsupported`] for a genuinely non-enumerable quantifier domain
/// or a query outside the supported fragment, or [`SolverError`] from the chosen
/// engine; a `sat` model that fails to replay is a [`SolverError::Backend`].
pub fn check_with_quantifiers(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<CheckResult, SolverError> {
    // Guarded-finite-`Int` pre-pass: a universal `∀x:Int. (lo<=x<=hi) => inner`
    // is *logically equivalent* to the finite conjunction `⋀_{v=lo}^{hi}
    // inner[x:=v]` (outside the range the implication is vacuously true), so this
    // exact rewrite lets the ordinary dispatch decide an `Int` universal that
    // finite-domain expansion alone rejects. It is strictly additive — only the
    // matched guarded shape is touched, every other assertion is passed through —
    // and equivalence-preserving, so both `sat` and `unsat` transfer. The trust
    // anchor below still replays the *original* (unrewritten) `assertions`.
    let (guard_expanded, guard_changed) = expand_guarded_int_universals(arena, assertions)?;

    // Inner-existential exposure: expanding `∀x:Int. (lo≤x≤hi) ⇒ ∃y. P(x, y)`
    // yields `⋀_{v} ∃y. P(v, y)` — a conjunction of *positive* existentials that
    // skolemization at the assertion root (`eliminate_top_existentials`, run once
    // near the top of `solve`) cannot reach, and which the finite-domain
    // `expand_quantifiers` cannot enumerate (the `∃y` is `Int`-sorted). Skolemize
    // these positive existentials to `P(v, gk_v)` for fresh constants — equisat
    // and equivalence-preserving for the `sat`/`unsat` verdict — so the ordinary
    // QF dispatch decides them. This runs **only** when the guarded pass actually
    // fired *and* a quantifier remains (strictly additive, no re-entry into the
    // quantifier dispatch — the work is inline), so it cannot loop. A quantifier
    // left un-skolemized (an existential in a non-positive position, or a residual
    // universal) keeps the original `expand_quantifiers` route and its sound
    // `Unsupported`-→-refutation fallback, never a wrong verdict.
    let mut skolem_counter = 0u32;
    let replay_base = if guard_changed && has_quantifier(arena, &guard_expanded) {
        let (skolemized, _) =
            skolemize_positive_existentials(arena, &guard_expanded, &mut skolem_counter)?;
        skolemized
    } else {
        guard_expanded
    };

    let expanded = match expand_quantifiers(arena, &replay_base) {
        Ok(expanded) => expanded,
        Err(QuantExpandError::UnsupportedDomain(
            sort @ (Sort::Bool | Sort::BitVec(_) | Sort::Float { .. }),
        )) => {
            return Ok(CheckResult::Unknown(UnknownReason {
                kind: UnknownKind::ResourceLimit,
                detail: format!(
                    "finite quantifier domain {sort} exceeds the eager expansion budget"
                ),
            }));
        }
        Err(QuantExpandError::UnsupportedDomain(sort)) => {
            return Err(SolverError::Unsupported(format!(
                "quantifier over non-enumerable domain {sort}"
            )));
        }
        Err(QuantExpandError::Ir(inner)) => {
            return Err(SolverError::Backend(inner.to_string()));
        }
    };

    // `unsat`/`unknown` of the equivalent quantifier-free formula carries over
    // to the original (expansion is equivalence-preserving).
    let model = match check_auto(arena, &expanded, config)? {
        CheckResult::Sat(model) => model,
        other => return Ok(other),
    };

    // Replay the *quantified* assertions through the enumerating evaluator — the
    // trust anchor for a quantified `sat`. We replay `replay_base`, the
    // equivalence/equisatisfiability-preserving rewrite of the originals: it is
    // the **same** `TermId`s as `assertions` wherever no rewrite fired (so
    // unchanged for the existing Bool/BitVec quantifier path), and where a
    // guarded-`Int` universal *was* rewritten it is the equivalent quantifier-free
    // conjunction (with any exposed inner `∃y` skolemized to a fresh witness the
    // model assigns) — which the enumerating evaluator can actually evaluate (it
    // has no `Int`-domain quantifier enumeration). The model satisfying
    // `⋀_v P(v, gk_v)` witnesses `⋀_v ∃y. P(v, y)`, i.e. the original
    // `∀x.(guard ⇒ ∃y. P)`, so this is just as strong a trust anchor as replaying
    // the original `forall`.
    let assignment = model.to_assignment();
    for &assertion in &replay_base {
        match eval(arena, assertion, &assignment) {
            Ok(Value::Bool(true)) => {}
            Ok(_) => {
                return Err(SolverError::Backend(format!(
                    "quantified sat model replay failed: assertion #{} not satisfied",
                    assertion.index()
                )));
            }
            Err(error) => {
                return Err(SolverError::Backend(format!(
                    "quantified sat model replay failed: assertion #{} evaluation error: {error}",
                    assertion.index()
                )));
            }
        }
    }
    Ok(CheckResult::Sat(model))
}

/// Maximum model-based instantiation rounds before reporting `unknown`.
const MAX_MBQI_ROUNDS: usize = 16;

/// Deterministic cap on accumulated MBQI instances: a universal whose instantiation
/// generates ever-deeper ground terms can grow each round's solve without bound, so
/// the loop bails to `unknown` past this many instances even with no wall-clock budget.
const MAX_MBQI_INSTANCES: usize = 4096;

/// Maximum free integer symbols whose ground values the quantified-UF model
/// finder may complete before ordinary MBQI refinement (ADR-0360).
const MAX_MBQI_FREE_INT_SYMBOLS: usize = 2;

/// Maximum complete value pool used for each ADR-0360 free integer symbol.
const MAX_MBQI_FREE_INT_VALUES: usize = 16;

/// Maximum complete Cartesian product searched by ADR-0360.
const MAX_MBQI_FREE_INT_TUPLES: usize = 256;

/// Maximum candidate solves in ADR-0364's SAT-only finite-profile completion.
const MAX_MBQI_PROFILE_COMPLETION_ROUNDS: usize = 32;

/// Maximum exact source instances accumulated by ADR-0364.
const MAX_MBQI_PROFILE_COMPLETION_INSTANCES: usize = 32;

/// A `Value` as a constant term (scalar sorts only).
fn value_to_const(arena: &mut TermArena, value: &Value) -> Option<TermId> {
    match value {
        Value::Bool(b) => Some(arena.bool_const(*b)),
        Value::Int(n) => Some(arena.int_const(*n)),
        Value::Real(r) => Some(arena.real_const(*r)),
        Value::Bv { width, value } => arena.bv_const(*width, *value).ok(),
        _ => None,
    }
}

/// Whether `term` is an atomic linear-arithmetic literal over the named `sort`
/// (`Int` or `Real`) that the model-based projection primitives (`mbp_lia` /
/// `mbp_lra`) can parse: a comparison or an `Eq` over operands of that sort, or
/// a single `BoolNot` of such a literal. A minimal duplicate of the recognizers
/// that already feed `mbp_*` (kept private to `pdr_lia.rs` / `pdr_lra.rs`); used
/// only to gate eligibility before calling `mbp_*`, which independently re-parses
/// and verifies, so an over-permissive match here is still sound.
fn is_arith_atom(arena: &TermArena, term: TermId, sort: Sort) -> bool {
    match arena.node(term) {
        TermNode::App {
            op: Op::BoolNot,
            args,
        } => is_arith_atom(arena, args[0], sort),
        TermNode::App {
            op: Op::IntLt | Op::IntLe | Op::IntGt | Op::IntGe,
            args,
        } => sort == Sort::Int && args.iter().all(|&a| arena.sort_of(a) == Sort::Int),
        TermNode::App {
            op: Op::RealLt | Op::RealLe | Op::RealGt | Op::RealGe,
            args,
        } => sort == Sort::Real && args.iter().all(|&a| arena.sort_of(a) == Sort::Real),
        TermNode::App { op: Op::Eq, args } => args.iter().all(|&a| arena.sort_of(a) == sort),
        _ => false,
    }
}

/// Flattens the negation `¬body` into a **conjunction** of negated arithmetic
/// literals over `sort`, returning the literal terms (already negated) or `None`
/// when `¬body` is not a pure conjunction of `LIA`/`LRA` atoms.
///
/// The common eligible shape is a clause `body = (ℓ₁ ∨ … ∨ ℓₙ)` whose negation
/// is `(¬ℓ₁ ∧ … ∧ ¬ℓₙ)` — e.g. `(x ≤ y ∨ x ≥ y+3)` ⇒ `(x > y ∧ x < y+3)`.
/// De Morgan is pushed through `∨` and double negation only; an `∧` under the
/// negation would make `¬body` disjunctive, so it declines (`None`).
fn negate_body_to_conjuncts(
    arena: &mut TermArena,
    body: TermId,
    sort: Sort,
) -> Result<Option<Vec<TermId>>, axeyum_ir::IrError> {
    let mut out = Vec::new();
    if collect_negation_conjuncts(arena, body, sort, &mut out)? {
        Ok(Some(out))
    } else {
        Ok(None)
    }
}

/// Recursive worker for [`negate_body_to_conjuncts`]: pushes the conjuncts of
/// `¬term` onto `out`. Returns `false` (decline) on any non-arithmetic /
/// non-conjunctive shape; `out` is then left in an unspecified partial state and
/// must be discarded by the caller.
fn collect_negation_conjuncts(
    arena: &mut TermArena,
    term: TermId,
    sort: Sort,
    out: &mut Vec<TermId>,
) -> Result<bool, axeyum_ir::IrError> {
    match arena.node(term) {
        // ¬(a ∨ b) = ¬a ∧ ¬b — distribute the negation over each disjunct.
        TermNode::App {
            op: Op::BoolOr,
            args,
        } => {
            let args = args.clone();
            for arg in args {
                if !collect_negation_conjuncts(arena, arg, sort, out)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        // ¬¬a = a — the inner term is itself a conjunct of ¬term.
        TermNode::App {
            op: Op::BoolNot,
            args,
        } => {
            let inner = args[0];
            if is_arith_atom(arena, inner, sort) {
                out.push(inner);
                Ok(true)
            } else {
                Ok(false)
            }
        }
        // A bare atom ℓ: ¬ℓ is one conjunct.
        _ => {
            if is_arith_atom(arena, term, sort) {
                let neg = arena.not(term)?;
                out.push(neg);
                Ok(true)
            } else {
                Ok(false)
            }
        }
    }
}

/// Collects the free symbols of `term` into `out` (deterministic, sorted).
fn collect_term_symbols(arena: &TermArena, term: TermId, out: &mut BTreeSet<SymbolId>) {
    let mut stack = vec![term];
    let mut seen = BTreeSet::new();
    while let Some(t) = stack.pop() {
        if !seen.insert(t) {
            continue;
        }
        match arena.node(t) {
            TermNode::Symbol(s) => {
                out.insert(*s);
            }
            TermNode::App { args, .. } => {
                let args = args.clone();
                stack.extend(args);
            }
            _ => {}
        }
    }
}

/// A [`Value`] as a ground constant term, restricted to the arithmetic sorts the
/// MBP witness path produces (`Int`/`Real`); `None` otherwise or on overflow.
fn arith_value_to_const(arena: &mut TermArena, value: &Value) -> Option<TermId> {
    match value {
        Value::Int(n) => Some(arena.int_const(*n)),
        Value::Real(r) => Some(arena.real_const(*r)),
        _ => None,
    }
}

/// MBP-driven model-based instantiation of `∀sym. body` (gap-analysis Gap 9).
///
/// Synthesizes a ground instance `body[sym := t]` whose witness `t` refutes the
/// universal at the current `model` even when it is *symbolic in another
/// variable* — the case the scalar candidate probe misses. The method projects
/// the negated body `∃sym. ¬body`:
///
/// 1. **Eligibility.** `¬body` must be a conjunction of `LRA` (real `sym`) or
///    `LIA` (int `sym`) literals; otherwise decline (`None`).
/// 2. **Witness sub-solve.** Fix every *other* variable of `¬body` to its
///    `model` value and solve the quantifier-free conjunction for a `sym`-witness
///    with the same `config`. `Unsat` ⇒ the universal holds at this model ⇒
///    decline; `Sat(M')` gives the witness model.
/// 3. **Project + witness.** Call `mbp_lia` / `mbp_lra` to *certify* the witness
///    region is a sound projection (best-effort: a decline does not block the
///    witness, since the instance is sound regardless — see soundness below) and
///    read the concrete witness `t = M'(sym)`.
/// 4. Build and return `body[sym := t]` (via [`replace_subterms`]).
///
/// **Soundness.** Every returned instance `body[sym := t]` is a logical
/// consequence of `∀sym. body` for *any* `t`, so the projection / sub-solve only
/// *chooses* a useful witness — a bad choice yields a redundant-but-true
/// instance, never an unsound one. The verdict-soundness rests entirely on the
/// caller's existing weakening invariant.
fn mbqi_instance_via_mbp(
    arena: &mut TermArena,
    sym: SymbolId,
    body: TermId,
    model: &Model,
    config: &SolverConfig,
) -> Option<TermId> {
    let sort = arena.symbol(sym).1;
    if sort != Sort::Int && sort != Sort::Real {
        return None;
    }
    // (1) Eligibility: ¬body must be a conjunction of LIA/LRA literals over `sym`.
    let neg_literals = negate_body_to_conjuncts(arena, body, sort).ok()??;
    if neg_literals.is_empty() {
        return None;
    }

    // (2) Witness sub-solve: fix the OTHER variables of ¬body to their model
    // values, then solve the conjunction for a `sym`-witness with the same config.
    let mut others = BTreeSet::new();
    for &lit in &neg_literals {
        collect_term_symbols(arena, lit, &mut others);
    }
    others.remove(&sym);
    let mut sub_query = neg_literals.clone();
    for other in &others {
        let value = model.get(*other)?;
        let var = arena.var(*other);
        let c = arith_value_to_const(arena, &value)?;
        let fixed = arena.eq(var, c).ok()?;
        sub_query.push(fixed);
    }
    let CheckResult::Sat(witness_model) = check_auto(arena, &sub_query, config).ok()? else {
        // Unsat / Unknown: no certified `sym`-witness under these fixings → decline.
        return None;
    };

    // (3) Project (best-effort certification — its decline does not block the
    // sound witness) and read the concrete witness `t = M'(sym)`.
    let _ = mbp_for_sort(arena, sort, &neg_literals, &witness_model, sym);
    let witness_value = witness_model.get(sym)?;
    let t = arith_value_to_const(arena, &witness_value)?;

    // (4) Build the ground instance `body[sym := t]`.
    let var = arena.var(sym);
    let mut map: HashMap<TermId, TermId> = HashMap::new();
    map.insert(var, t);
    let mut memo: HashMap<TermId, TermId> = HashMap::new();
    replace_subterms(arena, body, &map, &mut memo).ok()
}

/// Dispatches to the sort-appropriate model-based projection primitive,
/// returning whether the witness region certified (best-effort; the caller does
/// not require success).
fn mbp_for_sort(
    arena: &mut TermArena,
    sort: Sort,
    literals: &[TermId],
    model: &Model,
    sym: SymbolId,
) -> bool {
    match sort {
        Sort::Int => crate::mbp::mbp_lia(arena, literals, model, sym).is_some(),
        Sort::Real => crate::mbp::mbp_lra(arena, literals, model, sym).is_some(),
        _ => false,
    }
}

fn certify_mbqi_candidate(
    arena: &TermArena,
    assertions: &[TermId],
    universal_assertions: &[TermId],
    model: &Model,
) -> Result<Option<Model>, SolverError> {
    let (mut certified_model, certificates) = if let Some(certificates) =
        crate::mbqi_model_finder::certify_all_universals(arena, universal_assertions, model)
    {
        (model.clone(), certificates)
    } else if let Some(repaired) = crate::mbqi_model_finder::repair_and_certify_all_universals(
        arena,
        universal_assertions,
        model,
    ) {
        repaired
    } else {
        return Ok(None);
    };
    for certificate in certificates {
        certified_model.set_quantified_uf_model_sat_certificate(certificate);
    }
    crate::check_model(arena, assertions, &certified_model)
        .map(|accepted| accepted.then_some(certified_model))
}

/// Collects the one or two free `Int` symbols that occur in the exact assertion
/// sequence. Every leading universal binder is excluded; a non-`Int` free
/// scalar, no free scalar, or a wider symbol set makes ADR-0360 decline without
/// changing the ordinary MBQI path.
fn mbqi_free_int_symbols(
    arena: &TermArena,
    assertions: &[TermId],
    universal_assertions: &[TermId],
) -> Option<Vec<SymbolId>> {
    let mut binders = BTreeSet::new();
    for &assertion in universal_assertions {
        let mut matrix = assertion;
        let mut saw_binder = false;
        while let TermNode::App {
            op: Op::Forall(binder),
            args,
        } = arena.node(matrix)
        {
            let [body] = &**args else {
                return None;
            };
            saw_binder = true;
            binders.insert(*binder);
            matrix = *body;
        }
        if !saw_binder || has_quantifier(arena, &[matrix]) {
            return None;
        }
    }

    let mut symbols = BTreeSet::new();
    for &assertion in assertions {
        collect_term_symbols(arena, assertion, &mut symbols);
    }
    symbols.retain(|symbol| !binders.contains(symbol));
    if symbols.is_empty() || symbols.len() > MAX_MBQI_FREE_INT_SYMBOLS {
        return None;
    }
    if symbols
        .iter()
        .any(|symbol| arena.symbol(*symbol).1 != Sort::Int)
    {
        return None;
    }
    Some(symbols.into_iter().collect())
}

fn mbqi_free_int_base_values(
    arena: &TermArena,
    assertions: &[TermId],
    initial_model: &Model,
) -> BTreeSet<i128> {
    let mut values = BTreeSet::from([0]);
    for (_, value) in initial_model.iter() {
        if let Value::Int(integer) = value {
            values.insert(integer);
        }
    }

    let mut seen = BTreeSet::new();
    let mut stack: Vec<TermId> = assertions.iter().rev().copied().collect();
    while let Some(term) = stack.pop() {
        if !seen.insert(term) {
            continue;
        }
        match arena.node(term) {
            TermNode::IntConst(integer) => {
                values.insert(*integer);
            }
            TermNode::App { args, .. } => {
                stack.extend(args.iter().rev().copied());
            }
            _ => {}
        }
    }
    values
}

fn mbqi_close_free_int_value_pool(mut values: BTreeSet<i128>) -> Option<Vec<i128>> {
    let bases: Vec<i128> = values.iter().copied().collect();
    for base in bases {
        if let Some(predecessor) = base.checked_sub(1) {
            values.insert(predecessor);
        }
        if let Some(successor) = base.checked_add(1) {
            values.insert(successor);
        }
    }
    (values.len() <= MAX_MBQI_FREE_INT_VALUES).then(|| values.into_iter().collect())
}

/// Builds ADR-0360's complete, deterministic free-Int value pool. Overflow is
/// a decline, never truncation: truncating would make the measured Cartesian
/// search depend on insertion order rather than the preregistered policy.
fn mbqi_free_int_value_pool(
    arena: &TermArena,
    assertions: &[TermId],
    initial_model: &Model,
) -> Option<Vec<i128>> {
    mbqi_close_free_int_value_pool(mbqi_free_int_base_values(arena, assertions, initial_model))
}

/// Extends ADR-0360's raw scalar pool with ADR-0361's untrusted values from the
/// initial candidate: integer UF results and exact-source integer subterms that
/// evaluate without any quantified binder. The same neighbour closure and cap
/// apply once to the combined raw pool.
fn mbqi_evaluated_free_int_value_pool(
    arena: &TermArena,
    assertions: &[TermId],
    initial_model: &Model,
) -> Option<Vec<i128>> {
    let mut values = mbqi_free_int_base_values(arena, assertions, initial_model);
    for (_, function) in initial_model.functions() {
        if let Value::Int(integer) = function.default_value() {
            values.insert(integer);
        }
        for (_, value) in function.value_entries() {
            if let Value::Int(integer) = value {
                values.insert(*integer);
            }
        }
    }

    let mut seen = BTreeSet::new();
    let mut visit_order = Vec::new();
    let mut binders = BTreeSet::new();
    let mut stack: Vec<TermId> = assertions.iter().rev().copied().collect();
    while let Some(term) = stack.pop() {
        if !seen.insert(term) {
            continue;
        }
        visit_order.push(term);
        if let TermNode::App { op, args } = arena.node(term) {
            if let Op::Forall(symbol) | Op::Exists(symbol) = op {
                binders.insert(*symbol);
            }
            stack.extend(args.iter().rev().copied());
        }
    }

    let assignment = initial_model.to_assignment();
    let mut binder_dependent = BTreeSet::new();
    for term in visit_order.into_iter().rev() {
        let depends_on_binder = match arena.node(term) {
            TermNode::Symbol(symbol) => binders.contains(symbol),
            TermNode::App { args, .. } => args.iter().any(|arg| binder_dependent.contains(arg)),
            _ => false,
        };
        if depends_on_binder {
            binder_dependent.insert(term);
        } else if arena.sort_of(term) == Sort::Int
            && let Ok(Value::Int(integer)) = eval(arena, term, &assignment)
        {
            values.insert(integer);
        }
    }

    mbqi_close_free_int_value_pool(values)
}

/// Clones `config` with only the time remaining under the caller-owned MBQI
/// deadline. `None` means the shared deadline has already expired.
fn mbqi_config_with_deadline(
    config: &SolverConfig,
    deadline: Option<Instant>,
) -> Option<SolverConfig> {
    let mut candidate = config.clone();
    if let Some(deadline) = deadline {
        let remaining = deadline.checked_duration_since(Instant::now())?;
        if remaining.is_zero() {
            return None;
        }
        candidate.timeout = Some(remaining);
    }
    Some(candidate)
}

#[derive(Default)]
struct MbqiGroundComponent {
    assertions: Vec<TermId>,
    symbols: BTreeSet<SymbolId>,
    functions: BTreeSet<FuncId>,
}

fn mbqi_ground_dependencies(
    arena: &TermArena,
    assertion: TermId,
) -> (BTreeSet<SymbolId>, BTreeSet<FuncId>) {
    let mut symbols = BTreeSet::new();
    let mut functions = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let mut stack = vec![assertion];
    while let Some(term) = stack.pop() {
        if !seen.insert(term) {
            continue;
        }
        match arena.node(term) {
            TermNode::Symbol(symbol) => {
                symbols.insert(*symbol);
            }
            TermNode::App { op, args } => {
                if let Op::Apply(function) = op {
                    functions.insert(*function);
                }
                stack.extend(args.iter().copied());
            }
            _ => {}
        }
    }
    (symbols, functions)
}

fn mbqi_disjoint_ground_components(
    arena: &TermArena,
    assertions: &[TermId],
) -> Vec<MbqiGroundComponent> {
    let mut components: Vec<MbqiGroundComponent> = Vec::new();
    for &assertion in assertions {
        let (mut symbols, mut functions) = mbqi_ground_dependencies(arena, assertion);
        let mut component_assertions = vec![assertion];
        let mut index = 0;
        while index < components.len() {
            if symbols.is_disjoint(&components[index].symbols)
                && functions.is_disjoint(&components[index].functions)
            {
                index += 1;
                continue;
            }
            let component = components.remove(index);
            component_assertions.extend(component.assertions);
            symbols.extend(component.symbols);
            functions.extend(component.functions);
            index = 0;
        }
        component_assertions.sort_unstable();
        components.push(MbqiGroundComponent {
            assertions: component_assertions,
            symbols,
            functions,
        });
    }
    components
}

/// Gives MBQI a ground seed when a conjunction contains independent theory
/// components that the monolithic dispatcher cannot yet combine. Each connected
/// component is decided normally; `unsat` transfers from any conjunct, while
/// `sat` is returned only after the merged source model replays every exact
/// ground assertion. This is candidate generation, not quantified evidence.
fn check_mbqi_ground_seed(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    deadline: Option<Instant>,
) -> Result<CheckResult, SolverError> {
    let original = check_auto(arena, assertions, config);
    if matches!(&original, Ok(CheckResult::Sat(_) | CheckResult::Unsat)) {
        return original;
    }

    let components = mbqi_disjoint_ground_components(arena, assertions);
    if components.len() < 2 {
        return original;
    }
    let mut combined = Model::new();
    for component in components {
        let Some(component_config) = mbqi_config_with_deadline(config, deadline) else {
            return original;
        };
        match check_auto(arena, &component.assertions, &component_config) {
            Ok(CheckResult::Unsat) => return Ok(CheckResult::Unsat),
            Ok(CheckResult::Sat(model)) => {
                for symbol in component.symbols {
                    if let Some(value) = model.get(symbol) {
                        combined.set(symbol, value);
                    }
                }
                for function in component.functions {
                    if let Some(value) = model.function(function) {
                        combined.set_function(function, value.clone());
                    }
                }
                for (numerator, quotient) in model.real_div_zeros() {
                    combined.set_real_div_zero(numerator, quotient);
                }
            }
            Ok(CheckResult::Unknown(_)) | Err(_) => return original,
        }
    }
    if matches!(crate::check_model(arena, assertions, &combined), Ok(true)) {
        Ok(CheckResult::Sat(combined))
    } else {
        original
    }
}

/// ADR-0360's SAT-only free-Int candidate completion. Temporary equalities are
/// submitted only to the untrusted quantifier-free model generator. Any result
/// other than a candidate that independently certifies and replays against the
/// exact original assertion sequence is ignored.
fn complete_mbqi_free_int_candidate(
    arena: &mut TermArena,
    assertions: &[TermId],
    universal_assertions: &[TermId],
    ground: &[TermId],
    initial_model: &Model,
    config: &SolverConfig,
    deadline: Option<Instant>,
) -> Option<Model> {
    let symbols = mbqi_free_int_symbols(arena, assertions, universal_assertions)?;
    let values = mbqi_free_int_value_pool(arena, assertions, initial_model)?;
    complete_mbqi_free_int_candidate_for_values(
        arena,
        assertions,
        universal_assertions,
        ground,
        &symbols,
        &values,
        config,
        deadline,
    )
}

#[allow(clippy::too_many_arguments)]
fn complete_mbqi_free_int_candidate_for_values(
    arena: &mut TermArena,
    assertions: &[TermId],
    universal_assertions: &[TermId],
    ground: &[TermId],
    symbols: &[SymbolId],
    values: &[i128],
    config: &SolverConfig,
    deadline: Option<Instant>,
) -> Option<Model> {
    let tuple_count = values
        .len()
        .checked_pow(u32::try_from(symbols.len()).ok()?)?;
    if tuple_count > MAX_MBQI_FREE_INT_TUPLES {
        return None;
    }

    for tuple_index in 0..tuple_count {
        let candidate_config = mbqi_config_with_deadline(config, deadline)?;
        let mut remaining_index = tuple_index;
        let mut chosen = vec![0; symbols.len()];
        for slot in (0..symbols.len()).rev() {
            chosen[slot] = values[remaining_index % values.len()];
            remaining_index /= values.len();
        }

        let mut candidate_query = ground.to_vec();
        for (&symbol, &value) in symbols.iter().zip(&chosen) {
            let variable = arena.var(symbol);
            let constant = arena.int_const(value);
            let fixing = arena.eq(variable, constant).ok()?;
            candidate_query.push(fixing);
        }
        let Ok(CheckResult::Sat(candidate_model)) =
            check_auto(arena, &candidate_query, &candidate_config)
        else {
            continue;
        };
        if past_deadline(deadline) {
            return None;
        }
        if let Ok(Some(certified)) =
            certify_mbqi_candidate(arena, assertions, universal_assertions, &candidate_model)
        {
            return Some(certified);
        }
    }
    None
}

/// ADR-0361's additive evaluated-value retry. The ADR-0360 pool has already
/// been exhausted before this is called, so an identical or overflowing pool
/// declines without repeating work.
fn complete_mbqi_evaluated_free_int_candidate(
    arena: &mut TermArena,
    assertions: &[TermId],
    universal_assertions: &[TermId],
    ground: &[TermId],
    initial_model: &Model,
    config: &SolverConfig,
    deadline: Option<Instant>,
) -> Option<Model> {
    let symbols = mbqi_free_int_symbols(arena, assertions, universal_assertions)?;
    let baseline_values = mbqi_free_int_value_pool(arena, assertions, initial_model)?;
    let values = mbqi_evaluated_free_int_value_pool(arena, assertions, initial_model)?;
    if values == baseline_values {
        return None;
    }
    complete_mbqi_free_int_candidate_for_values(
        arena,
        assertions,
        universal_assertions,
        ground,
        &symbols,
        &values,
        config,
        deadline,
    )
}

/// Accepts only a fixed-query SAT candidate that independently replays against
/// the exact unfixed assertion sequence. In particular, fixed-query UNSAT does
/// not transfer: the temporary scalar equality strengthened that query.
fn replay_one_level_fixed_mbqi_candidate(
    arena: &TermArena,
    assertions: &[TermId],
    result: CheckResult,
) -> Result<Option<Model>, SolverError> {
    let CheckResult::Sat(model) = result else {
        return Ok(None);
    };
    crate::check_model(arena, assertions, &model).map(|accepted| accepted.then_some(model))
}

/// ADR-0363's additive source-guided default repair. Candidate values and
/// defaults remain untrusted; every universal receives an independent
/// finite-profile certificate and the exact full source is replayed here.
fn complete_mbqi_source_guided_default_candidate(
    arena: &TermArena,
    assertions: &[TermId],
    universal_assertions: &[TermId],
    initial_model: &Model,
    deadline: Option<Instant>,
) -> Result<Option<Model>, SolverError> {
    let Some((mut repaired, certificates)) =
        crate::mbqi_model_finder::repair_and_certify_all_universals_with_source_int_values(
            arena,
            assertions,
            universal_assertions,
            initial_model,
            deadline,
        )
    else {
        return Ok(None);
    };
    for certificate in certificates {
        repaired.set_quantified_uf_model_sat_certificate(certificate);
    }
    crate::check_model(arena, assertions, &repaired).map(|accepted| accepted.then_some(repaired))
}

/// ADR-0364's post-decline SAT-only finite-profile completion loop. Every QF
/// solve and source-definition rewrite is untrusted candidate generation; only
/// the independent finite-profile certificates plus exact full replay can
/// return a model.
fn complete_mbqi_profile_guided_candidate(
    arena: &mut TermArena,
    assertions: &[TermId],
    universal_assertions: &[TermId],
    ground: &[TermId],
    config: &SolverConfig,
    deadline: Option<Instant>,
) -> Option<Model> {
    let [universal] = universal_assertions else {
        return None;
    };
    let TermNode::App {
        op: Op::Forall(binder),
        args,
    } = arena.node(*universal)
    else {
        return None;
    };
    let [body] = &**args else {
        return None;
    };
    if arena.symbol(*binder).1 != Sort::Int {
        return None;
    }
    let binder = *binder;
    let body = *body;
    let universal = *universal;
    let mut instances = Vec::new();

    for _ in 0..MAX_MBQI_PROFILE_COMPLETION_ROUNDS {
        let candidate_config = mbqi_config_with_deadline(config, deadline)?;
        let mut query = ground.to_vec();
        query.extend(instances.iter().copied());
        let Ok(CheckResult::Sat(candidate)) = check_auto(arena, &query, &candidate_config) else {
            return None;
        };
        if past_deadline(deadline) {
            return None;
        }
        let candidate = crate::mbqi_model_finder::complete_profile_guided_int_candidate(
            arena, universal, &candidate,
        )?;

        if let Some(certificates) = crate::mbqi_model_finder::certify_all_universals(
            arena,
            universal_assertions,
            &candidate,
        ) {
            let mut certified = candidate.clone();
            for certificate in certificates {
                certified.set_quantified_uf_model_sat_certificate(certificate);
            }
            if !past_deadline(deadline)
                && matches!(crate::check_model(arena, assertions, &certified), Ok(true))
            {
                return Some(certified);
            }
        }

        let falsifier = crate::quant_uf_model_sat_cert::first_quantified_uf_model_falsifier(
            arena, universal, &candidate,
        )?;
        let constant = value_to_const(arena, &falsifier)?;
        let variable = arena.var(binder);
        let replacements = HashMap::from([(variable, constant)]);
        let instance = replace_subterms(arena, body, &replacements, &mut HashMap::new()).ok()?;
        if !push_mbqi_profile_completion_instance(&mut instances, instance) {
            return None;
        }
    }
    None
}

fn push_mbqi_profile_completion_instance(instances: &mut Vec<TermId>, instance: TermId) -> bool {
    if instances.len() >= MAX_MBQI_PROFILE_COMPLETION_INSTANCES || instances.contains(&instance) {
        return false;
    }
    instances.push(instance);
    true
}

/// ADR-0362's structurally one-level, first-candidate fixed-query retry. The
/// inner MBQI entry is invoked with this retry disabled, so the shared deadline
/// is not the only recursion bound. Only one exact-source free `Int` and the
/// first ordered evaluated value are admitted; broader scalar search remains a
/// one-shot ADR-0360/0361 mechanism.
#[allow(clippy::too_many_arguments)]
fn complete_mbqi_one_level_fixed_candidate(
    arena: &mut TermArena,
    assertions: &[TermId],
    universal_assertions: &[TermId],
    initial_model: &Model,
    config: &SolverConfig,
    deadline: Option<Instant>,
) -> Result<Option<Model>, SolverError> {
    let Some(symbols) = mbqi_free_int_symbols(arena, assertions, universal_assertions) else {
        return Ok(None);
    };
    let [symbol] = symbols.as_slice() else {
        return Ok(None);
    };
    let Some(value) = mbqi_evaluated_free_int_value_pool(arena, assertions, initial_model)
        .and_then(|values| values.into_iter().next())
    else {
        return Ok(None);
    };

    let Some(candidate_config) = mbqi_config_with_deadline(config, deadline) else {
        return Ok(None);
    };
    let variable = arena.var(*symbol);
    let constant = arena.int_const(value);
    let fixing = arena.eq(variable, constant)?;
    let mut fixed_assertions = assertions.to_vec();
    fixed_assertions.push(fixing);
    let result = prove_unsat_by_mbqi_inner(
        arena,
        &fixed_assertions,
        &candidate_config,
        false,
        &mut false,
    )?;
    replay_one_level_fixed_mbqi_candidate(arena, assertions, result)
}

/// Model-based quantifier instantiation (MBQI): a refutation loop for top-level
/// universals over infinite domains. Each round decides `ground ∧ instances`; on
/// a `sat` candidate, every single-binder universal `∀x. body` is checked against
/// the model at the values the model assigns (its candidate instantiation set), and any
/// instance the model **falsifies** — a consequence of the universal that the
/// model violates — is added, blocking that model. `unsat` of the augmented
/// (still-implied) query transfers soundly; if no universal can be refined the
/// result is `unknown`. A leading multi-binder block gets one SAT-only finite-
/// profile candidate attempt before this loop and otherwise falls back to
/// E-matching.
///
/// # Errors
///
/// Returns [`SolverError`] from the underlying engine or an internal builder.
#[allow(clippy::too_many_lines)]
pub fn prove_unsat_by_mbqi(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<CheckResult, SolverError> {
    prove_unsat_by_mbqi_inner(arena, assertions, config, true, &mut false)
}

/// [`prove_unsat_by_mbqi`], additionally reporting whether the MBQI refutation
/// loop was ever ENTERED on this query (ADR-2114).
///
/// # Why the dispatcher needs this and the message cannot supply it
///
/// `auto.rs`'s quantified arm labels any `Err(Unsupported)` coming back from
/// MBQI as `mbqi declined an unsupported fragment: …`. That label is a
/// statement about which engine refused, and it is **wrong on most queries
/// that print it**: `prove_unsat_by_mbqi_inner` hands the whole query to
/// `prove_unsat_by_ematching` at five shape guards before its loop is reached,
/// and e-matching decides its instantiated query with a plain ground
/// `check_auto` under a `?` ([`decide_instantiation`]). A refusal from the
/// quantifier-FREE closure therefore arrives at the label wearing MBQI's name.
///
/// Measured over 134 `AUFDTLIRA` files (the 55 [ADR-2090] cores and the 79
/// undecided originals, `bench-results/dt-quant-trace-20260915/`): 17 rows
/// print a datatype wording behind that prefix and **16 of the 17 never entered
/// the loop**. Population-wide the loop runs on **2 of 134**.
///
/// This is a flag rather than a scan of the `detail` string, for the reason the
/// caller already states: reading a classification back out of prose is
/// ADR-2060's defect. The flag is telemetry only — no caller branches on it,
/// and the string it produces is appended AFTER the existing sentence so every
/// committed census that greps the prefix, or the datatype sentence itself,
/// matches exactly as before.
///
/// # Errors
///
/// Returns [`SolverError`] from the underlying engine or an internal builder.
fn prove_unsat_by_mbqi_reporting(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    entered_loop: &mut bool,
) -> Result<CheckResult, SolverError> {
    prove_unsat_by_mbqi_inner(arena, assertions, config, true, entered_loop)
}

/// The sentence appended to a `mbqi declined …` refusal when MBQI's refutation
/// loop never ran (ADR-2114). Empty when it did.
///
/// Named rather than inlined so a test can assert on the same bytes the
/// dispatcher emits — a test that re-spells the string it is checking passes
/// while the shipped message says something else.
pub(crate) const MBQI_LOOP_NOT_ENTERED_NOTE: &str = " [ADR-2114: MBQI's refutation loop was never entered on this query -- a \
     quantifier SHAPE guard handed it to e-matching, so the fragment named \
     above was refused by the ground closure below, not by the model finder]";

/// Which note the refusal sentence carries, given whether MBQI's refutation
/// loop ran (ADR-2114).
///
/// A named function rather than an `if` at the call site, so the SELECTION is
/// reachable from a test. Pinning only the constant would leave the two arms
/// swappable with everything green — and a correction firing on exactly the
/// queries it should not is worse than none: it would relabel the 2 of 134
/// rows where MBQI really did run and clear the 132 where it did not.
pub(crate) fn mbqi_loop_note(entered_loop: bool) -> &'static str {
    if entered_loop {
        ""
    } else {
        MBQI_LOOP_NOT_ENTERED_NOTE
    }
}

/// Names the exit `prove_unsat_by_mbqi_inner` takes, under `AXEYUM_QPROBE`.
///
/// Diagnostic only: it never alters routing, budgets, or verdicts. This exists
/// because the rung's own `qtrace` line cannot distinguish "the MBQI refutation
/// loop ran and failed" from "a shape guard fired and the call was e-matching
/// all along" -- the two are the same `Ok(Unknown)` at the call site, and they
/// are completely different findings.
fn mbqi_shape_probe(reason: &str, universals: usize, ground: usize) {
    if std::env::var_os("AXEYUM_QPROBE").is_some() {
        eprintln!(
            "[mbqi-shape] exit={reason} single_binder_universals={universals} ground={ground}"
        );
    }
}

/// One-pass census of the assertion shapes `prove_unsat_by_mbqi_inner` is
/// handed, under `AXEYUM_QPROBE`. Diagnostic only.
///
/// The exit probe says which guard fired first; this says how much of the
/// assertion set that guard is standing between MBQI and, so a fix can be
/// priced. Buckets are exclusive and named for what the loop would need:
///
/// - `qf` — no quantifier: ground, usable as-is.
/// - `prenex1` — `forall x. <quantifier-free>`: the ONLY shape the refutation
///   loop accepts.
/// - `prenexN` — `forall x…z. <quantifier-free>`, N > 1: prenex but rejected by
///   the `prefix.len() == 1` split at `auto.rs`'s universal collection.
/// - `nested` — a `Forall` whose matrix still holds a quantifier after the
///   prefix is peeled.
/// - `other` — not a top-level `Forall` but contains a quantifier.
fn mbqi_assertion_census(arena: &TermArena, assertions: &[TermId]) {
    if std::env::var_os("AXEYUM_QPROBE").is_none() {
        return;
    }
    let (mut qf, mut prenex1, mut prenex_n, mut nested, mut other) = (0, 0, 0, 0, 0);
    let mut widths: Vec<usize> = Vec::new();
    // Of the `prenex1` universals -- the only shape the refutation loop takes --
    // how many bind a sort `value_to_const` can write a constant for.
    let mut prenex1_representable = 0usize;
    let mut prenex1_uninterpreted = 0usize;
    for &a in assertions {
        if matches!(
            arena.node(a),
            TermNode::App {
                op: Op::Forall(_),
                ..
            }
        ) {
            let mut width = 0usize;
            let mut matrix = a;
            let mut first_binder = None;
            while let TermNode::App {
                op: Op::Forall(sym),
                args,
            } = arena.node(matrix)
            {
                let [body] = &**args else { break };
                if first_binder.is_none() {
                    first_binder = Some(*sym);
                }
                width += 1;
                matrix = *body;
            }
            if has_quantifier(arena, &[matrix]) {
                nested += 1;
            } else if width == 1 {
                prenex1 += 1;
                widths.push(width);
                if let Some(sym) = first_binder {
                    match arena.symbol(sym).1 {
                        Sort::Uninterpreted(_) => prenex1_uninterpreted += 1,
                        Sort::Bool | Sort::Int | Sort::Real | Sort::BitVec(_) => {
                            prenex1_representable += 1;
                        }
                        _ => {}
                    }
                }
            } else {
                prenex_n += 1;
                widths.push(width);
            }
        } else if has_quantifier(arena, &[a]) {
            other += 1;
        } else {
            qf += 1;
        }
    }
    let max_width = widths.iter().copied().max().unwrap_or(0);
    eprintln!(
        "[mbqi-census] assertions={} qf={qf} prenex1={prenex1} prenexN={prenex_n} \
nested={nested} other={other} max_prenex_width={max_width} \
prenex1_representable={prenex1_representable} \
prenex1_uninterpreted={prenex1_uninterpreted}",
        assertions.len()
    );
}

/// Per-round instantiation accounting for the MBQI refutation loop, under
/// `AXEYUM_QPROBE`. Diagnostic only.
///
/// `unrepresentable` is the count of candidate values the model FALSIFIED the
/// body at -- a genuine refinement -- that were then dropped because
/// [`value_to_const`] has no case for their sort. It is the difference between
/// "MBQI found nothing to instantiate" and "MBQI found it and could not write
/// it down".
fn mbqi_instance_probe(
    round: usize,
    universals: usize,
    candidates: usize,
    falsified: usize,
    unrepresentable: usize,
    instances: usize,
) {
    if std::env::var_os("AXEYUM_QPROBE").is_some() {
        eprintln!(
            "[mbqi-inst] round={round} universals={universals} candidates={candidates} \
falsified={falsified} unrepresentable={unrepresentable} instances={instances}"
        );
    }
}

#[allow(clippy::too_many_lines)]
fn prove_unsat_by_mbqi_inner(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
    allow_outer_candidate_retries: bool,
    // Set to `true` at the one point the refutation loop is entered, and never
    // read here. See [`prove_unsat_by_mbqi_reporting`] (ADR-2114) — this is
    // telemetry, never a branch condition, so it cannot change a verdict.
    entered_loop: &mut bool,
) -> Result<CheckResult, SolverError> {
    // Split into ground assertions and top-level universal prefixes. The
    // refutation loop below remains single-binder. Multi-binder prefixes get a
    // separately checked SAT-only candidate attempt, then defer to E-matching.
    let mut ground: Vec<TermId> = Vec::new();
    let mut universals: Vec<(axeyum_ir::SymbolId, TermId)> = Vec::new();
    let mut universal_assertions: Vec<TermId> = Vec::new();
    let mut has_multi_binder_prefix = false;
    mbqi_assertion_census(arena, assertions);
    for &a in assertions {
        if matches!(
            arena.node(a),
            TermNode::App {
                op: Op::Forall(_),
                ..
            }
        ) {
            let mut prefix = Vec::new();
            let mut matrix = a;
            while let TermNode::App {
                op: Op::Forall(sym),
                args,
            } = arena.node(matrix)
            {
                let [body] = &**args else {
                    mbqi_shape_probe("forall-arity", 0, 0);
                    return prove_unsat_by_ematching(arena, assertions, config);
                };
                prefix.push(*sym);
                matrix = *body;
            }
            if has_quantifier(arena, &[matrix]) {
                mbqi_shape_probe("nested-binder-in-matrix", 0, 0);
                return prove_unsat_by_ematching(arena, assertions, config);
            }
            if prefix.len() == 1 {
                universals.push((prefix[0], matrix));
            } else {
                has_multi_binder_prefix = true;
            }
            universal_assertions.push(a);
        } else if has_quantifier(arena, &[a]) {
            mbqi_shape_probe("quantifier-below-top-level", 0, 0);
            return prove_unsat_by_ematching(arena, assertions, config);
        } else {
            ground.push(a);
        }
    }
    if universal_assertions.is_empty() {
        // No top-level universal to instantiate; defer to the trigger fallback.
        mbqi_shape_probe("no-top-level-universal", 0, ground.len());
        return prove_unsat_by_ematching(arena, assertions, config);
    }

    if has_multi_binder_prefix {
        match check_auto(arena, &ground, config)? {
            CheckResult::Sat(model) => {
                if let Some(model) =
                    certify_mbqi_candidate(arena, assertions, &universal_assertions, &model)?
                {
                    return Ok(CheckResult::Sat(model));
                }
            }
            CheckResult::Unsat => return Ok(CheckResult::Unsat),
            CheckResult::Unknown(_) => {}
        }
        mbqi_shape_probe("multi-binder-prefix", universals.len(), ground.len());
        return prove_unsat_by_ematching(arena, assertions, config);
    }
    mbqi_shape_probe("refutation-loop", universals.len(), ground.len());
    // ADR-2114. THE loop-entry point: every path above returns
    // `prove_unsat_by_ematching` instead, so this line and the `qprobe` tag
    // beside it mark the same event, and the flag is what the dispatcher's
    // message reads when the probe is off (which it is in every shipped run).
    *entered_loop = true;
    let err = |e: axeyum_ir::IrError| SolverError::Backend(e.to_string());

    // Honor the wall-clock budget and a deterministic instance cap: a universal whose
    // instantiation generates ever-deeper ground terms (e.g. `∀x.(x≤y ∨ x≥y+1)`) can
    // grow the per-round `check_auto` without bound, so the loop must degrade to a
    // graceful `Unknown`, never spin (the "unknown is never an error / never hang" rule).
    let deadline = config.timeout.and_then(|t| Instant::now().checked_add(t));
    let mut instances: Vec<TermId> = Vec::new();
    let mut initial_ground_model = None;
    for round in 0..MAX_MBQI_ROUNDS {
        if past_deadline(deadline) || instances.len() > MAX_MBQI_INSTANCES {
            return Ok(CheckResult::Unknown(UnknownReason {
                kind: UnknownKind::ResourceLimit,
                detail: "MBQI: instantiation budget (time or instance count) exhausted".to_owned(),
            }));
        }
        let mut query = ground.clone();
        query.extend(instances.iter().copied());
        // The query is now quantifier-free (ground + instances).
        let result = check_mbqi_ground_seed(arena, &query, config, deadline)?;
        let CheckResult::Sat(model) = result else {
            // `unsat` (sound — instances are implied) or `unknown` transfers.
            return Ok(result);
        };
        if round == 0 {
            initial_ground_model = Some(model.clone());
        }
        // MBQI-as-model-finder (P2.6 T2.6.5): before trying to *refute* the
        // candidate, test whether it is already a **genuine** model of every
        // universal. For the almost-uninterpreted fragment (bound var Int/Real
        // occurring only as a direct UF argument) this is an exhaustive finite
        // check over the model's finite UF tables + defaults, so a `true`
        // verdict certifies `model` satisfies `∀x. body` over the whole infinite
        // domain — a real, replay-checked `sat`. Strictly additive: it only ever
        // turns this loop's `unknown` into `sat`; a decline (`false`) leaves the
        // refutation logic below byte-identical, so the `unsat`/`unknown`
        // directions are unchanged.
        if let Some(model) =
            certify_mbqi_candidate(arena, assertions, &universal_assertions, &model)?
        {
            return Ok(CheckResult::Sat(model));
        }
        // ADR-0362: after the initial candidate itself fails certification,
        // deepen only the first ordered evaluated value for one source Int. The
        // inner entry disables this retry, and a decline continues into the
        // complete ADR-0360 search and every established refutation route.
        if round == 0
            && allow_outer_candidate_retries
            && let Some(model) = complete_mbqi_one_level_fixed_candidate(
                arena,
                assertions,
                &universal_assertions,
                &model,
                config,
                deadline,
            )?
        {
            return Ok(CheckResult::Sat(model));
        }
        // ADR-0360: on the initial ground candidate only, search the complete
        // bounded product of one/two relevant free-Int assignments. The fixing
        // equalities guide only QF model generation; every accepted result is
        // certified and replayed against `assertions` without those fixings.
        if round == 0
            && let Some(model) = complete_mbqi_free_int_candidate(
                arena,
                assertions,
                &universal_assertions,
                &ground,
                &model,
                config,
                deadline,
            )
        {
            return Ok(CheckResult::Sat(model));
        }
        // ADR-0363: only after ADR-0362 and ADR-0360 decline, augment the
        // established default-only repair with exact-source integer values.
        // This runs once on the outer initial candidate; the inner fixed-query
        // invocation disables it together with the recursive retry.
        if round == 0
            && allow_outer_candidate_retries
            && let Some(model) = complete_mbqi_source_guided_default_candidate(
                arena,
                assertions,
                &universal_assertions,
                &model,
                deadline,
            )?
        {
            return Ok(CheckResult::Sat(model));
        }
        let assignment = model.to_assignment();
        // Candidate instantiation values: the distinct values the model assigns,
        // grouped by sort, plus 0/1 defaults for arithmetic robustness.
        let mut added = false;
        let mut probe_falsified = 0usize;
        let mut probe_unrepresentable = 0usize;
        let mut probe_candidates = 0usize;
        for &(sym, body) in &universals {
            let sort = arena.symbol(sym).1;
            let var = arena.var(sym);
            let mut candidates: Vec<Value> = Vec::new();
            for (_, v) in model.iter() {
                if v.sort() == sort && !candidates.contains(&v) {
                    candidates.push(v);
                }
            }
            // The key MBQI heuristic: evaluate the body's ground subterms (those
            // not mentioning the bound variable) of the right sort under the
            // model and use their values — so a violation at e.g. `a + b` is found.
            let mut seen = BTreeSet::new();
            let mut stack = vec![body];
            while let Some(t) = stack.pop() {
                if t == var || !seen.insert(t) {
                    continue;
                }
                if arena.sort_of(t) == sort
                    && let Ok(v) = eval(arena, t, &assignment)
                    && !candidates.contains(&v)
                {
                    candidates.push(v);
                }
                if let TermNode::App { args, .. } = arena.node(t) {
                    let args = args.clone();
                    stack.extend(args);
                }
            }
            match sort {
                Sort::Int => {
                    // Also probe one above/below each integer candidate: bound
                    // universals like `∀x. x ≤ c` are violated at `c+1`, which the
                    // exact subterm value `c` does not surface on its own.
                    let neighbours: Vec<i128> = candidates
                        .iter()
                        .filter_map(|v| match v {
                            Value::Int(n) => Some(*n),
                            _ => None,
                        })
                        .flat_map(|n| [n.checked_add(1), n.checked_sub(1)])
                        .flatten()
                        .collect();
                    for n in neighbours.into_iter().chain([0, 1, -1]) {
                        let v = Value::Int(n);
                        if !candidates.contains(&v) {
                            candidates.push(v);
                        }
                    }
                }
                Sort::Real => {
                    // Probe one above/below each real candidate (e.g. `∀r. r ≤ c`
                    // is violated at `c + 1`); `±1` suffices to step across an
                    // open bound expressed by `<`/`≤`/`>`/`≥`.
                    let one = axeyum_ir::Rational::integer(1);
                    let neighbours: Vec<axeyum_ir::Rational> = candidates
                        .iter()
                        .filter_map(|v| match v {
                            Value::Real(r) => Some(*r),
                            _ => None,
                        })
                        .flat_map(|r| [r + one, r - one])
                        .collect();
                    for r in neighbours {
                        let v = Value::Real(r);
                        if !candidates.contains(&v) {
                            candidates.push(v);
                        }
                    }
                }
                Sort::Bool => {
                    candidates.push(Value::Bool(false));
                    candidates.push(Value::Bool(true));
                }
                _ => {}
            }
            let mut this_added = false;
            probe_candidates += candidates.len();
            for v in candidates {
                let mut probe = assignment.clone();
                probe.set(sym, v.clone());
                if matches!(eval(arena, body, &probe), Ok(Value::Bool(false))) {
                    // The model falsifies `body[x:=v]`; add it (implied by forall).
                    probe_falsified += 1;
                    let Some(c) = value_to_const(arena, &v) else {
                        // `value_to_const` covers Bool/Int/Real/Bv only, so a
                        // `Value::Uninterpreted` from a declared sort has no
                        // constant term and this refinement is dropped.
                        probe_unrepresentable += 1;
                        continue;
                    };
                    let var = arena.var(sym);
                    let mut map: HashMap<TermId, TermId> = HashMap::new();
                    map.insert(var, c);
                    let mut memo: HashMap<TermId, TermId> = HashMap::new();
                    let inst = replace_subterms(arena, body, &map, &mut memo).map_err(err)?;
                    if !instances.contains(&inst) {
                        instances.push(inst);
                        added = true;
                    }
                    this_added = true;
                    break;
                }
            }
            // Scalar probing is incomplete: a universal violated only at a witness
            // *symbolic in another variable* (beyond the `±1` neighbourhood of the
            // model's scalar candidates) is missed. When the scalar probe found no
            // refinement for this universal, project the negated body `∃x. ¬body`
            // out of `x` (model-based projection over the other variables fixed to
            // the model) to synthesize that witness instance. Additive — it only
            // ever supplies a *true* instance of `∀x. body` (a consequence), never
            // changing the scalar-probe verdict and never an unsound instance.
            if !this_added
                && let Some(inst) = mbqi_instance_via_mbp(arena, sym, body, &model, config)
                && !instances.contains(&inst)
            {
                instances.push(inst);
                added = true;
            }
        }
        mbqi_instance_probe(
            round,
            universals.len(),
            probe_candidates,
            probe_falsified,
            probe_unrepresentable,
            instances.len(),
        );
        if !added {
            // No universal could be refined at this model: the trigger-based
            // family may still refute via compound terms. Only after that
            // established route also declines does ADR-0361 spend the remaining
            // shared deadline on its evaluated-value SAT-only retry. This keeps
            // the new search from delaying any pre-existing MBQI/E-matching
            // decision.
            let ematching = prove_unsat_by_ematching(arena, assertions, config)?;
            if matches!(ematching, CheckResult::Unknown(_))
                && let Some(initial_model) = &initial_ground_model
                && let Some(model) = complete_mbqi_evaluated_free_int_candidate(
                    arena,
                    assertions,
                    &universal_assertions,
                    &ground,
                    initial_model,
                    config,
                    deadline,
                )
            {
                return Ok(CheckResult::Sat(model));
            }
            // ADR-0364: only after ordinary MBQI, E-matching, and ADR-0361
            // decline, spend the original deadline's remaining time on exact
            // finite-profile counterexamples. The helper is SAT-only and is
            // disabled in ADR-0362's inner invocation so prior retry behavior
            // and recursion depth remain unchanged.
            if matches!(ematching, CheckResult::Unknown(_))
                && allow_outer_candidate_retries
                && let Some(model) = complete_mbqi_profile_guided_candidate(
                    arena,
                    assertions,
                    &universal_assertions,
                    &ground,
                    config,
                    deadline,
                )
            {
                return Ok(CheckResult::Sat(model));
            }
            return Ok(ematching);
        }
    }
    Ok(CheckResult::Unknown(UnknownReason {
        kind: UnknownKind::Incomplete,
        detail: format!("MBQI did not converge within {MAX_MBQI_ROUNDS} rounds"),
    }))
}

/// Attempts to **refute** a (possibly infinite-domain) quantified query by
/// enumerative ground instantiation of its top-level universals (the E-matching
/// family), then deciding the quantifier-free result with [`check_auto`].
///
/// Because instantiation only *weakens* (each instance follows from its
/// universal), a returned [`CheckResult::Unsat`] transfers soundly to the
/// original. A satisfiable instantiation does **not** establish the original is
/// satisfiable, so it is reported [`CheckResult::Unknown`] — *unless* no
/// universal was actually instantiated (a quantifier-free query), in which case
/// the exact `sat`/`unsat` is returned. This is the refutation tool for `Int`/
/// `Real` quantifiers that finite-domain expansion ([`check_with_quantifiers`])
/// cannot enumerate.
///
/// # Errors
///
/// Returns [`SolverError::Backend`] on an internal rewrite failure, or
/// [`SolverError`] from the underlying engine.
pub fn prove_unsat_by_instantiation(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<CheckResult, SolverError> {
    let instantiation = instantiate_universals(arena, assertions)
        .map_err(|error| SolverError::Backend(error.to_string()))?;
    decide_instantiation(arena, &instantiation, config)
}

/// Attempts to **refute** a (possibly infinite-domain) quantified query by
/// **trigger-based E-matching** instantiation of its top-level universals, then
/// deciding the result with [`check_auto`].
///
/// Like [`prove_unsat_by_instantiation`] but more capable: each universal's
/// function/array triggers are matched against the formula's ground subterms, so
/// `x` is instantiated with **compound** ground terms (`f(a)`, `select(m,i)`),
/// not only leaves — refuting goals that pure leaf enumeration cannot reach. The
/// bindings still only *weaken* the query, so a returned [`CheckResult::Unsat`]
/// transfers soundly to the original (a satisfiable instantiation is `unknown`;
/// a quantifier-free query decides exactly).
///
/// # Errors
///
/// Returns [`SolverError::Backend`] on an internal rewrite failure, or
/// [`SolverError`] from the underlying engine.
pub fn prove_unsat_by_ematching(
    arena: &mut TermArena,
    assertions: &[TermId],
    config: &SolverConfig,
) -> Result<CheckResult, SolverError> {
    let deadline = config
        .timeout
        .and_then(|timeout| Instant::now().checked_add(timeout));

    // ADR-2127: definitional macro inlining, OFF unless `AXEYUM_MACRO_INLINE=1`.
    //
    // A `∀x̄. f(x̄) = t[x̄]` assertion that passes the macro conditions is a
    // DEFINITION of `f`: inlining it removes `f` from the query and turns one
    // quantified assertion into ground content, which is z3's `macro_finder`.
    //
    // The wiring is deliberately a PREFIX and not a replacement: the inlined
    // query is tried first, and ONLY an `unsat` from it is taken. Anything else
    // falls through to the original assertions and the ladder proceeds exactly
    // as it did before, so with the lever off this block is not on the path at
    // all and with it on the shipped behaviour is a floor.
    //
    // `unsat` transfers because inlining under the full conditions is an
    // equivalence. `sat` does NOT: the inlined query's model has no
    // interpretation for `f`, so it cannot be replayed against the original
    // term (CLAUDE.md, Hard Rules), and `MacroInlining::sat_transfers` says so
    // at the producer rather than here.
    if crate::quant_macro_inline::macro_inline_enabled() {
        let inlined = crate::quant_macro_inline::inline_definitional_macros(arena, assertions)
            .map_err(|error| SolverError::Backend(error.to_string()))?;
        if inlined.changed {
            debug_assert!(
                !inlined.sat_transfers,
                "a sat-transferring inlining would need model reconstruction this call site does not do"
            );
            // How many definitions were folded, under the same `AXEYUM_QPROBE`
            // flag the rest of the quantified ladder instruments with. Without
            // it an A/B that moves nothing cannot be told apart from an A/B
            // where the pass never fired -- and those call for opposite next
            // steps.
            if std::env::var_os("AXEYUM_QPROBE").is_some() {
                eprintln!(
                    "QPROBE macro-inline inlined={} assertions_before={} assertions_after={}",
                    inlined.inlined,
                    assertions.len(),
                    inlined.assertions.len()
                );
            }
            let inner = instantiate_with_triggers(arena, &inlined.assertions)
                .map_err(|error| SolverError::Backend(error.to_string()))?;
            if !inner.residual_quantifier
                && let CheckResult::Unsat = decide_instantiation(arena, &inner, config)?
            {
                return Ok(CheckResult::Unsat);
            }
        }
    }

    let instantiation = instantiate_with_triggers(arena, assertions)
        .map_err(|error| SolverError::Backend(error.to_string()))?;
    if !instantiation.residual_quantifier {
        return decide_instantiation(arena, &instantiation, config);
    }
    // A residual quantifier used to end the attempt here. Rewriting to NNF,
    // Skolemizing the existential-in-force quantifiers, and hoisting the
    // surviving universals to the front puts them where trigger instantiation can
    // see them. This is the largest measured gap in UF: 126 of the 159
    // declared-status files in the 300-file slice declined exactly here.
    // The nesting-preserving layout is the SHIPPED default (since 2026-08-02); it
    // keeps each surviving universal where it occurred so the instantiation driver
    // can give it its own body-derived triggers. `AXEYUM_NESTED_QUANT=0` is the
    // opt-OUT, back to the flat prefix. This comment said "default off" until
    // 2026-09-10 -- it was wrong, and it is on the path anyone debugging trigger
    // selection takes.
    let skolemized = crate::quant_skolemize::skolemize_assertions_with_layout(
        arena,
        assertions,
        crate::quant_skolemize::configured_layout(),
    )?;
    if !skolemized.changed {
        if std::env::var_os("AXEYUM_QPROBE").is_some() {
            eprintln!("QPROBE ematch skolemize-unchanged (residual before skolemize)");
        }
        return decide_instantiation(arena, &instantiation, config);
    }
    let retried = instantiate_with_triggers(arena, &skolemized.assertions)
        .map_err(|error| SolverError::Backend(error.to_string()))?;
    if std::env::var_os("AXEYUM_QPROBE").is_some() {
        eprintln!(
            "QPROBE ematch retried residual={} instantiated={}",
            retried.residual_quantifier, retried.instantiated
        );
    }
    // Measured shape (the whole residual bucket on the scored UF corpus): the
    // skolemizer succeeds on every assertion, and the retry is blocked ONLY by
    // prenex chains whose hoisted variable count makes the cartesian instance
    // product exceed `CHAIN_INSTANCE_CAP` — those chains are left as `forall`s,
    // `residual_quantifier` comes back true, and the whole query was declined
    // even though every other assertion instantiated fine. The one-shot
    // cartesian retry is the wrong tool for those chains (a measured 366-
    // conjunct instantiation blob also just times out in dispatch); the
    // incremental e-graph loop is the machinery built for them — multi-pattern
    // joins instead of cartesian products, interleaved quantifier-free ground
    // refutation checks, round/deadline discipline. It never saw these files
    // usefully before because it ran only on the ORIGINAL non-prenex
    // assertions, whose nested quantifiers reduce its instances to junk the
    // QF-subset filter drops. Unsat-only: the loop's refutation of the
    // skolemized set transfers back through skolemization; any other outcome
    // falls through to the established decline. Half the remaining budget, so
    // the callers' later SAT-only stages are not starved.
    // What the e-matching loop said when it gave up, kept so the caller is told
    // the OPERATIVE stop rather than a shape message. Measured 2026-09-09 on
    // `bench-results/parity-losses-20260908/UF.txt`: on 26 of the 32 files the
    // loop stops at its accumulated-ground ceiling
    // (`e-matching: ground-term count budget exhausted`) or at its final
    // refutation check, and the reason the CLI then printed was
    // `decide_instantiation`'s "query has quantifiers instantiation does not
    // reach (nested, existential, or non-top-level)" -- which is a claim about
    // the query's SHAPE, and the shape is not what stopped these runs. The
    // skolemizer reached every one of them (`AXEYUM_QPROBE` reports zero
    // `skolem-bail`), so the printed reason sent every reader looking at the
    // wrong subsystem. It costs one `Option` to say what actually happened.
    let mut loop_decline: Option<UnknownReason> = None;
    let mut loop_ran = false;
    if retried.residual_quantifier
        && let Some(loop_result) =
            skolemized_egraph_retry(arena, &skolemized.assertions, config, deadline, "residual")?
    {
        loop_ran = true;
        match loop_result {
            CheckResult::Unsat => return Ok(CheckResult::Unsat),
            CheckResult::Unknown(reason) => loop_decline = Some(reason),
            CheckResult::Sat(_) => {}
        }
    }
    // Skolemization preserves satisfiability, not equivalence, so only `unsat`
    // transfers back to the original query. In particular the "no universal was
    // weakened, so the result is exact" shortcut inside `decide_instantiation`
    // must NOT be allowed to hand back a `sat` here: that model interprets Skolem
    // symbols the original does not contain, so it could not replay against it.
    let decided = decide_instantiation(arena, &retried, config)?;
    if matches!(decided, CheckResult::Unsat) {
        return Ok(CheckResult::Unsat);
    }
    // The residual gate above is a proxy for "the one-shot route still has work
    // left", and on the measured files it is the WRONG proxy. `residual_quantifier`
    // false means trigger instantiation consumed every quantifier in one pass --
    // a statement about SHAPE. It says nothing about whether the instances that
    // pass produced suffice to refute, and when they do not, the e-graph loop --
    // the machinery built to select instances iteratively -- was never handed the
    // Skolemized set at any budget.
    //
    // Measured 2026-09-10 on `bench-results/parity-losses-20260908/UF.txt` with
    // `AXEYUM_QPROBE=1` at 24 s: of 62 entries into this function, 58 report
    // `residual=true` and take the branch above; 4 report `residual=false` and
    // reached the decline below without the loop ever running. `f27`
    // (`Hoare/smtlib.1116374`, which z3 refutes in 0.02 s with 2 instantiations)
    // is one of them, and it logs no `skolemized-egraph` line at all.
    //
    // Running the loop here is unsat-only and therefore sound under the same
    // contract as the branch above: Skolemization preserves satisfiability, so a
    // refutation of the Skolemized set transfers back to the original, while any
    // other outcome falls through to the established decline. It costs nothing on
    // the path that already decided -- the `Unsat` early return above precedes it.
    if !loop_ran
        && let Some(loop_result) =
            skolemized_egraph_retry(arena, &skolemized.assertions, config, deadline, "exhausted")?
    {
        match loop_result {
            CheckResult::Unsat => return Ok(CheckResult::Unsat),
            CheckResult::Unknown(reason) => loop_decline = Some(reason),
            CheckResult::Sat(_) => {}
        }
    }
    match decided {
        // Handled by the early return above.
        CheckResult::Unsat => Ok(CheckResult::Unsat),
        CheckResult::Sat(_) => Ok(CheckResult::Unknown(UnknownReason {
            kind: UnknownKind::Incomplete,
            detail: "skolemized query is satisfiable; satisfiability does not transfer \
                     back through skolemization"
                .to_owned(),
        })),
        // The loop's own decline wins over the residual-shape message: it ran,
        // and it is the thing that gave up. `decide_instantiation`'s shape
        // decline is kept for the case where the loop never ran at all (no
        // remaining budget to hand it), because there the shape IS the reason.
        CheckResult::Unknown(reason) => Ok(CheckResult::Unknown(loop_decline.unwrap_or(reason))),
    }
}

/// Hands the Skolemized assertion set to the incremental e-graph instantiation
/// loop under half the remaining budget, returning `None` when there was no
/// budget left to give it.
///
/// The Skolemized set **alone**, not its union with the originals: the union was
/// measured strictly worse (doubling the universal partition with the originals'
/// junk-instance chains drove ground to its cap by round 10 and LOST a refutation
/// the Skolemized-only run finds). Half the remaining budget, so the callers'
/// later SAT-only stages are not starved.
///
/// # The half that the reserve protects is not always spent
///
/// This call is the SECOND time the e-graph instantiation loop runs on a
/// quantified query that reached `q:mbqi`: `finish_quantified_solve`'s `q:egraph`
/// rung already ran it on the ORIGINAL assertions, and
/// `prove_unsat_by_mbqi_inner`'s shape guards fall through to
/// `prove_unsat_by_ematching`, which lands here with the Skolemized ones. So the
/// two passes between them are what spends a quantified query's clock, and the
/// 1/2 reserve here is held back for `q:uf-fmf-full` — which declines anything
/// that is not pure UF in one cheap scan.
///
/// Measured on the committed `UFNIA`/`UFLIA` census (`bench-results/
/// ufnia-uflia-census-20260913/census/*.tsv`): 61 of 400 files end with THIS
/// loop's own `egraph_timeout()` string as their final give-up, and their
/// median row stops with **8,681 ms** (`UFNIA`) / **2,574 ms** (`UFLIA`) of the
/// 24,000 ms root deadline never spent by anything. `AXEYUM_QINST_EGRAPH_RETRY_SHARE`
/// exists to measure whether handing that back to this loop decides anything;
/// it **ships OFF** and the default is byte-identical to the pre-lever code.
fn skolemized_egraph_retry(
    arena: &mut TermArena,
    skolemized: &[TermId],
    config: &SolverConfig,
    deadline: Option<Instant>,
    probe_label: &str,
) -> Result<Option<CheckResult>, SolverError> {
    let Some(remaining_config) = config_with_remaining_timeout(config, deadline) else {
        return Ok(None);
    };
    let loop_config = qinst_egraph_retry_slice().apply(&remaining_config, remaining_config.timeout);
    LAST_QINST_EGRAPH_RETRY_BUDGET.with(|c| c.set(loop_config.timeout));
    let started = Instant::now();
    let loop_result =
        crate::qinst_egraph::prove_quantified_unsat_via_egraph(arena, skolemized, &loop_config)?;
    if std::env::var_os("AXEYUM_QPROBE").is_some() {
        eprintln!(
            "QPROBE skolemized-egraph({probe_label}) budget={:?} elapsed={:?} result={}",
            loop_config.timeout,
            started.elapsed(),
            match &loop_result {
                CheckResult::Unsat => "unsat",
                CheckResult::Sat(_) => "sat",
                CheckResult::Unknown(reason) => &reason.detail,
            }
        );
    }
    Ok(Some(loop_result))
}

/// Shared back half of the instantiation-based refutation entries: decides the
/// instantiated assertions and maps the result under the weakening contract.
fn decide_instantiation(
    arena: &mut TermArena,
    instantiation: &axeyum_rewrite::Instantiation,
    config: &SolverConfig,
) -> Result<CheckResult, SolverError> {
    // Quantifiers left after instantiation (nested, existential, or non-top
    // level) cannot be decided by the quantifier-free engines.
    if instantiation.residual_quantifier {
        return Ok(CheckResult::Unknown(UnknownReason {
            kind: UnknownKind::Incomplete,
            detail: "query has quantifiers instantiation does not reach (nested, \
                     existential, or non-top-level)"
                .to_owned(),
        }));
    }

    let result = check_auto(arena, &instantiation.assertions, config)?;
    if !instantiation.instantiated {
        // No universal was weakened: the result is exact.
        return Ok(result);
    }
    // Instantiation weakened the query: `unsat` transfers, anything else is
    // inconclusive for the original.
    match result {
        CheckResult::Unsat => Ok(CheckResult::Unsat),
        CheckResult::Sat(_) => Ok(CheckResult::Unknown(UnknownReason {
            kind: UnknownKind::Incomplete,
            detail: "instantiation is satisfiable; the universal may still be violated \
                     outside the instantiated terms"
                .to_owned(),
        })),
        CheckResult::Unknown(reason) => Ok(CheckResult::Unknown(reason)),
    }
}

/// Lifts each Int/Real-sorted `ite(c, a, b)` to a fresh variable `t` plus the
/// Boolean constraints `c → t = a` and `¬c → t = b` (i.e. `¬c ∨ t=a`, `c ∨ t=b`).
/// An exact, equisatisfiable rewrite that moves arithmetic `ite` out of the
/// linear-arithmetic terms (which the simplices' linearizers do not accept) into
/// the propositional structure the lazy-SMT loop handles.
pub(crate) fn lift_arith_ite(
    arena: &mut TermArena,
    assertions: &[TermId],
) -> Result<Vec<TermId>, SolverError> {
    // Int/Real `ite`: the arith linearizers want a plain variable.
    lift_ite_matching(arena, assertions, |s| matches!(s, Sort::Int | Sort::Real))
}

/// Eliminate **uninterpreted-sort** `ite` equisatisfiably (`ite(c,a,b)` → fresh
/// `t` with `(c→t=a)∧(¬c→t=b)`). The e-graph congruence treats `ite` opaquely, so
/// `x = ite(c, a, b)` over an uninterpreted sort is otherwise undecidable to it.
/// Applied **only** on the slice handed to the e-graph deciders (not globally) so
/// it never adds variables to the UF+arithmetic dispatch budget.
fn lift_uninterpreted_sort_ite(
    arena: &mut TermArena,
    assertions: &[TermId],
) -> Result<Vec<TermId>, SolverError> {
    lift_ite_matching(arena, assertions, |s| matches!(s, Sort::Uninterpreted(_)))
}

/// Equisatisfiable `ite`-elimination for every `ite` whose result sort matches
/// `want`: replace it with a fresh variable `t` and add `(c→t=a)∧(¬c→t=b)`. A
/// verdict-preserving rewrite (so it can never change `sat`/`unsat`).
fn lift_ite_matching(
    arena: &mut TermArena,
    assertions: &[TermId],
    want: impl Fn(Sort) -> bool,
) -> Result<Vec<TermId>, SolverError> {
    let mut ites: Vec<TermId> = Vec::new();
    let mut seen = BTreeSet::new();
    let mut stack: Vec<TermId> = assertions.to_vec();
    while let Some(t) = stack.pop() {
        if !seen.insert(t) {
            continue;
        }
        if let TermNode::App { op, args } = arena.node(t) {
            let (op, args) = (*op, args.clone());
            if op == Op::Ite && want(arena.sort_of(t)) {
                ites.push(t);
            }
            stack.extend(args);
        }
    }
    if ites.is_empty() {
        return Ok(assertions.to_vec());
    }
    let err = |e: axeyum_ir::IrError| SolverError::Backend(e.to_string());
    let mut map: HashMap<TermId, TermId> = HashMap::new();
    let mut constraints: Vec<TermId> = Vec::new();
    for t in &ites {
        let TermNode::App { args, .. } = arena.node(*t) else {
            continue;
        };
        let (c, a, b) = (args[0], args[1], args[2]);
        let sort = arena.sort_of(*t);
        let sym = arena
            // `check_auto` can be called repeatedly on the same arena while a
            // quantified search checks different ground slices. A call-local
            // ordinal (`!ite_0`, `!ite_1`, ...) aliases unrelated ITEs from
            // different slices and becomes a sort conflict when their result
            // sorts differ. The arena term id is stable and globally unique
            // within that arena, while repeated lifting of the same ITE still
            // reuses the same helper.
            .declare_internal(&format!("!ite_{}", t.index()), sort)
            .map_err(err)?;
        let tv = arena.var(sym);
        map.insert(*t, tv);
        let nc = arena.not(c).map_err(err)?;
        let ta = arena.eq(tv, a).map_err(err)?;
        let tb = arena.eq(tv, b).map_err(err)?;
        constraints.push(arena.or(nc, ta).map_err(err)?);
        constraints.push(arena.or(c, tb).map_err(err)?);
    }
    let mut memo: HashMap<TermId, TermId> = HashMap::new();
    let mut out = Vec::with_capacity(assertions.len() + constraints.len());
    for &a in assertions {
        out.push(replace_subterms(arena, a, &map, &mut memo).map_err(err)?);
    }
    for c in constraints {
        out.push(replace_subterms(arena, c, &map, &mut memo).map_err(err)?);
    }
    Ok(out)
}

/// Folds `to_real(a) ± to_real(b)` into `to_real(a ± b)` bottom-up (the `Int→Real`
/// embedding is a ring homomorphism), collapsing a linear combination of coerced
/// integers into a single coercion. Equisatisfiable; enables the exact
/// comparison rewrites downstream.
fn fold_to_real_sums(
    arena: &mut TermArena,
    assertions: &[TermId],
) -> Result<Vec<TermId>, SolverError> {
    let err = |e: axeyum_ir::IrError| SolverError::Backend(e.to_string());
    let mut memo: HashMap<TermId, TermId> = HashMap::new();
    let mut out = Vec::with_capacity(assertions.len());
    for &a in assertions {
        out.push(fold_to_real_rec(arena, a, &mut memo).map_err(err)?);
    }
    Ok(out)
}

/// One frame of the explicit post-order walk in [`fold_to_real_rec`].
enum FoldToRealStep {
    /// Visit `t`: memo-hit, or schedule its children then its own rebuild.
    Enter(TermId),
    /// Rebuild `t` from children that are guaranteed to be in the memo already.
    Build(TermId),
}

/// Bottom-up `to_real` fold over one assertion.
///
/// # Why this is an explicit worklist and not native recursion
///
/// [`fold_to_real_sums`] runs on **every** query the auto-dispatcher sees — a
/// pure `QF_BV` query included, where the fold is the identity — and the walk's
/// recursion depth is the term DAG's *depth*, not its size. Native recursion
/// therefore aborted the whole process with a stack overflow on deep BV
/// operand chains: nine scored `QF_BV/sage/app7` benchmarks in
/// `bench-results/parity-lists/QF_BV.txt` died in `fold_to_real_rec` (confirmed
/// by backtrace) before any BV route was ever reached, and all nine decide
/// `unsat` in 8-16 s of the 24 s budget once the depth limit is gone.
///
/// A stack overflow is strictly worse than an `unknown`: it is an abort, so the
/// solver cannot report a first-class `unknown` and a harness reads it as a
/// crash. The memo keeps the walk linear in DAG size regardless.
fn fold_to_real_rec(
    arena: &mut TermArena,
    term: TermId,
    memo: &mut HashMap<TermId, TermId>,
) -> Result<TermId, axeyum_ir::IrError> {
    let mut work = vec![FoldToRealStep::Enter(term)];
    while let Some(step) = work.pop() {
        let t = match step {
            FoldToRealStep::Enter(t) => {
                if memo.contains_key(&t) {
                    continue;
                }
                let TermNode::App { args, .. } = arena.node(t) else {
                    // Leaves (constants, variables) fold to themselves.
                    memo.insert(t, t);
                    continue;
                };
                let args = args.clone();
                // `Build(t)` sits *below* its children, so every descendant is
                // in the memo by the time it pops.
                work.push(FoldToRealStep::Build(t));
                work.extend(args.iter().rev().map(|a| FoldToRealStep::Enter(*a)));
                continue;
            }
            FoldToRealStep::Build(t) => t,
        };
        // A shared subterm can be scheduled by several parents; the first
        // rebuild wins and the rest are memo hits.
        if memo.contains_key(&t) {
            continue;
        }
        let result = {
            let TermNode::App { op, args } = arena.node(t) else {
                unreachable!("Build is only pushed for App nodes")
            };
            let (op, args) = (*op, args.clone());
            let mut new_args = Vec::with_capacity(args.len());
            for arg in &args {
                new_args.push(memo[arg]);
            }
            let to_real_arg = |arena: &TermArena, t: TermId| match arena.node(t) {
                TermNode::App {
                    op: Op::IntToReal,
                    args,
                } => Some(args[0]),
                _ => None,
            };
            // to_real(<ground int term>)  ->  real const n.  The Int→Real embedding
            // is a ring homomorphism, so folding a *constant* coercion is exact
            // (denotation-preserving). It matters beyond simplification: a numeral in
            // a Real context parses as `to_real(<int term>)` (e.g. `(* skoS3 3)` →
            // `(* skoS3 (to_real 3))`, `(* skoS3 (- 8))` → `(* skoS3 (to_real (- 8)))`,
            // `(/ 471 100)` → `(/ (to_real 471) …)`), and when such constant coercions
            // sit inside a *product* neither the sum fold nor the const-compare rewrite
            // removes them — so the whole query is needlessly sent through the
            // incomplete int↔real relaxation (which relaxes each `to_real(const)` to a
            // free variable and then rejects its own spurious candidates on replay).
            // Evaluating the ground integer operand (guarded — a miss/overflow returns
            // `Err` and we simply do not fold) removes the coercion so a purely-real
            // query reaches its native NRA route. `(- 8)` is `IntNeg(IntConst 8)`, not a
            // bare `IntConst`, so we fold any operand the evaluator resolves to an int.
            let ground_int = if op == Op::IntToReal {
                match eval(arena, new_args[0], &Assignment::new()) {
                    Ok(Value::Int(n)) => Some(n),
                    _ => None,
                }
            } else {
                None
            };
            if let Some(n) = ground_int {
                arena.real_const(Rational::integer(n))
            }
            // to_real(a) +/- to_real(b)  ->  to_real(a +/- b)
            else if matches!(op, Op::RealAdd | Op::RealSub)
                && let (Some(a), Some(b)) = (
                    to_real_arg(arena, new_args[0]),
                    to_real_arg(arena, new_args[1]),
                )
            {
                let int = if op == Op::RealAdd {
                    arena.int_add(a, b)?
                } else {
                    arena.int_sub(a, b)?
                };
                arena.int_to_real(int)?
            } else {
                build_app(arena, op, &new_args)?
            }
        };
        memo.insert(t, result);
    }
    Ok(memo[&term])
}

/// Rewrites comparisons between `to_real(i)` and a rational constant into the
/// equivalent pure-integer atom (exact, since the integer embedding is
/// order-isomorphic): `to_real(i) ≤ c ⟺ i ≤ ⌊c⌋`, `< ⟺ i ≤ ⌈c⌉−1`,
/// `≥ ⟺ i ≥ ⌈c⌉`, `> ⟺ i ≥ ⌊c⌋+1`, `= c ⟺ i = c` if `c` is integral else
/// false. Eliminates the coercion entirely for these (no relaxation).
fn eliminate_to_real_const_compare(
    arena: &mut TermArena,
    assertions: &[TermId],
) -> Result<Vec<TermId>, SolverError> {
    let err = |e: axeyum_ir::IrError| SolverError::Backend(e.to_string());
    // Collect (comparison_atom -> replacement) for matching atoms.
    let mut map: HashMap<TermId, TermId> = HashMap::new();
    let mut seen = BTreeSet::new();
    let mut stack: Vec<TermId> = assertions.to_vec();
    while let Some(t) = stack.pop() {
        if !seen.insert(t) {
            continue;
        }
        let TermNode::App { op, args } = arena.node(t) else {
            continue;
        };
        let (op, args) = (*op, args.clone());
        // Recurse first so nested atoms are also considered.
        stack.extend(args.iter().copied());
        let is_cmp = matches!(
            op,
            Op::RealLt | Op::RealLe | Op::RealGt | Op::RealGe | Op::Eq
        );
        if !is_cmp || args.len() != 2 {
            continue;
        }
        // Identify `to_real(i)` and a real constant among the two operands.
        let to_real_arg = |t: TermId| match arena.node(t) {
            TermNode::App {
                op: Op::IntToReal,
                args,
            } => Some(args[0]),
            _ => None,
        };
        let real_const = |t: TermId| match arena.node(t) {
            TermNode::RealConst(r) => Some(*r),
            _ => None,
        };
        // `to_real(i) op to_real(j)` ⟺ `i op j` (both integer-valued): rewrite to
        // the integer comparison, eliminating both coercions exactly.
        if let (Some(i), Some(j)) = (to_real_arg(args[0]), to_real_arg(args[1])) {
            let new = match op {
                Op::RealLt => arena.int_lt(i, j).map_err(err)?,
                Op::RealLe => arena.int_le(i, j).map_err(err)?,
                Op::RealGt => arena.int_gt(i, j).map_err(err)?,
                Op::RealGe => arena.int_ge(i, j).map_err(err)?,
                Op::Eq => arena.eq(i, j).map_err(err)?,
                _ => continue,
            };
            map.insert(t, new);
            continue;
        }
        // Normalize to `to_real(i) <op'> c` (flip if the constant is on the left).
        let (i, c, flipped) =
            if let (Some(i), Some(c)) = (to_real_arg(args[0]), real_const(args[1])) {
                (i, c, false)
            } else if let (Some(c), Some(i)) = (real_const(args[0]), to_real_arg(args[1])) {
                (i, c, true)
            } else {
                continue;
            };
        let floor = c.numerator().div_euclid(c.denominator());
        let is_int = c.denominator() == 1;
        let ceil = if is_int { floor } else { floor + 1 };
        // Effective relation with `to_real(i)` on the left.
        let rel = match (op, flipped) {
            (Op::RealLt, false) | (Op::RealGt, true) => "lt",
            (Op::RealLe, false) | (Op::RealGe, true) => "le",
            (Op::RealGt, false) | (Op::RealLt, true) => "gt",
            (Op::RealGe, false) | (Op::RealLe, true) => "ge",
            (Op::Eq, _) => "eq",
            _ => continue,
        };
        let new = match rel {
            // i < c  ⟺  i ≤ ⌈c⌉−1
            "lt" => {
                let k = arena.int_const(ceil - 1);
                arena.int_le(i, k).map_err(err)?
            }
            "le" => {
                let k = arena.int_const(floor);
                arena.int_le(i, k).map_err(err)?
            }
            "gt" => {
                let k = arena.int_const(floor + 1);
                arena.int_ge(i, k).map_err(err)?
            }
            "ge" => {
                let k = arena.int_const(ceil);
                arena.int_ge(i, k).map_err(err)?
            }
            // i = c  ⟺  (c integral ∧ i = c) else false
            _ => {
                if is_int {
                    let k = arena.int_const(floor);
                    arena.eq(i, k).map_err(err)?
                } else {
                    arena.bool_const(false)
                }
            }
        };
        map.insert(t, new);
    }
    if map.is_empty() {
        return Ok(assertions.to_vec());
    }
    let mut memo: HashMap<TermId, TermId> = HashMap::new();
    let mut out = Vec::with_capacity(assertions.len());
    for &a in assertions {
        out.push(replace_subterms(arena, a, &map, &mut memo).map_err(err)?);
    }
    Ok(out)
}

/// Rewrites comparisons between `to_int(r)` (= ⌊r⌋) and an integer constant into
/// the equivalent pure-real atom (exact): `to_int(r) ≤ c ⟺ r < c+1`,
/// `< c ⟺ r < c`, `≥ c ⟺ r ≥ c`, `> c ⟺ r ≥ c+1`, `= c ⟺ c ≤ r < c+1`.
/// Eliminates the coercion for the common "floor vs integer literal" pattern.
fn eliminate_to_int_const_compare(
    arena: &mut TermArena,
    assertions: &[TermId],
) -> Result<Vec<TermId>, SolverError> {
    let err = |e: axeyum_ir::IrError| SolverError::Backend(e.to_string());
    let mut map: HashMap<TermId, TermId> = HashMap::new();
    let mut seen = BTreeSet::new();
    let mut stack: Vec<TermId> = assertions.to_vec();
    while let Some(t) = stack.pop() {
        if !seen.insert(t) {
            continue;
        }
        let TermNode::App { op, args } = arena.node(t) else {
            continue;
        };
        let (op, args) = (*op, args.clone());
        stack.extend(args.iter().copied());
        if !matches!(op, Op::IntLt | Op::IntLe | Op::IntGt | Op::IntGe | Op::Eq) || args.len() != 2
        {
            continue;
        }
        let to_int_arg = |t: TermId| match arena.node(t) {
            TermNode::App {
                op: Op::RealToInt,
                args,
            } => Some(args[0]),
            _ => None,
        };
        let int_const = |t: TermId| match arena.node(t) {
            TermNode::IntConst(n) => Some(*n),
            _ => None,
        };
        let (r, c, flipped) = if let (Some(r), Some(c)) = (to_int_arg(args[0]), int_const(args[1]))
        {
            (r, c, false)
        } else if let (Some(c), Some(r)) = (int_const(args[0]), to_int_arg(args[1])) {
            (r, c, true)
        } else {
            continue;
        };
        let rel = match (op, flipped) {
            (Op::IntLt, false) | (Op::IntGt, true) => "lt",
            (Op::IntLe, false) | (Op::IntGe, true) => "le",
            (Op::IntGt, false) | (Op::IntLt, true) => "gt",
            (Op::IntGe, false) | (Op::IntLe, true) => "ge",
            (Op::Eq, _) => "eq",
            _ => continue,
        };
        let c_real = arena.real_const(axeyum_ir::Rational::integer(c));
        let c_plus_real = arena.real_const(axeyum_ir::Rational::integer(c + 1));
        let new = match rel {
            "lt" => arena.real_lt(r, c_real).map_err(err)?, // ⌊r⌋<c ⟺ r<c
            "le" => arena.real_lt(r, c_plus_real).map_err(err)?, // ⌊r⌋≤c ⟺ r<c+1
            "ge" => arena.real_ge(r, c_real).map_err(err)?, // ⌊r⌋≥c ⟺ r≥c
            "gt" => arena.real_ge(r, c_plus_real).map_err(err)?, // ⌊r⌋>c ⟺ r≥c+1
            _ => {
                // ⌊r⌋ = c ⟺ c ≤ r < c+1
                let ge = arena.real_ge(r, c_real).map_err(err)?;
                let lt = arena.real_lt(r, c_plus_real).map_err(err)?;
                arena.and(ge, lt).map_err(err)?
            }
        };
        map.insert(t, new);
    }
    if map.is_empty() {
        return Ok(assertions.to_vec());
    }
    let mut memo: HashMap<TermId, TermId> = HashMap::new();
    let mut out = Vec::with_capacity(assertions.len());
    for &a in assertions {
        out.push(replace_subterms(arena, a, &map, &mut memo).map_err(err)?);
    }
    Ok(out)
}

/// Maximum integer range over which a bounded `to_real(i)` is linked exactly to
/// its operand (a finite case-split); wider ranges fall back to relaxation.
const MAX_COERCION_LINK: i128 = 64;

/// Replaces each Int↔Real coercion (`to_real`/`to_int`/`is_int`) with a fresh
/// variable of its result sort, shared per distinct term so a contradiction on
/// the same coerced value is preserved. For a `to_real(i)` whose integer operand
/// has a small constant range, also appends exact linking constraints
/// `(i = v) → (r = v)` for each `v` in range — making that coercion *complete*
/// (not just a relaxation). Returns the rewritten assertions (plus any links) and
/// whether any coercion was found; `sat` soundness still comes from replay.
fn relax_coercions(
    arena: &mut TermArena,
    assertions: &[TermId],
) -> Result<(Vec<TermId>, bool), SolverError> {
    let mut terms: Vec<TermId> = Vec::new();
    let mut seen = BTreeSet::new();
    let mut stack: Vec<TermId> = assertions.to_vec();
    while let Some(t) = stack.pop() {
        if !seen.insert(t) {
            continue;
        }
        if let TermNode::App { op, args } = arena.node(t) {
            let (op, args) = (*op, args.clone());
            if matches!(op, Op::IntToReal | Op::RealToInt | Op::RealIsInt) {
                terms.push(t);
            }
            stack.extend(args);
        }
    }
    if terms.is_empty() {
        return Ok((assertions.to_vec(), false));
    }
    let err = |e: axeyum_ir::IrError| SolverError::Backend(e.to_string());
    let mut map: HashMap<TermId, TermId> = HashMap::new();
    let mut links: Vec<TermId> = Vec::new();
    for (idx, t) in terms.into_iter().enumerate() {
        let sort = arena.sort_of(t);
        let sym = arena
            .declare_internal(&format!("!coerce_{idx}"), sort)
            .map_err(err)?;
        let fresh = arena.var(sym);
        map.insert(t, fresh);
        // Exact linking for a bounded `to_real(i)`: r = i over its finite range.
        if let TermNode::App {
            op: Op::IntToReal,
            args,
        } = arena.node(t)
        {
            let operand = args[0];
            if let (Some(lo), Some(hi)) = int_bounds(arena, assertions, operand)
                && hi >= lo
            {
                // Split out of the let-chain so the *refusal* has a body. Above
                // the link width the coercion is left unlinked and the query is
                // handed on with a weaker encoding — a mode change with no
                // branch a caller can observe, which is exactly the population
                // `note_crossed` exists for.
                if hi - lo > MAX_COERCION_LINK {
                    crate::config_registry::note_crossed(
                        "crates/axeyum-solver/src/auto.rs::MAX_COERCION_LINK",
                        u64::try_from(hi - lo).unwrap_or(u64::MAX),
                        u64::try_from(MAX_COERCION_LINK).unwrap_or(u64::MAX),
                    );
                } else {
                    for v in lo..=hi {
                        let iv = arena.int_const(v);
                        let rv = arena.real_const(axeyum_ir::Rational::integer(v));
                        let i_eq = arena.eq(operand, iv).map_err(err)?;
                        let r_eq = arena.eq(fresh, rv).map_err(err)?;
                        let n = arena.not(i_eq).map_err(err)?;
                        links.push(arena.or(n, r_eq).map_err(err)?); // (i=v) → (r=v)
                    }
                }
            }
        }
    }
    let mut memo: HashMap<TermId, TermId> = HashMap::new();
    let mut out = Vec::with_capacity(assertions.len() + links.len());
    for &a in assertions {
        out.push(replace_subterms(arena, a, &map, &mut memo).map_err(err)?);
    }
    out.extend(links);
    Ok((out, true))
}

/// Tightest constant `(lower, upper)` bounds on integer `term` from the
/// top-level assertions (`term ≤ c`, `c ≤ term`, `<`/`>` with the ±1 shift, and
/// `term = c`); each `None` if unbounded.
fn int_bounds(
    arena: &TermArena,
    assertions: &[TermId],
    term: TermId,
) -> (Option<i128>, Option<i128>) {
    let mut lo: Option<i128> = None;
    let mut hi: Option<i128> = None;
    let mut see_lo = |c: i128| lo = Some(lo.map_or(c, |x: i128| x.max(c)));
    let mut see_hi = |c: i128| hi = Some(hi.map_or(c, |x: i128| x.min(c)));
    let int_const = |t: TermId| match arena.node(t) {
        TermNode::IntConst(n) => Some(*n),
        _ => None,
    };
    for &a in assertions {
        let TermNode::App { op, args } = arena.node(a) else {
            continue;
        };
        if args.len() != 2 {
            continue;
        }
        let (op, l, r) = (*op, args[0], args[1]);
        let (lc, rc) = (int_const(l), int_const(r));
        match op {
            Op::IntLe => {
                if l == term
                    && let Some(c) = rc
                {
                    see_hi(c);
                }
                if r == term
                    && let Some(c) = lc
                {
                    see_lo(c);
                }
            }
            Op::IntLt => {
                if l == term
                    && let Some(c) = rc
                {
                    see_hi(c - 1);
                }
                if r == term
                    && let Some(c) = lc
                {
                    see_lo(c + 1);
                }
            }
            Op::IntGe => {
                if l == term
                    && let Some(c) = rc
                {
                    see_lo(c);
                }
                if r == term
                    && let Some(c) = lc
                {
                    see_hi(c);
                }
            }
            Op::IntGt => {
                if l == term
                    && let Some(c) = rc
                {
                    see_lo(c + 1);
                }
                if r == term
                    && let Some(c) = lc
                {
                    see_hi(c - 1);
                }
            }
            Op::Eq => {
                if l == term
                    && let Some(c) = rc
                {
                    see_lo(c);
                    see_hi(c);
                }
                if r == term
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

/// Which theory features a query uses.
// A flat set of independent theory-presence flags reads better than a packed
// enum; each is checked independently in `check_auto`.
#[allow(clippy::struct_excessive_bools)]
struct Features {
    has_real: bool,
    /// Any sort/operator handled by the bit-blasting composition (bit-vectors,
    /// arrays, integers, uninterpreted functions) — i.e. not pure Bool/real.
    has_bitblast: bool,
    has_int: bool,
    /// Any bit-vector or floating-point sort.
    has_bv_or_float: bool,
    /// Any datatype sort or constructor/selector/tester op (ADR-0022).
    has_datatype: bool,
    /// Any uninterpreted-function application (`Op::Apply`).
    has_function: bool,
    /// Any term whose sort is a declared uninterpreted carrier.
    has_uninterpreted_sort: bool,
    /// Any array-sorted term (`select`/`store`/array equality).
    has_array: bool,
    /// Any array whose index or element sort is not a bit-vector.
    has_non_bv_array: bool,
    /// Any array whose index or element sort is outside exact Bool/BitVec theory.
    has_non_bool_bv_array: bool,
    /// Any array with a **nested** array component (ADR-1955/ADR-1965).
    ///
    /// `Sort::array_sorts` and `Sort::array_widths` return `None` for such a
    /// sort, so every array route that predates nesting already refuses one.
    /// This flag exists so the refusal is a NAMED decline rather than an
    /// accident of a helper returning `None`, and so a route that gains nested
    /// support has one predicate to gate on.
    has_nested_array: bool,
    /// Any integer constant outside the `i128` reference range
    /// (`TermNode::WideIntConst`, ADR-1702 slice 2).
    ///
    /// This is the OPT-IN POINT. ADR-1702 made arbitrary-precision arithmetic a
    /// per-route decision rather than a property of the type, because `i128`
    /// exhaustion is load-bearing for one population of consumers and a
    /// liability for another. The same discipline applies to a wide integer
    /// *literal*: no route claims it today, so `wide_int_admission` declines
    /// with a named reason. A route that opts in is named there.
    has_wide_int: bool,
}

impl Features {
    fn scan_within(
        arena: &TermArena,
        assertions: &[TermId],
        deadline: Option<Instant>,
    ) -> Option<Self> {
        let mut features = Features {
            has_real: false,
            has_bitblast: false,
            has_int: false,
            has_bv_or_float: false,
            has_datatype: false,
            has_function: false,
            has_uninterpreted_sort: false,
            has_array: false,
            has_non_bv_array: false,
            has_non_bool_bv_array: false,
            has_nested_array: false,
            has_wide_int: false,
        };
        let mut nested_sorts = BTreeSet::new();
        let mut components = Vec::new();
        let mut seen = BTreeSet::new();
        let mut stack = assertions.to_vec();
        while let Some(term) = stack.pop() {
            if past_deadline(deadline) {
                return None;
            }
            if !seen.insert(term) {
                continue;
            }
            features.note_sort(arena.sort_of(term), &mut components);
            while let Some(key) = components.pop() {
                if past_deadline(deadline) {
                    return None;
                }
                if matches!(key, ArraySortKey::Array(id) if !nested_sorts.insert(id)) {
                    continue;
                }
                features.note_sort(arena.array_key_sort(key), &mut components);
            }
            if matches!(arena.node(term), TermNode::WideIntConst(_)) {
                features.has_wide_int = true;
            }
            if let TermNode::App { op, args } = arena.node(term) {
                if matches!(op, Op::Apply(_)) {
                    features.has_bitblast = true;
                    features.has_function = true;
                }
                if matches!(
                    op,
                    Op::DtConstruct { .. } | Op::DtSelect { .. } | Op::DtTest(_)
                ) {
                    features.has_datatype = true;
                }
                for &arg in &**args {
                    if past_deadline(deadline) {
                        return None;
                    }
                    stack.push(arg);
                }
            }
        }
        Some(features)
    }

    /// The query's [`ConstructSet`], for the ADR-2100 ownership test.
    ///
    /// One class per flag, so a route's declaration and the rung gates are
    /// stated in the same vocabulary and
    /// `tests::every_construct_class_reads_the_flag_it_names` can check the two
    /// against each other rather than against a comment.
    ///
    /// `has_bitblast` contributes nothing: it is a derived disjunction of
    /// `Int`, `BvOrFloat`, `Array` and `Function`, not an independent
    /// construct, and a class for it would let a route claim ownership of `Int`
    /// by claiming `BitBlast`.
    fn constructs(&self) -> ConstructSet {
        let mut set = ConstructSet::EMPTY;
        if self.has_real {
            set = set.with(Construct::Real);
        }
        if self.has_int {
            set = set.with(Construct::Int);
        }
        if self.has_bv_or_float {
            set = set.with(Construct::BvOrFloat);
        }
        if self.has_datatype {
            set = set.with(Construct::Datatype);
        }
        if self.has_function {
            set = set.with(Construct::Function);
        }
        if self.has_uninterpreted_sort {
            set = set.with(Construct::UninterpretedSort);
        }
        if self.has_array {
            set = set.with(Construct::Array);
        }
        if self.has_non_bv_array {
            set = set.with(Construct::NonBvArray);
        }
        if self.has_non_bool_bv_array {
            set = set.with(Construct::NonBoolBvArray);
        }
        if self.has_nested_array {
            set = set.with(Construct::NestedArray);
        }
        if self.has_wide_int {
            set = set.with(Construct::WideInt);
        }
        set
    }

    /// Records the theory flags a sort contributes.
    ///
    /// Defer components to the scan worklist. Interned nested sorts form
    /// a DAG, so expanding both paths recursively can take exponential time
    /// before the admission check even gets to decline the query.
    fn note_sort(&mut self, sort: Sort, components: &mut Vec<ArraySortKey>) {
        match sort {
            Sort::Real => self.has_real = true,
            Sort::Int => {
                self.has_bitblast = true;
                self.has_int = true;
            }
            Sort::BitVec(_) | Sort::RoundingMode | Sort::Float { .. } => {
                self.has_bitblast = true;
                self.has_bv_or_float = true;
            }
            Sort::Array { index, element } => {
                self.has_bitblast = true;
                self.has_array = true;
                if sort.array_widths().is_none() {
                    self.has_non_bv_array = true;
                }
                if !matches!(index, ArraySortKey::Bool | ArraySortKey::BitVec(_))
                    || !matches!(element, ArraySortKey::Bool | ArraySortKey::BitVec(_))
                {
                    self.has_non_bool_bv_array = true;
                }
                if index.is_nested_array() || element.is_nested_array() {
                    self.has_nested_array = true;
                }
                components.extend([element, index]);
            }
            Sort::Datatype(_) => self.has_datatype = true,
            Sort::Uninterpreted(_) => self.has_uninterpreted_sort = true,
            // `Bool` contributes no theory flag. `Seq` is a no-op for now
            // (TODO(P2.7 A.1b): no sequence feature/route exists yet and no
            // front-end produces a `Seq` sort, so this is unreachable today; add a
            // `has_seq` feature + route when sequences land, rather than falling
            // through to bit-blasting).
            Sort::Bool | Sort::Seq(_) => {}
        }
    }
}

/// The cross-thread half of the over-bound UF+arithmetic instrument.
///
/// Kept beside the recording site rather than in an integration suite because
/// the property under test is exactly that `note_uf_arith_overbound` publishes:
/// reaching this decision point from a real query needs a `QF_UFLIA` file that
/// trips the eager Ackermann bound, which would test the dispatcher's admission
/// arithmetic rather than the mirror.
#[cfg(test)]
mod uf_overbound_live_tests {
    use super::{UfArithOverboundStats, UfArithOverboundStatsGuard, note_uf_arith_overbound};
    use crate::live_instruments::{LiveInstruments, Sampled, install, instrument};

    /// The property: a counter recorded by a query that has NOT returned is
    /// readable from another thread, and is labelled partial.
    ///
    /// Before the mirror this instrument published nowhere until its guard
    /// dropped, so a watchdog kill lost it entirely — and a nonzero
    /// `terminal_unknown` on a division we lose is precisely the signal the
    /// counter exists for.
    #[test]
    fn a_recording_reaches_the_board_before_the_guard_drops() {
        let board = LiveInstruments::new();
        let _live = install(&board);
        let guard = UfArithOverboundStatsGuard::enable();
        assert!(
            board
                .sample::<UfArithOverboundStats>(instrument::UF_OVERBOUND)
                .is_none(),
            "arming collection publishes nothing: an absent reading has to stay \
             distinguishable from a recorded zero"
        );

        note_uf_arith_overbound(|stats| {
            stats.engaged += 1;
            stats.terminal_unknown += 1;
        });

        let sample = board
            .sample::<UfArithOverboundStats>(instrument::UF_OVERBOUND)
            .expect("the recording site mirrors onto the board");
        assert_eq!(sample.value.engaged, 1);
        assert_eq!(sample.value.terminal_unknown, 1);
        assert_eq!(
            sample.sampled,
            Sampled::InFlight,
            "the query has not returned, so the ladder below this decision point \
             may still run and change every field but `engaged`"
        );

        // Dropping the guard is this instrument's only COMPLETE publish point:
        // its fields accumulate across the whole solve rather than being lifted
        // at a stage boundary, so that is the one moment they stop moving.
        drop(guard);
        let done = board
            .sample::<UfArithOverboundStats>(instrument::UF_OVERBOUND)
            .expect("the guard publishes on drop");
        assert_eq!(done.sampled, Sampled::Complete);
        assert!(
            done.sequence > sample.sequence,
            "the complete reading is published after the partial one, which is \
             how a reader orders them: {done:?} vs {sample:?}"
        );
    }

    /// Off by default: with no board installed, the recording site publishes
    /// nothing and costs one thread-local read. A test that only ever ran WITH
    /// a board could not tell a mirror from an unconditional publish.
    #[test]
    fn recording_without_a_board_publishes_nothing() {
        let board = LiveInstruments::new();
        let _guard = UfArithOverboundStatsGuard::enable();
        note_uf_arith_overbound(|stats| stats.engaged += 1);
        assert!(
            board
                .sample::<UfArithOverboundStats>(instrument::UF_OVERBOUND)
                .is_none(),
            "a board nobody installed receives nothing"
        );
    }
}

#[cfg(test)]
mod tests {
    use std::fmt::Write as _;

    use super::route_ownership::constructs;
    use super::*;

    #[test]
    fn egraph_decline_keeps_its_cause_after_the_shared_deadline() {
        let reason = UnknownReason {
            kind: UnknownKind::Timeout,
            detail: "e-matching expired mid-round during the ground check".to_owned(),
        };
        let deadline = Instant::now();
        let Some(CheckResult::Unknown(result)) = egraph_deadline_result(&reason, Some(deadline))
        else {
            panic!("the exhausted shared deadline must be terminal");
        };
        assert_eq!(result.kind, UnknownKind::Timeout);
        assert!(result.detail.starts_with("quantified solve time budget exhausted after e-matching"));
        assert!(result.detail.ends_with(&reason.detail));
        assert!(egraph_deadline_result(&reason, deadline.checked_add(std::time::Duration::from_secs(60))).is_none());
        assert!(egraph_deadline_result(&reason, None).is_none());
    }

    #[test]
    fn expired_quantified_ladder_preserves_the_first_stage_once() {
        let _routes = crate::RouteAttributionGuard::enable();
        let result = finish_quantified_solve_or_induct(
            &mut TermArena::new(),
            &[],
            &[],
            &SolverConfig::new(),
            ConstructSet::EMPTY,
            Some(Instant::now()),
        ).expect("deadline is an unknown");
        assert!(matches!(result, CheckResult::Unknown(ref reason)
            if reason.kind == UnknownKind::Timeout
                && reason.detail.ends_with("after quantifier normalization")));
        let trace = crate::last_route_attribution();
        assert_eq!(trace.attempts().len(), 1);
        assert_eq!(trace.attempts()[0].route, route_trace::quant_rung::TIMEOUT);
        assert!(trace.decided_by().is_none());
    }

    #[test]
    fn encoding_cost_probe_uses_native_sort_preflight() {
        let mut arena = TermArena::new();
        let symbol = arena.declare("text", Sort::string()).unwrap();
        let text = arena.var(symbol);
        let empty = arena.seq_empty(axeyum_ir::ArraySortKey::BitVec(18));
        let sequence_goal = arena.eq(text, empty).unwrap();
        let truth = arena.bool_const(true);
        assert!(reduction_shrinks_encoding(
            &mut arena,
            &[sequence_goal],
            &[truth],
            None
        ));
        assert!(reduction_shrinks_encoding(
            &mut arena,
            &[truth],
            &[sequence_goal],
            None
        ));
        // A supported query still performs a real cost comparison.
        let boolean = arena.bool_var("p").unwrap();
        assert!(!reduction_shrinks_encoding(
            &mut arena,
            &[truth],
            &[boolean],
            None
        ));
        assert!(reduction_shrinks_encoding(
            &mut arena,
            &[boolean],
            &[truth],
            None
        ));
    }

    // -----------------------------------------------------------------------
    // ADR-2114: `prove_unsat_by_mbqi_reporting`'s loop-entry flag.
    //
    // The flag exists because the dispatcher's `mbqi declined an unsupported
    // fragment: …` sentence names the engine that refused, and over 134
    // `AUFDTLIRA` files it names the wrong one on 16 of the 17 rows that print
    // it.  These tests pin the two directions that matter: the flag is FALSE on
    // a query MBQI hands to e-matching at a shape guard, and TRUE on one whose
    // refutation loop actually runs.  Without both, the flag could be a
    // constant and every caller would still look right.
    // -----------------------------------------------------------------------

    /// A shape guard fires, so the loop is never entered.
    ///
    /// `(forall x. forall y. …)` is a MULTI-BINDER prefix, one of the five
    /// shapes `prove_unsat_by_mbqi_inner` refuses before its loop
    /// (`mbqi_shape_probe("multi-binder-prefix", …)`).
    #[test]
    fn mbqi_loop_entry_flag_is_false_when_a_shape_guard_diverts() {
        let mut arena = TermArena::new();
        let f = arena
            .declare_fun("adr2114_f", &[Sort::Int, Sort::Int], Sort::Int)
            .unwrap();
        let x = arena.declare("adr2114_x", Sort::Int).unwrap();
        let y = arena.declare("adr2114_y", Sort::Int).unwrap();
        let xv = arena.var(x);
        let yv = arena.var(y);
        let app = arena.apply(f, &[xv, yv]).unwrap();
        let zero = arena.int_const(0);
        let body = arena.int_le(zero, app).unwrap();
        let inner = arena.forall(y, body).unwrap();
        let universal = arena.forall(x, inner).unwrap();

        let mut entered = false;
        let _ = prove_unsat_by_mbqi_reporting(
            &mut arena,
            &[universal],
            &SolverConfig::new(),
            &mut entered,
        );
        assert!(
            !entered,
            "a multi-binder prefix is diverted to e-matching before the loop, \
             so the flag must stay false"
        );
    }

    /// The POSITIVE CONTROL, and the reason this pair is not vacuous: a
    /// single-binder prenex universal is the one shape the loop accepts, so the
    /// flag must come back TRUE.  A flag hard-wired to `false` passes the test
    /// above and fails this one.
    #[test]
    fn mbqi_loop_entry_flag_is_true_when_the_refutation_loop_runs() {
        let mut arena = TermArena::new();
        let f = arena
            .declare_fun("adr2114_g", &[Sort::Int], Sort::Int)
            .unwrap();
        let x = arena.declare("adr2114_z", Sort::Int).unwrap();
        let xv = arena.var(x);
        let app = arena.apply(f, &[xv]).unwrap();
        let zero = arena.int_const(0);
        let body = arena.int_le(zero, app).unwrap();
        let universal = arena.forall(x, body).unwrap();
        let c = arena.declare("adr2114_c", Sort::Int).unwrap();
        let cv = arena.var(c);
        let capp = arena.apply(f, &[cv]).unwrap();
        let minus_one = arena.int_const(-1);
        let ground = arena.eq(capp, minus_one).unwrap();

        let mut entered = false;
        let _ = prove_unsat_by_mbqi_reporting(
            &mut arena,
            &[universal, ground],
            &SolverConfig::new(),
            &mut entered,
        );
        assert!(
            entered,
            "a single-binder prenex universal plus ground assertions is the \
             shape the refutation loop accepts, so the flag must be true"
        );
    }

    /// The note is appended, and the sentence BEFORE it is byte-identical.
    ///
    /// Four committed censuses under `bench-results/` match on the prefix
    /// `mbqi declined an unsupported fragment` and on the ADR-0022 datatype
    /// sentences inside the message.  This pins that the correction cannot
    /// break them: derived from the same constant the dispatcher formats, not
    /// re-spelled, because a test that re-spells the string it checks passes
    /// while the shipped message says something else.
    #[test]
    fn mbqi_loop_note_is_a_suffix_and_leaves_the_census_prefix_intact() {
        let message = "congruence over a datatype argument whose expansion is not exact (ADR-0022)";
        let with =
            format!("mbqi declined an unsupported fragment: {message}{MBQI_LOOP_NOT_ENTERED_NOTE}");
        let without = format!("mbqi declined an unsupported fragment: {message}");
        assert!(with.starts_with(&without), "the note must be a SUFFIX");
        assert!(with.contains("mbqi declined an unsupported fragment"));
        assert!(with.contains(message));
        assert!(
            MBQI_LOOP_NOT_ENTERED_NOTE.contains("ADR-2114"),
            "the note must name the decision that explains it"
        );
        assert!(
            !MBQI_LOOP_NOT_ENTERED_NOTE.is_empty(),
            "an empty note would make the correction invisible while every \
             other assertion here still passed"
        );
    }

    /// The SELECTION, both directions.
    ///
    /// The two flag tests above establish what the flag says; this establishes
    /// that the message reads it the right way round. Without it the two arms
    /// of `mbqi_loop_note` are swappable with everything green, and a swapped
    /// correction is worse than no correction — it would clear exactly the
    /// rows that need the note and add it to the two that do not.
    #[test]
    fn mbqi_loop_note_fires_only_when_the_loop_did_not_run() {
        assert_eq!(
            mbqi_loop_note(false),
            MBQI_LOOP_NOT_ENTERED_NOTE,
            "the loop did NOT run, so the sentence must carry the correction"
        );
        assert_eq!(
            mbqi_loop_note(true),
            "",
            "the loop DID run, so `mbqi declined` is accurate and the sentence \
             must be left exactly as it was"
        );
    }

    // -----------------------------------------------------------------------
    // ADR-2102: the outcome ledger's `features` column.
    //
    // The rendering is pinned SEPARATELY from the recorder because the recorder
    // is a process-global (first writer wins) and a test that read it would be
    // order-dependent against every other test in this binary.  What the ledger
    // consumes is the STRING, so that is what is pinned.
    // -----------------------------------------------------------------------

    /// Every class renders, and the population comes from `Construct::ALL`
    /// rather than from a literal -- a test named "every class" that carries
    /// its own list measures the maintainer's memory.
    #[test]
    fn every_construct_class_appears_in_the_ledger_rendering() {
        let mut all = ConstructSet::EMPTY;
        for class in Construct::ALL {
            all = all.with(*class);
        }
        let rendered = route_ownership::render_query_constructs(all);
        for class in Construct::ALL {
            assert!(
                rendered.split('|').any(|part| part == class.name()),
                "`{}` is missing from {rendered}",
                class.name()
            );
        }
        assert_eq!(
            rendered.split('|').count(),
            Construct::ALL.len(),
            "the rendering has a different number of classes than the authority"
        );
    }

    /// The EMPTY set renders as `none`, not as the empty string.
    ///
    /// The outcome ledger uses the empty string for "the binary never printed
    /// the line", so an empty rendering here would collapse "this query carries
    /// no theory construct" into "this binary predates the instrument" -- which
    /// is ADR-2075's absence-read-as-a-zero with a different subject.
    #[test]
    fn an_empty_construct_set_renders_as_none_and_not_as_nothing() {
        assert_eq!(
            route_ownership::render_query_constructs(ConstructSet::EMPTY),
            "none"
        );
    }

    /// The separator is `|` and never `;` (ADR-2020), and never a space or a
    /// comma -- `ConstructSet`'s `Display` uses `{Int, Real}` and this must not
    /// silently become that.
    #[test]
    fn the_ledger_rendering_uses_the_pipe_separator_and_no_braces() {
        // `Real` before `Int` because that is `Construct::ALL`'s order, not
        // the order this call names them in -- which is the next test's point.
        let rendered = route_ownership::render_query_constructs(constructs!(Int, Real));
        assert_eq!(rendered, "Real|Int");
        assert!(!rendered.contains(';'));
        assert!(!rendered.contains('{'));
        assert!(!rendered.contains(' '));
    }

    /// The order is `Construct::ALL`'s, so two runs on the same query render
    /// byte-identically -- determinism is a public API promise here.
    #[test]
    fn the_ledger_rendering_is_in_authority_order_whatever_order_it_was_built_in() {
        let forward = route_ownership::render_query_constructs(constructs!(Real, Int, Array));
        let backward = route_ownership::render_query_constructs(constructs!(Array, Int, Real));
        assert_eq!(forward, backward);
        assert_eq!(forward, "Real|Int|Array");
    }

    // -----------------------------------------------------------------------
    // ADR-2100: typed route ownership.
    //
    // Every test here derives its population from the AUTHORITY -- the `match`
    // arms in `route_ownership` and this file's own source text -- rather than
    // from a literal list, because a test named "every X" that carries its own
    // X measures the maintainer's memory.
    // -----------------------------------------------------------------------

    /// The ownership declaration must cover every rung, and the coverage is
    /// derived from `DispatchRoute::ALL` rather than counted by hand.
    ///
    /// `owns` and `kind` are already exhaustive `match`es, so a rung added
    /// without a declaration does not COMPILE. What this adds is the other
    /// half: that `ALL` itself did not go stale, which no `match` can enforce.
    /// It reads the variant names out of this file's source text, so adding a
    /// variant and forgetting `ALL` fails here.
    #[test]
    fn every_declared_route_is_in_all_and_has_a_distinct_label() {
        let src = include_str!("auto.rs");
        let start = src
            .find("pub(crate) enum DispatchRoute {")
            .expect("the enum moved -- find it rather than guessing");
        let body = &src[start..src[start..].find("\n    }\n").unwrap() + start];
        let declared: BTreeSet<&str> = body
            .lines()
            .map(str::trim)
            .filter(|l| {
                l.ends_with(',')
                    && !l.starts_with("//")
                    && l[..l.len() - 1].chars().all(char::is_alphanumeric)
                    && l.starts_with(char::is_uppercase)
            })
            .map(|l| &l[..l.len() - 1])
            .collect();
        assert!(
            declared.len() >= 10,
            "the variant scan found {} variants, which is not a plausible count \
             for this enum -- the parse lost its subject and a passing assertion \
             below would mean nothing: {declared:?}",
            declared.len()
        );
        let in_all: BTreeSet<&str> = DispatchRoute::ALL
            .iter()
            .map(|r| {
                // The variant name as `Debug` renders it.
                let rendered = format!("{r:?}");
                Box::leak(rendered.into_boxed_str()) as &str
            })
            .collect();
        assert_eq!(
            declared, in_all,
            "`DispatchRoute::ALL` and the enum's variants disagree. `ALL` is what \
             the sizing script and the tests below enumerate, so a variant missing \
             from it is a rung nothing checks"
        );

        let mut labels = BTreeSet::new();
        for route in DispatchRoute::ALL {
            assert!(
                labels.insert(route.label()),
                "two rungs share the route-trail label {:?}; the trail is how every \
                 census, board and suite here attributes a decision, so a shared \
                 label makes two rungs indistinguishable in all of them",
                route.label()
            );
        }
    }

    /// Every route-trail label a rung records must be the one its declaration
    /// spells, and it must still be the string the committed censuses read.
    ///
    /// The labels are frozen deliberately: `bench-results/` holds boards and
    /// censuses keyed on these exact bytes, and a sibling lane is turning
    /// `route_trace`'s own constants into an enum. Renaming one here would move
    /// numbers in artifacts nobody re-ran.
    #[test]
    fn the_route_labels_are_the_committed_trail_vocabulary() {
        let src = include_str!("auto.rs");
        for route in DispatchRoute::ALL {
            let label = route.label();
            assert!(
                label
                    .chars()
                    .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-'),
                "route-trail labels are a closed lowercase-and-hyphen vocabulary, \
                 not free text: {label:?}"
            );
            assert!(
                !label.starts_with("fd:") && !label.starts_with("q:"),
                "`fd:` is the front door's vocabulary and `q:` the quantified \
                 ladder's; a dispatch rung carrying one of those prefixes would be \
                 classified as belonging to a different ladder by every consumer \
                 that splits on it: {label:?}"
            );
            assert!(
                src.contains(&format!("{label:?}")),
                "the label {label:?} appears in no string literal in this file, so \
                 nothing records it -- either the rung stopped recording or the \
                 declaration names a rung that does not exist"
            );
        }
    }

    /// The two route enums partition the trail's vocabulary, and neither one
    /// claims a label belonging to the other.
    ///
    /// ADR-2101 types the DECLARED labels — the `fd:` front-door stages and the
    /// `q:` quantified rungs, which exist as `pub const` and so have an
    /// authority to derive from. ADR-2100 types the dispatch rungs, which do
    /// not. A label in both would be a rung classified as belonging to two
    /// ladders by every consumer that splits on the prefix, and the two enums
    /// living in different modules is exactly the condition under which that
    /// goes unnoticed.
    ///
    /// Both directions are checked. `from_wire` returning `None` for a dispatch
    /// label is the property ADR-2101 states; the positive control is that it
    /// returns `Some` for a label it DOES own, so a `from_wire` that had been
    /// broken into returning `None` unconditionally could not pass this.
    #[test]
    fn every_dispatch_label_is_outside_the_declared_route_enum() {
        use crate::route_trace::Route;
        for route in DispatchRoute::ALL {
            assert!(
                Route::from_wire(route.label()).is_none(),
                "`{}` is claimed by BOTH `DispatchRoute` (ADR-2100) and \
                 `route_trace::Route` (ADR-2101). The two vocabularies partition \
                 the trail; an overlap makes one rung two things to every consumer \
                 that classifies by prefix",
                route.label(),
            );
        }
        // The positive control. Without it this test passes on a `from_wire`
        // that answers `None` to everything, which is the un-failable checker
        // this repository keeps deleting.
        assert_eq!(
            Route::from_wire(crate::route_trace::front_door_stage::PARSE),
            Some(Route::FdParse),
            "fixture check: `from_wire` still resolves a label it DOES own, so \
             the assertions above are about the partition and not about a \
             lookup that stopped working"
        );
    }

    /// A route's ownership declaration must be consistent with its own gate:
    /// **a rung cannot own a construct its gate refuses to run on.**
    ///
    /// This is the one direction that is checkable without re-implementing each
    /// route, and it is the direction that matters. Declaring too LITTLE is
    /// safe — the rung declines where it used to stop the ladder, so more routes
    /// run, which can cost budget and can never lose soundness. Declaring a
    /// construct the gate excludes is the unsafe direction: it would let the
    /// rung end the search on a fragment it provably never sees.
    ///
    /// The excluded sets are read from the gate conjunctions in this file's
    /// source, not retyped, so a gate that gains a clause and a declaration that
    /// does not follow it is a failure here.
    #[test]
    fn no_route_claims_a_construct_its_own_gate_excludes() {
        let src = include_str!("auto.rs");
        // (route, the `fn` whose body carries its gate, the flags that gate
        // requires to be CLEAR). Only rungs with a single `Features`
        // conjunction gate are listed; the others carry their reason.
        let gated: &[(DispatchRoute, &str)] = &[
            (DispatchRoute::UfNra, "fn dispatch_uf_nra("),
            (DispatchRoute::AbvOnlineCdclt, "fn dispatch_abv_online("),
            (
                DispatchRoute::UfArithOverboundProbe,
                "fn dispatch_arith_uf_overbound_probe_before_lia(",
            ),
        ];
        assert!(!gated.is_empty(), "an empty population proves nothing");
        for (route, gate_fn) in gated {
            let at = src
                .find(gate_fn)
                .unwrap_or_else(|| panic!("{gate_fn} moved -- find it rather than guessing"));
            // The gate is the first `if ... { return Ok(None); }` in the body.
            let body = &src[at..];
            let gate_end = body
                .find("return Ok(None);")
                .expect("every gated rung opens with an early `return Ok(None)`");
            let gate = &body[..gate_end];
            let mut checked = 0;
            for class in Construct::ALL {
                // `features.has_x` WITHOUT a leading `!` inside a disjunction of
                // refusal conditions means "this flag being SET refuses".
                let excludes = gate.contains(&format!("|| features.{}", class.feature_field()))
                    || gate.contains(&format!("if features.{}", class.feature_field()));
                if !excludes {
                    continue;
                }
                checked += 1;
                assert!(
                    !route.owns().contains(*class),
                    "`{}` declares it owns {} and its own gate ({gate_fn}) returns \
                     `Ok(None)` when `{}` is set, so it provably never runs on such a \
                     query. Owning a construct a rung cannot see lets it end the \
                     ladder on a fragment the route below it is the one that handles \
                     -- the ADR-1927/1966/1980/2030/2065 defect exactly",
                    route.label(),
                    class.name(),
                    class.feature_field(),
                );
            }
            assert!(
                checked > 0,
                "the gate parse for {gate_fn} matched no exclusion clause, so the \
                 assertions above ran zero times. An empty result from a tool never \
                 pointed at its subject is indistinguishable from a strong negative",
            );
        }
    }

    /// The rule table itself, driven rather than listed.
    ///
    /// Four rows, one per cell of the decision table in `route_ownership`'s
    /// module comment, each exercised through `settle_rung`/`record_route_refusal`
    /// with a real `ConstructSet` rather than by re-deriving the predicate
    /// inline. A test that recomputes `query.subset_of(route.owns())` for itself
    /// passes while the shipped funnel does something else.
    #[test]
    fn the_ownership_rule_decides_each_cell_of_its_own_table() {
        let mut rec: Recorder<'_> = None;
        // ADR-2103's continuation flag. These rows are about the OWNERSHIP
        // rule, so the flag is a bystander here; the budget bound it drives has
        // its own fixture.
        let conversion = OwnershipConversion::default();
        let unknown = || {
            CheckResult::Unknown(UnknownReason {
                kind: UnknownKind::Incomplete,
                detail: "the route's own sentence".to_owned(),
            })
        };

        // A `Decider` that owns the query: its `Unknown` is the ladder's answer.
        let owned = constructs![Int, Real];
        assert!(
            DispatchRoute::LiraDpll.owns().contains(Construct::Int)
                && DispatchRoute::LiraDpll.owns().contains(Construct::Real),
            "fixture check: this row is about a query INSIDE the route's fragment"
        );
        assert!(
            matches!(
                settle_rung(
                    DispatchRoute::LiraDpll,
                    owned,
                    unknown(),
                    &mut rec,
                    &conversion
                ),
                Some(CheckResult::Unknown(_))
            ),
            "a decider that owns the whole fragment ends the ladder; that is the \
             distinction this module exists to preserve, not to erase"
        );

        // The same `Decider`, one construct outside its declaration: a decline.
        // This is ADR-2065's regression, and the fixture is its shape.
        let with_array = constructs![Int, Real, Array];
        assert!(
            settle_rung(
                DispatchRoute::LiraDpll,
                with_array,
                unknown(),
                &mut rec,
                &conversion
            )
            .is_none(),
            "ADR-2065 REGRESSION: `lira-dpll` does not own `Array`, so its \
             non-decision cannot take the query away from `array-fast-path`, which \
             decided the same read-over-write tautology in 2 ms"
        );

        // A `FastPath` never ends the ladder, even inside its own fragment.
        assert_eq!(
            DispatchRoute::DatatypeElim.kind(),
            RouteKind::FastPath,
            "fixture check: this row is about an accelerator, not a decider"
        );
        assert!(
            settle_rung(
                DispatchRoute::DatatypeElim,
                constructs![Datatype],
                unknown(),
                &mut rec,
                &conversion,
            )
            .is_none(),
            "ADR-0022 step A hands to step B by design; an accelerator that could \
             end the ladder would take the query from the rung it exists to feed"
        );

        // And a DECISION passes through both kinds untouched: ownership never
        // stands between a route and a verdict.
        for route in [DispatchRoute::LiraDpll, DispatchRoute::DatatypeElim] {
            assert!(
                matches!(
                    settle_rung(
                        route,
                        constructs![NestedArray],
                        CheckResult::Unsat,
                        &mut rec,
                        &conversion
                    ),
                    Some(CheckResult::Unsat)
                ),
                "`{}` returned a VERDICT on a query carrying a construct nobody owns; \
                 the rule must not discard it",
                route.label(),
            );
        }
    }

    /// An `Err(Unsupported)` from a decider that declares the fragment is
    /// reported as an inconsistency, and one from anything else is not.
    ///
    /// The marker is a constant both the producer and every consumer read, so
    /// the checker cannot silently stop matching what the producer emits — the
    /// failure that lost ADR-2075 twelve files and truncated ADR-2020's own
    /// largest bucket.
    #[test]
    fn an_owning_deciders_refusal_is_reported_and_a_declining_routes_is_not() {
        let mut trace = RouteTrace::new();
        let mut rec: Recorder<'_> = Some(&mut trace);
        record_route_refusal(
            DispatchRoute::LiraDpll,
            constructs![Int, Real],
            "a fragment this route declared as its own",
            &mut rec,
        );
        record_route_refusal(
            DispatchRoute::LiraDpll,
            constructs![Int, Real, Array],
            "a fragment this route never claimed",
            &mut rec,
        );
        record_route_refusal(
            DispatchRoute::DatatypeElim,
            constructs![Datatype],
            "step A hands to step B",
            &mut rec,
        );

        let reported: Vec<bool> = trace
            .attempts()
            .iter()
            .map(|a| format!("{:?}", a.outcome).contains(OWNERSHIP_INCONSISTENCY_MARKER))
            .collect();
        assert_eq!(
            reported,
            vec![true, false, false],
            "exactly the first refusal is an inconsistency: a decider refusing a \
             fragment it declares. The second is ADR-1966's ordinary decline and the \
             third is ADR-0022's designed hand-off, and reporting either of those \
             would make the marker fire on healthy code -- a checker that cannot \
             distinguish its subject is worse than no checker"
        );
    }

    /// The construct classes are exactly the `Features` flags, minus the two
    /// that are deliberately not constructs.
    ///
    /// Derived from the struct's own source text. Without this the declaration
    /// silently stops covering a flag the scan gained, and a route would then
    /// own a construct by omission rather than by decision.
    #[test]
    fn every_features_flag_is_a_construct_class_or_is_named_as_an_exception() {
        let src = include_str!("auto.rs");
        let at = src
            .find("struct Features {")
            .expect("the `Features` struct moved -- find it rather than guessing");
        let body = &src[at..src[at..].find("\n}\n").unwrap() + at];
        let flags: BTreeSet<&str> = body
            .lines()
            .map(str::trim)
            .filter_map(|l| l.strip_suffix(": bool,"))
            .filter(|l| l.starts_with("has_"))
            .collect();
        assert!(
            flags.len() >= 10,
            "the flag scan found {} fields, which is not a plausible count for this \
             struct -- the parse lost its subject: {flags:?}",
            flags.len()
        );

        // The two exceptions, each with the reason it is one. An exemption list
        // that is not itself checked against the source is how a flag quietly
        // joins it.
        let exempt: BTreeSet<&str> = ["has_bitblast"].into_iter().collect();
        for flag in &exempt {
            assert!(
                flags.contains(flag),
                "the exemption list names {flag:?}, which is not a field of \
                 `Features` any more. A stale exemption hides the flag that \
                 replaced it"
            );
        }

        let classes: BTreeSet<&str> = Construct::ALL.iter().map(|c| c.feature_field()).collect();
        let uncovered: BTreeSet<&&str> = flags.difference(&classes).collect();
        let expected: BTreeSet<&&str> = exempt.iter().collect();
        assert_eq!(
            uncovered, expected,
            "every `Features` flag is either a `Construct` class or a named \
             exception. `has_bitblast` is the only exception and it is one because \
             it is a derived disjunction of four other flags, not an independent \
             construct: a class for it would let a route claim ownership of `Int` \
             by claiming `BitBlast`"
        );
    }

    /// ADR-2030's hoist lever must **fail closed**: every spelling it does not
    /// understand leaves the per-rung loop byte-identical, which is the shipped
    /// arm. A lever that failed open would measure the shipped arm against
    /// itself and report a confident zero.
    #[test]
    fn the_ladder_hoist_is_off_unless_spelled_exactly() {
        assert!(
            !parse_blast_ladder_admission_hoist(None),
            "unset must leave the per-rung loop in force (the shipped arm)",
        );
        for raw in [
            "", " ", "0", "true", "TRUE", "yes", "on", "11", "1 1", "-1", "1.0", "01",
        ] {
            assert!(
                !parse_blast_ladder_admission_hoist(Some(raw)),
                "malformed spelling {raw:?} must leave the hoist OFF",
            );
        }
        assert!(parse_blast_ladder_admission_hoist(Some("1")));
        assert!(parse_blast_ladder_admission_hoist(Some("  1  ")));
    }

    /// The hoist's premise is STRUCTURAL and this test pins it: the admission
    /// test it lifts out of the loop must not depend on `width`.
    ///
    /// If a future change makes `check_with_all_theories` consult `width` before
    /// the eager Ackermann bound, the hoist stops being verdict-preserving and
    /// this assertion is the thing that must break. It is written over the
    /// ladder's real width set, not a hand-picked pair.
    #[test]
    fn the_ladder_hoist_premise_no_width_dependence() {
        let mut arena = TermArena::new();
        // 12 applications of one unary Int->Int function: 12*11/2 = 66 pairs,
        // just past the bound of 64, so the refusal fires.
        let f = arena
            .declare_fun("hoist_f", &[Sort::Int], Sort::Int)
            .unwrap();
        let mut equalities = Vec::new();
        for i in 0..12i128 {
            let k = arena.int_const(i);
            let app = arena.apply(f, &[k]).unwrap();
            let zero = arena.int_const(0);
            equalities.push(arena.int_ge(app, zero).unwrap());
        }
        assert!(
            crate::euf::ackermann_congruence_pairs(&arena, &equalities)
                > crate::euf::MAX_ACKERMANN_CONGRUENCE_PAIRS,
            "the exemplar must be OVER the bound or this test is vacuous",
        );

        let widths = int_blast_ladder_widths(int_blast_escalation_max_width());
        assert!(widths.len() > 1, "the ladder must have several rungs");
        // Every rung refuses, and refuses with the SAME sentence: that identity
        // is what makes lifting the test out of the loop verdict-preserving.
        let mut details = std::collections::BTreeSet::new();
        for width in &widths {
            let mut scratch = arena.clone();
            let mut backend = SatBvBackend::new();
            let result = check_with_all_theories(
                &mut backend,
                &mut scratch,
                &equalities,
                *width,
                &SolverConfig::default(),
            )
            .expect("the admission refusal is an Unknown, never an error");
            let CheckResult::Unknown(reason) = result else {
                panic!("width {width} must refuse, got {result:?}");
            };
            details.insert(reason.detail);
        }
        assert_eq!(
            details.len(),
            1,
            "the admission refusal must be IDENTICAL at every width; it differed: {details:?}",
        );
    }

    /// ADR-1980's named prerequisite: a rung that converts another rung's
    /// refusal must carry THAT rung's own sentence out, or a blocker census
    /// silently starts reading a different string.
    ///
    /// Derived from the authority (the refusal the bound actually emits), not
    /// from a literal copy of it -- a test that pins its own spelling measures
    /// the maintainer's memory.
    #[test]
    fn the_ladder_hoist_carries_the_refusing_rungs_own_sentence() {
        let mut arena = TermArena::new();
        let f = arena
            .declare_fun("carry_f", &[Sort::Int], Sort::Int)
            .unwrap();
        let mut assertions = Vec::new();
        for i in 0..12i128 {
            let k = arena.int_const(i);
            let app = arena.apply(f, &[k]).unwrap();
            let zero = arena.int_const(0);
            assertions.push(arena.int_ge(app, zero).unwrap());
        }
        let widths = int_blast_ladder_widths(int_blast_escalation_max_width());

        // OFF: the hoist returns nothing, so the loop runs exactly as shipped.
        assert!(
            ladder_width_independent_admission_refusal_with(&arena, &assertions, &widths, false)
                .is_none(),
            "with the lever OFF the hoist must never fire",
        );

        let Some(CheckResult::Unknown(hoisted)) =
            ladder_width_independent_admission_refusal_with(&arena, &assertions, &widths, true)
        else {
            panic!("the hoist must refuse this over-bound set when the lever is ON");
        };
        // The AUTHORITY: whatever sentence the bound itself produces.
        let Some(CheckResult::Unknown(original)) =
            crate::euf::refuse_oversized_ackermann(&arena, &assertions, "combined theories")
        else {
            panic!("the exemplar must be over the bound or this test is vacuous");
        };
        assert!(
            hoisted.detail.contains(&original.detail),
            "the carried message must contain the refusing rung's sentence VERBATIM.\n  \
             carried: {}\n  refusing rung said: {}",
            hoisted.detail,
            original.detail,
        );
        assert!(
            hoisted.detail.contains("integer bit-blast width ladder"),
            "the carried message must also name THIS rung as the one that gave up: {}",
            hoisted.detail,
        );
        assert!(
            hoisted.detail.contains(&widths.len().to_string()),
            "the carried message must say how many rungs were skipped: {}",
            hoisted.detail,
        );
        assert_eq!(
            hoisted.kind, original.kind,
            "carrying the message must not reclassify the refusal",
        );
    }

    #[test]
    fn difference_logic_probe_preserves_the_fallback_slice() {
        let cases = [
            (Duration::ZERO, Duration::ZERO),
            (Duration::from_secs(3), Duration::from_millis(2_250)),
            (Duration::from_secs(12), Duration::from_secs(9)),
            (Duration::from_secs(24), Duration::from_secs(18)),
            (Duration::from_secs(60), Duration::from_secs(54)),
        ];
        for (timeout, expected_probe) in cases {
            let config = SolverConfig::new().with_timeout(timeout);
            assert_eq!(dl_probe_budget(&config).timeout, Some(expected_probe));
        }
        assert_eq!(dl_probe_budget(&SolverConfig::new()).timeout, None);
    }

    #[test]
    fn extended_difference_logic_probe_retains_a_nonzero_fallback_slice() {
        let cases = [
            (Duration::ZERO, Duration::ZERO),
            (Duration::from_secs(3), Duration::from_millis(2_625)),
            (Duration::from_secs(12), Duration::from_millis(10_500)),
            (Duration::from_secs(24), Duration::from_secs(21)),
            (Duration::from_secs(60), Duration::from_secs(57)),
        ];
        for (timeout, expected_probe) in cases {
            let config = SolverConfig::new().with_timeout(timeout);
            assert_eq!(extended_dl_probe_timeout(&config), Some(expected_probe));
        }
        assert_eq!(extended_dl_probe_timeout(&SolverConfig::new()), None);
    }

    /// A deep `and` spine must not blow the stack in the top-conjunct scan.
    ///
    /// `collect_top_conjuncts` reads the unconditional facts off an assertion on
    /// the dispatch path, and its walk depth is the conjunction's nesting depth
    /// — which an SMT-LIB source controls directly. A natively recursive walk
    /// aborted the process on a 20k-conjunct source spine (found by backtrace),
    /// so a regression aborts the test binary rather than failing quietly.
    #[test]
    fn collect_top_conjuncts_survives_a_deep_and_spine() {
        const DEPTH: usize = 100_000;
        let mut arena = TermArena::new();
        let p = arena.declare("deep_conj_p", Sort::Bool).unwrap();
        let leaf = arena.var(p);
        let mut acc = leaf;
        for _ in 0..DEPTH {
            acc = arena.and(acc, leaf).unwrap();
        }

        let mut out = Vec::new();
        collect_top_conjuncts(&arena, acc, &mut out);
        assert_eq!(out.len(), DEPTH + 1);
        assert!(out.iter().all(|&c| c == leaf));
    }

    /// A deep BV operand chain must not blow the stack in the `to_real` fold.
    ///
    /// `fold_to_real_sums` runs on **every** query the auto-dispatcher sees,
    /// so a native-recursion walk made the process abort with a stack overflow
    /// on deep pure-BV terms — before any BV route was reached. Nine scored
    /// `QF_BV/sage/app7` parity benchmarks died exactly here; each decides
    /// `unsat` well inside the 24 s budget once the depth limit is gone.
    ///
    /// The chain depth is far past what any recursive frame survives on the
    /// test harness's default thread stack, so a regression aborts the test
    /// binary rather than failing quietly.
    #[test]
    fn fold_to_real_survives_a_deep_bv_chain() {
        const DEPTH: usize = 100_000;
        let mut arena = TermArena::new();
        let x = arena.declare("deep_x", Sort::BitVec(8)).unwrap();
        let mut acc = arena.var(x);
        for i in 0..DEPTH {
            let k = arena.bv_const(8, (i % 251) as u128).unwrap();
            acc = arena.bv_add(acc, k).unwrap();
        }
        let zero = arena.bv_const(8, 0).unwrap();
        let assertion = arena.eq(acc, zero).unwrap();

        // Pure BV carries no `to_real`, so the fold is the identity — the point
        // is that it *terminates* rather than aborting the process.
        let folded = fold_to_real_sums(&mut arena, &[assertion]).unwrap();
        assert_eq!(folded, vec![assertion]);
    }

    /// The iterative walk must still perform the folds it exists for:
    /// `to_real(a) + to_real(b)` collapses to one coercion, and a coercion of
    /// a ground integer folds to a real constant.
    #[test]
    fn fold_to_real_still_collapses_coerced_sums() {
        let mut arena = TermArena::new();
        let i = arena.declare("fold_i", Sort::Int).unwrap();
        let j = arena.declare("fold_j", Sort::Int).unwrap();
        let (iv, jv) = (arena.var(i), arena.var(j));
        let (ri, rj) = (
            arena.int_to_real(iv).unwrap(),
            arena.int_to_real(jv).unwrap(),
        );
        let sum = arena.real_add(ri, rj).unwrap();

        // `to_real(3)` is a coercion of a ground integer: it folds to `3.0`.
        let three = arena.int_const(3);
        let r_three = arena.int_to_real(three).unwrap();
        let cmp = arena.real_le(sum, r_three).unwrap();

        let folded = fold_to_real_sums(&mut arena, &[cmp]).unwrap();
        assert_eq!(folded.len(), 1);
        let TermNode::App { op, args } = arena.node(folded[0]) else {
            panic!("expected an application");
        };
        assert_eq!(*op, Op::RealLe);
        let (lhs, rhs) = (args[0], args[1]);
        // Left: one `to_real` over an integer sum, not a sum of two coercions.
        assert!(matches!(
            arena.node(lhs),
            TermNode::App {
                op: Op::IntToReal,
                ..
            }
        ));
        // Right: the ground coercion became a real constant.
        assert!(matches!(arena.node(rhs), TermNode::RealConst(_)));
    }

    #[test]
    fn negated_quantified_implication_exposes_counterexample_witness() {
        let mut arena = TermArena::new();
        let function = arena
            .declare_fun("counterexample_f", &[Sort::Int], Sort::Int)
            .unwrap();

        let x = arena.declare("counterexample_x", Sort::Int).unwrap();
        let xv = arena.var(x);
        let f_x = arena.apply(function, &[xv]).unwrap();
        let antecedent_body = arena.int_gt(f_x, xv).unwrap();
        let antecedent = arena.forall(x, antecedent_body).unwrap();

        let y = arena.declare("counterexample_y", Sort::Int).unwrap();
        let yv = arena.var(y);
        let minus_y = arena.int_neg(yv).unwrap();
        let f_minus_y = arena.apply(function, &[minus_y]).unwrap();
        let minus_f_minus_y = arena.int_neg(f_minus_y).unwrap();
        let f_y = arena.apply(function, &[yv]).unwrap();
        let consequent_body = arena.int_lt(minus_f_minus_y, f_y).unwrap();
        let consequent = arena.forall(y, consequent_body).unwrap();
        let implication = arena.implies(antecedent, consequent).unwrap();
        let theorem_counterexample = arena.not(implication).unwrap();

        let normalized =
            normalize_top_level_quantified_counterexamples(&mut arena, &[theorem_counterexample])
                .unwrap();
        assert_eq!(normalized.len(), 2);
        assert!(matches!(
            arena.node(normalized[0]),
            TermNode::App {
                op: Op::Forall(_),
                ..
            }
        ));
        assert!(matches!(
            arena.node(normalized[1]),
            TermNode::App {
                op: Op::Exists(_),
                ..
            }
        ));

        let config = SolverConfig::new().with_timeout(Duration::from_secs(1));
        assert_eq!(
            solve(&mut arena, &[theorem_counterexample], &config).unwrap(),
            CheckResult::Unsat
        );
    }

    #[test]
    fn negated_quantified_implication_near_miss_is_not_refuted() {
        let mut arena = TermArena::new();
        let function = arena
            .declare_fun("counterexample_near_miss_f", &[Sort::Int], Sort::Int)
            .unwrap();

        let x = arena
            .declare("counterexample_near_miss_x", Sort::Int)
            .unwrap();
        let xv = arena.var(x);
        let f_x = arena.apply(function, &[xv]).unwrap();
        let antecedent_body = arena.int_gt(f_x, xv).unwrap();
        let antecedent = arena.forall(x, antecedent_body).unwrap();

        let y = arena
            .declare("counterexample_near_miss_y", Sort::Int)
            .unwrap();
        let yv = arena.var(y);
        let f_y = arena.apply(function, &[yv]).unwrap();
        let one = arena.int_const(1);
        let y_plus_one = arena.int_add(yv, one).unwrap();
        let stronger_body = arena.int_gt(f_y, y_plus_one).unwrap();
        let stronger = arena.forall(y, stronger_body).unwrap();
        let implication = arena.implies(antecedent, stronger).unwrap();
        let counterexample = arena.not(implication).unwrap();

        let normalized =
            normalize_top_level_quantified_counterexamples(&mut arena, &[counterexample]).unwrap();
        let skolemized = eliminate_top_existentials(&mut arena, &normalized).unwrap().assertions;
        let config = SolverConfig::new().with_timeout(Duration::from_secs(1));
        assert!(matches!(
            prove_quantified_unsat_via_egraph(&mut arena, &skolemized, &config).unwrap(),
            CheckResult::Unknown(_)
        ));
    }

    #[test]
    fn top_level_negated_universal_exposes_counterexample_witness() {
        let mut arena = TermArena::new();
        let function = arena
            .declare_fun("negated_universal_f", &[Sort::Int], Sort::Int)
            .unwrap();
        let x = arena.declare("negated_universal_x", Sort::Int).unwrap();
        let xv = arena.var(x);
        let f_x = arena.apply(function, &[xv]).unwrap();
        let axiom_body = arena.eq(f_x, xv).unwrap();
        let axiom = arena.forall(x, axiom_body).unwrap();

        let y = arena.declare("negated_universal_y", Sort::Int).unwrap();
        let yv = arena.var(y);
        let f_y = arena.apply(function, &[yv]).unwrap();
        let goal_body = arena.eq(f_y, yv).unwrap();
        let goal = arena.forall(y, goal_body).unwrap();
        let counterexample = arena.not(goal).unwrap();

        let config = SolverConfig::new().with_timeout(Duration::from_secs(1));
        assert_eq!(
            solve(&mut arena, &[axiom, counterexample], &config).unwrap(),
            CheckResult::Unsat
        );
    }

    #[test]
    fn ite_lifting_is_collision_free_across_repeated_mixed_sort_slices() {
        let mut arena = TermArena::new();
        let condition = arena.bool_var("ite_slice_condition").unwrap();
        let first_sort = Sort::Uninterpreted(arena.declare_uninterpreted_sort("IteSliceFirst"));
        let second_sort = Sort::Uninterpreted(arena.declare_uninterpreted_sort("IteSliceSecond"));

        let first_then = arena.declare("first_then", first_sort).unwrap();
        let first_else = arena.declare("first_else", first_sort).unwrap();
        let first_then = arena.var(first_then);
        let first_else = arena.var(first_else);
        let first_ite = arena.ite(condition, first_then, first_else).unwrap();
        let first_assertion = arena.eq(first_ite, first_then).unwrap();

        let second_then = arena.declare("second_then", second_sort).unwrap();
        let second_else = arena.declare("second_else", second_sort).unwrap();
        let second_then = arena.var(second_then);
        let second_else = arena.var(second_else);
        let second_ite = arena.ite(condition, second_then, second_else).unwrap();
        let second_assertion = arena.eq(second_ite, second_then).unwrap();

        lift_uninterpreted_sort_ite(&mut arena, &[first_assertion]).expect("first slice must lift");
        lift_uninterpreted_sort_ite(&mut arena, &[second_assertion])
            .expect("a later mixed-sort slice must mint a distinct helper");

        // Re-lifting an identical slice remains stable and reuses its helper.
        lift_uninterpreted_sort_ite(&mut arena, &[first_assertion])
            .expect("the same ITE must remain reusable");
    }

    #[test]
    fn quantified_ground_subset_refutation_ignores_only_quantified_conjuncts() {
        let mut arena = TermArena::new();
        let x = arena.int_var("ground_subset_x").unwrap();
        let zero = arena.int_const(0);
        let one = arena.int_const(1);
        let x_is_zero = arena.eq(x, zero).unwrap();
        let x_is_one = arena.eq(x, one).unwrap();

        let binder = arena.declare("ground_subset_binder", Sort::Int).unwrap();
        let binder_variable = arena.var(binder);
        let quantified_body = arena.eq(binder_variable, binder_variable).unwrap();
        let quantified = arena.forall(binder, quantified_body).unwrap();
        let mut assertions = vec![x_is_zero, x_is_one];
        assertions.extend(std::iter::repeat_n(quantified, 32));
        let config = SolverConfig::new().with_timeout(Duration::from_secs(1));

        assert!(
            ground_subset_refutes_quantified_query(&mut arena, &assertions, &config).unwrap(),
            "the contradictory unconditional ground subset refutes the full query"
        );

        let mut satisfiable = vec![x_is_zero];
        satisfiable.extend(std::iter::repeat_n(quantified, 32));
        assert!(
            !ground_subset_refutes_quantified_query(&mut arena, &satisfiable, &config).unwrap(),
            "a satisfiable ground subset says nothing about the quantified query"
        );
    }

    /// The lever's polarity, checked without touching process environment.
    ///
    /// **This assertion is inverted from its first version, deliberately.**
    /// The rung shipped ON at ADR-2025, so `0` is the kill switch and every
    /// other spelling leaves it enabled. The test is written this way round so
    /// that a future change back to opt-in cannot land silently: it would have
    /// to edit this test, in this direction, on purpose.
    #[test]
    fn the_bool_skeleton_lever_is_on_unless_killed_exactly() {
        assert!(
            !parse_bool_skeleton_lever(Some("0")),
            "exactly `0` is the kill switch"
        );
        for on in [
            None,
            Some(""),
            Some("1"),
            Some(" 0"),
            Some("0 "),
            Some("false"),
            Some("FALSE"),
            Some("no"),
            Some("off"),
            Some("00"),
        ] {
            assert!(
                parse_bool_skeleton_lever(on),
                "{on:?} is not the kill switch, so the rung stays ON"
            );
        }
    }

    /// The whole reason this rung exists, as a query rather than as prose.
    ///
    /// One assertion, whose top-level conjuncts are `(=> Q R)`, `Q` and
    /// `(not R)` with `Q` quantified. Two of the three conjuncts contain a
    /// quantifier, so [`ground_subset_refutes_quantified_query`] DROPS them and
    /// is left with the satisfiable `(not R)`. The Boolean skeleton keeps the
    /// propositional structure and replaces only `Q`, giving
    /// `(A => R) and A and (not R)` — unsat.
    ///
    /// This is the adversarial fixture for the distinction the producer makes:
    /// if the two rungs could not be told apart on some query, the second one
    /// would be dead weight and this test would be measuring nothing.
    #[test]
    fn bool_skeleton_refutes_where_dropping_quantified_conjuncts_cannot() {
        let mut arena = TermArena::new();
        let r = arena.declare("skel_r", Sort::Bool).unwrap();
        let r_var = arena.var(r);
        let binder = arena.declare("skel_binder", Sort::Int).unwrap();
        let binder_variable = arena.var(binder);
        let zero = arena.int_const(0);
        let body = arena.int_ge(binder_variable, zero).unwrap();
        let quantified = arena.forall(binder, body).unwrap();

        let implication = arena.implies(quantified, r_var).unwrap();
        let not_r = arena.not(r_var).unwrap();
        let first_pair = arena.and(implication, quantified).unwrap();
        let conjunction = arena.and(first_pair, not_r).unwrap();
        let assertions = vec![conjunction];
        let config = SolverConfig::new().with_timeout(Duration::from_secs(5));

        let (skeleton, abstracted) =
            quantifier_boolean_skeleton(&mut arena, &assertions, None).expect("skeleton builds");
        // ONE, not two: the arena is hash-consed, so the two occurrences of
        // this universal are one node and share one atom. That sharing is
        // exactly what makes the skeleton refutable -- with a fresh atom per
        // occurrence, `(A => R) and B and (not R)` has a model.
        assert_eq!(
            abstracted, 1,
            "one interned universal, abstracted once and shared"
        );
        assert_eq!(
            contains_quantifier_within(&arena, &skeleton, None),
            Some(false),
            "the skeleton must be quantifier-free"
        );
        assert!(
            matches!(
                check_auto(&mut arena, &skeleton, &config).unwrap(),
                CheckResult::Unsat
            ),
            "the Boolean skeleton of this query is unsatisfiable"
        );

        // And the sibling, on the very same query, cannot see it.
        assert!(
            !ground_subset_refutes_quantified_query(&mut arena, &assertions, &config).unwrap(),
            "dropping every conjunct that CONTAINS a quantifier discards the refutation"
        );
    }

    /// Soundness-negative. The abstraction is a weakening, so its only possible
    /// error is a wrong `unsat`, and the query that would expose one is a
    /// SATISFIABLE skeleton. The two occurrences here are distinct universals,
    /// so nothing forces them equal and the skeleton has a model.
    #[test]
    fn bool_skeleton_does_not_refute_a_satisfiable_skeleton() {
        let mut arena = TermArena::new();
        let first_binder = arena.declare("skel_sat_a", Sort::Int).unwrap();
        let second_binder = arena.declare("skel_sat_b", Sort::Int).unwrap();
        let zero = arena.int_const(0);
        let one = arena.int_const(1);
        let first_variable = arena.var(first_binder);
        let second_variable = arena.var(second_binder);
        let first_body = arena.int_ge(first_variable, zero).unwrap();
        let second_body = arena.int_ge(second_variable, one).unwrap();
        let first = arena.forall(first_binder, first_body).unwrap();
        let second = arena.forall(second_binder, second_body).unwrap();
        let not_second = arena.not(second).unwrap();
        let assertions = vec![first, not_second];

        let (skeleton, abstracted) =
            quantifier_boolean_skeleton(&mut arena, &assertions, None).expect("skeleton builds");
        assert_eq!(abstracted, 2, "two distinct universals, two atoms");
        let config = SolverConfig::new().with_timeout(Duration::from_secs(5));
        assert!(
            !matches!(
                check_auto(&mut arena, &skeleton, &config).unwrap(),
                CheckResult::Unsat
            ),
            "two unrelated opaque atoms are satisfiable; refuting them would be a wrong unsat"
        );
    }

    /// Liveness of the abstraction itself, and of the sharing rule it relies
    /// on. A quantifier-free query must abstract ZERO occurrences — if it
    /// abstracted something, the rung's `unsat` would be the ordinary
    /// quantifier-free route wearing this rung's name. And two occurrences of
    /// the SAME subterm must share one atom, because that sharing is what makes
    /// the fixture above refutable at all.
    #[test]
    fn bool_skeleton_abstracts_nothing_without_quantifiers_and_shares_by_identity() {
        let mut arena = TermArena::new();
        let x = arena.int_var("skel_live_x").unwrap();
        let zero = arena.int_const(0);
        let ground = arena.eq(x, zero).unwrap();
        let (unchanged, abstracted) =
            quantifier_boolean_skeleton(&mut arena, &[ground], None).expect("skeleton builds");
        assert_eq!(abstracted, 0, "nothing to abstract in a ground query");
        assert_eq!(unchanged, vec![ground], "a ground query is returned as-is");

        let binder = arena.declare("skel_live_binder", Sort::Int).unwrap();
        let binder_variable = arena.var(binder);
        let body = arena.int_ge(binder_variable, zero).unwrap();
        let quantified = arena.forall(binder, body).unwrap();
        let (shared, count) =
            quantifier_boolean_skeleton(&mut arena, &[quantified, quantified], None)
                .expect("skeleton builds");
        assert_eq!(count, 1, "one interned subterm is abstracted once");
        assert_eq!(
            shared[0], shared[1],
            "identical subterms must map to the SAME atom"
        );
    }

    /// The liveness floor, reached through the ARMED body so the OFF lever
    /// cannot make the test vacuous.
    ///
    /// A query with no quantifiers abstracts nothing, so this rung must decline
    /// it even though it is unsatisfiable. Without the floor the rung would
    /// report `unsat` on a query the ordinary quantifier-free dispatch decided,
    /// and every row it "won" would be a route-attribution error rather than a
    /// new verdict.
    #[test]
    fn bool_skeleton_declines_a_query_it_abstracted_nothing_in() {
        let mut arena = TermArena::new();
        let x = arena.int_var("skel_floor_x").unwrap();
        let zero = arena.int_const(0);
        let one = arena.int_const(1);
        let x_is_zero = arena.eq(x, zero).unwrap();
        let x_is_one = arena.eq(x, one).unwrap();
        let assertions = vec![x_is_zero, x_is_one];
        let config = SolverConfig::new().with_timeout(Duration::from_secs(5));

        // The query really is refutable, so declining it is a decision and not
        // an accident of the query being satisfiable.
        assert!(
            matches!(
                check_auto(&mut arena, &assertions, &config).unwrap(),
                CheckResult::Unsat
            ),
            "control: this ground query IS unsat"
        );
        assert!(
            !skeleton_refutes_quantified_query_armed(&mut arena, &assertions, &config).unwrap(),
            "a query with no quantifier to abstract is not this rung's to claim"
        );
        // And through the shipped entry point, which since ADR-2025 is ARMED by
        // default -- so this also pins that the default really is on.
        assert!(
            !skeleton_refutes_quantified_query(&mut arena, &assertions, &config).unwrap(),
            "the shipped entry point declines it too"
        );
    }

    /// Maximality — the property the abstraction's soundness rests on.
    ///
    /// `forall x. exists y. y >= x` contains two quantifiers, one nested inside
    /// the other. Exactly ONE subterm may be abstracted: the outermost. The
    /// inner `exists y. y >= x` varies with the bound `x`, so replacing it with
    /// a constant is not a weakening and could manufacture a wrong `unsat`.
    #[test]
    fn bool_skeleton_abstracts_only_the_outermost_quantifier() {
        let mut arena = TermArena::new();
        let outer = arena.declare("skel_max_outer", Sort::Int).unwrap();
        let inner = arena.declare("skel_max_inner", Sort::Int).unwrap();
        let outer_variable = arena.var(outer);
        let inner_variable = arena.var(inner);
        let body = arena.int_ge(inner_variable, outer_variable).unwrap();
        let existential = arena.exists(inner, body).unwrap();
        let universal = arena.forall(outer, existential).unwrap();

        let (skeleton, abstracted) =
            quantifier_boolean_skeleton(&mut arena, &[universal], None).expect("skeleton builds");
        assert_eq!(
            abstracted, 1,
            "only the OUTERMOST quantifier may be abstracted; the nested one \
             varies with the bound variable and a constant cannot track it"
        );
        assert_eq!(
            contains_quantifier_within(&arena, &skeleton, None),
            Some(false),
            "replacing the outermost quantifier removes the nested one with it"
        );
    }

    #[test]
    fn mbqi_free_int_symbol_policy_uses_exact_source_and_excludes_binders() {
        let mut arena = TermArena::new();
        let function = arena
            .declare_fun("scalar_policy_f", &[Sort::Int], Sort::Int)
            .unwrap();
        let binder = arena.declare("scalar_policy_x", Sort::Int).unwrap();
        let first = arena.declare("scalar_policy_first", Sort::Int).unwrap();
        let second = arena.declare("scalar_policy_second", Sort::Int).unwrap();
        let binder_variable = arena.var(binder);
        let first_variable = arena.var(first);
        let second_variable = arena.var(second);
        let application = arena.apply(function, &[binder_variable]).unwrap();
        let sum = arena.int_add(first_variable, second_variable).unwrap();
        let body = arena.eq(application, sum).unwrap();
        let universal = arena.forall(binder, body).unwrap();
        assert_eq!(
            mbqi_free_int_symbols(&arena, &[universal], &[universal]),
            Some(vec![first, second])
        );

        let third = arena.declare("scalar_policy_third", Sort::Int).unwrap();
        let zero = arena.int_const(0);
        let third_variable = arena.var(third);
        let third_ground = arena.int_ge(third_variable, zero).unwrap();
        assert!(
            mbqi_free_int_symbols(&arena, &[universal, third_ground], &[universal]).is_none(),
            "more than two exact-source free Int symbols must decline"
        );

        let real = arena.declare("scalar_policy_real", Sort::Real).unwrap();
        let real_zero = arena.real_const(Rational::zero());
        let real_variable = arena.var(real);
        let real_ground = arena.real_ge(real_variable, real_zero).unwrap();
        assert!(
            mbqi_free_int_symbols(&arena, &[universal, real_ground], &[universal]).is_none(),
            "a free non-Int source symbol must decline"
        );
    }

    #[test]
    fn mbqi_free_int_value_pool_is_complete_neighbor_closed_or_declines() {
        let mut arena = TermArena::new();
        let symbol = arena.declare("scalar_pool_y", Sort::Int).unwrap();
        let variable = arena.var(symbol);
        let seven = arena.int_const(7);
        let assertion = arena.int_le(variable, seven).unwrap();
        let mut model = Model::new();
        model.set(symbol, Value::Int(5));
        assert_eq!(
            mbqi_free_int_value_pool(&arena, &[assertion], &model),
            Some(vec![-1, 0, 1, 4, 5, 6, 7, 8])
        );

        let mut overflow_assertions = Vec::new();
        for value in (0_i128..=18).step_by(3) {
            let constant = arena.int_const(value);
            overflow_assertions.push(arena.int_le(variable, constant).unwrap());
        }
        assert!(
            mbqi_free_int_value_pool(&arena, &overflow_assertions, &Model::new()).is_none(),
            "the neighbor-closed pool must decline instead of truncating"
        );
    }

    #[test]
    fn mbqi_evaluated_value_pool_uses_uf_results_and_ground_source_only() {
        let mut arena = TermArena::new();
        let function = arena
            .declare_fun("evaluated_pool_f", &[Sort::Int], Sort::Int)
            .unwrap();
        let binder = arena.declare("evaluated_pool_x", Sort::Int).unwrap();
        let scalar = arena.declare("evaluated_pool_y", Sort::Int).unwrap();
        let binder_variable = arena.var(binder);
        let scalar_variable = arena.var(scalar);
        let three = arena.int_const(3);
        let four = arena.int_const(4);
        let binder_product = arena.int_mul(binder_variable, three).unwrap();
        let binder_application = arena.apply(function, &[binder_variable]).unwrap();
        let universal_body = arena.eq(binder_product, binder_application).unwrap();
        let universal = arena.forall(binder, universal_body).unwrap();
        let ground_product = arena.int_mul(scalar_variable, four).unwrap();
        let ground_application = arena.apply(function, &[scalar_variable]).unwrap();
        let ground = arena.int_le(ground_product, ground_application).unwrap();

        let interpretation =
            axeyum_ir::FuncValue::constant_value(vec![Sort::Int], Sort::Int, Value::Int(5))
                .define_value(&[Value::Int(2)], Value::Int(9));
        let mut model = Model::new();
        model.set(binder, Value::Int(100));
        model.set(scalar, Value::Int(2));
        model.set_function(function, interpretation);

        assert_eq!(
            mbqi_evaluated_free_int_value_pool(&arena, &[universal, ground], &model),
            Some(vec![-1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 99, 100, 101])
        );
        assert!(
            !mbqi_evaluated_free_int_value_pool(&arena, &[universal, ground], &model)
                .unwrap()
                .contains(&300),
            "the evaluable-looking binder product must not enter the ground pool"
        );
    }

    #[test]
    fn mbqi_candidate_config_honors_expired_shared_deadline() {
        assert!(mbqi_config_with_deadline(&SolverConfig::new(), Some(Instant::now())).is_none());
    }

    #[test]
    fn mbqi_one_level_fixed_retry_is_guarded_and_replays_unfixed_seed_111_shape() {
        let mut arena = TermArena::new();
        let f = arena
            .declare_fun("one_level_f", &[Sort::Int], Sort::Int)
            .unwrap();
        let g = arena
            .declare_fun("one_level_g", &[Sort::Int], Sort::Int)
            .unwrap();
        let binder = arena.declare("one_level_x", Sort::Int).unwrap();
        let scalar = arena.declare("one_level_y", Sort::Int).unwrap();

        let binder_variable = arena.var(binder);
        let minus_two = arena.int_const(-2);
        let f_at_binder = arena.apply(f, &[binder_variable]).unwrap();
        let universal_body = arena.eq(f_at_binder, minus_two).unwrap();
        let universal = arena.forall(binder, universal_body).unwrap();

        let four = arena.int_const(4);
        let minus_four = arena.int_const(-4);
        let one = arena.int_const(1);
        let scalar_variable = arena.var(scalar);
        let f_minus_four = arena.apply(f, &[minus_four]).unwrap();
        let scalar_plus_f = arena.int_add(scalar_variable, f_minus_four).unwrap();
        let lower_bound = arena.int_add(scalar_plus_f, one).unwrap();
        let g_four = arena.apply(g, &[four]).unwrap();
        let ground_bound = arena.int_ge(g_four, lower_bound).unwrap();

        let g_f_minus_four = arena.apply(g, &[f_minus_four]).unwrap();
        let g_one = arena.apply(g, &[one]).unwrap();
        let f_g_one = arena.apply(f, &[g_one]).unwrap();
        let ground_equality = arena.eq(g_f_minus_four, f_g_one).unwrap();
        let assertions = vec![universal, ground_bound, ground_equality];
        // This asserts a deterministic semantic invariant. The fixed MBQI
        // round/instance caps bound the search; a wall-clock budget would make
        // the expected SAT depend on host speed and load.
        let config = SolverConfig::new();

        assert!(matches!(
            prove_unsat_by_mbqi_inner(&mut arena, &assertions, &config, false, &mut false).unwrap(),
            CheckResult::Unknown(_)
        ));

        let minus_five = arena.int_const(-5);
        let fixing = arena.eq(scalar_variable, minus_five).unwrap();
        let mut fixed_assertions = assertions.clone();
        fixed_assertions.push(fixing);
        let fixed_result =
            prove_unsat_by_mbqi_inner(&mut arena, &fixed_assertions, &config, false, &mut false)
                .unwrap();
        assert!(
            matches!(fixed_result, CheckResult::Sat(_)),
            "fixed query must be satisfiable, got {fixed_result:?}"
        );

        let CheckResult::Sat(model) =
            prove_unsat_by_mbqi(&mut arena, &assertions, &config).unwrap()
        else {
            panic!("one guarded fixed-query level must recover the measured model");
        };
        assert!(crate::check_model(&arena, &assertions, &model).unwrap());
        assert_eq!(model.get(scalar), Some(Value::Int(-5)));
    }

    #[test]
    fn mbqi_one_level_fixed_retry_never_transfers_non_sat_result() {
        let arena = TermArena::new();
        assert!(
            replay_one_level_fixed_mbqi_candidate(&arena, &[], CheckResult::Unsat)
                .unwrap()
                .is_none()
        );
        assert!(
            replay_one_level_fixed_mbqi_candidate(
                &arena,
                &[],
                CheckResult::Unknown(UnknownReason {
                    kind: UnknownKind::Incomplete,
                    detail: "fixed-query control".to_owned(),
                }),
            )
            .unwrap()
            .is_none()
        );
    }

    #[test]
    fn mbqi_profile_completion_is_outer_only_and_deadline_bound() {
        let mut arena = TermArena::new();
        let function = arena
            .declare_fun("profile_outer_f", &[Sort::Int], Sort::Int)
            .unwrap();
        let binder = arena.declare("profile_outer_x", Sort::Int).unwrap();
        let variable = arena.var(binder);
        let application = arena.apply(function, &[variable]).unwrap();
        let nested = arena.apply(function, &[application]).unwrap();
        let minus_one = arena.int_const(-1);
        let at_minus_one = arena.apply(function, &[minus_one]).unwrap();
        let zero = arena.int_const(0);
        let nonnegative = arena.int_ge(application, zero).unwrap();
        let increasing = arena.int_gt(nested, at_minus_one).unwrap();
        let body = arena.and(nonnegative, increasing).unwrap();
        let universal = arena.forall(binder, body).unwrap();
        let assertions = vec![universal];
        let config = SolverConfig::new().with_timeout(Duration::from_secs(2));

        assert!(matches!(
            prove_unsat_by_mbqi_inner(&mut arena, &assertions, &config, false, &mut false).unwrap(),
            CheckResult::Unknown(_)
        ));
        let CheckResult::Sat(model) =
            prove_unsat_by_mbqi_inner(&mut arena, &assertions, &config, true, &mut false).unwrap()
        else {
            panic!("the outer profile completion must recover the checked model");
        };
        assert!(crate::check_model(&arena, &assertions, &model).unwrap());

        assert!(
            complete_mbqi_profile_guided_candidate(
                &mut arena,
                &assertions,
                &[universal],
                &[],
                &config,
                Some(Instant::now()),
            )
            .is_none(),
            "an expired shared deadline must decline before QF search"
        );
    }

    #[test]
    fn mbqi_profile_completion_caps_instances_and_never_transfers_unsat() {
        let mut arena = TermArena::new();
        let mut instances = Vec::new();
        for value in 0..MAX_MBQI_PROFILE_COMPLETION_INSTANCES {
            let instance = arena.int_const(i128::try_from(value).unwrap());
            assert!(push_mbqi_profile_completion_instance(
                &mut instances,
                instance
            ));
        }
        assert_eq!(instances.len(), MAX_MBQI_PROFILE_COMPLETION_INSTANCES);
        let duplicate = instances[0];
        assert!(!push_mbqi_profile_completion_instance(
            &mut instances,
            duplicate
        ));
        let one_over = arena.int_const(1000);
        assert!(!push_mbqi_profile_completion_instance(
            &mut instances,
            one_over
        ));
        assert_eq!(MAX_MBQI_PROFILE_COMPLETION_ROUNDS, 32);

        let function = arena
            .declare_fun("profile_unsat_f", &[Sort::Int], Sort::Int)
            .unwrap();
        let binder = arena.declare("profile_unsat_x", Sort::Int).unwrap();
        let variable = arena.var(binder);
        let application = arena.apply(function, &[variable]).unwrap();
        let zero = arena.int_const(0);
        let body = arena.int_ge(application, zero).unwrap();
        let universal = arena.forall(binder, body).unwrap();
        let contradiction = arena.bool_const(false);
        let assertions = vec![universal, contradiction];
        let config = SolverConfig::new().with_timeout(Duration::from_secs(1));
        let deadline = Instant::now().checked_add(Duration::from_secs(1));
        assert!(
            complete_mbqi_profile_guided_candidate(
                &mut arena,
                &assertions,
                &[universal],
                &[contradiction],
                &config,
                deadline,
            )
            .is_none(),
            "inner QF UNSAT must decline instead of transferring"
        );
        assert!(
            complete_mbqi_profile_guided_candidate(
                &mut arena,
                &assertions,
                &[universal, universal],
                &[contradiction],
                &config,
                deadline,
            )
            .is_none(),
            "multiple universals are outside ADR-0364"
        );
    }

    #[test]
    fn abv_online_probe_isolated_from_caller_arena() {
        let mut arena = TermArena::new();
        let left = arena.array_var("isolated_abv_left", 4, 8).unwrap();
        let right = arena.array_var("isolated_abv_right", 4, 8).unwrap();
        let equal = arena.eq(left, right).unwrap();
        let different = arena.not(equal).unwrap();
        let assertions = [different];
        let features = Features::scan_within(&arena, &assertions, None).unwrap();
        let original_terms = arena.len();
        let mut recorder = None;

        let result = dispatch_abv_online(
            &mut arena,
            &assertions,
            &SolverConfig::default(),
            &features,
            None,
            &mut recorder,
        )
        .unwrap();
        let Some(CheckResult::Sat(model)) = result else {
            panic!("expected the isolated ABV probe to decide SAT");
        };
        assert_eq!(arena.len(), original_terms);
        assert_eq!(
            eval(&arena, different, &model.to_assignment()),
            Ok(Value::Bool(true))
        );
    }

    /// ADR-1955's named hazard, stated where it can fail.
    ///
    /// `Features::note_sort` recurses into an array's components. A nested
    /// component is an arena-interned id, so the arena-free
    /// `ArraySortKey::to_sort` returns `None` for it, and a recursion that took
    /// that `None` as "nothing below" would stop one level short. Everywhere
    /// else in this change that `None` is the CONSERVATIVE answer and makes a
    /// route decline; here it is the WRONG answer, because a feature scan that
    /// under-reports does not decline — it routes the query as something it is
    /// not, which is a wrong-verdict path rather than a decline.
    ///
    /// The query is chosen so the leaf sorts appear NOWHERE except under the
    /// nesting: the only assertion is an equality between two nested arrays, so
    /// no term in the arena has sort `Real`. Reading the leaf would set
    /// `has_real` through the `select` term's own sort and the test would pass
    /// with the recursion deleted.
    #[test]
    fn note_sort_sees_a_leaf_that_only_exists_under_a_nesting_level() {
        let mut arena = TermArena::new();
        let inner = arena.intern_array_sort(ArraySortKey::Int, ArraySortKey::Real);
        let nested = Sort::Array {
            index: ArraySortKey::Int,
            element: ArraySortKey::Array(inner),
        };
        let left_symbol = arena.declare("nested_left", nested).unwrap();
        let right_symbol = arena.declare("nested_right", nested).unwrap();
        let left = arena.var(left_symbol);
        let right = arena.var(right_symbol);
        let equal = arena.eq(left, right).unwrap();
        let assertions = [equal];

        // The premise: no term here is Real-sorted. If one were, `has_real`
        // would be set by that term and this test could not see the recursion.
        for index in 0..arena.len() {
            let term = arena.term_by_index(index).expect("dense index");
            assert_ne!(
                arena.sort_of(term),
                Sort::Real,
                "the fixture leaked a Real-sorted TERM, so it no longer tests \
                 the recursion through the interned component"
            );
        }

        let features = Features::scan_within(&arena, &assertions, None).unwrap();
        assert!(
            features.has_real,
            "`Features::note_sort` did not see the `Real` leaf of \
             `(Array Int (Array Int Real))`. ADR-1955 named this exact site: a \
             feature scan that stops at an interned component under-reports \
             `has_real`/`has_non_bv_array` and the query is MIS-ROUTED rather \
             than declined."
        );
        assert!(
            features.has_nested_array,
            "a nested array must be reported as nested, or no route can gate \
             on it by name"
        );
        // The control on the control: a FLAT `(Array Int Int)` must NOT set
        // `has_real`, so the assertion above is not passing on a scan that sets
        // every flag for every query.
        let mut flat_arena = TermArena::new();
        let flat = Sort::Array {
            index: ArraySortKey::Int,
            element: ArraySortKey::Int,
        };
        let a_symbol = flat_arena.declare("flat_left", flat).unwrap();
        let b_symbol = flat_arena.declare("flat_right", flat).unwrap();
        let a = flat_arena.var(a_symbol);
        let b = flat_arena.var(b_symbol);
        let flat_eq = flat_arena.eq(a, b).unwrap();
        let flat_features = Features::scan_within(&flat_arena, &[flat_eq], None).unwrap();
        assert!(
            !flat_features.has_real,
            "the flat control set `has_real` with no Real anywhere; the scan \
             reports flags it did not measure"
        );
        assert!(
            !flat_features.has_nested_array,
            "the flat control was reported as nested"
        );
    }

    #[test]
    fn aufbv_online_probe_isolated_from_caller_arena() {
        let mut arena = TermArena::new();
        let left = arena.array_var("isolated_aufbv_left", 4, 4).unwrap();
        let right = arena.array_var("isolated_aufbv_right", 4, 4).unwrap();
        let function = arena
            .declare_fun("isolated_aufbv_f", &[Sort::BitVec(4)], Sort::BitVec(4))
            .unwrap();
        let x = arena.bv_var("isolated_aufbv_x", 4).unwrap();
        let fx = arena.apply(function, &[x]).unwrap();
        let function_fixed = arena.eq(fx, x).unwrap();
        let equal = arena.eq(left, right).unwrap();
        let different = arena.not(equal).unwrap();
        let assertions = [function_fixed, different];
        let features = Features::scan_within(&arena, &assertions, None).unwrap();
        let original_terms = arena.len();
        let mut recorder = None;

        let result = dispatch_ufbv_online(
            &mut arena,
            &assertions,
            &SolverConfig::default(),
            &features,
            &mut recorder,
        )
        .unwrap();
        let Some(CheckResult::Sat(model)) = result else {
            panic!("expected the isolated AUFBV probe to decide SAT");
        };
        assert_eq!(arena.len(), original_terms);
        let assignment = model.to_assignment();
        assert!(
            assertions
                .iter()
                .all(|&assertion| eval(&arena, assertion, &assignment) == Ok(Value::Bool(true)))
        );
    }

    #[test]
    fn check_auto_uses_term_identity_refuter_before_theory_routes() {
        let mut arena = TermArena::new();
        let x = arena.real_var("x").unwrap();
        let y = arena.real_var("y").unwrap();
        let true_ = arena.bool_const(true);
        let ite = arena.ite(true_, x, y).unwrap();
        let eq = arena.eq(x, ite).unwrap();
        let diseq = arena.not(eq).unwrap();

        let config = SolverConfig::default();
        let (result, trace) = check_auto_explained(&mut arena, &[diseq], &config).unwrap();
        assert!(
            matches!(result, CheckResult::Unsat),
            "term identity disequality must be unsat, got {result:?}"
        );
        let trace = trace.to_string();
        assert!(
            trace.contains("term-identity-refuter"),
            "trace should record term-identity-refuter, got:\n{trace}"
        );
    }

    #[test]
    fn lia_budget_unknown_annotation_reports_skipped_uf_context() {
        let mut arena = TermArena::new();
        let f = arena
            .declare_fun("f", &[Sort::Int], Sort::Int)
            .expect("declare f");
        let x = arena.int_var("x").expect("x");
        let y = arena.int_var("y").expect("y");
        let fx = arena.apply(f, &[x]).expect("f(x)");
        let fy = arena.apply(f, &[y]).expect("f(y)");
        let assertion = arena.eq(fx, fy).expect("eq");
        let reason = UnknownReason {
            kind: UnknownKind::ResourceLimit,
            detail: "inner arithmetic timeout".to_string(),
        };

        let annotated = annotate_lia_budget_before_uf(&arena, &[assertion], &reason);

        assert_eq!(annotated.kind, UnknownKind::ResourceLimit);
        assert!(annotated.detail.contains("inner arithmetic timeout"));
        assert!(
            annotated
                .detail
                .contains("downstream UF-aware routes were not reached")
        );
        assert!(annotated.detail.contains("arithmetic_function=true"));
        assert!(annotated.detail.contains("ackermann_pairs=1"));
    }

    #[test]
    fn overbound_integer_uf_arith_skips_generic_lia_dpll_for_uf_routes() {
        let mut arena = TermArena::new();
        let f = arena
            .declare_fun("f", &[Sort::Int], Sort::Int)
            .expect("declare f");
        let mut assertions = Vec::new();
        for i in 0..12 {
            let v = arena.int_var(&format!("x{i}")).expect("x");
            let app = arena.apply(f, &[v]).expect("f(x)");
            let value = arena.int_const(i128::from(i));
            assertions.push(arena.eq(app, value).expect("pin app"));
        }
        while assertions.len() <= MAX_PRE_LIA_UF_PROBE_ASSERTIONS {
            let i = assertions.len();
            let pad = arena.int_var(&format!("pad{i}")).expect("pad");
            let zero = arena.int_const(0);
            assertions.push(arena.int_ge(pad, zero).expect("pad>=0"));
        }

        assert!(
            crate::euf::ackermann_congruence_pairs(&arena, &assertions)
                > crate::euf::MAX_ACKERMANN_CONGRUENCE_PAIRS
        );
        let features = Features::scan_within(&arena, &assertions, None).unwrap();
        assert!(should_route_uf_arith_before_lia_dpll(
            &arena,
            &assertions,
            &features
        ));

        let mut trace = RouteTrace::new();
        let mut rec = Some(&mut trace);
        let result = dispatch_int_linear_refuters(
            &mut arena,
            &assertions,
            &SolverConfig::default(),
            &features,
            None,
            &mut rec,
        )
        .expect("dispatch");

        assert!(
            result.is_none(),
            "linear refuters should fall through to UF routes"
        );
        let trace_text = trace.to_string();
        assert!(
            trace_text.contains("lia-dpll: declined"),
            "trace should record the skipped generic LIA route, got:\n{trace_text}"
        );
        assert!(
            trace_text.contains("route the single large function-free arithmetic abstraction"),
            "trace should explain the UF-aware scheduling, got:\n{trace_text}"
        );
    }

    /// S2 dispatch-overrun fix regression
    /// (`docs/plan/smt-parity-plan-2026-09-05.md` row S2,
    /// `crate::dpll_lia::arith_dpll_admission_preflight`). Before the fix,
    /// `lia-dpll` always spent `online_lia_probe_config`'s share of the
    /// caller's reserve (a fixed fraction of the timeout, ~8 s on the
    /// standard 24 s budget) on the online CDCL(T) probe BEFORE checking
    /// whether the query's own Boolean-arithmetic skeleton already exceeds
    /// the joint size admission boundary
    /// (`dpll_lia::exceeds_pre_sat_skeleton_boundary`) — a constant the
    /// abstraction's own atom/CNF-variable counts already answer. This builds
    /// a disjunction that crosses the boundary, combined disjunctively so
    /// `lia-simplex` above it declines as `Unsupported` rather than deciding
    /// the conjunctive system directly, and asserts the decline stays far
    /// below the reserve it used to spend unconditionally.
    ///
    /// **The fixture moved on 2026-09-08 and it had to.** It used to cross on
    /// the ATOM dimension (1,300 integer atoms past a 1,280-atom envelope). The
    /// envelope was re-derived against the native CDCL core and is now 10,240
    /// atoms / 16,384 CNF variables, so this query became admissible and the
    /// test failed with `Sat` — correctly: it is a satisfiable disjunction, and
    /// the solver now decides it. Crossing on ATOMS instead would need >10,240
    /// distinct arithmetic atoms, and `ArithAbstractor::abstract_term` dedups
    /// each new atom against every prior one with a linear scan, so that is
    /// over 100M comparisons in a debug build. So the fixture now crosses on the
    /// CNF-VARIABLE dimension, which the envelope's `||` makes sufficient and
    /// which plain Boolean padding reaches linearly.
    #[test]
    fn oversized_lia_dpll_admission_declines_before_spending_the_online_probe_reserve() {
        // Two SEPARATE dimensions, deliberately kept SMALL on the expensive one:
        // `ArithAbstractor::abstract_term` dedups each new theory atom against
        // every prior one with a linear scan (`dpll_lia.rs`'s
        // `self.atoms.iter().any(...)`, pre-existing), so N distinct arithmetic
        // atoms cost O(N²) to build. `INT_ATOMS` is therefore only just past
        // `MAX_PRE_SAT_ARITH_ATOMS` (1,024) — enough for the base trigger's
        // atom half, and ~1.7M comparisons rather than the >100M that clearing
        // the 10,240-atom envelope on this dimension would cost. `BOOL_PAD`
        // does the rest: plain Boolean skeleton variables carry none of that
        // dedup cost (see the 20,000-variable
        // `abstractor_scales_linearly_on_a_wide_boolean_disjunction` test
        // above) and push the CNF-variable count past
        // `MAX_MODERATE_PRE_SAT_CNF_VARS` (16,384), which the envelope's `||`
        // makes sufficient on its own.
        const INT_ATOMS: usize = 1_300;
        const BOOL_PAD: usize = 12_000;
        let mut arena = TermArena::new();
        let zero = arena.int_const(0);
        let mut atoms = Vec::with_capacity(INT_ATOMS + BOOL_PAD);
        for index in 0..INT_ATOMS {
            let var = arena
                .int_var(&format!("wide_int_{index}"))
                .expect("fresh int var");
            atoms.push(arena.int_le(var, zero).expect("atom"));
        }
        for index in 0..BOOL_PAD {
            let symbol = arena
                .declare(&format!("wide_bool_{index}"), Sort::Bool)
                .expect("fresh Boolean symbol");
            atoms.push(arena.var(symbol));
        }
        let mut disjunction = atoms[0];
        for &atom in &atoms[1..] {
            disjunction = arena.or(disjunction, atom).expect("disjunction");
        }
        let assertions = [disjunction];

        let features = Features::scan_within(&arena, &assertions, None).expect("scan");

        // Reference-frame calibration (this codebase's own convention for a
        // wall-clock assertion that must survive a loaded, shared host — see
        // `docs/research/08-planning/frontier-ratchet-reference-frame.md`):
        // time the SAME abstraction build the preflight (and, on the
        // admissible path, `run_arith_dpll`) does directly, on a scratch
        // clone, right before the timed call below. Both measurements pay
        // whatever the host's current contention costs, so their RATIO stays
        // meaningful even when the absolute numbers are inflated by a busy
        // box or a debug build's unoptimized `O(n)`-per-atom dedup scan
        // (`ArithAbstractor::abstract_term`, pre-existing, not part of this
        // fix).
        let calibration_started = Instant::now();
        let mut calibration_arena = arena.clone();
        let _calibration =
            crate::dpll_lia::IncrementalArithDpll::new(&mut calibration_arena, &assertions)
                .expect("calibration build");
        let calibration_elapsed = calibration_started.elapsed();

        let mut trace = RouteTrace::new();
        let mut rec = Some(&mut trace);
        let config = SolverConfig {
            timeout: Some(Duration::from_secs(24)),
            ..SolverConfig::default()
        };
        let result = dispatch_int_linear_refuters(
            &mut arena,
            &assertions,
            &config,
            &features,
            None,
            &mut rec,
        )
        .expect("dispatch")
        .expect(
            "lia-dpll decides Unknown (an admission decline is still a decision \
                         `dispatch_int_linear_refuters` returns as `Some`, not a fallthrough \
                         `None` — only an `Unsupported` error falls through)",
        );
        let CheckResult::Unknown(reason) = result else {
            panic!("expected an Unknown admission decline, got {result:?}");
        };
        assert_eq!(reason.kind, UnknownKind::ResourceLimit);
        assert!(
            reason
                .detail
                .contains("pre-SAT skeleton exceeds the joint resource boundary"),
            "got: {}",
            reason.detail
        );
        let trace_text = trace.to_string();
        assert!(
            trace_text.contains("lia-dpll: declined"),
            "expected a recorded lia-dpll decline, got:\n{trace_text}"
        );
        assert!(
            trace_text.contains("pre-SAT skeleton exceeds the joint resource boundary"),
            "expected the size-admission message (not a budget/timeout message), got:\n{trace_text}"
        );

        let attempts = trace.attempts();
        let idx = attempts
            .iter()
            .position(|a| a.route == "lia-dpll")
            .expect("lia-dpll attempt recorded");
        let elapsed = trace.elapsed()[idx];
        // Bound the RATIO to the calibration, not an absolute constant: the
        // whole dispatch (bv2nat-range probe, Diophantine, `lia-simplex`'s
        // decline, and lia-dpll's preflight) should cost a small multiple of
        // ONE abstraction build, because that preflight build is the only
        // expensive step this path takes — it must NOT also pay for a real
        // online CDCL(T) probe (`check_qf_lia_online_cdclt`), which is what
        // the pre-fix code always did first (a FIXED ~8s on the standard
        // 24s budget, `online_lia_probe_config`, measured on the real corpus
        // files:
        // `docs/research/11-design-review/2026-09-05-arith-timeout-profiles.md`).
        // A flat +50ms floor keeps this from being flaky when both
        // measurements round to sub-millisecond on a fast, idle host.
        let budget = calibration_elapsed
            .saturating_mul(10)
            .saturating_add(Duration::from_millis(50));
        assert!(
            elapsed < budget,
            "lia-dpll's size-admission decline must cost close to ONE abstraction build \
             ({calibration_elapsed:?}), not also spend the online probe's reserve on an \
             already-inadmissible query; got {elapsed:?} against a budget of {budget:?}"
        );
    }

    #[test]
    fn exhausted_dispatch_cannot_start_a_fresh_uf_ladder() {
        let mut arena = TermArena::new();
        let f = arena.declare_fun("f", &[Sort::Int], Sort::Int).unwrap();
        let x = arena.int_var("x").unwrap();
        let app = arena.apply(f, &[x]).unwrap();
        let goal = arena.eq(app, x).unwrap();
        let features = Features::scan_within(&arena, &[goal], None).unwrap();
        let cfg = SolverConfig::new().with_timeout(Duration::from_secs(10));
        let mut trace = RouteTrace::new();
        let answer = dispatch_uf_routes(
            &mut arena,
            &[goal],
            &cfg,
            &features,
            Some(Instant::now()),
            &mut Some(&mut trace),
        ).unwrap();
        assert!(matches!(answer, Some(CheckResult::Unknown(r)) if r.kind == UnknownKind::Timeout));
        assert_eq!(trace.attempts().len(), 1);
        assert!(trace.decided_by().is_none());
        assert!(matches!(
            dispatch_uf_routes(&mut arena, &[goal], &cfg, &features, None, &mut None).unwrap(),
            Some(CheckResult::Sat(_))
        ));
    }

    #[test]
    fn arithmetic_uf_overbound_pre_lia_probe_decides_on_clone() {
        let mut arena = TermArena::new();
        let f = arena
            .declare_fun("f", &[Sort::Int], Sort::Int)
            .expect("declare f");
        let mut assertions = Vec::new();
        for i in 0..20 {
            let v = arena.int_var(&format!("pad{i}")).expect("pad");
            let app = arena.apply(f, &[v]).expect("f(pad)");
            let value = arena.int_const(i128::from(i));
            assertions.push(arena.eq(app, value).expect("pin app"));
        }
        let a = arena.int_var("a").expect("a");
        let b = arena.int_var("b").expect("b");
        let fa = arena.apply(f, &[a]).expect("f(a)");
        let fb = arena.apply(f, &[b]).expect("f(b)");
        let fa_eq_fb = arena.eq(fa, fb).expect("f(a)=f(b)");
        assertions.push(arena.not(fa_eq_fb).expect("diseq"));
        assertions.push(arena.eq(a, b).expect("a=b"));
        assert!(
            crate::euf::ackermann_congruence_pairs(&arena, &assertions)
                > crate::euf::MAX_ACKERMANN_CONGRUENCE_PAIRS
        );

        // This test checks dispatch and the proof result. Dedicated budget
        // tests cover the probe's wall-clock slice independently.
        let config = SolverConfig::default();
        let features = Features::scan_within(&arena, &assertions, None).unwrap();
        let mut trace = RouteTrace::new();
        let mut rec = Some(&mut trace);
        let result = dispatch_arith_uf_overbound_probe_before_lia(
            &arena,
            &assertions,
            &config,
            &features,
            &mut rec,
        )
        .unwrap();

        assert_eq!(result, Some(CheckResult::Unsat));
        let trace_text = trace.to_string();
        assert!(
            trace_text.contains("uf-arith-lazy-overbound-pre-lia: decided unsat"),
            "pre-LIA UF-aware route should decide the overbound congruence conflict, got:\n{trace_text}"
        );
    }

    /// `solve` routes a *too-wide-to-enumerate* (`BitVec(32)`) quantified EUF
    /// refutation through the e-graph keystone instantiation loop: finite-domain
    /// expansion refuses a 2³² domain (`QUANT_EXPAND_BIT_LIMIT`), so the fallback
    /// fires, and the congruence-aware trigger instantiation refutes it by firing
    /// `f(x)` at the ground `f(a)`. This pins the dispatch wiring (`solve` →
    /// keystone) in place. (UF is finite-scalar-only in the IR, so a 33-bit-plus
    /// domain is how an unbounded UF quantifier surfaces here.)
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn array_extensionality_conflict_is_unsat_via_congruence() {
        // a = b ∧ select(a, i) ≠ select(b, i) over a 16-bit index (too wide for the
        // eager extensionality enumeration, which refuses indices above its small
        // finite-index cap) ⇒ UNSAT
        // by congruence: a = b makes select(a,i) and select(b,i) congruent.
        let mut arena = TermArena::new();
        let a = arena.array_var("a", 16, 8).unwrap();
        let b = arena.array_var("b", 16, 8).unwrap();
        let i = arena.bv_var("i", 16).unwrap();
        let sa = arena.select(a, i).unwrap();
        let sb = arena.select(b, i).unwrap();
        let a_eq_b = arena.eq(a, b).unwrap();
        let sel_ne = {
            let e = arena.eq(sa, sb).unwrap();
            arena.not(e).unwrap()
        };
        let result = solve(&mut arena, &[a_eq_b, sel_ne], &SolverConfig::default()).unwrap();
        assert!(
            matches!(result, CheckResult::Unsat),
            "wide-index array extensionality conflict must be unsat, got {result:?}"
        );
    }

    #[test]
    #[allow(clippy::many_single_char_names)]
    fn solve_refutes_wide_bv_quantified_euf_via_keystone() {
        let mut arena = TermArena::new();
        let w = 32;
        let bv = Sort::BitVec(w);
        let f = arena.declare_fun("f", &[bv], bv).unwrap();
        let a = arena.bv_var("a", w).unwrap();
        let b = arena.bv_var("b", w).unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        // f(a) = b ∧ a ≠ b
        let fa_eq_b = arena.eq(fa, b).unwrap();
        let a_eq_b = arena.eq(a, b).unwrap();
        let a_ne_b = arena.not(a_eq_b).unwrap();
        // ∀x. f(x) = x  (over a domain too wide to enumerate)
        let x = arena.declare("x", bv).unwrap();
        let xv = arena.var(x);
        let fx = arena.apply(f, &[xv]).unwrap();
        let body = arena.eq(fx, xv).unwrap();
        let forall = arena.forall(x, body).unwrap();

        // Instantiating x↦a gives f(a)=a, which with f(a)=b forces a=b ⨯ a≠b.
        let config = SolverConfig::default();
        let result = solve(&mut arena, &[forall, fa_eq_b, a_ne_b], &config).unwrap();
        assert!(
            matches!(result, CheckResult::Unsat),
            "expected Unsat from keystone instantiation, got {result:?}"
        );
    }

    // -----------------------------------------------------------------------
    // Bounded EXACT int-blast (QF_NIA UNSAT blind spot).
    // -----------------------------------------------------------------------

    /// `x*x = 2 ∧ 0 ≤ x ≤ 5`: no integer in `[0,5]` squares to 2, so the bounded
    /// box is finite and the exact blast must REFUTE it (the width ladder alone
    /// only ever says `Unknown` for `x*x = 2`).
    #[test]
    fn bounded_nonlinear_square_no_root_is_unsat() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let xv = arena.var(x);
        let sq = arena.int_mul(xv, xv).unwrap();
        let two = arena.int_const(2);
        let zero = arena.int_const(0);
        let five = arena.int_const(5);
        let eq = arena.eq(sq, two).unwrap();
        let lo = arena.int_ge(xv, zero).unwrap();
        let hi = arena.int_le(xv, five).unwrap();
        let result = check_auto(&mut arena, &[eq, lo, hi], &SolverConfig::default()).unwrap();
        assert!(
            matches!(result, CheckResult::Unsat),
            "bounded x*x=2 must be unsat, got {result:?}"
        );
    }

    #[test]
    fn int_mod_by_zero_underspecification_is_not_refuted() {
        // SMT-LIB leaves `mod` by zero underspecified. This formula is satisfiable:
        // choose i7 = 0, so both modulo terms denote `mod(0, 0)`, then choose that
        // total-function value above 775. The in-tree evaluator convention
        // `mod 0 0 = 0` must therefore never be used as an UNSAT proof.
        let mut arena = TermArena::new();
        let i7 = arena.declare("i7", Sort::Int).unwrap();
        let i7v = arena.var(i7);
        let zero = arena.int_const(0);
        let five = arena.int_const(5);
        let forty_six = arena.int_const(46);
        let seven_seventy_five = arena.int_const(775);
        let i7_mod_5 = arena.int_mod(i7v, five).unwrap();
        let mod_0_i7_mod_5 = arena.int_mod(zero, i7_mod_5).unwrap();
        let le = arena.int_le(mod_0_i7_mod_5, forty_six).unwrap();
        let not_le = arena.not(le).unwrap();
        let mod_0_0 = arena.int_mod(zero, zero).unwrap();
        let gt = arena.int_lt(seven_seventy_five, mod_0_0).unwrap();

        let result = check_auto(&mut arena, &[not_le, gt], &SolverConfig::default());
        assert!(
            !matches!(result, Ok(CheckResult::Unsat)),
            "SMT-LIB underspecified mod-by-zero formula must not be refuted, got {result:?}"
        );
    }

    #[test]
    fn int_mod_by_nonzero_constant_can_still_be_refuted() {
        let mut arena = TermArena::new();
        let five = arena.int_const(5);
        let two = arena.int_const(2);
        let zero = arena.int_const(0);
        let modulo = arena.int_mod(five, two).unwrap();
        let false_assertion = arena.eq(modulo, zero).unwrap();

        let result = check_auto(&mut arena, &[false_assertion], &SolverConfig::default());
        assert!(
            matches!(result, Ok(CheckResult::Unsat)),
            "nonzero constant divisor has fixed SMT-LIB semantics and remains refutable, got {result:?}"
        );
    }

    /// `x*y = 7 ∧ 2 ≤ x,y ≤ 3`: products in range are 4,6,9, never 7 ⇒ unsat.
    #[test]
    fn bounded_product_no_factorization_is_unsat() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let y = arena.declare("y", Sort::Int).unwrap();
        let (xv, yv) = (arena.var(x), arena.var(y));
        let prod = arena.int_mul(xv, yv).unwrap();
        let seven = arena.int_const(7);
        let two = arena.int_const(2);
        let three = arena.int_const(3);
        let eq = arena.eq(prod, seven).unwrap();
        let xlo = arena.int_ge(xv, two).unwrap();
        let xhi = arena.int_le(xv, three).unwrap();
        let ylo = arena.int_ge(yv, two).unwrap();
        let yhi = arena.int_le(yv, three).unwrap();
        let result = check_auto(
            &mut arena,
            &[eq, xlo, xhi, ylo, yhi],
            &SolverConfig::default(),
        )
        .unwrap();
        assert!(
            matches!(result, CheckResult::Unsat),
            "bounded x*y=7 (2..3) must be unsat, got {result:?}"
        );
    }

    /// `x*y = 6 ∧ 1 ≤ x,y ≤ 6`: a genuine bounded SAT (e.g. 2·3) ⇒ a replayed
    /// model. Confirms the path's `Sat` is real (replay-checked), not just unsat.
    #[test]
    fn bounded_product_with_factorization_is_sat() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let y = arena.declare("y", Sort::Int).unwrap();
        let (xv, yv) = (arena.var(x), arena.var(y));
        let prod = arena.int_mul(xv, yv).unwrap();
        let six = arena.int_const(6);
        let one = arena.int_const(1);
        let eq = arena.eq(prod, six).unwrap();
        let xlo = arena.int_ge(xv, one).unwrap();
        let xhi = arena.int_le(xv, six).unwrap();
        let ylo = arena.int_ge(yv, one).unwrap();
        let yhi = arena.int_le(yv, six).unwrap();
        let asserts = [eq, xlo, xhi, ylo, yhi];
        let result = check_auto(&mut arena, &asserts, &SolverConfig::default()).unwrap();
        let CheckResult::Sat(model) = result else {
            panic!("bounded x*y=6 must be sat, got {result:?}");
        };
        // The model must replay against EVERY original assertion exactly.
        let assignment = model.to_assignment();
        for &a in &asserts {
            assert_eq!(
                eval(&arena, a, &assignment).unwrap(),
                Value::Bool(true),
                "sat model must satisfy every original assertion"
            );
        }
    }

    /// SOUNDNESS GUARD: an UNBOUNDED nonlinear integer query (`x² = 2y² ∧ x,y ≥
    /// 1`, no upper bound on either variable) must NOT be falsely refuted. The
    /// bound-detection cannot prove a finite box (no upper bound), so the exact
    /// path DECLINES — the query stays `Unknown`, never a wrong `Unsat`.
    #[test]
    fn unbounded_nonlinear_is_not_falsely_refuted() {
        let mut arena = TermArena::new();
        let xs = arena.declare("x", Sort::Int).unwrap();
        let ys = arena.declare("y", Sort::Int).unwrap();
        let (xv, yv) = (arena.var(xs), arena.var(ys));
        let xsq = arena.int_mul(xv, xv).unwrap();
        let ysq = arena.int_mul(yv, yv).unwrap();
        let two = arena.int_const(2);
        let two_ysq = arena.int_mul(two, ysq).unwrap();
        let eq = arena.eq(xsq, two_ysq).unwrap();
        let one = arena.int_const(1);
        let xlo = arena.int_ge(xv, one).unwrap();
        let ylo = arena.int_ge(yv, one).unwrap();
        // Tight timeout so even if some other engine grinds, it returns Unknown,
        // not a wrong verdict; the point is NEVER `Unsat` from THIS path.
        let config = SolverConfig {
            timeout: Some(std::time::Duration::from_secs(5)),
            ..Default::default()
        };
        let result = check_auto(&mut arena, &[eq, xlo, ylo], &config).unwrap();
        assert!(
            !matches!(result, CheckResult::Unsat),
            "unbounded x²=2y² (x,y≥1) must NOT be falsely refuted, got {result:?}"
        );
    }

    /// The bounded EXACT blast must DECIDE the `no-square-mod` shape that pins the
    /// `nia_unsat` frontier: `x² = m·t + r ∧ 0 ≤ x < N·m ∧ t ≥ 0`, with `t`'s
    /// upper bound DERIVED from `x`'s via the equality. `r=2` is a non-residue
    /// mod 3, so the system is unsat.
    #[test]
    #[allow(clippy::many_single_char_names)]
    fn no_square_mod_with_derived_t_bound_is_unsat() {
        let (m, r, n) = (3i128, 2i128, 2i128);
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let t = arena.declare("t", Sort::Int).unwrap();
        let (xv, tv) = (arena.var(x), arena.var(t));
        // x*x = m*t + r
        let xsq = arena.int_mul(xv, xv).unwrap();
        let m_c = arena.int_const(m);
        let mt = arena.int_mul(m_c, tv).unwrap();
        let r_c = arena.int_const(r);
        let rhs = arena.int_add(mt, r_c).unwrap();
        let eq = arena.eq(xsq, rhs).unwrap();
        // 0 <= x < N*m
        let zero = arena.int_const(0);
        let upper = arena.int_const(n * m);
        let xlo = arena.int_ge(xv, zero).unwrap();
        let xhi = arena.int_lt(xv, upper).unwrap();
        // t >= 0
        let tlo = arena.int_ge(tv, zero).unwrap();
        let result =
            check_auto(&mut arena, &[eq, xlo, xhi, tlo], &SolverConfig::default()).unwrap();
        assert!(
            matches!(result, CheckResult::Unsat),
            "no-square-mod (derived t bound) must be unsat, got {result:?}"
        );
    }

    /// Verdict-invariance smoke: a bounded LINEAR query the LIA engines already
    /// decide unsat is unchanged (the new branch runs only in the nonlinear tail,
    /// after the LIA refuters short-circuit).
    #[test]
    fn linear_unsat_unchanged() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let xv = arena.var(x);
        let zero = arena.int_const(0);
        let one = arena.int_const(1);
        // x > 0 ∧ x < 1  ⇒ unsat (no integer strictly between 0 and 1).
        let gt = arena.int_gt(xv, zero).unwrap();
        let lt = arena.int_lt(xv, one).unwrap();
        let result = check_auto(&mut arena, &[gt, lt], &SolverConfig::default()).unwrap();
        assert!(
            matches!(result, CheckResult::Unsat),
            "bounded linear x>0 ∧ x<1 must be unsat, got {result:?}"
        );
    }

    #[test]
    fn disjunctive_branch_sat_model_replays_original_query() {
        let mut arena = TermArena::new();
        let p = arena.bool_var("disjunct_replay_p").unwrap();
        let q = arena.bool_var("disjunct_replay_q").unwrap();
        let disjunction = arena.or(p, q).unwrap();
        let assertions = [disjunction];
        let config = SolverConfig::default().with_timeout(Duration::from_secs(1));

        let Some(CheckResult::Sat(model)) =
            try_disjunct_refutation(&mut arena, &assertions, &config, fallback_deadline(&config))
                .unwrap()
        else {
            panic!("a satisfiable disjunctive branch should produce a replayed model");
        };
        assert!(crate::check_model(&arena, &assertions, &model).unwrap());
    }

    // -----------------------------------------------------------------------
    // Disjunctive finite-value-set bounds (case-split QF_NIA).
    // -----------------------------------------------------------------------

    /// Builds a left-associative `(or (= x c0) (= x c1) …)` over a single `Int`
    /// variable, mirroring the SMT-LIB n-ary `or` lowering.
    fn or_var_eq_consts(arena: &mut TermArena, xv: TermId, cs: &[i128]) -> TermId {
        let mut iter = cs.iter();
        let first = *iter.next().expect("nonempty value set");
        let fc = arena.int_const(first);
        let mut acc = arena.eq(xv, fc).unwrap();
        for &c in iter {
            let cc = arena.int_const(c);
            let eq = arena.eq(xv, cc).unwrap();
            acc = arena.or(acc, eq).unwrap();
        }
        acc
    }

    /// `(or (= x 5) (= x 7) (= x 9)) ∧ x*x = 50`: none of 25/49/81 equals 50, so
    /// the finite value set `{5,7,9}` is bounded to `[5,9]` and the exact blast
    /// must REFUTE it (the width ladder alone only says `Unknown` for `x*x=50`).
    #[test]
    fn disjunctive_value_set_square_no_root_is_unsat() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let xv = arena.var(x);
        let disj = or_var_eq_consts(&mut arena, xv, &[5, 7, 9]);
        let sq = arena.int_mul(xv, xv).unwrap();
        let fifty = arena.int_const(50);
        let eq = arena.eq(sq, fifty).unwrap();
        let result = check_auto(&mut arena, &[disj, eq], &SolverConfig::default()).unwrap();
        assert!(
            matches!(result, CheckResult::Unsat),
            "disjunctive value-set x∈{{5,7,9}} ∧ x*x=50 must be unsat, got {result:?}"
        );
    }

    /// `(or (= x 2) (= x 3)) ∧ x*x = 9`: `x=3` works, so this is a genuine bounded
    /// SAT — and the model must replay against EVERY original assertion exactly.
    #[test]
    fn disjunctive_value_set_with_solution_is_sat() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let xv = arena.var(x);
        let disj = or_var_eq_consts(&mut arena, xv, &[2, 3]);
        let sq = arena.int_mul(xv, xv).unwrap();
        let nine = arena.int_const(9);
        let eq = arena.eq(sq, nine).unwrap();
        let asserts = [disj, eq];
        let result = check_auto(&mut arena, &asserts, &SolverConfig::default()).unwrap();
        let CheckResult::Sat(model) = result else {
            panic!("disjunctive value-set x∈{{2,3}} ∧ x*x=9 must be sat, got {result:?}");
        };
        let assignment = model.to_assignment();
        for &a in &asserts {
            assert_eq!(
                eval(&arena, a, &assignment).unwrap(),
                Value::Bool(true),
                "sat model must satisfy every original assertion"
            );
        }
    }

    /// SOUNDNESS GUARD: a MIXED disjunction `(or (= x 1) (= y 2))` bounds NEITHER
    /// variable (the disjunction does not pin a single variable to a finite set).
    /// With `x*y` otherwise unbounded, the box cannot be proven, the exact path
    /// DECLINES, and the query must NOT be falsely refuted.
    #[test]
    fn mixed_disjunction_does_not_falsely_bound() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let y = arena.declare("y", Sort::Int).unwrap();
        let (xv, yv) = (arena.var(x), arena.var(y));
        let one = arena.int_const(1);
        let two = arena.int_const(2);
        let ex = arena.eq(xv, one).unwrap();
        let ey = arena.eq(yv, two).unwrap();
        let disj = arena.or(ex, ey).unwrap();
        // x*y = 7 — with x,y otherwise unbounded, no finite box exists.
        let prod = arena.int_mul(xv, yv).unwrap();
        let seven = arena.int_const(7);
        let eq = arena.eq(prod, seven).unwrap();
        let config = SolverConfig {
            timeout: Some(std::time::Duration::from_secs(5)),
            ..Default::default()
        };
        let result = check_auto(&mut arena, &[disj, eq], &config).unwrap();
        assert!(
            !matches!(result, CheckResult::Unsat),
            "mixed disjunction (= x 1)∨(= y 2) must NOT bound either var; got {result:?}"
        );
    }

    /// SOUNDNESS GUARD: a finite-value-set disjunction nested under `not` is NOT a
    /// top-level conjunct, so it bounds nothing. `(not (or (= x 5) (= x 7)))` says
    /// `x ∉ {5,7}` — emphatically NOT `x ∈ [5,7]`. With `x` otherwise unbounded
    /// the exact path declines; the query must not be falsely refuted.
    #[test]
    fn negated_disjunction_does_not_falsely_bound() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let xv = arena.var(x);
        let disj = or_var_eq_consts(&mut arena, xv, &[5, 7]);
        let neg = arena.not(disj).unwrap();
        // x*x = 49 has the witness x = -7 (which `x ∉ {5,7}` admits), so the query is
        // genuinely SAT — the point is NEVER a wrong unsat from treating the negated
        // set as a `[5,7]` bound (that bug would force x ∈ {5,6,7}, excluding −7 ⇒ a
        // FALSE unsat). (The old value 50 is genuinely unsat over Int — no integer
        // root — and is now correctly decided so by the conjunct-split refutation, so
        // it no longer isolates the false-bound bug; 49 does.)
        let sq = arena.int_mul(xv, xv).unwrap();
        let target = arena.int_const(49);
        let eq = arena.eq(sq, target).unwrap();
        let config = SolverConfig {
            timeout: Some(std::time::Duration::from_secs(5)),
            ..Default::default()
        };
        let result = check_auto(&mut arena, &[neg, eq], &config).unwrap();
        assert!(
            !matches!(result, CheckResult::Unsat),
            "negated value-set must NOT bound x to [5,7]; got {result:?}"
        );
    }

    /// A finite value set composes with `derive_var_bound`: `(or (= x 2) (= x 4))`
    /// bounds `x` to `[2,4]`, and `x + t = 10` then DERIVES `t ∈ [6,8]`, so the
    /// whole system is bounded. `x*x = t` has no solution (4≠6/7/8, 16≠.., and the
    /// only consistent pairs are (2,8),(4,6) with 4≠8, 16≠6) ⇒ unsat, now decided.
    #[test]
    fn disjunctive_value_set_composes_with_derived_bound() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let t = arena.declare("t", Sort::Int).unwrap();
        let (xv, tv) = (arena.var(x), arena.var(t));
        let disj = or_var_eq_consts(&mut arena, xv, &[2, 4]);
        // x + t = 10  ⇒  t = 10 - x ∈ [6, 8].
        let sum = arena.int_add(xv, tv).unwrap();
        let ten = arena.int_const(10);
        let lin = arena.eq(sum, ten).unwrap();
        // x*x = t : (x,t) constrained to {(2,8),(4,6)}; 2*2=4≠8, 4*4=16≠6 ⇒ unsat.
        let sq = arena.int_mul(xv, xv).unwrap();
        let eqt = arena.eq(sq, tv).unwrap();
        let result = check_auto(&mut arena, &[disj, lin, eqt], &SolverConfig::default()).unwrap();
        assert!(
            matches!(result, CheckResult::Unsat),
            "value-set x∈{{2,4}} + derived t bound, x*x=t must be unsat, got {result:?}"
        );
    }

    // ---- slice 5: `iand` bounded blast — bv2nat interval + linear bound prop ----

    #[test]
    fn interval_of_bv2nat_is_structural_zero_to_two_pow_w() {
        // `bv2nat(bvand(int2bv 4 x, int2bv 4 y))` — the `iand 4` bridge — has the
        // structural interval `[0, 15]`, independent of x,y's (here unbounded) values.
        let mut arena = TermArena::new();
        let x = arena.int_var("x").unwrap();
        let y = arena.int_var("y").unwrap();
        let xb = arena.int2bv(4, x).unwrap();
        let yb = arena.int2bv(4, y).unwrap();
        let anded = arena.bv_and(xb, yb).unwrap();
        let n = arena.bv2nat(anded).unwrap();
        let bounds = BTreeMap::new(); // x,y intentionally UNbounded
        let iv = interval_of_memo(&arena, n, &bounds, 0, &mut IntervalMemo::default())
            .expect("bv2nat interval");
        assert_eq!((iv.lo, iv.hi), (0, 15));
    }

    #[test]
    fn propagate_linear_bounds_derives_upper_from_sum_constraint() {
        // `x + y ≤ 32 ∧ y ≥ 0`  ⇒  `x ≤ 32` (needs only y's LOWER bound).
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let y = arena.declare("y", Sort::Int).unwrap();
        let (xv, yv) = (arena.var(x), arena.var(y));
        let sum = arena.int_add(xv, yv).unwrap();
        let c32 = arena.int_const(32);
        let le = arena.int_le(sum, c32).unwrap();
        let conjuncts = vec![le];
        let mut lo = HashMap::new();
        let mut hi = HashMap::new();
        lo.insert(x, 0);
        lo.insert(y, 0); // x ≥ 0, y ≥ 0
        assert!(propagate_linear_bounds(
            &arena, &conjuncts, &mut lo, &mut hi, None
        ));
        assert_eq!(hi.get(&x).copied(), Some(32), "x ≤ 32 from x+y≤32, y≥0");
        assert_eq!(hi.get(&y).copied(), Some(32), "y ≤ 32 symmetric");
    }

    /// Builds `v0 = x + 1`, `v_{k+1} = v_k + v_k` to `depth`, the shape a
    /// `let`-shared SMT-LIB chain interns to: `depth + 2` distinct arena nodes,
    /// `2^(depth+1)` root-to-leaf paths.
    fn shared_doubling_chain(arena: &mut TermArena, depth: u32) -> (SymbolId, TermId) {
        let x = arena.declare("x", Sort::Int).unwrap();
        let one = arena.int_const(1);
        let xv = arena.var(x);
        let mut cur = arena.int_add(xv, one).unwrap();
        for _ in 0..depth {
            cur = arena.int_add(cur, cur).unwrap();
        }
        (x, cur)
    }

    /// The memo's falsifiable form: a COUNT, not a wall time.
    ///
    /// `lin_form` recurses into BOTH children of `IntAdd`, so on this DAG the
    /// unmemoised walk makes 16,777,215 calls while the arena holds 25 nodes. A
    /// timing assertion would be a coin flip on a loaded box; the expansion
    /// counter is not.
    ///
    /// Depth 22 and not 40 ON PURPOSE. The end-to-end guard below wants a depth
    /// the unmemoised walk CANNOT finish; this one wants the opposite — a depth
    /// where it finishes quickly and is then caught on the COUNT. Mutation-
    /// verified: deleting the `memo.map.get` early return in [`lin_form_memo`]
    /// fails this test in 7.5 s with `expanded 16777215 nodes for a 25-node
    /// DAG`. At depth 40 the same mutation runs for hours instead — that was
    /// measured too, on the first attempt at this test. A guard that can only
    /// fire after an hour is a timeout, not a guard.
    #[test]
    fn lin_form_expands_a_shared_dag_once_per_node() {
        const DEPTH: u32 = 22;
        let mut arena = TermArena::new();
        let (x, root) = shared_doubling_chain(&mut arena, DEPTH);
        let mut memo = LinFormMemo::default();
        let form = lin_form_memo(&arena, root, 0, &mut memo).expect("affine");
        // Denotation: v22 = 2^22·(x + 1).
        assert_eq!(form.coeffs.get(&x).copied(), Some(1i128 << DEPTH));
        assert_eq!(form.constant, 1i128 << DEPTH);
        // 23 distinct arithmetic nodes (`x+1` then 22 doublings) plus the two
        // leaves `x` and `1`. Anything in the millions means the memo is gone.
        assert!(
            memo.expansions <= 64,
            "expanded {} nodes for a 25-node DAG; the memo is not being hit",
            memo.expansions
        );
    }

    /// The same shared chain through the SMT-LIB front door, asserting the
    /// VERDICT — the end-to-end guard for the whole ADR-1940 family.
    ///
    /// It cannot finish on the unmemoised tree, by construction: the cost
    /// doubles per level, and the shipped `smtcomp_cli` measured 10.41 s at
    /// depth 26 and `unknown` at 27 against a 10 s budget, so depth 40 is
    /// roughly 2^14 x that. With the memos it is 0.01 s in release — faster
    /// than z3 (0.04 s) and cvc5 (0.03 s) on the same file.
    ///
    /// Five separate walkers had to be memoised before this passed:
    /// `lin_form`, `interval_of`, `affine_in` and `accumulate_max_abs` in this
    /// module, `lra::Collector::linearize` + `lra::IntCollector::linearize`,
    /// and `dl_online::ScanState::linear`. Fixing only the first four moved the
    /// cliff by ONE level, which is what a per-level doubling does when four of
    /// five instances are removed.
    #[test]
    fn shared_let_chain_of_depth_40_is_decided() {
        const DEPTH: usize = 40;
        let mut script = String::from("(set-logic QF_LIA)\n(declare-const x Int)\n(assert ");
        script.push_str("(let ((v0 (+ x 1))) ");
        for i in 0..DEPTH {
            let _ = write!(script, "(let ((v{} (+ v{} v{}))) ", i + 1, i, i);
        }
        let _ = write!(script, "(<= v{DEPTH} 100)");
        for _ in 0..=DEPTH {
            script.push(')');
        }
        script.push_str(")\n(check-sat)\n");
        let config = SolverConfig::new().with_timeout(Duration::from_secs(60));
        let outcome = crate::solve_smtlib(&script, &config).expect("front door");
        assert!(
            matches!(outcome.result, CheckResult::Sat(_)),
            "depth-{DEPTH} shared chain must decide sat, got {:?}",
            outcome.result
        );
    }

    #[test]
    fn propagate_linear_bounds_negative_coeff_sign_is_correct() {
        // `2y − x ≤ 4 ∧ 0 ≤ y ≤ 10`. Isolate x (coeff −1 < 0 ⇒ LOWER bound on x):
        //   −x ≤ 4 − 2y  ⇒  x ≥ 2y − 4  ⇒  x ≥ 2·y_lo − 4 = −4.
        // And isolate y (coeff +2): 2y ≤ 4 + x, needs x's lower bound (absent) ⇒ no
        // y tightening here; we only assert the x lower bound sign is right.
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let y = arena.declare("y", Sort::Int).unwrap();
        let (xv, yv) = (arena.var(x), arena.var(y));
        let two = arena.int_const(2);
        let two_y = arena.int_mul(two, yv).unwrap();
        let lhs = arena.int_sub(two_y, xv).unwrap(); // 2y - x
        let four = arena.int_const(4);
        let le = arena.int_le(lhs, four).unwrap();
        let mut lo = HashMap::new();
        let mut hi = HashMap::new();
        lo.insert(y, 0);
        hi.insert(y, 10);
        assert!(propagate_linear_bounds(
            &arena,
            &[le],
            &mut lo,
            &mut hi,
            None
        ));
        assert_eq!(
            lo.get(&x).copied(),
            Some(-4),
            "x ≥ 2·y_lo − 4 = −4 (negative-coeff isolation gives a LOWER bound)"
        );
    }

    #[test]
    fn expired_integer_box_bound_proof_declines() {
        let mut arena = TermArena::new();
        let x = arena.int_var("bound_x").unwrap();
        let zero = arena.int_const(0);
        let one = arena.int_const(1);
        let lower = arena.int_le(one, x).unwrap();
        let upper = arena.int_le(x, zero).unwrap();
        let assertions = [lower, upper];
        assert!(matches!(prove_int_box(&arena, &assertions), IntBoxProof::TriviallyUnsat));
        assert!(matches!(
            prove_int_box_within(&arena, &assertions, Some(Instant::now())),
            IntBoxProof::Decline
        ));
    }

    #[test]
    fn prove_int_box_covers_iand_sum_bounded_query() {
        // The `granularities` skeleton: x,y ≥ 0, x+y ≤ 4, and an iand term. The box
        // proof must now succeed (bv2nat interval + derived upper bounds) where it
        // formerly declined.
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::Int).unwrap();
        let y = arena.declare("y", Sort::Int).unwrap();
        let (xv, yv) = (arena.var(x), arena.var(y));
        let zero = arena.int_const(0);
        let gx = arena.int_ge(xv, zero).unwrap();
        let gy = arena.int_ge(yv, zero).unwrap();
        let sum = arena.int_add(xv, yv).unwrap();
        let four = arena.int_const(4);
        let sle = arena.int_le(sum, four).unwrap();
        let xb = arena.int2bv(4, xv).unwrap();
        let yb = arena.int2bv(4, yv).unwrap();
        let anded = arena.bv_and(xb, yb).unwrap();
        let iand = arena.bv2nat(anded).unwrap();
        let one = arena.int_const(1);
        let ge_iand = arena.int_ge(iand, one).unwrap(); // iand(x,y) ≥ 1
        match prove_int_box(&arena, &[gx, gy, sle, ge_iand]) {
            IntBoxProof::Box(b) => {
                assert_eq!(b.bounds.get(&x).map(|iv| (iv.lo, iv.hi)), Some((0, 4)));
                assert_eq!(b.bounds.get(&y).map(|iv| (iv.lo, iv.hi)), Some((0, 4)));
            }
            IntBoxProof::TriviallyUnsat => {
                panic!("expected a proven finite box, got TriviallyUnsat")
            }
            IntBoxProof::Decline => panic!("expected a proven finite box, got Decline"),
        }
    }

    /// Builds the measured UF residual shape: a nested assertion whose NNF +
    /// skolemization yields a 6-variable prenex chain over an uninterpreted
    /// sort with enough ground leaves that the one-shot cartesian retry
    /// overflows `CHAIN_INSTANCE_CAP` and leaves a residual quantifier. When
    /// `contradict` is set, the ground facts refute the chain's instance at
    /// `x := c1` (unsat); otherwise the query is satisfiable.
    fn cap_overflow_chain_query(contradict: bool) -> (TermArena, Vec<TermId>) {
        let mut arena = TermArena::new();
        let sort = Sort::Uninterpreted(arena.declare_uninterpreted_sort("QChainS"));
        let consts: Vec<TermId> = (1..=6)
            .map(|i| {
                let sym = arena.declare(&format!("qchain_c{i}"), sort).unwrap();
                arena.var(sym)
            })
            .collect();
        let d_const = {
            let sym = arena.declare("qchain_d", sort).unwrap();
            arena.var(sym)
        };
        let func_f = arena.declare_fun("qchain_f", &[sort], sort).unwrap();
        let func_p = arena.declare_fun("qchain_p", &[sort], Sort::Bool).unwrap();
        let func_g = arena
            .declare_fun("qchain_g", &[sort, sort, sort, sort, sort], sort)
            .unwrap();

        // Ground facts: p(f(c1)) is false (or true), and g(c2..c6) = d.
        let f_c1 = arena.apply(func_f, &[consts[0]]).unwrap();
        let p_f_c1 = arena.apply(func_p, &[f_c1]).unwrap();
        let fact = if contradict {
            arena.not(p_f_c1).unwrap()
        } else {
            p_f_c1
        };
        let g_ground = arena
            .apply(
                func_g,
                &[consts[1], consts[2], consts[3], consts[4], consts[5]],
            )
            .unwrap();
        let g_eq_d = arena.eq(g_ground, d_const).unwrap();

        // not (exists x. not (forall y1..y5. g(y1..y5) = d => p(f(x)))):
        // NNF-skolemizes to the prenex chain forall x, y1..y5 over 7 ground
        // leaves of the sort (7^6 cartesian instances >> the 4096 chain cap).
        let x_sym = arena.declare("qchain_x", sort).unwrap();
        let ys: Vec<_> = (1..=5)
            .map(|i| arena.declare(&format!("qchain_y{i}"), sort).unwrap())
            .collect();
        let y_vars: Vec<TermId> = ys.iter().map(|&y| arena.var(y)).collect();
        let g_y = arena.apply(func_g, &y_vars).unwrap();
        let g_y_eq_d = arena.eq(g_y, d_const).unwrap();
        let xv = arena.var(x_sym);
        let f_x = arena.apply(func_f, &[xv]).unwrap();
        let p_f_x = arena.apply(func_p, &[f_x]).unwrap();
        let body = arena.implies(g_y_eq_d, p_f_x).unwrap();
        let mut chain = body;
        for &y in ys.iter().rev() {
            chain = arena.forall(y, chain).unwrap();
        }
        let not_chain = arena.not(chain).unwrap();
        let exists = arena.exists(x_sym, not_chain).unwrap();
        let nested = arena.not(exists).unwrap();

        (arena, vec![fact, g_eq_d, nested])
    }

    #[test]
    fn cap_overflowing_skolemized_chain_is_refuted_via_the_egraph_loop() {
        // Before the loop retry, this exact shape (the whole measured UF
        // residual bucket) declined as "query has quantifiers instantiation
        // does not reach": the skolemized retry's only blocker is the chain
        // cap, and one overflowing chain declined the whole query.
        let (mut arena, assertions) = cap_overflow_chain_query(true);
        let config = SolverConfig::new().with_timeout(Duration::from_secs(10));
        assert_eq!(
            prove_unsat_by_ematching(&mut arena, &assertions, &config).unwrap(),
            CheckResult::Unsat
        );
    }

    #[test]
    fn cap_overflowing_skolemized_chain_never_reports_sat() {
        // The satisfiable variant must stay `unknown`: the retry ran on the
        // SKOLEMIZED query, so neither the loop nor the decider may hand back
        // a `sat` that could not replay against the original assertions.
        let (mut arena, assertions) = cap_overflow_chain_query(false);
        let config = SolverConfig::new().with_timeout(Duration::from_secs(10));
        assert!(matches!(
            prove_unsat_by_ematching(&mut arena, &assertions, &config).unwrap(),
            CheckResult::Unknown(_)
        ));
    }

    // ----- wide integer literals (ADR-1702 slice 2) ---------------------

    /// `2^256`, the EVM `uint256` magnitude the Certora `QF_UFLIA` family carries.
    /// Built by repeated exact doubling rather than from a decimal constant, so
    /// the fixture cannot be a typo that happens to parse.
    fn wide_pow2(n: u32) -> axeyum_ir::WideInt {
        let mut value = axeyum_ir::WideInt::from_i128(1);
        let two = axeyum_ir::WideInt::from_i128(2);
        for _ in 0..n {
            value = value.mul(&two);
        }
        assert!(!value.fits_i128(), "the fixture must be outside i128");
        value
    }

    #[test]
    fn feature_scan_classifies_actual_terms_and_shared_nested_sorts() {
        use ArraySortKey as Key;
        use Construct as Class;
        fn check(arena: &TermArena, root: TermId, expected: &[Construct]) {
            let features = Features::scan_within(arena, &[root], None).unwrap();
            let classes = expected
                .iter()
                .fold(ConstructSet::EMPTY, |set, &class| set.with(class));
            assert_eq!(features.constructs(), classes, "{:?}", arena.node(root));
        }
        let mut arena = TermArena::new();
        let boolean = arena.bool_const(true);
        check(&arena, boolean, &[]);
        let wide = arena.int_const_big(wide_pow2(256));
        check(&arena, wide, &[Class::Int, Class::WideInt]);
        let datatype = arena.declare_datatype("Color");
        let red = arena.add_constructor(datatype, "Red", &[]);
        let value = arena.construct(red, &[]).unwrap();
        check(&arena, value, &[Class::Datatype]);
        let carrier = Sort::Uninterpreted(arena.declare_uninterpreted_sort("U"));
        let elem = arena.declare("elem", carrier).unwrap();
        let arg = arena.var(elem);
        let predicate = arena.declare_fun("p", &[carrier], Sort::Bool).unwrap();
        let atom = arena.apply(predicate, &[arg]).unwrap();
        check(&arena, atom, &[Class::Function, Class::UninterpretedSort]);
        for (i, sort) in [
            Sort::BitVec(2),
            Sort::RoundingMode,
            Sort::Float { exp: 8, sig: 24 },
        ]
        .into_iter()
        .enumerate()
        {
            let symbol = arena.declare(&format!("scalar{i}"), sort).unwrap();
            let term = arena.var(symbol);
            check(&arena, term, &[Class::BvOrFloat]);
        }
        let arrays = [
            (
                Key::BitVec(2),
                Key::BitVec(4),
                vec![Class::Array, Class::BvOrFloat],
            ),
            (Key::Bool, Key::Bool, vec![Class::Array, Class::NonBvArray]),
            (
                Key::Int,
                Key::Real,
                vec![
                    Class::Array,
                    Class::NonBvArray,
                    Class::NonBoolBvArray,
                    Class::Int,
                    Class::Real,
                ],
            ),
        ];
        for (i, (index, element, classes)) in arrays.into_iter().enumerate() {
            let symbol = arena
                .declare(&format!("a{i}"), Sort::Array { index, element })
                .unwrap();
            let term = arena.var(symbol);
            check(&arena, term, &classes);
        }
        // 65 distinct array sorts but 2^64 paths to the real leaf.
        let mut key = Key::Array(arena.intern_array_sort(Key::Bool, Key::Real));
        for _ in 0..64 {
            key = Key::Array(arena.intern_array_sort(key, key));
        }
        let nested = arena.declare("nested", arena.array_key_sort(key)).unwrap();
        let term = arena.var(nested);
        check(
            &arena,
            term,
            &[
                Class::Array,
                Class::NonBvArray,
                Class::NonBoolBvArray,
                Class::NestedArray,
                Class::Real,
            ],
        );
        assert!(Features::scan_within(&arena, &[term], Some(Instant::now())).is_none());
    }

    /// The admission check fires on a wide literal and NOT on anything else.
    /// The negative half is the load-bearing one: a guard that declines every
    /// query would also "pass" the positive half.
    #[test]
    fn wide_int_admission_fires_only_on_a_wide_integer_constant() {
        let mut arena = TermArena::new();
        let x = arena.int_var("x").unwrap();
        let narrow = arena.int_const(i128::MAX);
        let narrow_atom = arena.int_gt(x, narrow).unwrap();
        let features = Features::scan_within(&arena, &[narrow_atom], None).unwrap();
        assert!(!features.has_wide_int);
        assert!(wide_int_admission(&features).is_none());

        let wide = arena.int_const_big(wide_pow2(256));
        let wide_atom = arena.int_gt(x, wide).unwrap();
        let features = Features::scan_within(&arena, &[wide_atom], None).unwrap();
        assert!(features.has_wide_int);
        let reason = wide_int_admission(&features).expect("a wide literal is not admitted");
        assert_eq!(reason.kind, UnknownKind::Incomplete);
        assert!(
            reason.detail.contains("i128"),
            "the decline must name the reason: {}",
            reason.detail
        );
    }

    /// End to end through the front door: a query carrying a `2^256` bound is
    /// ATTEMPTED and returns a first-class `unknown` — never a panic, and never
    /// a verdict. Before ADR-1702 slice 2 it never got past the parser.
    #[test]
    fn a_query_with_a_wide_literal_declines_rather_than_panicking() {
        let mut arena = TermArena::new();
        let x = arena.int_var("x").unwrap();
        let wide = arena.int_const_big(wide_pow2(256));
        let assertion = arena.int_gt(x, wide).unwrap();
        let result = check_auto(&mut arena, &[assertion], &SolverConfig::new()).unwrap();
        match result {
            CheckResult::Unknown(reason) => assert!(reason.detail.contains("i128")),
            other => panic!("a wide literal must decline, got {other:?}"),
        }
    }

    /// Soundness-negative: the guard must not cost us a query we could decide.
    /// The same shapes without a wide literal still get real verdicts, so the
    /// decline above is about the literal and not about the query shape.
    #[test]
    fn the_admission_check_does_not_touch_narrow_queries() {
        let mut arena = TermArena::new();
        let x = arena.int_var("x").unwrap();
        let five = arena.int_const(5);
        let three = arena.int_const(3);
        let lower = arena.int_gt(x, five).unwrap();
        let upper = arena.int_lt(x, three).unwrap();
        assert!(matches!(
            check_auto(&mut arena, &[lower, upper], &SolverConfig::new()).unwrap(),
            CheckResult::Unsat
        ));
        let satisfiable = arena.int_gt(x, three).unwrap();
        assert!(matches!(
            check_auto(&mut arena, &[satisfiable], &SolverConfig::new()).unwrap(),
            CheckResult::Sat(_)
        ));
    }

    // ---------------------------------------------------------------------
    // The over-bound UF+arithmetic decision point (`UfArithOverboundPolicy`).
    // ---------------------------------------------------------------------

    /// Padding applications in the over-bound fixture below.
    ///
    /// It must exceed [`MAX_PRE_LIA_UF_PROBE_ASSERTIONS`] (`256`), or the
    /// pre-LIA probe (`dispatch_arith_uf_overbound_probe_before_lia`) decides
    /// the query on its own clone and `dispatch_uf_fast_paths` is never
    /// reached — which is exactly how the first version of these tests failed,
    /// reporting `engaged == 0` on a query that is unambiguously over the eager
    /// bound. The fixture emits `n + 2` assertions, so `260` clears it.
    const PADDING_APPS: usize = 260;

    /// An UNSAT `QF_UFLIA` query with `n` padding applications of one `Int -> Int`
    /// function, so it carries `C(n+2, 2)` Ackermann congruence pairs: over the
    /// eager bound of 64 for `n >= 8`, and far under the secondary (pathological)
    /// bound of two million. The refutation itself is pure congruence:
    /// `a = b` with `f(a) != f(b)`.
    fn overbound_uflia_unsat(arena: &mut TermArena, n: usize) -> Vec<TermId> {
        let f = arena.declare_fun("f", &[Sort::Int], Sort::Int).unwrap();
        let mut assertions = Vec::new();
        for i in 0..n {
            let v = arena.int_var(&format!("pad{i}")).unwrap();
            let app = arena.apply(f, &[v]).unwrap();
            let value = arena.int_const(i128::try_from(i).unwrap());
            assertions.push(arena.eq(app, value).unwrap());
        }
        let a = arena.int_var("a").unwrap();
        let b = arena.int_var("b").unwrap();
        let fa = arena.apply(f, &[a]).unwrap();
        let fb = arena.apply(f, &[b]).unwrap();
        let eq = arena.eq(fa, fb).unwrap();
        assertions.push(arena.not(eq).unwrap());
        assertions.push(arena.eq(a, b).unwrap());
        assertions
    }

    #[test]
    fn overbound_policy_defaults_to_the_probe_arm() {
        // No guard, no environment variable set in this test: the shipped default
        // must be the arm that lets the ladder run. A future edit that flips the
        // default back to `CegarTerminal` makes every route below the CEGAR
        // unreachable again, silently — this test is what says so.
        assert_eq!(
            uf_arith_overbound_policy(),
            UfArithOverboundPolicy::CegarProbe
        );
    }

    #[test]
    fn overbound_policy_guard_overrides_and_restores() {
        let outer = uf_arith_overbound_policy();
        {
            let _g = UfArithOverboundPolicyGuard::set(UfArithOverboundPolicy::CegarTerminal);
            assert_eq!(
                uf_arith_overbound_policy(),
                UfArithOverboundPolicy::CegarTerminal
            );
            {
                let _inner = UfArithOverboundPolicyGuard::set(UfArithOverboundPolicy::SkipCegar);
                assert_eq!(
                    uf_arith_overbound_policy(),
                    UfArithOverboundPolicy::SkipCegar
                );
            }
            assert_eq!(
                uf_arith_overbound_policy(),
                UfArithOverboundPolicy::CegarTerminal
            );
        }
        assert_eq!(uf_arith_overbound_policy(), outer);
    }

    /// `AXEYUM_QUANT_EGRAPH_RESERVE`'s parse, including the direction that
    /// matters: anything unrecognised is the SHIPPED default, never a reserve
    /// nobody asked for.
    #[test]
    fn quant_egraph_reserve_parses_to_the_shipped_default_unless_told_otherwise() {
        for absent in [
            None,
            Some(""),
            Some("off"),
            Some("0"),
            Some("nonsense"),
            Some("-2"),
        ] {
            assert_eq!(
                parse_quant_egraph_reserve(absent),
                QuantEgraphReservePolicy::WholeBudget,
                "{absent:?} must resolve to the shipped default"
            );
        }
        assert_eq!(
            parse_quant_egraph_reserve(Some("on")),
            QuantEgraphReservePolicy::LadderReserve {
                share: QUANT_EGRAPH_LADDER_RESERVE_SHARE
            },
            "`on` selects the named share, as `AXEYUM_ABV_ONLINE_RESERVE` does"
        );
        assert_eq!(
            parse_quant_egraph_reserve(Some("4")),
            QuantEgraphReservePolicy::LadderReserve { share: 4 }
        );
        assert_eq!(
            parse_quant_egraph_reserve(Some("1")),
            QuantEgraphReservePolicy::LadderReserve { share: 1 }
        );
    }

    /// The budget `q:egraph` is handed, per arm.
    ///
    /// The first assertion is the load-bearing one: under the shipped default
    /// the rung's budget is the caller's remaining budget UNCHANGED, so the
    /// lever's "off" position is the code that existed before it. A mutant that
    /// drops that arm — making the reserve unconditional — is killed here and
    /// only here among the unit tests.
    #[test]
    fn quant_egraph_budget_is_unchanged_by_default_and_reserved_under_a_policy() {
        let config = SolverConfig {
            timeout: Some(Duration::from_secs(24)),
            ..SolverConfig::default()
        };

        {
            let _guard = QuantEgraphReservePolicyGuard::set(QuantEgraphReservePolicy::WholeBudget);
            assert_eq!(
                quant_egraph_budget(&config).timeout,
                Some(Duration::from_secs(24)),
                "the shipped default must hand the rung the whole remaining budget"
            );
        }
        {
            let _guard =
                QuantEgraphReservePolicyGuard::set(QuantEgraphReservePolicy::LadderReserve {
                    share: 4,
                });
            assert_eq!(
                quant_egraph_budget(&config).timeout,
                Some(Duration::from_secs(18)),
                "a quarter is held back for the rungs below"
            );
        }
        {
            // The CEILING arm the census sizing runs: the rung gets
            // `MIN_LADDER_SLICE` and the ladder below gets the rest. This is
            // what makes the sizing ONE-WAY — no real reserve can give the
            // lower rungs more clock than this.
            let _guard =
                QuantEgraphReservePolicyGuard::set(QuantEgraphReservePolicy::LadderReserve {
                    share: 1,
                });
            assert_eq!(
                quant_egraph_budget(&config).timeout,
                Some(MIN_LADDER_SLICE),
                "share = 1 must leave the rung the floor, not the whole budget"
            );
        }
    }

    /// An unbounded caller budget stays unbounded under every arm: there is no
    /// clock to share, so there is no starvation to prevent, and inventing a
    /// timeout here would bound a search the caller deliberately did not.
    #[test]
    fn quant_egraph_budget_leaves_an_unbounded_config_unbounded() {
        let config = SolverConfig {
            timeout: None,
            ..SolverConfig::default()
        };
        for policy in [
            QuantEgraphReservePolicy::WholeBudget,
            QuantEgraphReservePolicy::LadderReserve { share: 4 },
            QuantEgraphReservePolicy::LadderReserve { share: 1 },
        ] {
            let _guard = QuantEgraphReservePolicyGuard::set(policy);
            assert_eq!(
                quant_egraph_budget(&config).timeout,
                None,
                "{policy:?} must not invent a timeout"
            );
        }
    }

    /// `AXEYUM_QINST_EGRAPH_RETRY_SHARE`'s parse table, including the direction
    /// that matters: an unparseable or absent value must resolve to the SHIPPED
    /// share, never to an arm nobody chose.
    #[test]
    fn qinst_egraph_retry_share_parses_to_the_shipped_default_on_anything_unrecognised() {
        for value in [
            None,
            Some(""),
            Some("off"),
            Some("0"),
            Some("yes"),
            Some("-1"),
            Some("1.5"),
        ] {
            assert_eq!(
                parse_qinst_egraph_retry_share(value),
                QINST_EGRAPH_RETRY_SHARE,
                "{value:?} must degrade to the shipped share, not select an arm"
            );
        }
        // The measured arm, reachable by both spellings.
        assert_eq!(parse_qinst_egraph_retry_share(Some("1")), 1);
        assert_eq!(parse_qinst_egraph_retry_share(Some("whole")), 1);
        // An intermediate share is a real value, not a typo, and must survive.
        assert_eq!(parse_qinst_egraph_retry_share(Some("3")), 3);
    }

    /// The lever's OFF position must be byte-identical to the pre-lever
    /// constant. A lever whose "off" is not the old code turns every recorded
    /// baseline into a measurement of something else.
    ///
    /// This test cannot see whether the DISPATCH SITE consults the lever at
    /// all — reverting `skolemized_egraph_retry` to the bare constant leaves it
    /// green. `the_retry_rung_applies_the_arms_budget` in
    /// `tests/qinst_egraph_retry_share_row.rs` is the one that dies there.
    #[test]
    fn qinst_egraph_retry_slice_is_the_shipped_half_by_default_and_the_whole_clock_at_one() {
        let budget = Duration::from_secs(24);
        {
            // No guard: the process share, which is what a run with no
            // `AXEYUM_QINST_EGRAPH_RETRY_SHARE` in its environment gets.
            assert_eq!(
                std::env::var("AXEYUM_QINST_EGRAPH_RETRY_SHARE").ok(),
                None,
                "this test must run with the lever UNSET; a test that passes only under \
                 an ambient env var is a gate on one shell"
            );
            assert_eq!(
                qinst_egraph_retry_slice().slice_of(budget),
                QINST_EGRAPH_RETRY_SLICE.slice_of(budget),
                "the default arm must be the pre-lever constant"
            );
            assert_eq!(
                qinst_egraph_retry_slice().slice_of(budget),
                Duration::from_secs(12),
                "the shipped share is a HALF of what is left"
            );
        }
        {
            // The CEILING arm: the retry takes the whole remaining root clock.
            // This is what makes the sizing one-way -- no budget policy on this
            // rung can grant the loop more than the deadline it sits inside.
            let _guard = QinstEgraphRetryShareGuard::set(1);
            assert_eq!(
                qinst_egraph_retry_slice().slice_of(budget),
                budget,
                "share = 1 must hand the retry the WHOLE remaining budget"
            );
        }
        {
            let _guard = QinstEgraphRetryShareGuard::set(4);
            assert_eq!(
                qinst_egraph_retry_slice().slice_of(budget),
                Duration::from_secs(6),
                "an intermediate share is a quarter, not a special case"
            );
        }
        // The guard restores on drop, so the default is live again here. A
        // guard that leaked would make every later test in this binary run
        // under an arm nobody selected.
        assert_eq!(
            qinst_egraph_retry_slice().slice_of(budget),
            Duration::from_secs(12),
            "the guard must restore the process share on drop"
        );
    }

    /// `AXEYUM_QUANT_VALID_UNIVERSAL_RESERVE`'s parse, including the direction
    /// that matters: anything unrecognised is the SHIPPED default — which since
    /// ADR-1975 is the RESERVE, not `WholeBudget`. Turning the historical arm
    /// off requires spelling it, which is what makes an A/B against the
    /// pre-ADR-1975 code a deliberate act rather than a typo.
    #[test]
    fn quant_valid_universal_reserve_parses_to_the_shipped_default_unless_told_otherwise() {
        let shipped = QuantValidUniversalReservePolicy::LadderReserve {
            share: QUANT_VALID_UNIVERSAL_LADDER_RESERVE_SHARE,
        };
        for unrecognised in [None, Some(""), Some("on"), Some("nonsense"), Some("-2")] {
            assert_eq!(
                parse_quant_valid_universal_reserve(unrecognised),
                shipped,
                "{unrecognised:?} must resolve to the SHIPPED default, which is the reserve"
            );
        }
        // The historical arm is reachable, and ONLY by spelling it. This is the
        // arm the ADR's A/B calls `base`.
        for off in [Some("off"), Some("0")] {
            assert_eq!(
                parse_quant_valid_universal_reserve(off),
                QuantValidUniversalReservePolicy::WholeBudget,
                "{off:?} must select the pre-ADR-1975 whole-budget arm"
            );
        }
        assert_eq!(
            parse_quant_valid_universal_reserve(Some("4")),
            QuantValidUniversalReservePolicy::LadderReserve { share: 4 }
        );
        assert_eq!(
            parse_quant_valid_universal_reserve(Some("1")),
            QuantValidUniversalReservePolicy::LadderReserve { share: 1 }
        );
    }

    /// The budget valid-universal elimination is handed, per arm.
    ///
    /// The `share = 4` assertion is the load-bearing one: it is the SHIPPED
    /// policy, and the 19 files ADR-1975 measures rest on the pass receiving
    /// 18 s of a 24 s budget rather than all of it. The `WholeBudget` assertion
    /// beside it pins the historical arm, which is what that A/B's `base` runs;
    /// a mutant that collapses the two is killed here.
    #[test]
    fn quant_valid_universal_budget_is_unchanged_by_default_and_reserved_under_a_policy() {
        let config = SolverConfig {
            timeout: Some(Duration::from_secs(24)),
            ..SolverConfig::default()
        };

        {
            let _guard = QuantValidUniversalReservePolicyGuard::set(
                QuantValidUniversalReservePolicy::WholeBudget,
            );
            assert_eq!(
                quant_valid_universal_budget(&config).timeout,
                Some(Duration::from_secs(24)),
                "the `off` arm must hand the pass the whole remaining budget -- it is the \
                 pre-ADR-1975 code and the baseline every number in that ADR is measured \
                 against"
            );
        }
        {
            let _guard = QuantValidUniversalReservePolicyGuard::set(
                QuantValidUniversalReservePolicy::LadderReserve {
                    share: QUANT_VALID_UNIVERSAL_LADDER_RESERVE_SHARE,
                },
            );
            assert_eq!(
                quant_valid_universal_budget(&config).timeout,
                Some(Duration::from_secs(18)),
                "the SHIPPED arm holds a quarter back for the rungs below"
            );
        }
        {
            // The CEILING arm the ADR-1975 sizing runs: the pass gets
            // `MIN_LADDER_SLICE` and the ladder below gets the rest. This is
            // what makes the sizing ONE-WAY -- no real reserve can give the
            // lower rungs more clock than this.
            let _guard = QuantValidUniversalReservePolicyGuard::set(
                QuantValidUniversalReservePolicy::LadderReserve { share: 1 },
            );
            assert_eq!(
                quant_valid_universal_budget(&config).timeout,
                Some(MIN_LADDER_SLICE),
                "share = 1 must leave the pass the floor, not the whole budget"
            );
        }
    }

    /// An unbounded caller budget stays unbounded under every arm: there is no
    /// clock to share, so there is no starvation to prevent, and inventing a
    /// timeout here would bound a search the caller deliberately did not.
    #[test]
    fn quant_valid_universal_budget_leaves_an_unbounded_config_unbounded() {
        let config = SolverConfig {
            timeout: None,
            ..SolverConfig::default()
        };
        for policy in [
            QuantValidUniversalReservePolicy::WholeBudget,
            QuantValidUniversalReservePolicy::LadderReserve { share: 4 },
            QuantValidUniversalReservePolicy::LadderReserve { share: 1 },
        ] {
            let _guard = QuantValidUniversalReservePolicyGuard::set(policy);
            assert_eq!(
                quant_valid_universal_budget(&config).timeout,
                None,
                "{policy:?} must not invent a timeout"
            );
        }
    }

    #[test]
    fn ladder_slice_arithmetic_matches_the_policy_each_route_declares() {
        let day = Duration::from_secs(86_400);
        // A reserve: the route keeps everything but 1/N.
        let quarter = LadderSlice::all_but_reserve("test", 4);
        assert_eq!(
            quarter.slice_of(Duration::from_secs(24)),
            Duration::from_secs(18)
        );
        assert_eq!(
            quarter.reserved_from(Duration::from_secs(24)),
            Duration::from_secs(6)
        );
        // A capped reserve: proportional on tight budgets, flat once the cap
        // binds. Both sides of the `min` are exercised, because a ceiling that
        // never binds and a ceiling that always binds are different policies
        // and one test hitting only one of them cannot tell them apart.
        assert_eq!(
            DL_PROBE_SLICE.reserved_from(Duration::from_secs(8)),
            Duration::from_secs(2),
            "under the cap the reserve is proportional"
        );
        assert_eq!(
            DL_PROBE_SLICE.reserved_from(day),
            DL_FALLBACK_RESERVE,
            "over the cap the reserve is flat"
        );
        assert_eq!(
            DL_EXTENDED_PROBE_SLICE.reserved_from(day),
            DL_EXTENDED_FALLBACK_RESERVE
        );
        // A fraction: the route takes 1/N and the ladder keeps the rest, which
        // is the opposite division and the one `int-real-relax` uses.
        assert_eq!(
            INT_REAL_RELAX_SLICE.slice_of(Duration::from_secs(24)),
            Duration::from_secs(4)
        );
        // A capped fraction.
        assert_eq!(
            PRE_LIA_UF_PROBE_SLICE.slice_of(Duration::from_secs(1)),
            Duration::from_millis(100)
        );
        assert_eq!(
            PRE_LIA_UF_PROBE_SLICE.slice_of(day),
            PRE_LIA_UF_PROBE_CEILING
        );
        // No policy may hand a route more clock than the ladder has.
        for slice in [
            quarter,
            DL_PROBE_SLICE,
            DL_EXTENDED_PROBE_SLICE,
            UF_ARITH_CEGAR_SLICE,
            ABV_ONLINE_SLICE,
            INT_REAL_RELAX_SLICE,
            PRE_LIA_UF_PROBE_SLICE,
            UF_ARITH_ONLINE_PROBE_SLICE,
            UF_FMF_PROBE_SLICE,
            MBQI_FIRST_REFUSAL_SLICE,
            QINST_EGRAPH_RETRY_SLICE,
        ] {
            for remaining in [
                Duration::ZERO,
                Duration::from_millis(1),
                Duration::from_millis(7),
                Duration::from_secs(24),
                day,
            ] {
                assert!(
                    slice.slice_of(remaining) <= remaining,
                    "{} granted more than the ladder had at {remaining:?}",
                    slice.route
                );
            }
        }
    }

    #[test]
    fn a_slice_that_rounds_to_zero_is_never_the_whole_budget() {
        // THE INVERSION GUARD. Two helpers used to return the caller's config
        // UNCHANGED when their share underflowed -- `int_real_relax_budget` at
        // `timeout / 6 == 0` and `pre_lia_uf_probe_budget` at `timeout / 10 ==
        // 0` -- so a route asked for a sixth of the clock got all of it. The
        // first is recorded as a FINDING in `crate::config_registry`; the
        // second was found looking for more of the same shape.
        //
        // THE BUDGETS BELOW ARE IN NANOSECONDS, and that is the whole point of
        // this test. `Duration` division is nanosecond-based, so
        // `from_millis(5) / 6` is 833 us, NOT zero: the old branch could only
        // fire under SIX NANOSECONDS. A first version of this test used 5 ms
        // and 9 ms, believing the FINDING's "small-budget end" was milliseconds
        // -- and the mutation that restores the old branch made no test fail at
        // all. A guard for a band six nanoseconds wide has to be written in
        // nanoseconds.
        for tight in [
            Duration::from_nanos(1),
            Duration::from_nanos(5),
            Duration::from_nanos(9),
            Duration::from_nanos(100),
            Duration::from_micros(1),
            Duration::from_millis(1),
            Duration::from_millis(5),
        ] {
            let config = SolverConfig::new().with_timeout(tight);
            let relax = int_real_relax_budget(&config).timeout.unwrap();
            assert!(
                relax < tight,
                "a sixth of {tight:?} became {relax:?} -- the whole clock"
            );
            let pre_lia = pre_lia_uf_probe_budget(&config).timeout.unwrap();
            assert!(
                pre_lia < tight,
                "a tenth of {tight:?} became {pre_lia:?} -- the whole clock"
            );
            // ...and it must not become ZERO either: a route handed no clock at
            // all is a route deleted, which is a different policy from a route
            // shared. Below 2 ns there is no nonzero slice smaller than the
            // budget, so that is where the promise stops.
            if tight >= Duration::from_nanos(2) {
                assert!(!relax.is_zero(), "a sixth of {tight:?} became nothing");
                assert!(!pre_lia.is_zero(), "a tenth of {tight:?} became nothing");
            }
        }
        // An unbounded caller stays unbounded: this divides a budget, it never
        // invents one.
        assert_eq!(int_real_relax_budget(&SolverConfig::new()).timeout, None);
        assert_eq!(pre_lia_uf_probe_budget(&SolverConfig::new()).timeout, None);
    }

    #[test]
    fn abv_online_probe_keeps_all_but_the_array_ladder_reserve() {
        // Measured 2026-09-08 (span-log sweep, `QF_ABV.json`): on four files
        // `abv-online-cdclt` spent 24.009 s of a 24 s budget, declined, and
        // `array-fast-path` decided the file in 0.007-0.174 s. This asserts the
        // ladder now gets a reserve out of the SAME clock, and that the arm
        // which reproduces the old behaviour still exists to measure against.
        let timeout = Duration::from_secs(24);
        let config = SolverConfig::new().with_timeout(timeout);
        let deadline = Instant::now().checked_add(timeout);

        let reserved = {
            let _policy = AbvOnlineReservePolicyGuard::set(AbvOnlineReservePolicy::LadderReserve);
            abv_online_probe_budget(&config, deadline).timeout.unwrap()
        };
        // Bounded from both sides: the clock moves while the test runs, and an
        // upper bound alone is satisfied by a probe of zero.
        assert!(
            reserved <= Duration::from_secs(18) && reserved >= Duration::from_secs(17),
            "abv-online probe budget {reserved:?} is not 3/4 of a 24 s clock"
        );
        assert!(
            timeout.saturating_sub(reserved) >= Duration::from_millis(2900),
            "the array ladder's reserve must exceed the 2.898 s slowest \
             array-fast-path decision in the measured sweep"
        );

        let whole = {
            let _policy = AbvOnlineReservePolicyGuard::set(AbvOnlineReservePolicy::WholeBudget);
            abv_online_probe_budget(&config, deadline).timeout.unwrap()
        };
        assert_eq!(
            whole, timeout,
            "the `off` arm must reproduce the old budget"
        );

        // An unbounded configuration stays unbounded under both arms.
        for policy in [
            AbvOnlineReservePolicy::LadderReserve,
            AbvOnlineReservePolicy::WholeBudget,
        ] {
            let _policy = AbvOnlineReservePolicyGuard::set(policy);
            assert_eq!(
                abv_online_probe_budget(&SolverConfig::new(), None).timeout,
                None,
                "{}: no clock to share means no clock to divide",
                policy.name()
            );
        }
    }

    #[test]
    fn every_route_budget_in_this_file_goes_through_the_slice_policy() {
        // THE RATCHET. The pattern this policy exists for -- a route that runs
        // before others and takes the whole clock -- was hand-rolled four times
        // in this file before it had a name, and each copy had to be found by
        // measuring a division. So the population here is derived from the
        // SOURCE, not from a list: every site that sets a route's `timeout` is
        // read out of `auto.rs` and must be one of the three helpers that
        // narrow a config to the REMAINING clock, or `LadderSlice::apply`.
        //
        // A fifth hand-rolled divisor fails this test at the moment it is
        // written, which is the only moment it is cheap to notice.
        const NARROWS_TO_REMAINING: &[&str] = &[
            "config_with_remaining_timeout",
            "config_with_remaining_deadline",
            "mbqi_config_with_deadline",
            "apply",
        ];
        let source = std::fs::read_to_string(
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src/auto.rs"),
        )
        .expect("read this file's own source");
        let non_test = source
            .split_once("\nmod tests {")
            .map_or(source.as_str(), |(before, _)| before);
        let mut enclosing = String::new();
        let mut sites: Vec<(String, String)> = Vec::new();
        for line in non_test.lines() {
            let trimmed = line.trim_start();
            if let Some(rest) = trimmed
                .strip_prefix("pub(crate) fn ")
                .or_else(|| trimmed.strip_prefix("pub fn "))
                .or_else(|| trimmed.strip_prefix("fn "))
            {
                enclosing = rest
                    .split(['(', '<'])
                    .next()
                    .unwrap_or_default()
                    .trim()
                    .to_owned();
            }
            if trimmed.contains(".timeout = Some(") {
                sites.push((enclosing.clone(), trimmed.to_owned()));
            }
        }
        // A scan that found nothing would pass every assertion below, so the
        // count is checked first: this is the control, not decoration.
        assert!(
            sites.len() >= 4,
            "the scan found only {} timeout assignments in auto.rs -- it stopped \
             matching the source rather than the source getting cleaner",
            sites.len()
        );
        assert!(
            sites.iter().any(|(f, _)| f == "apply"),
            "LadderSlice::apply must be one of the sites the scan sees"
        );
        let hand_rolled: Vec<&(String, String)> = sites
            .iter()
            .filter(|(f, _)| !NARROWS_TO_REMAINING.contains(&f.as_str()))
            .collect();
        assert!(
            hand_rolled.is_empty(),
            "route budgets computed outside the ladder-slice policy: {hand_rolled:#?}\n\
             Express the share as a named `LadderSlice` constant with a registry \
             entry instead, so the next reader can find it by name."
        );
    }

    #[test]
    fn overbound_cegar_probe_keeps_all_but_the_ladder_reserve() {
        // The CEGAR keeps everything left at the dispatcher's entry deadline
        // EXCEPT the ladder's reserve. This is the assertion that fails if
        // anyone turns the reserve back into a half-budget split: on the
        // committed 200-file list that split cost `hash_sat_05_14`, a file that
        // decides at 12.7 s and cannot decide in 12.
        for (timeout, ceiling, floor) in [
            (Duration::ZERO, Duration::ZERO, Duration::ZERO),
            (
                Duration::from_secs(24),
                Duration::from_secs(18),
                Duration::from_secs(17),
            ),
            (
                Duration::from_secs(8),
                Duration::from_secs(6),
                Duration::from_secs(5),
            ),
        ] {
            let config = SolverConfig::new().with_timeout(timeout);
            let deadline = Instant::now().checked_add(timeout);
            let probe = cegar_probe_budget(&config, deadline).timeout.unwrap();
            // The remaining budget shrinks by the time this loop takes, so bound
            // it from both sides rather than asserting an exact clock reading.
            // The FLOOR is the load-bearing half: an upper bound alone is
            // satisfied by a probe of zero, which is the failure this guards.
            assert!(
                probe <= ceiling && probe >= floor,
                "probe budget {probe:?} outside [{floor:?}, {ceiling:?}] for {timeout:?}"
            );
        }
        // An unbounded configuration stays unbounded: there is no clock to share.
        assert_eq!(cegar_probe_budget(&SolverConfig::new(), None).timeout, None);
    }

    #[test]
    fn overbound_ladder_is_reachable_when_the_cegar_is_skipped() {
        // THE REACHABILITY TEST. Above 64 congruence pairs the lazy CEGAR used to
        // answer for the whole dispatcher: `euf-online`, `euf-offline` and
        // `uf-arith-online` never ran, whatever they would have decided. With the
        // CEGAR removed entirely, the routes underneath must still decide this
        // query — which is the fact the old structure made unobservable.
        let mut arena = TermArena::new();
        let assertions = overbound_uflia_unsat(&mut arena, PADDING_APPS);
        assert!(
            crate::euf::ackermann_congruence_pairs(&arena, &assertions)
                > crate::euf::MAX_ACKERMANN_CONGRUENCE_PAIRS,
            "fixture must be over the eager Ackermann bound"
        );

        let config = SolverConfig::new().with_timeout(Duration::from_secs(20));
        let _policy = UfArithOverboundPolicyGuard::set(UfArithOverboundPolicy::SkipCegar);
        let _stats = crate::UfArithOverboundStatsGuard::enable();
        let _routes = crate::RouteAttributionGuard::enable();

        let verdict = check_auto(&mut arena, &assertions, &config).unwrap();
        assert_eq!(
            verdict,
            CheckResult::Unsat,
            "with the CEGAR skipped, the ladder below it must still refute this"
        );

        let stats = crate::last_uf_arith_overbound_stats();
        assert_eq!(stats.engaged, 1, "the eager bound must have fired once");
        assert_eq!(stats.cegar_skipped, 1);
        assert_eq!(stats.fell_through, 1);
        assert_eq!(stats.terminal_unknown, 0);

        let trace = crate::last_route_attribution();
        let attempts = trace.attempts();
        let overbound = attempts
            .iter()
            .position(|a| a.route == "uf-arith-lazy-overbound")
            .expect("the over-bound decision point must be recorded");
        assert!(
            overbound + 1 < attempts.len(),
            "no route ran after the over-bound decision point; trail: {:?}",
            attempts.iter().map(|a| a.route).collect::<Vec<_>>()
        );
    }

    #[test]
    fn overbound_terminal_policy_still_answers_for_the_whole_dispatcher() {
        // The negative control for the test above, on the same fixture: under the
        // policy that names the old behaviour, the CEGAR's answer IS the
        // dispatcher's answer. If this ever stops holding, `CegarTerminal` no
        // longer describes what it claims to and the A/B is meaningless.
        let mut arena = TermArena::new();
        let assertions = overbound_uflia_unsat(&mut arena, PADDING_APPS);
        let config = SolverConfig::new().with_timeout(Duration::from_secs(20));
        let _policy = UfArithOverboundPolicyGuard::set(UfArithOverboundPolicy::CegarTerminal);
        let _stats = crate::UfArithOverboundStatsGuard::enable();
        let _routes = crate::RouteAttributionGuard::enable();

        let verdict = check_auto(&mut arena, &assertions, &config).unwrap();
        assert_eq!(verdict, CheckResult::Unsat);

        let stats = crate::last_uf_arith_overbound_stats();
        assert_eq!(stats.engaged, 1);
        assert_eq!(stats.cegar_decided, 1, "the CEGAR decides this fixture");
        assert_eq!(stats.fell_through, 0, "nothing may run after it here");

        let trace = crate::last_route_attribution();
        let decided = trace.decided_by().expect("a decided file names its route");
        assert_eq!(
            decided.1.route, "uf-arith-lazy-overbound",
            "the terminal arm must be answered by the CEGAR itself"
        );
    }

    #[test]
    fn every_policy_gives_the_same_verdict_on_an_overbound_query() {
        // The soundness bar for making this a policy at all: three arms, one
        // query, one verdict. A policy that can change a `sat`/`unsat` is not a
        // policy, it is a bug with a name.
        for policy in [
            UfArithOverboundPolicy::CegarTerminal,
            UfArithOverboundPolicy::CegarProbe,
            UfArithOverboundPolicy::SkipCegar,
        ] {
            let mut arena = TermArena::new();
            let assertions = overbound_uflia_unsat(&mut arena, PADDING_APPS);
            let config = SolverConfig::new().with_timeout(Duration::from_secs(20));
            let _policy = UfArithOverboundPolicyGuard::set(policy);
            assert_eq!(
                check_auto(&mut arena, &assertions, &config).unwrap(),
                CheckResult::Unsat,
                "policy {} changed the verdict",
                policy.name()
            );
        }
    }

    #[test]
    fn pathological_overbound_stays_terminal_under_every_policy() {
        // The secondary (pathological-input) bounds are NOT relaxed by this
        // change. A query above `MAX_LAZY_ACKERMANN_CONGRUENCE_PAIRS` is the case
        // the eager bound exists for: the ladder below recurses over the same
        // assertion, so it must be refused before anything runs, under every arm.
        // Smallest `k` with C(k,2) strictly above the two-million secondary bound.
        let mut k = 2usize;
        while k * (k - 1) / 2 <= crate::euf::MAX_LAZY_ACKERMANN_CONGRUENCE_PAIRS {
            k += 1;
        }
        for policy in [
            UfArithOverboundPolicy::CegarTerminal,
            UfArithOverboundPolicy::CegarProbe,
            UfArithOverboundPolicy::SkipCegar,
        ] {
            let mut arena = TermArena::new();
            let assertions = overbound_uflia_unsat(&mut arena, k);
            let config = SolverConfig::new();
            let features = Features::scan_within(&arena, &assertions, None).unwrap();
            let _policy = UfArithOverboundPolicyGuard::set(policy);
            let _stats = crate::UfArithOverboundStatsGuard::enable();
            let outcome = dispatch_uf_arith_overbound(
                &mut arena,
                &assertions,
                &config,
                &features,
                None,
                &mut None,
            )
            .unwrap();
            assert!(
                matches!(outcome, OverboundOutcome::Answer(CheckResult::Unknown(_))),
                "policy {} must refuse before attempting CEGAR or falling through",
                policy.name()
            );
            let stats = crate::last_uf_arith_overbound_stats();
            assert_eq!(
                stats.pathological_refusals,
                1,
                "policy {} did not take the pathological refusal",
                policy.name()
            );
            assert_eq!(stats.terminal_unknown, 1);
            assert_eq!(stats.fell_through, 0);
        }
    }

    #[test]
    fn overbound_counters_are_silent_without_a_guard() {
        // The opt-in half of the instrumentation contract: with no guard live, the
        // recording path must not accumulate anything. A counter that keeps
        // counting after its guard drops reports another query's work.
        let mut arena = TermArena::new();
        let assertions = overbound_uflia_unsat(&mut arena, PADDING_APPS);
        let config = SolverConfig::new().with_timeout(Duration::from_secs(20));
        {
            let _stats = crate::UfArithOverboundStatsGuard::enable();
            let mut probe_arena = arena.clone();
            let _ = check_auto(&mut probe_arena, &assertions, &config).unwrap();
            assert_eq!(crate::last_uf_arith_overbound_stats().engaged, 1);
        }
        // Guard dropped: a second solve must not move the counters.
        let before = crate::last_uf_arith_overbound_stats();
        let _ = check_auto(&mut arena, &assertions, &config).unwrap();
        assert_eq!(
            crate::last_uf_arith_overbound_stats(),
            before,
            "counters moved after the guard was dropped"
        );
    }
    /// The shipped ladder, pinned. This is the sequence that shipped before
    /// ADR-1921, and the escalation tail's shipped `escalation_top` must leave
    /// it untouched — a lever that changes behaviour when unset is not a lever.
    #[test]
    fn the_shipped_ladder_has_no_escalation_rung() {
        assert_eq!(
            super::int_blast_ladder_widths(super::INT_BLAST_ESCALATION_MAX_WIDTH),
            vec![4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 24, 32],
        );
    }

    // ---- ADR-2112: the admissible-width floor -----------------------------

    /// `(and (<= -2 x) (<= x 2) (= (* 1073741825 x) c))` — the shape the
    /// `20170427-VeryMax` Farkas-template family is made of: a five-element
    /// variable box and a `2^30 + 1` coefficient. Measured over the 116
    /// undecided `QF_NIA` rows, 95 of 115 have exactly this mismatch, with a
    /// median variable need of 2 bits against a median literal need of 17.
    fn farkas_shaped_query() -> (TermArena, Vec<TermId>) {
        let mut arena = TermArena::new();
        let x = arena.int_var("x").expect("x");
        let c = arena.int_var("c").expect("c");
        let lo = arena.int_const(-2);
        let hi = arena.int_const(2);
        let big = arena.int_const(1_073_741_825);
        let low = arena.int_le(lo, x).expect("-2 <= x");
        let high = arena.int_le(x, hi).expect("x <= 2");
        let product = arena.int_mul(big, x).expect("coefficient * x");
        let equation = arena.eq(product, c).expect("= product c");
        (arena, vec![low, high, equation])
    }

    /// The floor is read off the query's own literals and equals the width
    /// `encode_constant` would first accept — 32 for `2^30 + 1`, whose signed
    /// range needs 32 bits.
    #[test]
    fn the_floor_is_the_width_of_the_largest_literal() {
        let (arena, assertions) = farkas_shaped_query();
        assert_eq!(
            super::ladder_admissible_width_floor(&arena, &assertions),
            Some(32),
            "`2^30 + 1` fits signed 32 and no narrower width"
        );

        // A control of the same KIND at the other end: a query whose literals
        // are tiny must not be given a floor above the ladder's own minimum, or
        // the lever would skip rungs on every query rather than on this family.
        let mut small = TermArena::new();
        let y = small.int_var("y").expect("y");
        let three = small.int_const(3);
        let atom = small.int_le(y, three).expect("y <= 3");
        assert_eq!(
            super::ladder_admissible_width_floor(&small, &[atom]),
            Some(super::INT_BLAST_MIN_WIDTH),
        );
    }

    /// Armed, the floor removes exactly the rungs that `encode_constant` has
    /// already decided against; disarmed, the sequence is byte-identical.
    #[test]
    fn the_floor_removes_only_inadmissible_rungs() {
        let (arena, assertions) = farkas_shaped_query();
        let shipped = super::int_blast_ladder_widths(super::INT_BLAST_ESCALATION_MAX_WIDTH);

        let disarmed =
            super::apply_admissible_width_floor(&arena, &assertions, shipped.clone(), false);
        assert_eq!(
            disarmed, shipped,
            "a lever that changes the sequence when unset is not a lever"
        );

        let armed = super::apply_admissible_width_floor(&arena, &assertions, shipped.clone(), true);
        assert_eq!(
            armed,
            vec![32],
            "14 of the 15 rungs cannot hold `2^30 + 1` and each one clones the \
             whole term DAG before finding that out"
        );
        // Whatever it keeps must be a SUBSEQUENCE of the shipped ladder: the
        // lever may only remove rungs, never invent or reorder one.
        assert!(
            armed.iter().all(|w| shipped.contains(w)),
            "the floor invented a width that is not on the ladder: {armed:?}"
        );
    }

    /// SOUNDNESS-NEGATIVE. A too-narrow width must never be able to turn a
    /// satisfiable query into `unsat`, and the floor must never be the thing
    /// that makes a wrong verdict reachable.
    ///
    /// Two halves, because the floor could break this in two different ways:
    ///
    /// 1. The floor must never drop the ladder BELOW what the literals need.
    ///    A width under the floor is one where `blast_integers` refuses
    ///    outright, so it can produce no model at all — but if the floor were
    ///    ever computed too LOW (say by reading an unsigned range), a rung
    ///    would run at a width that silently WRAPS `2^30 + 1` to a small
    ///    number, and `(* 1073741825 x) = c` would be satisfiable in the
    ///    bit-vector where it is not over the integers. The assertion is that
    ///    the floor is at least the true signed requirement for every literal.
    ///
    /// 2. A bounded-width bit-vector `unsat` must NOT be reported as `unsat`.
    ///    This is what makes narrowing safe at all
    ///    (`lia.rs:96-107` degrades it to `Unknown`), and it is the property a
    ///    width lever would silently depend on. Asserted directly rather than
    ///    assumed, on a query that IS satisfiable over the integers and is NOT
    ///    satisfiable inside a narrow box.
    #[test]
    fn a_narrow_width_cannot_manufacture_an_unsat() {
        // Half 1: the floor is never below the true signed requirement.
        for literal in [
            1_073_741_825_i128,
            -1_073_741_823,
            4_294_967_295,
            i128::from(i32::MIN),
            127,
            -128,
            0,
        ] {
            let mut arena = TermArena::new();
            let v = arena.int_var("v").expect("v");
            let k = arena.int_const(literal);
            let atom = arena.eq(v, k).expect("v = k");
            let floor = super::ladder_admissible_width_floor(&arena, &[atom])
                .expect("every literal here fits some width at or below 64");
            let min = -(1_i128 << (floor - 1));
            let max = (1_i128 << (floor - 1)) - 1;
            assert!(
                literal >= min && literal <= max,
                "floor {floor} does not hold {literal}: a rung would run at a \
                 width that WRAPS the literal"
            );
            if floor > super::INT_BLAST_MIN_WIDTH {
                let narrower = floor - 1;
                let min = -(1_i128 << (narrower - 1));
                let max = (1_i128 << (narrower - 1)) - 1;
                assert!(
                    literal < min || literal > max,
                    "floor {floor} is one wider than it needs to be for \
                     {literal}; the lever would skip an admissible rung"
                );
            }
        }

        // Half 2: a bit-vector `unsat` inside a narrow box is NOT an integer
        // `unsat`. `x * x = 289` has the integer solution 17, which does not
        // fit signed 5 bits; the bounded blast must answer `Unknown`.
        let mut arena = TermArena::new();
        let x = arena.int_var("x").expect("x");
        let square = arena.int_mul(x, x).expect("x * x");
        let target = arena.int_const(289);
        let equation = arena.eq(square, target).expect("x * x = 289");
        let positive = arena.int_const(0);
        let sign = arena.int_le(positive, x).expect("0 <= x");
        let assertions = vec![equation, sign];

        let mut backend = SatBvBackend::new();
        let narrow = crate::lia::check_with_int_blasting(
            &mut backend,
            &mut arena,
            &assertions,
            5,
            &SolverConfig::default(),
        )
        .expect("the narrow blast is a result, not an error");
        assert!(
            !matches!(narrow, CheckResult::Unsat),
            "a bounded-width bit-vector `unsat` was reported as an integer \
             `unsat`; every width lever in this file would then be a route to a \
             WRONG verdict, not merely an incomplete one: {narrow:?}"
        );

        // Positive control of the same kind: wide enough, and the witness is
        // found — so the `Unknown` above is the bound speaking, not the route
        // being broken.
        let mut wide_arena = TermArena::new();
        let x = wide_arena.int_var("x").expect("x");
        let square = wide_arena.int_mul(x, x).expect("x * x");
        let target = wide_arena.int_const(289);
        let equation = wide_arena.eq(square, target).expect("x * x = 289");
        let positive = wide_arena.int_const(0);
        let sign = wide_arena.int_le(positive, x).expect("0 <= x");
        let mut backend = SatBvBackend::new();
        let wide = crate::lia::check_with_int_blasting(
            &mut backend,
            &mut wide_arena,
            &[equation, sign],
            16,
            &SolverConfig::default(),
        )
        .expect("the wide blast is a result");
        assert!(
            matches!(wide, CheckResult::Sat(_)),
            "the control did not decide, so the narrow `Unknown` proves nothing \
             about the bound: {wide:?}"
        );
    }

    /// The degenerate literal every underspecified-operator rule in `CLAUDE.md`
    /// asks for, on the operator this lever touches: a query carrying a literal
    /// NO width accepts must still leave the ladder a rung to speak from, and
    /// must not hand back an empty sequence (which would make the ladder return
    /// its manufactured placeholder rather than a real refusal).
    #[test]
    fn a_literal_no_width_can_hold_still_leaves_one_rung() {
        let mut arena = TermArena::new();
        let v = arena.int_var("v").expect("v");
        // 2^100: inside `i128`, outside every width the route accepts (64).
        let huge = arena.int_const(1_i128 << 100);
        let atom = arena.eq(v, huge).expect("v = 2^100");
        let assertions = vec![atom];

        assert_eq!(
            super::ladder_admissible_width_floor(&arena, &assertions),
            None,
            "no width at or below MAX_INT_BLAST_WIDTH holds 2^100"
        );

        let shipped = super::int_blast_ladder_widths(super::INT_BLAST_ESCALATION_MAX_WIDTH);
        let armed = super::apply_admissible_width_floor(&arena, &assertions, shipped.clone(), true);
        assert_eq!(
            armed,
            vec![*shipped.last().expect("the shipped ladder is not empty")],
            "when every rung is inadmissible the LAST one is retained, so the \
             `Unknown` a caller reads is produced by the code that produces it \
             today and not reconstructed here"
        );
        assert!(
            !armed.is_empty(),
            "an empty width sequence makes the ladder return its placeholder \
             instead of the refusal that actually applies"
        );
    }

    /// Armed, the tail appends rungs ABOVE the historical single width and
    /// changes nothing at or below it — the property that makes the tail unable
    /// to slow a query the ladder already decides.
    #[test]
    fn the_armed_tail_only_appends_above_the_historical_width() {
        let shipped = super::int_blast_ladder_widths(super::INT_BLAST_ESCALATION_MAX_WIDTH);
        let armed = super::int_blast_ladder_widths(64);
        assert_eq!(armed[..shipped.len()], shipped[..]);
        assert_eq!(armed[shipped.len()..], [40, 48, 56, 64]);
    }

    /// The clamp is load-bearing, not decorative: `blast_integers` answers a
    /// width above `MAX_INT_BLAST_WIDTH` with `InvalidWidth`, which every caller
    /// turns into a hard `SolverError` — so an unclamped lever would convert a
    /// sound `unknown` into a failed query.
    #[test]
    fn the_tail_is_clamped_to_what_the_blaster_accepts() {
        let widths = super::int_blast_ladder_widths(1024);
        let top = *widths.iter().max().expect("ladder is non-empty");
        assert_eq!(top, axeyum_rewrite::MAX_INT_BLAST_WIDTH);
        let mut arena = axeyum_ir::TermArena::new();
        let x = arena.declare("x", axeyum_ir::Sort::Int).expect("declare x");
        let xt = arena.var(x);
        let one = arena.int_const(1);
        let goal = arena.int_le(one, xt).expect("goal");
        for &w in &widths {
            assert!(
                axeyum_rewrite::blast_integers(&mut arena.clone(), &[goal], w).is_ok(),
                "ladder rung {w} is rejected by the blaster"
            );
        }
    }

    /// Every rung is strictly wider than the last: a repeated width would blast
    /// and solve the identical query twice, spending budget for nothing.
    #[test]
    fn the_ladder_is_strictly_increasing_armed_or_not() {
        for top in [super::INT_BLAST_ESCALATION_MAX_WIDTH, 40, 56, 64, 1024] {
            let widths = super::int_blast_ladder_widths(top);
            assert!(
                widths.windows(2).all(|w| w[0] < w[1]),
                "ladder for top={top} is not strictly increasing: {widths:?}"
            );
        }
    }

    // ================= ADR-2103: quantified-ladder ownership =================

    /// `ConstructSet::EVERY` is the fold of every class, derived from
    /// [`Construct::ALL`] rather than trusting the spelled-out constant.
    ///
    /// A test named "every X" must derive its X from the authority. Without
    /// this, a class added to `Construct` silently stops being in `EVERY`, and
    /// `EVERY` is the value the quantified ladder falls back to when the
    /// feature scan cannot run — so a missing class would make a rung OWN a
    /// construct nobody had looked at, which is the one direction that is not
    /// safe.
    #[test]
    fn construct_set_every_is_the_fold_of_every_class() {
        let folded = Construct::ALL
            .iter()
            .fold(ConstructSet::EMPTY, |set, &class| set.with(class));
        assert_eq!(
            folded,
            ConstructSet::EVERY,
            "`ConstructSet::EVERY` and the fold of `Construct::ALL` disagree, so a \
             class was added to one and not the other"
        );
        for &class in Construct::ALL {
            assert!(
                ConstructSet::EVERY.contains(class),
                "`EVERY` does not contain {}",
                class.name()
            );
        }
    }

    /// Every `q:` route in ADR-2101's declared vocabulary has an ownership
    /// declaration, and `q:timeout` — which is the ladder's BUDGET SINK and not
    /// a rung — is the only exception.
    ///
    /// The population comes from `route_trace::Route::ALL`, so a rung added
    /// there without a declaration here fails this test rather than silently
    /// running under no contract at all. `QuantRoute::ALL` alone could not
    /// catch that: it would just be a shorter list agreeing with itself.
    #[test]
    fn every_declared_quantified_rung_has_an_ownership_declaration() {
        use crate::route_trace::Route;

        let declared: BTreeSet<&str> = Route::ALL
            .iter()
            .map(|r| r.as_str())
            .filter(|s| s.starts_with("q:"))
            .collect();
        assert!(
            declared.len() >= 15,
            "the `q:` vocabulary scan found {} routes, which is not a plausible \
             count -- the parse lost its subject",
            declared.len()
        );

        let owned: BTreeSet<&str> = QuantRoute::ALL.iter().map(|r| r.label()).collect();
        assert_eq!(
            owned.len(),
            QuantRoute::ALL.len(),
            "two `QuantRoute` variants share a label, so one rung's declaration \
             is being read for another's refusals"
        );

        // `q:timeout` is recorded by `quantified_timeout` from nine program
        // points and is the ladder's machinery, not a route. Naming it here
        // rather than filtering by prefix keeps the exemption checked: if it
        // stops existing, this assertion says so.
        let sink = "q:timeout";
        assert!(
            declared.contains(sink),
            "the budget sink {sink:?} is not in the declared vocabulary any more; \
             a stale exemption hides whatever replaced it"
        );
        let expected: BTreeSet<&str> = declared.iter().copied().filter(|&s| s != sink).collect();
        assert_eq!(
            owned, expected,
            "every declared `q:` route except the budget sink must carry an \
             ADR-2103 ownership declaration"
        );
    }

    /// The four quantifier-free hand-offs own exactly what the quantifier-free
    /// LADDER owns, re-derived from `DispatchRoute::ALL`.
    ///
    /// `q:skolem-qf` and its three siblings end by handing a quantifier-free
    /// residual to `check_auto` and returning its verdict, so their fragment IS
    /// that ladder's fragment. Deriving the union here rather than retyping it
    /// is what keeps the two tables from drifting apart: a class added to a
    /// `DispatchRoute`'s declaration moves this one or fails.
    #[test]
    fn the_qf_handoffs_own_exactly_what_the_qf_ladder_owns() {
        let ladder = DispatchRoute::ALL
            .iter()
            .fold(ConstructSet::EMPTY, |set, route| {
                Construct::ALL
                    .iter()
                    .filter(|&&class| route.owns().contains(class))
                    .fold(set, |set, &class| set.with(class))
            });
        for route in [
            QuantRoute::SkolemQf,
            QuantRoute::ValidUniversalQf,
            QuantRoute::VacuousUniversalQf,
            QuantRoute::FourierMotzkin,
        ] {
            assert_eq!(
                route.owns(),
                ladder,
                "`{}` hands a quantifier-free residual to the other ladder, so it \
                 must declare that ladder's fragment and nothing else. Declared \
                 {}, the ladder owns {}",
                route.label(),
                route.owns(),
                ladder,
            );
        }
    }

    /// The two classes ADR-2100 declares unowned stay unowned on this ladder
    /// too.
    ///
    /// `NestedArray`: `Sort::array_sorts` returns `None` for a nested array
    /// sort, so every array route that predates nesting already refuses one.
    /// `WideInt`: the opt-in is per route and nothing has opted in (ADR-1702
    /// slice 2). A quantified rung claiming either would be claiming a fragment
    /// no quantifier-free rung underneath it can actually decide.
    #[test]
    fn no_quantified_rung_owns_a_class_nobody_owns() {
        for &class in &[Construct::NestedArray, Construct::WideInt] {
            let claimants: Vec<&str> = QuantRoute::ALL
                .iter()
                .filter(|r| r.owns().contains(class))
                .map(|r| r.label())
                .collect();
            assert!(
                claimants.is_empty(),
                "{} is owned by nobody on the quantifier-free ladder, and {claimants:?} \
                 claim it here",
                class.name(),
            );
        }
    }

    /// A one-directional rung's `Unknown` is always a decline; a `Decider`'s is
    /// terminal exactly when it owns the query's constructs; and a DECISION is
    /// never touched by the rule.
    ///
    /// **This is the guard the `quant-route-ownership-rule` mutation kills.**
    #[test]
    fn a_one_directional_quantified_rungs_unknown_never_terminates_the_ladder() {
        let _attribution = crate::route_trace::RouteAttributionGuard::enable();
        let unknown = || {
            CheckResult::Unknown(UnknownReason {
                kind: UnknownKind::Incomplete,
                detail: "the rung's own reason".to_owned(),
            })
        };

        // `q:egraph` is refutation-only: it owns nothing and is a `FastPath`, so
        // even on a query carrying no construct at all its `Unknown` declines.
        // This is the case that used to end the ladder before ADR-2103, via the
        // `mbqi_source_shape_supported` branch that is now deleted.
        assert!(
            matches!(
                settle_quant_rung(QuantRoute::Egraph, ConstructSet::EMPTY, unknown()),
                QuantSettled::Declined(_)
            ),
            "`q:egraph` is a refuter -- it can decide but never conclude the query \
             is undecidable -- so its non-decision must never end the ladder"
        );

        // `q:mbqi` is the ladder's `Decider`. On a query inside its declared
        // fragment its `Unknown` IS the answer; on one carrying a construct it
        // does not own it is a decline.
        assert!(
            matches!(
                settle_quant_rung(QuantRoute::Mbqi, constructs![Int, Function], unknown()),
                QuantSettled::Terminal(_)
            ),
            "`q:mbqi` owns {}, which covers a query carrying {{Int, Function}}, so \
             its `Unknown` is the ladder's answer",
            QuantRoute::Mbqi.owns(),
        );
        assert!(
            matches!(
                settle_quant_rung(QuantRoute::Mbqi, constructs![Int, Datatype], unknown()),
                QuantSettled::Declined(_)
            ),
            "`q:mbqi` does not own `Datatype`, so it may not end the ladder on a \
             query carrying one"
        );

        // A verdict passes through whatever the declaration says. Ownership
        // never stands between a rung and a decision -- a rule that could
        // discard an `unsat` would be a soundness change, not a policy one.
        for route in [
            QuantRoute::Egraph,
            QuantRoute::Mbqi,
            QuantRoute::GroundSubset,
        ] {
            assert!(
                matches!(
                    settle_quant_rung(route, ConstructSet::EVERY, CheckResult::Unsat),
                    QuantSettled::Terminal(CheckResult::Unsat)
                ),
                "`{}` returned a VERDICT on a query carrying every construct; the \
                 rule must not discard it",
                route.label(),
            );
        }
    }

    /// An `Err(Unsupported)` from a quantified decider that declares the
    /// fragment is reported as an inconsistency, and one from anything else is
    /// not.
    ///
    /// The marker is a constant both the producer and every consumer read, so
    /// the checker cannot silently stop matching what the producer emits.
    /// **This is the guard the `quant-route-ownership-marker` mutation kills.**
    #[test]
    fn an_owning_quant_deciders_refusal_is_reported_and_a_one_directional_rungs_is_not() {
        let _attribution = crate::route_trace::RouteAttributionGuard::enable();
        record_quant_route_refusal(
            QuantRoute::Mbqi,
            constructs![Int, Function],
            "a fragment this rung declared as its own",
        );
        record_quant_route_refusal(
            QuantRoute::Mbqi,
            constructs![Int, Datatype],
            "a fragment this rung never claimed",
        );
        record_quant_route_refusal(
            QuantRoute::Egraph,
            ConstructSet::EMPTY,
            "a refuter declining to refute",
        );

        let trace = crate::route_trace::last_route_attribution();
        let reported: Vec<bool> = trace
            .attempts()
            .iter()
            .map(|a| format!("{:?}", a.outcome).contains(QUANT_OWNERSHIP_INCONSISTENCY_MARKER))
            .collect();
        assert_eq!(
            reported,
            vec![true, false, false],
            "exactly the first refusal is an inconsistency: a decider refusing a \
             fragment it declares. The second is ADR-1966's ordinary decline and the \
             third is a refuter's one-directional hand-off, and reporting either of \
             those would make the marker fire on healthy code -- a checker that \
             cannot distinguish its subject is worse than no checker"
        );
    }

    /// The continuation-share lever's spellings, tested **without touching
    /// process environment** so it is not a gate on one shell.
    ///
    /// An UNSET variable keeps the shipped divisor and a malformed one keeps it
    /// too: a policy that silently reverted on a typo would let an A/B measure
    /// the shipped arm in both halves and report the resulting zero as a null,
    /// which is the `AXEYUM_ZERO_INST_SKELETON` trap from the other side. Only
    /// `off` / `0` / `1` disable, and they say so.
    #[test]
    fn the_ownership_continuation_share_lever_fails_closed() {
        assert_eq!(
            parse_ownership_continuation_share(None),
            OWNERSHIP_CONTINUATION_SHARE,
            "unset must keep the SHIPPED divisor"
        );
        assert_eq!(
            parse_ownership_continuation_share(Some("nonsense")),
            OWNERSHIP_CONTINUATION_SHARE,
            "a malformed value must keep the shipped divisor, not silently disable \
             the policy"
        );
        for spelling in ["off", "0", "1"] {
            assert_eq!(
                parse_ownership_continuation_share(Some(spelling)),
                0,
                "{spelling:?} is the control arm's spelling and must disable the bound"
            );
        }
        assert_eq!(parse_ownership_continuation_share(Some("8")), 8);
        assert_eq!(
            OWNERSHIP_CONTINUATION_SHARE, 4,
            "the shipped divisor is the quarter `UF_ARITH_LADDER_RESERVE_SHARE`, \
             `ABV_ONLINE_LADDER_RESERVE_SHARE` and `DL_LADDER_RESERVE_SHARE` all \
             use; moving it is a policy change that needs its own measurement"
        );
    }

    /// The continuation bound applies ONLY inside a quantified rung's sub-solve.
    ///
    /// At the outermost dispatch the continuation IS the answer — ADR-2100's two
    /// stable gains came from it — so capping there would pay for that ADR's two
    /// losses with its two gains, which is not a fix. This is the guard the
    /// `quant-continuation-nesting` mutation kills.
    #[test]
    fn the_continuation_bound_applies_only_inside_a_quantified_ladder() {
        let config = SolverConfig::default().with_timeout(Duration::from_secs(24));
        let deadline = Instant::now().checked_add(Duration::from_secs(24));

        assert!(
            !inside_quantified_ladder(),
            "a test that starts inside a quantified ladder would pass whatever the \
             policy does"
        );
        assert!(
            ownership_continuation_config(&config, deadline).is_none(),
            "at the OUTERMOST dispatch the continuation is the ladder's answer and \
             must keep the caller's clock"
        );

        let mut depth = QuantifiedLadderDepth::arm_if(true);
        assert!(inside_quantified_ladder());
        let narrowed = ownership_continuation_config(&config, deadline)
            .expect("inside a quantified ladder the continuation is bounded");
        let capped = narrowed
            .timeout
            .expect("a bounded continuation has a timeout");
        assert!(
            capped <= Duration::from_secs(24) / OWNERSHIP_CONTINUATION_SHARE,
            "the continuation got {capped:?}, which is more than a \
             1/{OWNERSHIP_CONTINUATION_SHARE} share of the remaining clock"
        );
        assert!(
            capped > Duration::from_secs(4),
            "the continuation got {capped:?}, which is far less than its share -- \
             a bound that starves the continuation loses ADR-2100's gains as \
             surely as no bound loses its two files"
        );

        // `disarm` is what the quantifier-free HAND-OFF rungs call, and the
        // counter must come back down or every later solve on this thread is
        // treated as nested.
        depth.disarm();
        assert!(
            !inside_quantified_ladder(),
            "`disarm` left the counter armed; every later dispatch on this thread \
             would then be budget-capped as a sub-solve"
        );
    }

    // ---- ADR-2106: the derived nonlinear-integer tail order ----------------

    /// The committed derivation this module's [`int_tail_order::DERIVED`] claims
    /// to come from.
    ///
    /// Included at compile time rather than retyped, because a test whose
    /// expectation is a literal measures the maintainer's memory. The authority
    /// is `bench-results/derived-order-20260915/derive.py`'s own output over
    /// ADR-2102's ledger rows; this file IS that output, written there by
    /// `--tsv-out`.
    ///
    /// It lives under `docs/plan/fixtures/` and not beside the rest of the
    /// lane's evidence in `bench-results/` for one concrete reason:
    /// `scripts/tests/mutation_controls.py` EXCLUDES `bench-results` from the
    /// work tree it copies (206 MB, and the exclusion has its own comment
    /// there), so a fixture included from that path makes every mutation on
    /// this file report `BASELINE DID NOT BUILD` — not a result. The same trap
    /// cost a whole suite once already when `corpus` was excluded. Keep this
    /// path inside a directory the harness copies.
    const DERIVED_ORDER_TSV: &str =
        include_str!("../../../docs/plan/fixtures/derived-ladder-order-20260915.tsv");

    /// The `qf_nia_int` window's routes, in the position order the committed
    /// derivation put them in.
    fn committed_derived_labels() -> Vec<String> {
        let mut rows: Vec<(usize, String)> = Vec::new();
        let mut lines = DERIVED_ORDER_TSV.lines();
        let header = lines.next().expect("derived-order.tsv is empty");
        let columns: Vec<&str> = header.split('\t').collect();
        let window_at = columns
            .iter()
            .position(|c| *c == "window")
            .expect("derived-order.tsv has no `window` column");
        let position_at = columns
            .iter()
            .position(|c| *c == "position")
            .expect("derived-order.tsv has no `position` column");
        let route_at = columns
            .iter()
            .position(|c| *c == "route")
            .expect("derived-order.tsv has no `route` column");
        for line in lines {
            if line.trim().is_empty() {
                continue;
            }
            let fields: Vec<&str> = line.split('\t').collect();
            if fields[window_at] != "qf_nia_int" {
                continue;
            }
            rows.push((
                fields[position_at]
                    .parse()
                    .expect("position is not a number"),
                fields[route_at].to_owned(),
            ));
        }
        rows.sort_by_key(|(position, _)| *position);
        rows.into_iter().map(|(_, route)| route).collect()
    }

    /// **The order this ADR ships is the order the ledger derived** — checked
    /// against the committed derivation, not against a literal in this file.
    ///
    /// This is ADR-2106's mutation fixture: swap any two entries of
    /// [`int_tail_order::DERIVED`] and exactly this test dies. The permutation
    /// and lever tests below are deliberately blind to order for that reason —
    /// a guard population where every member rejects through one shared check
    /// is the shape six of seven guards in one suite here turned out to have.
    #[test]
    fn derived_order_matches_the_committed_ledger_derivation() {
        let committed = committed_derived_labels();
        assert!(
            !committed.is_empty(),
            "fixture check: the committed derivation carries no `qf_nia_int` \
             rows, so the comparison below would be vacuous. An empty result \
             from a reader never pointed at its subject is indistinguishable \
             from a strong negative"
        );
        let shipped: Vec<&str> = int_tail_order::DERIVED
            .iter()
            .map(|route| route.label())
            .collect();
        assert_eq!(
            shipped, committed,
            "`int_tail_order::DERIVED` and \
             bench-results/derived-order-20260915/derived-order.tsv disagree. \
             The array is a transcription of that derivation; re-run \
             `derive.py` and transcribe again rather than editing the array"
        );
    }

    /// Both orders are PERMUTATIONS of the rung set — every rung runs, exactly
    /// once, in either arm.
    ///
    /// This is what makes `dispatch_nonlinear_int_tail`'s `fallback` `Some` by
    /// the time the loop ends: [`IntTailRoute::IntBlastLadder`] is in both
    /// arrays, so the `unwrap_or_else` branch that would manufacture a weaker
    /// `unknown` is unreachable. The invariant is pinned here rather than left
    /// to a branch nobody exercises to notice.
    ///
    /// Deliberately order-BLIND: sorting both sides means a swap inside
    /// [`int_tail_order::DERIVED`] cannot be caught here, so the mutation above
    /// kills exactly one fixture.
    #[test]
    fn every_order_runs_every_rung_exactly_once() {
        for (name, order) in [
            ("HAND", &int_tail_order::HAND),
            ("DERIVED", &int_tail_order::DERIVED),
        ] {
            let mut got: Vec<IntTailRoute> = order.to_vec();
            got.sort_unstable();
            let mut want: Vec<IntTailRoute> = IntTailRoute::ALL.to_vec();
            want.sort_unstable();
            assert_eq!(
                got, want,
                "`int_tail_order::{name}` is not a permutation of the rung set: \
                 a rung missing from an arm silently disables it, and a rung \
                 twice runs it twice"
            );
        }
    }

    /// `AXEYUM_LADDER_ORDER`'s spelling, tested WITHOUT touching process
    /// environment — a test that only passes under an ambient variable is a
    /// gate on one shell.
    ///
    /// Unset keeps the shipped order byte for byte, and so does a value nobody
    /// recognises: a typo must never select an arm nobody chose.
    #[test]
    fn ladder_order_lever_spelling() {
        assert_eq!(
            parse_ladder_order(None),
            int_tail_order::SHIPPED,
            "unset must keep the shipped order"
        );
        assert_eq!(
            parse_ladder_order(Some("")),
            int_tail_order::SHIPPED,
            "empty must keep the shipped order"
        );
        assert_eq!(
            parse_ladder_order(Some("dervied")),
            int_tail_order::SHIPPED,
            "a typo must keep the shipped order rather than select an arm \
             nobody chose"
        );
        assert_eq!(parse_ladder_order(Some("hand")), &int_tail_order::HAND);
        assert_eq!(parse_ladder_order(Some(" hand ")), &int_tail_order::HAND);
        assert_eq!(
            parse_ladder_order(Some("derived")),
            &int_tail_order::DERIVED
        );
        // The positive control this lever needs: the two arms must actually be
        // DIFFERENT orders, or every A/B run through it compares a binary with
        // itself and reports a wash.
        assert_ne!(
            int_tail_order::HAND,
            int_tail_order::DERIVED,
            "fixture check: the two arms are the same sequence, so an A/B \
             between them cannot show anything"
        );
    }

    /// The deadline checks the hand order ran, and where.
    ///
    /// Attaching each check to the rung it FOLLOWED is what keeps the `hand`
    /// arm byte-identical to the pre-ADR-2106 control flow. Three rungs carried
    /// a check after them and three did not; a fourth appearing (or one of the
    /// three losing its string) changes the control arm, which is the one thing
    /// a control arm must not do.
    #[test]
    fn hand_order_deadline_checks_are_where_they_were() {
        let notes: Vec<(&str, Option<&str>)> = int_tail_order::HAND
            .iter()
            .map(|route| (route.label(), route.deadline_note()))
            .collect();
        assert_eq!(
            notes,
            vec![
                ("nia-square", None),
                (
                    "int-real-relax",
                    Some("auto-dispatch timeout after nonlinear integer real relaxation")
                ),
                (
                    "nia-linearize",
                    Some("auto-dispatch timeout after nonlinear integer linearization")
                ),
                ("nia-bounded-blast", None),
                (
                    "cas-ideal-refuter",
                    Some("auto-dispatch timeout after exact bounded integer blast")
                ),
                ("int-blast-ladder", None),
            ],
            "the hand arm's deadline checks moved or changed wording. Every one \
             of these strings reaches a user as an `unknown` reason and several \
             reach a committed census as a bucket key"
        );
    }

    /// Every rung label is one the trail vocabulary already carried, and none
    /// of them collides with the two typed route enums.
    ///
    /// The labels are byte-identical to the string literals these rungs
    /// recorded before ADR-2106 precisely so every committed ledger sweep,
    /// board and census keeps reading them. A rename here is invisible to the
    /// compiler and silently empties whatever bucket used to hold the rung.
    #[test]
    fn int_tail_labels_are_the_committed_trail_vocabulary() {
        use crate::route_trace::Route;
        let labels: Vec<&str> = IntTailRoute::ALL.iter().map(|r| r.label()).collect();
        assert_eq!(
            labels,
            vec![
                "nia-square",
                "int-real-relax",
                "nia-linearize",
                "nia-bounded-blast",
                "cas-ideal-refuter",
                "int-blast-ladder",
            ],
        );
        for route in IntTailRoute::ALL {
            assert!(
                Route::from_wire(route.label()).is_none(),
                "`{}` is claimed by both `IntTailRoute` and \
                 `route_trace::Route`; the vocabularies partition",
                route.label(),
            );
        }
        // The positive control, for the same reason
        // `every_dispatch_label_is_outside_the_declared_route_enum` carries
        // one: without it this passes on a `from_wire` returning `None` to
        // everything.
        assert_eq!(
            Route::from_wire(crate::route_trace::front_door_stage::PARSE),
            Some(Route::FdParse),
        );
    }
}
