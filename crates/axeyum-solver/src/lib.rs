//! Solver backend interface for the Axeyum automated reasoning stack.
//!
//! This crate owns the Axeyum-side solver contract: the [`SolverBackend`]
//! trait, [`CheckResult`] with `Unknown` as a first-class outcome, and
//! [`Model`]s keyed by Axeyum symbols rather than backend AST pointers.
//! Native backends are feature-gated adapters implementing this contract;
//! the default build has no C or C++ dependency (ADR-0002).
//!
//! The default feature profile contains the pure-Rust scalar Bool/BV surface;
//! `full` enables the multi-theory dispatcher, SMT-LIB front door, and broader
//! evidence APIs. Enable `z3` only for the system-libz3 oracle or `z3-static`
//! for its downloaded prebuilt variant.
//!
//! Design notes: `docs/research/03-architecture/backend-model.md`,
//! `incrementality-and-solver-lifecycle.md`, and
//! `07-verification/evidence-and-checking.md` in the repository.
//!
//! # Default-profile example
//!
//! ```
//! use axeyum_ir::{Sort, TermArena, Value};
//! use axeyum_solver::{CheckResult, SatBvBackend, SolverBackend, SolverConfig};
//!
//! let mut arena = TermArena::new();
//! let x_symbol = arena.declare("x", Sort::BitVec(8))?;
//! let x = arena.var(x_symbol);
//! let forty_two = arena.bv_const(8, 42)?;
//! let assertion = arena.eq(x, forty_two)?;
//!
//! let mut backend = SatBvBackend::new();
//! match backend.check(&arena, &[assertion], &SolverConfig::default())? {
//!     CheckResult::Sat(model) => {
//!         assert_eq!(model.get(x_symbol), Some(Value::Bv { width: 8, value: 42 }));
//!     }
//!     other => panic!("expected sat, got {other:?}"),
//! }
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

// Model values are part of the solver-facing API: consumers should not need a
// second direct dependency merely to inspect a returned model.
pub use axeyum_aig::AigConstructionStats;
pub use axeyum_bv::{
    BitLoweringMemoRepresentation, IncrementalLoweringStats, RangeDemandDecision, RangeDemandPolicy,
};
pub use axeyum_ir::Value;

// One target-aware clock for fully-qualified deadlines as well as backend timers.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) use std::time::Instant as MonotonicInstant;
#[cfg(target_arch = "wasm32")]
pub(crate) use web_time::Instant as MonotonicInstant;

mod backend;
mod config_registry;
mod error;
mod incremental;
mod layers;
mod lazy_smt_counters;
pub mod live_instruments;
mod memory_budget;
mod model;
pub mod phase_breadcrumb;

/// The process's peak resident set (`VmHWM` on Linux), or `None` where the
/// target has no mechanism.
///
/// Exported so a harness can put a run's memory cost in its own artifacts
/// beside wall time and deterministic work. Before this, the only place a
/// solver run's memory appeared was `dmesg` after the kernel had killed it —
/// which is the one place a span log can never read.
pub use memory_budget::peak_resident_bytes;
mod portfolio;
mod proof;
mod sat_bv_backend;

#[cfg(feature = "full")]
macro_rules! full_modules {
    () => {
        mod abduct;
        mod abv;
        mod alethe_lra;
        mod array_axiom;
        mod array_binary_search;
        mod array_bv_abs;
        mod array_fifo;
        mod array_finite;
        mod array_memcpy;
        mod array_sort2;
        mod array_write_chain;
        mod array_xor_swap;
        mod aufbv;
        mod auto;
        mod bitblast_alethe;
        mod bitblast_miter;
        mod bmc;
        mod bool_euf;
        mod bool_simplify;
        mod bv2nat_blast;
        mod bv2nat_bound;
        mod bv_defined_enum;
        mod bv_forall_nonconstant;
        mod bv_interpolant;
        mod bv_uf_local;
        pub mod capabilities;
        mod cardinality;
        mod cas_certificate;
        mod cas_poly;
        mod cdclt;
        mod certify;
        mod combined;
        mod combined_theory;
        mod combined_theory_lia;
        mod counterexample;
        mod datatype_acyclicity;
        mod datatype_elim;
        mod datatype_native;
        mod distinct;
        mod dl_online;
        mod dpll_lia;
        mod dpll_t;
        mod enums;
        mod euf;
        mod euf_alethe;
        mod euf_egraph;
        mod euf_interpolant;
        mod evidence;
        mod faithfulness;
        mod horn;
        mod hypothesis_min;
        mod imc;
        mod imc_lia;
        mod imc_lra;
        mod int_real_relax;
        mod int_reconstruct;
        mod interpolant;
        mod lazy_bv;
        mod lex_reconstruct;
        mod lia;
        mod lia_counters;
        mod lia_gcd;
        mod lia_interpolant;
        mod lia_interpolant_cnf;
        mod lia_online;
        mod lia_theory;
        mod lra;
        mod lra_interpolant_cnf;
        mod lra_online;
        mod lra_route;
        mod lra_theory;
        mod maxsat;
        mod mbp;
        mod mbqi_model_finder;
        mod nat_induction;
        mod native_cdclt;
        mod nia_linearize;
        mod nia_square;
        mod nia_univariate_cert;
        mod nra;
        mod nra_cell_cert;
        mod nra_clause_cert;
        mod nra_clause_loop;
        mod nra_even_power;
        mod nra_fbbt;
        mod nra_handelman_cert;
        mod nra_monomial_bound_cert;
        mod nra_product_cert;
        mod nra_real_root;
        mod nra_single_cell;
        mod nra_zero_product_cert;
        mod optimize;
        mod pb;
        mod pbls;
        mod pdr;
        mod pdr_lia;
        mod pdr_lra;
        mod preprocess;
        mod qfabv_alethe;
        mod qfabv_elim_alethe;
        mod qfbv_alethe;
        mod qfdt_simp_alethe;
        mod qfufbv_alethe;
        mod qfuflia_alethe;
        mod qinst_egraph;
        mod qinst_session_theory;
        mod quant_affine_growth_cert;
        mod quant_alethe;
        mod quant_bool_model_sat;
        mod quant_bv_alternation_cert;
        mod quant_bv_alternation_search;
        mod quant_bv_conjunctive_cert;
        mod quant_bv_conjunctive_search;
        mod quant_bv_instance_set_cert;
        mod quant_bv_model_sat_cert;
        mod quant_bv_model_sat_search;
        mod quant_bv_paired_exists_cert;
        mod quant_bv_paired_exists_search;
        mod quant_closed_counterexample_cert;
        mod quant_closed_counterexample_search;
        mod quant_counterexample_cover;
        mod quant_eq_partition_cert;
        mod quant_eq_partition_search;
        mod quant_exists_witness;
        mod quant_finite_cert;
        mod quant_fourier_motzkin;
        mod quant_guard_vacuity_cert;
        mod quant_guard_vacuity_search;
        mod quant_guarded_int;
        mod quant_instance_set_cert;
        mod source_fp_evidence;
        // Definitional macro finding and inlining (ADR-2127), behind the
        // `AXEYUM_MACRO_INLINE` lever.
        mod quant_macro_inline;
        mod quant_negated_exists_cert;
        mod quant_negated_exists_search;
        mod quant_nested_xor_cert;
        mod quant_residue_cert;
        mod quant_sat_cert;
        // Certificate DATA for satisfiable quantifiers, held apart from the
        // checkers so `Model` can carry it without depending on them.
        mod quant_sat_certificates;
        mod quant_skolemize;
        mod quant_uf_model_sat_cert;
        mod quant_unsat_universal;
        mod quant_vacuous_exists_counterexample_cert;
        mod quant_vacuous_exists_counterexample_search;
        mod quant_vacuous_universal;
        mod quant_valid_universal;
        mod reconstruct;
        mod records;
        mod regex_reconstruct;
        pub mod route_trace;
        mod set_cardinality;
        mod simplex;
        mod skolem_alethe;
        pub mod smtlib;
        mod solver;
        pub mod span_log;
        mod strategy;
        mod string_length_cert;
        mod string_theory;
        pub mod strings;
        pub mod support_matrix;
        mod symexec;
        mod term_identity;
        mod term_walk;
        mod theory_combination;
        mod theory_interface;
        mod toy_bv_vm;
        pub mod trust;
        mod uf_arith;
        mod uf_fmf;
        mod ufbv_finite;
        mod ufbv_online;
        mod uflia_interface;
        mod uflia_interpolant;
        mod uflia_online;
        mod uflra_interpolant;
        mod uflra_online;
        mod uninterpreted_bv;
        mod word_alethe;
        mod word_reconstruct;
        #[cfg(feature = "z3")]
        mod z3_backend;
    };
}

#[cfg(feature = "full")]
full_modules!();

/// Bench-only re-exports of otherwise crate-private search internals
/// (2026-09-05 micro-benchmarks, see the design review
/// `docs/research/11-design-review/2026-09-05-sat-smt-performance-and-architecture-review.md`
/// §4 item 3).
///
/// `benches/*.rs` is a separate crate and cannot name a `pub(crate)` item or
/// a private (`mod cdclt;`/`mod simplex;`) module path, so `crate::cdclt`'s
/// `CdclT`/`Lit`/`Outcome` and `crate::simplex`'s `Incremental`/`Status`
/// were promoted from `pub(crate)` to `pub` (their containing modules stay
/// crate-private) and are re-exported here. This module — and therefore the
/// only reachable path to any of them from outside the crate — exists solely
/// under the `bench-internals` feature, which is not part of the default or
/// `full` feature sets and implies `full` itself. Not part of the public API:
/// do not depend on this from production code, only from a `[[bench]]`
/// target.
#[cfg(feature = "bench-internals")]
#[doc(hidden)]
pub mod bench_internals {
    pub use crate::cdclt::{CdclT, Lit, Outcome};
    pub use crate::simplex::{Incremental, Rel, Status};
}

/// Boolean, cardinality, and pseudo-Boolean constraint builders.
///
/// This full-profile facade groups existing query-construction helpers without
/// absorbing solver, theory, or optimization entry points. Historical
/// crate-root paths remain source-compatible aliases hidden from root rustdoc.
#[cfg(feature = "full")]
pub mod constraints {
    pub use crate::distinct::distinct;

    /// Boolean cardinality constraints over a term collection.
    pub mod cardinality {
        pub use crate::cardinality::{
            at_least, at_most, at_most_one, between, exactly, exactly_one,
        };
    }

    /// Pseudo-Boolean comparison constraints.
    pub mod pseudo_boolean {
        pub use crate::pb::{pb_eq, pb_ge, pb_gt, pb_le, pb_lt};
    }
}

/// Checkable proof, evidence, and reconstruction APIs.
///
/// This namespace is the canonical documentation home for proof-producing and
/// proof-checking surfaces. The historical crate-root exports remain available
/// as source-compatible aliases, but are hidden from the root documentation so
/// ordinary solver consumers do not have to navigate every certificate and
/// reconstruction entry point.
pub mod proofs {
    pub use crate::proof::{
        UnsatProof, UnsatProofOutcome, export_datatype_unsat_proof, export_qf_abv_unsat_proof,
        export_qf_abv_unsat_proof_within, export_qf_aufbv_unsat_proof,
        export_qf_aufbv_unsat_proof_within, export_qf_bv_unsat_proof,
        export_qf_bv_unsat_proof_with_progress, export_qf_bv_unsat_proof_within,
        export_qf_lia_unsat_proof, export_qf_uf_unsat_proof,
    };

    /// Alethe proof emission and checking.
    #[cfg(feature = "full")]
    pub mod alethe {
        pub use crate::alethe_lra::{
            check_alethe_lra, prove_lia_unsat_alethe, prove_lra_unsat_alethe,
            prove_uflia_opaque_unsat_alethe, prove_uflra_unsat_alethe,
        };
        pub use crate::bitblast_alethe::bitblast_step;
        pub use crate::euf_alethe::prove_qf_uf_unsat_alethe;
        pub use crate::qfabv_alethe::{
            prove_qf_abv_row_diff_alethe_carcara, prove_qf_abv_row_same_alethe_carcara,
            prove_qf_abv_select_congruence_alethe_carcara, prove_qf_abv_unsat_alethe,
        };
        pub use crate::qfabv_elim_alethe::prove_qf_abv_unsat_alethe_via_elimination;
        pub use crate::qfbv_alethe::{
            prove_qf_bv_unsat_alethe, prove_qf_bv_unsat_alethe_ext_compare,
            prove_qf_bv_unsat_alethe_lowered, prove_qf_bv_unsat_alethe_route2,
        };
        pub use crate::qfdt_simp_alethe::{
            prove_qf_dt_distinct_alethe_carcara, prove_qf_dt_injective_alethe_carcara,
            prove_qf_dt_unsat_alethe_via_simplification,
        };
        pub use crate::qfufbv_alethe::prove_qf_ufbv_unsat_alethe;
        pub use crate::qfuflia_alethe::prove_qf_uflia_unsat_alethe;
        pub use crate::quant_alethe::prove_quant_unsat_alethe;
        pub use crate::quant_finite_cert::{
            prove_finite_int_quant_unsat_alethe, prove_finite_int_quant_unsat_uf_alethe,
        };
        pub use crate::skolem_alethe::{SkolemCert, SkolemRecord, prove_skolem_unsat_alethe};
        pub use crate::word_alethe::{
            WORD_CLASH_RULE, WordAletheError, WordClashCertificate, word_conflict_alethe,
        };
    }

    /// End-to-end bit-blast and CNF certification.
    #[cfg(feature = "full")]
    pub mod end_to_end {
        pub use crate::bitblast_miter::{
            BitblastMiterOutcome, EndToEndUnsatOutcome, certify_bitblast_by_miter,
            certify_bitblast_by_miter_within, certify_qf_bv_unsat_end_to_end,
            certify_qf_bv_unsat_end_to_end_within,
        };
    }

    /// Checked evidence production and replay.
    #[cfg(feature = "full")]
    pub mod evidence {
        pub use crate::evidence::{
            BvMiterProof, Evidence, EvidenceCheck, EvidenceReport, EvidenceWithScript,
            LayerVersions, NoCheckReason, ProofOutcome, Provenance, SEMANTICS_VERSION,
            produce_diophantine_evidence, produce_evidence, produce_evidence_minimized,
            produce_evidence_minimized_with_objectives, produce_evidence_smtlib,
            produce_evidence_smtlib_with_script,
            produce_int_quadratic_negative_discriminant_evidence, produce_lra_dpll_evidence,
            produce_lra_evidence, produce_nra_even_power_evidence, produce_nra_evidence,
            produce_nra_sos_evidence, produce_qf_bv_evidence, prove, prove_minimized,
            prove_minimized_with_objectives,
        };
    }

    /// Bit-lowering faithfulness checks.
    #[cfg(feature = "full")]
    pub mod faithfulness {
        pub use crate::faithfulness::{FaithfulnessOutcome, check_qf_bv_faithfulness};
    }

    /// Lean proof reconstruction and kernel-checking entry points.
    #[cfg(feature = "full")]
    pub mod lean {
        pub use crate::int_reconstruct::{
            IntReconstructCtx, is_int_inequality_refutation,
            reconstruct_closed_universal_counterexample_to_lean_module,
            reconstruct_diophantine_proof, reconstruct_diophantine_to_lean_module,
            reconstruct_int_affine_growth_to_lean_module,
            reconstruct_int_euclidean_residue_to_lean_module, reconstruct_int_inequality_proof,
            reconstruct_int_inequality_to_lean_module, reconstruct_int_nested_xor_to_lean_module,
            reconstruct_quantified_counterexample_cover_to_lean_module,
            reconstruct_single_pivot_equality_partition_to_lean_module,
        };
        pub use crate::lex_reconstruct::reconstruct_lex_clash_to_lean_module;
        pub use crate::reconstruct::{
            CONTROL_AXIOM_LEAF, CONTROL_AXIOM_NAME, CONTROL_DISCHARGE_NAME, ControlCarrier,
            EQUALITY_SLOT_BINDERS, EQUALITY_SLOT_LAWS, EqSetoidWitnesses, EqSpecialization,
            EqualitySlot, IntInstantiation, IntRefutation, LeanModuleContent, LraReconstructCtx,
            MAX_LEAN_MODULE_BYTES, OrderedRingRefutation, ProofFragment, RING_LAW_BINDERS,
            RING_SYMBOL_BINDERS, ReconstructCtx, ReconstructError, RingEquality,
            RingInterfaceBinder, RingSignature, RingSignatureReport, RingTelescope,
            SETOID_RING_BINDERS, SIGNATURE_LAWS, SIGNATURE_SYMBOLS, STRUCTURAL_ATTESTATION_MARKER,
            SetoidAdoption, SetoidEq, build_control_carrier, carrier_axioms_of,
            control_carrier_over, declared_assumption_clauses, generalize_over_ordered_ring,
            instantiate_at_int_model, minted_axioms_of, prove_const_shift_lowering_to_lean_module,
            prove_unsat_to_lean, prove_unsat_to_lean_module, prove_unsat_to_lean_theory_module,
            reconstruct_bitblast_step, reconstruct_bv_alternation_counterexample_to_lean_module,
            reconstruct_bv_closed_universal_counterexample_to_lean_module,
            reconstruct_bv_conjunctive_universal_instance_to_lean_module,
            reconstruct_bv_paired_existential_transfer_to_lean_module,
            reconstruct_bv_positive_universal_instance_set_to_lean_module,
            reconstruct_bv_vacuous_exists_universal_counterexample_to_lean_module,
            reconstruct_cnf_intro_rule, reconstruct_const_shift_lowering, reconstruct_eq_step,
            reconstruct_int_farkas_to_lean_module, reconstruct_lra_proof,
            reconstruct_negated_existential_witness_to_lean_module, reconstruct_qf_bv_proof,
            reconstruct_qf_uf_proof, reconstruct_qf_ufbv_proof, reconstruct_quant_unsat_proof,
            reconstruct_resolution_proof, reconstruct_resolution_proof_compact,
            reconstruct_skolem_unsat_proof, reconstruct_sos_proof,
            reconstruct_string_length_to_lean_module, refutation_axiom_footprint,
            refutation_over_int_axioms, render_ordered_ring_module, residual_eq_constants,
            ring_interface_telescope, scan_proof_fragment, specialize_setoid_to_eq,
        };
        pub use crate::regex_reconstruct::reconstruct_regex_emptiness_to_lean_module;
    }
}

/// Checked domain-certificate catalogs.
///
/// These are the canonical paths for specialized certificate structures,
/// validators, and deterministic certificate constructors. Historical
/// crate-root exports remain source-compatible aliases, but are hidden from
/// root documentation. General solver entry points stay at the crate root and
/// are not folded into this catalog.
#[cfg(feature = "full")]
pub mod certificates {
    /// Array and memory certificate families.
    pub mod arrays {
        pub use crate::abv::{
            ArrayElimUnsatCertificate, CrossStoreArrayDisequalityCertificate,
            certify_array_elim_unsat, cross_store_array_disequality_refutation,
        };
        pub use crate::array_axiom::{
            ArrayAxiomKind, ArrayAxiomRefutationCertificate, array_axiom_refutation,
        };
        pub use crate::array_binary_search::{
            BinarySearch16Certificate, binary_search16_refutation,
        };
        pub use crate::array_bv_abs::{
            BvAbstractionRefutationCertificate, bv_abstraction_refutation,
        };
        pub use crate::array_fifo::{
            FifoBc04Certificate, fifo_bc04_refutation, fifo_ia04_sat_model,
        };
        pub use crate::array_finite::{
            BoolArrayReadCollapseCertificate, FiniteArrayExtensionalityCertificate,
            FiniteArrayReadEquality, bool_array_read_collapse_refutation,
            finite_array_extensionality_refutation,
        };
        pub use crate::array_memcpy::{
            TwoByteMemcpyRefutationCertificate, two_byte_memcpy_refutation,
        };
        pub use crate::array_sort2::{
            TwoElementBubbleSortCertificate, TwoElementSelectionSortCertificate,
            two_element_bubble_sort_refutation, two_element_selection_sort_refutation,
        };
        pub use crate::array_write_chain::{
            AlignedWriteChainCommutationCertificate, aligned_write_chain_commutation_refutation,
        };
        pub use crate::array_xor_swap::{
            TwoByteXorSwapRoundtripCertificate, TwoCellXorSwapCertificate,
            two_byte_xor_swap_roundtrip_refutation, two_cell_xor_swap_refutation,
        };
    }

    /// Integer, real, and mixed-arithmetic refutation certificates.
    pub mod arithmetic {
        pub use crate::auto::{BoundedIntBlastCertificate, certify_bounded_int_blast};
        pub use crate::dpll_lia::{
            ArithDpllOutcome, ArithDpllRefutation, ArithLemmaLiteral, certify_arith_dpll_unsat,
        };
        pub use crate::dpll_t::{
            LemmaLiteral, LraDpllOutcome, LraDpllRefutation, certify_lra_dpll_unsat,
        };
        pub use crate::lia_gcd::{
            DiophantineCertificate, Equality, check_diophantine_certificate,
            prove_lia_unsat_by_diophantine, prove_lia_unsat_by_diophantine_certified,
            prove_lia_unsat_by_gcd,
        };
        pub use crate::lra::{FarkasAtom, FarkasCertificate, lra_farkas_certificate};
        pub use crate::nat_induction::prove_by_nat_induction;
        pub use crate::nia_square::{
            IntQuadraticNegativeDiscriminantCertificate,
            check_int_quadratic_negative_discriminant_refutation,
            int_quadratic_negative_discriminant_refutation,
        };
        pub use crate::nia_univariate_cert::{
            IntUnivariateRefutationCertificate, IntUnivariateRefutationReason,
            check_int_univariate_refutation, int_univariate_refutation,
        };
        pub use crate::nra_cell_cert::{
            CellCheckFailure, CellCheckStats, CellCovering, CellReason, CellRefutation, CertAtom,
            CertCmp, CertPoly, check_cell_refutation,
        };
        pub use crate::nra_even_power::{
            NraEvenPowerRefutationCertificate, nra_even_power_refutation,
        };
        pub use crate::nra_handelman_cert::{
            HandelmanAtom, HandelmanCase, HandelmanProduct, HandelmanRefutationCertificate,
            check_handelman_refutation, handelman_refutation,
        };
        pub use crate::nra_monomial_bound_cert::{
            MonomialBound, MonomialBoundRefutationCertificate, RefutedAtom,
            check_monomial_bound_refutation, monomial_bound_refutation,
        };
        pub use crate::nra_product_cert::{
            AtomSign, RealProductRefutationCertificate, check_real_product_refutation,
            real_product_refutation,
        };
        pub use crate::nra_real_root::SosCertificate;
        pub use crate::nra_zero_product_cert::{
            RealZeroProductRefutationCertificate, check_real_zero_product_refutation,
            real_zero_product_refutation,
        };
    }

    /// Exhaustive finite-domain and finite-bit-vector certification.
    pub mod finite_domains {
        pub use crate::bv_forall_nonconstant::{
            BvForallNonconstantKind, BvForallNonconstantRefutationCertificate,
            bv_forall_nonconstant_refutation,
        };
        pub use crate::certify::{
            CertifyOutcome, certify_finite_bv_by_enumeration, certify_qf_bv_by_enumeration,
        };
        pub use crate::ufbv_finite::{
            BoolUfExhaustiveCertificate, FiniteDomainPigeonholeCertificate,
            bool_uf_exhaustive_refutation, finite_domain_pigeonhole_refutation,
        };
    }

    /// Quantifier certificate families and their independent checkers.
    pub mod quantifiers {
        pub use crate::qinst_egraph::{
            GenerationLadderGuard, GroundBudget, GroundBudgetGuard, GroundSessionLevelGuard,
            InstantiationLoopExit, NestedActivationLevelGuard, NestedActivationStats,
            NestedActivationStatsGuard, PositivePathLevelGuard,
            QuantifierClausePropagationCertificate, QuantifierFalseSiblingJustification,
            QuantifierGroundDerivation, QuantifierInstanceCertificate,
            QuantifierPositiveReplacementCertificate, RelevanceCriterion, RelevanceFunnel,
            RelevancePolicy, RelevancePolicyGuard, RoundCeilingGuard, SkolemPrimeGuard,
            TriggerAlternativeCapGuard, check_quantifier_clause_propagation,
            check_quantifier_clause_propagations, check_quantifier_ground_derivation,
            ground_budget, instantiate_forall_via_egraph, last_nested_activation_stats,
            positive_context_registrations, prove_quantified_unsat_via_egraph,
            prove_quantified_unsat_via_egraph_with_instances, relevance_policy,
            skolem_prime_budget, witness_tuples_via_egraph,
        };
        pub use crate::quant_affine_growth_cert::{
            IntAffineGrowthRefutationCertificate, int_affine_growth_refutation,
        };
        pub use crate::quant_bool_model_sat::{
            QUANT_BOOL_BV_MODEL_BINDER_CAP, QUANT_BOOL_BV_MODEL_DEPTH_CAP,
            QUANT_BOOL_BV_MODEL_NODE_CAP, QuantifiedBoolModelSatCertificate,
            QuantifiedBoolModelSatProof, check_quantified_bool_model_sat,
        };
        pub use crate::quant_bv_alternation_cert::{
            BV_ALTERNATION_BINDER_CAP, BV_ALTERNATION_NODE_CAP,
            BvAlternationCounterexampleCertificate, check_bv_alternation_counterexample,
        };
        pub use crate::quant_bv_conjunctive_cert::{
            BV_CONJUNCTIVE_UNIVERSAL_BINDER_CAP, BV_CONJUNCTIVE_UNIVERSAL_NODE_CAP,
            BvConjunctiveUniversalInstanceCertificate, check_bv_conjunctive_universal_instance,
        };
        pub use crate::quant_bv_instance_set_cert::{
            BV_POSITIVE_INSTANCE_SET_CAP, BvPositiveUniversalInstanceSetCertificate,
            BvPositiveUniversalSourceInstance, check_bv_positive_universal_instance_set,
        };
        pub use crate::quant_bv_model_sat_cert::{
            QUANT_BV_MODEL_BINDER_CAP, QUANT_BV_MODEL_DEPTH_CAP, QUANT_BV_MODEL_NODE_CAP,
            QuantifiedBvModelSatCertificate, QuantifiedBvModelSatProof,
            check_quantified_bv_model_sat,
        };
        pub use crate::quant_bv_paired_exists_cert::{
            BV_PAIRED_EXISTS_BINDER_CAP, BV_PAIRED_EXISTS_NODE_CAP,
            BvPairedExistentialTransferCertificate, BvPairedExistentialTransferJustification,
            BvPairedExistentialTransferObligation, check_bv_paired_existential_transfer,
        };
        pub use crate::quant_closed_counterexample_cert::{
            ClosedUniversalCounterexampleCertificate, check_closed_universal_counterexample,
        };
        pub use crate::quant_counterexample_cover::{
            QUANT_COUNTEREXAMPLE_COVER_CASE_CAP, QuantifiedCounterexampleCoverCase,
            QuantifiedCounterexampleCoverCertificate, check_quantified_counterexample_cover,
            quantified_counterexample_cover_refutation,
        };
        pub use crate::quant_eq_partition_cert::{
            EQ_PARTITION_CASE_CAP, EqualityPartitionRefutationCertificate,
            check_equality_partition_refutation,
        };
        pub use crate::quant_finite_cert::{
            GuardedUniversalForm, check_alethe_lra_guarded_inst,
            check_alethe_lra_guarded_inst_against, guarded_universal_form_for_test,
        };
        pub use crate::quant_guard_vacuity_cert::{
            QuantifiedGuardSatCertificate, check_quantified_guard_sat,
        };
        pub use crate::quant_instance_set_cert::{
            PortableBinding, PortableInstance, QuantifierInstanceSetCertificate,
            check_quantifier_instance_set,
        };
        pub use crate::quant_negated_exists_cert::{
            NEGATED_EXISTENTIAL_BINDER_CAP, NEGATED_EXISTENTIAL_NODE_CAP,
            NegatedExistentialWitnessCertificate, check_negated_existential_witness,
        };
        pub use crate::quant_nested_xor_cert::{
            IntNestedXorRefutationCertificate, int_nested_xor_refutation,
        };
        pub use crate::quant_residue_cert::{
            IntEuclideanResidueRefutationCertificate, int_euclidean_residue_refutation,
        };
        pub use crate::quant_sat_cert::{
            AffineSkolemWitness, QuantifiedSkolemSatCertificate, check_quantified_skolem_sat,
        };
        pub use crate::quant_vacuous_exists_counterexample_cert::{
            VACUOUS_EXISTS_COUNTEREXAMPLE_BINDER_CAP, VACUOUS_EXISTS_COUNTEREXAMPLE_NODE_CAP,
            VacuousExistsUniversalCounterexampleCertificate,
            check_vacuous_exists_universal_counterexample,
        };
    }

    /// Small structural refutations over original terms.
    pub mod structural {
        pub use crate::bool_simplify::{
            BoolSimplificationRefutationCertificate, bool_simplification_refutation,
        };
        pub use crate::set_cardinality::{
            SetCardinalityRefutationCertificate, set_cardinality_refutation,
        };
        pub use crate::term_identity::{
            TermIdentityKind, TermIdentityRefutationCertificate, term_identity_refutation,
        };
    }

    /// Checked uninterpreted-function and mixed UF refutations.
    pub mod uninterpreted_functions {
        pub use crate::bool_euf::{
            BoolEufExhaustiveCertificate, BoolEufOnlineCertificate, bool_euf_exhaustive_refutation,
            bool_euf_online_refutation,
        };
        pub use crate::bv_uf_local::{
            BvUfLocalDerivedEquality, BvUfLocalRefutationCertificate, BvUfLocalRefutationKind,
            bv_uf_local_refutation,
        };
        pub use crate::euf::{AckermannUnsatCertificate, certify_ackermann_unsat};
        pub use crate::uf_arith::{UfArithCongruenceCertificate, uf_arith_congruence_refutation};
    }
}

/// Theory contracts and direct decision procedures.
///
/// This full-profile facade groups theory-specific state and entry points while
/// leaving cross-cutting auto-dispatch, SMT-LIB, optimization, symbolic
/// execution, proof, and certificate APIs in their own domains. Historical
/// crate-root paths remain source-compatible aliases hidden from root rustdoc.
#[cfg(feature = "full")]
pub mod theories {
    /// Array decision procedures.
    pub mod arrays {
        pub use crate::abv::{
            check_qf_abv_lazy, check_qf_abv_lazy_row, check_qf_abv_lazy_row_warm,
            check_qf_ax_declared_sort_lazy_row, check_with_array_elimination,
        };
    }

    /// Integer, real, and nonlinear arithmetic procedures.
    pub mod arithmetic {
        pub use crate::dpll_lia::{check_with_arith_dpll, check_with_lia_dpll};
        pub use crate::dpll_t::check_with_lra_dpll;
        // ADR-2132. Exported so the transition fixture can run all three arms of
        // `AXEYUM_LRA_WARM_CUBE` in ONE process: the lever is memoised per
        // process, so a fixture that read the environment could assert each arm
        // only against a verdict written into its own source, never against the
        // other arms. The production caller is `check_with_lra_dpll_within`.
        pub use crate::dpll_t::{WarmCubeMode, check_with_lra_dpll_within_mode};
        pub use crate::lia::{DEFAULT_INT_WIDTH, check_with_int_blasting};
        pub use crate::lia_online::{LiaTheory, check_qf_lia_online};
        pub use crate::lia_theory::check_qf_lia_online_cdclt;
        pub use crate::lra::{
            check_with_lia_simplex, check_with_lra, check_with_lra_simplex, lra_unsat_core,
        };
        pub use crate::lra_online::{LraOnlineLevers, LraTheory, check_qf_lra_online};
        // ADR-2146 / ADR-2147. Exported for the same reason as `WarmCubeMode`
        // above: both levers are memoised per process, and the fixture that
        // proves the OFF arm is the shipped route and the ON arm decides what
        // it claims needs every arm in ONE process.
        pub use crate::lra_theory::{
            check_qf_lra_online_cdclt, check_qf_lra_online_cdclt_with_levers,
        };
        pub use crate::nra::check_with_nra;
    }

    /// Datatype, enum, and record procedures and descriptors.
    pub mod datatypes {
        pub use crate::datatype_acyclicity::prove_datatype_unsat_structurally;
        pub use crate::datatype_elim::check_with_datatype_elimination;
        pub use crate::datatype_native::DatatypeArrayElementGuard;
        pub use crate::datatype_native::NestedFieldExpansionGuard;
        pub use crate::datatype_native::check_with_datatype_native;
        pub use crate::enums::{EnumError, EnumSort, EnumVar};
        pub use crate::records::{RecordError, RecordSort};
    }

    /// Quantifier decision procedures.
    pub mod quantifiers {
        pub use crate::auto::{
            check_with_quantifiers, prove_unsat_by_ematching, prove_unsat_by_instantiation,
            prove_unsat_by_mbqi,
        };
    }

    /// String-theory decision procedures.
    pub mod strings {
        pub use crate::string_length_cert::{
            FactRef, LengthLemma, StringLengthRefutationCertificate,
            check_string_length_refutation, string_length_refutation,
        };
        pub use crate::string_theory::{
            check_qf_s_online_cdclt, check_qf_s_online_cdclt_with_memberships, check_qf_slia_length,
        };
    }

    /// Uninterpreted-function state and direct EUF procedures.
    pub mod uninterpreted_functions {
        pub use crate::euf::{
            DECLARED_SORT_CEGAR_PAIRS_TERMINAL_RUNG, check_qf_ufbv_lazy,
            check_qf_ufbv_lazy_with_pair_bound, check_with_function_elimination,
        };
        pub use crate::euf_egraph::{
            EufConflict, EufOnlineAtomPolicy, EufOnlineAtomPolicyGuard, EufOnlineAtomStats,
            EufOnlineAtomStatsGuard, EufTheory, check_qf_uf, check_qf_uf_online_cdclt,
            check_qf_uf_with_config, euf_online_atom_policy, last_euf_online_atom_stats,
            prove_unsat_by_congruence, prove_unsat_lazy, prove_unsat_qf_uf_online,
            solve_qf_uf_online,
        };
    }

    /// Shared contracts and combined-theory procedures.
    pub mod combination {
        pub use crate::aufbv::check_with_arrays_and_functions;
        pub use crate::combined::check_with_all_theories;
        pub use crate::euf::{check_with_uf_arithmetic, check_with_uf_arithmetic_lazy};
        pub use crate::theory_combination::{
            InterfaceStatus, classify_interface_equalities, combination_conflict, interface_th_eqs,
            propose_interface_equalities, shared_terms,
        };
        pub use crate::theory_interface::{
            ExplanationId, FinalCheckOutcome, PropagationQueue, TheoryExplanation, TheoryLit,
            TheoryProp, TheorySolver,
        };
        pub use crate::ufbv_online::{check_qf_aufbv_online_cdclt, check_qf_ufbv_online_cdclt};
        pub use crate::uflia_online::check_qf_uflia_online;
        pub use crate::uflra_online::check_qf_uflra_online;
    }

    /// Stage/counter attribution for the generic CDCL(T) driver
    /// (`crate::cdclt::CdclT`), shared by every arithmetic/EUF/string/combined
    /// theory route above — the counterpart to
    /// [`crate::layers::BvLayerStats`] for the pure bit-blast pipeline. Off by
    /// default (each `CdclT::new` reads no clock beyond the deadline check
    /// unless a `TheoryLayerStatsGuard` is active): see `TheoryLayerStatsGuard::enable`.
    pub mod cdclt_diagnostics {
        pub use crate::cdclt::{TheoryLayerStatsGuard, last_theory_layer_stats};
        pub use crate::layers::TheoryLayerStats;
    }
}

/// Verification, reachability, and symbolic-execution APIs.
///
/// This full-profile facade groups transition-system and application-facing
/// analysis contracts without treating them as solver theories or proof-format
/// APIs. Historical crate-root paths remain source-compatible aliases hidden
/// from root rustdoc.
#[cfg(feature = "full")]
pub mod verification {
    /// Bounded model checking and k-induction over transition systems.
    pub mod transition_systems {
        pub use crate::bmc::{
            BmcOutcome, CertifiedSafetyOutcome, SafetyCertificate, SafetyOutcome, TransitionSystem,
            bounded_model_check, bounded_model_check_with_memory, certify_safety_k_induction,
            prove_safety_k_induction, prove_safety_k_induction_with_memory,
        };
    }

    /// Constrained-Horn-clause systems and solving.
    pub mod horn {
        pub use crate::horn::{HornClause, HornModel, HornOutcome, HornSystem, solve_horn};
    }

    /// Interpolation-based model checking.
    pub mod imc {
        pub use crate::imc::{ImcOutcome, prove_safety_imc};
        pub use crate::imc_lia::{ImcLiaOutcome, prove_safety_imc_lia};
        pub use crate::imc_lra::{ImcLraOutcome, prove_safety_imc_lra};
    }

    /// Property-directed reachability and checked safety certificates.
    pub mod pdr {
        pub use crate::pdr::{
            CertifiedPdrOutcome, ChcSafetyCertificate, PdrOutcome, prove_safety_pdr,
            prove_safety_pdr_certified,
        };
        pub use crate::pdr_lia::{PdrLiaOutcome, prove_safety_pdr_lia};
        pub use crate::pdr_lra::{PdrLraOutcome, prove_safety_pdr_lra};
    }

    /// Path exploration and symbolic-memory contracts.
    pub mod symbolic_execution {
        pub use crate::symexec::{
            Branch, CfgCheckedOutcome, CfgCheckedReached, CfgConcreteMismatch, CfgExploreConfig,
            CfgExploreOutcome, CfgReached, CfgStep, PathStatus, SymbolicExecutor, SymbolicMemory,
            SymbolicMemoryWrite,
        };
    }

    /// Tiny-BV reference VM, reachability, coverage, and witness reports.
    pub mod toy_bv_vm {
        pub use crate::toy_bv_vm::{
            TinyBvBasicBlock, TinyBvCfgEdge, TinyBvCfgEdgeKind, TinyBvConcreteOutcome,
            TinyBvConcreteStep, TinyBvConcreteTrace, TinyBvCoverageReport,
            TinyBvEdgeCoverageReport, TinyBvEdgeTestGenerationReport, TinyBvExploreOutcome,
            TinyBvInsn, TinyBvProgram, TinyBvReachabilityReport, TinyBvReachabilityStatus,
            TinyBvSafetyReport, TinyBvSafetyStatus, TinyBvState, TinyBvTestCase,
            TinyBvTestGenerationReport, TinyBvTraceBlockStep, TinyBvTraceEdgeStep,
            TinyBvTraceReport, TinyBvTraceSourceStep, TinyBvWitness,
        };
    }
}

/// Objective optimization and model-minimization APIs.
///
/// This full-profile facade groups replay-checked objective operations while
/// leaving SAT decision backends and SMT-LIB text commands in their respective
/// domains. Historical crate-root paths remain source-compatible aliases hidden
/// from root rustdoc.
#[cfg(feature = "full")]
pub mod optimization {
    /// Deterministic replay-checked model minimization.
    pub mod models {
        pub use crate::counterexample::{
            ModelMinimizeObjective, ModelMinimizeOutcome, minimize_model,
            minimize_model_objectives, minimize_model_objectives_with_config,
            minimize_model_with_config,
        };
    }

    /// `MaxSAT` and weighted-MaxSAT optimization.
    pub mod maxsat {
        pub use crate::maxsat::{
            MaxSatOutcome, max_satisfiable, max_satisfiable_model, max_satisfiable_weighted,
            max_satisfiable_weighted_model,
        };
    }

    /// Scalar, lexicographic, box, and Pareto objective optimization.
    pub mod objectives {
        pub use crate::optimize::{
            BvLexObjective, LexObjective, LexOutcome, OptOutcome, ParetoOutcome, maximize_bv,
            maximize_bv_signed, maximize_bv_signed_with_config, maximize_bv_with_config,
            maximize_lia, maximize_lia_with_config, minimize_bv, minimize_bv_signed,
            minimize_bv_signed_with_config, minimize_bv_with_config, minimize_lia,
            minimize_lia_with_config, optimize_bv_box, optimize_bv_box_with_config,
            optimize_bv_lexicographic, optimize_bv_lexicographic_with_config, optimize_bv_pareto,
            optimize_bv_pareto_with_config, optimize_lia_box, optimize_lia_box_with_config,
            optimize_lia_lexicographic, optimize_lia_lexicographic_with_config,
            optimize_lia_pareto, optimize_lia_pareto_with_config,
        };
    }
}

/// Interpolant construction and checked interpolation certificates.
///
/// This full-profile facade groups already-public interpolant contracts by
/// logic while leaving model-based projection and verification algorithms in
/// their own domains. Historical crate-root paths remain source-compatible
/// aliases hidden from root rustdoc.
#[cfg(feature = "full")]
pub mod interpolation {
    pub use crate::interpolant::{DispatchedInterpolant, InterpolantCertificate};
    pub use crate::solver::InterpolantOutcome;

    /// `QF_BV` interpolants and checked certificates.
    pub mod bitvectors {
        pub use crate::bv_interpolant::{
            QfBvInterpolantCertificate, qf_bv_interpolant, qf_bv_interpolant_certified,
        };
    }

    /// `QF_UF` interpolants and checked certificates.
    pub mod uninterpreted_functions {
        pub use crate::euf_interpolant::{
            QfUfInterpolantCertificate, qf_uf_interpolant, qf_uf_interpolant_certified,
        };
    }

    /// Linear-integer interpolants, certificates, and CNF construction.
    pub mod linear_integer {
        pub use crate::lia_interpolant::{
            LiaInterpolantCertificate, lia_interpolant, lia_interpolant_certified,
        };
        pub use crate::lia_interpolant_cnf::lia_interpolant_cnf;
    }

    /// Linear-real interpolants, certificates, and CNF construction.
    pub mod linear_real {
        pub use crate::interpolant::{
            LraInterpolantCertificate, lra_interpolant, lra_interpolant_certified,
        };
        pub use crate::lra_interpolant_cnf::lra_interpolant_cnf;
    }

    /// Combined UF and linear-integer interpolants.
    pub mod uflia {
        pub use crate::uflia_interpolant::{
            UfliaInterpolantCertificate, uflia_interpolant, uflia_interpolant_certified,
        };
    }

    /// Combined UF and linear-real interpolants.
    pub mod uflra {
        pub use crate::uflra_interpolant::{
            UflraInterpolantCertificate, uflra_interpolant, uflra_interpolant_certified,
        };
    }
}

/// Floating-point builders, available with the default `full` profile.
#[cfg(feature = "full")]
pub use axeyum_fp as fp;

pub use axeyum_cnf::IncrementalCnfStats;
pub use backend::{
    BitLoweringMode, Capabilities, CheckProgress, CheckResult, DEFAULT_CANONICAL_CACHE,
    DEFAULT_MODEL_PREFERENCE, DEFAULT_MODEL_PREFERENCE_PHASE, DEFAULT_WARM_KEEP_TRAIL,
    ModelPreference, ProofProgress, SolveStats, SolverBackend, SolverConfig, SolverError,
    UnknownKind, UnknownReason,
};
pub use config_registry::{
    Basis, ConfigEntry, ConfigTraceGuard, ConfigTraceMirror, DATED_FLOOR, Dependency, EXEMPT,
    GOVERNED_FILES, Justification, OnExceed, Protects, REGISTRY, SILENT_UNATTRIBUTED,
    SILENT_UNATTRIBUTED_MAX, SILENT_UNINSTRUMENTED, Signal, active_env_overrides,
    config_trace_line, consulted, crossings, dated_count, digest, live_config_trace_line,
    note_consulted, note_crossed, undated_count,
};
pub use incremental::{
    AssumptionOutcome, CanonicalConstraintCachePolicy, CanonicalConstraintCacheStats,
    IncrementalBvSolver, IncrementalBvStats, IncrementalModelLiftStats, IncrementalSolver,
    ReplayCheckedSatCachePolicy, ReplayCheckedSatCacheStats,
};
pub use layers::{
    BvLayerStats, BvLayerStatsGuard, BvStage, BvStageMirror, LiveBvReading,
    last_bv_backend_counters, last_bv_layer_stats, live_bv_layer_stats,
};
pub use lazy_smt_counters::{
    LazySmtCounters,
    LazySmtCountersGuard,
    LazySmtCountersMirror,
    LazySmtLoop,
    LazySmtReading,
    // ADR-2132: the transition fixture asserts on the LABEL this renders, so the
    // type has to be nameable outside the crate. `warm_cube_build` has always
    // been a public field of a public struct; only its type was unreachable.
    WarmCubeBuild,
    last_lazy_smt_counters,
    live_lazy_smt_counters,
};
pub use live_instruments::{
    LiveInstruments, LiveInstrumentsGuard, LiveSample, Sampled,
    install as install_live_instruments, instrument, publish_live,
};
pub use model::Model;
pub use phase_breadcrumb::{
    PhaseBreadcrumb, PhaseSnapshot, arm as arm_phase_breadcrumb, enter as enter_phase,
    install as install_phase_breadcrumb, live_phase,
};
#[doc(hidden)]
pub use proof::{
    CheckBudget, CheckingProgress, UnsatProof, UnsatProofOutcome, export_datatype_unsat_proof,
    export_qf_abv_unsat_proof, export_qf_abv_unsat_proof_within, export_qf_aufbv_unsat_proof,
    export_qf_aufbv_unsat_proof_within, export_qf_bv_unsat_proof,
    export_qf_bv_unsat_proof_with_progress, export_qf_bv_unsat_proof_within,
    export_qf_lia_unsat_proof, export_qf_uf_unsat_proof,
};
pub use sat_bv_backend::SatBvBackend;

#[cfg(feature = "full")]
macro_rules! full_exports {
    () => {
        pub use abduct::{MAX_CANDIDATES, abduct};
        pub use abv::{AbvStats, AbvStatsGuard, last_abv_stats};
        #[doc(hidden)]
        pub use abv::{
            ArrayElimUnsatCertificate, CrossStoreArrayDisequalityCertificate,
            certify_array_elim_unsat, cross_store_array_disequality_refutation,
        };
        pub use abv::{RowCegarWarmth, RowCegarWarmthGuard, last_row_cegar_warmth};
        #[doc(hidden)]
        pub use abv::{
            check_qf_abv_lazy, check_qf_abv_lazy_row, check_qf_abv_lazy_row_warm,
            check_qf_ax_declared_sort_lazy_row, check_with_array_elimination,
        };
        #[doc(hidden)]
        pub use alethe_lra::{
            check_alethe_lra, prove_lia_unsat_alethe, prove_lra_unsat_alethe,
            prove_uflia_opaque_unsat_alethe, prove_uflra_unsat_alethe,
        };
        #[doc(hidden)]
        pub use array_axiom::{
            ArrayAxiomKind, ArrayAxiomRefutationCertificate, array_axiom_refutation,
        };
        #[doc(hidden)]
        pub use array_binary_search::{BinarySearch16Certificate, binary_search16_refutation};
        #[doc(hidden)]
        pub use array_bv_abs::{BvAbstractionRefutationCertificate, bv_abstraction_refutation};
        #[doc(hidden)]
        pub use array_fifo::{FifoBc04Certificate, fifo_bc04_refutation, fifo_ia04_sat_model};
        #[doc(hidden)]
        pub use array_finite::{
            BoolArrayReadCollapseCertificate, FiniteArrayExtensionalityCertificate,
            FiniteArrayReadEquality, bool_array_read_collapse_refutation,
            finite_array_extensionality_refutation,
        };
        #[doc(hidden)]
        pub use array_memcpy::{TwoByteMemcpyRefutationCertificate, two_byte_memcpy_refutation};
        #[doc(hidden)]
        pub use array_sort2::{
            TwoElementBubbleSortCertificate, TwoElementSelectionSortCertificate,
            two_element_bubble_sort_refutation, two_element_selection_sort_refutation,
        };
        #[doc(hidden)]
        pub use array_write_chain::{
            AlignedWriteChainCommutationCertificate, aligned_write_chain_commutation_refutation,
        };
        #[doc(hidden)]
        pub use array_xor_swap::{
            TwoByteXorSwapRoundtripCertificate, TwoCellXorSwapCertificate,
            two_byte_xor_swap_roundtrip_refutation, two_cell_xor_swap_refutation,
        };
        #[doc(hidden)]
        pub use aufbv::check_with_arrays_and_functions;
        pub use auto::{AbvOnlineReservePolicy, AbvOnlineReservePolicyGuard};
        #[doc(hidden)]
        pub use auto::{BoundedIntBlastCertificate, certify_bounded_int_blast};
        pub use auto::{DatatypeNativeRefusalPolicy, DatatypeNativeRefusalPolicyGuard};
        pub use auto::{
            IntLinearPortfolioWorkersGuard, check_auto, check_auto_explained, solve, unsat_core,
        };
        pub use auto::{
            QinstEgraphRetryShareGuard, last_qinst_egraph_retry_budget,
            reset_last_qinst_egraph_retry_budget,
        };
        pub use auto::{QuantEgraphReservePolicy, QuantEgraphReservePolicyGuard};
        pub use auto::{QuantValidUniversalReservePolicy, QuantValidUniversalReservePolicyGuard};
        pub use auto::{
            UfArithOverboundPolicy, UfArithOverboundPolicyGuard, UfArithOverboundStats,
            UfArithOverboundStatsGuard, last_uf_arith_overbound_stats,
        };
        #[doc(hidden)]
        pub use auto::{
            check_with_quantifiers, prove_unsat_by_ematching, prove_unsat_by_instantiation,
            prove_unsat_by_mbqi,
        };
        #[doc(hidden)]
        pub use bitblast_alethe::bitblast_step;
        #[doc(hidden)]
        pub use bitblast_miter::{
            BitblastMiterOutcome, EndToEndUnsatOutcome, certify_bitblast_by_miter,
            certify_bitblast_by_miter_within, certify_qf_bv_unsat_end_to_end,
            certify_qf_bv_unsat_end_to_end_within,
        };
        #[doc(hidden)]
        pub use bmc::{
            BmcOutcome, CertifiedSafetyOutcome, SafetyCertificate, SafetyOutcome, TransitionSystem,
            bounded_model_check, bounded_model_check_with_memory, certify_safety_k_induction,
            prove_safety_k_induction, prove_safety_k_induction_with_memory,
        };
        #[doc(hidden)]
        pub use bool_euf::{
            BoolEufExhaustiveCertificate, BoolEufOnlineCertificate, bool_euf_exhaustive_refutation,
            bool_euf_online_refutation,
        };
        #[doc(hidden)]
        pub use bool_simplify::{
            BoolSimplificationRefutationCertificate, bool_simplification_refutation,
        };
        #[doc(hidden)]
        pub use bv_forall_nonconstant::{
            BvForallNonconstantKind, BvForallNonconstantRefutationCertificate,
            bv_forall_nonconstant_refutation,
        };
        #[doc(hidden)]
        pub use bv_interpolant::{
            QfBvInterpolantCertificate, qf_bv_interpolant, qf_bv_interpolant_certified,
        };
        #[doc(hidden)]
        pub use bv_uf_local::{
            BvUfLocalDerivedEquality, BvUfLocalRefutationCertificate, BvUfLocalRefutationKind,
            bv_uf_local_refutation,
        };
        #[doc(hidden)]
        pub use cardinality::{at_least, at_most, at_most_one, between, exactly, exactly_one};
        #[doc(hidden)]
        pub use cas_certificate::{
            AtomMonomial, AtomPoly, check_cas_ideal_certificate, check_cas_identity_certificate,
            check_cas_int_units_certificate, expand as cas_expand,
        };
        #[doc(hidden)]
        pub use cas_poly::{
            CasHypothesisKind, CasIdealCertificate, CasIdealEntry, CasIdentityCertificate,
            CasIntBound, CasIntUnitsCertificate, CasIntUnitsKind, CasOutcome, cas_ideal_refutation,
            cas_identity_refutation, cas_int_units_refutation,
        };
        #[doc(hidden)]
        pub use certify::{
            CertifyOutcome, certify_finite_bv_by_enumeration, certify_qf_bv_by_enumeration,
        };
        #[doc(hidden)]
        pub use combined::check_with_all_theories;
        #[doc(hidden)]
        pub use combined_theory::{
            IncrementalDecision, PropagationReport, combined_incremental_structure,
            combined_incremental_vs_check, combined_theory_propagations,
            combined_vs_cold_conjunction,
        };
        #[doc(hidden)]
        pub use combined_theory_lia::{
            IncrementalDecision as IncrementalDecisionLia, combined_incremental_lia_structure,
            combined_incremental_lia_vs_check, combined_lia_vs_cold_conjunction,
            combined_theory_lia_propagations,
        };
        #[doc(hidden)]
        pub use counterexample::{
            ModelMinimizeObjective, ModelMinimizeOutcome, minimize_model,
            minimize_model_objectives, minimize_model_objectives_with_config,
            minimize_model_with_config,
        };
        #[doc(hidden)]
        pub use datatype_acyclicity::prove_datatype_unsat_structurally;
        #[doc(hidden)]
        pub use datatype_elim::check_with_datatype_elimination;
        #[doc(hidden)]
        pub use datatype_native::DatatypeArrayElementGuard;
        #[doc(hidden)]
        pub use datatype_native::NestedFieldExpansionGuard;
        #[doc(hidden)]
        pub use datatype_native::check_with_datatype_native;
        #[doc(hidden)]
        pub use distinct::distinct;
        #[doc(hidden)]
        pub use dl_online::{DlOnlineStatsGuard, last_dl_online_stats, try_check_qf_dl};
        #[doc(hidden)]
        pub use dpll_lia::{
            ArithDpllOutcome, ArithDpllRefutation, ArithLemmaLiteral, certify_arith_dpll_unsat,
        };
        #[doc(hidden)]
        pub use dpll_lia::{check_with_arith_dpll, check_with_lia_dpll};
        #[doc(hidden)]
        pub use dpll_t::check_with_lra_dpll;
        #[doc(hidden)]
        pub use dpll_t::{LemmaLiteral, LraDpllOutcome, LraDpllRefutation, certify_lra_dpll_unsat};
        #[doc(hidden)]
        pub use dpll_t::{WarmCubeMode, check_with_lra_dpll_within_mode};
        #[doc(hidden)]
        pub use enums::{EnumError, EnumSort, EnumVar};
        #[doc(hidden)]
        pub use euf::{AckermannUnsatCertificate, certify_ackermann_unsat};
        #[doc(hidden)]
        pub use euf::{
            check_qf_ufbv_lazy, check_with_function_elimination, check_with_uf_arithmetic,
            check_with_uf_arithmetic_lazy,
        };
        #[doc(hidden)]
        pub use euf_alethe::prove_qf_uf_unsat_alethe;
        #[doc(hidden)]
        pub use euf_egraph::{
            EufConflict, EufOnlineAtomPolicy, EufOnlineAtomPolicyGuard, EufOnlineAtomStats,
            EufOnlineAtomStatsGuard, EufTheory, check_qf_uf, check_qf_uf_online_cdclt,
            check_qf_uf_with_config, euf_online_atom_policy, last_euf_online_atom_stats,
            prove_unsat_by_congruence, prove_unsat_lazy, prove_unsat_qf_uf_online,
            solve_qf_uf_online,
        };
        #[doc(hidden)]
        pub use euf_interpolant::{
            QfUfInterpolantCertificate, qf_uf_interpolant, qf_uf_interpolant_certified,
        };
        #[doc(hidden)]
        pub use evidence::{
            BvMiterProof, Evidence, EvidenceCheck, EvidenceReport, EvidenceWithScript,
            LayerVersions, NoCheckReason, ProofOutcome, Provenance, SEMANTICS_VERSION,
            produce_diophantine_evidence, produce_evidence, produce_evidence_minimized,
            produce_evidence_minimized_with_objectives, produce_evidence_smtlib,
            produce_evidence_smtlib_with_script,
            produce_int_quadratic_negative_discriminant_evidence, produce_lra_dpll_evidence,
            produce_lra_evidence, produce_nra_even_power_evidence, produce_nra_evidence,
            produce_nra_sos_evidence, produce_qf_bv_evidence, prove, prove_minimized,
            prove_minimized_with_objectives,
        };
        #[doc(hidden)]
        pub use faithfulness::{FaithfulnessOutcome, check_qf_bv_faithfulness};
        pub use fp::FloatFormat;
        #[doc(hidden)]
        pub use horn::{HornClause, HornModel, HornOutcome, HornSystem, solve_horn};
        pub use hypothesis_min::{
            Consistency, DEFAULT_MAX_PROBES, DEFAULT_MAX_SUBSET_SIZE, DEFAULT_PROBE_BUDGET,
            MinimizeConfig, MinimizeOutcome, minimize_hypotheses, split_goal_and_minimize,
        };
        #[doc(hidden)]
        pub use imc::{ImcOutcome, prove_safety_imc};
        #[doc(hidden)]
        pub use imc_lia::{ImcLiaOutcome, prove_safety_imc_lia};
        #[doc(hidden)]
        pub use imc_lra::{ImcLraOutcome, prove_safety_imc_lra};
        #[doc(hidden)]
        pub use int_reconstruct::{
            IntReconstructCtx, is_int_inequality_refutation,
            reconstruct_closed_universal_counterexample_to_lean_module,
            reconstruct_diophantine_proof, reconstruct_diophantine_to_lean_module,
            reconstruct_int_affine_growth_to_lean_module,
            reconstruct_int_euclidean_residue_to_lean_module, reconstruct_int_inequality_proof,
            reconstruct_int_inequality_to_lean_module, reconstruct_int_nested_xor_to_lean_module,
            reconstruct_quantified_counterexample_cover_to_lean_module,
            reconstruct_single_pivot_equality_partition_to_lean_module,
        };
        #[doc(hidden)]
        pub use interpolant::{
            DispatchedInterpolant, InterpolantCertificate, LraInterpolantCertificate,
            lra_interpolant, lra_interpolant_certified,
        };
        pub use lazy_bv::{
            LazyBvBackend, LazyBvOutcome, check_lazy_bv_abstraction, check_lazy_bv_abstraction_ro,
            solve_lazy_bv_abstraction,
        };
        #[doc(hidden)]
        pub use lex_reconstruct::reconstruct_lex_clash_to_lean_module;
        #[doc(hidden)]
        pub use lia::{DEFAULT_INT_WIDTH, check_with_int_blasting};
        #[doc(hidden)]
        pub use lia_counters::{
            GroupReading, LiaCounterGroup, LiaCounterPolicy, LiaCounterPolicyBits, LiaCounters,
            LiaCountersGuard, LiaCountersMirror, WarmAssembly, last_lia_counters,
            live_lia_counters,
        };
        #[doc(hidden)]
        pub use lia_gcd::{
            DiophantineCertificate, Equality, check_diophantine_certificate,
            prove_lia_unsat_by_diophantine, prove_lia_unsat_by_diophantine_certified,
            prove_lia_unsat_by_gcd,
        };
        #[doc(hidden)]
        pub use lia_interpolant::{
            LiaInterpolantCertificate, lia_interpolant, lia_interpolant_certified,
        };
        #[doc(hidden)]
        pub use lia_interpolant_cnf::lia_interpolant_cnf;
        #[doc(hidden)]
        pub use lia_online::{LiaTheory, check_qf_lia_online};
        #[doc(hidden)]
        pub use lia_theory::check_qf_lia_online_cdclt;
        #[doc(hidden)]
        pub use lra::warm::{LiaWarmPolicy, WarmLiaDecider, ambient_lia_warm_policy};
        #[doc(hidden)]
        pub use lra::{FarkasAtom, FarkasCertificate, lra_farkas_certificate};
        #[doc(hidden)]
        pub use lra::{
            check_with_lia_simplex, check_with_lra, check_with_lra_simplex, lra_unsat_core,
        };
        #[doc(hidden)]
        pub use lra_interpolant_cnf::lra_interpolant_cnf;
        #[doc(hidden)]
        pub use lra_online::{LraTheory, check_qf_lra_online};
        #[doc(hidden)]
        pub use lra_theory::check_qf_lra_online_cdclt;
        #[doc(hidden)]
        pub use maxsat::{
            MaxSatOutcome, max_satisfiable, max_satisfiable_model, max_satisfiable_weighted,
            max_satisfiable_weighted_model,
        };
        pub use mbp::{mbp_lia, mbp_lra};
        #[doc(hidden)]
        pub use nat_induction::prove_by_nat_induction;
        pub use native_cdclt::{EngineCountersMirror, live_theory_layer_stats};
        #[doc(hidden)]
        pub use nra::check_with_nra;
        #[doc(hidden)]
        pub use nra_even_power::{NraEvenPowerRefutationCertificate, nra_even_power_refutation};
        pub use nra_fbbt::{NraDerivedBoundCoverage, nra_derived_bound_coverage};
        #[doc(hidden)]
        pub use nra_real_root::SosCertificate;
        #[doc(hidden)]
        pub use optimize::{
            BvLexObjective, LexObjective, LexOutcome, OptOutcome, ParetoOutcome, maximize_bv,
            maximize_bv_signed, maximize_bv_signed_with_config, maximize_bv_with_config,
            maximize_lia, maximize_lia_with_config, minimize_bv, minimize_bv_signed,
            minimize_bv_signed_with_config, minimize_bv_with_config, minimize_lia,
            minimize_lia_with_config, optimize_bv_box, optimize_bv_box_with_config,
            optimize_bv_lexicographic, optimize_bv_lexicographic_with_config, optimize_bv_pareto,
            optimize_bv_pareto_with_config, optimize_lia_box, optimize_lia_box_with_config,
            optimize_lia_lexicographic, optimize_lia_lexicographic_with_config,
            optimize_lia_pareto, optimize_lia_pareto_with_config,
        };
        #[doc(hidden)]
        pub use pb::{pb_eq, pb_ge, pb_gt, pb_le, pb_lt};
        pub use pbls::{LocalSearchOutcome, PblsBackend, solve_local_search};
        #[doc(hidden)]
        pub use pdr::{
            CertifiedPdrOutcome, ChcSafetyCertificate, PdrOutcome, prove_safety_pdr,
            prove_safety_pdr_certified,
        };
        #[doc(hidden)]
        pub use pdr_lia::{PdrLiaOutcome, prove_safety_pdr_lia};
        #[doc(hidden)]
        pub use pdr_lra::{PdrLraOutcome, prove_safety_pdr_lra};
        pub use portfolio::groups_run as portfolio_groups_run;
        pub use preprocess::check_with_preprocessing;
        #[doc(hidden)]
        pub use qfabv_alethe::{
            prove_qf_abv_row_diff_alethe_carcara, prove_qf_abv_row_same_alethe_carcara,
            prove_qf_abv_select_congruence_alethe_carcara, prove_qf_abv_unsat_alethe,
        };
        #[doc(hidden)]
        pub use qfabv_elim_alethe::prove_qf_abv_unsat_alethe_via_elimination;
        #[doc(hidden)]
        pub use qfbv_alethe::{
            prove_qf_bv_unsat_alethe, prove_qf_bv_unsat_alethe_ext_compare,
            prove_qf_bv_unsat_alethe_lowered, prove_qf_bv_unsat_alethe_route2,
        };
        #[doc(hidden)]
        pub use qfdt_simp_alethe::{
            prove_qf_dt_distinct_alethe_carcara, prove_qf_dt_injective_alethe_carcara,
            prove_qf_dt_unsat_alethe_via_simplification,
        };
        #[doc(hidden)]
        pub use qfufbv_alethe::prove_qf_ufbv_unsat_alethe;
        #[doc(hidden)]
        pub use qfuflia_alethe::prove_qf_uflia_unsat_alethe;
        #[doc(hidden)]
        pub use qinst_egraph::{
            GenerationLadderGuard, GroundBudget, GroundBudgetGuard, GroundSessionLevelGuard,
            InstantiationLoopExit, NestedActivationLevelGuard, NestedActivationStats,
            NestedActivationStatsGuard, PositivePathLevelGuard,
            QuantifierClausePropagationCertificate, QuantifierFalseSiblingJustification,
            QuantifierGroundDerivation, QuantifierInstanceCertificate,
            QuantifierPositiveReplacementCertificate, RelevanceCriterion, RelevanceFunnel,
            RelevancePolicy, RelevancePolicyGuard, RoundCeilingGuard, SkolemPrimeGuard,
            TriggerAlternativeCapGuard, check_quantifier_clause_propagation,
            check_quantifier_clause_propagations, check_quantifier_ground_derivation,
            ground_budget, instantiate_forall_via_egraph, last_nested_activation_stats,
            positive_context_registrations, prove_quantified_unsat_via_egraph,
            prove_quantified_unsat_via_egraph_with_instances, relevance_policy,
            skolem_prime_budget, witness_tuples_via_egraph,
        };
        #[doc(hidden)]
        pub use quant_affine_growth_cert::{
            IntAffineGrowthRefutationCertificate, int_affine_growth_refutation,
        };
        #[doc(hidden)]
        pub use quant_alethe::prove_quant_unsat_alethe;
        #[doc(hidden)]
        pub use quant_bool_model_sat::{
            QUANT_BOOL_BV_MODEL_BINDER_CAP, QUANT_BOOL_BV_MODEL_DEPTH_CAP,
            QUANT_BOOL_BV_MODEL_NODE_CAP, QuantifiedBoolModelSatCertificate,
            QuantifiedBoolModelSatProof, check_quantified_bool_model_sat,
        };
        #[doc(hidden)]
        pub use quant_bv_alternation_cert::{
            BV_ALTERNATION_BINDER_CAP, BV_ALTERNATION_NODE_CAP,
            BvAlternationCounterexampleCertificate, check_bv_alternation_counterexample,
        };
        #[doc(hidden)]
        pub use quant_bv_conjunctive_cert::{
            BV_CONJUNCTIVE_UNIVERSAL_BINDER_CAP, BV_CONJUNCTIVE_UNIVERSAL_NODE_CAP,
            BvConjunctiveUniversalInstanceCertificate, check_bv_conjunctive_universal_instance,
        };
        #[doc(hidden)]
        pub use quant_bv_instance_set_cert::{
            BV_POSITIVE_INSTANCE_SET_CAP, BvPositiveUniversalInstanceSetCertificate,
            BvPositiveUniversalSourceInstance, check_bv_positive_universal_instance_set,
        };
        #[doc(hidden)]
        pub use quant_bv_model_sat_cert::{
            QUANT_BV_MODEL_BINDER_CAP, QUANT_BV_MODEL_DEPTH_CAP, QUANT_BV_MODEL_NODE_CAP,
            QuantifiedBvModelSatCertificate, QuantifiedBvModelSatProof,
            check_quantified_bv_model_sat,
        };
        #[doc(hidden)]
        pub use quant_bv_paired_exists_cert::{
            BV_PAIRED_EXISTS_BINDER_CAP, BV_PAIRED_EXISTS_NODE_CAP,
            BvPairedExistentialTransferCertificate, BvPairedExistentialTransferJustification,
            BvPairedExistentialTransferObligation, check_bv_paired_existential_transfer,
        };
        #[doc(hidden)]
        pub use quant_closed_counterexample_cert::{
            ClosedUniversalCounterexampleCertificate, check_closed_universal_counterexample,
        };
        #[doc(hidden)]
        pub use quant_counterexample_cover::{
            QUANT_COUNTEREXAMPLE_COVER_CASE_CAP, QuantifiedCounterexampleCoverCase,
            QuantifiedCounterexampleCoverCertificate, check_quantified_counterexample_cover,
            quantified_counterexample_cover_refutation,
        };
        #[doc(hidden)]
        pub use quant_eq_partition_cert::{
            EQ_PARTITION_CASE_CAP, EqualityPartitionRefutationCertificate,
            check_equality_partition_refutation,
        };
        #[doc(hidden)]
        pub use quant_finite_cert::{
            GuardedUniversalForm, check_alethe_lra_guarded_inst,
            check_alethe_lra_guarded_inst_against, guarded_universal_form_for_test,
            prove_finite_int_quant_unsat_alethe, prove_finite_int_quant_unsat_uf_alethe,
        };
        #[doc(hidden)]
        pub use quant_guard_vacuity_cert::{
            QuantifiedGuardSatCertificate, check_quantified_guard_sat,
        };
        #[doc(hidden)]
        pub use quant_instance_set_cert::{
            PortableBinding, PortableInstance, QuantifierInstanceSetCertificate,
            check_quantifier_instance_set,
        };
        #[doc(hidden)]
        pub use quant_negated_exists_cert::{
            NEGATED_EXISTENTIAL_BINDER_CAP, NEGATED_EXISTENTIAL_NODE_CAP,
            NegatedExistentialWitnessCertificate, check_negated_existential_witness,
        };
        #[doc(hidden)]
        pub use quant_nested_xor_cert::{
            IntNestedXorRefutationCertificate, int_nested_xor_refutation,
        };
        #[doc(hidden)]
        pub use quant_residue_cert::{
            IntEuclideanResidueRefutationCertificate, int_euclidean_residue_refutation,
        };
        #[doc(hidden)]
        pub use quant_sat_cert::{
            AffineSkolemWitness, QuantifiedSkolemSatCertificate, check_quantified_skolem_sat,
        };
        pub use quant_sat_cert::{check_model, check_model_with_assignment};
        #[doc(hidden)]
        pub use theory_interface::{
            ExplanationId, FinalCheckOutcome, PropagationQueue, TheoryExplanation, TheoryLit,
            TheoryProp, TheorySolver,
        };

        /// Run the ADR-2121 single-cell CAD route DIRECTLY, bypassing the
        /// `AXEYUM_NRA_CAD` dispatch gate.
        ///
        /// This exists for the differential fuzz. The route ships OFF behind an
        /// environment variable read once per process, so a fuzz that relied on
        /// setting that variable would be a gate on one shell -- and setting it
        /// from inside a test is both racy and (in edition 2024) `unsafe`, which
        /// is denied workspace-wide. An explicit entry point is the honest
        /// alternative: the fuzz exercises exactly the code the lever enables,
        /// with no ambient state, and the count of tests it runs is visible.
        ///
        /// This is NOT a dispatch entry point and nothing in the solver calls it.
        #[doc(hidden)]
        #[must_use]
        pub fn single_cell_decide_for_testing(
            arena: &axeyum_ir::TermArena,
            assertions: &[axeyum_ir::TermId],
        ) -> Option<crate::backend::CheckResult> {
            crate::nra_real_root::reset_cad_decline();
            crate::nra_single_cell::decide_single_cell(arena, assertions, None, true, false)
        }

        /// As [`single_cell_decide_for_testing`], but with `unsat` withheld —
        /// the `single-cell-sat` arm's behaviour.
        #[doc(hidden)]
        #[must_use]
        pub fn single_cell_decide_sat_only_for_testing(
            arena: &axeyum_ir::TermArena,
            assertions: &[axeyum_ir::TermId],
        ) -> Option<crate::backend::CheckResult> {
            crate::nra_real_root::reset_cad_decline();
            crate::nra_single_cell::decide_single_cell(arena, assertions, None, false, false)
        }

        /// As [`single_cell_decide_for_testing`], but with ADR-2134's ALGEBRAIC
        /// FINAL COORDINATE enabled — the `algebraic-witness` arm's behaviour.
        ///
        /// The two entry points differ in exactly the one flag, so a test can
        /// run the SAME query through both in one process and attribute any
        /// difference to the lever and to nothing else. That matters here more
        /// than usual: the arm's whole claim is that it is strictly additive,
        /// and a claim like that is only checkable against the arm it extends.
        #[doc(hidden)]
        #[must_use]
        pub fn algebraic_witness_decide_for_testing(
            arena: &axeyum_ir::TermArena,
            assertions: &[axeyum_ir::TermId],
        ) -> Option<crate::backend::CheckResult> {
            crate::nra_real_root::reset_cad_decline();
            crate::nra_single_cell::decide_single_cell(arena, assertions, None, true, true)
        }

        /// Drive the ADR-2126 CLAUSE LOOP directly, bypassing the
        /// `AXEYUM_NRA_CAD` gate.
        ///
        /// Same reason as [`single_cell_decide_for_testing`]: the policy is read
        /// once per process through a `OnceLock`, so a test that set the
        /// variable would measure whichever test ran first, and setting it from
        /// a test is racy and `unsafe`, which is denied workspace-wide.
        ///
        /// This is NOT a dispatch entry point and nothing in the solver calls it.
        #[doc(hidden)]
        #[must_use]
        pub fn clause_loop_decide_for_testing(
            arena: &axeyum_ir::TermArena,
            assertions: &[axeyum_ir::TermId],
        ) -> Option<crate::backend::CheckResult> {
            crate::nra_real_root::reset_cad_decline();
            crate::nra_clause_loop::decide_clause_loop(arena, assertions, None, false)
        }

        /// The cause the single-cell route last recorded, as a stable key.
        /// Reset by every [`single_cell_decide_for_testing`] call.
        #[doc(hidden)]
        #[must_use]
        pub fn single_cell_decline_cause() -> &'static str {
            crate::nra_real_root::cad_decline().name()
        }

        /// The cause the CLAUSE LOOP last recorded, as a stable key (ADR-2131).
        ///
        /// A separate slot from [`single_cell_decline_cause`], and separate for a
        /// measured reason: the shared slot is sticky and is already full of
        /// `non-conjunctive` by the time the loop runs, so every one of the
        /// loop's own causes was unobservable before this existed.
        #[doc(hidden)]
        #[must_use]
        pub fn clause_loop_decline_cause() -> &'static str {
            crate::nra_real_root::clause_decline().name()
        }

        /// Check a clause-loop certificate after exactly one named mutation
        /// (ADR-2131).
        ///
        /// `mutation` is `"none"` for the control, or one of `"lemma-cell"`,
        /// `"lemma-clause"`, `"drat"`, `"gate-kind"`, `"root"`,
        /// `"gate-shadow"`. Returns `None` when the query produced no
        /// certificate at all, `Ok(stats)` when the checker accepted, and
        /// `Err(name)` with the ONE guard that fired.
        ///
        /// This is NOT a dispatch entry point and nothing in the solver calls
        /// it. It exists because a certificate a fixture assembles itself tests
        /// the checker against a shape the producer never emits; this hands the
        /// fixture the real article.
        #[doc(hidden)]
        #[must_use]
        pub fn clause_loop_certificate_probe(
            arena: &axeyum_ir::TermArena,
            assertions: &[axeyum_ir::TermId],
            mutation: &str,
        ) -> Option<Result<crate::nra_clause_cert::ClauseCheckStats, String>> {
            crate::nra_real_root::reset_cad_decline();
            crate::nra_clause_loop::certificate_probe_for_testing(arena, assertions, mutation)
        }

        /// What the clause-loop CERTIFICATE checker examined on the last `unsat`
        /// this route emitted, or `None` if the last decision produced none.
        ///
        /// A fuzz that counts `unsat` verdicts cannot tell an accepted
        /// certificate from a checker that stopped looking. This is what lets it
        /// assert the second — see `nra_clause_cert::ClauseCheckStats`.
        #[doc(hidden)]
        #[must_use]
        pub fn clause_loop_last_check() -> Option<crate::nra_clause_cert::ClauseCheckStats> {
            crate::nra_clause_loop::last_clause_check()
        }

        /// What the cell-covering checker EXAMINED on the last `unsat` the
        /// single-cell route emitted, or `None` if the last decision produced
        /// none.
        ///
        /// A fuzz that counts `unsat` verdicts cannot tell an accepted
        /// certificate from a checker that stopped looking; this is what lets it
        /// assert the second. Cleared at the top of every decision, so a
        /// declined query cannot be credited with an earlier one's check.
        #[doc(hidden)]
        #[must_use]
        pub fn single_cell_last_check() -> Option<crate::nra_cell_cert::CellCheckStats> {
            crate::nra_single_cell::last_cell_check()
        }
        #[doc(hidden)]
        pub use quant_uf_model_sat_cert::{
            QUANTIFIED_UF_BINDER_CAP, QUANTIFIED_UF_PROFILE_CAP, QuantifiedUfModelSatCertificate,
            check_quantified_uf_model_sat,
        };
        #[doc(hidden)]
        pub use quant_vacuous_exists_counterexample_cert::{
            VACUOUS_EXISTS_COUNTEREXAMPLE_BINDER_CAP, VACUOUS_EXISTS_COUNTEREXAMPLE_NODE_CAP,
            VacuousExistsUniversalCounterexampleCertificate,
            check_vacuous_exists_universal_counterexample,
        };
        #[doc(hidden)]
        pub use reconstruct::{
            CONTROL_AXIOM_LEAF, CONTROL_AXIOM_NAME, CONTROL_DISCHARGE_NAME, ControlCarrier,
            EQUALITY_SLOT_BINDERS, EQUALITY_SLOT_LAWS, EqSetoidWitnesses, EqSpecialization,
            EqualitySlot, IntInstantiation, IntRefutation, LeanModuleContent, LraReconstructCtx,
            MAX_LEAN_MODULE_BYTES, OrderedRingRefutation, ProofFragment, RING_LAW_BINDERS,
            RING_SYMBOL_BINDERS, ReconstructCtx, ReconstructError, RingEquality,
            RingInterfaceBinder, RingSignature, RingSignatureReport, RingTelescope,
            SETOID_RING_BINDERS, SIGNATURE_LAWS, SIGNATURE_SYMBOLS, STRUCTURAL_ATTESTATION_MARKER,
            SetoidAdoption, SetoidEq, build_control_carrier, carrier_axioms_of,
            control_carrier_over, declared_assumption_clauses, generalize_over_ordered_ring,
            instantiate_at_int_model, minted_axioms_of, prove_const_shift_lowering_to_lean_module,
            prove_unsat_to_lean, prove_unsat_to_lean_module, prove_unsat_to_lean_theory_module,
            reconstruct_bitblast_step, reconstruct_bv_alternation_counterexample_to_lean_module,
            reconstruct_bv_closed_universal_counterexample_to_lean_module,
            reconstruct_bv_conjunctive_universal_instance_to_lean_module,
            reconstruct_bv_paired_existential_transfer_to_lean_module,
            reconstruct_bv_positive_universal_instance_set_to_lean_module,
            reconstruct_bv_vacuous_exists_universal_counterexample_to_lean_module,
            reconstruct_cnf_intro_rule, reconstruct_const_shift_lowering, reconstruct_eq_step,
            reconstruct_int_farkas_to_lean_module, reconstruct_lra_proof,
            reconstruct_negated_existential_witness_to_lean_module, reconstruct_qf_bv_proof,
            reconstruct_qf_uf_proof, reconstruct_qf_ufbv_proof, reconstruct_quant_unsat_proof,
            reconstruct_resolution_proof, reconstruct_resolution_proof_compact,
            reconstruct_skolem_unsat_proof, reconstruct_sos_proof,
            reconstruct_string_length_to_lean_module, refutation_axiom_footprint,
            refutation_over_int_axioms, render_ordered_ring_module, residual_eq_constants,
            ring_interface_telescope, scan_proof_fragment, specialize_setoid_to_eq,
        };
        #[doc(hidden)]
        pub use records::{RecordError, RecordSort};
        #[doc(hidden)]
        pub use regex_reconstruct::reconstruct_regex_emptiness_to_lean_module;
        pub use route_trace::{
            Budget, DeclineReason, PartialReading, Route, RouteAttempt, RouteAttributionGuard,
            RouteOutcome, RouteTrace, UnsupportedDetail, Verdict, VerifierRejected,
            attribution_collecting, front_door_stage, last_route_attribution, quant_rung,
        };
        #[doc(hidden)]
        pub use set_cardinality::{
            SetCardinalityRefutationCertificate, set_cardinality_refutation,
        };
        #[doc(hidden)]
        pub use skolem_alethe::{SkolemCert, SkolemRecord, prove_skolem_unsat_alethe};
        #[doc(hidden)]
        pub use smtlib::{
            FrontDoorStats, FrontDoorStatsGuard, SmtLibModel, SmtLibOutcome, SmtLibSolved,
            confirm_bounded_string_verdict, decide_word_only_script, last_front_door_stats,
            length_lia_verdict, lex_order_verdict, membership_unsat_certificate,
            membership_unsat_lean_module, membership_verdict, online_string_verdict,
            optimize_smtlib, optimize_smtlib_lexicographic, solve_smtlib,
            solve_smtlib_get_assertions, solve_smtlib_get_assignment, solve_smtlib_get_info,
            solve_smtlib_get_model, solve_smtlib_get_option, solve_smtlib_get_proof,
            solve_smtlib_get_value, solve_smtlib_incremental, solve_smtlib_model,
            solve_smtlib_unsat_core, solve_smtlib_with_model, upgrade_bounded_string_unknown,
            word_route_verdict,
        };
        /// The SMT-LIB **session** front door: one response per output command
        /// (ADR-0541). Not `doc(hidden)` like its siblings — it is the entry
        /// point a consumer running `axeyum_cli script.smt2` reaches.
        pub use smtlib::{SmtLibResponse, solve_smtlib_session};
        #[doc(hidden)]
        pub use solver::InterpolantOutcome;
        pub use solver::{Solver, WarmFacadeStats};
        pub use span_log::{
            EdgeType, Outcome, Reading, SpanKind, SpanLog, SpanLogInputs, Termination,
            division_from_path,
        };
        pub use strategy::{
            Strategy, recommended_portfolio, solve_with_portfolio, solve_with_strategy,
        };
        #[doc(hidden)]
        pub use string_length_cert::{
            FactRef, LengthLemma, StringLengthRefutationCertificate,
            check_string_length_refutation, string_length_refutation,
        };
        #[doc(hidden)]
        pub use string_theory::{
            check_qf_s_online_cdclt, check_qf_s_online_cdclt_with_memberships, check_qf_slia_length,
        };
        #[doc(hidden)]
        pub use symexec::{
            Branch, CfgCheckedOutcome, CfgCheckedReached, CfgConcreteMismatch, CfgExploreConfig,
            CfgExploreOutcome, CfgReached, CfgStep, PathStatus, SymbolicExecutor, SymbolicMemory,
            SymbolicMemoryWrite,
        };
        #[doc(hidden)]
        pub use term_identity::{
            TermIdentityKind, TermIdentityRefutationCertificate, term_identity_refutation,
        };
        #[doc(hidden)]
        pub use theory_combination::{
            InterfaceStatus, classify_interface_equalities, combination_conflict, interface_th_eqs,
            propose_interface_equalities, shared_terms,
        };
        #[doc(hidden)]
        pub use toy_bv_vm::{
            TinyBvBasicBlock, TinyBvCfgEdge, TinyBvCfgEdgeKind, TinyBvConcreteOutcome,
            TinyBvConcreteStep, TinyBvConcreteTrace, TinyBvCoverageReport,
            TinyBvEdgeCoverageReport, TinyBvEdgeTestGenerationReport, TinyBvExploreOutcome,
            TinyBvInsn, TinyBvProgram, TinyBvReachabilityReport, TinyBvReachabilityStatus,
            TinyBvSafetyReport, TinyBvSafetyStatus, TinyBvState, TinyBvTestCase,
            TinyBvTestGenerationReport, TinyBvTraceBlockStep, TinyBvTraceEdgeStep,
            TinyBvTraceReport, TinyBvTraceSourceStep, TinyBvWitness,
        };
        pub use trust::{ALL_TRUST_IDS, TrustId, TrustStep, trust_ledger_markdown};
        #[doc(hidden)]
        pub use uf_arith::{UfArithCongruenceCertificate, uf_arith_congruence_refutation};
        #[doc(hidden)]
        pub use ufbv_finite::{
            BoolUfExhaustiveCertificate, FiniteDomainPigeonholeCertificate,
            bool_uf_exhaustive_refutation, finite_domain_pigeonhole_refutation,
        };
        #[doc(hidden)]
        pub use ufbv_online::{check_qf_aufbv_online_cdclt, check_qf_ufbv_online_cdclt};
        pub use uflia_interface::{
            MAX_INTERFACE_PAIRS, UfliaInterfaceCounters, UfliaInterfaceCountersGuard,
            UfliaInterfacePolicy, UfliaInterfacePolicyGuard, care_graph_pairs,
            last_uflia_interface_counters, uflia_interface_policy,
        };
        #[doc(hidden)]
        pub use uflia_interpolant::{
            UfliaInterpolantCertificate, uflia_interpolant, uflia_interpolant_certified,
        };
        #[doc(hidden)]
        pub use uflia_online::check_qf_uflia_boolean_prop_metrics;
        #[doc(hidden)]
        pub use uflia_online::check_qf_uflia_boolean_with_metrics;
        #[doc(hidden)]
        pub use uflia_online::check_qf_uflia_online;
        #[doc(hidden)]
        pub use uflra_interpolant::{
            UflraInterpolantCertificate, uflra_interpolant, uflra_interpolant_certified,
        };
        #[doc(hidden)]
        pub use uflra_online::check_qf_uflra_boolean_prop_metrics;
        #[doc(hidden)]
        pub use uflra_online::check_qf_uflra_boolean_with_metrics;
        #[doc(hidden)]
        pub use uflra_online::check_qf_uflra_online;
        #[doc(hidden)]
        pub use word_alethe::{
            WORD_CLASH_RULE, WordAletheError, WordClashCertificate, word_conflict_alethe,
        };
        #[cfg(feature = "z3")]
        pub use z3_backend::{DETERMINISTIC_Z3_RANDOM_SEED, Z3Backend};
    };
}

#[cfg(feature = "full")]
full_exports!();
