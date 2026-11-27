//! Rules-as-code example regressions.
//!
//! These tests keep human-cited rule packs tied to Axeyum's checked-evidence
//! path. The rule formalization and search are not trusted; accepted evidence
//! must independently re-check against the parsed SMT-LIB obligation.
#![cfg(feature = "full")]

use axeyum_smtlib::parse_script;
use axeyum_solver::{
    CheckResult, Evidence, SolverConfig, check_auto, produce_evidence, prove_qf_uf_unsat_alethe,
};

const BENEFIT_ELIGIBILITY_CONSISTENCY: &str = include_str!(
    "../../../docs/rules-as-code/examples/benefit-eligibility-v0/smt2/consistency-bool-qf-lia-conflict.smt2"
);
const BENEFIT_ELIGIBILITY_COVERAGE: &str = include_str!(
    "../../../docs/rules-as-code/examples/benefit-eligibility-v0/smt2/coverage-bool-qf-lia-conflict.smt2"
);
const BENEFIT_ELIGIBILITY_MONOTONICITY: &str = include_str!(
    "../../../docs/rules-as-code/examples/benefit-eligibility-v0/smt2/monotonicity-bool-qf-lia-conflict.smt2"
);
const BENEFIT_ELIGIBILITY_IMPLEMENTATION_EQUIVALENCE: &str = include_str!(
    "../../../docs/rules-as-code/examples/benefit-eligibility-v0/smt2/implementation-equivalence-bool-qf-lia-conflict.smt2"
);
const AUTHORIZATION_POLICY_TENANT_ISOLATION: &str = include_str!(
    "../../../docs/rules-as-code/examples/authorization-policy-v0/smt2/tenant-isolation-bool-qf-lia-conflict.smt2"
);
const AUTHORIZATION_POLICY_EXPLICIT_DENY_PRECEDENCE: &str = include_str!(
    "../../../docs/rules-as-code/examples/authorization-policy-v0/smt2/explicit-deny-precedence-bool-qf-lia-conflict.smt2"
);
const AUTHORIZATION_POLICY_ADMIN_TENANT_GUARD: &str = include_str!(
    "../../../docs/rules-as-code/examples/authorization-policy-v0/smt2/admin-tenant-guard-bool-qf-lia-conflict.smt2"
);
const AUTHORIZATION_POLICY_IMPLEMENTATION_EQUIVALENCE: &str = include_str!(
    "../../../docs/rules-as-code/examples/authorization-policy-v0/smt2/implementation-equivalence-bool-qf-lia-conflict.smt2"
);
const TAX_BENEFIT_ARITHMETIC_NON_NEGATIVE: &str = include_str!(
    "../../../docs/rules-as-code/examples/tax-benefit-arithmetic-v0/smt2/non-negative-benefit-bool-qf-lia-conflict.smt2"
);
const TAX_BENEFIT_ARITHMETIC_CAP_RESPECTED: &str = include_str!(
    "../../../docs/rules-as-code/examples/tax-benefit-arithmetic-v0/smt2/cap-respected-bool-qf-lia-conflict.smt2"
);
const TAX_BENEFIT_ARITHMETIC_PHASEOUT_MONOTONICITY: &str = include_str!(
    "../../../docs/rules-as-code/examples/tax-benefit-arithmetic-v0/smt2/phaseout-monotonicity-bool-qf-lia-conflict.smt2"
);
const TAX_BENEFIT_ARITHMETIC_IMPLEMENTATION_EQUIVALENCE: &str = include_str!(
    "../../../docs/rules-as-code/examples/tax-benefit-arithmetic-v0/smt2/implementation-equivalence-bool-qf-lia-conflict.smt2"
);
const PROCUREMENT_SCORING_DEBARMENT_EXCLUSION: &str = include_str!(
    "../../../docs/rules-as-code/examples/procurement-scoring-v0/smt2/debarment-exclusion-bool-qf-lia-conflict.smt2"
);
const PROCUREMENT_SCORING_LATE_SUBMISSION_EXCLUSION: &str = include_str!(
    "../../../docs/rules-as-code/examples/procurement-scoring-v0/smt2/late-submission-exclusion-bool-qf-lia-conflict.smt2"
);
const PROCUREMENT_SCORING_BID_CAP_RESPECTED: &str = include_str!(
    "../../../docs/rules-as-code/examples/procurement-scoring-v0/smt2/bid-cap-respected-bool-qf-lia-conflict.smt2"
);
const PROCUREMENT_SCORING_SCORE_MONOTONICITY: &str = include_str!(
    "../../../docs/rules-as-code/examples/procurement-scoring-v0/smt2/score-monotonicity-bool-qf-lia-conflict.smt2"
);
const PROCUREMENT_SCORING_IMPLEMENTATION_EQUIVALENCE: &str = include_str!(
    "../../../docs/rules-as-code/examples/procurement-scoring-v0/smt2/implementation-equivalence-bool-qf-lia-conflict.smt2"
);
const GRANT_ALLOCATION_TOTAL_BUDGET: &str = include_str!(
    "../../../docs/rules-as-code/examples/grant-allocation-v0/smt2/total-budget-respected-farkas-conflict.smt2"
);
const GRANT_ALLOCATION_SHELTER_MINIMUM: &str = include_str!(
    "../../../docs/rules-as-code/examples/grant-allocation-v0/smt2/shelter-minimum-respected-farkas-conflict.smt2"
);
const GRANT_ALLOCATION_CLINIC_MINIMUM: &str = include_str!(
    "../../../docs/rules-as-code/examples/grant-allocation-v0/smt2/clinic-minimum-respected-farkas-conflict.smt2"
);
const GRANT_ALLOCATION_ADMIN_CAP: &str = include_str!(
    "../../../docs/rules-as-code/examples/grant-allocation-v0/smt2/admin-cap-respected-farkas-conflict.smt2"
);
const GRANT_ALLOCATION_IMPLEMENTATION_EQUIVALENCE: &str = include_str!(
    "../../../docs/rules-as-code/examples/grant-allocation-v0/smt2/implementation-equivalence-farkas-conflict.smt2"
);
const CATEGORY_EQUIVALENCE_SAME_PRIORITY: &str = include_str!(
    "../../../docs/rules-as-code/examples/category-equivalence-v0/smt2/equivalent-categories-same-priority-qf-uf-conflict.smt2"
);
const CATEGORY_EQUIVALENCE_IMPLEMENTATION_EQUIVALENCE: &str = include_str!(
    "../../../docs/rules-as-code/examples/category-equivalence-v0/smt2/implementation-equivalence-qf-uf-conflict.smt2"
);
const WORKFLOW_REACHABILITY_NO_SKIP_TO_APPROVED: &str = include_str!(
    "../../../docs/rules-as-code/examples/workflow-reachability-v0/smt2/no-skip-to-approved-bool-qf-lia-conflict.smt2"
);
const WORKFLOW_REACHABILITY_TERMINAL_STATES_ABSORBING: &str = include_str!(
    "../../../docs/rules-as-code/examples/workflow-reachability-v0/smt2/terminal-states-absorbing-bool-qf-lia-conflict.smt2"
);
const WORKFLOW_REACHABILITY_IMPLEMENTATION_EQUIVALENCE: &str = include_str!(
    "../../../docs/rules-as-code/examples/workflow-reachability-v0/smt2/implementation-equivalence-bool-qf-lia-conflict.smt2"
);

const CFAA_PENALTY_COVERAGE_UNSAT: &str = include_str!(
    "../../../docs/rules-as-code/examples/cfaa-1030-v0/smt2/penalty-coverage-unsat.smt2"
);
const CFAA_PENALTY_OVERLAP_C2B_C2C_SAT: &str = include_str!(
    "../../../docs/rules-as-code/examples/cfaa-1030-v0/smt2/penalty-overlap-c2b-c2c-sat.smt2"
);
const CFAA_VALUE_THRESHOLD_MISMATCH_SAT: &str = include_str!(
    "../../../docs/rules-as-code/examples/cfaa-1030-v0/smt2/value-threshold-mismatch-sat.smt2"
);
const CFAA_CIVIL_GATE_WITHIN_FELONY_FACTORS_UNSAT: &str = include_str!(
    "../../../docs/rules-as-code/examples/cfaa-1030-v0/smt2/civil-gate-within-felony-factors-unsat.smt2"
);
const CFAA_CIVIL_GATE_EXCLUDES_FACTOR_VI_SAT: &str = include_str!(
    "../../../docs/rules-as-code/examples/cfaa-1030-v0/smt2/civil-gate-excludes-factor-vi-sat.smt2"
);
const CFAA_MAX_TERM_MONOTONE_UNSAT: &str = include_str!(
    "../../../docs/rules-as-code/examples/cfaa-1030-v0/smt2/max-term-monotone-unsat.smt2"
);
const CFAA_IMPLEMENTATION_EQUIVALENCE_UNSAT: &str = include_str!(
    "../../../docs/rules-as-code/examples/cfaa-1030-v0/smt2/implementation-equivalence-unsat.smt2"
);
const CFAA_BUGGY_IMPLEMENTATION_COUNTEREXAMPLE_SAT: &str = include_str!(
    "../../../docs/rules-as-code/examples/cfaa-1030-v0/smt2/buggy-implementation-counterexample-sat.smt2"
);

#[test]
fn benefit_eligibility_consistency_emits_checked_evidence() {
    assert_rule_unsat_evidence(
        "benefit-eligibility-v0 consistency",
        BENEFIT_ELIGIBILITY_CONSISTENCY,
    );
}

#[test]
fn benefit_eligibility_coverage_emits_checked_evidence() {
    assert_rule_unsat_evidence(
        "benefit-eligibility-v0 coverage",
        BENEFIT_ELIGIBILITY_COVERAGE,
    );
}

#[test]
fn benefit_eligibility_monotonicity_emits_checked_evidence() {
    assert_rule_unsat_evidence(
        "benefit-eligibility-v0 monotonicity",
        BENEFIT_ELIGIBILITY_MONOTONICITY,
    );
}

#[test]
fn benefit_eligibility_implementation_equivalence_emits_checked_evidence() {
    assert_rule_unsat_evidence(
        "benefit-eligibility-v0 implementation equivalence",
        BENEFIT_ELIGIBILITY_IMPLEMENTATION_EQUIVALENCE,
    );
}

#[test]
fn authorization_policy_tenant_isolation_emits_checked_evidence() {
    assert_rule_unsat_evidence(
        "authorization-policy-v0 tenant isolation",
        AUTHORIZATION_POLICY_TENANT_ISOLATION,
    );
}

#[test]
fn authorization_policy_explicit_deny_precedence_emits_checked_evidence() {
    assert_rule_unsat_evidence(
        "authorization-policy-v0 explicit deny precedence",
        AUTHORIZATION_POLICY_EXPLICIT_DENY_PRECEDENCE,
    );
}

#[test]
fn authorization_policy_admin_tenant_guard_emits_checked_evidence() {
    assert_rule_unsat_evidence(
        "authorization-policy-v0 admin tenant guard",
        AUTHORIZATION_POLICY_ADMIN_TENANT_GUARD,
    );
}

#[test]
fn authorization_policy_implementation_equivalence_emits_checked_evidence() {
    assert_rule_unsat_evidence(
        "authorization-policy-v0 implementation equivalence",
        AUTHORIZATION_POLICY_IMPLEMENTATION_EQUIVALENCE,
    );
}

#[test]
fn tax_benefit_arithmetic_non_negative_benefit_emits_checked_evidence() {
    assert_rule_unsat_evidence(
        "tax-benefit-arithmetic-v0 non-negative benefit",
        TAX_BENEFIT_ARITHMETIC_NON_NEGATIVE,
    );
}

#[test]
fn tax_benefit_arithmetic_cap_respected_emits_checked_evidence() {
    assert_rule_unsat_evidence(
        "tax-benefit-arithmetic-v0 cap respected",
        TAX_BENEFIT_ARITHMETIC_CAP_RESPECTED,
    );
}

#[test]
fn tax_benefit_arithmetic_phaseout_monotonicity_emits_checked_evidence() {
    assert_rule_unsat_evidence(
        "tax-benefit-arithmetic-v0 phaseout monotonicity",
        TAX_BENEFIT_ARITHMETIC_PHASEOUT_MONOTONICITY,
    );
}

#[test]
fn tax_benefit_arithmetic_implementation_equivalence_emits_checked_evidence() {
    assert_rule_unsat_evidence(
        "tax-benefit-arithmetic-v0 implementation equivalence",
        TAX_BENEFIT_ARITHMETIC_IMPLEMENTATION_EQUIVALENCE,
    );
}

#[test]
fn procurement_scoring_debarment_exclusion_emits_checked_evidence() {
    assert_rule_unsat_evidence(
        "procurement-scoring-v0 debarment exclusion",
        PROCUREMENT_SCORING_DEBARMENT_EXCLUSION,
    );
}

#[test]
fn procurement_scoring_late_submission_exclusion_emits_checked_evidence() {
    assert_rule_unsat_evidence(
        "procurement-scoring-v0 late submission exclusion",
        PROCUREMENT_SCORING_LATE_SUBMISSION_EXCLUSION,
    );
}

#[test]
fn procurement_scoring_bid_cap_respected_emits_checked_evidence() {
    assert_rule_unsat_evidence(
        "procurement-scoring-v0 bid cap respected",
        PROCUREMENT_SCORING_BID_CAP_RESPECTED,
    );
}

#[test]
fn procurement_scoring_score_monotonicity_emits_checked_evidence() {
    assert_rule_unsat_evidence(
        "procurement-scoring-v0 score monotonicity",
        PROCUREMENT_SCORING_SCORE_MONOTONICITY,
    );
}

#[test]
fn procurement_scoring_implementation_equivalence_emits_checked_evidence() {
    assert_rule_unsat_evidence(
        "procurement-scoring-v0 implementation equivalence",
        PROCUREMENT_SCORING_IMPLEMENTATION_EQUIVALENCE,
    );
}

#[test]
fn grant_allocation_total_budget_respected_emits_checked_evidence() {
    assert_rule_unsat_evidence(
        "grant-allocation-v0 total budget respected",
        GRANT_ALLOCATION_TOTAL_BUDGET,
    );
}

#[test]
fn grant_allocation_shelter_minimum_respected_emits_checked_evidence() {
    assert_rule_unsat_evidence(
        "grant-allocation-v0 shelter minimum respected",
        GRANT_ALLOCATION_SHELTER_MINIMUM,
    );
}

#[test]
fn grant_allocation_clinic_minimum_respected_emits_checked_evidence() {
    assert_rule_unsat_evidence(
        "grant-allocation-v0 clinic minimum respected",
        GRANT_ALLOCATION_CLINIC_MINIMUM,
    );
}

#[test]
fn grant_allocation_admin_cap_respected_emits_checked_evidence() {
    assert_rule_unsat_evidence(
        "grant-allocation-v0 admin cap respected",
        GRANT_ALLOCATION_ADMIN_CAP,
    );
}

#[test]
fn grant_allocation_implementation_equivalence_emits_checked_evidence() {
    assert_rule_unsat_evidence(
        "grant-allocation-v0 implementation equivalence",
        GRANT_ALLOCATION_IMPLEMENTATION_EQUIVALENCE,
    );
}

#[test]
fn category_equivalence_same_priority_emits_checked_alethe() {
    assert_rule_qf_uf_alethe(
        "category-equivalence-v0 equivalent categories same priority",
        CATEGORY_EQUIVALENCE_SAME_PRIORITY,
    );
}

#[test]
fn category_equivalence_implementation_equivalence_emits_checked_alethe() {
    assert_rule_qf_uf_alethe(
        "category-equivalence-v0 implementation equivalence",
        CATEGORY_EQUIVALENCE_IMPLEMENTATION_EQUIVALENCE,
    );
}

#[test]
fn workflow_reachability_no_skip_to_approved_emits_checked_evidence() {
    assert_rule_unsat_evidence(
        "workflow-reachability-v0 no skip to approved",
        WORKFLOW_REACHABILITY_NO_SKIP_TO_APPROVED,
    );
}

#[test]
fn workflow_reachability_terminal_states_absorbing_emits_checked_evidence() {
    assert_rule_unsat_evidence(
        "workflow-reachability-v0 terminal states absorbing",
        WORKFLOW_REACHABILITY_TERMINAL_STATES_ABSORBING,
    );
}

#[test]
fn workflow_reachability_implementation_equivalence_emits_checked_evidence() {
    assert_rule_unsat_evidence(
        "workflow-reachability-v0 implementation equivalence",
        WORKFLOW_REACHABILITY_IMPLEMENTATION_EQUIVALENCE,
    );
}

#[test]
fn cfaa_1030_penalty_coverage_unsat_emits_checked_evidence() {
    assert_rule_unsat_evidence(
        "cfaa-1030-v0 penalty-coverage-unsat",
        CFAA_PENALTY_COVERAGE_UNSAT,
    );
}

#[test]
fn cfaa_1030_penalty_overlap_c2b_c2c_sat_replays_model() {
    assert_rule_sat_model(
        "cfaa-1030-v0 penalty-overlap-c2b-c2c-sat",
        CFAA_PENALTY_OVERLAP_C2B_C2C_SAT,
    );
}

#[test]
fn cfaa_1030_value_threshold_mismatch_sat_replays_model() {
    assert_rule_sat_model(
        "cfaa-1030-v0 value-threshold-mismatch-sat",
        CFAA_VALUE_THRESHOLD_MISMATCH_SAT,
    );
}

#[test]
fn cfaa_1030_civil_gate_within_felony_factors_unsat_emits_checked_evidence() {
    assert_rule_unsat_evidence(
        "cfaa-1030-v0 civil-gate-within-felony-factors-unsat",
        CFAA_CIVIL_GATE_WITHIN_FELONY_FACTORS_UNSAT,
    );
}

#[test]
fn cfaa_1030_civil_gate_excludes_factor_vi_sat_replays_model() {
    assert_rule_sat_model(
        "cfaa-1030-v0 civil-gate-excludes-factor-vi-sat",
        CFAA_CIVIL_GATE_EXCLUDES_FACTOR_VI_SAT,
    );
}

#[test]
fn cfaa_1030_max_term_monotone_unsat_emits_checked_evidence() {
    assert_rule_unsat_evidence(
        "cfaa-1030-v0 max-term-monotone-unsat",
        CFAA_MAX_TERM_MONOTONE_UNSAT,
    );
}

#[test]
fn cfaa_1030_implementation_equivalence_unsat_emits_checked_evidence() {
    assert_rule_unsat_evidence(
        "cfaa-1030-v0 implementation-equivalence-unsat",
        CFAA_IMPLEMENTATION_EQUIVALENCE_UNSAT,
    );
}

#[test]
fn cfaa_1030_buggy_implementation_counterexample_sat_replays_model() {
    assert_rule_sat_model(
        "cfaa-1030-v0 buggy-implementation-counterexample-sat",
        CFAA_BUGGY_IMPLEMENTATION_COUNTEREXAMPLE_SAT,
    );
}

// Typed rules-IR regression fixtures (schema axeyum.rules-ir/v2, ADR-2160).
//
// `python3 scripts/rules_ir.py` writes each fixture's obligations, and its
// differential corpus (evaluate() pinned against the emitted definitions), to
// `docs/rules-as-code/regressions/title2-typed/<fixture>/smt2/`. The first line
// of every file records the result the compiler expects, `; <id> for <pack>
// (<sat|unsat>).`; these tests decide every file found and require that result
// with checked evidence. A fixture directory with fewer files than its floor
// fails, so a deleted or unregenerated corpus cannot pass by running nothing.

const TYPED_REGRESSIONS: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../docs/rules-as-code/regressions/title2-typed"
);

fn typed_fixture_files(fixture: &str) -> Vec<std::path::PathBuf> {
    let dir = std::path::Path::new(TYPED_REGRESSIONS)
        .join(fixture)
        .join("smt2");
    let mut files: Vec<_> = std::fs::read_dir(&dir)
        .unwrap_or_else(|error| panic!("{}: {error}", dir.display()))
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "smt2"))
        .collect();
    files.sort();
    files
}

fn expected_status(label: &str, smt2: &str) -> &'static str {
    let first = smt2.lines().next().unwrap_or_default();
    if first.ends_with("(sat).") {
        "sat"
    } else if first.ends_with("(unsat).") {
        "unsat"
    } else {
        panic!("{label}: first line records no expected result: {first:?}")
    }
}

/// Decide every emitted file of one fixture against its recorded result.
fn decide_typed_fixture(fixture: &str, min_files: usize) {
    let files = typed_fixture_files(fixture);
    assert!(
        files.len() >= min_files,
        "{fixture}: {} SMT-LIB files, expected at least {min_files}; run scripts/rules_ir.py",
        files.len()
    );
    let (mut sat, mut unsat, mut differential) = (0, 0, 0);
    for path in files {
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        let label = format!("{fixture}/{name}");
        let text = std::fs::read_to_string(&path).unwrap();
        if name.starts_with("differential-") {
            differential += 1;
        }
        match expected_status(&label, &text) {
            "sat" => {
                assert_rule_sat_model(&label, &text);
                sat += 1;
            }
            _ => {
                assert_rule_unsat_evidence(&label, &text);
                unsat += 1;
            }
        }
    }
    assert!(
        sat > 0 && unsat > 0 && differential > 0,
        "{fixture}: {sat} sat, {unsat} unsat, {differential} differential"
    );
}

#[test]
fn typed_rules_ir_1151_ninety_day_notice() {
    decide_typed_fixture("usc-t2-s1151-notice", 3 + 2 * 16);
}

#[test]
fn typed_rules_ir_288j_ten_hour_cap_in_seconds() {
    decide_typed_fixture("usc-t2-s288j-debate-cap", 2 + 2 * 16);
}

#[test]
fn typed_rules_ir_357_fiscal_year_deadline() {
    decide_typed_fixture("usc-t2-s357-report-deadline", 3 + 2 * 12);
}

#[test]
fn typed_rules_ir_4579_percent_maximum() {
    decide_typed_fixture("usc-t2-s4579-percent-maximum", 6 + 2 * 16);
}

#[test]
fn typed_rules_ir_4725_three_and_seven_day_limits() {
    decide_typed_fixture("usc-t2-s4725-travel-limits", 3 + 2 * 16);
}

#[test]
fn typed_rules_ir_6314_equals_the_limit() {
    decide_typed_fixture("usc-t2-s6314-equals-limit", 6 + 2 * 16);
}

/// An `unknown` obligation is the pair (definite: unsat, possible: sat): the
/// solver certifies that the partial model never makes the goal definitely
/// true, and replays a model where it is unknown. Neither a yes nor a no is
/// certifiable, which is what the partial model must produce.
#[test]
fn typed_rules_ir_unknown_obligations_certify_neither_answer() {
    for (label, definite, possible) in [
        (
            "4579 insufficient-funding-allocation-unknown",
            include_str!(
                "../../../docs/rules-as-code/regressions/title2-typed/usc-t2-s4579-percent-maximum/smt2/insufficient-funding-allocation-unknown.definite.smt2"
            ),
            include_str!(
                "../../../docs/rules-as-code/regressions/title2-typed/usc-t2-s4579-percent-maximum/smt2/insufficient-funding-allocation-unknown.possible.smt2"
            ),
        ),
        (
            "6314 partial-year-unknown",
            include_str!(
                "../../../docs/rules-as-code/regressions/title2-typed/usc-t2-s6314-equals-limit/smt2/partial-year-unknown.definite.smt2"
            ),
            include_str!(
                "../../../docs/rules-as-code/regressions/title2-typed/usc-t2-s6314-equals-limit/smt2/partial-year-unknown.possible.smt2"
            ),
        ),
    ] {
        assert_eq!(expected_status(label, definite), "unsat");
        assert_eq!(expected_status(label, possible), "sat");
        assert_rule_unsat_evidence(&format!("{label} (definite)"), definite);
        assert_rule_sat_model(&format!("{label} (possible)"), possible);
    }
}

/// A `sat` rule finding (an overlap, a gap, a counterexample) is accepted only
/// when the produced model replays against the parsed obligation.
fn assert_rule_sat_model(label: &str, smt2: &str) {
    let mut script = parse_script(smt2)
        .unwrap_or_else(|error| panic!("{label}: rule SMT-LIB artifact parses: {error}"));
    let assertions = script.assertions.clone();
    let verdict = check_auto(&mut script.arena, &assertions, &SolverConfig::default()).unwrap();
    assert!(
        matches!(verdict, CheckResult::Sat(_)),
        "{label}: rule finding must be sat, got {verdict:?}"
    );
    let report = produce_evidence(&mut script.arena, &assertions, &SolverConfig::default())
        .unwrap_or_else(|error| panic!("{label}: evidence production failed: {error}"));
    assert!(
        matches!(report.evidence, Evidence::Sat(_)),
        "{label}: expected a model, got {:?}",
        report.evidence
    );
    assert!(
        report.evidence.check(&script.arena, &assertions).unwrap(),
        "{label}: model must replay against the obligation"
    );
}

fn assert_rule_unsat_evidence(label: &str, smt2: &str) {
    let mut script = parse_script(smt2)
        .unwrap_or_else(|error| panic!("{label}: rule SMT-LIB artifact parses: {error}"));
    let assertions = script.assertions.clone();

    assert_eq!(
        check_auto(&mut script.arena, &assertions, &SolverConfig::default()).unwrap(),
        CheckResult::Unsat,
        "{label}: rule obligation must be unsat"
    );

    let report = produce_evidence(&mut script.arena, &assertions, &SolverConfig::default())
        .unwrap_or_else(|error| panic!("{label}: evidence production failed: {error}"));
    assert!(
        report.evidence.is_certified(),
        "{label}: expected certified evidence, got {:?}",
        report.evidence
    );
    assert!(
        report.evidence.check(&script.arena, &assertions).unwrap(),
        "{label}: evidence must independently re-check"
    );
}

fn assert_rule_qf_uf_alethe(label: &str, smt2: &str) {
    let mut script = parse_script(smt2)
        .unwrap_or_else(|error| panic!("{label}: rule SMT-LIB artifact parses: {error}"));
    let assertions = script.assertions.clone();

    assert_eq!(
        check_auto(&mut script.arena, &assertions, &SolverConfig::default()).unwrap(),
        CheckResult::Unsat,
        "{label}: rule obligation must be unsat"
    );

    let proof = prove_qf_uf_unsat_alethe(&script.arena, &assertions)
        .unwrap_or_else(|| panic!("{label}: rule obligation emits a pure EUF Alethe proof"));
    let evidence = Evidence::UnsatAletheProof(proof);
    assert!(evidence.is_certified());
    assert!(
        evidence.check(&script.arena, &assertions).unwrap(),
        "{label}: Alethe certificate must independently re-check"
    );
}
