//! Direct native CDCL search with independently replayable DIMACS evidence.
use crate::cnf_budget::ProofBuffer;
use axeyum_cnf::{
    CnfFormula, DratCheckOutcome, DratStep, StreamingProofOutcome,
    check_drat_with_limits_and_progress, parse_dimacs, solve_with_drat_proof_counted, write_drat,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use wasm_bindgen::prelude::*;

#[derive(Debug, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
struct Limits {
    max_request_bytes: u32,
    max_variables: u32,
    max_clauses: u32,
    max_literals: u32,
    max_conflicts: u32,
    max_proof_steps: u32,
    max_proof_literals: u32,
    max_proof_bytes: u32,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            max_request_bytes: 16 * 1024 * 1024,
            max_variables: 100_000,
            max_clauses: 200_000,
            max_literals: 2_000_000,
            max_conflicts: 100_000,
            max_proof_steps: 1_000_000,
            max_proof_literals: 2_000_000,
            max_proof_bytes: 4 * 1024 * 1024,
        }
    }
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    formula: String,
    #[serde(default)]
    limits: Limits,
}

/// Solve DIMACS using the pure Rust CDCL core. Every SAT model is evaluated
/// against the source formula; every UNSAT proof is independently checked and
/// returned as DRAT text. Search/step admission is not a heap or time cap.
#[wasm_bindgen]
#[must_use]
pub fn solve_cnf_json(request: &str) -> String {
    // Bound decoding independently of a caller-supplied profile.
    let result = if request.len() > 16 * 1024 * 1024 {
        Ok(unknown("request_byte_limit"))
    } else {
        serde_json::from_str::<Request>(request)
            .map_err(|e| e.to_string())
            .and_then(|parsed| run(parsed, request.len()))
    };
    let mut result = result.unwrap_or_else(|detail| json!({"status":"error", "detail":detail}));
    result["schema"] = json!("axeyum.cnf-solve.v1");
    result.to_string()
}
fn unknown(reason: &str) -> Value {
    json!({"status":"unknown", "reason":reason})
}
pub(super) fn checked_unsat(
    formula: &CnfFormula,
    proof: &[DratStep],
    max_steps: u32,
) -> Result<Value, String> {
    if proof.len() > max_steps as usize {
        return Ok(unknown("proof_step_limit"));
    }
    let outcome = check_drat_with_limits_and_progress(
        formula,
        proof,
        None,
        Some(max_steps as usize),
        1,
        None,
    )
    .map_err(|e| format!("native CDCL proof failed revalidation: {e}"))?;
    if outcome != DratCheckOutcome::Verified(true) {
        return Err("native CDCL proof did not verify UNSAT".into());
    }
    let proof = write_drat(proof);
    Ok(
        json!({"status":"unsat", "assurance":"drat_rechecked", "proof_kind":"drat",
        "proof_sha256":crate::byte_digest(proof.as_bytes()), "proof":proof}),
    )
}
fn run(request: Request, request_bytes: usize) -> Result<Value, String> {
    let Request {
        formula: text,
        limits,
    } = request;
    let mut result = if request_bytes > limits.max_request_bytes as usize {
        unknown("request_byte_limit")
    } else {
        // Parsing allocates by input tokens, not the header's declared counts.
        // Admit the declared variable population before the core allocates it.
        let formula = parse_dimacs(&text).map_err(|e| e.to_string())?;
        let literal_count = formula
            .clauses()
            .iter()
            .try_fold(0_u64, |n, c| n.checked_add(c.lits().len() as u64));
        let mut result = if formula.variable_count() > limits.max_variables as usize {
            unknown("variable_limit")
        } else if formula.clauses().len() > limits.max_clauses as usize {
            unknown("clause_limit")
        } else if literal_count.is_none_or(|n| n > u64::from(limits.max_literals)) {
            unknown("literal_limit")
        } else {
            match ProofBuffer::new(
                &formula,
                limits.max_proof_steps,
                limits.max_proof_literals,
                limits.max_proof_bytes,
            ) {
                Err(reason) => unknown(reason),
                Ok(mut sink) => {
                    let (outcome, _) = solve_with_drat_proof_counted(
                        &formula,
                        None,
                        limits.max_conflicts as usize,
                        &mut sink,
                    );
                    match outcome {
                        StreamingProofOutcome::Sat(assignment) => {
                            if !assignment.satisfies(&formula).map_err(|e| e.to_string())? {
                                return Err("native CDCL model failed source revalidation".into());
                            }
                            json!({"status":"sat","assurance":"model_rechecked","assignment":assignment.values()})
                        }
                        StreamingProofOutcome::Unsat => {
                            checked_unsat(&formula, sink.steps(), limits.max_proof_steps)?
                        }
                        StreamingProofOutcome::ResourceOut => unknown("conflict_limit"),
                        StreamingProofOutcome::Interrupted => unknown("interrupted"),
                        StreamingProofOutcome::SinkFailed(_) => unknown(sink.failure_reason()),
                    }
                }
            }
        };
        result["literals"] = json!(literal_count);
        result["variables"] = json!(formula.variable_count());
        result["clauses"] = json!(formula.clauses().len());
        result
    };
    result["formula_sha256"] = json!(crate::byte_digest(text.as_bytes()));
    result["effective_limits"] = json!(limits);
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn solve(formula: &str, limits: Value) -> Value {
        serde_json::from_str(&solve_cnf_json(
            &json!({"formula":formula,"limits":limits}).to_string(),
        ))
        .unwrap()
    }
    const UNSAT: &str = "p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n";
    #[test]
    fn search_returns_source_replayable_models_and_proofs() {
        for formula in ["p cnf 0 0\n", "p cnf 4 1\n1 -2 0\n"] {
            let result = solve(formula, json!({}));
            assert_eq!(result["status"], "sat");
            let replay: Value = serde_json::from_str(&crate::check_cnf_evidence_json(
                &json!({
                "op":"model", "formula":formula,"assignment":result["assignment"]})
                .to_string(),
            ))
            .unwrap();
            assert_eq!(replay["claim"], "sat");
        }
        for formula in [UNSAT, "p cnf 0 1\n0\n"] {
            let result = solve(formula, json!({}));
            assert_eq!(result["status"], "unsat");
            let replay: Value = serde_json::from_str(&crate::check_cnf_evidence_json(
                &json!({
                "op":"drat","formula":formula,"proof":result["proof"],"max_steps":100})
                .to_string(),
            ))
            .unwrap();
            assert_eq!(replay["claim"], "unsat");
            assert_eq!(result["formula_sha256"], replay["formula_sha256"]);
            assert_eq!(result["proof_sha256"], replay["evidence_sha256"]);
        }
    }
    #[test]
    fn admission_refuses_without_fabricating_verdicts() {
        for (limits, reason) in [
            (json!({"max_conflicts":0}), "conflict_limit"),
            (json!({"max_variables":1}), "variable_limit"),
            (json!({"max_clauses":3}), "clause_limit"),
            (json!({"max_proof_steps":0}), "proof_step_limit"),
            (json!({"max_request_bytes":0}), "request_byte_limit"),
        ] {
            let result = solve(UNSAT, limits);
            assert_eq!(result["status"], "unknown");
            assert_eq!(result["reason"], reason);
            assert!(result.get("proof").is_none());
        }
        assert_eq!(solve(UNSAT, json!({}))["status"], "unsat");
        assert_eq!(
            solve("p cnf 4294967295 0\n", json!({}))["reason"],
            "variable_limit"
        );
        for text in ["", "p cnf 1 1\n2 0\n", "p cnf 1 2\n1 0\n"] {
            assert_eq!(solve(text, json!({}))["status"], "error");
        }
        assert_eq!(
            solve(UNSAT, json!({"max_conflicts":"0"}))["status"],
            "error"
        );
        assert_eq!(solve(UNSAT, json!({"typo":1}))["status"], "error");
    }
    #[test]
    fn proof_checker_can_reject_corrupt_search_evidence() {
        let formula = parse_dimacs("p cnf 1 1\n1 0\n").unwrap();
        let proof = axeyum_cnf::parse_drat("0\n").unwrap();
        assert!(checked_unsat(&formula, &proof, 1).is_err());
        assert!(checked_unsat(&formula, &[], 1).is_err());
    }
    #[test]
    fn recording_is_bounded_during_search_and_late_replay_keeps_its_limit() {
        for (limits, reason) in [
            (json!({"max_literals":7}), "literal_limit"),
            (json!({"max_proof_literals":0}), "proof_literal_limit"),
            (json!({"max_proof_bytes":0}), "proof_byte_limit"),
        ] {
            let value = solve(UNSAT, limits);
            assert_eq!(value["status"], "unknown");
            assert_eq!(value["reason"], reason);
            assert!(value.get("proof").is_none());
        }
        let f = parse_dimacs(UNSAT).unwrap();
        let axeyum_cnf::ProofSolveOutcome::Unsat(proof) = axeyum_cnf::solve_with_drat_proof(&f)
        else {
            panic!("valid UNSAT control must produce proof");
        };
        assert_eq!(
            checked_unsat(&f, &proof, 0).unwrap()["reason"],
            "proof_step_limit"
        );
        assert_eq!(checked_unsat(&f, &proof, 100).unwrap()["status"], "unsat");
        assert_eq!(solve(UNSAT, json!({}))["status"], "unsat");
    }
}
