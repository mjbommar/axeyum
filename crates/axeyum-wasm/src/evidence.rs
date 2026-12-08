//! Independent checking against explicit DIMACS premises, without proof search.

use std::io::Cursor;

use axeyum_cnf::{
    DratCheckOutcome, DratError, DratTextReader, check_drat_streaming_with_limits_and_progress,
    check_drat_with_limits_and_progress, check_lrat, parse_dimacs, parse_drat_binary, parse_lrat,
};
use serde::Deserialize;
use serde_json::{Value, json};
use wasm_bindgen::prelude::*;

#[derive(Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
enum Request {
    Model {
        formula: String,
        assignment: Vec<bool>,
    },
    Drat {
        formula: String,
        proof: String,
        max_steps: u32,
    },
    DratBinary {
        formula: String,
        proof: Vec<u8>,
        max_steps: u32,
    },
    Lrat {
        formula: String,
        proof: String,
        max_steps: u32,
    },
}

/// Independently check a full model, textual/binary DRAT, or textual LRAT
/// against explicit DIMACS premises. Unknown/incomplete proofs never certify
/// UNSAT. Calls are synchronous; step limits are not time or memory limits.
#[wasm_bindgen]
#[must_use]
pub fn check_cnf_evidence_json(request: &str) -> String {
    let result = serde_json::from_str(request)
        .map_err(|e| e.to_string())
        .and_then(run);
    let mut response = result.unwrap_or_else(|detail| json!({"status":"error", "detail":detail}));
    response["schema"] = json!("axeyum.cnf-evidence.v1");
    response.to_string()
}

fn drat_result(result: Result<DratCheckOutcome, DratError>) -> Result<Value, String> {
    match result {
        Ok(DratCheckOutcome::Verified(true)) => Ok(json!({"status":"verified", "claim":"unsat"})),
        Ok(DratCheckOutcome::Verified(false)) => {
            Ok(json!({"status":"unknown", "reason":"no_empty_clause"}))
        }
        Ok(DratCheckOutcome::ResourceOut) => Ok(json!({"status":"unknown", "reason":"step_limit"})),
        Ok(DratCheckOutcome::Interrupted) => {
            Ok(json!({"status":"unknown", "reason":"interrupted"}))
        }
        Err(DratError::StepNotVerified { step }) => Ok(json!({"status":"rejected", "step":step})),
        Err(error @ DratError::Parse(_)) => Err(error.to_string()),
    }
}

fn run(request: Request) -> Result<Value, String> {
    let kind = match &request {
        Request::Model { .. } => "model",
        Request::Drat { .. } => "drat",
        Request::DratBinary { .. } => "drat_binary",
        Request::Lrat { .. } => "lrat",
    };
    let formula_text = match &request {
        Request::Model { formula, .. }
        | Request::Drat { formula, .. }
        | Request::DratBinary { formula, .. }
        | Request::Lrat { formula, .. } => formula,
    };
    let formula = parse_dimacs(formula_text).map_err(|e| e.to_string())?;
    let formula_digest = crate::byte_digest(formula_text.as_bytes());
    let (mut result, evidence_digest) = match request {
        Request::Model { assignment, .. } => {
            let accepted = formula.evaluate(&assignment).map_err(|e| e.to_string())?;
            let digest = crate::byte_digest(
                serde_json::to_string(&assignment)
                    .map_err(|e| e.to_string())?
                    .as_bytes(),
            );
            (
                if accepted {
                    json!({"status":"verified", "claim":"sat"})
                } else {
                    json!({"status":"rejected", "reason":"assignment_falsifies_formula"})
                },
                digest,
            )
        }
        Request::Drat {
            proof, max_steps, ..
        } => {
            let digest = crate::byte_digest(proof.as_bytes());
            let outcome = check_drat_streaming_with_limits_and_progress(
                &formula,
                DratTextReader::new(Cursor::new(proof.as_bytes())),
                None,
                Some(usize::try_from(max_steps).map_err(|_| "step limit exceeds target width")?),
                None,
                1,
                None,
            );
            (drat_result(outcome)?, digest)
        }
        Request::DratBinary {
            proof, max_steps, ..
        } => {
            let digest = crate::byte_digest(&proof);
            let steps = parse_drat_binary(&proof).map_err(|e| e.to_string())?;
            let outcome = check_drat_with_limits_and_progress(
                &formula,
                &steps,
                None,
                Some(usize::try_from(max_steps).map_err(|_| "step limit exceeds target width")?),
                1,
                None,
            );
            (drat_result(outcome)?, digest)
        }
        Request::Lrat {
            proof, max_steps, ..
        } => {
            let digest = crate::byte_digest(proof.as_bytes());
            let steps = parse_lrat(&proof).map_err(|e| e.to_string())?;
            let result = if steps.len()
                > usize::try_from(max_steps).map_err(|_| "step limit exceeds target width")?
            {
                json!({"status":"unknown", "reason":"step_limit"})
            } else {
                match check_lrat(&formula, &steps) {
                    Ok(true) => json!({"status":"verified", "claim":"unsat"}),
                    Ok(false) => json!({"status":"unknown", "reason":"no_empty_clause"}),
                    Err(error) => json!({"status":"rejected", "detail":error.to_string()}),
                }
            };
            (result, digest)
        }
    };
    result["formula_sha256"] = json!(formula_digest);
    result["evidence_kind"] = json!(kind);
    result["evidence_sha256"] = json!(evidence_digest);
    result["variables"] = json!(formula.variable_count());
    result["clauses"] = json!(formula.clauses().len());
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn check(request: Value) -> Value {
        serde_json::from_str(&check_cnf_evidence_json(&request.to_string())).unwrap()
    }
    const UNSAT: &str = "p cnf 1 2\n1 0\n-1 0\n";
    const SAT: &str = "p cnf 1 1\n1 0\n";

    #[test]
    fn evidence_is_bound_to_the_formula() {
        for (op, proof) in [
            ("drat", json!("0\n")),
            ("drat_binary", json!([97, 0])),
            ("lrat", json!("3 0 1 2 0\n")),
        ] {
            assert_eq!(
                check(json!({"op":op,"formula":UNSAT,"proof":proof,"max_steps":1}))["claim"],
                "unsat"
            );
            assert_eq!(
                check(json!({"op":op,"formula":SAT,"proof":proof,"max_steps":1}))["status"],
                "rejected"
            );
        }
    }

    #[test]
    fn incomplete_bounded_and_malformed_proofs_do_not_certify() {
        assert_eq!(
            check(json!({"op":"drat","formula":UNSAT,"proof":"","max_steps":1}))["status"],
            "unknown"
        );
        assert_eq!(
            check(json!({"op":"drat","formula":UNSAT,"proof":"0\n","max_steps":0}))["reason"],
            "step_limit"
        );
        assert_eq!(
            check(json!({"op":"lrat","formula":UNSAT,"proof":"3 0 1 2 0\n","max_steps":0}))["reason"],
            "step_limit"
        );
        assert_eq!(
            check(json!({"op":"drat","formula":UNSAT,"proof":"garbage","max_steps":1}))["status"],
            "error"
        );
        assert_eq!(
            check(json!({"op":"drat","formula":UNSAT,"proof":"0\ngarbage\n","max_steps":2}))["status"],
            "error"
        );
    }

    #[test]
    fn models_are_total_and_checked() {
        assert_eq!(
            check(json!({"op":"model","formula":SAT,"assignment":[true]}))["claim"],
            "sat"
        );
        assert_eq!(
            check(json!({"op":"model","formula":SAT,"assignment":[false]}))["status"],
            "rejected"
        );
        assert_eq!(
            check(json!({"op":"model","formula":SAT,"assignment":[]}))["status"],
            "error"
        );
    }
}
