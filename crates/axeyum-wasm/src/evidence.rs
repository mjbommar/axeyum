//! Independent checking against explicit DIMACS premises, without proof search.

use std::io::Cursor;

use axeyum_cnf::{
    CnfFormula, CnfLit, DratCheckOutcome, DratError, DratStep, DratTextReader, LratStep,
    check_drat_streaming_with_limits_and_progress, check_lrat, parse_dimacs, parse_drat_binary,
    parse_lrat,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use wasm_bindgen::prelude::*;

const FIXED_REQUEST_BYTES: usize = 16 * 1024 * 1024;
fn request_admitted(bytes: usize) -> bool {
    bytes <= FIXED_REQUEST_BYTES
}

#[derive(Clone, Copy, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
struct Limits {
    max_request_bytes: u32,
    max_formula_bytes: u32,
    max_proof_bytes: u32,
    max_clauses: u32,
    max_literals: u32,
    max_assignment_values: u32,
    max_proof_literals: u32,
    max_proof_references: u32,
    max_step_literals: u32,
    max_step_references: u32,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            max_request_bytes: 16 * 1024 * 1024,
            max_formula_bytes: 2 * 1024 * 1024,
            max_proof_bytes: 4 * 1024 * 1024,
            max_clauses: 200_000,
            max_literals: 2_000_000,
            max_assignment_values: 100_000,
            max_proof_literals: 2_000_000,
            max_proof_references: 2_000_000,
            max_step_literals: 100_000,
            max_step_references: 100_000,
        }
    }
}

#[derive(Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
enum Request {
    Model {
        formula: String,
        assignment: Vec<bool>,
        #[serde(default)]
        limits: Limits,
    },
    Drat {
        formula: String,
        proof: String,
        max_steps: u32,
        #[serde(default)]
        limits: Limits,
    },
    DratBinary {
        formula: String,
        proof: Vec<u8>,
        max_steps: u32,
        #[serde(default)]
        limits: Limits,
    },
    Lrat {
        formula: String,
        proof: String,
        max_steps: u32,
        #[serde(default)]
        limits: Limits,
    },
}
impl Request {
    fn parts(&self) -> (&str, &str, Limits) {
        match self {
            Self::Model {
                formula, limits, ..
            } => ("model", formula, *limits),
            Self::Drat {
                formula, limits, ..
            } => ("drat", formula, *limits),
            Self::DratBinary {
                formula, limits, ..
            } => ("drat_binary", formula, *limits),
            Self::Lrat {
                formula, limits, ..
            } => ("lrat", formula, *limits),
        }
    }
}
fn unknown(reason: &str) -> Value {
    json!({"status":"unknown", "reason":reason})
}

/// Independently check a full model, textual/binary DRAT, or textual LRAT
/// against explicit DIMACS premises. Resource admission cannot certify UNSAT.
/// Calls are synchronous; admission limits are not heap or wall-clock quotas.
#[wasm_bindgen]
#[must_use]
pub fn check_cnf_evidence_json(request: &str) -> String {
    let result = if request_admitted(request.len()) {
        serde_json::from_str(request)
            .map_err(|e| e.to_string())
            .and_then(|r| run(r, request.len()))
    } else {
        Ok(unknown("request_byte_limit"))
    };
    let mut response = result.unwrap_or_else(|detail| json!({"status":"error", "detail":detail}));
    response["schema"] = json!("axeyum.cnf-evidence.v1");
    response.to_string()
}

fn drat_result(result: Result<DratCheckOutcome, DratError>) -> Result<Value, String> {
    match result {
        Ok(DratCheckOutcome::Verified(true)) => Ok(json!({"status":"verified", "claim":"unsat"})),
        Ok(DratCheckOutcome::Verified(false)) => Ok(unknown("no_empty_clause")),
        Ok(DratCheckOutcome::ResourceOut) => Ok(unknown("step_limit")),
        Ok(DratCheckOutcome::Interrupted) => Ok(unknown("interrupted")),
        Err(DratError::StepNotVerified { step }) => Ok(json!({"status":"rejected", "step":step})),
        Err(error @ DratError::Parse(_)) => Err(error.to_string()),
    }
}

// The parsers may hold one item per input byte in several vectors. Use the
// largest element and capacity-growth headroom before invoking any parser.
// Actual syntax usually has fewer items; this deliberately overestimates it.
fn parsing_addressable(bytes: usize) -> bool {
    let item = std::mem::size_of::<LratStep>()
        .max(std::mem::size_of::<DratStep>())
        .max(std::mem::size_of::<axeyum_cnf::RatCandidate>())
        .max(std::mem::size_of::<&str>());
    bytes <= isize::MAX as usize / (2 * item)
}
fn checker_storage_addressable(clauses: u64, literals: u64) -> bool {
    clauses <= isize::MAX as u64 / (2 * std::mem::size_of::<Vec<CnfLit>>() as u64)
        && literals <= isize::MAX as u64 / (2 * std::mem::size_of::<CnfLit>() as u64)
}

struct ProofBudget {
    limits: Limits,
    max_steps: u32,
    steps: u64,
    literals: u64,
    references: u64,
    stored_clauses: u64,
    stored_literals: u64,
}
impl ProofBudget {
    fn new(limits: Limits, max_steps: u32, clauses: u64, literals: u64) -> Self {
        Self {
            limits,
            max_steps,
            steps: 0,
            literals: 0,
            references: 0,
            stored_clauses: clauses,
            stored_literals: literals,
        }
    }
    fn admit(
        &mut self,
        literals: u64,
        references: u64,
        addition: bool,
    ) -> Result<(), &'static str> {
        if self.steps >= u64::from(self.max_steps) {
            return Err("step_limit");
        }
        if literals > u64::from(self.limits.max_step_literals) {
            return Err("step_literal_limit");
        }
        if references > u64::from(self.limits.max_step_references) {
            return Err("step_reference_limit");
        }
        let next_literals = self.literals.checked_add(literals);
        if next_literals.is_none_or(|n| n > u64::from(self.limits.max_proof_literals)) {
            return Err("proof_literal_limit");
        }
        let next_references = self.references.checked_add(references);
        if next_references.is_none_or(|n| n > u64::from(self.limits.max_proof_references)) {
            return Err("proof_reference_limit");
        }
        let next_clauses = self.stored_clauses.checked_add(u64::from(addition));
        let stored_literals = self
            .stored_literals
            .checked_add(if addition { literals } else { 0 });
        if !next_clauses
            .zip(stored_literals)
            .is_some_and(|(c, l)| checker_storage_addressable(c, l))
        {
            return Err("checker_storage_address_space_limit");
        }
        self.steps += 1;
        self.literals = next_literals.unwrap();
        self.references = next_references.unwrap();
        self.stored_clauses = next_clauses.unwrap();
        self.stored_literals = stored_literals.unwrap();
        Ok(())
    }
}

fn check_drat_admitted(
    formula: &CnfFormula,
    steps: impl Iterator<Item = Result<DratStep, DratError>>,
    mut budget: ProofBudget,
) -> Result<Value, String> {
    let mut refusal = None;
    let admitted = steps.map(|step| {
        let step = step?;
        let (lits, addition) = match &step {
            DratStep::Add(lits) => (lits, true),
            DratStep::Delete(lits) => (lits, false),
        };
        if let Err(reason) = budget.admit(lits.len() as u64, 0, addition) {
            refusal = Some(reason);
            return Err(DratError::Parse("proof admission exhausted".into()));
        }
        Ok(step)
    });
    let outcome =
        check_drat_streaming_with_limits_and_progress(formula, admitted, None, None, None, 1, None);
    if let Some(reason) = refusal {
        Ok(unknown(reason))
    } else {
        drat_result(outcome)
    }
}

fn candidate_references(lengths: impl Iterator<Item = usize>) -> u64 {
    lengths.fold(0_u64, |n, len| {
        n.saturating_add(1).saturating_add(len as u64)
    })
}

fn lrat_usage(step: &LratStep) -> (u64, u64, bool) {
    match step {
        LratStep::Add { clause, hints, .. } => (clause.len() as u64, hints.len() as u64, true),
        LratStep::AddRat {
            clause, candidates, ..
        } => (
            clause.len() as u64,
            candidate_references(candidates.iter().map(|c| c.hints.len())),
            true,
        ),
        LratStep::Delete { ids } => (0, ids.len() as u64, false),
    }
}

fn run(request: Request, bytes: usize) -> Result<Value, String> {
    let (kind, text, limits) = request.parts();
    let mut result = if bytes > limits.max_request_bytes as usize {
        unknown("request_byte_limit")
    } else if text.len() > limits.max_formula_bytes as usize {
        unknown("formula_byte_limit")
    } else if !parsing_addressable(text.len()) {
        unknown("parser_address_space_limit")
    } else {
        run_admitted(&request, limits)?
    };
    result["formula_sha256"] = json!(crate::byte_digest(text.as_bytes()));
    result["evidence_kind"] = json!(kind);
    result["effective_limits"] = json!(limits);
    Ok(result)
}

fn run_admitted(request: &Request, limits: Limits) -> Result<Value, String> {
    let formula = parse_dimacs(request.parts().1).map_err(|e| e.to_string())?;
    let clauses = formula.clauses().len() as u64;
    let literals = formula
        .clauses()
        .iter()
        .try_fold(0_u64, |n, c| n.checked_add(c.lits().len() as u64));
    if clauses > u64::from(limits.max_clauses) {
        return Ok(unknown("clause_limit"));
    }
    if literals.is_none_or(|n| n > u64::from(limits.max_literals)) {
        return Ok(unknown("literal_limit"));
    }
    let literals = literals.unwrap();
    let (mut result, digest) = match request {
        Request::Model { assignment, .. } => {
            if assignment.len() > limits.max_assignment_values as usize {
                return Ok(unknown("assignment_value_limit"));
            }
            let accepted = formula.evaluate(assignment).map_err(|e| e.to_string())?;
            let digest = crate::byte_digest(
                serde_json::to_string(assignment)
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
            if let Some(reason) = proof_bytes(proof.len(), limits) {
                return Ok(unknown(reason));
            }
            let budget = ProofBudget::new(limits, *max_steps, clauses, literals);
            (
                check_drat_admitted(
                    &formula,
                    DratTextReader::new(Cursor::new(proof.as_bytes())),
                    budget,
                )?,
                crate::byte_digest(proof.as_bytes()),
            )
        }
        Request::DratBinary {
            proof, max_steps, ..
        } => {
            if let Some(reason) = proof_bytes(proof.len(), limits) {
                return Ok(unknown(reason));
            }
            let steps = parse_drat_binary(proof).map_err(|e| e.to_string())?;
            let budget = ProofBudget::new(limits, *max_steps, clauses, literals);
            (
                check_drat_admitted(&formula, steps.into_iter().map(Ok), budget)?,
                crate::byte_digest(proof),
            )
        }
        Request::Lrat {
            proof, max_steps, ..
        } => {
            if let Some(reason) = proof_bytes(proof.len(), limits) {
                return Ok(unknown(reason));
            }
            let steps = parse_lrat(proof).map_err(|e| e.to_string())?;
            let mut budget = ProofBudget::new(limits, *max_steps, clauses, literals);
            for step in &steps {
                let (lits, refs, addition) = lrat_usage(step);
                if let Err(reason) = budget.admit(lits, refs, addition) {
                    return Ok(unknown(reason));
                }
            }
            let result = match check_lrat(&formula, &steps) {
                Ok(true) => json!({"status":"verified", "claim":"unsat"}),
                Ok(false) => unknown("no_empty_clause"),
                Err(error) => json!({"status":"rejected", "detail":error.to_string()}),
            };
            (result, crate::byte_digest(proof.as_bytes()))
        }
    };
    result["evidence_sha256"] = json!(digest);
    result["variables"] = json!(formula.variable_count());
    result["clauses"] = json!(clauses);
    result["literals"] = json!(literals);
    Ok(result)
}
fn proof_bytes(bytes: usize, limits: Limits) -> Option<&'static str> {
    if bytes > limits.max_proof_bytes as usize {
        Some("proof_byte_limit")
    } else if !parsing_addressable(bytes) {
        Some("parser_address_space_limit")
    } else {
        None
    }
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

#[cfg(test)]
mod admission_tests {
    use super::*;
    use axeyum_cnf::{
        ProofSolveOutcome, elaborate_drat_to_lrat, solve_with_drat_proof, write_drat,
        write_drat_binary, write_lrat,
    };

    fn receipt(op: &str) -> Value {
        let text = "p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n";
        let formula = parse_dimacs(text).unwrap();
        let ProofSolveOutcome::Unsat(proof) = solve_with_drat_proof(&formula) else {
            panic!("expected native refutation")
        };
        assert!(axeyum_cnf::check_drat(&formula, &proof).unwrap());
        let evidence = match op {
            "drat" => json!(write_drat(&proof)),
            "drat_binary" => json!(write_drat_binary(&proof)),
            "lrat" => {
                let lrat = elaborate_drat_to_lrat(&formula, &proof).unwrap();
                assert!(check_lrat(&formula, &lrat).unwrap());
                json!(write_lrat(&lrat))
            }
            _ => unreachable!(),
        };
        json!({"op":op,"formula":text,"proof":evidence,"max_steps":100})
    }
    fn check(request: Value) -> Value {
        serde_json::from_str(&check_cnf_evidence_json(&request.to_string())).unwrap()
    }
    fn lower(request: &Value, field: &str, reason: &str) {
        let mut request = request.clone();
        request["limits"] = json!({field:0});
        let response = check(request);
        assert_eq!(response["status"], "unknown");
        assert_eq!(response["reason"], reason);
        assert!(response.get("claim").is_none());
        assert!(response["formula_sha256"].is_string());
        assert_eq!(response["effective_limits"][field], 0);
    }
    #[test]
    fn request_admission_precedes_decoding_and_scoped_work() {
        assert!(request_admitted(FIXED_REQUEST_BYTES));
        assert!(!request_admitted(FIXED_REQUEST_BYTES + 1));
        let request = receipt("drat");
        lower(&request, "max_request_bytes", "request_byte_limit");
        let mut bad = request;
        bad["limits"] = json!({"unknown_limit":0});
        assert_eq!(check(bad)["status"], "error");
    }
    #[test]
    fn source_volume_admission_preserves_valid_receipts() {
        for op in ["drat", "drat_binary", "lrat"] {
            let request = receipt(op);
            lower(&request, "max_formula_bytes", "formula_byte_limit");
            lower(&request, "max_clauses", "clause_limit");
            lower(&request, "max_literals", "literal_limit");
            let response = check(request);
            assert_eq!(response["status"], "verified");
            assert_eq!(response["literals"], 8);
        }
    }
    #[test]
    fn parser_bytes_and_target_headroom_precede_parsing() {
        assert!(parsing_addressable(0));
        assert!(!parsing_addressable(usize::MAX));
        assert_eq!(
            proof_bytes(
                usize::MAX,
                Limits {
                    max_proof_bytes: u32::MAX,
                    ..Limits::default()
                }
            ),
            Some("proof_byte_limit")
        );
        for op in ["drat", "drat_binary", "lrat"] {
            let request = receipt(op);
            lower(&request, "max_proof_bytes", "proof_byte_limit");
            assert_eq!(check(request)["status"], "verified");
        }
    }
    #[test]
    fn proof_literal_admission_applies_to_every_encoding() {
        for op in ["drat", "drat_binary", "lrat"] {
            let request = receipt(op);
            lower(&request, "max_proof_literals", "proof_literal_limit");
            lower(&request, "max_step_literals", "step_literal_limit");
            let mut exact = request;
            exact["limits"] = json!({"max_proof_literals":1,"max_step_literals":1});
            assert_eq!(check(exact)["status"], "verified");
        }
    }
    #[test]
    fn lrat_reference_admission_preserves_native_replay() {
        assert_eq!(candidate_references([2, 3].into_iter()), 7);
        assert_eq!(candidate_references([0].into_iter()), 1);
        let request = receipt("lrat");
        lower(&request, "max_proof_references", "proof_reference_limit");
        lower(&request, "max_step_references", "step_reference_limit");
        assert_eq!(check(request)["status"], "verified");
    }
    #[test]
    fn step_admission_never_converts_a_prefix_to_a_verdict() {
        for op in ["drat", "drat_binary", "lrat"] {
            let mut request = receipt(op);
            request["max_steps"] = json!(0);
            assert_eq!(check(request.clone())["reason"], "step_limit");
            request["max_steps"] = json!(2);
            assert_eq!(check(request)["status"], "verified");
        }
    }
    #[test]
    fn total_model_admission_has_a_raised_positive_control() {
        let mut request =
            json!({"op":"model","formula":"p cnf 2 1\n1 0\n","assignment":[true,false]});
        lower(&request, "max_assignment_values", "assignment_value_limit");
        request["limits"] = json!({"max_assignment_values":2});
        assert_eq!(check(request)["status"], "verified");
    }
    #[test]
    fn storage_admission_counts_existing_source_and_never_refunds() {
        assert!(checker_storage_addressable(0, 0));
        assert!(!checker_storage_addressable(u64::MAX, 0));
        assert!(!checker_storage_addressable(0, u64::MAX));
        let mut budget = ProofBudget::new(Limits::default(), 10, 2, 8);
        budget.admit(1, 0, true).unwrap();
        budget.admit(1, 0, false).unwrap();
        assert_eq!(
            (
                budget.steps,
                budget.literals,
                budget.stored_clauses,
                budget.stored_literals
            ),
            (2, 2, 3, 9)
        );
        let mut full = ProofBudget::new(Limits::default(), 10, u64::MAX, 0);
        assert_eq!(
            full.admit(0, 0, true),
            Err("checker_storage_address_space_limit")
        );
        assert_eq!((full.steps, full.literals), (0, 0));
        let mut full = ProofBudget::new(Limits::default(), 10, 0, u64::MAX);
        assert_eq!(
            full.admit(1, 0, true),
            Err("checker_storage_address_space_limit")
        );
        assert_eq!((full.steps, full.literals), (0, 0));
    }
}
