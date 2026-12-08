//! Browser bindings for the pure-Rust multi-theory SMT-LIB front door.
//! SAT replay and proof checking remain in the native solver implementation.

use std::time::Duration;

use axeyum_solver::{
    CheckResult, SmtLibResponse, SolverConfig, solve_smtlib, solve_smtlib_session,
};
use serde_json::{Value, json};
use wasm_bindgen::prelude::*;

/// The crate version, for the playground footer / cache-busting.
#[wasm_bindgen]
#[must_use]
pub fn version() -> String {
    env!("CARGO_PKG_VERSION").to_owned()
}

fn config(timeout_ms: u32) -> SolverConfig {
    SolverConfig::new().with_timeout(Duration::from_millis(u64::from(timeout_ms)))
}

fn verdict(result: &CheckResult) -> Value {
    match result {
        CheckResult::Sat(_) => json!({"status": "sat", "detail": ""}),
        CheckResult::Unsat => json!({"status": "unsat", "detail": ""}),
        CheckResult::Unknown(reason) => {
            json!({"status": "unknown", "detail": format!("{reason:?}")})
        }
    }
}

/// Decide a single query with the full pure-Rust dispatcher. The four-way
/// status and metadata fields preserve the playground's original JSON contract.
/// Declared expected status is metadata and never influences solving.
#[wasm_bindgen]
#[must_use]
pub fn solve_smtlib_json(input: &str, timeout_ms: u32) -> String {
    match solve_smtlib(input, &config(timeout_ms)) {
        Ok(outcome) => {
            let mut response = verdict(&outcome.result);
            response["logic"] = json!(outcome.logic);
            response["expected"] = json!(outcome.expected_status);
            response.to_string()
        }
        Err(error) => json!({
            "status": "error", "logic": null, "expected": null, "detail": error.to_string(),
        })
        .to_string(),
    }
}

/// Run a scoped SMT-LIB session, returning ordered, typed JSON responses.
/// Supports repeated queries, assumptions, model/value queries, unsat cores,
/// checked Alethe proofs, assertions, options and echo through the existing
/// solver session API. Unsupported commands and command-state errors remain
/// explicit responses. The timeout is a ceiling per query, not per session.
#[wasm_bindgen]
#[must_use]
pub fn solve_smtlib_session_json(input: &str, timeout_ms: u32) -> String {
    match solve_smtlib_session(input, &config(timeout_ms)) {
        Ok(responses) => json!({
            "status": "ok", "responses": responses.iter().map(session_response).collect::<Vec<_>>(),
        })
        .to_string(),
        Err(error) => json!({"status": "error", "detail": error.to_string()}).to_string(),
    }
}

fn session_response(response: &SmtLibResponse) -> Value {
    match response {
        SmtLibResponse::CheckSat(result) => {
            let mut value = verdict(result);
            value["kind"] = json!("check-sat");
            value
        }
        SmtLibResponse::Model(text) => json!({"kind": "model", "text": text}),
        SmtLibResponse::Values(values) => json!({"kind": "values", "values": values}),
        SmtLibResponse::UnsatCore(labels) => json!({"kind": "unsat-core", "labels": labels}),
        SmtLibResponse::Proof(text) => json!({"kind": "proof", "text": text}),
        SmtLibResponse::Echo(text) => json!({"kind": "echo", "text": text}),
        SmtLibResponse::Assertions(assertions) => {
            json!({"kind": "assertions", "assertions": assertions})
        }
        SmtLibResponse::Unsupported { command, detail } => json!({
            "kind": "unsupported", "command": command, "detail": detail,
        }),
        SmtLibResponse::Error { command, message } => json!({
            "kind": "error", "command": command, "detail": message,
        }),
        SmtLibResponse::Success => json!({"kind": "success"}),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn multi_theory_decisions_and_metadata() {
        for (logic, declarations, constraints) in [
            ("QF_BV", "(declare-const x (_ BitVec 8))", "(= x #x2a)"),
            ("QF_LIA", "(declare-const x Int)", "(= x 42)"),
            ("QF_LRA", "(declare-const x Real)", "(= x (/ 1 2))"),
            ("QF_UF", "(declare-sort U 0) (declare-const x U)", "(= x x)"),
        ] {
            let script = format!(
                "(set-logic {logic}) (set-info :status unsat) {declarations} (assert {constraints}) (check-sat)"
            );
            let response: Value = serde_json::from_str(&solve_smtlib_json(&script, 1_000)).unwrap();
            assert_eq!(response["status"], "sat", "{script}: {response}");
            assert_eq!(response["logic"], logic);
            assert_eq!(response["expected"], "unsat");
            let script = format!(
                "(set-logic {logic}) {declarations} (assert {constraints}) (assert (not {constraints})) (check-sat)"
            );
            let response: Value = serde_json::from_str(&solve_smtlib_json(&script, 1_000)).unwrap();
            assert_eq!(response["status"], "unsat", "{script}: {response}");
        }
    }

    #[test]
    fn sessions_preserve_scopes_assumptions_and_values() {
        let response: Value = serde_json::from_str(&solve_smtlib_session_json(
            "(declare-const x (_ BitVec 8)) (assert (= x #x2a)) (check-sat)
             (get-value (x)) (push 1) (assert (= x #x2b)) (check-sat)
             (pop 1) (check-sat) (get-model) (echo \"done\")",
            1_000,
        ))
        .unwrap();
        let responses = response["responses"].as_array().unwrap();
        assert_eq!(responses[0]["status"], "sat");
        assert_eq!(responses[1]["kind"], "values");
        assert_eq!(responses[1]["values"][0][0], "x");
        assert_eq!(responses[2]["status"], "unsat");
        assert_eq!(responses[3]["status"], "sat");
        assert_eq!(responses[4]["kind"], "model");
        assert_eq!(responses[5], json!({"kind": "echo", "text": "\"done\""}));
    }

    #[test]
    fn malformed_input_and_illegal_commands_are_distinct() {
        let response: Value = serde_json::from_str(&solve_smtlib_json("(assert", 1_000)).unwrap();
        assert_eq!(response["status"], "error");
        let response: Value =
            serde_json::from_str(&solve_smtlib_session_json("(get-model)", 1_000)).unwrap();
        assert_eq!(response["status"], "ok");
        assert_eq!(response["responses"][0]["kind"], "error");
    }
}
