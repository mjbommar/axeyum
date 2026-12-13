//! Browser bindings for the pure-Rust multi-theory SMT-LIB front door.
//! SAT replay and proof checking remain in the native solver implementation.

mod cas;
mod cnf;
mod cnf_budget;
mod cnf_session;
mod configuration;
mod evidence;
mod geometry;
mod ir;
mod lean;

pub use cas::{cas_json, cas_json_with_limits};
pub use cnf::solve_cnf_json;
pub use cnf_session::{CnfSession, cnf_session_json};
pub use configuration::solver_json;
pub use evidence::check_cnf_evidence_json;
pub use geometry::check_geometry_certificate_json;
pub use ir::{ir_json, query_json};
pub use lean::check_lean_export_json;

use std::time::Duration;

use axeyum_solver::{
    CheckResult, OptOutcome, SmtLibResponse, SolverConfig, UnknownReason, optimize_smtlib,
    optimize_smtlib_lexicographic, solve_smtlib, solve_smtlib_session,
};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use wasm_bindgen::prelude::*;

fn byte_digest(input: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    Sha256::digest(input)
        .iter()
        .flat_map(|byte| {
            [
                char::from(HEX[usize::from(byte >> 4)]),
                char::from(HEX[usize::from(byte & 15)]),
            ]
        })
        .collect()
}

/// The crate version, for the playground footer / cache-busting.
#[wasm_bindgen]
#[must_use]
pub fn version() -> String {
    env!("CARGO_PKG_VERSION").to_owned()
}

fn config(timeout_ms: u32) -> SolverConfig {
    SolverConfig::new().with_timeout(Duration::from_millis(u64::from(timeout_ms)))
}

fn unknown_response(reason: &UnknownReason) -> Value {
    json!({
        "status": "unknown",
        "detail": format!("{reason:?}"),
        "reason": { "kind": reason.kind.wire_name(), "detail": reason.detail },
    })
}

fn verdict(result: &CheckResult) -> Value {
    match result {
        CheckResult::Sat(_) => json!({"status": "sat", "detail": ""}),
        CheckResult::Unsat => json!({"status": "unsat", "detail": ""}),
        CheckResult::Unknown(reason) => unknown_response(reason),
    }
}

/// Decide a single query with the full pure-Rust dispatcher. The four-way
/// status and metadata fields preserve the playground's original JSON contract.
/// Declared expected status is metadata and never influences solving.
#[wasm_bindgen]
#[must_use]
pub fn solve_smtlib_json(input: &str, timeout_ms: u32) -> String {
    solve_response(input, &config(timeout_ms)).to_string()
}

fn solve_response(input: &str, config: &SolverConfig) -> Value {
    match solve_smtlib(input, config) {
        Ok(outcome) => {
            let mut response = verdict(&outcome.result);
            response["logic"] = json!(outcome.logic);
            response["expected"] = json!(outcome.expected_status);
            response
        }
        Err(error) => json!({
            "status": "error", "logic": null, "expected": null, "detail": error.to_string(),
        }),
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
    session_result(input, &config(timeout_ms)).to_string()
}

fn session_result(input: &str, config: &SolverConfig) -> Value {
    match solve_smtlib_session(input, config) {
        Ok(responses) => json!({
            "status": "ok", "responses": responses.iter().map(session_response).collect::<Vec<_>>(),
        }),
        Err(error) => json!({"status": "error", "detail": error.to_string()}),
    }
}

/// Optimize SMT-LIB Int or unsigned BitVec objectives. `lexicographic` selects
/// priority order (stopping at the first non-optimal result); false optimizes
/// each objective independently. Exact optimum values are decimal strings.
/// Timeout is cooperative and per objective; parsing is outside that budget.
#[wasm_bindgen]
#[must_use]
pub fn optimize_smtlib_json(input: &str, timeout_ms: u32, lexicographic: bool) -> String {
    optimization_result(input, &config(timeout_ms), lexicographic).to_string()
}

fn optimization_result(input: &str, config: &SolverConfig, lexicographic: bool) -> Value {
    let result = if lexicographic {
        optimize_smtlib_lexicographic(input, config)
    } else {
        optimize_smtlib(input, config)
    };
    match result {
        Ok(outcomes) => json!({
            "status": "ok", "mode": if lexicographic { "lex" } else { "box" },
            "objectives": outcomes.iter().map(optimization_response).collect::<Vec<_>>(),
        }),
        Err(error) => json!({"status": "error", "detail": error.to_string()}),
    }
}

fn optimization_response(outcome: &OptOutcome) -> Value {
    match outcome {
        OptOutcome::Optimal(value) => json!({"status": "optimal", "value": value.to_string()}),
        OptOutcome::Unbounded => json!({"status": "unbounded"}),
        OptOutcome::Infeasible => json!({"status": "infeasible"}),
        OptOutcome::Unknown(reason) => unknown_response(reason),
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
        SmtLibResponse::OptionValue { key, value } => {
            json!({"kind": "option", "key": key, "value": value})
        }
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
    fn unknown_reason_fields_are_stable_for_each_solver_kind() {
        use axeyum_solver::UnknownKind;
        for (kind, wire) in [
            (UnknownKind::Timeout, "timeout"),
            (UnknownKind::ResourceLimit, "resource-limit"),
            (UnknownKind::MemoryLimit, "memory-limit"),
            (UnknownKind::NodeBudget, "node-budget"),
            (UnknownKind::EncodingBudget, "encoding-budget"),
            (UnknownKind::Incomplete, "incomplete"),
            (UnknownKind::Other, "other"),
        ] {
            let reason = UnknownReason::new(kind, "diagnostic");
            let checked = verdict(&CheckResult::Unknown(reason.clone()));
            let optimized = optimization_response(&OptOutcome::Unknown(reason));
            assert_eq!(checked, optimized);
            assert_eq!(checked["status"], "unknown");
            assert_eq!(
                checked["reason"],
                json!({"kind":wire,"detail":"diagnostic"})
            );
            assert!(checked["detail"].as_str().unwrap().contains("diagnostic"));
        }
    }

    #[test]
    fn promoted_decimal_front_door_preserves_verdicts_or_explicit_unknown() {
        const HUGE: &str = "340282366920938463463374607431768211456.0";
        for (assertion, forbidden) in [
            (format!("(= r {HUGE})"), "unsat"),
            (format!("(> r {HUGE})"), "unsat"),
            (format!("(and (> r {HUGE}) (< r {HUGE}))"), "sat"),
        ] {
            let script = format!(
                "(set-logic QF_LRA) (declare-const r Real) (assert {assertion}) (check-sat)"
            );
            let result: Value = serde_json::from_str(&solve_smtlib_json(&script, 1000)).unwrap();
            let status = result["status"].as_str().unwrap();
            assert!(matches!(status, "sat" | "unsat" | "unknown"), "{result}");
            assert_ne!(status, forbidden, "{assertion}: {result}");
        }
        let decimal = format!("{}.0", "9".repeat(6000));
        let script = format!("(set-logic QF_LRA) (assert (= {decimal} 0.0)) (check-sat)");
        let refused: Value = serde_json::from_str(&solve_smtlib_json(&script, 1000)).unwrap();
        assert_eq!(refused["status"], "unknown", "{refused}");
    }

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
    #[test]
    fn finite_array_ground_queries_keep_extensional_model_replay() {
        let sort = "(Array (_ BitVec 1) (_ BitVec 8))";
        let zero = format!("((as const {sort}) #x00)");
        let one = format!("((as const {sort}) #x01)");
        let partial = format!("(store {zero} #b0 #x01)");
        let complete = format!("(store {partial} #b1 #x01)");
        for (left, equal) in [(complete, true), (partial, false)] {
            let equality = format!("(= {left} {one})");
            for negative in [false, true] {
                let assertion = if negative {
                    format!("(not {equality})")
                } else {
                    equality.clone()
                };
                let input = format!("(set-logic QF_ABV)(assert {assertion})(check-sat)");
                let result: Value = serde_json::from_str(&solve_smtlib_json(&input, 3000)).unwrap();
                let expected = if equal != negative { "sat" } else { "unsat" };
                assert_eq!(result["status"], expected, "{result}");
            }
        }
    }

    #[test]
    fn source_limits_and_failed_scope_changes_survive_json() {
        let text = "(set-logic QF_EIA)(push 2)(assert false)(pop 3)(check-sat)";
        let session: Value = serde_json::from_str(&solve_smtlib_session_json(text, 2000)).unwrap();
        let replies = session["responses"].as_array().unwrap();
        assert_eq!(replies.len(), 2);
        assert_eq!(replies[0]["kind"], "error");
        assert_eq!(replies[1]["status"], "unsat");

        let script = "(declare-const s String)(declare-const n Int)(assert (= n (str.to_int s)))
                      (assert (> n 1000000000))(assert (= (str.len s) 40))
                      (maximize n)(minimize n)(check-sat)";
        for (lex, count) in [(true, 1), (false, 2)] {
            let result: Value =
                serde_json::from_str(&optimize_smtlib_json(script, 2000, lex)).unwrap();
            let outcomes = result["objectives"].as_array().unwrap();
            assert_eq!(outcomes.len(), count);
            for outcome in outcomes {
                assert_eq!(outcome["status"], "unknown");
                assert!(outcome["detail"].as_str().unwrap().contains("Incomplete"));
            }
        }
    }

    #[test]
    fn optimization_modes_and_exact_values() {
        let script = "(declare-const x Int) (declare-const y Int)
                      (assert (<= (+ x y) 10)) (assert (>= x 0)) (assert (>= y 0))
                      (maximize y) (maximize x) (check-sat)";
        for (lex, expected) in [(true, ["10", "0"]), (false, ["10", "10"])] {
            let result: Value =
                serde_json::from_str(&optimize_smtlib_json(script, 2_000, lex)).unwrap();
            assert_eq!(result["status"], "ok", "{result}");
            for (i, value) in expected.into_iter().enumerate() {
                assert_eq!(
                    result["objectives"][i],
                    json!({"status": "optimal", "value": value})
                );
            }
        }
        let result: Value = serde_json::from_str(&optimize_smtlib_json(
            "(declare-const x (_ BitVec 64)) (assert (= x (_ bv9007199254740993 64))) (maximize x)",
            2_000,
            false,
        ))
        .unwrap();
        assert_eq!(result["objectives"][0]["value"], "9007199254740993");
    }
}
