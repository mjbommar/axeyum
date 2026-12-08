//! Stateless admission of an in-memory lean4export stream. Handles never escape.

use std::io::Cursor;

use axeyum_lean_import::{ImportError, ImportLimits, canonical_declaration_sha256, import_ndjson};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use wasm_bindgen::prelude::*;

fn input_digest(input: &str) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    Sha256::digest(input.as_bytes())
        .iter()
        .flat_map(|byte| {
            [
                char::from(HEX[usize::from(byte >> 4)]),
                char::from(HEX[usize::from(byte & 15)]),
            ]
        })
        .collect()
}

/// Independently admit a complete lean4export 3.1.0 NDJSON stream and report
/// structural declaration identities and actual kernel axiom footprints.
/// Limits include the metadata record and each record's trailing newline.
/// Exporter metadata is untrusted provenance, not authentication of the bytes.
/// Calls are synchronous; use a worker for cancellation.
#[wasm_bindgen]
#[must_use]
pub fn check_lean_export_json(input: &str, max_line_bytes: u32, max_records: u32) -> String {
    let mut result = check(input, max_line_bytes, max_records);
    result["schema"] = json!("axeyum.lean-import.v1");
    result.to_string()
}

fn failure(error: &ImportError) -> Value {
    let (status, category) = match error {
        ImportError::LineLimit { .. } | ImportError::RecordLimit { .. } => {
            ("unknown", "resource_limit")
        }
        ImportError::Unsupported { .. } => ("unknown", "unsupported"),
        ImportError::Kernel { .. } => ("rejected", "kernel"),
        ImportError::Json { .. } => ("error", "json"),
        ImportError::Malformed { .. } => ("error", "malformed"),
        ImportError::Io(_) => ("error", "io"),
    };
    json!({"status":status, "category":category, "detail":error.to_string()})
}

fn check(input: &str, max_line_bytes: u32, max_records: u32) -> Value {
    if max_line_bytes == 0 || max_records == 0 {
        return json!({"status":"error", "category":"configuration", "detail":"import limits must be positive"});
    }
    let (Ok(max_line_bytes), Ok(max_records)) = (
        usize::try_from(max_line_bytes),
        usize::try_from(max_records),
    ) else {
        return json!({"status":"error", "category":"configuration", "detail":"import limits exceed target width"});
    };
    let completed = match import_ndjson(
        Cursor::new(input.as_bytes()),
        ImportLimits {
            max_line_bytes,
            max_records,
        },
    ) {
        Ok(completed) => completed,
        Err(error) => return failure(&error),
    };
    let kernel = completed.kernel();
    let report = completed.report();
    // Enumerate the authoritative environment, never look names up by display
    // spelling: name components can themselves contain punctuation.
    let mut footprints = Vec::new();
    for (name, _) in kernel.environment().iter() {
        let content = match canonical_declaration_sha256(kernel, *name) {
            Ok(content) => content,
            Err(detail) => return json!({"status":"error", "category":"identity", "detail":detail}),
        };
        let mut assumptions = Vec::new();
        for assumption in kernel.axiom_footprint(*name) {
            let identity = match canonical_declaration_sha256(kernel, assumption) {
                Ok(identity) => identity,
                Err(detail) => {
                    return json!({"status":"error", "category":"identity", "detail":detail});
                }
            };
            assumptions.push(json!({"name":kernel.display_name(assumption).to_string(), "content_sha256":identity}));
        }
        assumptions.sort_by_cached_key(Value::to_string);
        footprints.push(json!({"name":kernel.display_name(*name).to_string(),
            "content_sha256":content, "assumptions":assumptions}));
    }
    footprints.sort_by_cached_key(Value::to_string);
    let declarations: Vec<_> = report
        .declaration_identities
        .iter()
        .map(|d| {
            json!({
                "name":d.name, "kind":d.kind.as_str(), "content_sha256":d.content_sha256,
                "dependency_sha256":d.dependency_sha256,
                "dependencies":d.dependencies.iter().map(|dep| json!({"name":dep.name,
                    "content_sha256":dep.content_sha256})).collect::<Vec<_>>()
            })
        })
        .collect();
    json!({"status":"checked", "assurance":"kernel_admitted",
        "input_sha256":input_digest(input),
        "identity_version":report.identity_version,
        "provenance":{"format_version":report.format_version, "lean_version":report.lean_version,
            "lean_githash":report.lean_githash, "exporter_version":report.exporter_version},
        "counts":{"names":report.names, "levels":report.levels, "expressions":report.expressions,
            "declaration_records":report.declaration_records, "admitted_declarations":report.admitted_declarations},
        "axioms":report.axioms, "declarations":declarations, "footprints":footprints,
        "completion":"delivered_bytes_only; format has no authenticated footer"})
}

#[cfg(test)]
mod tests {
    use super::*;
    const FIXTURE: &str =
        include_str!("../../../docs/plan/fixtures/lean4export-v4.30-axeyum-probe.ndjson");

    fn run(input: &str) -> Value {
        serde_json::from_str(&check_lean_export_json(input, 1_000_000, 10_000)).unwrap()
    }

    #[test]
    fn admitted_manifest_has_actual_per_declaration_footprints() {
        let result = run(FIXTURE);
        assert_eq!(result["status"], "checked");
        assert_eq!(result["counts"]["admitted_declarations"], 8);
        let rows = result["footprints"].as_array().unwrap();
        assert_eq!(rows.len(), 8);
        let identity = rows.iter().find(|row| row["name"] == "identity").unwrap();
        assert_eq!(identity["assumptions"][0]["name"], "P");
        let two = rows.iter().find(|row| row["name"] == "Two").unwrap();
        assert_eq!(two["assumptions"], json!([]));
        assert_eq!(run(FIXTURE), result);
    }

    #[test]
    fn invalid_proof_publishes_no_partial_manifest() {
        let bad = FIXTURE.replace("\"value\":42", "\"value\":40");
        assert_ne!(bad, FIXTURE);
        let result = run(&bad);
        assert_eq!(result["status"], "rejected");
        assert_eq!(result["category"], "kernel");
        assert!(result.get("declarations").is_none());
        assert!(result.get("footprints").is_none());
    }

    #[test]
    fn malformed_and_limited_streams_do_not_claim_admission() {
        assert_eq!(run("not JSON")["status"], "error");
        let limited: Value =
            serde_json::from_str(&check_lean_export_json(FIXTURE, 32, 10_000)).unwrap();
        assert_eq!(limited["status"], "unknown");
        assert_eq!(limited["category"], "resource_limit");
        let limited: Value =
            serde_json::from_str(&check_lean_export_json(FIXTURE, 1_000_000, 1)).unwrap();
        assert_eq!(limited["category"], "resource_limit");
        let zero: Value = serde_json::from_str(&check_lean_export_json(FIXTURE, 0, 1)).unwrap();
        assert_eq!(zero["category"], "configuration");
    }
}
