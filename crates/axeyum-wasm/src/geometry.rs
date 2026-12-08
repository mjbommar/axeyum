//! Replay of native geometry cofactor artifacts, preserving exact input bytes.

use axeyum_cas::{geometry_check, geometry_json};
use serde_json::{Value, json};
use wasm_bindgen::prelude::*;

/// Independently check a native geometry certificate JSON string. The byte
/// ceiling is admission control, not a time or heap cap. Native polynomial
/// claims are checked; theorem titles and prose are not interpreted.
#[wasm_bindgen]
#[must_use]
pub fn check_geometry_certificate_json(input: &str, max_bytes: u32) -> String {
    let mut result = check(input, max_bytes);
    result["schema"] = json!("axeyum.geometry-evidence.v1");
    result.to_string()
}

fn check(input: &str, max_bytes: u32) -> Value {
    if u64::try_from(input.len()).unwrap_or(u64::MAX) > u64::from(max_bytes) {
        return json!({"status":"unknown", "reason":"input_byte_limit"});
    }
    // Enforce serde's bounded JSON nesting before the native recursive codec.
    // Never serialize this Value back: its numeric representation is not the
    // certificate's exact integer codec. Feed the untouched bytes below.
    if let Err(error) = serde_json::from_str::<Value>(input) {
        return json!({"status":"error", "detail":error.to_string()});
    }
    let certificate = match geometry_json::from_json(input) {
        Ok(certificate) => certificate,
        Err(detail) => return json!({"status":"error", "detail":detail}),
    };
    if certificate.conclusions.is_empty() {
        return json!({"status":"error", "detail":"certificate must state at least one polynomial conclusion"});
    }
    let verdict =
        geometry_check::check_certificate(&certificate, &geometry_check::CheckOptions::default());
    let (valid, report) = match verdict {
        geometry_check::GeometryVerdict::Verified(report) => (
            true,
            json!({
                "conclusions_checked":report.conclusions_checked,
                "conditions_used":report.conditions_used,
                "degenerate_witnesses_checked":report.degenerate_witnesses_checked,
                "generic_witnesses_checked":report.generic_witnesses_checked,
                "numeric_points_checked":report.numeric_points_checked,
            }),
        ),
        geometry_check::GeometryVerdict::Rejected(detail) => (false, json!({"detail":detail})),
    };
    let status = if valid { "verified" } else { "rejected" };
    json!({"status":status, "assurance":if valid {Some("geometry_polynomial_rechecked")} else {None},
        "input_sha256":crate::byte_digest(input.as_bytes()),
        "certificate_format":geometry_json::FORMAT, "certificate_version":geometry_json::VERSION,
        "scope":"cofactor identities in the stated generators and saturation relations; prose labels are not checked",
        "report":report})
}

#[cfg(test)]
mod tests {
    use super::*;
    const FIXTURE: &str = include_str!(
        "../../../artifacts/geometry-certificates/thales-right-angle-in-semicircle.json"
    );
    fn run(input: &str) -> Value {
        serde_json::from_str(&check_geometry_certificate_json(input, 16 * 1024 * 1024)).unwrap()
    }
    #[test]
    fn original_artifact_replays_and_forged_cofactor_does_not() {
        let result = run(FIXTURE);
        assert_eq!(result["status"], "verified");
        assert_eq!(result["report"]["conclusions_checked"], 1);
        assert_eq!(result["report"]["generic_witnesses_checked"], 1);
        assert_eq!(result["report"]["numeric_points_checked"], 24);
        let mut bad: Value = serde_json::from_str(FIXTURE).unwrap();
        bad["conclusions"][0]["cofactors"][0] = json!({"terms":[]});
        assert_eq!(run(&bad.to_string())["status"], "rejected");
    }
    #[test]
    fn exact_integer_bytes_are_not_reserialized_through_floats() {
        let x = json!({"terms":[{"monomial":[["x",1]],"coefficient":[1,1]}]});
        let one = json!({"terms":[{"monomial":[],"coefficient":[1,1]}]});
        let huge = json!({"terms":[
            {"monomial":[["x",1]],"coefficient":["BIG_A",1]},
            {"monomial":[["x",1]],"coefficient":["BIG_B",1]}]});
        let text = json!({"format":geometry_json::FORMAT,"version":1,"id":"exact","title":"labels",
            "statement":"labels", "coordinate_gloss":[["x","coordinate"]],"coordinates":["x"],
            "hypotheses":[{"id":"h","description":"h","poly":huge}],"saturations":[],
            "generators":[huge],"conclusions":[{"id":"c","description":"c","poly":x,"cofactors":[one]}],
            "degenerate_witnesses":[],"generic_witnesses":[{"description":"origin","assignment":[["x",[0,1]]]}]})
            .to_string().replace("\"BIG_A\"","1000000000000000000000000000000000001")
            .replace("\"BIG_B\"","-1000000000000000000000000000000000000");
        assert_eq!(run(&text)["status"], "verified");
    }

    #[test]
    fn malformed_limited_and_empty_claims_do_not_verify() {
        assert_eq!(run("invalid JSON")["status"], "error");
        let limited: Value =
            serde_json::from_str(&check_geometry_certificate_json(FIXTURE, 1)).unwrap();
        assert_eq!(limited["status"], "unknown");
        let mut empty: Value = serde_json::from_str(FIXTURE).unwrap();
        empty["conclusions"] = json!([]);
        assert_eq!(run(&empty.to_string())["status"], "error");
        let nested = format!("{}0{}", "[".repeat(1000), "]".repeat(1000));
        assert_eq!(run(&nested)["status"], "error");
    }
}
