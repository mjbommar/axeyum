//! Exact matrix action projection using the existing permutation order codec.
use super::*;
use axeyum_cas::matgroup::{
    ActionCertificate, ActionKind, FpMatrix, MatrixActionError, MatrixBudget, MatrixError,
    MatrixGroup, MatrixLimits, matrix_action_admitted, verify_matrix_action_and_order_admitted,
};

const SCHEMA: &str = "axeyum.matrix_group.v1";
#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
enum Action {
    Vector,
    Projective,
}
impl From<Action> for ActionKind {
    fn from(action: Action) -> Self {
        match action {
            Action::Vector => Self::Vector,
            Action::Projective => Self::Projective,
        }
    }
}
impl From<ActionKind> for Action {
    fn from(action: ActionKind) -> Self {
        match action {
            ActionKind::Vector => Self::Vector,
            ActionKind::Projective => Self::Projective,
        }
    }
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Source {
    modulus: String,
    dimension: u32,
    action: Action,
    generators: Vec<Vec<Vec<String>>>,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ActionWire {
    source: Source,
    points: Vec<Vec<String>>,
    generator_images: Vec<Vec<u32>>,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum Claim {
    Action {
        action: Box<ActionWire>,
    },
    Order {
        action: Box<ActionWire>,
        order: Box<OrderWire>,
    },
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Receipt {
    schema: String,
    claim: Claim,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
struct Profile {
    max_dimension: u32,
    max_bytes: String,
}
impl Default for Profile {
    fn default() -> Self {
        let limits = MatrixLimits::default();
        Self {
            max_dimension: 64,
            max_bytes: limits.max_bytes.to_string(),
        }
    }
}
#[derive(Debug, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
enum Operation {
    Capabilities {},
    Action {
        source: Source,
    },
    Order {
        source: Source,
    },
    Check {
        certificate: Box<Receipt>,
        expected: Source,
    },
}
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(in crate::cas) struct Request {
    #[serde(default)]
    limits: Limits,
    #[serde(default)]
    matrix_limits: Profile,
    operation: Operation,
}
fn matrix_error(error: MatrixError) -> Value {
    match error {
        MatrixError::Group(limit) => native_limit(limit),
        MatrixError::ExactPrimeEvidenceRequired => limited("matrix_exact_prime_evidence_required"),
        MatrixError::DimensionLimit => limited("matrix_dimension_budget"),
        MatrixError::ByteLimit => limited("matrix_byte_budget"),
        MatrixError::AddressSpace => limited("matrix_address_space_limit"),
        other => invalid(&format!("{other:?}")),
    }
}
fn action_error(error: MatrixActionError) -> Value {
    match error {
        MatrixActionError::Matrix(error) | MatrixActionError::Generator { reason: error, .. } => {
            matrix_error(error)
        }
        MatrixActionError::GroupBuild(error) => build_error(error),
        MatrixActionError::GroupCheck(GroupCheckError::Limit(limit)) => native_limit(limit),
        other => rejected(other),
    }
}
fn scalar(text: &str, wire: &mut WireBudget<'_>) -> Reply<i128> {
    // Admit scanned bytes before decimal parsing or output conversion.
    wire.charge(1, text.len() as u64 + 64)?;
    if text.len() > 39 {
        return Err(limited("matrix_scalar_range"));
    }
    if text.is_empty() || !text.bytes().all(|b| b.is_ascii_digit()) {
        return Err(invalid(
            "matrix scalars must be nonnegative i128 decimal strings",
        ));
    }
    text.parse().map_err(|_| limited("matrix_scalar_range"))
}
fn emit_scalar(value: i128, wire: &mut WireBudget<'_>) -> Reply<String> {
    wire.charge(1, 104)?;
    Ok(value.to_string())
}
fn input_rows(rows: &[Vec<String>], wire: &mut WireBudget<'_>) -> Reply<Vec<Vec<i128>>> {
    wire.object()?;
    wire.list(rows.len())?;
    rows.iter()
        .map(|row| {
            wire.object()?;
            wire.list(row.len())?;
            row.iter().map(|s| scalar(s, wire)).collect()
        })
        .collect()
}
fn output_rows(rows: &[Vec<i128>], wire: &mut WireBudget<'_>) -> Reply<Vec<Vec<String>>> {
    wire.object()?;
    wire.list(rows.len())?;
    rows.iter()
        .map(|row| {
            wire.object()?;
            wire.list(row.len())?;
            row.iter().map(|&n| emit_scalar(n, wire)).collect()
        })
        .collect()
}
struct NativeSource {
    p: i128,
    n: usize,
    action: ActionKind,
    generators: Vec<FpMatrix>,
}
fn input_source(
    source: &Source,
    profile: &Profile,
    wire: &mut WireBudget<'_>,
) -> Reply<NativeSource> {
    wire.object()?;
    if source.dimension > profile.max_dimension {
        return Err(limited("matrix_dimension_budget"));
    }
    let p = scalar(&source.modulus, wire)?;
    let n = usize::try_from(source.dimension).map_err(|_| limited("matrix_address_space_limit"))?;
    wire.list(source.generators.len())?;
    let generators = source
        .generators
        .iter()
        .map(|m| input_rows(m, wire))
        .collect::<Reply<_>>()?;
    Ok(NativeSource {
        p,
        n,
        action: source.action.into(),
        generators,
    })
}
fn output_action(action: &ActionCertificate, wire: &mut WireBudget<'_>) -> Reply<ActionWire> {
    wire.object()?;
    let modulus = emit_scalar(action.p, wire)?;
    wire.list(action.generators.len())?;
    let generators = action
        .generators
        .iter()
        .map(|m| output_rows(m, wire))
        .collect::<Reply<_>>()?;
    Ok(ActionWire {
        source: Source {
            modulus,
            dimension: index(action.n)?,
            action: action.action.into(),
            generators,
        },
        points: output_rows(&action.points, wire)?,
        generator_images: wire.permutations(&action.generator_images)?,
    })
}
fn input_action(
    action: &ActionWire,
    profile: &Profile,
    wire: &mut WireBudget<'_>,
) -> Reply<ActionCertificate> {
    wire.object()?;
    let source = input_source(&action.source, profile, wire)?;
    wire.degree(action.points.len())?;
    Ok(ActionCertificate {
        p: source.p,
        n: source.n,
        action: source.action,
        generators: source.generators,
        points: input_rows(&action.points, wire)?,
        generator_images: wire.native_permutations(&action.generator_images)?,
    })
}
fn bind_source(action: &ActionCertificate, source: &NativeSource) -> Reply<()> {
    if action.p != source.p
        || action.n != source.n
        || action.action != source.action
        || action.generators != source.generators
    {
        return Err(rejected(
            "matrix receipt source does not match expected source",
        ));
    }
    Ok(())
}
fn measure_source(source: &Source, wire: &mut WireBudget<'_>) -> Reply<()> {
    wire.object()?;
    scalar(&source.modulus, wire)?;
    wire.list(source.generators.len())?;
    for m in &source.generators {
        wire.object()?;
        wire.list(m.len())?;
        for row in m {
            wire.object()?;
            wire.list(row.len())?;
            for s in row {
                scalar(s, wire)?;
            }
        }
    }
    Ok(())
}
fn measure_receipt(receipt: &Receipt, wire: &mut WireBudget<'_>) -> Reply<()> {
    wire.object()?;
    let action = match &receipt.claim {
        Claim::Action { action } | Claim::Order { action, .. } => action,
    };
    measure_source(&action.source, wire)?;
    wire.object()?;
    wire.list(action.points.len())?;
    for row in &action.points {
        wire.object()?;
        wire.list(row.len())?;
        for s in row {
            scalar(s, wire)?;
        }
    }
    wire.measure_matrix(&action.generator_images)?;
    if let Claim::Order { order, .. } = &receipt.claim {
        wire.measure_order(order)?;
    }
    Ok(())
}
fn finish(receipt: &Receipt, produced: bool, wire: &mut WireBudget<'_>) -> Reply<Value> {
    // Bound projection before cloning the typed receipt into JSON.
    measure_receipt(receipt, wire)?;
    let action = match &receipt.claim {
        Claim::Action { action } | Claim::Order { action, .. } => action,
    };
    wire.object()?;
    let mut response = json!({
        "status": if produced { "certified" } else { "verified" },
        "assurance": "native_matrix_action_receipt_rechecked",
        "conclusion": "matrix_action_encoding", "kernel_admitted": false,
        "degree": action.points.len(), "action": action.source.action,
    });
    if let Claim::Order { order, .. } = &receipt.claim {
        response["conclusion"] = json!(if action.source.action == Action::Vector {
            "generated_matrix_group_order"
        } else {
            "projective_image_order"
        });
        response["order"] = json!(order.claimed_order);
    }
    if produced {
        measure_receipt(receipt, wire)?;
        response["certificate"] = serde_json::to_value(receipt)
            .map_err(|_| invalid("matrix receipt projection failed"))?;
    }
    Ok(response)
}
fn operation(
    request: &Request,
    native: &mut MatrixBudget,
    wire: &mut WireBudget<'_>,
) -> Reply<Value> {
    let profile = &request.matrix_limits;
    match &request.operation {
        Operation::Capabilities {} => Ok(
            json!({"status":"ok","operations":["action","order","check"],"certificate_schema":SCHEMA,"assurance":"native replay; not kernel admission","exact_prime_scope":"native deterministic predicate only"}),
        ),
        Operation::Action { source } | Operation::Order { source } => {
            let source = input_source(source, profile, wire)?;
            let receipt = if matches!(&request.operation, Operation::Action { .. }) {
                let action = matrix_action_admitted(
                    source.p,
                    source.n,
                    &source.generators,
                    source.action,
                    native,
                )
                .map_err(action_error)?;
                bind_source(&action, &source)?;
                action.verify_admitted(native).map_err(action_error)?;
                Receipt {
                    schema: SCHEMA.into(),
                    claim: Claim::Action {
                        action: Box::new(output_action(&action, wire)?),
                    },
                }
            } else {
                let group = MatrixGroup::from_generators_admitted(
                    source.p,
                    source.n,
                    &source.generators,
                    source.action,
                    native,
                )
                .map_err(action_error)?;
                bind_source(group.action_certificate(), &source)?;
                group.verify_admitted(native).map_err(action_error)?;
                Receipt {
                    schema: SCHEMA.into(),
                    claim: Claim::Order {
                        action: Box::new(output_action(group.action_certificate(), wire)?),
                        order: Box::new(wire.order(group.permutation_group().order_certificate())?),
                    },
                }
            };
            finish(&receipt, true, wire)
        }
        Operation::Check {
            certificate,
            expected,
        } => {
            if certificate.schema != SCHEMA {
                return Err(invalid("unsupported matrix receipt schema"));
            }
            let expected = input_source(expected, profile, wire)?;
            let action = match &certificate.claim {
                Claim::Action { action } | Claim::Order { action, .. } => action,
            };
            let action = input_action(action, profile, wire)?;
            bind_source(&action, &expected)?;
            match &certificate.claim {
                Claim::Action { .. } => action.verify_admitted(native).map_err(action_error)?,
                Claim::Order { order, .. } => {
                    let order = wire.native_order(order)?;
                    verify_matrix_action_and_order_admitted(&action, &order, native)
                        .map_err(action_error)?;
                }
            }
            finish(certificate, false, wire)
        }
    }
}
pub(super) fn run(request: Request) -> Value {
    let group_limits = match request.limits.native() {
        Ok(value) => value,
        Err(error) => return error,
    };
    let text = &request.matrix_limits.max_bytes;
    if text.is_empty() || text.len() > 20 || !text.bytes().all(|b| b.is_ascii_digit()) {
        return invalid("matrix max_bytes must be a u64 decimal string");
    }
    let Ok(max_bytes) = text.parse() else {
        return invalid("matrix max_bytes exceeds u64");
    };
    let mut native = MatrixBudget::new(
        MatrixLimits {
            max_dimension: u64::from(request.matrix_limits.max_dimension),
            max_bytes,
        },
        group_limits,
    );
    let mut wire = WireBudget {
        limits: &request.limits,
        usage: WireUsage::default(),
    };
    let mut response = operation(&request, &mut native, &mut wire).unwrap_or_else(|error| error);
    let usage = native.group_usage();
    response["effective_limits"] = json!(request.limits);
    response["matrix_limits"] = json!(request.matrix_limits);
    response["native_usage"] = json!({"work":usage.work.to_string(),"images":usage.images.to_string(),"word_codes":usage.word_codes.to_string(),"nodes":usage.nodes.to_string(),"matrix_bytes":native.usage().bytes.to_string()});
    response["wire_usage"] =
        json!({"items":wire.usage.items.to_string(),"bytes":wire.usage.bytes.to_string()});
    response
}

#[cfg(test)]
mod tests {
    use super::*;
    fn source(action: &str) -> Value {
        json!({"modulus":"3","dimension":1,"action":action,"generators":[[["2"]]]})
    }
    fn call(operation: Value, limits: Value) -> Value {
        let request = json!({"operation":operation,"limits":limits});
        run(serde_json::from_value(request).unwrap())
    }
    #[test]
    fn ordinary_actions_and_orders_replay_genuine_receipts() {
        for (action, expected_order) in [("vector", "2"), ("projective", "1")] {
            for op in ["action", "order"] {
                let expected = source(action);
                let result = call(json!({"op":op,"source":expected}), json!({}));
                assert_eq!(result["status"], "certified", "{result}");
                if op == "order" {
                    assert_eq!(result["order"], expected_order);
                } else {
                    assert!(result.get("order").is_none());
                }
                let checked = call(
                    json!({"op":"check","certificate":result["certificate"],"expected":expected}),
                    json!({}),
                );
                assert_eq!(checked["status"], "verified", "{checked}");
                assert_eq!(checked["kernel_admitted"], false);
            }
        }
    }
    #[test]
    fn genuine_receipt_binds_the_expected_matrix_source() {
        let result = call(json!({"op":"action","source":source("vector")}), json!({}));
        assert_eq!(result["status"], "certified");
        let other = json!({"modulus":"3","dimension":1,"action":"vector","generators":[[["1"]]]});
        let checked = call(
            json!({"op":"check","certificate":result["certificate"],"expected":other}),
            json!({}),
        );
        assert_eq!(checked["status"], "rejected");
        assert!(checked.get("certificate").is_none());
    }
    #[test]
    fn wire_and_native_refusals_never_publish_partial_claims() {
        for limits in [
            json!({"max_work":"0"}),
            json!({"max_wire_items":0}),
            json!({"max_wire_bytes":0}),
        ] {
            let result = call(json!({"op":"order","source":source("vector")}), limits);
            assert_eq!(result["status"], "unknown", "{result}");
            assert!(result.get("certificate").is_none());
            assert!(result.get("order").is_none());
        }
        let positive = call(json!({"op":"order","source":source("vector")}), json!({}));
        assert_eq!(positive["status"], "certified");
    }
    #[test]
    fn conversion_admits_scalar_bytes_before_scanning_and_parsing() {
        let limits = Limits {
            max_wire_bytes: 65,
            ..Limits::default()
        };
        let mut wire = WireBudget {
            limits: &limits,
            usage: WireUsage::default(),
        };
        assert_eq!(scalar("0", &mut wire), Ok(0));
        let mut wire = WireBudget {
            limits: &limits,
            usage: WireUsage::default(),
        };
        let result = scalar("10", &mut wire).unwrap_err();
        assert_eq!(result["status"], "unknown");
    }
    #[test]
    fn ordinary_scalar_domain_is_exact_and_explicit() {
        for literal in ["-1", "1e2", "", "1.0"] {
            let limits = Limits::default();
            let mut wire = WireBudget {
                limits: &limits,
                usage: WireUsage::default(),
            };
            assert_eq!(scalar(literal, &mut wire).unwrap_err()["status"], "invalid");
        }
        let limits = Limits::default();
        let mut wire = WireBudget {
            limits: &limits,
            usage: WireUsage::default(),
        };
        assert_eq!(
            scalar("9007199254740993", &mut wire).unwrap(),
            9_007_199_254_740_993
        );
        let mut wire = WireBudget {
            limits: &limits,
            usage: WireUsage::default(),
        };
        assert_eq!(
            scalar("170141183460469231731687303715884105728", &mut wire).unwrap_err()["reason"],
            "matrix_scalar_range"
        );
    }
    #[test]
    fn matrix_domain_and_storage_limits_remain_typed() {
        let request = json!({"operation":{"op":"action","source":source("vector")},"matrix_limits":{"max_bytes":"0"}});
        let result = run(serde_json::from_value(request).unwrap());
        assert_eq!(result["reason"], "matrix_byte_budget");
        assert!(result.get("certificate").is_none());
        let singular =
            json!({"modulus":"3","dimension":1,"action":"vector","generators":[[["0"]]]});
        let result = call(json!({"op":"action","source":singular}), json!({}));
        assert_eq!(result["status"], "rejected");
        assert!(result.get("certificate").is_none());
    }
    #[test]
    fn top_level_dispatch_reaches_matrix_action_capabilities() {
        let text = crate::cas::cas_json(
            r#"{"op":"matrix_group","request":{"operation":{"op":"capabilities"}}}"#,
        );
        let value: Value = serde_json::from_str(&text).unwrap();
        assert_eq!(value["status"], "ok", "{value}");
        assert_eq!(value["certificate_schema"], SCHEMA);
    }
    #[test]
    fn publication_includes_independently_measured_native_replay() {
        let generators = vec![vec![vec![2]]];
        for op in ["action", "order"] {
            let mut budget = MatrixBudget::new(MatrixLimits::default(), GroupLimits::default());
            if op == "action" {
                matrix_action_admitted(3, 1, &generators, ActionKind::Vector, &mut budget).unwrap();
            } else {
                MatrixGroup::from_generators_admitted(
                    3,
                    1,
                    &generators,
                    ActionKind::Vector,
                    &mut budget,
                )
                .unwrap();
            }
            let construction_only = budget.group_usage().work;
            let result = call(
                json!({"op":op,"source":source("vector")}),
                json!({"max_work":construction_only.to_string()}),
            );
            assert_eq!(result["status"], "unknown", "{result}");
            assert!(result.get("certificate").is_none());
            let positive = call(json!({"op":op,"source":source("vector")}), json!({}));
            assert_eq!(positive["status"], "certified");
        }
    }
    #[test]
    fn genuine_import_replay_refuses_zero_work_without_partial_claims() {
        for op in ["action", "order"] {
            let expected = source("vector");
            let produced = call(json!({"op":op,"source":expected}), json!({}));
            assert_eq!(produced["status"], "certified");
            let request =
                json!({"op":"check","certificate":produced["certificate"],"expected":expected});
            let refused = call(request.clone(), json!({"max_work":"0"}));
            assert_eq!(refused["status"], "unknown", "{refused}");
            assert!(refused.get("certificate").is_none());
            let positive = call(request, json!({}));
            assert_eq!(positive["status"], "verified");
        }
    }
    #[test]
    fn output_projection_admission_has_same_profile_positive_control() {
        // Fixed nominal wire allowance: the one-point projective action fits;
        // the two-point vector action must decline before JSON projection.
        let limits = json!({"max_wire_bytes":12000});
        let positive = call(
            json!({"op":"action","source":source("projective")}),
            limits.clone(),
        );
        assert_eq!(positive["status"], "certified", "{positive}");
        let result = call(json!({"op":"action","source":source("vector")}), limits);
        assert_eq!(result["reason"], "group_wire_byte_budget", "{result}");
        assert!(result.get("certificate").is_none());
    }
}
