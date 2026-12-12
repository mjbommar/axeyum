//! Checked scalar interpretation import and evaluation, shared with query literals.
use super::*;
use axeyum_ir::poly_big::admitted::{Budget, Error, Limits};

#[derive(Clone, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub(super) enum ScalarSort {
    Bool,
    Integer,
    Real,
    BitVector { width: u32 },
}
impl ScalarSort {
    fn native(&self) -> Result<Sort, Failure> {
        Ok(match self {
            Self::Bool => Sort::Bool,
            Self::Integer => Sort::Int,
            Self::Real => Sort::Real,
            Self::BitVector { width } if *width > 0 && *width <= MAX_WIDTH => Sort::BitVec(*width),
            Self::BitVector { .. } => {
                return Err(input("function bit-vector width outside limits"));
            }
        })
    }
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Row {
    arguments: Vec<Literal>,
    value: Literal,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Interpretation {
    params: Vec<ScalarSort>,
    result: ScalarSort,
    default: Literal,
    #[serde(default)]
    entries: Vec<Row>,
}
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Declaration {
    name: String,
    params: Vec<ScalarSort>,
    result: ScalarSort,
}
/// Declare source-owned signatures through the native arena's conflict checks.
pub(super) fn declare(
    declarations: &[Declaration],
    arena: &mut TermArena,
    budget: &mut Budget,
) -> Result<Vec<axeyum_ir::FuncId>, Failure> {
    if declarations.is_empty() {
        return Ok(Vec::new());
    }
    if declarations.len() > MAX_NODES {
        return Err(Failure::Resource("function_declaration_count_limit"));
    }
    charge(declarations.len(), budget)?;
    let mut slots = 0usize;
    for declaration in declarations {
        charge(declaration.name.len(), budget)?;
        name(&declaration.name)?;
        slots = slots
            .checked_add(declaration.params.len().saturating_add(1))
            .ok_or(Failure::Resource("function_signature_count_limit"))?;
        if slots > MAX_NODES {
            return Err(Failure::Resource("function_signature_count_limit"));
        }
    }
    charge(slots, budget)?;
    let mut functions = Vec::with_capacity(declarations.len());
    for declaration in declarations {
        let params = declaration
            .params
            .iter()
            .map(ScalarSort::native)
            .collect::<Result<Vec<_>, _>>()?;
        let result = declaration.result.native()?;
        functions.push(arena.declare_fun(&declaration.name, &params, result)?);
    }
    Ok(functions)
}
fn charge(count: usize, budget: &mut Budget) -> Result<(), Failure> {
    let count = u64::try_from(count).map_err(|_| Failure::Resource("function_storage_limit"))?;
    let bytes = count
        .checked_mul(128)
        .ok_or(Failure::Resource("function_storage_limit"))?;
    budget
        .admit_boundary(count.saturating_add(1), bytes, 0)
        .map_err(|_| Failure::Resource("function_admission_limit"))
}
fn import_error(error: Error) -> Failure {
    match error {
        Error::Arithmetic => input("invalid exact function scalar"),
        Error::RationalPool => Failure::RationalPool,
        _ => Failure::Resource("function_admission_limit"),
    }
}
fn parse(value: &Literal, budget: &mut Budget) -> Result<NativeValue, Failure> {
    if let Some(value) = algebraic::parse(value, budget)? {
        return Ok(value);
    }
    Ok(match value {
        Literal::Bool { value } => {
            charge(1, budget)?;
            NativeValue::Bool(*value)
        }
        Literal::Integer { value } => NativeValue::from_wide_int(axeyum_ir::WideInt::from_big(
            budget.parse_integer_decimal(value).map_err(import_error)?,
        )),
        Literal::Real {
            numerator,
            denominator,
        } => {
            let value = budget
                .parse_rational_decimal(numerator, denominator)
                .map_err(import_error)?;
            charge(numerator.len().saturating_add(denominator.len()), budget)?;
            NativeValue::Real(Rational::from_big_rational(&value).ok_or(Failure::RationalPool)?)
        }
        Literal::BitVector { bits } => {
            if bits.is_empty() || bits.len() > MAX_WIDTH as usize {
                return Err(input("function bit-vector width outside limits"));
            }
            charge(bits.len(), budget)?;
            if !bits.bytes().all(|byte| byte == b'0' || byte == b'1') {
                return Err(input("function bit-vector requires binary digits"));
            }
            let value = bits_value(bits);
            if value.width() <= 128 {
                NativeValue::Bv {
                    width: value.width(),
                    value: value.to_u128(),
                }
            } else {
                NativeValue::WideBv(value)
            }
        }
        Literal::AlgebraicReal { .. } => return Err(input("algebraic import invariant")),
    })
}
pub(super) fn apply(
    interpretation: Interpretation,
    arguments: Vec<Literal>,
) -> Result<Value, Failure> {
    let mut budget = Budget::new(Limits::default());
    apply_in(interpretation, arguments, &mut budget)
}
fn apply_in(
    interpretation: Interpretation,
    arguments: Vec<Literal>,
    budget: &mut Budget,
) -> Result<Value, Failure> {
    let function = import_in(&interpretation, arguments.len(), budget)?;
    let arguments = arguments
        .iter()
        .map(|value| parse(value, budget))
        .collect::<Result<Vec<_>, _>>()?;
    let value = function
        .apply_scalar_admitted(&arguments, budget)
        .map_err(replay_error)?;
    // The model projector caps total component bits. Admit its bounded scalar
    // cloning/formatting allowance before it creates output values or strings.
    charge(MAX_BITS as usize, budget)?;
    let value = solve::literal(&value, &mut 0, budget)?;
    Ok(
        json!({"status":"ok","value":value,"normalized_entries":function.value_entries().count(),
        "semantics":"exact scalar interpretation evaluation; numeric aliases use last definition; no theorem admission"}),
    )
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Binding {
    function: usize,
    interpretation: Interpretation,
}
fn import_in(
    interpretation: &Interpretation,
    extra: usize,
    budget: &mut Budget,
) -> Result<axeyum_ir::FuncValue, Failure> {
    if interpretation.entries.len() > MAX_NODES
        || interpretation.params.len() > MAX_NODES
        || extra > MAX_NODES
    {
        return Err(Failure::Resource("function_value_count_limit"));
    }
    charge(interpretation.entries.len(), budget)?;
    let count = interpretation.entries.iter().try_fold(
        interpretation
            .params
            .len()
            .saturating_add(extra)
            .saturating_add(1),
        |count, row| {
            count
                .checked_add(row.arguments.len().saturating_add(1))
                .ok_or(Failure::Resource("function_value_count_limit"))
        },
    )?;
    if count > MAX_NODES {
        return Err(Failure::Resource("function_value_count_limit"));
    }
    charge(count, budget)?;
    let params = interpretation
        .params
        .iter()
        .map(ScalarSort::native)
        .collect::<Result<Vec<_>, _>>()?;
    let result = interpretation.result.native()?;
    let default = parse(&interpretation.default, budget)?;
    let mut rows = Vec::with_capacity(interpretation.entries.len());
    for row in &interpretation.entries {
        let key = row
            .arguments
            .iter()
            .map(|value| parse(value, budget))
            .collect::<Result<Vec<_>, _>>()?;
        rows.push((key, parse(&row.value, budget)?));
    }
    let function = axeyum_ir::FuncValue::from_scalar_entries_admitted(
        &params, result, &default, &rows, budget,
    )
    .map_err(replay_error)?;
    Ok(function)
}
pub(super) fn import_bindings(
    bindings: &[Binding],
    declarations: &[axeyum_ir::FuncId],
    arena: &TermArena,
    budget: &mut Budget,
) -> Result<Vec<(axeyum_ir::FuncId, axeyum_ir::FuncValue)>, Failure> {
    if bindings.is_empty() {
        return Ok(Vec::new());
    }
    if bindings.len() > MAX_NODES {
        return Err(Failure::Resource("function_binding_count_limit"));
    }
    charge(bindings.len(), budget)?;
    let work = (declarations.len() as u64)
        .saturating_mul(bindings.len() as u64)
        .saturating_mul(3);
    budget.admit_boundary(work, 0, 0).map_err(import_error)?;
    let mut imported: Vec<(axeyum_ir::FuncId, axeyum_ir::FuncValue)> =
        Vec::with_capacity(bindings.len());
    for binding in bindings {
        let id = *declarations
            .get(binding.function)
            .ok_or_else(|| input("function binding target outside source declarations"))?;
        if imported.iter().any(|(existing, _)| *existing == id) {
            return Err(input("duplicate interpretation for a native function"));
        }
        let value = import_in(&binding.interpretation, 0, budget)?;
        let (_, params, result) = arena.function(id);
        if value.params() != params || value.result() != result {
            return Err(input(
                "function interpretation signature differs from source declaration",
            ));
        }
        imported.push((id, value));
    }
    Ok(imported)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn request() -> Value {
        json!({"op":"apply_function","interpretation":{
            "params":[{"kind":"real"}],"result":{"kind":"bool"},
            "default":{"kind":"bool","value":false},"entries":[
                {"arguments":[{"kind":"algebraic_real","polynomial":["-2","1"],
                    "lower":{"numerator":"1","denominator":"1"},
                    "upper":{"numerator":"3","denominator":"1"}}],
                 "value":{"kind":"bool","value":true}},
                {"arguments":[{"kind":"real","numerator":"2","denominator":"1"}],
                 "value":{"kind":"bool","value":false}}
            ]},"arguments":[{"kind":"real","numerator":"2","denominator":"1"}]})
    }
    #[test]
    fn wire_numeric_aliases_normalize_and_default_is_exact() {
        let result: Value = serde_json::from_str(&query_json(&request().to_string())).unwrap();
        assert_eq!(result["status"], "ok");
        assert_eq!(result["normalized_entries"], 0);
        assert_eq!(result["value"], json!({"kind":"bool","value":false}));
        assert_eq!(result["kernel_admitted"], false);
        let mut changed = request();
        changed["interpretation"]["entries"]
            .as_array_mut()
            .unwrap()
            .pop();
        let result: Value = serde_json::from_str(&query_json(&changed.to_string())).unwrap();
        assert_eq!(result["value"], json!({"kind":"bool","value":true}));
        assert_eq!(result["normalized_entries"], 1);
    }
    #[test]
    fn wire_import_rejects_sort_and_arity_errors() {
        let mut value = request();
        value["arguments"] = json!([{"kind":"bool","value":true}]);
        let result: Value = serde_json::from_str(&query_json(&value.to_string())).unwrap();
        assert_ne!(result["status"], "ok");
        value["arguments"] = json!([]);
        let result: Value = serde_json::from_str(&query_json(&value.to_string())).unwrap();
        assert_ne!(result["status"], "ok");
    }
    #[test]
    fn import_and_apply_share_callers_allowance() {
        let Request::ApplyFunction {
            interpretation,
            arguments,
        } = serde_json::from_value(request()).unwrap()
        else {
            panic!("function request");
        };
        let mut budget = Budget::new(Limits {
            work: 0,
            ..Limits::default()
        });
        assert!(matches!(
            apply_in(interpretation, arguments, &mut budget),
            Err(Failure::Resource("function_admission_limit"))
        ));
    }
}

#[cfg(test)]
mod declaration_tests {
    use super::*;
    fn call(value: Value) -> Value {
        serde_json::from_str(&query_json(&value.to_string())).unwrap()
    }
    #[test]
    fn source_declarations_share_native_identity_and_bind_source_digest() {
        let source = json!({"nodes":[{"op":"bool","value":true}],"assertions":[{"node":0}]});
        let plain = call(json!({"op":"plan","source":source}));
        let mut empty = source.clone();
        empty["functions"] = json!([]);
        assert_eq!(
            call(json!({"op":"plan","source":empty}))["source_sha256"],
            plain["source_sha256"]
        );
        let mut declared = source;
        let signature = json!({"name":"f","params":[{"kind":"real"}],"result":{"kind":"bool"}});
        declared["functions"] = json!([signature, signature]);
        let result = call(json!({"op":"plan","source":declared}));
        assert_eq!(result["status"], "ok");
        assert_eq!(result["function_declarations"], json!([0, 0]));
        assert_eq!(result["native_functions"], 1);
        assert_ne!(result["source_sha256"], plain["source_sha256"]);
    }
    #[test]
    fn conflicting_source_signatures_are_rejected_by_native_arena() {
        let result = call(json!({"op":"plan","source":{"nodes":[],"functions":[
            {"name":"f","params":[],"result":{"kind":"bool"}},
            {"name":"f","params":[],"result":{"kind":"integer"}}
        ]}}));
        assert_eq!(result["status"], "error");
        assert!(result["detail"].as_str().unwrap().contains('f'));
    }
}

#[cfg(test)]
mod application_tests {
    use super::*;
    fn call(source: Value, op: &str) -> Value {
        serde_json::from_str(&query_json(&json!({"op":op,"source":source}).to_string())).unwrap()
    }
    fn source() -> Value {
        json!({"functions":[{"name":"f","params":[{"kind":"integer"}],"result":{"kind":"bool"}}],
            "nodes":[{"op":"integer","value":"7"},{"op":"apply","function":0,"arguments":[0]}],
            "assertions":[{"node":1}]})
    }
    #[test]
    fn applications_plan_with_native_types_and_require_interpretation_for_replay() {
        assert_eq!(call(source(), "plan")["status"], "ok");
        let replay = call(source(), "replay");
        assert_eq!(replay["status"], "unknown");
        assert_eq!(replay["reason"], "unassigned_query_dependency");
    }
    #[test]
    fn application_indices_arity_and_argument_types_are_checked() {
        let mut value = source();
        value["nodes"][1]["function"] = json!(1);
        assert_eq!(call(value, "plan")["status"], "error");
        let mut value = source();
        value["nodes"][1]["arguments"] = json!([]);
        assert_eq!(call(value, "plan")["status"], "error");
        let mut value = source();
        value["nodes"][0] = json!({"op":"bool","value":true});
        assert_eq!(call(value, "plan")["status"], "error");
        let mut value = source();
        value["nodes"][1]["arguments"] = json!([1]);
        assert_eq!(call(value, "plan")["status"], "error");
    }
}

#[cfg(test)]
mod replay_tests {
    use super::*;
    fn call(request: Value) -> Value {
        serde_json::from_str(&query_json(&request.to_string())).unwrap()
    }
    fn request(value: bool) -> Value {
        json!({"op":"replay","source":{
        "functions":[{"name":"f","params":[{"kind":"integer"}],"result":{"kind":"bool"}}],
        "nodes":[{"op":"integer","value":"7"},{"op":"apply","function":0,"arguments":[0]}],
        "assertions":[{"node":1}]},"functions":[{"function":0,"interpretation":{
            "params":[{"kind":"integer"}],"result":{"kind":"bool"},
            "default":{"kind":"bool","value":false},"entries":[{
                "arguments":[{"kind":"integer","value":"7"}],"value":{"kind":"bool","value":value}}]
        }}]})
    }
    #[test]
    fn supplied_interpretations_replay_every_original_application() {
        let accepted = call(request(true));
        assert_eq!(accepted["status"], "verified");
        assert_eq!(accepted["original_terms_checked"], 1);
        assert_eq!(call(request(false))["status"], "rejected");
        let mut value = request(true);
        value["source"]["nodes"]
            .as_array_mut()
            .unwrap()
            .push(json!({"op":"bool","value":false}));
        value["source"]["assertions"]
            .as_array_mut()
            .unwrap()
            .push(json!({"node":2}));
        value["plan"] = json!({"kind":"exact","targets":[1]});
        assert_eq!(call(value)["status"], "rejected");
    }
    #[test]
    fn declaration_aliases_share_binding_and_duplicate_bindings_are_rejected() {
        let mut value = request(true);
        let declaration = value["source"]["functions"][0].clone();
        value["source"]["functions"]
            .as_array_mut()
            .unwrap()
            .push(declaration);
        value["source"]["nodes"][1]["function"] = json!(1);
        assert_eq!(call(value.clone())["status"], "verified");
        let mut duplicate = value["functions"][0].clone();
        duplicate["function"] = json!(1);
        value["functions"].as_array_mut().unwrap().push(duplicate);
        assert_eq!(call(value)["status"], "error");
        let mut value = request(true);
        value["functions"][0]["interpretation"] = json!({
            "params":[{"kind":"integer"}],"result":{"kind":"integer"},
            "default":{"kind":"integer","value":"0"},"entries":[]
        });
        let mismatch = call(value);
        assert_eq!(mismatch["status"], "error");
        assert!(
            mismatch["detail"]
                .as_str()
                .unwrap()
                .contains("signature differs")
        );
    }
}
