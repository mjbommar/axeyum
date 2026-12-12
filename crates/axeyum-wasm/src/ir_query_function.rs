//! Checked scalar interpretation import and evaluation, shared with query literals.
use super::*;
use axeyum_ir::poly_big::admitted::{Budget, Error, Limits};

#[derive(Clone, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub(in crate::ir) enum ScalarSort {
    Bool,
    Integer,
    Real,
    BitVector { width: u32 },
    Float { exp: u32, sig: u32 },
    RoundingMode,
}
impl ScalarSort {
    pub(in crate::ir) fn native(&self) -> Result<Sort, Failure> {
        Ok(match self {
            Self::Bool => Sort::Bool,
            Self::Integer => Sort::Int,
            Self::Real => Sort::Real,
            Self::RoundingMode => Sort::RoundingMode,
            Self::Float { exp, sig } => {
                if *exp <= 1 || *sig <= 1 {
                    return Err(input("invalid floating-point format"));
                }
                let width = exp
                    .checked_add(*sig)
                    .ok_or(Failure::Resource("function_float_width_limit"))?;
                if width > MAX_WIDTH {
                    return Err(Failure::Resource("function_float_width_limit"));
                }
                Sort::Float {
                    exp: *exp,
                    sig: *sig,
                }
            }
            Self::BitVector { width } if *width > 0 && *width <= MAX_WIDTH => Sort::BitVec(*width),
            Self::BitVector { .. } => {
                return Err(input("function bit-vector width outside limits"));
            }
        })
    }
}
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Row {
    arguments: Vec<Literal>,
    value: Literal,
}
#[derive(Deserialize, Serialize)]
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
pub(in crate::ir) struct Declaration {
    name: String,
    params: Vec<ScalarSort>,
    result: ScalarSort,
    #[serde(skip)]
    completion: bool,
}
pub(in crate::ir) fn retain_source_declarations(declarations: &mut Vec<Declaration>) {
    declarations.retain(|declaration| !declaration.completion);
}
/// Append sorted, deduplicated operation-owned completion signatures.
pub(in crate::ir) fn append_completions(
    nodes: &[Node],
    declarations: &mut Vec<Declaration>,
) -> Result<(), Failure> {
    retain_source_declarations(declarations);
    if nodes.len() > MAX_NODES {
        return Err(Failure::Resource("ir_node_limit"));
    }
    if declarations.len() > MAX_NODES {
        return Err(Failure::Resource("function_declaration_count_limit"));
    }
    let mut keys = std::collections::BTreeMap::new();
    for node in nodes {
        if let Node::FpSelect { kind, exp, sig, .. } = node {
            arithmetic::select_expansion(*exp, *sig)?;
            for name in kind.completion_names(*exp, *sig) {
                keys.insert(name, (Vec::new(), ScalarSort::BitVector { width: 1 }));
            }
        }
        if let Node::FpToBitVector {
            exp,
            sig,
            width,
            signed,
            rounding,
            ..
        } = node
        {
            arithmetic::to_integer_expansion(*exp, *sig, *width)?;
            keys.insert(
                arithmetic::integer_completion_name(*exp, *sig, *width, *signed, *rounding),
                (
                    vec![ScalarSort::Float {
                        exp: *exp,
                        sig: *sig,
                    }],
                    ScalarSort::BitVector { width: *width },
                ),
            );
        }
        if let Node::FpToReal { exp, sig, .. } = node {
            arithmetic::real_expansion(*exp, *sig)?;
            keys.insert(
                arithmetic::real_completion_name(*exp, *sig),
                (
                    vec![ScalarSort::Float {
                        exp: *exp,
                        sig: *sig,
                    }],
                    ScalarSort::Real,
                ),
            );
        }
    }
    if declarations.len().saturating_add(keys.len()) > MAX_NODES {
        return Err(Failure::Resource("function_declaration_count_limit"));
    }
    let names = declarations
        .iter()
        .map(|d| d.name.as_str())
        .collect::<std::collections::BTreeSet<_>>();
    if keys.keys().any(|key| names.contains(key.as_str())) {
        return Err(input(
            "source function name conflicts with an operation completion",
        ));
    }
    for (name, (params, result)) in keys {
        declarations.push(Declaration {
            name,
            params,
            result,
            completion: true,
        });
    }
    Ok(())
}
/// Declare source-owned signatures through the native arena's conflict checks.
pub(in crate::ir) fn declare(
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
        functions.push(if declaration.completion {
            arena.declare_internal_fun(&declaration.name, &params, result)?
        } else {
            arena.declare_fun(&declaration.name, &params, result)?
        });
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
pub(in crate::ir) fn parse(value: &Literal, budget: &mut Budget) -> Result<NativeValue, Failure> {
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
        Literal::String { code_points } => {
            strings::validate(code_points)?;
            charge(code_points.len(), budget)?;
            NativeValue::Seq(
                code_points
                    .iter()
                    .map(|point| NativeValue::Bv {
                        width: 18,
                        value: u128::from(*point),
                    })
                    .collect(),
            )
        }
        Literal::Array { .. } | Literal::Sequence { .. } => {
            return Err(input("function interpretations require scalar literals"));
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
    let result_sort = function.result();
    let value = project_value(&value, result_sort, &mut 0, budget)?;
    Ok(
        json!({"status":"ok","value":value,"result_sort":sort_json(result_sort)?,"normalized_entries":function.value_entries().count(),
        "semantics":"exact scalar interpretation evaluation; numeric aliases use last definition; no theorem admission"}),
    )
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Binding {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    function: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    function_name: Option<String>,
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
        let id = match (binding.function, binding.function_name.as_deref()) {
            (Some(index), None) => *declarations
                .get(index)
                .ok_or_else(|| input("function binding target outside source declarations"))?,
            (None, Some(target)) => {
                name(target)?;
                charge(target.len(), budget)?;
                budget
                    .admit_boundary(
                        (declarations.len() as u64)
                            .saturating_mul(target.len() as u64)
                            .saturating_add(1),
                        0,
                        0,
                    )
                    .map_err(import_error)?;
                *declarations
                    .iter()
                    .find(|id| arena.function(**id).0 == target)
                    .ok_or_else(|| {
                        input("named function binding target outside source declarations")
                    })?
            }
            _ => return Err(input("function binding requires exactly one index or name")),
        };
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

/// Describe wire binding targets from validated native declarations.
pub(in crate::ir) fn descriptions(
    ids: &[axeyum_ir::FuncId],
    arena: &TermArena,
) -> Result<Value, Failure> {
    let rows = ids.iter().enumerate().map(|(index, id)| {
        let (name, params, result) = arena.function(*id);
        let mut row=json!({"function":index,"name":name,"params":params.iter().copied().map(sort_json).collect::<Result<Vec<_>,_>>()?,
            "result":sort_json(result)?});
        if arena.find_internal_function(name)==Some(*id) { row["completion"]=json!(true); }
        Ok(row)
    }).collect::<Result<Vec<Value>, Failure>>()?;
    Ok(json!(rows))
}

fn wire_slots(count: &mut usize, additional: usize, budget: &mut Budget) -> Result<(), Failure> {
    *count = count
        .checked_add(additional)
        .ok_or(Failure::Resource("query_model_node_limit"))?;
    if *count > MAX_NODES {
        return Err(Failure::Resource("query_model_node_limit"));
    }
    charge(additional, budget)
}
pub(in crate::ir) fn project_value(
    value: &NativeValue,
    sort: Sort,
    total: &mut u64,
    budget: &mut Budget,
) -> Result<Literal, Failure> {
    if matches!(sort, Sort::Float { .. } | Sort::RoundingMode) {
        let canonical = value
            .scalar_at_sort_admitted(sort, budget)
            .map_err(replay_error)?;
        return solve::literal(&canonical, total, budget);
    }
    if value.sort() != sort {
        return Err(input("native function model value sort mismatch"));
    }
    solve::literal(value, total, budget)
}
/// Project source-owned native function models; omitted native interpretations
/// remain absent and therefore cannot satisfy original replay completeness.
pub(super) fn project(
    declarations: &[Declaration],
    arena: &TermArena,
    model: &axeyum_solver::Model,
    total: &mut u64,
    count: &mut usize,
    budget: &mut Budget,
) -> Result<Vec<Binding>, Failure> {
    if declarations.is_empty() {
        return Ok(Vec::new());
    }
    charge(declarations.len(), budget)?;
    let mut seen = std::collections::BTreeSet::new();
    let mut projected = Vec::new();
    for (index, declaration) in declarations.iter().enumerate() {
        let id = if declaration.completion {
            arena.find_internal_function(&declaration.name)
        } else {
            arena.find_function(&declaration.name)
        }
        .ok_or_else(|| input("source function missing from native arena"))?;
        if !seen.insert(id) {
            continue;
        }
        let Some(value) = model.function(id) else {
            continue;
        };
        let (_, params, result) = arena.function(id);
        if value.params() != params || value.result() != result {
            return Err(input("native function model signature differs from source"));
        }
        wire_slots(count, params.len().saturating_add(1), budget)?;
        let default = value
            .default_scalar_admitted(budget)
            .map_err(replay_error)?;
        let default = project_value(&default, result, total, budget)?;
        let size = if value.uses_value_storage() {
            value.value_entries().count()
        } else {
            value.entries().count()
        };
        if size > MAX_NODES {
            return Err(Failure::Resource("query_model_node_limit"));
        }
        charge(size, budget)?;
        let mut entries = Vec::with_capacity(size);
        if value.uses_value_storage() {
            for (key, value) in value.value_entries() {
                if key.len() != params.len() {
                    return Err(input("native function model key arity mismatch"));
                }
                wire_slots(count, key.len().saturating_add(1), budget)?;
                let arguments = key
                    .iter()
                    .zip(params)
                    .map(|(value, sort)| project_value(value, *sort, total, budget))
                    .collect::<Result<Vec<_>, _>>()?;
                entries.push(Row {
                    arguments,
                    value: project_value(value, result, total, budget)?,
                });
            }
        } else {
            let encoded = |sort| match sort {
                Sort::Bool | Sort::BitVec(1..=128) | Sort::RoundingMode => true,
                Sort::Float { exp, sig } => exp.checked_add(sig).is_some_and(|width| width <= 128),
                _ => false,
            };
            if !encoded(result) || params.iter().any(|sort| !encoded(*sort)) {
                return Err(input(
                    "native scalar-code function model signature mismatch",
                ));
            }
            for (key, value) in value.entries() {
                if key.len() != params.len() {
                    return Err(input("native function model key arity mismatch"));
                }
                wire_slots(count, key.len().saturating_add(1), budget)?;
                let arguments = key
                    .iter()
                    .zip(params)
                    .map(|(code, sort)| {
                        project_value(
                            &NativeValue::from_scalar_code(*sort, *code),
                            *sort,
                            total,
                            budget,
                        )
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let value = project_value(
                    &NativeValue::from_scalar_code(result, value),
                    result,
                    total,
                    budget,
                )?;
                entries.push(Row { arguments, value });
            }
        }
        projected.push(Binding {
            function: Some(index),
            function_name: None,
            interpretation: Interpretation {
                params: declaration.params.clone(),
                result: declaration.result.clone(),
                default,
                entries,
            },
        });
    }
    Ok(projected)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn named_function_source() -> Value {
        json!({"functions":[{"name":"f","params":[{"kind":"bool"}],"result":{"kind":"bool"}}],
            "nodes":[{"op":"bool_variable","name":"p"},{"op":"apply","function":0,"arguments":[0]}],
            "assertions":[{"node":1}]})
    }
    #[test]
    fn native_signatures_and_named_interpretations_replay_original_terms() {
        let source = named_function_source();
        let call = |request: Value| -> Value {
            serde_json::from_str(&crate::ir::query_json(&request.to_string())).unwrap()
        };
        let plan = call(json!({"op":"plan","source":source}));
        assert_eq!(plan["status"], "ok", "{plan}");
        assert_eq!(
            plan["function_signatures"],
            json!([{"function":0,"name":"f","params":[{"kind":"bool"}],"result":{"kind":"bool"}}])
        );
        let build: Value = serde_json::from_str(&crate::ir::ir_json(
            &json!({"op":"build",
            "nodes":source["nodes"],"functions":source["functions"]})
            .to_string(),
        ))
        .unwrap();
        assert_eq!(build["function_signatures"], plan["function_signatures"]);
        for (value, status) in [(true, "verified"), (false, "rejected")] {
            let replay = call(
                json!({"op":"replay","source":source,"bindings":[{"node":0,"value":{"kind":"bool","value":true}}],
                "functions":[{"function_name":"f","interpretation":{"params":[{"kind":"bool"}],"result":{"kind":"bool"},"default":{"kind":"bool","value":value}}}]}),
            );
            assert_eq!(replay["status"], status, "{replay}");
            if status == "verified" {
                assert_eq!(replay["original_terms_checked"], 1);
            } else {
                assert_eq!(replay["reason"], "unsatisfied_original_term");
            }
        }
    }
    #[test]
    fn named_function_lookup_is_admitted_before_search() {
        let mut arena = TermArena::new();
        let ids = (0..128)
            .map(|index| {
                arena
                    .declare_fun(
                        &format!("{}-{index}", "f".repeat(120)),
                        &[Sort::Bool],
                        Sort::Bool,
                    )
                    .unwrap()
            })
            .collect::<Vec<_>>();
        let interpretation = json!({"params":[{"kind":"bool"}],"result":{"kind":"bool"},"default":{"kind":"bool","value":true}});
        let indexed: Binding =
            serde_json::from_value(json!({"function":127,"interpretation":interpretation}))
                .unwrap();
        let named: Binding = serde_json::from_value(
            json!({"function_name":arena.function(ids[127]).0,"interpretation":interpretation}),
        )
        .unwrap();
        let limits = Limits {
            work: 1000,
            ..Limits::default()
        };
        assert!(import_bindings(&[indexed], &ids, &arena, &mut Budget::new(limits)).is_ok());
        assert!(matches!(
            import_bindings(&[named], &ids, &arena, &mut Budget::new(limits)),
            Err(Failure::Resource("function_admission_limit"))
        ));
    }
    #[test]
    fn function_binding_selectors_are_unambiguous_and_native_aliases_cannot_duplicate() {
        let interpretation = json!({"params":[{"kind":"bool"}],"result":{"kind":"bool"},"default":{"kind":"bool","value":true}});
        let source = named_function_source();
        let request = |functions: Value| -> Value {
            serde_json::from_str(&crate::ir::query_json(
                &json!({"op":"replay","source":source,"functions":functions}).to_string(),
            ))
            .unwrap()
        };
        for selector in [
            json!({}),
            json!({"function":0,"function_name":"f"}),
            json!({"function_name":"absent"}),
            json!({"function_name":""}),
        ] {
            let mut binding = selector;
            binding["interpretation"] = interpretation.clone();
            let result = request(json!([binding]));
            assert_eq!(result["status"], "error", "{result}");
        }
        let result = request(json!([{"function":0,"interpretation":interpretation},
            {"function_name":"f","interpretation":interpretation}]));
        assert_eq!(result["status"], "error", "{result}");
        assert!(
            result["detail"]
                .as_str()
                .unwrap()
                .contains("duplicate interpretation")
        );
    }
    #[test]
    fn fp_and_rounding_function_bits_follow_owning_signatures() {
        for (sort, key, argument, expected) in [
            (
                json!({"kind":"float","exp":2,"sig":3}),
                "01101",
                "11111",
                "01110",
            ),
            (json!({"kind":"rounding_mode"}), "111", "110", "100"),
        ] {
            let width = key.len();
            let request = json!({"op":"apply_function","interpretation":{
                "params":[sort.clone()],"result":sort.clone(),
                "default":{"kind":"bit_vector","bits":"0".repeat(width)},
                "entries":[{"arguments":[{"kind":"bit_vector","bits":key}],
                    "value":{"kind":"bit_vector","bits":argument}}]},
                "arguments":[{"kind":"bit_vector","bits":argument}]});
            let result: Value = serde_json::from_str(&query_json(&request.to_string())).unwrap();
            assert_eq!(result["status"], "ok", "{result}");
            assert_eq!(result["result_sort"], sort);
            assert_eq!(
                result["value"],
                json!({"kind":"bit_vector","bits":expected})
            );
        }
    }
    #[test]
    fn fp_signature_admission_distinguishes_invalid_formats_from_limits() {
        for (exp, sig, status) in [
            (1, 24, "error"),
            (8, 1, "error"),
            (4096, 2, "unknown"),
            (u32::MAX, 2, "unknown"),
        ] {
            let value = json!({"op":"build","functions":[{"name":"f","params":[],
                "result":{"kind":"float","exp":exp,"sig":sig}}],"nodes":[]});
            let result: Value = serde_json::from_str(&ir_json(&value.to_string())).unwrap();
            assert_eq!(result["status"], status, "{result}");
        }
    }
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
