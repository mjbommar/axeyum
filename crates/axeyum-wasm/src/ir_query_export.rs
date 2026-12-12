//! Admitted complete-query SMT-LIB serialization and source identity mapping.
use super::*;
use axeyum_smtlib::{ExportLimit, ExportLimits, write_script_canonical_with_limits};

#[derive(Clone, Copy, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
pub(super) struct Options {
    nodes: u64,
    edges: u64,
    numeric_bits: u64,
    name_bytes: u64,
    sort_components: u64,
    work: u64,
    storage: u64,
    output_bytes: u64,
    result_bytes: u64,
}
impl Default for Options {
    fn default() -> Self {
        Self {
            nodes: MAX_NATIVE_NODES,
            edges: 131_072,
            numeric_bits: u64::from(MAX_WIDTH),
            name_bytes: MAX_BYTES as u64,
            sort_components: 65_536,
            work: MAX_WORK,
            storage: 67_108_864,
            output_bytes: 4_194_304,
            result_bytes: 4_194_304,
        }
    }
}
impl Options {
    fn native(self) -> ExportLimits {
        ExportLimits {
            nodes: self.nodes,
            edges: self.edges,
            numeric_bits: self.numeric_bits,
            name_bytes: self.name_bytes,
            sort_components: self.sort_components,
            work: self.work,
            storage: self.storage,
            output_bytes: self.output_bytes,
        }
    }
    pub(super) fn validate(self) -> Result<(), Failure> {
        let ceilings = ExportLimits::default();
        if self.nodes > ceilings.nodes
            || self.edges > ceilings.edges
            || self.numeric_bits > ceilings.numeric_bits
            || self.name_bytes > ceilings.name_bytes
            || self.sort_components > ceilings.sort_components
            || self.work > ceilings.work
            || self.storage > ceilings.storage
            || self.output_bytes > ceilings.output_bytes
            || self.result_bytes > 4_194_304
        {
            return Err(input("SMT-LIB export limits exceed supported ceilings"));
        }
        Ok(())
    }
    pub(super) fn capabilities() -> Value {
        let ceilings = ExportLimits::default();
        json!({"defaults":Self::default(),"ceilings":{"nodes":ceilings.nodes,"edges":ceilings.edges,"numeric_bits":ceilings.numeric_bits,"name_bytes":ceilings.name_bytes,"sort_components":ceilings.sort_components,"work":ceilings.work,"storage":ceilings.storage,"output_bytes":ceilings.output_bytes,"result_bytes":4194304},"semantics":"logical planning/formatting reservations plus appended script and serialized response limits; independent construction limits apply"})
    }
}
fn decline(limit: ExportLimit) -> Failure {
    Failure::Resource(match limit {
        ExportLimit::Nodes => "smtlib_export_node_limit",
        ExportLimit::Edges => "smtlib_export_edge_limit",
        ExportLimit::NumericBits => "smtlib_export_precision_limit",
        ExportLimit::NameBytes => "smtlib_export_name_byte_limit",
        ExportLimit::SortComponents => "smtlib_export_sort_limit",
        ExportLimit::Work => "smtlib_export_work_limit",
        ExportLimit::Storage => "smtlib_export_storage_limit",
        ExportLimit::OutputBytes => "smtlib_export_output_byte_limit",
    })
}
pub(super) fn execute(
    source: Source,
    limits: Options,
    expected: Option<String>,
) -> Result<Value, Failure> {
    let mut budget = axeyum_ir::poly_big::admitted::Budget::new(
        axeyum_ir::poly_big::admitted::Limits::default(),
    );
    execute_in_mode(
        source,
        Policy::Full,
        None,
        vec![],
        expected,
        None,
        vec![],
        &mut budget,
        Some(limits),
    )
}
struct CountOutput {
    remaining: u64,
}
impl std::io::Write for CountOutput {
    fn write(&mut self, text: &[u8]) -> std::io::Result<usize> {
        let bytes = text.len() as u64;
        if bytes > self.remaining {
            return Err(std::io::ErrorKind::WriteZero.into());
        }
        self.remaining -= bytes;
        Ok(text.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}
pub(super) fn run(
    source: &Source,
    dag: &OwnedDag,
    plan: &QueryPlan,
    mut result: Value,
    limits: Options,
) -> Result<Value, Failure> {
    let remaining = limits
        .result_bytes
        .checked_sub(384)
        .ok_or(Failure::Resource("smtlib_export_result_byte_limit"))?;
    let mut native = limits.native();
    let symbols = dag.arena.symbols().count() as u64;
    let functions = dag.arena.functions().count() as u64;
    let declared = result["function_declarations"]
        .as_array()
        .map_or(0, Vec::len) as u64;
    let count = symbols
        .saturating_add(functions)
        .saturating_add(declared)
        .saturating_add(source.nodes.len() as u64);
    let work = count.saturating_mul(128);
    native.work = native
        .work
        .checked_sub(work)
        .ok_or(Failure::Resource("smtlib_export_work_limit"))?;
    let storage = count
        .saturating_mul(512)
        .saturating_add(limits.result_bytes.saturating_mul(2));
    native.storage = native
        .storage
        .checked_sub(storage)
        .ok_or(Failure::Resource("smtlib_export_storage_limit"))?;
    let mut source_nodes = BTreeMap::new();
    for (index, node) in source.nodes.iter().enumerate() {
        if variable_name(node).is_some()
            && let TermNode::Symbol(symbol) = dag.arena.node(dag.terms[index])
        {
            source_nodes
                .entry(*symbol)
                .or_insert_with(Vec::new)
                .push(index);
        }
    }
    let mut declarations = BTreeMap::new();
    if let Some(ids) = result["function_declarations"].as_array() {
        for (index, id) in ids.iter().enumerate() {
            let id = id
                .as_u64()
                .ok_or_else(|| input("invalid native function declaration receipt"))?;
            declarations.entry(id).or_insert_with(Vec::new).push(index);
        }
    }
    let terms = plan
        .planned_terms()
        .iter()
        .map(|entry| entry.term)
        .collect::<Vec<_>>();
    let exported =
        write_script_canonical_with_limits(&dag.arena, &terms, native).map_err(decline)?;
    result["status"] = json!("ok");
    result["assurance"] = json!("native_smtlib_serialization");
    result["logic"] = json!("ALL");
    result["export_limits"] = json!(limits);
    result["symbol_map"] = json!(exported.symbols.into_iter().map(|entry|json!({"native_index":entry.symbol.index(),"source_name":entry.source_name,"exported_name":entry.exported_name,"source_nodes":source_nodes.remove(&entry.symbol).unwrap_or_default()})).collect::<Vec<_>>());
    result["function_map"] = json!(exported.functions.into_iter().map(|entry|json!({"native_index":entry.function.index(),"source_name":entry.source_name,"exported_name":entry.exported_name,"declarations":declarations.remove(&(entry.function.index() as u64)).unwrap_or_default()})).collect::<Vec<_>>());
    result["sort_map"] = json!(exported.sorts.into_iter().map(|entry|json!({"native_index":entry.sort.index(),"source_name":entry.source_name,"exported_name":entry.exported_name})).collect::<Vec<_>>());
    result["smtlib"] = json!(exported.script);
    // Reserve the common query envelope added by query_json before serializing.
    serde_json::to_writer(CountOutput { remaining }, &result)
        .map_err(|_| Failure::Resource("smtlib_export_result_byte_limit"))?;
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use axeyum_ir::{FuncValue, eval};
    fn call(request: Value) -> Value {
        serde_json::from_str(&query_json(&request.to_string())).unwrap()
    }
    fn source() -> Value {
        json!({"functions":[{"name":"same name","params":[{"kind":"bool"}],"result":{"kind":"bool"}}],"nodes":[{"op":"bool_variable","name":"same name"},{"op":"bool_variable","name":"same name"},{"op":"apply","function":0,"arguments":[0]},{"op":"binary","kind":"eq","lhs":1,"rhs":2}],"assertions":[{"node":3,"label":"original"}],"assumptions":[{"node":0,"label":"assumed"}]})
    }
    #[test]
    fn complete_query_export_preserves_roles_aliases_digest_and_model_names() {
        let source = source();
        let result = call(json!({"op":"export_smtlib","source":source}));
        assert_eq!(result["status"], "ok", "{result}");
        assert_eq!(result["assurance"], "native_smtlib_serialization");
        assert_eq!(result["kernel_admitted"], false);
        assert!(result.get("verdict").is_none());
        assert_eq!(result["symbol_map"].as_array().unwrap().len(), 1);
        assert_eq!(result["symbol_map"][0]["source_nodes"], json!([0, 1]));
        assert_eq!(result["function_map"][0]["declarations"], json!([0]));
        assert_ne!(
            result["symbol_map"][0]["exported_name"],
            result["function_map"][0]["exported_name"]
        );
        let planned = call(json!({"op":"plan","source":source}));
        assert_eq!(result["source_sha256"], planned["source_sha256"]);
        assert_eq!(result["plan"], planned["plan"]);
        assert_eq!(result["plan"]["planned_terms"].as_array().unwrap().len(), 2);
        let script = result["smtlib"].as_str().unwrap();
        assert!(script.starts_with("(set-logic ALL)\n"));
        let parsed = axeyum_smtlib::parse_script(script).unwrap();
        assert_eq!(parsed.assertions.len(), 2);
        let symbol = parsed
            .arena
            .find_symbol(result["symbol_map"][0]["exported_name"].as_str().unwrap())
            .unwrap();
        let function = parsed
            .arena
            .find_function(result["function_map"][0]["exported_name"].as_str().unwrap())
            .unwrap();
        for value in [false, true] {
            for returned in [false, true] {
                let mut assignment = Assignment::new();
                assignment.set(symbol, axeyum_ir::Value::Bool(value));
                assignment.set_function(
                    function,
                    FuncValue::constant(vec![Sort::Bool], Sort::Bool, u128::from(returned)),
                );
                let values = parsed
                    .assertions
                    .iter()
                    .map(|&root| eval(&parsed.arena, root, &assignment).unwrap())
                    .collect::<Vec<_>>();
                assert_eq!(
                    values,
                    vec![
                        axeyum_ir::Value::Bool(value == returned),
                        axeyum_ir::Value::Bool(value)
                    ]
                );
            }
        }
        let wrong = call(
            json!({"op":"export_smtlib","source":source,"expected_source_sha256":"0".repeat(64)}),
        );
        assert_eq!(wrong["status"], "error");
        let bound = call(
            json!({"op":"export_smtlib","source":source,"expected_source_sha256":result["source_sha256"]}),
        );
        assert_eq!(bound["smtlib"], result["smtlib"]);
    }
    #[test]
    fn export_limits_decline_without_partial_scripts_and_enforce_ceilings() {
        for (limits, reason) in [
            (json!({"nodes":0}), "smtlib_export_node_limit"),
            (json!({"edges":0}), "smtlib_export_edge_limit"),
            (json!({"name_bytes":0}), "smtlib_export_name_byte_limit"),
            (json!({"sort_components":0}), "smtlib_export_sort_limit"),
            (json!({"work":0}), "smtlib_export_work_limit"),
            (json!({"storage":0}), "smtlib_export_storage_limit"),
            (json!({"output_bytes":0}), "smtlib_export_output_byte_limit"),
            (json!({"result_bytes":0}), "smtlib_export_result_byte_limit"),
        ] {
            let result = call(json!({"op":"export_smtlib","source":source(),"limits":limits}));
            assert_eq!(result["status"], "unknown", "{result}");
            assert_eq!(result["reason"], reason);
            assert!(result.get("smtlib").is_none());
            assert!(result.get("symbol_map").is_none());
        }
        for limits in [
            json!({"nodes":131073}),
            json!({"result_bytes":4194305}),
            json!({"unknown_limit":1}),
        ] {
            let result = call(json!({"op":"export_smtlib","source":source(),"limits":limits}));
            assert_eq!(result["status"], "error", "{result}");
        }
    }
    #[test]
    fn serialized_response_allowance_counts_mapping_escaping_before_success() {
        let mut source = source();
        let name = "quoted \" backslash \\ name";
        source["functions"][0]["name"] = json!(name);
        source["nodes"][0]["name"] = json!(name);
        source["nodes"][1]["name"] = json!(name);
        let full = call(json!({"op":"export_smtlib","source":source}));
        assert_eq!(full["status"], "ok", "{full}");
        assert_eq!(full["symbol_map"][0]["source_name"], name);
        let response_bytes = full.to_string().len() as u64;
        assert!(response_bytes > 768);
        let refused = call(
            json!({"op":"export_smtlib","source":source,"limits":{"result_bytes":response_bytes/2}}),
        );
        assert_eq!(refused["status"], "unknown", "{refused}");
        assert_eq!(refused["reason"], "smtlib_export_result_byte_limit");
        assert!(refused.get("smtlib").is_none());
        assert!(refused.get("symbol_map").is_none());
    }

    #[test]
    fn promoted_reals_and_exact_string_values_export_with_original_sorts() {
        for nodes in [
            json!([{"op":"real_variable","name":"r"},{"op":"real","numerator":"170141183460469231731687303715884105728","denominator":"3"},{"op":"binary","kind":"eq","lhs":0,"rhs":1}]),
            json!([{"op":"string_variable","name":"s"},{"op":"string","code_points":[0,55296,196607]},{"op":"binary","kind":"eq","lhs":0,"rhs":1}]),
        ] {
            let sequence = nodes[0]["op"] == "string_variable";
            let result = call(
                json!({"op":"export_smtlib","source":{"nodes":nodes,"assertions":[{"node":2}]}}),
            );
            assert_eq!(result["status"], "ok", "{result}");
            let parsed = axeyum_smtlib::parse_script(result["smtlib"].as_str().unwrap()).unwrap();
            // The native parser packs Seq declarations and adds one canonical
            // well-formedness assertion. Count that encoding fact explicitly.
            assert_eq!(parsed.uses_bounded_strings, sequence);
            assert_eq!(parsed.assertions.len(), if sequence { 2 } else { 1 });
            let syntax = axeyum_smtlib::read_all(result["smtlib"].as_str().unwrap()).unwrap();
            assert_eq!(
                syntax
                    .iter()
                    .filter(|command| command
                        .list()
                        .and_then(|items| items.first())
                        .and_then(axeyum_smtlib::SExpr::atom)
                        == Some("assert"))
                    .count(),
                1
            );
            assert_eq!(result["symbol_map"][0]["source_nodes"], json!([0]));
        }
    }
}
