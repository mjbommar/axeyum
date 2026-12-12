//! Native scalar search followed by admitted, source-owned model projection.
use super::*;
use axeyum_solver::{CheckResult, Model, SolverConfig};
use std::time::Duration;

#[derive(Deserialize)]
#[serde(default, deny_unknown_fields)]
pub(super) struct Options {
    timeout_ms: u32,
    conflicts: u32,
    native_nodes: u32,
    cnf_variables: u32,
    cnf_clauses: u32,
    prove_unsat: bool,
}
impl Default for Options {
    fn default() -> Self {
        Self {
            timeout_ms: 3000,
            conflicts: 10_000,
            native_nodes: 16_384,
            cnf_variables: 262_144,
            cnf_clauses: 1_000_000,
            prove_unsat: true,
        }
    }
}
impl Options {
    pub(super) fn validate(&self) -> Result<(), Failure> {
        if self.timeout_ms == 0
            || self.timeout_ms > 60_000
            || self.conflicts > 1_000_000
            || u64::from(self.native_nodes) > MAX_NATIVE_NODES
            || self.cnf_variables > 262_144
            || self.cnf_clauses > 1_000_000
        {
            return Err(input("query search limits exceed the admitted ceilings"));
        }
        Ok(())
    }
    fn native(&self) -> SolverConfig {
        SolverConfig::new()
            .with_timeout(Duration::from_millis(u64::from(self.timeout_ms)))
            .with_resource_limit(u64::from(self.conflicts))
            .with_node_budget(u64::from(self.native_nodes))
            .with_cnf_variable_budget(u64::from(self.cnf_variables))
            .with_cnf_clause_budget(u64::from(self.cnf_clauses))
            .with_prove_unsat(self.prove_unsat)
    }
    fn json(&self) -> Value {
        json!({"timeout_ms":self.timeout_ms,"conflicts":self.conflicts.to_string(),
            "native_nodes":self.native_nodes.to_string(),"cnf_variables":self.cnf_variables.to_string(),
            "cnf_clauses":self.cnf_clauses.to_string(),"prove_unsat":self.prove_unsat,
            "timeout_semantics":"cooperative native deadline; worker termination supplies external cancellation"})
    }
}
fn reserve(value: &NativeValue, total: &mut u64) -> Result<(), Failure> {
    let bits = match value {
        NativeValue::Seq(elements) => {
            if elements.len() > strings::MAX_ELEMENTS as usize {
                return Err(Failure::Resource("ir_string_length_limit"));
            }
            18 * u64::try_from(elements.len())
                .map_err(|_| Failure::Resource("query_model_storage_limit"))?
        }
        NativeValue::Bool(_) => 1,
        NativeValue::Bv { width, .. } => u64::from(*width),
        NativeValue::WideBv(value) => u64::from(value.width()),
        NativeValue::Int(value) => u64::from(128 - value.unsigned_abs().leading_zeros()).max(1),
        NativeValue::WideInt(value) => value.bits().max(1),
        NativeValue::Real(value) => {
            let (n, d) = value.component_bits();
            n.max(1).saturating_add(d.max(1))
        }
        NativeValue::RealAlgebraic(value) => return algebraic::reserve(value, total),
        _ => return Err(Failure::Resource("query_model_sort_not_projected")),
    };
    if !matches!(value, NativeValue::Seq(_)) && bits > u64::from(MAX_WIDTH) {
        return Err(Failure::Resource("query_model_precision_limit"));
    }
    *total = total.saturating_add(bits);
    if *total > MAX_BITS {
        return Err(Failure::Resource("query_model_storage_limit"));
    }
    Ok(())
}
pub(super) fn literal(
    value: &NativeValue,
    total: &mut u64,
    allowance: &mut axeyum_ir::poly_big::admitted::Budget,
) -> Result<Literal, Failure> {
    let before = *total;
    reserve(value, total)?;
    let output_bits = total.saturating_sub(before);
    allowance
        .admit_boundary(
            output_bits.saturating_add(1),
            output_bits.saturating_mul(32).saturating_add(256),
            0,
        )
        .map_err(|_| Failure::Resource("query_model_projection_admission_limit"))?;
    if let NativeValue::RealAlgebraic(value) = value {
        return algebraic::project(value, allowance);
    }
    let refused = |_| Failure::Resource("query_model_projection_admission_limit");
    Ok(match value {
        value @ NativeValue::Seq(_) => Literal::String {
            code_points: strings::points(value)?,
        },
        NativeValue::Bool(value) => {
            allowance.admit_boundary(1, 128, 1).map_err(refused)?;
            Literal::Bool { value: *value }
        }
        NativeValue::Int(value) => {
            let bits = u64::from(128 - value.unsigned_abs().leading_zeros()).max(1);
            allowance
                .admit_boundary(bits + 1, 256, bits)
                .map_err(refused)?;
            Literal::Integer {
                value: allowance
                    .format_integer_decimal(&BigInt::from(*value))
                    .map_err(refused)?,
            }
        }
        NativeValue::WideInt(value) => Literal::Integer {
            value: allowance
                .format_integer_decimal(value.big())
                .map_err(refused)?,
        },
        NativeValue::Real(value) => {
            let (n, d) = value.component_bits();
            allowance
                .admit_boundary(
                    n.saturating_add(d).saturating_add(1),
                    n.saturating_add(d).saturating_add(128).saturating_mul(8),
                    n.max(d),
                )
                .map_err(refused)?;
            let exact = value.to_big_rational();
            let (numerator, denominator) =
                allowance.format_rational_decimal(&exact).map_err(refused)?;
            Literal::Real {
                numerator,
                denominator,
            }
        }
        NativeValue::Bv { width, value } => {
            allowance
                .admit_boundary(
                    u64::from(*width) + 1,
                    u64::from(*width) * 16 + 128,
                    u64::from(*width),
                )
                .map_err(refused)?;
            Literal::BitVector {
                bits: format!("{value:0width$b}", width = *width as usize),
            }
        }
        NativeValue::WideBv(value) => {
            let width = u64::from(value.width());
            allowance
                .admit_boundary(width + 1, width * 16 + 128, width)
                .map_err(refused)?;
            Literal::BitVector {
                bits: value
                    .to_lsb_bits()
                    .into_iter()
                    .rev()
                    .map(|bit| if bit { '1' } else { '0' })
                    .collect(),
            }
        }
        _ => return Err(Failure::Resource("query_model_sort_not_projected")),
    })
}
fn fraction(
    value: Rational,
    total: &mut u64,
    allowance: &mut axeyum_ir::poly_big::admitted::Budget,
) -> Result<Fraction, Failure> {
    let Literal::Real {
        numerator,
        denominator,
    } = literal(&NativeValue::Real(value), total, allowance)?
    else {
        return Err(input("native rational model projection invariant"));
    };
    Ok(Fraction {
        numerator,
        denominator,
    })
}
struct ProjectedModel {
    bindings: Vec<Binding>,
    divisions: Vec<DivisionChoice>,
    functions: Vec<function::Binding>,
    wire: Value,
}
fn projection(
    source: &Source,
    dag: &OwnedDag,
    model: &Model,
    allowance: &mut axeyum_ir::poly_big::admitted::Budget,
) -> Result<ProjectedModel, Failure> {
    let mut bindings = Vec::new();
    let mut divisions = Vec::new();
    // Prefer a generic source alias so full BV18 payloads remain representable
    // even when the same native symbol also has a legacy String wire alias.
    allowance
        .admit_boundary(
            (source.nodes.len() as u64 + 1) * 16,
            source.nodes.len() as u64 * 64,
            0,
        )
        .map_err(|_| Failure::Resource("query_model_projection_admission_limit"))?;
    let mut selected = BTreeMap::new();
    for (index, node) in source.nodes.iter().enumerate() {
        if variable_name(node).is_none() {
            continue;
        }
        let TermNode::Symbol(symbol) = dag.arena.node(dag.terms[index]) else {
            return Err(input("native model source symbol invariant"));
        };
        let previous = selected.entry(symbol.index()).or_insert(index);
        if matches!(node, Node::SequenceVariable { .. })
            && !matches!(source.nodes[*previous], Node::SequenceVariable { .. })
        {
            *previous = index;
        }
    }
    let mut bits = 0;
    let mut wire = Vec::new();
    let mut value_count = input_node_count(&source.nodes);
    for (index, node) in source.nodes.iter().enumerate() {
        if variable_name(node).is_none() {
            continue;
        }
        let TermNode::Symbol(symbol) = dag.arena.node(dag.terms[index]) else {
            return Err(input("native model source symbol invariant"));
        };
        if selected.get(&symbol.index()) != Some(&index) {
            continue;
        }
        let Some(value) = model.get_ref(*symbol) else {
            continue;
        };
        let additional = match (node, value) {
            (Node::ArrayVariable { .. }, _) => arrays::native_nodes(value)?,
            (Node::SequenceVariable { .. }, NativeValue::Seq(elements)) => {
                elements.len().saturating_add(1)
            }
            _ => 1,
        };
        value_count = value_count.saturating_add(additional);
        if value_count > MAX_NODES {
            return Err(Failure::Resource("query_model_node_limit"));
        }
        let value = if let Node::ArrayVariable { index, element, .. } = node {
            arrays::project(value, index, element, &mut bits, allowance)?
        } else if let Node::SequenceVariable { element, .. } = node {
            sequences::project(value, element, &mut bits, allowance)?
        } else {
            function::project_value(
                value,
                dag.arena.sort_of(dag.terms[index]),
                &mut bits,
                allowance,
            )?
        };
        wire.push(json!({"node":index,"name":variable_name(node),"value":value}));
        bindings.push(Binding { node: index, value });
    }
    let functions = function::project(
        &source.functions,
        &dag.arena,
        model,
        &mut bits,
        &mut value_count,
        allowance,
    )?;
    let mut choices = Vec::new();
    for (numerator, quotient) in model.real_div_zeros() {
        value_count = value_count.saturating_add(2);
        if value_count > MAX_NODES {
            return Err(Failure::Resource("query_model_node_limit"));
        }
        let numerator = fraction(numerator, &mut bits, allowance)?;
        let quotient = fraction(quotient, &mut bits, allowance)?;
        choices.push(json!({"numerator":numerator,"quotient":quotient}));
        divisions.push(DivisionChoice {
            numerator,
            quotient,
        });
    }
    let wire = json!({"bindings":wire,"real_div_zero":choices,"functions":functions,
        "interpretation":"native assigned source symbols and functions; request-local aliases share one binding"});
    Ok(ProjectedModel {
        bindings,
        divisions,
        functions,
        wire,
    })
}
#[allow(clippy::too_many_arguments)]
pub(super) fn run(
    source: Source,
    policy: Policy,
    mut dag: OwnedDag,
    query: Query,
    plan: QueryPlan,
    mut result: Value,
    options: Options,
    allowance: &mut axeyum_ir::poly_big::admitted::Budget,
) -> Result<Value, Failure> {
    options.validate()?;
    let terms = plan.solver_terms().collect::<Vec<_>>();
    result["assurance"] = json!("native_scalar_solver_verdict");
    result["search_limits"] = options.json();
    result["proof_exported"] = json!(false);
    result["submitted_terms"] = json!(terms.len());
    if dag.arena.len() as u64 > u64::from(options.native_nodes) {
        result["status"] = json!("unknown");
        result["reason"] = json!("query_search_node_limit");
        return Ok(result);
    }
    let native = axeyum_solver::solve(&mut dag.arena, &terms, &options.native());
    match native {
        Ok(CheckResult::Unsat) => {
            result["status"] = json!("unsat");
            result["conclusion_scope"] =
                json!("the full original conjunction; submitted terms are its conjuncts");
        }
        Ok(CheckResult::Unknown(reason)) => {
            result["status"] = json!("unknown");
            result["reason"] = json!(format!("{:?}", reason.kind));
            result["detail"] = json!(reason.detail);
        }
        Err(error) => {
            result["status"] = json!("error");
            result["detail"] = json!(error.to_string());
        }
        Ok(CheckResult::Sat(model)) => {
            let ProjectedModel {
                bindings,
                divisions,
                functions,
                wire: model_json,
            } = projection(&source, &dag, &model, allowance)?;
            let digest = result["source_sha256"]
                .as_str()
                .ok_or_else(|| input("missing source digest"))?
                .to_owned();
            let replay = execute_in(
                source,
                policy,
                Some(bindings),
                divisions,
                Some(digest),
                None,
                functions,
                allowance,
            )?;
            if replay["status"] == "verified" {
                result["status"] = json!("sat");
                result["model"] = model_json;
                result["assurance"] = json!("native_scalar_solver_and_original_assignment_replay");
                result["original_terms_checked"] = json!(query.solver_term_count());
            } else {
                result["status"] = json!("unknown");
                result["reason"] = json!("projected_original_model_not_verified");
            }
            result["model_replay"] = replay;
        }
    }
    if result.to_string().len() > 4_194_304 {
        return Err(Failure::Resource("query_result_byte_limit"));
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn call(request: Value) -> Value {
        serde_json::from_str(&query_json(&request.to_string())).unwrap()
    }
    #[test]
    fn native_search_projects_an_exact_algebraic_model_and_replays_it() {
        let source = json!({"nodes":[
            {"op":"real_variable","name":"x"},
            {"op":"binary","kind":"real_mul","lhs":0,"rhs":0},
            {"op":"real","numerator":"2","denominator":"1"},
            {"op":"binary","kind":"eq","lhs":1,"rhs":2}
        ],"assertions":[{"node":3}]});
        let result = call(json!({"op":"solve","source":source}));
        assert_eq!(result["status"], "sat", "{result}");
        assert_eq!(
            result["model"]["bindings"][0]["value"]["kind"],
            "algebraic_real"
        );
        assert_eq!(result["model_replay"]["status"], "verified");
        assert_eq!(result["original_terms_checked"], 1);
    }
    #[test]
    fn native_search_projects_each_admitted_scalar_sort() {
        let fixtures = [
            (
                json!({"op":"bool_variable","name":"p"}),
                json!({"op":"bool","value":true}),
                json!({"kind":"bool","value":true}),
            ),
            (
                json!({"op":"bit_vector_variable","name":"x","width":8}),
                json!({"op":"bit_vector","bits":"00101010"}),
                json!({"kind":"bit_vector","bits":"00101010"}),
            ),
            (
                json!({"op":"integer_variable","name":"i"}),
                json!({"op":"integer","value":"-7"}),
                json!({"kind":"integer","value":"-7"}),
            ),
            (
                json!({"op":"real_variable","name":"r"}),
                json!({"op":"real","numerator":"1","denominator":"3"}),
                json!({"kind":"real","numerator":"1","denominator":"3"}),
            ),
        ];
        let wide_bits = format!("1{}", "0".repeat(128));
        let mut fixtures = fixtures.to_vec();
        fixtures.push((
            json!({"op":"string_variable","name":"text"}),
            json!({"op":"string","code_points":[0,65,55296,196607]}),
            json!({"kind":"string","code_points":[0,65,55296,196607]}),
        ));
        fixtures.push((
            json!({"op":"sequence_variable","name":"xs","element":{"kind":"bit_vector","width":18}}),
            json!({"op":"sequence","element":{"kind":"bit_vector","width":18},"elements":[{"kind":"bit_vector","bits":"000000000001000001"}]}),
            json!({"kind":"sequence","element":{"kind":"bit_vector","width":18},"elements":[{"kind":"bit_vector","bits":"000000000001000001"}]}),
        ));
        fixtures.push((
            json!({"op":"bit_vector_variable","name":"wide","width":129}),
            json!({"op":"bit_vector","bits":wide_bits}),
            json!({"kind":"bit_vector","bits":wide_bits}),
        ));
        let mut kinds = std::collections::BTreeSet::new();
        for (symbol, value, expected) in fixtures {
            kinds.insert(expected["kind"].as_str().unwrap().to_owned());
            let source = json!({"nodes":[symbol,value,{"op":"binary","kind":"eq","lhs":0,"rhs":1}],"assertions":[{"node":2,"label":"original"}]});
            let result = call(json!({"op":"solve","source":source}));
            assert_eq!(result["status"], "sat", "{result}");
            assert_eq!(result["model"]["bindings"][0]["node"], 0);
            assert_eq!(result["model"]["bindings"][0]["value"], expected);
            assert_eq!(result["model_replay"]["status"], "verified");
            assert_eq!(result["original_terms_checked"], 1);
            assert_eq!(result["kernel_admitted"], false);
            assert_eq!(result["proof_exported"], false);
        }
        // Algebraic values are produced by a polynomial constraint, rather
        // than by a scalar literal node. Exercise the advertised fifth kind.
        let algebraic_source = json!({"nodes":[
            {"op":"real_variable","name":"a"},
            {"op":"binary","kind":"real_mul","lhs":0,"rhs":0},
            {"op":"real","numerator":"2","denominator":"1"},
            {"op":"binary","kind":"eq","lhs":1,"rhs":2}
        ],"assertions":[{"node":3}]});
        let algebraic = call(json!({"op":"solve","source":algebraic_source}));
        assert_eq!(algebraic["status"], "sat", "{algebraic}");
        let kind = algebraic["model"]["bindings"][0]["value"]["kind"]
            .as_str()
            .unwrap();
        assert_eq!(kind, "algebraic_real");
        kinds.insert(kind.to_owned());
        assert_eq!(algebraic["model_replay"]["status"], "verified");
        assert_eq!(algebraic["original_terms_checked"], 1);
        let division = json!({"nodes":[{"op":"real","numerator":"1","denominator":"2"},{"op":"real","numerator":"0","denominator":"1"},{"op":"binary","kind":"real_div","lhs":0,"rhs":1},{"op":"real","numerator":"7","denominator":"1"},{"op":"binary","kind":"eq","lhs":2,"rhs":3}],"assertions":[{"node":4}]});
        let searched = call(json!({"op":"solve","source":division}));
        assert_eq!(searched["status"], "sat", "{searched}");
        assert_eq!(searched["model_replay"]["status"], "verified");
        assert!(
            searched["model"]["real_div_zero"]
                .as_array()
                .unwrap()
                .iter()
                .any(|v| v["numerator"]["numerator"] == "1"
                    && v["numerator"]["denominator"] == "2"
                    && v["quotient"]["numerator"] == "7")
        );
        let array_source = json!({"nodes":[{"op":"array_variable","name":"a","index":{"kind":"bool"},"element":{"kind":"integer"}},{"op":"integer","value":"7"},{"op":"const_array","index":{"kind":"bool"},"value":1},{"op":"binary","kind":"eq","lhs":0,"rhs":2}],"assertions":[{"node":3}]});
        let array = call(json!({"op":"solve","source":array_source}));
        assert_eq!(array["status"], "sat", "{array}");
        assert_eq!(array["model_replay"]["status"], "verified");
        kinds.insert(
            array["model"]["bindings"][0]["value"]["kind"]
                .as_str()
                .unwrap()
                .to_owned(),
        );
        let caps = call(json!({"op":"capabilities"}));
        assert_eq!(
            kinds,
            caps["binding_kinds"]
                .as_array()
                .unwrap()
                .iter()
                .map(|v| v.as_str().unwrap().to_owned())
                .collect()
        );
    }
    #[test]
    fn search_preserves_unsat_scope_and_native_alias_identity() {
        let source = json!({"nodes":[{"op":"bool_variable","name":"p"},{"op":"unary","kind":"not","arg":0}],"scopes":[{"parent":0,"label":"provenance"}],"assertions":[{"node":0,"scope":1,"label":"p"}],"assumptions":[{"node":1,"label":"not-p"}]});
        let result = call(json!({"op":"solve","source":source}));
        assert_eq!(result["status"], "unsat", "{result}");
        assert_eq!(result["submitted_terms"], 2);
        assert_eq!(result["plan"]["planned_terms"][0]["scope"], 1);
        assert_eq!(result["plan"]["planned_terms"][1]["role"], "assumption");
        assert_eq!(result["proof_exported"], false);
        assert!(result.get("model").is_none());
        let aliased = json!({"nodes":[{"op":"bool_variable","name":"p"},{"op":"bool_variable","name":"p"}],"assertions":[{"node":0},{"node":1}]});
        let result = call(json!({"op":"solve","source":aliased}));
        assert_eq!(result["status"], "sat", "{result}");
        assert_eq!(result["model"]["bindings"].as_array().unwrap().len(), 1);
        assert_eq!(result["original_terms_checked"], 2);
    }
    #[test]
    fn search_limits_and_expected_source_are_explicit() {
        let source = json!({"nodes":[{"op":"bool","value":true}],"assertions":[{"node":0}]});
        let planned = call(json!({"op":"plan","source":source}));
        let result = call(
            json!({"op":"solve","source":source,"expected_source_sha256":planned["source_sha256"],"limits":{"native_nodes":0}}),
        );
        assert_eq!(result["status"], "unknown", "{result}");
        assert_eq!(result["reason"], "query_search_node_limit");
        for limits in [
            json!({"timeout_ms":0}),
            json!({"conflicts":1_000_001}),
            json!({"cnf_variables":262_145}),
            json!({"cnf_clauses":1_000_001}),
            json!({"native_nodes":16_385}),
            json!({"unexpected":true}),
        ] {
            assert_eq!(
                call(json!({"op":"solve","source":source,"limits":limits}))["status"],
                "error"
            );
        }
        assert_eq!(
            call(json!({"op":"solve","source":source,"expected_source_sha256":"bad"}))["status"],
            "error"
        );
    }
    #[test]
    fn fp_and_rounding_symbol_models_project_and_replay() {
        for (variable, bits, canonical, conversion) in [
            (
                json!({"op":"float_variable","name":"x","exp":2,"sig":3}),
                31_u128,
                "01110",
                json!({"op":"float_from_bits","arg":1,"exp":2,"sig":3}),
            ),
            (
                json!({"op":"rounding_mode_variable","name":"x"}),
                7_u128,
                "100",
                json!({"op":"rounding_mode_from_bits","arg":1}),
            ),
        ] {
            let source: Source = serde_json::from_value(json!({"nodes":[variable,
                {"op":"bit_vector","bits":canonical},conversion,
                {"op":"binary","kind":"eq","lhs":0,"rhs":2}],
                "assertions":[{"node":3}]}))
            .unwrap();
            let dag = construct(&source.nodes).unwrap();
            let TermNode::Symbol(symbol) = dag.arena.node(dag.terms[0]) else {
                panic!("symbol")
            };
            let mut model = Model::new();
            model.set(
                *symbol,
                NativeValue::Bv {
                    width: canonical.len() as u32,
                    value: bits,
                },
            );
            let mut budget = axeyum_ir::poly_big::admitted::Budget::new(Default::default());
            let ProjectedModel {
                bindings,
                divisions,
                functions,
                wire,
            } = projection(&source, &dag, &model, &mut budget).unwrap();
            assert_eq!(wire["bindings"][0]["value"]["bits"], canonical);
            let replay = execute_in(
                source,
                Policy::Full,
                Some(bindings),
                divisions,
                None,
                None,
                functions,
                &mut budget,
            )
            .unwrap();
            assert_eq!(replay["status"], "verified", "{replay}");
        }
    }
    #[test]
    fn projection_preserves_interpretations_without_inventing_assignments() {
        let source: Source = serde_json::from_value(
            json!({"nodes":[{"op":"bool_variable","name":"p"}],"assertions":[{"node":0}]}),
        )
        .unwrap();
        let dag = construct(&source.nodes).unwrap();
        let mut model = Model::new();
        let key = Rational::wide_new(i128::MIN, -1).unwrap();
        let value = Rational::wide_new(1, i128::MIN).unwrap();
        model.set_real_div_zero(key, value);
        let ProjectedModel {
            bindings,
            divisions,
            functions,
            wire,
        } = projection(
            &source,
            &dag,
            &model,
            &mut axeyum_ir::poly_big::admitted::Budget::new(Default::default()),
        )
        .unwrap();
        assert!(bindings.is_empty());
        assert_eq!(
            wire["real_div_zero"][0]["numerator"]["numerator"],
            key.to_big_rational().numer().to_string()
        );
        assert_eq!(
            wire["real_div_zero"][0]["quotient"]["denominator"],
            value.to_big_rational().denom().to_string()
        );
        let replay = execute(
            source,
            Policy::Full,
            Some(bindings),
            divisions,
            None,
            None,
            functions,
        )
        .unwrap();
        assert_eq!(replay["status"], "unknown");
        assert_eq!(replay["reason"], "unassigned_query_dependency");
    }
    #[test]
    fn model_component_precision_is_admitted_before_projection() {
        let huge = BigInt::from(1_u8) << MAX_WIDTH as usize;
        let value = NativeValue::from_wide_int(axeyum_ir::WideInt::from_big(huge));
        assert!(matches!(
            literal(
                &value,
                &mut 0,
                &mut axeyum_ir::poly_big::admitted::Budget::new(Default::default())
            ),
            Err(Failure::Resource("query_model_precision_limit"))
        ));
        let n = (BigInt::from(1_u8) << 2048_usize) + 1;
        let d = BigInt::from(1_u8) << 2048_usize;
        let value = Rational::from_big_rational(&BigRational::new(n, d)).unwrap();
        assert!(matches!(
            literal(
                &NativeValue::Real(value),
                &mut 0,
                &mut axeyum_ir::poly_big::admitted::Budget::new(Default::default())
            ),
            Err(Failure::Resource("query_model_precision_limit"))
        ));
        let mut total = MAX_BITS;
        assert!(matches!(
            literal(
                &NativeValue::Bool(true),
                &mut total,
                &mut axeyum_ir::poly_big::admitted::Budget::new(Default::default())
            ),
            Err(Failure::Resource("query_model_storage_limit"))
        ));
    }
}

#[cfg(test)]
mod function_model_tests {
    use super::*;
    #[test]
    fn generic_model_elements_are_counted_before_value_projection() {
        let mut nodes = vec![json!({"op":"bool","value":true}); MAX_NODES - 49];
        nodes.push(json!({"op":"sequence_variable","name":"xs","element":{"kind":"bool"}}));
        let source: Source = serde_json::from_value(json!({"nodes":nodes})).unwrap();
        let shapes = admit(&source.nodes).unwrap();
        let mut arena = TermArena::new();
        let mut terms = Vec::new();
        for node in source.nodes.iter().cloned() {
            terms.push(node.native(&mut arena, &terms).unwrap());
        }
        let symbol = arena.find_symbol("xs").unwrap();
        let mut model = Model::new();
        model.set(symbol, NativeValue::Seq(vec![NativeValue::Bool(true); 49]));
        let dag = OwnedDag {
            arena,
            terms,
            shapes,
        };
        let mut budget = axeyum_ir::poly_big::admitted::Budget::new(Default::default());
        assert!(matches!(
            projection(&source, &dag, &model, &mut budget),
            Err(Failure::Resource("query_model_node_limit"))
        ));
        model.set(symbol, NativeValue::Seq(vec![NativeValue::Bool(true); 47]));
        assert!(
            projection(
                &source,
                &dag,
                &model,
                &mut axeyum_ir::poly_big::admitted::Budget::new(Default::default())
            )
            .is_ok()
        );
    }

    #[test]
    fn generic_sequence_model_aliases_keep_full_bv18_payloads_and_replay() {
        for generic_first in [true, false] {
            for elements in [vec![], vec![0x3ffff_u128]] {
                let generic = json!({"op":"sequence_variable","name":"xs","element":{"kind":"bit_vector","width":18}});
                let string = json!({"op":"string_variable","name":"xs"});
                let nodes = if generic_first {
                    vec![generic, string]
                } else {
                    vec![string, generic]
                };
                let source: Source = serde_json::from_value(json!({"nodes":[
                    nodes[0],nodes[1],{"op":"binary","kind":"eq","lhs":0,"rhs":1}
                ],"assertions":[{"node":2}]}))
                .unwrap();
                let shapes = admit(&source.nodes).unwrap();
                let mut arena = TermArena::new();
                let mut terms = Vec::new();
                for node in source.nodes.iter().cloned() {
                    terms.push(node.native(&mut arena, &terms).unwrap());
                }
                let symbol = arena.find_symbol("xs").unwrap();
                let mut model = Model::new();
                model.set(
                    symbol,
                    NativeValue::Seq(
                        elements
                            .iter()
                            .map(|value| NativeValue::Bv {
                                width: 18,
                                value: *value,
                            })
                            .collect(),
                    ),
                );
                let dag = OwnedDag {
                    arena,
                    terms,
                    shapes,
                };
                let mut budget = axeyum_ir::poly_big::admitted::Budget::new(Default::default());
                let ProjectedModel {
                    bindings,
                    divisions,
                    functions,
                    wire,
                } = projection(&source, &dag, &model, &mut budget).unwrap();
                assert_eq!(wire["bindings"][0]["value"]["kind"], "sequence");
                assert_eq!(
                    wire["bindings"][0]["node"],
                    if generic_first { 0 } else { 1 }
                );
                let result = execute_in(
                    source,
                    Policy::Full,
                    Some(bindings),
                    divisions,
                    None,
                    None,
                    functions,
                    &mut budget,
                )
                .unwrap();
                assert_eq!(result["status"], "verified", "{result}");
            }
        }
    }

    #[test]
    fn string_models_project_and_replay_exact_code_points_including_empty() {
        for code_points in [vec![], vec![0_u32, 65, 0xd800, 0x0002_ffff]] {
            let source: Source = serde_json::from_value(json!({
                "construction_limits":ConstructionLimits::capabilities()["ceilings"],"nodes":[
                {"op":"string_variable","name":"text"},{"op":"string","code_points":code_points},
                {"op":"binary","kind":"eq","lhs":0,"rhs":1}],"assertions":[{"node":2}]}))
            .unwrap();
            let digest = crate::byte_digest(&serde_json::to_vec(&source).unwrap());
            let shapes =
                admit_with_limits(&source.nodes, &[], source.construction_limits.unwrap()).unwrap();
            let mut arena = TermArena::new();
            let mut terms = Vec::new();
            for node in source.nodes.iter().cloned() {
                terms.push(node.native(&mut arena, &terms).unwrap());
            }
            let symbol = arena.find_symbol("text").unwrap();
            let mut model = Model::new();
            model.set(
                symbol,
                NativeValue::Seq(
                    code_points
                        .iter()
                        .map(|point| NativeValue::Bv {
                            width: 18,
                            value: u128::from(*point),
                        })
                        .collect(),
                ),
            );
            let dag = OwnedDag {
                arena,
                terms,
                shapes,
            };
            let mut budget = axeyum_ir::poly_big::admitted::Budget::new(Default::default());
            let ProjectedModel {
                bindings,
                divisions,
                functions,
                wire,
            } = projection(&source, &dag, &model, &mut budget).unwrap();
            assert_eq!(
                wire["bindings"][0]["value"],
                json!({"kind":"string","code_points":code_points})
            );
            let result = execute_in(
                source,
                Policy::Full,
                Some(bindings),
                divisions,
                Some(digest.clone()),
                None,
                functions,
                &mut budget,
            )
            .unwrap();
            assert_eq!(result["status"], "verified", "{result}");
            assert_eq!(result["source_sha256"], digest);
        }
    }

    #[test]
    fn nullary_fp_selection_models_project_and_replay() {
        let mut source: Source = serde_json::from_value(json!({
            "construction_limits":ConstructionLimits::capabilities()["ceilings"],"nodes":[
            {"op":"bit_vector","bits":"0".repeat(32)},
            {"op":"bit_vector","bits":format!("{:032b}",0x8000_0000_u32)},
            {"op":"fp_select","kind":"min","lhs":0,"rhs":1,"exp":8,"sig":24},
            {"op":"fp_select","kind":"min","lhs":0,"rhs":1,"exp":8,"sig":24},
            {"op":"float_from_bits","arg":1,"exp":8,"sig":24},
            {"op":"binary","kind":"eq","lhs":2,"rhs":4},
            {"op":"binary","kind":"eq","lhs":2,"rhs":3}],"assertions":[{"node":5},{"node":6}]}))
        .unwrap();
        let digest = crate::byte_digest(&serde_json::to_vec(&source).unwrap());
        function::append_completions(&source.nodes, &mut source.functions).unwrap();
        let mut budget = axeyum_ir::poly_big::admitted::Budget::new(Default::default());
        let mut arena = TermArena::new();
        let ids = function::declare(&source.functions, &mut arena, &mut budget).unwrap();
        assert_eq!(ids.len(), 2);
        let sorts = ids
            .iter()
            .map(|id| arena.function(*id).2)
            .collect::<Vec<_>>();
        let shapes =
            admit_with_limits(&source.nodes, &sorts, source.construction_limits.unwrap()).unwrap();
        let mut terms = Vec::new();
        for node in source.nodes.iter().cloned() {
            terms.push(
                node.native_with_functions(&mut arena, &terms, &ids)
                    .unwrap(),
            );
        }
        assert_eq!(terms[2], terms[3]);
        let mut model = Model::new();
        for id in ids {
            let sign = u128::from(arena.function(id).0.ends_with(".pos_neg"));
            model.set_function(
                id,
                axeyum_ir::FuncValue::constant(vec![], Sort::BitVec(1), sign),
            );
        }
        let dag = OwnedDag {
            arena,
            terms,
            shapes,
        };
        let ProjectedModel {
            bindings,
            divisions,
            functions,
            wire,
        } = projection(&source, &dag, &model, &mut budget).unwrap();
        assert_eq!(wire["functions"].as_array().unwrap().len(), 2);
        let result = execute_in(
            source,
            Policy::Full,
            Some(bindings),
            divisions,
            Some(digest.clone()),
            None,
            functions,
            &mut budget,
        )
        .unwrap();
        assert_eq!(result["status"], "verified", "{result}");
        assert_eq!(result["source_sha256"], digest);
        assert_eq!(result["original_terms_checked"], 2);
    }

    #[test]
    fn mixed_real_and_bv_completion_models_project_and_replay() {
        let mut source: Source = serde_json::from_value(
            json!({"construction_limits":ConstructionLimits::capabilities()["ceilings"],"nodes":[
            {"op":"bit_vector","bits":format!("{:032b}",0x7fc0_0000_u32)},
            {"op":"fp_to_real","arg":0,"exp":8,"sig":24},
            {"op":"real","numerator":"7","denominator":"1"},
            {"op":"binary","kind":"eq","lhs":1,"rhs":2},
            {"op":"fp_to_bit_vector","arg":0,"exp":8,"sig":24,"width":8},
            {"op":"bit_vector","bits":"00101010"},{"op":"binary","kind":"eq","lhs":4,"rhs":5}],
            "assertions":[{"node":3},{"node":6}]}),
        )
        .unwrap();
        let digest = crate::byte_digest(&serde_json::to_vec(&source).unwrap());
        function::append_completions(&source.nodes, &mut source.functions).unwrap();
        let mut budget = axeyum_ir::poly_big::admitted::Budget::new(Default::default());
        let mut arena = TermArena::new();
        let ids = function::declare(&source.functions, &mut arena, &mut budget).unwrap();
        let sorts = ids
            .iter()
            .map(|id| arena.function(*id).2)
            .collect::<Vec<_>>();
        let shapes =
            admit_with_limits(&source.nodes, &sorts, source.construction_limits.unwrap()).unwrap();
        let mut terms = Vec::new();
        for node in source.nodes.iter().cloned() {
            terms.push(
                node.native_with_functions(&mut arena, &terms, &ids)
                    .unwrap(),
            );
        }
        let dag = OwnedDag {
            arena,
            terms,
            shapes,
        };
        let mut model = Model::new();
        for id in ids {
            let value = if dag.arena.function(id).2 == Sort::Real {
                axeyum_ir::FuncValue::from_scalar_entries_admitted(
                    &[Sort::Float { exp: 8, sig: 24 }],
                    Sort::Real,
                    &NativeValue::Real(Rational::integer(7)),
                    &[],
                    &mut budget,
                )
                .unwrap()
            } else {
                axeyum_ir::FuncValue::constant(
                    vec![Sort::Float { exp: 8, sig: 24 }],
                    Sort::BitVec(8),
                    42,
                )
            };
            model.set_function(id, value);
        }
        let ProjectedModel {
            bindings,
            divisions,
            functions,
            wire,
        } = projection(&source, &dag, &model, &mut budget).unwrap();
        assert_eq!(wire["functions"].as_array().unwrap().len(), 2);
        let result = execute_in(
            source,
            Policy::Full,
            Some(bindings),
            divisions,
            Some(digest.clone()),
            None,
            functions,
            &mut budget,
        )
        .unwrap();
        assert_eq!(result["status"], "verified", "{result}");
        assert_eq!(result["source_sha256"], digest);
        assert_eq!(result["original_terms_checked"], 2);
    }
    #[test]
    fn generated_completion_models_project_and_replay_with_original_source_digest() {
        let mut source: Source = serde_json::from_value(
            json!({"construction_limits":ConstructionLimits::capabilities()["ceilings"],"nodes":[
            {"op":"bit_vector","bits":format!("{:032b}",0x7fc0_0000_u32)},
            {"op":"fp_to_bit_vector","arg":0,"exp":8,"sig":24,"width":8},
            {"op":"bit_vector","bits":"00101010"},{"op":"binary","kind":"eq","lhs":1,"rhs":2}],
            "assertions":[{"node":3}]}),
        )
        .unwrap();
        let digest = crate::byte_digest(&serde_json::to_vec(&source).unwrap());
        function::append_completions(&source.nodes, &mut source.functions).unwrap();
        let mut budget = axeyum_ir::poly_big::admitted::Budget::new(Default::default());
        let mut arena = TermArena::new();
        let ids = function::declare(&source.functions, &mut arena, &mut budget).unwrap();
        let sorts = ids
            .iter()
            .map(|id| arena.function(*id).2)
            .collect::<Vec<_>>();
        let shapes =
            admit_with_limits(&source.nodes, &sorts, source.construction_limits.unwrap()).unwrap();
        let mut terms = Vec::new();
        for node in source.nodes.iter().cloned() {
            terms.push(
                node.native_with_functions(&mut arena, &terms, &ids)
                    .unwrap(),
            );
        }
        let dag = OwnedDag {
            arena,
            terms,
            shapes,
        };
        let mut model = Model::new();
        model.set_function(
            ids[0],
            axeyum_ir::FuncValue::constant(
                vec![Sort::Float { exp: 8, sig: 24 }],
                Sort::BitVec(8),
                42,
            ),
        );
        let ProjectedModel {
            bindings,
            divisions,
            functions,
            wire,
        } = projection(&source, &dag, &model, &mut budget).unwrap();
        assert_eq!(wire["functions"][0]["function"], 0);
        let result = execute_in(
            source,
            Policy::Full,
            Some(bindings),
            divisions,
            Some(digest.clone()),
            None,
            functions,
            &mut budget,
        )
        .unwrap();
        assert_eq!(result["status"], "verified", "{result}");
        assert_eq!(result["source_sha256"], digest);
        assert_eq!(result["function_signatures"].as_array().unwrap().len(), 1);
    }
    fn source() -> Source {
        serde_json::from_value(json!({"functions":[{
            "name":"f","params":[{"kind":"bool"}],"result":{"kind":"bool"}}],
            "nodes":[{"op":"bool","value":true},{"op":"apply","function":0,"arguments":[0]}],
            "assertions":[{"node":1}]}))
        .unwrap()
    }
    #[test]
    fn native_function_defaults_and_rows_project_then_replay_original_query() {
        let source = source();
        let mut budget = axeyum_ir::poly_big::admitted::Budget::new(Default::default());
        let mut arena = TermArena::new();
        let ids = function::declare(&source.functions, &mut arena, &mut budget).unwrap();
        let shapes = admit_with_functions(&source.nodes, &[Sort::Bool]).unwrap();
        let mut terms = Vec::new();
        for node in source.nodes.iter().cloned() {
            terms.push(
                node.native_with_functions(&mut arena, &terms, &ids)
                    .unwrap(),
            );
        }
        let dag = OwnedDag {
            arena,
            terms,
            shapes,
        };
        let mut model = Model::new();
        model.set_function(
            ids[0],
            axeyum_ir::FuncValue::constant(vec![Sort::Bool], Sort::Bool, 0).define(&[1], 1),
        );
        let ProjectedModel {
            bindings,
            divisions,
            functions,
            wire,
        } = projection(&source, &dag, &model, &mut budget).unwrap();
        assert_eq!(wire["functions"][0]["function"], 0);
        assert_eq!(
            wire["functions"][0]["interpretation"]["default"],
            json!({"kind":"bool","value":false})
        );
        assert_eq!(
            wire["functions"][0]["interpretation"]["entries"][0]["arguments"],
            json!([{"kind":"bool","value":true}])
        );
        let before = budget.usage().work;
        let replay = execute_in(
            source,
            Policy::Full,
            Some(bindings),
            divisions,
            None,
            None,
            functions,
            &mut budget,
        )
        .unwrap();
        assert_eq!(replay["status"], "verified");
        assert!(budget.usage().work > before);
    }
    #[test]
    fn native_search_exports_and_replays_function_interpretations() {
        let result = execute(
            source(),
            Policy::Full,
            None,
            vec![],
            None,
            Some(Options::default()),
            vec![],
        )
        .unwrap();
        assert_eq!(result["status"], "sat", "{result}");
        assert_eq!(result["model_replay"]["status"], "verified");
        assert_eq!(result["model"]["functions"].as_array().unwrap().len(), 1);
    }
}

#[cfg(test)]
mod full_value_function_tests {
    use super::*;
    fn project_and_replay(source: Source, interpretation: axeyum_ir::FuncValue) -> Value {
        assert!(interpretation.uses_value_storage());
        let mut budget = axeyum_ir::poly_big::admitted::Budget::new(Default::default());
        let mut arena = TermArena::new();
        let ids = function::declare(&source.functions, &mut arena, &mut budget).unwrap();
        let result_sorts = ids
            .iter()
            .map(|id| arena.function(*id).2)
            .collect::<Vec<_>>();
        let shapes = admit_with_functions(&source.nodes, &result_sorts).unwrap();
        let mut terms = Vec::new();
        for node in source.nodes.iter().cloned() {
            terms.push(
                node.native_with_functions(&mut arena, &terms, &ids)
                    .unwrap(),
            );
        }
        let dag = OwnedDag {
            arena,
            terms,
            shapes,
        };
        let mut model = Model::new();
        model.set_function(ids[0], interpretation);
        let ProjectedModel {
            bindings,
            divisions,
            functions,
            wire,
        } = projection(&source, &dag, &model, &mut budget).unwrap();
        let before = budget.usage().work;
        let result = execute_in(
            source,
            Policy::Full,
            Some(bindings),
            divisions,
            None,
            None,
            functions,
            &mut budget,
        )
        .unwrap();
        assert_eq!(result["status"], "verified", "{result}");
        assert!(budget.usage().work > before);
        wire
    }
    #[test]
    fn wide_function_defaults_keys_and_results_survive_model_roundtrip() {
        let a = (BigInt::from(1) << 200_usize) + BigInt::from(17);
        let b = &a + BigInt::from(1);
        let source = serde_json::from_value(json!({
            "functions":[{"name":"wide","params":[{"kind":"integer"}],"result":{"kind":"integer"}}],
            "nodes":[{"op":"integer","value":a.to_string()},{"op":"apply","function":0,"arguments":[0]},
                {"op":"integer","value":b.to_string()},{"op":"binary","kind":"eq","lhs":1,"rhs":2}],
            "assertions":[{"node":3}]})).unwrap();
        let av = NativeValue::from_wide_int(axeyum_ir::WideInt::from_big(a.clone()));
        let bv = NativeValue::from_wide_int(axeyum_ir::WideInt::from_big(b.clone()));
        let interpretation =
            axeyum_ir::FuncValue::constant_value(vec![Sort::Int], Sort::Int, av.clone())
                .define_value(&[av], bv);
        let wire = project_and_replay(source, interpretation);
        let interpretation = &wire["functions"][0]["interpretation"];
        assert_eq!(
            interpretation["default"],
            json!({"kind":"integer","value":a.to_string()})
        );
        assert_eq!(
            interpretation["entries"][0]["arguments"][0]["value"],
            a.to_string()
        );
        assert_eq!(
            interpretation["entries"][0]["value"]["value"],
            b.to_string()
        );
    }
    #[test]
    fn genuine_algebraic_function_results_survive_model_roundtrip() {
        let source = serde_json::from_value(json!({
            "functions":[{"name":"root","params":[{"kind":"real"}],"result":{"kind":"real"}}],
            "nodes":[{"op":"real","numerator":"2","denominator":"1"},
                {"op":"apply","function":0,"arguments":[0]},
                {"op":"binary","kind":"real_mul","lhs":1,"rhs":1},
                {"op":"real","numerator":"2","denominator":"1"},
                {"op":"binary","kind":"eq","lhs":2,"rhs":3}],"assertions":[{"node":4}]}))
        .unwrap();
        let root = axeyum_ir::RealAlgebraic::new(
            vec![-2, 0, 1],
            Rational::integer(1),
            Rational::integer(2),
        )
        .unwrap();
        let interpretation = axeyum_ir::FuncValue::constant_value(
            vec![Sort::Real],
            Sort::Real,
            NativeValue::Real(Rational::integer(0)),
        )
        .define_value(
            &[NativeValue::Real(Rational::integer(2))],
            NativeValue::RealAlgebraic(root),
        );
        let wire = project_and_replay(source, interpretation);
        let value = &wire["functions"][0]["interpretation"]["entries"][0]["value"];
        assert_eq!(value["kind"], "algebraic_real");
        assert_eq!(value["polynomial"], json!(["-2", "0", "1"]));
    }
}
