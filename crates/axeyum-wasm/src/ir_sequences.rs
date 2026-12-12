//! Flat native scalar sequences, with explicit vector retention admission.
use super::*;
pub(super) const MAX_ELEMENTS: u32 = 4096;
const SLOT_BITS: u64 = 128 * 8;

pub(super) fn shape(node: &Node, deps: &[Shape]) -> Result<Option<Shape>, Failure> {
    if let Node::Sequence { element, elements } = node {
        return literal_shape(element, elements).map(Some);
    }
    let (length, precision, closed, generic) = match node {
        Node::SequenceVariable {
            name: value,
            element,
        } => {
            name(value)?;
            let precision = match element.native()? {
                Sort::BitVec(width) => width,
                Sort::Float { exp, sig } => exp + sig,
                Sort::RoundingMode => 3,
                _ => 1,
            };
            (Some(0), precision, false, true)
        }
        Node::SequenceEmpty { element } => {
            element.native()?;
            (Some(0), 1, true, true)
        }
        Node::SequenceUnit { .. } => {
            if deps[0].sequence_length.is_some() {
                return Err(input("sequence unit requires a scalar element"));
            }
            (Some(1), deps[0].precision.max(1), deps[0].closed, true)
        }
        Node::SequenceConcat { .. } => {
            let left = deps[0]
                .sequence_length
                .ok_or_else(|| input("sequence concat requires sequence operands"))?;
            let right = deps[1]
                .sequence_length
                .ok_or_else(|| input("sequence concat requires sequence operands"))?;
            let count = left
                .checked_add(right)
                .ok_or(Failure::Resource("ir_sequence_length_limit"))?;
            (
                Some(count),
                deps[0].precision.max(deps[1].precision),
                deps.iter().all(|dep| dep.closed),
                true,
            )
        }
        Node::SequenceLength { .. } => {
            let length = deps[0]
                .sequence_length
                .ok_or_else(|| input("sequence length requires a sequence operand"))?;
            (
                None,
                (u32::BITS - length.leading_zeros()).max(1),
                deps[0].closed,
                false,
            )
        }
        _ => return Ok(None),
    };
    if length.is_some_and(|count| count > MAX_ELEMENTS) {
        return Err(Failure::Resource("ir_sequence_length_limit"));
    }
    Ok(Some(Shape {
        width: precision,
        precision,
        depth: deps
            .iter()
            .map(|dep| dep.depth)
            .max()
            .unwrap_or(0)
            .checked_add(1)
            .ok_or(Failure::Resource("ir_depth_limit"))?,
        closed,
        allocations: 1,
        real: None,
        sequence_length: length,
        generic_sequence: generic,
        array_entries: None,
        retained_bits: length.map_or(0, |count| {
            u64::from(count) * (SLOT_BITS + u64::from(precision))
        }),
    }))
}
pub(super) fn unit(arena: &mut TermArena, element: TermId) -> Result<TermId, Failure> {
    if !matches!(
        arena.sort_of(element),
        Sort::Bool
            | Sort::BitVec(_)
            | Sort::Int
            | Sort::Real
            | Sort::Float { .. }
            | Sort::RoundingMode
    ) {
        return Err(input("sequence unit requires an admitted scalar sort"));
    }
    Ok(arena.seq_unit(element)?)
}
pub(super) fn retained_bits(length: u32, precision: u32) -> u64 {
    u64::from(length) * (SLOT_BITS + u64::from(precision))
}
pub(super) fn sort_json(sort: Sort) -> Result<Value, Failure> {
    let Sort::Seq(element) = sort else {
        return Err(input("expected native sequence sort"));
    };
    let element = element
        .to_sort()
        .ok_or_else(|| input("nested sequence element sort is not supported"))?;
    Ok(json!({"kind":"sequence","element":super::sort_json(element)?}))
}
pub(super) fn value_json(value: NativeValue, sort: Sort) -> Result<Value, Failure> {
    let NativeValue::Seq(elements) = value else {
        return Err(input("expected native sequence value"));
    };
    if elements.len() > MAX_ELEMENTS as usize {
        return Err(Failure::Resource("ir_sequence_length_limit"));
    }
    let Sort::Seq(key) = sort else {
        return Err(input("expected native sequence sort"));
    };
    let element = key
        .to_sort()
        .ok_or_else(|| input("nested sequence element sort is not supported"))?;
    if elements
        .iter()
        .any(|value| matches!(value, NativeValue::Seq(_)))
    {
        return Err(input("nested sequence values are not supported"));
    }
    let values = elements
        .into_iter()
        .map(super::value_json)
        .collect::<Vec<_>>();
    Ok(json!({"kind":"sequence","element":super::sort_json(element)?,"elements":values}))
}

pub(super) fn element_key(
    element: &query::function::ScalarSort,
) -> Result<axeyum_ir::ArraySortKey, Failure> {
    axeyum_ir::ArraySortKey::from_sort(element.native()?)
        .ok_or_else(|| input("sequence element requires a scalar sort"))
}
fn scalar_node(
    element: &query::function::ScalarSort,
    value: &query::Literal,
) -> Result<Node, Failure> {
    use query::Literal;
    let sort = element.native()?;
    let valid = match (sort, value) {
        (Sort::Bool, Literal::Bool { .. })
        | (Sort::Int, Literal::Integer { .. })
        | (Sort::Real, Literal::Real { .. }) => true,
        (Sort::BitVec(width), Literal::BitVector { bits }) => bits.len() == width as usize,
        (Sort::Float { exp, sig }, Literal::BitVector { bits }) => {
            bits.len() == (exp + sig) as usize
        }
        (Sort::RoundingMode, Literal::BitVector { bits }) => bits.len() == 3,
        _ => false,
    };
    if !valid {
        return Err(input(
            "sequence literal element differs from its scalar sort",
        ));
    }
    value
        .node()
        .ok_or_else(|| input("sequence literal requires a scalar value"))
}
fn literal_shape(
    element: &query::function::ScalarSort,
    elements: &[query::Literal],
) -> Result<Shape, Failure> {
    element_key(element)?;
    let count =
        u32::try_from(elements.len()).map_err(|_| Failure::Resource("ir_sequence_length_limit"))?;
    if count > MAX_ELEMENTS {
        return Err(Failure::Resource("ir_sequence_length_limit"));
    }
    let levels = if count <= 1 {
        0
    } else {
        u32::BITS - (count - 1).leading_zeros()
    };
    let mut precision = 1;
    let mut depth = 1;
    let mut allocations = 1_u32;
    for value in elements {
        let shape = scalar_node(element, value)?.shape(&[])?;
        precision = precision.max(shape.precision);
        depth = depth.max(shape.depth);
        allocations = allocations
            .checked_add(shape.allocations + 3)
            .ok_or(Failure::Resource("ir_native_node_limit"))?;
    }
    Ok(Shape {
        width: precision,
        precision,
        depth: depth + levels + 3,
        closed: true,
        allocations,
        real: None,
        sequence_length: Some(count),
        generic_sequence: true,
        array_entries: None,
        retained_bits: retained_bits(count, precision) * u64::from(levels + 2),
    })
}
pub(super) fn literal(
    arena: &mut TermArena,
    element: &query::function::ScalarSort,
    elements: &[query::Literal],
) -> Result<TermId, Failure> {
    literal_shape(element, elements)?;
    let sort = element.native()?;
    if elements.is_empty() {
        return Ok(arena.seq_empty(element_key(element)?));
    }
    let mut level = Vec::with_capacity(elements.len());
    for value in elements {
        let scalar = scalar_node(element, value)?.native_with_functions(arena, &[], &[])?;
        let scalar = match sort {
            Sort::Float { exp, sig } => arena.fp_from_bits(scalar, exp, sig)?,
            Sort::RoundingMode => arena.rounding_mode_from_bits(scalar)?,
            _ => scalar,
        };
        level.push(arena.seq_unit(scalar)?);
    }
    while level.len() > 1 {
        let mut next = Vec::with_capacity(level.len().div_ceil(2));
        for pair in level.chunks(2) {
            next.push(if pair.len() == 2 {
                arena.seq_concat(pair[0], pair[1])?
            } else {
                pair[0]
            });
        }
        level = next;
    }
    Ok(level[0])
}
pub(super) fn validate_value(
    value: &NativeValue,
    key: axeyum_ir::ArraySortKey,
    budget: &mut axeyum_ir::poly_big::admitted::Budget,
) -> Result<(), Failure> {
    let NativeValue::Seq(elements) = value else {
        return Err(input("sequence binding requires a sequence value"));
    };
    if elements.len() > MAX_ELEMENTS as usize {
        return Err(Failure::Resource("ir_sequence_length_limit"));
    }
    let sort = key
        .to_sort()
        .ok_or_else(|| input("nested sequences are not admitted"))?;
    for value in elements {
        value
            .scalar_at_sort_admitted(sort, budget)
            .map_err(query::replay_error)?;
    }
    Ok(())
}
pub(super) fn project(
    value: &NativeValue,
    element: &query::function::ScalarSort,
    total: &mut u64,
    budget: &mut axeyum_ir::poly_big::admitted::Budget,
) -> Result<query::Literal, Failure> {
    let NativeValue::Seq(elements) = value else {
        return Err(input("sequence model requires a sequence value"));
    };
    if elements.len() > MAX_ELEMENTS as usize {
        return Err(Failure::Resource("ir_sequence_length_limit"));
    }
    let slots = elements.len() as u64 * SLOT_BITS;
    *total = total.saturating_add(slots);
    if *total > MAX_BITS {
        return Err(Failure::Resource("query_model_storage_limit"));
    }
    budget
        .admit_boundary(elements.len() as u64 + 1, slots / 8, 0)
        .map_err(|_| Failure::Resource("query_model_projection_admission_limit"))?;
    let sort = element.native()?;
    let values = elements
        .iter()
        .map(|value| query::function::project_value(value, sort, total, budget))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(query::Literal::Sequence {
        element: element.clone(),
        elements: values,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    fn build(nodes: Value, limits: Option<Value>) -> Value {
        let mut request = json!({"op":"build","nodes":nodes});
        if let Some(limits) = limits {
            request["limits"] = limits;
        }
        serde_json::from_str(&ir_json(&request.to_string())).unwrap()
    }
    fn query(request: Value) -> Value {
        serde_json::from_str(&query_json(&request.to_string())).unwrap()
    }

    fn scalar_cases() -> Vec<(Value, Value)> {
        vec![
            (json!({"kind":"bool"}), json!({"kind":"bool","value":true})),
            (
                json!({"kind":"integer"}),
                json!({"kind":"integer","value":"-170141183460469231731687303715884105729"}),
            ),
            (
                json!({"kind":"real"}),
                json!({"kind":"real","numerator":"170141183460469231731687303715884105728","denominator":"3"}),
            ),
            (
                json!({"kind":"bit_vector","width":18}),
                json!({"kind":"bit_vector","bits":"111111111111111111"}),
            ),
            (
                json!({"kind":"float","exp":8,"sig":24}),
                json!({"kind":"bit_vector","bits":"00111111100000000000000000000000"}),
            ),
            (
                json!({"kind":"rounding_mode"}),
                json!({"kind":"bit_vector","bits":"000"}),
            ),
        ]
    }
    #[test]
    fn sequence_literals_and_variable_assignments_preserve_six_owning_sorts() {
        for (element, scalar) in scalar_cases() {
            for elements in [json!([]), json!([scalar.clone(), scalar.clone()])] {
                let nodes = json!([
                    {"op":"sequence_variable","name":"xs","element":element},
                    {"op":"sequence","element":element,"elements":elements},
                    {"op":"binary","kind":"eq","lhs":0,"rhs":1},
                    {"op":"sequence_length","arg":1}
                ]);
                let built = build(nodes.clone(), None);
                assert_eq!(built["status"], "ok", "{built}");
                assert_eq!(
                    built["nodes"][1]["evaluation"]["value"]["elements"], elements,
                    "{built}"
                );
                let binding = json!({"node":0,"value":{"kind":"sequence","element":element,"elements":elements}});
                let source = json!({"nodes":nodes,"assertions":[{"node":2}]});
                let result = query(json!({"op":"replay","source":source,"bindings":[binding]}));
                assert_eq!(result["status"], "verified", "{element}: {result}");
                let absent = query(json!({"op":"replay","source":source,"bindings":[]}));
                assert_eq!(absent["status"], "unknown", "{absent}");
            }
        }
    }
    #[test]
    fn sequence_assignments_reject_wrong_sort_order_nested_and_false_values() {
        let integer = json!({"kind":"integer"});
        let a = json!({"kind":"integer","value":"-17"});
        let b = json!({"kind":"integer","value":"23"});
        let source = json!({"nodes":[
            {"op":"sequence_variable","name":"xs","element":integer},
            {"op":"sequence","element":integer,"elements":[a,b]},
            {"op":"binary","kind":"eq","lhs":0,"rhs":1}
        ],"assertions":[{"node":2}]});
        let reversed = query(json!({"op":"replay","source":source,"bindings":[
            {"node":0,"value":{"kind":"sequence","element":integer,"elements":[b,a]}}
        ]}));
        assert_eq!(reversed["status"], "rejected", "{reversed}");
        for value in [
            json!({"kind":"sequence","element":{"kind":"bool"},"elements":[]}),
            json!({"kind":"sequence","element":integer,"elements":[{"kind":"bool","value":true}]}),
            json!({"kind":"sequence","element":integer,"elements":[{"kind":"sequence","element":integer,"elements":[]}]}),
        ] {
            let result =
                query(json!({"op":"replay","source":source,"bindings":[{"node":0,"value":value}]}));
            assert_eq!(result["status"], "error", "{result}");
        }
    }
    #[test]
    fn compound_literals_charge_expanded_native_nodes_and_vector_slots() {
        let node = json!({"op":"sequence","element":{"kind":"bool"},"elements":[{"kind":"bool","value":true},{"kind":"bool","value":false}]});
        for (limits, reason) in [
            (json!({"native_nodes":3}), "ir_native_node_limit"),
            (json!({"cumulative_bits":100}), "ir_cumulative_bit_limit"),
        ] {
            let result = build(json!([node]), Some(limits));
            assert_eq!(result["reason"], reason, "{result}");
        }
        let result = build(json!([node]), None);
        assert_eq!(result["status"], "ok", "{result}");
    }
    #[test]
    fn projected_generic_values_round_trip_even_when_empty_native_values_lose_sort() {
        for (element, scalar) in scalar_cases() {
            let sort: query::function::ScalarSort =
                serde_json::from_value(element.clone()).unwrap();
            for elements in [json!([]), json!([scalar])] {
                let literal_value: query::Literal = serde_json::from_value(
                    json!({"kind":"sequence","element":element,"elements":elements}),
                )
                .unwrap();
                let node = literal_value.node().unwrap();
                let mut arena = TermArena::new();
                let term = node.native_with_functions(&mut arena, &[], &[]).unwrap();
                let mut budget = axeyum_ir::poly_big::admitted::Budget::new(Default::default());
                let native =
                    axeyum_ir::eval_scalar_admitted(&arena, term, &Assignment::new(), &mut budget)
                        .unwrap();
                let projected = project(&native, &sort, &mut 0, &mut budget).unwrap();
                assert_eq!(
                    serde_json::to_value(projected).unwrap(),
                    serde_json::to_value(literal_value).unwrap()
                );
            }
        }
    }

    #[test]
    fn empty_unit_concat_and_length_preserve_every_scalar_element_sort() {
        let cases = [
            (
                json!({"kind":"bool"}),
                json!([{ "op":"bool","value":true }]),
                0,
                json!({"kind":"bool","value":true}),
            ),
            (
                json!({"kind":"integer"}),
                json!([{ "op":"integer","value":"-170141183460469231731687303715884105729" }]),
                0,
                json!({"kind":"integer","value":"-170141183460469231731687303715884105729"}),
            ),
            (
                json!({"kind":"real"}),
                json!([{ "op":"real","numerator":"170141183460469231731687303715884105728","denominator":"3" }]),
                0,
                json!({"kind":"real","numerator":"170141183460469231731687303715884105728","denominator":"3"}),
            ),
            (
                json!({"kind":"bit_vector","width":18}),
                json!([{ "op":"bit_vector","bits":"111111111111111111" }]),
                0,
                json!({"kind":"bit_vector","bits":"111111111111111111"}),
            ),
            (
                json!({"kind":"float","exp":8,"sig":24}),
                json!([{ "op":"bit_vector","bits":"00111111100000000000000000000000" },{"op":"float_from_bits","arg":0,"exp":8,"sig":24}]),
                1,
                json!({"kind":"bit_vector","bits":"00111111100000000000000000000000"}),
            ),
            (
                json!({"kind":"rounding_mode"}),
                json!([{ "op":"bit_vector","bits":"000" },{"op":"rounding_mode_from_bits","arg":0}]),
                1,
                json!({"kind":"bit_vector","bits":"000"}),
            ),
        ];
        for (element, mut nodes, arg, expected) in cases {
            let list = nodes.as_array_mut().unwrap();
            let start = list.len();
            list.push(json!({"op":"sequence_empty","element":element}));
            list.push(json!({"op":"sequence_unit","arg":arg}));
            list.push(json!({"op":"sequence_concat","lhs":start,"rhs":start+1}));
            list.push(json!({"op":"sequence_concat","lhs":start+2,"rhs":start+1}));
            list.push(json!({"op":"sequence_length","arg":start+3}));
            let result = build(nodes, None);
            assert_eq!(result["status"], "ok", "{result}");
            assert_eq!(
                result["nodes"][start]["sort"],
                json!({"kind":"sequence","element":element})
            );
            assert_eq!(
                result["nodes"][start]["evaluation"]["value"]["elements"],
                json!([])
            );
            assert_eq!(
                result["nodes"][start + 3]["evaluation"]["value"]["elements"],
                json!([expected, expected])
            );
            assert_eq!(
                result["nodes"][start + 4]["evaluation"]["value"],
                json!({"kind":"integer","value":"2"})
            );
        }
    }

    #[test]
    fn generic_bv18_and_string_aliases_keep_their_wire_encodings() {
        let result = build(
            json!([
                {"op":"sequence_empty","element":{"kind":"bit_vector","width":18}},
                {"op":"string","code_points":[]},
                {"op":"bool","value":true},
                {"op":"ite","condition":2,"then_node":1,"else_node":0}
            ]),
            None,
        );
        assert_eq!(result["status"], "ok", "{result}");
        assert_eq!(
            result["nodes"][0]["native_index"],
            result["nodes"][1]["native_index"]
        );
        assert_eq!(
            result["nodes"][0]["evaluation"]["value"]["kind"],
            "sequence"
        );
        assert_eq!(result["nodes"][1]["evaluation"]["value"]["kind"], "string");
        assert_eq!(result["nodes"][3]["sort"]["kind"], "sequence");
        assert_eq!(
            result["nodes"][3]["evaluation"]["value"]["elements"],
            json!([])
        );
    }

    #[test]
    fn concatenation_order_equality_and_conditional_results_are_discriminating() {
        let result = build(
            json!([
                {"op":"integer","value":"-17"},{"op":"integer","value":"23"},
                {"op":"sequence_unit","arg":0},{"op":"sequence_unit","arg":1},
                {"op":"sequence_concat","lhs":2,"rhs":3},
                {"op":"sequence_concat","lhs":3,"rhs":2},
                {"op":"binary","kind":"eq","lhs":4,"rhs":5},
                {"op":"bool","value":false},
                {"op":"ite","condition":7,"then_node":4,"else_node":5}
            ]),
            None,
        );
        assert_eq!(result["status"], "ok", "{result}");
        assert_eq!(
            result["nodes"][4]["evaluation"]["value"]["elements"],
            json!([{"kind":"integer","value":"-17"},{"kind":"integer","value":"23"}])
        );
        assert_eq!(
            result["nodes"][6]["evaluation"]["value"],
            json!({"kind":"bool","value":false})
        );
        assert_eq!(result["nodes"][8]["sort"]["kind"], "sequence");
        assert_eq!(
            result["nodes"][8]["evaluation"]["value"],
            result["nodes"][5]["evaluation"]["value"]
        );
    }

    #[test]
    fn sequence_vector_storage_is_pre_admitted() {
        let nodes = json!([{"op":"bool","value":true},{"op":"sequence_unit","arg":0}]);
        let refused = build(nodes.clone(), Some(json!({"cumulative_bits":100})));
        assert_eq!(refused["status"], "unknown");
        assert_eq!(refused["reason"], "ir_cumulative_bit_limit");
        assert_eq!(
            build(nodes, Some(json!({"cumulative_bits":2000})))["status"],
            "ok"
        );
    }

    #[test]
    fn sequences_reject_nested_mismatched_and_overlong_constructions() {
        for nodes in [
            json!([{"op":"sequence_empty","element":{"kind":"bool"}},{"op":"sequence_unit","arg":0}]),
            json!([{"op":"sequence_empty","element":{"kind":"bool"}},{"op":"sequence_empty","element":{"kind":"integer"}},{"op":"sequence_concat","lhs":0,"rhs":1}]),
            json!([{"op":"bool","value":true},{"op":"sequence_length","arg":0}]),
            json!([{"op":"sequence_empty","element":{"kind":"bool"}},{"op":"string_length","arg":0}]),
        ] {
            assert_eq!(build(nodes, None)["status"], "error");
        }
        let mut nodes = vec![
            json!({"op":"bool","value":true}),
            json!({"op":"sequence_unit","arg":0}),
        ];
        for index in 1..=13 {
            nodes.push(json!({"op":"sequence_concat","lhs":index,"rhs":index}));
        }
        let result = build(
            json!(nodes),
            Some(json!(ConstructionLimits::capabilities()["ceilings"])),
        );
        assert_eq!(result["status"], "unknown", "{result}");
        assert_eq!(result["reason"], "ir_sequence_length_limit");
    }

    #[test]
    fn scalar_assignments_replay_sequence_formulas_and_export_original_terms() {
        let source = json!({"nodes":[{"op":"bool_variable","name":"p"},{"op":"sequence_unit","arg":0},{"op":"bool","value":true},{"op":"sequence_unit","arg":2},{"op":"binary","kind":"eq","lhs":1,"rhs":3}],"assertions":[{"node":4}]});
        for (value, status) in [(true, "verified"), (false, "rejected")] {
            let result = query(
                json!({"op":"replay","source":source,"bindings":[{"node":0,"value":{"kind":"bool","value":value}}]}),
            );
            assert_eq!(result["status"], status, "{result}");
        }
        let exported = query(json!({"op":"export_smtlib","source":source}));
        assert_eq!(exported["status"], "ok", "{exported}");
        assert!(exported["smtlib"].as_str().unwrap().contains("(seq.unit"));
        assert_eq!(exported["symbol_map"][0]["source_nodes"], json!([0]));
    }
}
