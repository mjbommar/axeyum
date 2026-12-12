//! Flat native scalar sequences, with explicit vector retention admission.
use super::*;
pub(super) const MAX_ELEMENTS: u32 = 4096;
const SLOT_BITS: u64 = 128 * 8;

pub(super) fn shape(node: &Node, deps: &[Shape]) -> Result<Option<Shape>, Failure> {
    let (length, precision, closed, generic) = match node {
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
