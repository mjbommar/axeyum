//! Exact SMT string literals and sequence construction admission.
use super::*;
pub(super) const MAX_ELEMENTS: u32 = 4096;
pub(super) fn validate(points: &[u32]) -> Result<u32, Failure> {
    let count =
        u32::try_from(points.len()).map_err(|_| Failure::Resource("ir_string_length_limit"))?;
    if count > MAX_ELEMENTS {
        return Err(Failure::Resource("ir_string_length_limit"));
    }
    if points.iter().any(|point| *point > 0x0002_ffff) {
        return Err(input("string code point exceeds the SMT alphabet"));
    }
    Ok(count)
}
pub(super) fn literal(arena: &mut TermArena, points: &[u32]) -> Result<TermId, Failure> {
    validate(points)?;
    if points.is_empty() {
        return Ok(arena.seq_empty(axeyum_ir::ArraySortKey::BitVec(18)));
    }
    let mut level = Vec::with_capacity(points.len());
    for point in points {
        let element = arena.bv_const(18, u128::from(*point))?;
        level.push(arena.seq_unit(element)?);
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
pub(super) fn points(value: &NativeValue) -> Result<Vec<u32>, Failure> {
    let NativeValue::Seq(elements) = value else {
        return Err(input("expected native string sequence"));
    };
    if elements.len() > MAX_ELEMENTS as usize {
        return Err(Failure::Resource("ir_string_length_limit"));
    }
    let mut output = Vec::with_capacity(elements.len());
    for element in elements {
        match element {
            NativeValue::Bv { width: 18, value } if *value <= 0x0002_ffff => {
                output.push(u32::try_from(*value).expect("bounded code point"));
            }
            _ => {
                return Err(Failure::Resource("native_string_model_declined"));
            }
        }
    }
    Ok(output)
}
pub(super) fn shape(node: &Node, deps: &[Shape]) -> Result<Option<Shape>, Failure> {
    let mut allocations = 1;
    let mut added_depth = 1;
    let mut retained_bits = 0;
    let (sequence_length, precision, closed) = match node {
        Node::String { code_points } => {
            let count = validate(code_points)?;
            let levels = if count <= 1 {
                0
            } else {
                u32::BITS - (count - 1).leading_zeros()
            };
            allocations = 3 * count + 1;
            added_depth = levels + 2;
            retained_bits = 18 * u64::from(count) * u64::from(levels + 2);
            (Some(count), 18, true)
        }
        Node::StringVariable { name: value } => {
            name(value)?;
            (Some(0), 18, false)
        }
        Node::StringConcat { .. } => {
            if deps.iter().any(|dep| dep.generic_sequence) {
                return Err(input("string concat requires string wire operands"));
            }
            let count = deps[0]
                .sequence_length
                .ok_or_else(|| input("string concat requires string operands"))?
                .checked_add(
                    deps[1]
                        .sequence_length
                        .ok_or_else(|| input("string concat requires string operands"))?,
                )
                .ok_or(Failure::Resource("ir_string_length_limit"))?;
            if count > MAX_ELEMENTS {
                return Err(Failure::Resource("ir_string_length_limit"));
            }
            retained_bits = 18 * u64::from(count);
            (Some(count), 18, deps.iter().all(|dep| dep.closed))
        }
        Node::StringLength { .. } => {
            if deps[0].generic_sequence {
                return Err(input("string length requires a string wire operand"));
            }
            let count = deps[0]
                .sequence_length
                .ok_or_else(|| input("string length requires a string operand"))?;
            (
                None,
                (u32::BITS - count.leading_zeros()).max(1),
                deps[0].closed,
            )
        }
        _ => return Ok(None),
    };
    Ok(Some(Shape {
        width: precision,
        precision,
        allocations,
        depth: deps.iter().map(|dep| dep.depth).max().unwrap_or(0) + added_depth,
        closed,
        real: None,
        sequence_length,
        retained_bits,
        array_entries: None,
        generic_sequence: false,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    fn limits() -> Value {
        ConstructionLimits::capabilities()["ceilings"].clone()
    }
    fn build(nodes: Value) -> Value {
        serde_json::from_str(&ir_json(
            &json!({"op":"build","limits":limits(),"nodes":nodes}).to_string(),
        ))
        .unwrap()
    }
    #[test]
    fn string_literals_concat_and_length_preserve_exact_code_points() {
        let code_points = vec![0_u32, 65, 0xd800, 0x0001_f600, 0x0002_ffff];
        let result = build(json!([
            {"op":"string","code_points":code_points}, {"op":"string","code_points":[]},
            {"op":"string_concat","lhs":0,"rhs":1}, {"op":"string_length","arg":2},
            {"op":"binary","kind":"eq","lhs":0,"rhs":2},
            {"op":"bool","value":false},{"op":"ite","condition":5,"then_node":1,"else_node":2}
        ]));
        assert_eq!(result["status"], "ok", "{result}");
        for index in [0, 2, 6] {
            assert_eq!(result["nodes"][index]["sort"], json!({"kind":"string"}));
            assert_eq!(
                result["nodes"][index]["evaluation"]["value"],
                json!({"kind":"string","code_points":code_points})
            );
        }
        assert_eq!(result["nodes"][3]["evaluation"]["value"]["value"], "5");
        assert_eq!(result["nodes"][4]["evaluation"]["value"]["value"], true);
    }
    #[test]
    fn balanced_string_literal_reservations_cover_native_structure() {
        for count in [0_u32, 1, 2, 3, 31, 1000, MAX_ELEMENTS] {
            let code_points = (0..count).collect::<Vec<_>>();
            let node = Node::String {
                code_points: code_points.clone(),
            };
            let shape = node.shape(&[]).unwrap();
            let mut arena = TermArena::new();
            let term = node.native(&mut arena, &[]).unwrap();
            assert_eq!(arena.sort_of(term), Sort::string());
            assert!(arena.len() <= shape.allocations as usize);
            assert!(
                axeyum_ir::TermStats::compute(&arena, &[term]).max_depth <= u64::from(shape.depth)
            );
            assert!(shape.retained_bits >= 18 * u64::from(count));
            let evaluated = axeyum_ir::eval_scalar_admitted(
                &arena,
                term,
                &Assignment::new(),
                &mut axeyum_ir::poly_big::admitted::Budget::new(Default::default()),
            );
            assert_eq!(points(&evaluated.unwrap()).unwrap(), code_points);
        }
    }
    #[test]
    fn string_assignment_replay_and_materialized_length_admission() {
        let source = json!({"construction_limits":limits(),"nodes":[
            {"op":"string_variable","name":"x"},{"op":"string","code_points":[0,55296]},
            {"op":"string_concat","lhs":0,"rhs":1},{"op":"string","code_points":[65,0,55296]},
            {"op":"binary","kind":"eq","lhs":2,"rhs":3},{"op":"string_length","arg":2},
            {"op":"integer","value":"3"},{"op":"binary","kind":"eq","lhs":5,"rhs":6}],
            "assertions":[{"node":4},{"node":7}]});
        for (value, expected) in [(65, "verified"), (66, "rejected")] {
            let result: Value = serde_json::from_str(&query_json(
                &json!({"op":"replay","source":source,
                "bindings":[{"node":0,"value":{"kind":"string","code_points":[value]}}]})
                .to_string(),
            ))
            .unwrap();
            assert_eq!(result["status"], expected, "{result}");
        }
        for count in [MAX_ELEMENTS as usize, MAX_ELEMENTS as usize + 1] {
            let result: Value = serde_json::from_str(&query_json(
                &json!({"op":"replay","source":source,
                "bindings":[{"node":0,"value":{"kind":"string","code_points":vec![0; count]}}]})
                .to_string(),
            ))
            .unwrap();
            assert_eq!(result["status"], "unknown", "{result}");
            assert_eq!(result["reason"], "ir_string_length_limit", "{result}");
        }
        let invalid = build(json!([{"op":"string","code_points":[196608]}]));
        assert_eq!(invalid["status"], "error", "{invalid}");
        let oversized =
            build(json!([{"op":"string","code_points":vec![0; MAX_ELEMENTS as usize+1]}]));
        assert_eq!(oversized["reason"], "ir_string_length_limit");
        let mut nodes = vec![json!({"op":"string","code_points":[65]})];
        for index in 0..13 {
            nodes.push(json!({"op":"string_concat","lhs":index,"rhs":index}));
        }
        let doubled = build(json!(nodes));
        assert_eq!(doubled["status"], "unknown", "{doubled}");
        assert_eq!(doubled["reason"], "ir_string_length_limit");
    }
}
