//! Flat typed arrays use native admitted maps and source-owned scalar codecs.
use super::*;
use axeyum_ir::ArraySortKey;
use axeyum_ir::poly_big::admitted::Budget;
use query::Literal;
use query::function::ScalarSort;

pub(super) const MAX_ENTRIES: u32 = 4096;
const SLOT_BITS: u64 = 256 * 8;
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Row {
    index: Literal,
    value: Literal,
}
pub(super) fn sort(index: &ScalarSort, element: &ScalarSort) -> Result<Sort, Failure> {
    Ok(Sort::Array {
        index: ArraySortKey::from_sort(index.native()?)
            .ok_or_else(|| input("scalar array index"))?,
        element: ArraySortKey::from_sort(element.native()?)
            .ok_or_else(|| input("scalar array element"))?,
    })
}
fn precision(sort: Sort) -> u32 {
    match sort {
        Sort::BitVec(width) => width,
        Sort::Float { exp, sig } => exp + sig,
        Sort::RoundingMode => 3,
        _ => 1,
    }
}
fn scalar(shape: &Shape) -> Result<(), Failure> {
    if shape.array_entries.is_some() || shape.sequence_length.is_some() {
        return Err(input("array components require admitted scalar sorts"));
    }
    Ok(())
}
pub(super) fn shape(node: &Node, deps: &[Shape]) -> Result<Option<Shape>, Failure> {
    let (entries, width, closed) = match node {
        Node::ArrayVariable {
            name: value,
            index,
            element,
        } => {
            name(value)?;
            sort(index, element)?;
            (
                Some(0),
                precision(index.native()?).max(precision(element.native()?)),
                false,
            )
        }
        Node::ConstArray { index, .. } => {
            scalar(&deps[0])?;
            (
                Some(0),
                precision(index.native()?).max(deps[0].precision),
                deps[0].closed,
            )
        }
        Node::ArrayStore { .. } => {
            scalar(&deps[1])?;
            scalar(&deps[2])?;
            let count = deps[0]
                .array_entries
                .ok_or_else(|| input("store requires an array"))?
                .checked_add(1)
                .ok_or(Failure::Resource("ir_array_entry_limit"))?;
            (
                Some(count),
                deps.iter().map(|s| s.precision).max().unwrap_or(1),
                deps.iter().all(|s| s.closed),
            )
        }
        Node::ArraySelect { .. } => {
            deps[0]
                .array_entries
                .ok_or_else(|| input("select requires an array"))?;
            scalar(&deps[1])?;
            (
                None,
                deps.iter().map(|s| s.precision).max().unwrap_or(1),
                deps.iter().all(|s| s.closed),
            )
        }
        Node::Ite { .. } if deps[1..].iter().any(|s| s.array_entries.is_some()) => {
            scalar(&deps[0])?;
            let left = deps[1]
                .array_entries
                .ok_or_else(|| input("array conditional requires two arrays"))?;
            let right = deps[2]
                .array_entries
                .ok_or_else(|| input("array conditional requires two arrays"))?;
            (
                Some(left.max(right)),
                deps[1].precision.max(deps[2].precision),
                deps.iter().all(|s| s.closed),
            )
        }
        _ => return Ok(None),
    };
    if entries.is_some_and(|count| count > MAX_ENTRIES) {
        return Err(Failure::Resource("ir_array_entry_limit"));
    }
    Ok(Some(Shape {
        width,
        precision: width,
        depth: deps
            .iter()
            .map(|s| s.depth)
            .max()
            .unwrap_or(0)
            .checked_add(1)
            .ok_or(Failure::Resource("ir_depth_limit"))?,
        closed,
        allocations: 1,
        real: None,
        sequence_length: None,
        generic_sequence: false,
        array_entries: entries,
        retained_bits: entries.map_or(0, |count| {
            (u64::from(count) + 1) * (SLOT_BITS + 2 * u64::from(width))
        }),
    }))
}
pub(super) fn sort_json(sort: Sort) -> Result<Value, Failure> {
    let Sort::Array { index, element } = sort else {
        return Err(input("expected array sort"));
    };
    let index = index
        .to_sort()
        .ok_or_else(|| input("nested array index is pending"))?;
    let element = element
        .to_sort()
        .ok_or_else(|| input("nested array element is pending"))?;
    Ok(
        json!({"kind":"array","index":super::sort_json(index)?,"element":super::sort_json(element)?}),
    )
}
pub(super) fn literal_nodes(value: &Literal) -> usize {
    if let Literal::Array { entries, .. } = value {
        entries.len().saturating_mul(2).saturating_add(2)
    } else {
        1
    }
}
fn parse_scalar(value: &Literal, sort: Sort, budget: &mut Budget) -> Result<NativeValue, Failure> {
    if matches!(
        value,
        Literal::Array { .. } | Literal::Sequence { .. } | Literal::String { .. }
    ) {
        return Err(input("array literal requires scalar components"));
    }
    query::function::parse(value, budget)?
        .scalar_at_sort_admitted(sort, budget)
        .map_err(query::replay_error)
}
pub(super) fn parse(value: &Literal, budget: &mut Budget) -> Result<Option<NativeValue>, Failure> {
    let Literal::Array {
        index,
        element,
        default,
        entries,
    } = value
    else {
        return Ok(None);
    };
    if entries.len() > MAX_ENTRIES as usize {
        return Err(Failure::Resource("ir_array_entry_limit"));
    }
    sort(index, element)?;
    budget
        .admit_boundary(
            entries.len() as u64 * 2 + 1,
            (entries.len() as u64 + 1) * SLOT_BITS / 8,
            0,
        )
        .map_err(|_| Failure::Resource("query_array_admission_limit"))?;
    let i = index.native()?;
    let e = element.native()?;
    let default = parse_scalar(default, e, budget)?;
    let mut array = NativeValue::array_constant_admitted(i, e, &default, budget)
        .map_err(query::replay_error)?;
    for row in entries {
        let key = parse_scalar(&row.index, i, budget)?;
        let value = parse_scalar(&row.value, e, budget)?;
        array = array
            .array_store_admitted(&key, &value, budget)
            .map_err(query::replay_error)?;
    }
    Ok(Some(array))
}
fn count(value: &NativeValue) -> Result<usize, Failure> {
    let count = match value {
        NativeValue::Array(a) => a.entries().take(MAX_ENTRIES as usize + 1).count(),
        NativeValue::GenericArray(a) => a.entries().take(MAX_ENTRIES as usize + 1).count(),
        _ => return Err(input("expected array model value")),
    };
    if count > MAX_ENTRIES as usize {
        return Err(Failure::Resource("ir_array_entry_limit"));
    }
    Ok(count)
}
pub(super) fn native_nodes(value: &NativeValue) -> Result<usize, Failure> {
    Ok(count(value)?.saturating_mul(2).saturating_add(2))
}
pub(super) fn project(
    value: &NativeValue,
    index: &ScalarSort,
    element: &ScalarSort,
    total: &mut u64,
    budget: &mut Budget,
) -> Result<Literal, Failure> {
    let count = count(value)?;
    let slots = (count as u64 + 1) * SLOT_BITS;
    *total = total.saturating_add(slots);
    if *total > MAX_BITS {
        return Err(Failure::Resource("query_model_storage_limit"));
    }
    budget
        .admit_boundary(count as u64 * 2 + 1, slots / 8, 0)
        .map_err(|_| Failure::Resource("query_array_admission_limit"))?;
    let value = value
        .array_at_sort_admitted(sort(index, element)?, budget)
        .map_err(query::replay_error)?;
    let i = index.native()?;
    let e = element.native()?;
    let scalar = |v: &NativeValue, s, t: &mut u64, b: &mut Budget| {
        query::function::project_value(v, s, t, b)
    };
    let (default, entries) = match &value {
        NativeValue::Array(a) => {
            let default = scalar(
                &NativeValue::Bv {
                    width: a.element_width(),
                    value: a.default_element(),
                },
                e,
                total,
                budget,
            )?;
            let entries = a
                .entries()
                .map(|(key, value)| {
                    Ok(Row {
                        index: scalar(
                            &NativeValue::Bv {
                                width: a.index_width(),
                                value: key,
                            },
                            i,
                            total,
                            budget,
                        )?,
                        value: scalar(
                            &NativeValue::Bv {
                                width: a.element_width(),
                                value,
                            },
                            e,
                            total,
                            budget,
                        )?,
                    })
                })
                .collect::<Result<Vec<_>, Failure>>()?;
            (default, entries)
        }
        NativeValue::GenericArray(a) => {
            let default = scalar(a.default_value(), e, total, budget)?;
            let entries = a
                .entries()
                .map(|(key, value)| {
                    Ok(Row {
                        index: scalar(key, i, total, budget)?,
                        value: scalar(value, e, total, budget)?,
                    })
                })
                .collect::<Result<Vec<_>, Failure>>()?;
            (default, entries)
        }
        _ => return Err(input("array projection invariant")),
    };
    Ok(Literal::Array {
        index: index.clone(),
        element: element.clone(),
        default: Box::new(default),
        entries,
    })
}
fn scalar_sort(sort: Sort) -> Result<ScalarSort, Failure> {
    Ok(match sort {
        Sort::Bool => ScalarSort::Bool,
        Sort::Int => ScalarSort::Integer,
        Sort::Real => ScalarSort::Real,
        Sort::BitVec(width) => ScalarSort::BitVector { width },
        Sort::Float { exp, sig } => ScalarSort::Float { exp, sig },
        Sort::RoundingMode => ScalarSort::RoundingMode,
        _ => return Err(input("array component requires scalar sort")),
    })
}
pub(super) fn value_json(
    value: &NativeValue,
    sort: Sort,
    budget: &mut Budget,
) -> Result<Value, Failure> {
    let Sort::Array { index, element } = sort else {
        return Err(input("expected array sort"));
    };
    let index = scalar_sort(
        index
            .to_sort()
            .ok_or_else(|| input("nested array index is pending"))?,
    )?;
    let element = scalar_sort(
        element
            .to_sort()
            .ok_or_else(|| input("nested array element is pending"))?,
    )?;
    serde_json::to_value(project(value, &index, &element, &mut 0, budget)?)
        .map_err(|e| input(&e.to_string()))
}

#[cfg(test)]
mod tests {
    use super::*;
    fn build(nodes: Value) -> Value {
        serde_json::from_str(&ir_json(&json!({"op":"build","nodes":nodes}).to_string())).unwrap()
    }
    fn query(value: Value) -> Value {
        serde_json::from_str(&query_json(&value.to_string())).unwrap()
    }
    fn cases() -> Vec<(Value, Value, Value, Value, Value)> {
        let zero = "0".repeat(257);
        let one = format!("{}1", "0".repeat(256));
        vec![
            (
                json!({"kind":"bool"}),
                json!({"op":"bool","value":false}),
                json!({"op":"bool","value":true}),
                json!({"kind":"bool","value":false}),
                json!({"kind":"bool","value":true}),
            ),
            (
                json!({"kind":"integer"}),
                json!({"op":"integer","value":"0"}),
                json!({"op":"integer","value":"7"}),
                json!({"kind":"integer","value":"0"}),
                json!({"kind":"integer","value":"7"}),
            ),
            (
                json!({"kind":"real"}),
                json!({"op":"real","numerator":"0","denominator":"1"}),
                json!({"op":"real","numerator":"1","denominator":"3"}),
                json!({"kind":"real","numerator":"0","denominator":"1"}),
                json!({"kind":"real","numerator":"1","denominator":"3"}),
            ),
            (
                json!({"kind":"bit_vector","width":257}),
                json!({"op":"bit_vector","bits":zero}),
                json!({"op":"bit_vector","bits":one}),
                json!({"kind":"bit_vector","bits":zero}),
                json!({"kind":"bit_vector","bits":one}),
            ),
            (
                json!({"kind":"float","exp":8,"sig":24}),
                json!({"op":"float_variable","name":"unused0","exp":8,"sig":24}),
                json!({"op":"float_variable","name":"unused1","exp":8,"sig":24}),
                json!({"kind":"bit_vector","bits":"00000000000000000000000000000000"}),
                json!({"kind":"bit_vector","bits":"00111111100000000000000000000000"}),
            ),
            (
                json!({"kind":"rounding_mode"}),
                json!({"op":"rounding_mode_variable","name":"unused0"}),
                json!({"op":"rounding_mode_variable","name":"unused1"}),
                json!({"kind":"bit_vector","bits":"000"}),
                json!({"kind":"bit_vector","bits":"010"}),
            ),
        ]
    }
    fn scalar(nodes: &mut Vec<Value>, sort: &Value, node: Value, literal: &Value) -> usize {
        if sort["kind"] == "float" || sort["kind"] == "rounding_mode" {
            let bits = nodes.len();
            nodes.push(json!({"op":"bit_vector","bits":literal["bits"]}));
            let index = nodes.len();
            nodes.push(if sort["kind"] == "float" {
                json!({"op":"float_from_bits","arg":bits,"exp":sort["exp"],"sig":sort["sig"]})
            } else {
                json!({"op":"rounding_mode_from_bits","arg":bits})
            });
            index
        } else {
            let index = nodes.len();
            nodes.push(node);
            index
        }
    }
    #[test]
    fn typed_arrays_cover_all_36_pairs_and_original_assignment_replay() {
        for (i, i0, i1, _, key) in cases() {
            for (e, e0, e1, default, value) in cases() {
                let mut nodes = vec![];
                let _ = scalar(&mut nodes, &i, i0.clone(), &key);
                let key_node = scalar(&mut nodes, &i, i1.clone(), &key);
                let default_node = scalar(&mut nodes, &e, e0, &default);
                let value_node = scalar(&mut nodes, &e, e1, &value);
                let constant = nodes.len();
                nodes.push(json!({"op":"const_array","index":i,"value":default_node}));
                let stored = nodes.len();
                nodes.push(json!({"op":"array_store","array":constant,"index":key_node,"value":value_node}));
                let selected = nodes.len();
                nodes.push(json!({"op":"array_select","array":stored,"index":key_node}));
                let check = nodes.len();
                nodes.push(json!({"op":"binary","kind":"eq","lhs":selected,"rhs":value_node}));
                let variable = nodes.len();
                nodes.push(json!({"op":"array_variable","name":"a","index":i,"element":e}));
                let equality = nodes.len();
                nodes.push(json!({"op":"binary","kind":"eq","lhs":variable,"rhs":stored}));
                let conditional = nodes.len();
                nodes.push(
                    json!({"op":"ite","condition":check,"then_node":stored,"else_node":constant}),
                );
                let condition_check = nodes.len();
                nodes.push(json!({"op":"binary","kind":"eq","lhs":conditional,"rhs":stored}));
                let built = build(json!(nodes));
                assert_eq!(built["status"], "ok", "{i}/{e}: {built}");
                assert_eq!(
                    built["nodes"][check]["evaluation"]["value"]["value"], true,
                    "{built}"
                );
                assert_eq!(
                    built["nodes"][condition_check]["evaluation"]["value"]["value"], true,
                    "{built}"
                );
                let source = json!({"nodes":nodes,"assertions":[{"node":equality},{"node":condition_check}]});
                let binding = json!({"node":variable,"value":{"kind":"array","index":i,"element":e,"default":default,"entries":[{"index":key,"value":value}]}});
                let replay = query(json!({"op":"replay","source":source,"bindings":[binding]}));
                assert_eq!(replay["status"], "verified", "{i}/{e}: {replay}");
                let missing = query(json!({"op":"replay","source":source,"bindings":[]}));
                assert_eq!(missing["status"], "unknown", "{missing}");
                let mut bad = binding;
                bad["value"]["entries"] = json!([]);
                let rejected = query(json!({"op":"replay","source":source,"bindings":[bad]}));
                assert_eq!(rejected["status"], "rejected", "{rejected}");
            }
        }
    }
    #[test]
    fn array_models_project_exact_values_and_replay_before_sat() {
        for index in [
            json!({"kind":"bool"}),
            json!({"kind":"bit_vector","width":2}),
        ] {
            let source = json!({"nodes":[{"op":"array_variable","name":"a","index":index,"element":{"kind":"integer"}},{"op":"integer","value":"7"},{"op":"const_array","index":index,"value":1},{"op":"binary","kind":"eq","lhs":0,"rhs":2}],"assertions":[{"node":3}]});
            let solved = query(json!({"op":"solve","source":source}));
            assert_eq!(solved["status"], "sat", "{solved}");
            let bindings = solved["model"]["bindings"]
                .as_array()
                .unwrap()
                .iter()
                .map(|b| json!({"node":b["node"],"value":b["value"]}))
                .collect::<Vec<_>>();
            assert_eq!(bindings[0]["value"]["kind"], "array");
            let replay = query(
                json!({"op":"replay","source":source,"bindings":bindings,"expected_source_sha256":solved["source_sha256"]}),
            );
            assert_eq!(replay["status"], "verified", "{replay}");
        }
    }
    #[test]
    fn array_bindings_reject_wrong_owning_sorts_compounds_and_storage_excess() {
        let source = json!({"nodes":[{"op":"array_variable","name":"a","index":{"kind":"bool"},"element":{"kind":"integer"}},{"op":"binary","kind":"eq","lhs":0,"rhs":0}],"assertions":[{"node":1}]});
        let value = json!({"kind":"array","index":{"kind":"bool"},"element":{"kind":"integer"},"default":{"kind":"integer","value":"0"},"entries":[]});
        assert_eq!(
            query(json!({"op":"replay","source":source,"bindings":[{"node":0,"value":value}]}))["status"],
            "verified"
        );
        for bad in [
            {
                let mut b = value.clone();
                b["index"] = json!({"kind":"bit_vector","width":1});
                b
            },
            {
                let mut b = value.clone();
                b["default"] = json!({"kind":"bool","value":false});
                b
            },
            {
                let mut b = value.clone();
                b["default"] = value.clone();
                b
            },
            {
                let mut b = value.clone();
                b["entries"] = json!([{ "index":{"kind":"integer","value":"0"},"value":{"kind":"integer","value":"1"}}]);
                b
            },
        ] {
            let rejected =
                query(json!({"op":"replay","source":source,"bindings":[{"node":0,"value":bad}]}));
            assert_eq!(rejected["status"], "error", "{rejected}");
        }
        let mut many = value.clone();
        many["entries"] = json!(vec![
            json!({"index":{"kind":"bool","value":true},"value":{"kind":"integer","value":"1"}});
            1024
        ]);
        let refused =
            query(json!({"op":"replay","source":source,"bindings":[{"node":0,"value":many}]}));
        assert_eq!(refused["reason"], "ir_node_limit", "{refused}");
        let request = json!({"op":"build","nodes":[{"op":"bool","value":true},{"op":"const_array","index":{"kind":"bool"},"value":0}],"limits":{"cumulative_bits":100}});
        let refused: Value = serde_json::from_str(&ir_json(&request.to_string())).unwrap();
        assert_eq!(refused["reason"], "ir_cumulative_bit_limit", "{refused}");
    }
    #[test]
    fn algebraic_array_keys_use_exact_scalar_aliases_and_projection_roundtrips() {
        let root = json!({"kind":"algebraic_real","polynomial":["-2","0","1"],"lower":{"numerator":"1","denominator":"1"},"upper":{"numerator":"2","denominator":"1"}});
        let alias = json!({"kind":"algebraic_real","polynomial":["-4","0","0","0","1"],"lower":{"numerator":"1","denominator":"1"},"upper":{"numerator":"2","denominator":"1"}});
        let value = json!({"kind":"array","index":{"kind":"real"},"element":{"kind":"integer"},"default":{"kind":"integer","value":"0"},"entries":[{"index":root,"value":{"kind":"integer","value":"7"}}]});
        let source = json!({"nodes":[{"op":"array_variable","name":"a","index":{"kind":"real"},"element":{"kind":"integer"}},{"op":"real_variable","name":"x"},{"op":"array_select","array":0,"index":1},{"op":"integer","value":"7"},{"op":"binary","kind":"eq","lhs":2,"rhs":3}],"assertions":[{"node":4}]});
        let replay = query(
            json!({"op":"replay","source":source,"bindings":[{"node":0,"value":value},{"node":1,"value":alias}]}),
        );
        assert_eq!(replay["status"], "verified", "{replay}");
        let literal: Literal = serde_json::from_value(value).unwrap();
        let mut budget = Budget::new(axeyum_ir::poly_big::admitted::Limits::default());
        let native = parse(&literal, &mut budget).unwrap().unwrap();
        let Literal::Array { index, element, .. } = &literal else {
            unreachable!()
        };
        let projected = project(&native, index, element, &mut 0, &mut budget).unwrap();
        let imported = parse(&projected, &mut budget).unwrap().unwrap();
        assert!(native.array_equal_admitted(&imported, &mut budget).unwrap());
    }
    #[test]
    fn ordered_overrides_and_finite_coverage_preserve_total_map_semantics() {
        let source = json!({"nodes":[{"op":"array_variable","name":"a","index":{"kind":"bool"},"element":{"kind":"bool"}},{"op":"bool","value":true},{"op":"const_array","index":{"kind":"bool"},"value":1},{"op":"binary","kind":"eq","lhs":0,"rhs":2}],"assertions":[{"node":3}]});
        let value = json!({"kind":"array","index":{"kind":"bool"},"element":{"kind":"bool"},"default":{"kind":"bool","value":false},"entries":[{"index":{"kind":"bool","value":false},"value":{"kind":"bool","value":false}},{"index":{"kind":"bool","value":false},"value":{"kind":"bool","value":true}},{"index":{"kind":"bool","value":true},"value":{"kind":"bool","value":true}}]});
        let replay =
            query(json!({"op":"replay","source":source,"bindings":[{"node":0,"value":value}]}));
        assert_eq!(replay["status"], "verified", "{replay}");
        let mut reversed = value;
        reversed["entries"].as_array_mut().unwrap().swap(0, 1);
        let replay =
            query(json!({"op":"replay","source":source,"bindings":[{"node":0,"value":reversed}]}));
        assert_eq!(replay["status"], "rejected", "{replay}");
    }
    #[test]
    fn array_import_and_projection_keep_promoted_values_and_charge_retained_slots() {
        let wide = "1361129467683753853853498429727072845824";
        let literal:Literal=serde_json::from_value(json!({"kind":"array","index":{"kind":"integer"},"element":{"kind":"real"},"default":{"kind":"real","numerator":wide,"denominator":"3"},"entries":[{"index":{"kind":"integer","value":wide},"value":{"kind":"real","numerator":"1","denominator":"7"}}]})).unwrap();
        let mut budget = Budget::new(axeyum_ir::poly_big::admitted::Limits::default());
        let native = parse(&literal, &mut budget).unwrap().unwrap();
        let Literal::Array { index, element, .. } = &literal else {
            unreachable!()
        };
        let projected = project(&native, index, element, &mut 0, &mut budget).unwrap();
        let encoded = serde_json::to_value(&projected).unwrap();
        assert_eq!(encoded["default"]["numerator"], wide);
        assert_eq!(encoded["entries"][0]["index"]["value"], wide);
        let imported = parse(&projected, &mut budget).unwrap().unwrap();
        assert!(native.array_equal_admitted(&imported, &mut budget).unwrap());
        let mut total = MAX_BITS - SLOT_BITS;
        assert!(matches!(
            project(&native, index, element, &mut total, &mut budget),
            Err(Failure::Resource("query_model_storage_limit"))
        ));
        let mut tiny = Budget::new(axeyum_ir::poly_big::admitted::Limits {
            bytes: 1,
            ..Default::default()
        });
        assert!(matches!(
            parse(&literal, &mut tiny),
            Err(Failure::Resource("query_array_admission_limit"))
        ));
    }
}
