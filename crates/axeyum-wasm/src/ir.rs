//! Request-owned typed DAG construction and ground evaluation (ADR-5200).
use axeyum_ir::{
    Assignment, IrError, Sort, TermArena, TermId, Value as NativeValue, eval_with_memo,
};
use serde::Deserialize;
use serde_json::{Value, json};
use wasm_bindgen::prelude::*;

const MAX_BYTES: usize = 1_048_576;
const MAX_NODES: usize = 2048;
const MAX_WIDTH: u32 = 4096;
const MAX_DEPTH: u32 = 128;
const MAX_BITS: u64 = 262_144;
const MAX_WORK: u64 = 100_000_000;

#[derive(Clone, Copy, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Unary {
    Not,
    BvNot,
    BvNeg,
}
impl Unary {
    const NAMES: &[&str] = &["not", "bv_not", "bv_neg"];
    fn native(self, arena: &mut TermArena, a: TermId) -> Result<TermId, IrError> {
        match self {
            Self::Not => arena.not(a),
            Self::BvNot => arena.bv_not(a),
            Self::BvNeg => arena.bv_neg(a),
        }
    }
}
#[derive(Clone, Copy, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Binary {
    And,
    Or,
    Xor,
    Implies,
    Eq,
    BvAnd,
    BvOr,
    BvXor,
    BvNand,
    BvNor,
    BvXnor,
    BvAdd,
    BvSub,
    BvMul,
    BvUdiv,
    BvUrem,
    BvSdiv,
    BvSrem,
    BvSmod,
    BvShl,
    BvLshr,
    BvAshr,
    BvUlt,
    BvUle,
    BvUgt,
    BvUge,
    BvSlt,
    BvSle,
    BvSgt,
    BvSge,
    BvComp,
}
impl Binary {
    const NAMES: &[&str] = &[
        "and", "or", "xor", "implies", "eq", "bv_and", "bv_or", "bv_xor", "bv_nand", "bv_nor",
        "bv_xnor", "bv_add", "bv_sub", "bv_mul", "bv_udiv", "bv_urem", "bv_sdiv", "bv_srem",
        "bv_smod", "bv_shl", "bv_lshr", "bv_ashr", "bv_ult", "bv_ule", "bv_ugt", "bv_uge",
        "bv_slt", "bv_sle", "bv_sgt", "bv_sge", "bv_comp",
    ];
    fn native(self, arena: &mut TermArena, a: TermId, b: TermId) -> Result<TermId, IrError> {
        match self {
            Self::And => arena.and(a, b),
            Self::Or => arena.or(a, b),
            Self::Xor => arena.xor(a, b),
            Self::Implies => arena.implies(a, b),
            Self::Eq => arena.eq(a, b),
            Self::BvAnd => arena.bv_and(a, b),
            Self::BvOr => arena.bv_or(a, b),
            Self::BvXor => arena.bv_xor(a, b),
            Self::BvNand => arena.bv_nand(a, b),
            Self::BvNor => arena.bv_nor(a, b),
            Self::BvXnor => arena.bv_xnor(a, b),
            Self::BvAdd => arena.bv_add(a, b),
            Self::BvSub => arena.bv_sub(a, b),
            Self::BvMul => arena.bv_mul(a, b),
            Self::BvUdiv => arena.bv_udiv(a, b),
            Self::BvUrem => arena.bv_urem(a, b),
            Self::BvSdiv => arena.bv_sdiv(a, b),
            Self::BvSrem => arena.bv_srem(a, b),
            Self::BvSmod => arena.bv_smod(a, b),
            Self::BvShl => arena.bv_shl(a, b),
            Self::BvLshr => arena.bv_lshr(a, b),
            Self::BvAshr => arena.bv_ashr(a, b),
            Self::BvUlt => arena.bv_ult(a, b),
            Self::BvUle => arena.bv_ule(a, b),
            Self::BvUgt => arena.bv_ugt(a, b),
            Self::BvUge => arena.bv_uge(a, b),
            Self::BvSlt => arena.bv_slt(a, b),
            Self::BvSle => arena.bv_sle(a, b),
            Self::BvSgt => arena.bv_sgt(a, b),
            Self::BvSge => arena.bv_sge(a, b),
            Self::BvComp => arena.bv_comp(a, b),
        }
    }
}

#[derive(Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
enum Node {
    Bool {
        value: bool,
    },
    BitVector {
        bits: String,
    },
    BoolVariable {
        name: String,
    },
    BitVectorVariable {
        name: String,
        width: u32,
    },
    Unary {
        kind: Unary,
        arg: usize,
    },
    Binary {
        kind: Binary,
        lhs: usize,
        rhs: usize,
    },
    Ite {
        condition: usize,
        then_node: usize,
        else_node: usize,
    },
    Extract {
        arg: usize,
        high: u32,
        low: u32,
    },
    Concat {
        high: usize,
        low: usize,
    },
}
#[derive(Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
enum Request {
    Capabilities,
    Build { nodes: Vec<Node> },
}
#[derive(Clone, Copy)]
struct Shape {
    width: u32,
    depth: u32,
    closed: bool,
}
enum Failure {
    Input(String),
    Resource(&'static str),
}
impl From<IrError> for Failure {
    fn from(error: IrError) -> Self {
        Self::Input(error.to_string())
    }
}
fn input(detail: &str) -> Failure {
    Failure::Input(detail.to_owned())
}
fn reference(shapes: &[Shape], index: usize) -> Result<Shape, Failure> {
    shapes
        .get(index)
        .copied()
        .ok_or_else(|| input("references must name an earlier request node"))
}
fn name(value: &str) -> Result<(), Failure> {
    if value.is_empty() || value.len() > 256 {
        return Err(input("variable names require 1..=256 UTF-8 bytes"));
    }
    Ok(())
}
fn admit(nodes: &[Node]) -> Result<Vec<Shape>, Failure> {
    if nodes.len() > MAX_NODES {
        return Err(Failure::Resource("ir_node_limit"));
    }
    let mut shapes = Vec::with_capacity(nodes.len());
    let (mut bits, mut work) = (0_u64, 0_u64);
    for node in nodes {
        let mut deps = Vec::with_capacity(3);
        let (width, closed) = match node {
            Node::Bool { .. } => (1, true),
            Node::BitVector { bits } => {
                if bits.is_empty() || !bits.bytes().all(|b| b == b'0' || b == b'1') {
                    return Err(input("bit-vector literals require nonempty binary strings"));
                }
                (
                    u32::try_from(bits.len()).map_err(|_| Failure::Resource("ir_width_limit"))?,
                    true,
                )
            }
            Node::BoolVariable { name: n } => {
                name(n)?;
                (1, false)
            }
            Node::BitVectorVariable { name: n, width } => {
                name(n)?;
                (*width, false)
            }
            Node::Unary { arg, .. } | Node::Extract { arg, .. } => {
                let shape = reference(&shapes, *arg)?;
                deps.push(shape);
                (shape.width, shape.closed)
            }
            Node::Binary { lhs, rhs, .. }
            | Node::Concat {
                high: lhs,
                low: rhs,
            } => {
                let a = reference(&shapes, *lhs)?;
                let b = reference(&shapes, *rhs)?;
                deps.extend([a, b]);
                let width = if matches!(node, Node::Concat { .. }) {
                    a.width
                        .checked_add(b.width)
                        .ok_or(Failure::Resource("ir_width_limit"))?
                } else {
                    a.width.max(b.width)
                };
                (width, a.closed && b.closed)
            }
            Node::Ite {
                condition,
                then_node,
                else_node,
            } => {
                for index in [condition, then_node, else_node] {
                    deps.push(reference(&shapes, *index)?);
                }
                (
                    deps.iter().map(|s| s.width).max().unwrap_or(1),
                    deps.iter().all(|s| s.closed),
                )
            }
        };
        if width == 0 {
            return Err(input("bit-vector width must be positive"));
        }
        if width > MAX_WIDTH {
            return Err(Failure::Resource("ir_width_limit"));
        }
        let depth = 1 + deps.iter().map(|s| s.depth).max().unwrap_or(0);
        if depth > MAX_DEPTH {
            return Err(Failure::Resource("ir_depth_limit"));
        }
        // Conservative logical admission for primitive builders, memoized wide
        // evaluation and retained wire output; this is not a WASM RSS probe.
        bits += u64::from(width);
        work += u64::from(width).pow(2) + 1;
        if bits > MAX_BITS {
            return Err(Failure::Resource("ir_cumulative_bit_limit"));
        }
        if work > MAX_WORK {
            return Err(Failure::Resource("ir_work_limit"));
        }
        shapes.push(Shape {
            width,
            depth,
            closed,
        });
    }
    Ok(shapes)
}
fn bits_value(bits: &str) -> axeyum_ir::WideUint {
    axeyum_ir::WideUint::from_lsb_bits(&bits.bytes().rev().map(|b| b == b'1').collect::<Vec<_>>())
}
fn value_json(value: NativeValue) -> Value {
    match value {
        NativeValue::Bool(value) => json!({"kind":"bool","value":value}),
        NativeValue::Bv { width, value } => {
            json!({"kind":"bit_vector","bits":format!("{value:0width$b}",width=width as usize)})
        }
        NativeValue::WideBv(value) => {
            json!({"kind":"bit_vector","bits":value.to_lsb_bits().into_iter().rev().map(|b|if b{'1'}else{'0'}).collect::<String>()})
        }
        _ => json!({"status":"unknown","reason":"value_outside_admitted_sorts"}),
    }
}
fn build(nodes: Vec<Node>) -> Result<Value, Failure> {
    let shapes = admit(&nodes)?;
    let mut arena = TermArena::new();
    let mut terms = Vec::with_capacity(nodes.len());
    for node in nodes {
        let term = match node {
            Node::Bool { value } => arena.bool_const(value),
            Node::BitVector { bits } => {
                let wide = bits_value(&bits);
                if wide.width() <= 128 {
                    arena.bv_const(wide.width(), wide.to_u128())?
                } else {
                    arena.wide_bv_const(wide)
                }
            }
            Node::BoolVariable { name } => arena.bool_var(&name)?,
            Node::BitVectorVariable { name, width } => arena.bv_var(&name, width)?,
            Node::Unary { kind, arg } => kind.native(&mut arena, terms[arg])?,
            Node::Binary { kind, lhs, rhs } => kind.native(&mut arena, terms[lhs], terms[rhs])?,
            Node::Ite {
                condition,
                then_node,
                else_node,
            } => arena.ite(terms[condition], terms[then_node], terms[else_node])?,
            Node::Extract { arg, high, low } => arena.extract(high, low, terms[arg])?,
            Node::Concat { high, low } => arena.concat(terms[high], terms[low])?,
        };
        terms.push(term);
    }
    let assignment = Assignment::new();
    let mut memo = std::collections::HashMap::new();
    let mut rows = Vec::with_capacity(terms.len());
    for (index, term) in terms.into_iter().enumerate() {
        let sort = match arena.sort_of(term) {
            Sort::Bool => json!({"kind":"bool"}),
            Sort::BitVec(width) => json!({"kind":"bit_vector","width":width}),
            _ => return Err(input("unexpected sort outside admitted slice")),
        };
        let evaluation = if shapes[index].closed {
            match eval_with_memo(&arena, term, &assignment, &mut memo) {
                Ok(value) => json!({"status":"ok","value":value_json(value)}),
                Err(error) => {
                    json!({"status":"unknown","reason":"native_evaluation_declined","detail":error.to_string()})
                }
            }
        } else {
            json!({"status":"unknown","reason":"unassigned_symbol_dependency"})
        };
        rows.push(
            json!({"index":index,"native_index":term.index(),"sort":sort,"evaluation":evaluation}),
        );
    }
    Ok(
        json!({"status":"ok","nodes":rows,"native_nodes":arena.len(),"assurance":"native_construction_and_ground_evaluation","kernel_admitted":false}),
    )
}
fn response(request: &str) -> Value {
    if request.len() > MAX_BYTES {
        return json!({"status":"unknown","reason":"ir_input_byte_limit"});
    }
    let parsed = match serde_json::from_str::<Request>(request) {
        Ok(value) => value,
        Err(error) => return json!({"status":"error","detail":error.to_string()}),
    };
    let result = match parsed {
        Request::Capabilities => Ok(
            json!({"status":"ok","sorts":["bool","bit_vector"],"unary":Unary::NAMES,"binary":Binary::NAMES,"nodes":["bool","bit_vector","bool_variable","bit_vector_variable","unary","binary","ite","extract","concat"],"references":"earlier request node indices; native indices are diagnostic only","bit_encoding":"full-width MSB-first binary strings","evaluation":"closed terms only; symbol dependencies remain unknown","limits":{"input_bytes":MAX_BYTES,"nodes":MAX_NODES,"width":MAX_WIDTH,"depth":MAX_DEPTH,"cumulative_bits":MAX_BITS,"cumulative_work_estimate":MAX_WORK}}),
        ),
        Request::Build { nodes } => build(nodes),
    };
    match result {
        Ok(value) => value,
        Err(Failure::Input(detail)) => json!({"status":"error","detail":detail}),
        Err(Failure::Resource(reason)) => json!({"status":"unknown","reason":reason}),
    }
}
/// Construct a request-owned typed Bool/BitVec DAG and evaluate closed terms.
/// References are earlier request indices, never raw native handles. Resource
/// ceilings return unknown. This does not decide satisfiability or admit proofs.
#[wasm_bindgen]
#[must_use]
pub fn ir_json(request: &str) -> String {
    let mut value = response(request);
    value["schema"] = json!("axeyum.ir.v1");
    if request.len() <= MAX_BYTES {
        value["input_sha256"] = json!(super::byte_digest(request.as_bytes()));
    }
    value.to_string()
}

#[cfg(test)]
mod tests {
    use super::*;
    fn run(nodes: Value) -> Value {
        serde_json::from_str(&ir_json(&json!({"op":"build","nodes":nodes}).to_string())).unwrap()
    }
    #[test]
    fn ground_totality_includes_zero_divisors_and_wide_shifts() {
        for width in [1, 7, 128, 129, 257] {
            let one = format!("{}1", "0".repeat(width - 1));
            let zero = "0".repeat(width);
            let result = run(json!([
                {"op":"bit_vector","bits":one},
                {"op":"bit_vector","bits":zero},
                {"op":"binary","kind":"bv_udiv","lhs":0,"rhs":1},
                {"op":"binary","kind":"bv_urem","lhs":0,"rhs":1},
                {"op":"binary","kind":"bv_sdiv","lhs":0,"rhs":1},
                {"op":"binary","kind":"bv_smod","lhs":0,"rhs":1},
                {"op":"binary","kind":"bv_shl","lhs":0,"rhs":2}
            ]));
            assert_eq!(result["status"], "ok", "{result}");
            let values = &result["nodes"];
            assert_eq!(values[2]["evaluation"]["value"]["bits"], "1".repeat(width));
            assert_eq!(values[3]["evaluation"]["value"]["bits"], one);
            // Width1's one is signed -1; signed division by zero returns +1.
            assert_eq!(values[4]["evaluation"]["value"]["bits"], "1".repeat(width));
            assert_eq!(values[5]["evaluation"]["value"]["bits"], one);
            assert_eq!(values[6]["evaluation"]["value"]["bits"], zero);
        }
    }
    #[test]
    fn sharing_types_and_unassigned_dependencies_remain_distinct() {
        let result = run(json!([
            {"op":"bool","value":true}, {"op":"bool","value":true},
            {"op":"bool_variable","name":"p"},
            {"op":"binary","kind":"and","lhs":0,"rhs":2}
        ]));
        assert_eq!(result["status"], "ok");
        assert_eq!(
            result["nodes"][0]["native_index"],
            result["nodes"][1]["native_index"]
        );
        assert_eq!(result["nodes"][0]["evaluation"]["value"]["value"], true);
        assert_eq!(
            result["nodes"][3]["evaluation"]["reason"],
            "unassigned_symbol_dependency"
        );
        assert_eq!(
            run(json!([{"op":"bool","value":true},{"op":"unary","kind":"bv_not","arg":0}]))["status"],
            "error"
        );
    }
    #[test]
    fn references_and_malformed_values_fail_without_unchecked_handles() {
        for nodes in [
            json!([{"op":"unary","kind":"not","arg":0}]),
            json!([{"op":"bool","value":true},{"op":"unary","kind":"not","arg":2}]),
            json!([{"op":"bit_vector","bits":""}]),
            json!([{"op":"bit_vector","bits":"102"}]),
            json!([{"op":"bit_vector_variable","name":"x","width":0}]),
            json!([{"op":"bit_vector","bits":"1"},{"op":"extract","arg":0,"high":1,"low":0}]),
        ] {
            assert_eq!(run(nodes)["status"], "error");
        }
    }
    #[test]
    fn each_admission_population_reaches_its_own_limit() {
        let node = json!({"op":"bool","value":false});
        assert_eq!(
            run(json!(vec![node; MAX_NODES + 1]))["reason"],
            "ir_node_limit"
        );
        assert_eq!(
            run(json!([{"op":"bit_vector_variable","name":"x","width":MAX_WIDTH+1}]))["reason"],
            "ir_width_limit"
        );
        let mut chain = vec![json!({"op":"bool","value":true})];
        for i in 0..MAX_DEPTH {
            chain.push(json!({"op":"unary","kind":"not","arg":i}));
        }
        assert_eq!(run(json!(chain))["reason"], "ir_depth_limit");
        assert_eq!(
            run(json!(vec![
                json!({"op":"bit_vector","bits":"0".repeat(129)});
                MAX_NODES
            ]))["reason"],
            "ir_cumulative_bit_limit"
        );
        assert_eq!(
            run(json!(vec![
                json!({"op":"bit_vector","bits":"0".repeat(2048)});
                24
            ]))["reason"],
            "ir_work_limit"
        );
        let large = " ".repeat(MAX_BYTES + 1);
        let result: Value = serde_json::from_str(&ir_json(&large)).unwrap();
        assert_eq!(result["reason"], "ir_input_byte_limit");
        assert!(result.get("input_sha256").is_none());
    }
    #[test]
    fn slicing_and_concatenation_preserve_bit_order_and_source_binding() {
        let request = json!({"op":"build","nodes":[
            {"op":"bit_vector","bits":"101100"},
            {"op":"extract","arg":0,"high":4,"low":2},
            {"op":"concat","high":1,"low":0},
            {"op":"bool","value":true},
            {"op":"bit_vector","bits":"000111"},
            {"op":"ite","condition":3,"then_node":0,"else_node":4},
            {"op":"bool","value":false},
            {"op":"ite","condition":6,"then_node":0,"else_node":4}
        ]})
        .to_string();
        let result: Value = serde_json::from_str(&ir_json(&request)).unwrap();
        assert_eq!(result["nodes"][1]["evaluation"]["value"]["bits"], "011");
        assert_eq!(
            result["nodes"][2]["evaluation"]["value"]["bits"],
            "011101100"
        );
        assert_eq!(result["nodes"][5]["evaluation"]["value"]["bits"], "101100");
        assert_eq!(result["nodes"][7]["evaluation"]["value"]["bits"], "000111");
        assert_eq!(
            result["input_sha256"],
            super::super::byte_digest(request.as_bytes())
        );
        assert_eq!(result["kernel_admitted"], false);
    }
}
