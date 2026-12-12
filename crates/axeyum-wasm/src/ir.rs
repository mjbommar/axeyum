//! Request-owned typed DAG construction and ground evaluation (ADR-5200).
#[path = "ir_admission.rs"]
mod admission;
#[path = "ir_fp_arithmetic.rs"]
mod arithmetic;
#[path = "ir_arrays.rs"]
mod arrays;
#[path = "ir_fp.rs"]
mod fp;
#[path = "ir_sequences.rs"]
mod sequences;
#[path = "ir_strings.rs"]
mod strings;
use admission::ConstructionLimits;
use axeyum_arith::big::{BigInt, BigRational};
use axeyum_ir::{
    Assignment, IrError, Rational, Sort, TermArena, TermId, Value as NativeValue, eval_with_memo,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use wasm_bindgen::prelude::*;

#[path = "ir_query.rs"]
mod query;
pub use query::query_json;

const MAX_BYTES: usize = 1_048_576;
const MAX_NODES: usize = 2048;
const MAX_NATIVE_NODES: u64 = 16_384;
const MAX_WIDTH: u32 = 4096;
const MAX_DEPTH: u32 = 128;
const MAX_BITS: u64 = 262_144;
const MAX_WORK: u64 = 100_000_000;

#[derive(Clone, Copy, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
enum Unary {
    Not,
    BvNot,
    BvNeg,
    IntNeg,
    IntAbs,
    IntPow2,
    BvNego,
    RealNeg,
    IntToReal,
    RealToInt,
    RealIsInt,
}
impl Unary {
    const NAMES: &[&str] = &[
        "not",
        "bv_not",
        "bv_neg",
        "int_neg",
        "int_abs",
        "int_pow2",
        "bv_nego",
        "real_neg",
        "int_to_real",
        "real_to_int",
        "real_is_int",
    ];
    fn native(self, arena: &mut TermArena, a: TermId) -> Result<TermId, IrError> {
        match self {
            Self::Not => arena.not(a),
            Self::BvNot => arena.bv_not(a),
            Self::BvNeg => arena.bv_neg(a),
            Self::IntNeg => arena.int_neg(a),
            Self::IntAbs => arena.int_abs(a),
            Self::IntPow2 => arena.int_pow2(a),
            Self::BvNego => arena.bv_nego(a),
            Self::RealNeg => arena.real_neg(a),
            Self::IntToReal => arena.int_to_real(a),
            Self::RealToInt => arena.real_to_int(a),
            Self::RealIsInt => arena.real_is_int(a),
        }
    }
}
#[derive(Clone, Copy, Deserialize, Serialize)]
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
    IntAdd,
    IntSub,
    IntMul,
    IntDiv,
    IntMod,
    IntLt,
    IntLe,
    IntGt,
    IntGe,
    BvUaddo,
    BvSaddo,
    BvUsubo,
    BvSsubo,
    BvUmulo,
    BvSmulo,
    RealAdd,
    RealSub,
    RealMul,
    RealDiv,
    RealLt,
    RealLe,
    RealGt,
    RealGe,
}
impl Binary {
    const NAMES: &[&str] = &[
        "and", "or", "xor", "implies", "eq", "bv_and", "bv_or", "bv_xor", "bv_nand", "bv_nor",
        "bv_xnor", "bv_add", "bv_sub", "bv_mul", "bv_udiv", "bv_urem", "bv_sdiv", "bv_srem",
        "bv_smod", "bv_shl", "bv_lshr", "bv_ashr", "bv_ult", "bv_ule", "bv_ugt", "bv_uge",
        "bv_slt", "bv_sle", "bv_sgt", "bv_sge", "bv_comp", "int_add", "int_sub", "int_mul",
        "int_div", "int_mod", "int_lt", "int_le", "int_gt", "int_ge", "bv_uaddo", "bv_saddo",
        "bv_usubo", "bv_ssubo", "bv_umulo", "bv_smulo", "real_add", "real_sub", "real_mul",
        "real_div", "real_lt", "real_le", "real_gt", "real_ge",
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
            Self::IntAdd => arena.int_add(a, b),
            Self::IntSub => arena.int_sub(a, b),
            Self::IntMul => arena.int_mul(a, b),
            Self::IntDiv => arena.int_div(a, b),
            Self::IntMod => arena.int_mod(a, b),
            Self::IntLt => arena.int_lt(a, b),
            Self::IntLe => arena.int_le(a, b),
            Self::IntGt => arena.int_gt(a, b),
            Self::IntGe => arena.int_ge(a, b),
            Self::BvUaddo => arena.bv_uaddo(a, b),
            Self::BvSaddo => arena.bv_saddo(a, b),
            Self::BvUsubo => arena.bv_usubo(a, b),
            Self::BvSsubo => arena.bv_ssubo(a, b),
            Self::BvUmulo => arena.bv_umulo(a, b),
            Self::BvSmulo => arena.bv_smulo(a, b),
            Self::RealAdd => arena.real_add(a, b),
            Self::RealSub => arena.real_sub(a, b),
            Self::RealMul => arena.real_mul(a, b),
            Self::RealDiv => arena.real_div(a, b),
            Self::RealLt => arena.real_lt(a, b),
            Self::RealLe => arena.real_le(a, b),
            Self::RealGt => arena.real_gt(a, b),
            Self::RealGe => arena.real_ge(a, b),
        }
    }
}

#[derive(Clone, Deserialize, Serialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
enum Node {
    ArrayVariable {
        name: String,
        index: query::function::ScalarSort,
        element: query::function::ScalarSort,
    },
    ConstArray {
        index: query::function::ScalarSort,
        value: usize,
    },
    ArraySelect {
        array: usize,
        index: usize,
    },
    ArrayStore {
        array: usize,
        index: usize,
        value: usize,
    },
    Sequence {
        element: query::function::ScalarSort,
        elements: Vec<query::Literal>,
    },
    SequenceVariable {
        name: String,
        element: query::function::ScalarSort,
    },
    SequenceEmpty {
        element: query::function::ScalarSort,
    },
    SequenceUnit {
        arg: usize,
    },
    SequenceConcat {
        lhs: usize,
        rhs: usize,
    },
    SequenceLength {
        arg: usize,
    },
    String {
        code_points: Vec<u32>,
    },
    StringVariable {
        name: String,
    },
    StringConcat {
        lhs: usize,
        rhs: usize,
    },
    StringLength {
        arg: usize,
    },
    FpSelect {
        kind: arithmetic::Select,
        lhs: usize,
        rhs: usize,
        exp: u32,
        sig: u32,
    },
    FpRemainder {
        lhs: usize,
        rhs: usize,
        exp: u32,
        sig: u32,
    },
    FpToReal {
        arg: usize,
        exp: u32,
        sig: u32,
    },
    FpToBitVector {
        arg: usize,
        exp: u32,
        sig: u32,
        width: u32,
        #[serde(default)]
        signed: bool,
        #[serde(default)]
        rounding: arithmetic::Rounding,
    },
    FpFromRational {
        numerator: String,
        denominator: String,
        exp: u32,
        sig: u32,
        #[serde(default)]
        rounding: arithmetic::Rounding,
    },
    FpFromBitVector {
        arg: usize,
        width: u32,
        exp: u32,
        sig: u32,
        #[serde(default)]
        signed: bool,
        #[serde(default)]
        rounding: arithmetic::Rounding,
    },
    FpConvert {
        arg: usize,
        source_exp: u32,
        source_sig: u32,
        exp: u32,
        sig: u32,
        #[serde(default)]
        rounding: arithmetic::Rounding,
    },
    FpArithmetic {
        kind: arithmetic::Kind,
        exp: u32,
        sig: u32,
        #[serde(default)]
        rounding: arithmetic::Rounding,
        arguments: Vec<usize>,
    },
    FpUnary {
        kind: fp::Unary,
        exp: u32,
        sig: u32,
        arg: usize,
    },
    FpBinary {
        kind: fp::Binary,
        exp: u32,
        sig: u32,
        lhs: usize,
        rhs: usize,
    },
    FloatVariable {
        name: String,
        exp: u32,
        sig: u32,
    },
    RoundingModeVariable {
        name: String,
    },
    FloatFromBits {
        arg: usize,
        exp: u32,
        sig: u32,
    },
    RoundingModeFromBits {
        arg: usize,
    },
    Apply {
        function: usize,
        arguments: Vec<usize>,
    },
    Real {
        numerator: String,
        denominator: String,
    },
    RealVariable {
        name: String,
    },
    Integer {
        value: String,
    },
    IntegerVariable {
        name: String,
    },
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
    ZeroExtend {
        arg: usize,
        by: u32,
    },
    SignExtend {
        arg: usize,
        by: u32,
    },
    RotateLeft {
        arg: usize,
        by: u32,
    },
    RotateRight {
        arg: usize,
        by: u32,
    },
    Repeat {
        arg: usize,
        count: u32,
    },
    CoerceBitVector {
        arg: usize,
        width: u32,
    },
    IntToBitVector {
        arg: usize,
        width: u32,
    },
    BitVectorToInteger {
        arg: usize,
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
    Build {
        nodes: Vec<Node>,
        #[serde(default)]
        functions: Vec<query::function::Declaration>,
        #[serde(default)]
        limits: ConstructionLimits,
    },
}
#[derive(Clone, Copy)]
struct Shape {
    /// Peak precision charged for this builder.
    width: u32,
    /// Precision available to consumers of the result.
    precision: u32,
    depth: u32,
    closed: bool,
    allocations: u32,
    real: Option<RealBound>,
    sequence_length: Option<u32>,
    /// Generic sequence wire encoding, including full BV18 values.
    generic_sequence: bool,
    retained_bits: u64,
    array_entries: Option<u32>,
}
#[derive(Debug)]
enum Failure {
    Input(String),
    Resource(&'static str),
    RationalPool,
}
impl From<IrError> for Failure {
    fn from(error: IrError) -> Self {
        Self::Input(error.to_string())
    }
}
impl Failure {
    fn json(self) -> Value {
        match self {
            Self::Input(detail) => json!({"status":"error","detail":detail}),
            Self::Resource(reason) => json!({"status":"unknown","reason":reason}),
            Self::RationalPool => {
                json!({"status":"unknown","reason":"rational_literal_pool_capacity"})
            }
        }
    }
}
#[derive(Clone, Copy)]
struct RealBound {
    numerator: u32,
    denominator: u32,
}
fn precision_sum(a: u32, b: u32) -> Result<u32, Failure> {
    a.checked_add(b).ok_or(Failure::Resource("ir_width_limit"))
}
impl RealBound {
    fn total(self) -> Result<u32, Failure> {
        precision_sum(self.numerator, self.denominator)
    }
    fn checked_output(self) -> Self {
        // Native checked real arithmetic returns normalized i128 components
        // on success, including when an input was promoted. Declines stay unknown.
        Self {
            numerator: self.numerator.min(128),
            denominator: self.denominator.min(127),
        }
    }
}
fn real_literal_with(
    numerator: &str,
    denominator: &str,
    promote: impl FnOnce(&BigRational) -> Option<Rational>,
) -> Result<Rational, Failure> {
    let n = numerator
        .parse::<BigInt>()
        .map_err(|_| input("invalid rational numerator"))?;
    let d = denominator
        .parse::<BigInt>()
        .map_err(|_| input("invalid rational denominator"))?;
    if d == BigInt::from(0) {
        return Err(input("rational denominator must be nonzero"));
    }
    promote(&BigRational::new(n, d)).ok_or(Failure::RationalPool)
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
fn integer_width(value: &str) -> Result<u32, Failure> {
    let digits = value.strip_prefix('-').unwrap_or(value);
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return Err(input("integer literals require signed decimal strings"));
    }
    u32::try_from(digits.len())
        .ok()
        .and_then(|n| n.checked_mul(4))
        .and_then(|n| n.checked_add(1))
        .ok_or(Failure::Resource("ir_width_limit"))
}
impl Node {
    fn references(&self) -> Vec<usize> {
        match self {
            Self::Apply { arguments, .. } | Self::FpArithmetic { arguments, .. } => {
                arguments.clone()
            }
            Self::ConstArray { value: arg, .. }
            | Self::SequenceUnit { arg }
            | Self::SequenceLength { arg }
            | Self::StringLength { arg }
            | Self::FpToReal { arg, .. }
            | Self::FpToBitVector { arg, .. }
            | Self::FpFromBitVector { arg, .. }
            | Self::FpConvert { arg, .. }
            | Self::FpUnary { arg, .. }
            | Self::FloatFromBits { arg, .. }
            | Self::RoundingModeFromBits { arg }
            | Self::Unary { arg, .. }
            | Self::Extract { arg, .. }
            | Self::IntToBitVector { arg, .. }
            | Self::BitVectorToInteger { arg }
            | Self::ZeroExtend { arg, .. }
            | Self::SignExtend { arg, .. }
            | Self::RotateLeft { arg, .. }
            | Self::RotateRight { arg, .. }
            | Self::Repeat { arg, .. }
            | Self::CoerceBitVector { arg, .. } => vec![*arg],
            Self::ArraySelect {
                array: lhs,
                index: rhs,
            }
            | Self::SequenceConcat { lhs, rhs }
            | Self::StringConcat { lhs, rhs }
            | Self::FpSelect { lhs, rhs, .. }
            | Self::FpRemainder { lhs, rhs, .. }
            | Self::FpBinary { lhs, rhs, .. }
            | Self::Binary { lhs, rhs, .. }
            | Self::Concat {
                high: lhs,
                low: rhs,
            } => vec![*lhs, *rhs],
            Self::ArrayStore {
                array,
                index,
                value,
            } => vec![*array, *index, *value],
            Self::Ite {
                condition,
                then_node,
                else_node,
            } => vec![*condition, *then_node, *else_node],
            Self::ArrayVariable { .. }
            | Self::Sequence { .. }
            | Self::SequenceVariable { .. }
            | Self::SequenceEmpty { .. }
            | Self::String { .. }
            | Self::StringVariable { .. }
            | Self::FpFromRational { .. }
            | Self::FloatVariable { .. }
            | Self::RoundingModeVariable { .. }
            | Self::Real { .. }
            | Self::RealVariable { .. }
            | Self::Integer { .. }
            | Self::IntegerVariable { .. }
            | Self::Bool { .. }
            | Self::BitVector { .. }
            | Self::BoolVariable { .. }
            | Self::BitVectorVariable { .. } => vec![],
        }
    }
    fn real_shape(&self, deps: &[Shape]) -> Result<Option<(RealBound, u32)>, Failure> {
        if !deps.iter().all(|s| s.closed) {
            return Ok(None);
        }
        let operand = |index: usize| {
            deps[index].real.unwrap_or(RealBound {
                numerator: deps[index].precision,
                denominator: deps[index].precision,
            })
        };
        let bounds = match self {
            Self::FpToReal { .. } => {
                return Ok(Some((
                    RealBound {
                        numerator: 128,
                        denominator: 127,
                    },
                    255,
                )));
            }
            Self::Real {
                numerator,
                denominator,
            } => {
                let bounds = RealBound {
                    numerator: integer_width(numerator)?,
                    denominator: integer_width(denominator)?,
                };
                return Ok(Some((bounds, bounds.total()?)));
            }
            Self::Unary {
                kind: Unary::IntToReal,
                ..
            } => {
                let precision = deps[0].precision;
                return Ok(Some((
                    RealBound {
                        numerator: precision.min(128),
                        denominator: 1,
                    },
                    precision.max(129),
                )));
            }
            Self::Unary {
                kind: Unary::RealNeg,
                ..
            } => {
                let a = operand(0);
                RealBound {
                    numerator: precision_sum(a.numerator, 1)?,
                    denominator: a.denominator,
                }
            }
            Self::Binary {
                kind: Binary::RealAdd | Binary::RealSub,
                ..
            } => {
                let (a, b) = (operand(0), operand(1));
                RealBound {
                    numerator: precision_sum(
                        precision_sum(a.numerator, b.denominator)?
                            .max(precision_sum(b.numerator, a.denominator)?),
                        1,
                    )?,
                    denominator: precision_sum(a.denominator, b.denominator)?,
                }
            }
            Self::Binary {
                kind: Binary::RealMul,
                ..
            } => {
                let (a, b) = (operand(0), operand(1));
                RealBound {
                    numerator: precision_sum(a.numerator, b.numerator)?,
                    denominator: precision_sum(a.denominator, b.denominator)?,
                }
            }
            Self::Binary {
                kind: Binary::RealDiv,
                ..
            } => {
                let (a, b) = (operand(0), operand(1));
                RealBound {
                    numerator: precision_sum(a.numerator, b.denominator)?,
                    denominator: precision_sum(a.denominator, b.numerator)?,
                }
            }
            _ => return Ok(None),
        };
        Ok(Some((bounds.checked_output(), bounds.total()?)))
    }
    fn shape(&self, earlier: &[Shape]) -> Result<Shape, Failure> {
        self.shape_with_functions(earlier, &[])
    }
    fn shape_with_functions(
        &self,
        earlier: &[Shape],
        functions: &[Sort],
    ) -> Result<Shape, Failure> {
        if let Self::FpArithmetic {
            kind, arguments, ..
        } = self
            && arguments.len() != kind.arity()
        {
            return Err(input("FP arithmetic arity mismatch"));
        }
        if let Self::Apply { arguments, .. } = self
            && arguments.len() > MAX_NODES
        {
            return Err(Failure::Resource("function_argument_count_limit"));
        }
        let references = self.references();
        let deps = references
            .into_iter()
            .map(|i| reference(earlier, i))
            .collect::<Result<Vec<_>, _>>()?;
        if let Some(shape) = arrays::shape(self, &deps)? {
            return Ok(shape);
        }
        if let Some(shape) = sequences::shape(self, &deps)? {
            return Ok(shape);
        }
        if let Some(shape) = strings::shape(self, &deps)? {
            return Ok(shape);
        }
        if let Self::Apply { function, .. } = self {
            let sort = functions
                .get(*function)
                .ok_or_else(|| input("function reference outside source declarations"))?;
            let width = match sort {
                Sort::BitVec(width) => *width,
                Sort::Float { exp, sig } => exp
                    .checked_add(*sig)
                    .ok_or(Failure::Resource("ir_width_limit"))?,
                Sort::RoundingMode => 3,
                _ => 1,
            };
            return Ok(Shape {
                width,
                precision: width,
                depth: deps
                    .iter()
                    .map(|shape| shape.depth)
                    .max()
                    .unwrap_or(0)
                    .checked_add(1)
                    .ok_or(Failure::Resource("ir_depth_limit"))?,
                closed: false,
                allocations: 1,
                real: None,
                sequence_length: None,
                generic_sequence: false,
                retained_bits: 0,
                array_entries: None,
            });
        }
        let maximum = deps.iter().map(|s| s.precision).max().unwrap_or(1);
        let real_shape = self.real_shape(&deps)?;
        let width = match self {
            Self::ArrayVariable { .. }
            | Self::ConstArray { .. }
            | Self::ArraySelect { .. }
            | Self::ArrayStore { .. }
            | Self::Sequence { .. }
            | Self::SequenceVariable { .. }
            | Self::SequenceEmpty { .. }
            | Self::SequenceUnit { .. }
            | Self::SequenceConcat { .. }
            | Self::SequenceLength { .. }
            | Self::String { .. }
            | Self::StringVariable { .. }
            | Self::StringConcat { .. }
            | Self::StringLength { .. } => unreachable!("sequence/string shapes handled above"),
            Self::Real { .. }
            | Self::Unary {
                kind: Unary::RealNeg | Unary::IntToReal,
                ..
            }
            | Self::Binary {
                kind: Binary::RealAdd | Binary::RealSub | Binary::RealMul | Binary::RealDiv,
                ..
            } => real_shape.map_or(1, |(_, peak)| peak),
            Self::Unary {
                kind: Unary::RealToInt | Unary::RealIsInt,
                ..
            }
            | Self::Binary {
                kind: Binary::RealLt | Binary::RealLe | Binary::RealGt | Binary::RealGe,
                ..
            } => {
                if deps.iter().all(|s| s.closed) {
                    maximum
                } else {
                    1
                }
            }
            Self::FpSelect { exp, sig, .. } => {
                maximum.max(arithmetic::select_expansion(*exp, *sig)?.peak)
            }
            Self::FpRemainder { exp, sig, .. } => {
                maximum.max(arithmetic::remainder_expansion(*exp, *sig)?.peak)
            }
            Self::FpToReal { exp, sig, .. } => {
                maximum.max(arithmetic::real_expansion(*exp, *sig)?.peak)
            }
            Self::FpToBitVector {
                exp, sig, width, ..
            } => maximum.max(arithmetic::to_integer_expansion(*exp, *sig, *width)?.peak),
            Self::FpFromRational {
                numerator,
                denominator,
                exp,
                sig,
                ..
            } => arithmetic::rational_expansion(numerator, denominator, *exp, *sig)?.peak,
            Self::FpFromBitVector {
                width, exp, sig, ..
            } => maximum.max(arithmetic::integer_expansion(*width, *exp, *sig)?.peak),
            Self::FpConvert {
                source_exp,
                source_sig,
                exp,
                sig,
                ..
            } => maximum.max(
                arithmetic::conversion_expansion((*source_exp, *source_sig), (*exp, *sig))?.peak,
            ),
            Self::FpArithmetic { kind, exp, sig, .. } => {
                maximum.max(kind.expansion(*exp, *sig)?.peak)
            }
            Self::FpUnary { exp, sig, .. } | Self::FpBinary { exp, sig, .. } => {
                maximum.max(fp::width(*exp, *sig)?)
            }
            Self::FloatVariable { name: n, exp, sig } => {
                name(n)?;
                if *exp <= 1 || *sig <= 1 {
                    return Err(input("invalid floating-point format"));
                }
                exp.checked_add(*sig)
                    .ok_or(Failure::Resource("ir_width_limit"))?
            }
            Self::RoundingModeVariable { name: n } => {
                name(n)?;
                3
            }
            Self::FloatFromBits { exp, sig, .. } => {
                if *exp <= 1 || *sig <= 1 {
                    return Err(input("invalid floating-point format"));
                }
                let width = exp
                    .checked_add(*sig)
                    .ok_or(Failure::Resource("ir_width_limit"))?;
                maximum.max(width)
            }
            Self::RoundingModeFromBits { .. } => maximum.max(3),
            Self::Apply { .. } => return Err(input("function shape invariant")),
            Self::Bool { .. } => 1,
            Self::Integer { value } => integer_width(value)?,
            Self::BitVector { bits } => {
                if bits.is_empty() || !bits.bytes().all(|b| b == b'0' || b == b'1') {
                    return Err(input("bit-vector literals require nonempty binary strings"));
                }
                u32::try_from(bits.len()).map_err(|_| Failure::Resource("ir_width_limit"))?
            }
            Self::BoolVariable { name: n }
            | Self::IntegerVariable { name: n }
            | Self::RealVariable { name: n } => {
                name(n)?;
                1
            }
            Self::BitVectorVariable { name: n, width } => {
                name(n)?;
                *width
            }
            // Keep source precision while reserving the entire output. The
            // squared maximum bounds the input/output product used by exact
            // signed-bit extraction; a narrow result cannot erase its cost.
            Self::IntToBitVector { width, .. } | Self::CoerceBitVector { width, .. } => {
                if *width == 0 {
                    return Err(input("bit-vector width must be positive"));
                }
                maximum.max(*width)
            }
            Self::ZeroExtend { by, .. } | Self::SignExtend { by, .. } => {
                maximum
                    .checked_add(*by)
                    .ok_or(Failure::Resource("ir_width_limit"))?
            }
            Self::Repeat { count, .. } => {
                if *count == 0 {
                    return Err(input("repeat count must be positive"));
                }
                maximum
                    .checked_mul(*count)
                    .ok_or(Failure::Resource("ir_width_limit"))?
            }
            Self::Binary {
                kind: Binary::BvUaddo,
                ..
            } => maximum
                .checked_add(1)
                .ok_or(Failure::Resource("ir_width_limit"))?,
            Self::Binary {
                kind: Binary::BvSmulo,
                ..
            } => maximum
                .checked_mul(2)
                .ok_or(Failure::Resource("ir_width_limit"))?,
            Self::Unary {
                kind: Unary::IntNeg | Unary::IntAbs,
                ..
            } => maximum
                .checked_add(1)
                .ok_or(Failure::Resource("ir_width_limit"))?,
            Self::Unary {
                kind: Unary::IntPow2,
                ..
            } => maximum.max(127),
            Self::Binary {
                kind: Binary::IntAdd | Binary::IntSub | Binary::IntDiv | Binary::IntMod,
                ..
            } => maximum
                .checked_add(1)
                .ok_or(Failure::Resource("ir_width_limit"))?,
            Self::Binary {
                kind: Binary::IntMul,
                ..
            }
            | Self::Concat { .. } => deps[0]
                .width
                .checked_add(deps[1].width)
                .ok_or(Failure::Resource("ir_width_limit"))?,
            _ => maximum,
        };
        let variable = matches!(
            self,
            Self::FloatVariable { .. }
                | Self::RoundingModeVariable { .. }
                | Self::BoolVariable { .. }
                | Self::BitVectorVariable { .. }
                | Self::IntegerVariable { .. }
                | Self::RealVariable { .. }
        );
        let closed = !variable && deps.iter().all(|s| s.closed);
        // A symbolic integer expression stores an application, not a bounded
        // integer value. No magnitude is assumed until an assignment exists.
        let symbolic_integer = !closed
            && matches!(
                self,
                Self::Unary {
                    kind: Unary::IntNeg | Unary::IntAbs | Unary::IntPow2,
                    ..
                } | Self::Binary {
                    kind: Binary::IntAdd
                        | Binary::IntSub
                        | Binary::IntMul
                        | Binary::IntDiv
                        | Binary::IntMod
                        | Binary::IntLt
                        | Binary::IntLe
                        | Binary::IntGt
                        | Binary::IntGe,
                    ..
                }
            );
        let width = if symbolic_integer { 1 } else { width };
        // Native derived builders allocate several applications/constants and
        // can deepen the DAG by more than a single request edge (ADR-5203).
        let (allocations, added_depth) = match self {
            Self::FpSelect { exp, sig, .. } => {
                let bounds = arithmetic::select_expansion(*exp, *sig)?;
                (bounds.allocations, bounds.depth)
            }
            Self::FpRemainder { exp, sig, .. } => {
                let bounds = arithmetic::remainder_expansion(*exp, *sig)?;
                (bounds.allocations, bounds.depth)
            }
            Self::FpToReal { exp, sig, .. } => {
                let bounds = arithmetic::real_expansion(*exp, *sig)?;
                (bounds.allocations, bounds.depth)
            }
            Self::FpToBitVector {
                exp, sig, width, ..
            } => {
                let bounds = arithmetic::to_integer_expansion(*exp, *sig, *width)?;
                (bounds.allocations, bounds.depth)
            }
            Self::FpFromRational {
                numerator,
                denominator,
                exp,
                sig,
                ..
            } => {
                let bounds = arithmetic::rational_expansion(numerator, denominator, *exp, *sig)?;
                (bounds.allocations, bounds.depth)
            }
            Self::FpFromBitVector {
                width, exp, sig, ..
            } => {
                let bounds = arithmetic::integer_expansion(*width, *exp, *sig)?;
                (bounds.allocations, bounds.depth)
            }
            Self::FpConvert {
                source_exp,
                source_sig,
                exp,
                sig,
                ..
            } => {
                let bounds =
                    arithmetic::conversion_expansion((*source_exp, *source_sig), (*exp, *sig))?;
                (bounds.allocations, bounds.depth)
            }
            Self::FpArithmetic { kind, exp, sig, .. } => {
                let expansion = kind.expansion(*exp, *sig)?;
                (expansion.allocations, expansion.depth)
            }
            Self::FpUnary { .. } | Self::FpBinary { .. } => (128, 32),
            Self::Unary {
                kind: Unary::BvNego,
                ..
            } => (2, 1),
            Self::Binary {
                kind: Binary::BvUaddo,
                ..
            } => (6, 4),
            Self::Binary {
                kind: Binary::BvSaddo,
                ..
            } => (8, 5),
            Self::Binary {
                kind: Binary::BvSsubo,
                ..
            } => (9, 5),
            Self::Binary {
                kind: Binary::BvUmulo,
                ..
            } => (3, 2),
            Self::Binary {
                kind: Binary::BvSmulo,
                ..
            } => (7, 6),
            Self::Repeat { count, .. } => (count.saturating_sub(1), count.saturating_sub(1)),
            _ => (1, 1),
        };
        let precision = if let Some((bounds, _)) = real_shape {
            bounds.total()?
        } else {
            match self {
                Self::FpSelect { exp, sig, .. } => arithmetic::select_expansion(*exp, *sig)?.output,
                Self::FpRemainder { exp, sig, .. } => {
                    arithmetic::remainder_expansion(*exp, *sig)?.output
                }
                Self::FpToReal { exp, sig, .. } => arithmetic::real_expansion(*exp, *sig)?.output,
                Self::FpToBitVector { width, .. } => *width,
                Self::FpFromRational { exp, sig, .. } => fp::width(*exp, *sig)?,
                Self::FpFromBitVector {
                    width, exp, sig, ..
                } => arithmetic::integer_expansion(*width, *exp, *sig)?.output,
                Self::FpConvert {
                    source_exp,
                    source_sig,
                    exp,
                    sig,
                    ..
                } => {
                    arithmetic::conversion_expansion((*source_exp, *source_sig), (*exp, *sig))?
                        .output
                }
                Self::FpArithmetic { kind, exp, sig, .. } => kind.expansion(*exp, *sig)?.output,
                Self::IntToBitVector { width, .. } | Self::CoerceBitVector { width, .. } => *width,
                Self::Extract { high, low, .. } => high
                    .checked_sub(*low)
                    .and_then(|width| width.checked_add(1))
                    .ok_or_else(|| input("extract bounds must define a nonempty slice"))?,
                Self::Unary {
                    kind: Unary::Not | Unary::BvNego | Unary::RealIsInt,
                    ..
                }
                | Self::Binary {
                    kind:
                        Binary::And
                        | Binary::Or
                        | Binary::Xor
                        | Binary::Implies
                        | Binary::Eq
                        | Binary::BvUlt
                        | Binary::BvUle
                        | Binary::BvUgt
                        | Binary::BvUge
                        | Binary::BvSlt
                        | Binary::BvSle
                        | Binary::BvSgt
                        | Binary::BvSge
                        | Binary::BvComp
                        | Binary::IntLt
                        | Binary::IntLe
                        | Binary::IntGt
                        | Binary::IntGe
                        | Binary::BvUaddo
                        | Binary::BvSaddo
                        | Binary::BvUsubo
                        | Binary::BvSsubo
                        | Binary::BvUmulo
                        | Binary::BvSmulo
                        | Binary::RealLt
                        | Binary::RealLe
                        | Binary::RealGt
                        | Binary::RealGe,
                    ..
                } => 1,
                _ => width,
            }
        };
        Ok(Shape {
            width,
            precision,
            depth: deps
                .iter()
                .map(|s| s.depth)
                .max()
                .unwrap_or(0)
                .checked_add(added_depth)
                .ok_or(Failure::Resource("ir_depth_limit"))?,
            closed,
            allocations,
            real: real_shape.map(|(bounds, _)| bounds),
            sequence_length: if matches!(self, Self::Ite { .. }) {
                deps[1]
                    .sequence_length
                    .zip(deps[2].sequence_length)
                    .map(|(left, right)| left.max(right))
            } else {
                None
            },
            generic_sequence: matches!(self, Self::Ite { .. })
                && deps[1..].iter().any(|dep| dep.generic_sequence),
            array_entries: None,
            retained_bits: if matches!(self, Self::Ite { .. }) {
                deps.iter()
                    .filter_map(|dep| dep.sequence_length)
                    .max()
                    .map_or(0, |len| {
                        if deps[1..].iter().any(|dep| dep.generic_sequence) {
                            sequences::retained_bits(len, precision)
                        } else {
                            18 * u64::from(len)
                        }
                    })
            } else {
                0
            },
        })
    }
}
#[derive(Default)]
struct Ledger {
    bits: u64,
    work: u64,
    native_nodes: u64,
}
impl Ledger {
    fn reserve_in(&mut self, shape: &Shape, limits: ConstructionLimits) -> Result<(), Failure> {
        if shape.width == 0 {
            return Err(input("bit-vector width must be positive"));
        }
        if shape.width > MAX_WIDTH {
            return Err(Failure::Resource("ir_width_limit"));
        }
        if shape.depth > limits.depth {
            return Err(Failure::Resource("ir_depth_limit"));
        }
        // Closed-value precision and retained storage share one conservative
        // account. Unassigned integer symbols reserve stored metadata only;
        // their mathematical domains are unrestricted and never evaluated here.
        self.native_nodes += u64::from(shape.allocations);
        if self.native_nodes > limits.native_nodes {
            return Err(Failure::Resource("ir_native_node_limit"));
        }
        let retained = u64::from(shape.allocations.max(1));
        self.bits += u64::from(shape.width) * retained + shape.retained_bits;
        self.work += (u64::from(shape.width).pow(2) + 1) * retained + shape.retained_bits;
        if self.bits > limits.cumulative_bits {
            return Err(Failure::Resource("ir_cumulative_bit_limit"));
        }
        if self.work > limits.work {
            return Err(Failure::Resource("ir_work_limit"));
        }
        Ok(())
    }
}
fn input_node_count(nodes: &[Node]) -> usize {
    nodes.iter().fold(0_usize, |total, node| {
        total.saturating_add(match node {
            Node::Sequence { elements, .. } => elements.len().saturating_add(1),
            _ => 1,
        })
    })
}
fn admit(nodes: &[Node]) -> Result<Vec<Shape>, Failure> {
    admit_with_functions(nodes, &[])
}
fn admit_with_functions(nodes: &[Node], functions: &[Sort]) -> Result<Vec<Shape>, Failure> {
    admit_with_limits(nodes, functions, ConstructionLimits::default())
}
fn admit_with_limits(
    nodes: &[Node],
    functions: &[Sort],
    limits: ConstructionLimits,
) -> Result<Vec<Shape>, Failure> {
    limits.validate()?;
    if input_node_count(nodes) > MAX_NODES {
        return Err(Failure::Resource("ir_node_limit"));
    }
    let mut shapes = Vec::with_capacity(nodes.len());
    let mut ledger = Ledger::default();
    for node in nodes {
        let shape = node.shape_with_functions(&shapes, functions)?;
        ledger.reserve_in(&shape, limits)?;
        shapes.push(shape);
    }
    Ok(shapes)
}

fn bits_value(bits: &str) -> axeyum_ir::WideUint {
    axeyum_ir::WideUint::from_lsb_bits(&bits.bytes().rev().map(|b| b == b'1').collect::<Vec<_>>())
}
fn value_json(value: NativeValue) -> Value {
    match value {
        value @ NativeValue::Seq(_) => match strings::points(&value) {
            Ok(code_points) => json!({"kind":"string","code_points":code_points}),
            Err(error) => error.json(),
        },
        NativeValue::Real(value) => {
            let big = value.to_big_rational();
            json!({"kind":"real","numerator":big.numer().to_string(),"denominator":big.denom().to_string()})
        }
        NativeValue::Int(value) => json!({"kind":"integer","value":value.to_string()}),
        NativeValue::WideInt(value) => json!({"kind":"integer","value":value.to_string()}),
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
impl Node {
    fn native(self, arena: &mut TermArena, terms: &[TermId]) -> Result<TermId, Failure> {
        self.native_with_functions(arena, terms, &[])
    }
    fn native_with_functions(
        self,
        arena: &mut TermArena,
        terms: &[TermId],
        functions: &[axeyum_ir::FuncId],
    ) -> Result<TermId, Failure> {
        Ok(match self {
            Node::ArrayVariable {
                name,
                index,
                element,
            } => {
                let symbol = arena.declare(&name, arrays::sort(&index, &element)?)?;
                arena.var(symbol)
            }
            Node::ConstArray { index, value } => {
                arena.const_array_with_index_sort(index.native()?, terms[value])?
            }
            Node::ArraySelect { array, index } => arena.select(terms[array], terms[index])?,
            Node::ArrayStore {
                array,
                index,
                value,
            } => arena.store(terms[array], terms[index], terms[value])?,
            Node::Sequence { element, elements } => sequences::literal(arena, &element, &elements)?,
            Node::SequenceVariable { name, element } => {
                let key = sequences::element_key(&element)?;
                let symbol = arena.declare(&name, Sort::Seq(key))?;
                arena.var(symbol)
            }
            Node::SequenceEmpty { element } => {
                let key = axeyum_ir::ArraySortKey::from_sort(element.native()?)
                    .ok_or_else(|| input("sequence element requires a scalar sort"))?;
                arena.seq_empty(key)
            }
            Node::SequenceUnit { arg } => sequences::unit(arena, terms[arg])?,
            Node::SequenceConcat { lhs, rhs } => arena.seq_concat(terms[lhs], terms[rhs])?,
            Node::SequenceLength { arg } => arena.seq_len(terms[arg])?,
            Node::String { code_points } => strings::literal(arena, &code_points)?,
            Node::StringVariable { name } => {
                let symbol = arena.declare(&name, Sort::string())?;
                arena.var(symbol)
            }
            Node::StringConcat { lhs, rhs } => arena.seq_concat(terms[lhs], terms[rhs])?,
            Node::StringLength { arg } => arena.seq_len(terms[arg])?,
            Node::FpSelect {
                kind,
                lhs,
                rhs,
                exp,
                sig,
            } => kind.native(arena, terms[lhs], terms[rhs], exp, sig)?,
            Node::FpRemainder { lhs, rhs, exp, sig } => {
                arithmetic::remainder(arena, terms[lhs], terms[rhs], exp, sig)?
            }
            Node::FpToReal { arg, exp, sig } => arithmetic::to_real(arena, terms[arg], exp, sig)?,
            Node::FpToBitVector {
                arg,
                exp,
                sig,
                width,
                signed,
                rounding,
            } => arithmetic::to_integer_bits(arena, terms[arg], exp, sig, width, signed, rounding)?,
            Node::FpFromRational {
                numerator,
                denominator,
                exp,
                sig,
                rounding,
            } => arithmetic::from_rational(arena, &numerator, &denominator, exp, sig, rounding)?,
            Node::FpFromBitVector {
                arg,
                width,
                exp,
                sig,
                signed,
                rounding,
            } => {
                arithmetic::from_integer_bits(arena, terms[arg], width, exp, sig, signed, rounding)?
            }
            Node::FpConvert {
                arg,
                source_exp,
                source_sig,
                exp,
                sig,
                rounding,
            } => arithmetic::convert(
                arena,
                (source_exp, source_sig),
                (exp, sig),
                rounding,
                terms[arg],
            )?,
            Node::FpArithmetic {
                kind,
                exp,
                sig,
                rounding,
                arguments,
            } => {
                let arguments = arguments
                    .iter()
                    .map(|i| {
                        terms
                            .get(*i)
                            .copied()
                            .ok_or_else(|| input("FP argument must reference an earlier node"))
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                kind.native(arena, exp, sig, rounding, &arguments)?
            }
            Node::FpUnary {
                kind,
                exp,
                sig,
                arg,
            } => kind.native(arena, exp, sig, terms[arg])?,
            Node::FpBinary {
                kind,
                exp,
                sig,
                lhs,
                rhs,
            } => kind.native(arena, exp, sig, terms[lhs], terms[rhs])?,
            Node::FloatVariable { name, exp, sig } => {
                let symbol = arena.declare(&name, Sort::Float { exp, sig })?;
                arena.var(symbol)
            }
            Node::RoundingModeVariable { name } => {
                let symbol = arena.declare(&name, Sort::RoundingMode)?;
                arena.var(symbol)
            }
            Node::FloatFromBits { arg, exp, sig } => arena.fp_from_bits(terms[arg], exp, sig)?,
            Node::RoundingModeFromBits { arg } => arena.rounding_mode_from_bits(terms[arg])?,
            Node::Apply {
                function,
                arguments,
            } => {
                let function = *functions
                    .get(function)
                    .ok_or_else(|| input("function reference outside source declarations"))?;
                let arguments = arguments
                    .iter()
                    .map(|index| {
                        terms.get(*index).copied().ok_or_else(|| {
                            input("function argument must reference an earlier node")
                        })
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                arena.apply(function, &arguments)?
            }
            Node::Real {
                numerator,
                denominator,
            } => arena.real_const(real_literal_with(
                &numerator,
                &denominator,
                Rational::from_big_rational,
            )?),
            Node::RealVariable { name } => arena.real_var(&name)?,
            Node::Integer { value } => arena.int_const_big(
                axeyum_ir::WideInt::parse(&value)
                    .ok_or_else(|| input("invalid integer literal"))?,
            ),
            Node::IntegerVariable { name } => arena.int_var(&name)?,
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
            Node::Unary { kind, arg } => kind.native(arena, terms[arg])?,
            Node::Binary { kind, lhs, rhs } => kind.native(arena, terms[lhs], terms[rhs])?,
            Node::Ite {
                condition,
                then_node,
                else_node,
            } => arena.ite(terms[condition], terms[then_node], terms[else_node])?,
            Node::ZeroExtend { arg, by } => arena.zero_ext(by, terms[arg])?,
            Node::SignExtend { arg, by } => arena.sign_ext(by, terms[arg])?,
            Node::RotateLeft { arg, by } => arena.rotate_left(by, terms[arg])?,
            Node::RotateRight { arg, by } => arena.rotate_right(by, terms[arg])?,
            Node::Repeat { arg, count } => arena.bv_repeat(count, terms[arg])?,
            Node::CoerceBitVector { arg, width } => arena.coerce_to(terms[arg], width)?,
            Node::IntToBitVector { arg, width } => arena.int2bv(width, terms[arg])?,
            Node::BitVectorToInteger { arg } => arena.bv2nat(terms[arg])?,
            Node::Extract { arg, high, low } => arena.extract(high, low, terms[arg])?,
            Node::Concat { high, low } => arena.concat(terms[high], terms[low])?,
        })
    }
}
struct OwnedDag {
    arena: TermArena,
    terms: Vec<TermId>,
    shapes: Vec<Shape>,
}
fn construct(nodes: &[Node]) -> Result<OwnedDag, Failure> {
    let shapes = admit(nodes)?;
    let mut arena = TermArena::new();
    let mut terms = Vec::with_capacity(nodes.len());
    for node in nodes.iter().cloned() {
        let term = node.native(&mut arena, &terms)?;
        terms.push(term);
    }
    Ok(OwnedDag {
        arena,
        terms,
        shapes,
    })
}
fn sort_json(sort: Sort) -> Result<Value, Failure> {
    Ok(match sort {
        Sort::Array { .. } => arrays::sort_json(sort)?,
        sort if sort == Sort::string() => json!({"kind":"string"}),
        Sort::Float { exp, sig } => json!({"kind":"float","exp":exp,"sig":sig}),
        Sort::RoundingMode => json!({"kind":"rounding_mode"}),
        Sort::Real => json!({"kind":"real"}),
        Sort::Int => json!({"kind":"integer"}),
        Sort::Bool => json!({"kind":"bool"}),
        Sort::BitVec(width) => json!({"kind":"bit_vector","width":width}),
        _ => return Err(input("unexpected sort outside admitted slice")),
    })
}
fn build(
    nodes: Vec<Node>,
    mut functions: Vec<query::function::Declaration>,
    limits: ConstructionLimits,
) -> Result<Value, Failure> {
    limits.validate()?;
    let sequence_mode = nodes.iter().any(|node| {
        matches!(
            node,
            Node::ArrayVariable { .. }
                | Node::ConstArray { .. }
                | Node::ArraySelect { .. }
                | Node::ArrayStore { .. }
                | Node::Sequence { .. }
                | Node::SequenceVariable { .. }
                | Node::SequenceEmpty { .. }
                | Node::SequenceUnit { .. }
                | Node::SequenceConcat { .. }
                | Node::SequenceLength { .. }
                | Node::String { .. }
                | Node::StringVariable { .. }
                | Node::StringConcat { .. }
                | Node::StringLength { .. }
        )
    });
    query::function::append_completions(&nodes, &mut functions)?;
    let (dag, declared_functions) =
        if functions.is_empty() && limits == ConstructionLimits::default() {
            (construct(&nodes)?, Vec::new())
        } else {
            let mut budget = axeyum_ir::poly_big::admitted::Budget::new(Default::default());
            let mut arena = TermArena::new();
            let ids = query::function::declare(&functions, &mut arena, &mut budget)?;
            let result_sorts = ids
                .iter()
                .map(|id| arena.function(*id).2)
                .collect::<Vec<_>>();
            let shapes = admit_with_limits(&nodes, &result_sorts, limits)?;
            let mut terms = Vec::with_capacity(nodes.len());
            for node in nodes.iter().cloned() {
                terms.push(node.native_with_functions(&mut arena, &terms, &ids)?);
            }
            (
                OwnedDag {
                    arena,
                    terms,
                    shapes,
                },
                ids,
            )
        };
    let OwnedDag {
        arena,
        terms,
        shapes,
    } = dag;
    let assignment = Assignment::new();
    let mut memo = std::collections::HashMap::new();
    let mut rows = Vec::with_capacity(terms.len());
    let mut evaluation_budget = axeyum_ir::poly_big::admitted::Budget::new(Default::default());
    for (index, term) in terms.into_iter().enumerate() {
        let native_sort = arena.sort_of(term);
        let sort = if shapes[index].generic_sequence {
            sequences::sort_json(native_sort)?
        } else {
            sort_json(native_sort)?
        };
        let evaluation = if shapes[index].closed {
            let evaluated = if sequence_mode {
                axeyum_ir::eval_with_memo_admitted(
                    &arena,
                    term,
                    &assignment,
                    &mut memo,
                    &mut evaluation_budget,
                )
            } else {
                eval_with_memo(&arena, term, &assignment, &mut memo)
            };
            match evaluated {
                Ok(value) => {
                    if matches!(native_sort, Sort::Array { .. }) {
                        match arrays::value_json(&value, native_sort, &mut evaluation_budget) {
                            Ok(value) => json!({"status":"ok","value":value}),
                            Err(error) => {
                                json!({"status":"unknown","reason":"native_evaluation_declined","detail":format!("{error:?}")})
                            }
                        }
                    } else if shapes[index].generic_sequence {
                        match sequences::value_json(value, native_sort) {
                            Ok(value) => json!({"status":"ok","value":value}),
                            Err(error) => {
                                json!({"status":"unknown","reason":"native_evaluation_declined","detail":format!("{error:?}")})
                            }
                        }
                    } else {
                        json!({"status":"ok","value":value_json(value)})
                    }
                }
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
        json!({"status":"ok","nodes":rows,"native_nodes":arena.len(),"native_functions":arena.functions().count(),"function_declarations":declared_functions.iter().map(|id|id.index()).collect::<Vec<_>>(),"function_signatures":query::function::descriptions(&declared_functions,&arena)?,"assurance":"native_construction_and_ground_evaluation","kernel_admitted":false}),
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
            json!({"status":"ok","construction_limits":ConstructionLimits::capabilities(),"sorts":["bool","bit_vector","integer","real","float","rounding_mode","string","sequence","array"],"unary":Unary::NAMES,"binary":Binary::NAMES,"nodes":["integer","integer_variable","bool","bit_vector","bool_variable","bit_vector_variable","unary","binary","ite","extract","concat","int_to_bit_vector","bit_vector_to_integer","zero_extend","sign_extend","rotate_left","rotate_right","repeat","coerce_bit_vector","real","real_variable","apply","float_from_bits","rounding_mode_from_bits","float_variable","rounding_mode_variable","fp_unary","fp_binary","fp_arithmetic","fp_convert","fp_from_bit_vector","fp_from_rational","fp_to_bit_vector","fp_to_real","fp_remainder","fp_select","string","string_variable","string_concat","string_length","sequence","sequence_variable","sequence_empty","sequence_unit","sequence_concat","sequence_length","array_variable","const_array","array_select","array_store"],"array_entries_max":arrays::MAX_ENTRIES,"array_encoding":"flat scalar index/element sorts with exact default and ordered scalar overrides","sequence_elements_max":sequences::MAX_ELEMENTS,"sequence_encoding":"flat scalar elements with owning element sort; BV18 sequences use full bit patterns rather than string code points","fp_arithmetic":arithmetic::Kind::NAMES,"fp_rounding":arithmetic::Rounding::NAMES,"fp_unary":fp::Unary::NAMES,"fp_binary":fp::Binary::NAMES,"function_semantics":"request-owned typed declarations; application function indices name declarations, arguments name earlier nodes; interpretations require query replay","references":"earlier request node indices; native indices are diagnostic only","bit_encoding":"full-width MSB-first binary strings","integer_encoding":"signed decimal strings","real_encoding":"normalized numerator/positive denominator decimal strings","string_encoding":"exact SMT code-point arrays in 0..=196607","string_elements_max":strings::MAX_ELEMENTS,"real_arithmetic":"native checked i128 fraction results; overflow remains unknown; division by zero follows the evaluator completion","real_integer_observations":"rational floor and integrality are exact; integer-to-real retains native checked input support","rational_pool_capacity":Rational::big_pool_capacity(),"integer_to_bit_vector":"exact modulo 2^width for admitted closed integers","bit_vector_to_integer":"native nonnegative conversion; values outside the checked reference range remain unknown","integer_arithmetic":"native checked range; overflow and unsupported wide combinations remain unknown; zero-divisor values follow the evaluator completion","evaluation":"closed terms only; symbol dependencies remain unknown","limits":{"input_bytes":MAX_BYTES,"nodes":MAX_NODES,"native_nodes":MAX_NATIVE_NODES,"width":MAX_WIDTH,"depth":MAX_DEPTH,"cumulative_bits":MAX_BITS,"cumulative_work_estimate":MAX_WORK}}),
        ),
        Request::Build {
            nodes,
            functions,
            limits,
        } => build(nodes, functions, limits),
    };
    match result {
        Ok(value) => value,
        Err(error) => error.json(),
    }
}
/// Construct a request-owned typed scalar/string DAG and evaluate closed terms.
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

#[cfg(test)]
mod integer_tests {
    use super::*;
    fn run(nodes: Value) -> Value {
        serde_json::from_str(&ir_json(&json!({"op":"build","nodes":nodes}).to_string())).unwrap()
    }
    #[test]
    fn signed_euclidean_and_zero_completion_values_are_exact() {
        for (a, b, q, r) in [
            (7, 3, 2, 1),
            (-7, 3, -3, 2),
            (7, -3, -2, 1),
            (-7, -3, 3, 2),
            (7, 0, 0, 7),
        ] {
            let result = run(json!([
                {"op":"integer","value":a.to_string()},
                {"op":"integer","value":b.to_string()},
                {"op":"binary","kind":"int_div","lhs":0,"rhs":1},
                {"op":"binary","kind":"int_mod","lhs":0,"rhs":1}
            ]));
            assert_eq!(result["status"], "ok");
            assert_eq!(
                result["nodes"][2]["evaluation"]["value"]["value"],
                q.to_string()
            );
            assert_eq!(
                result["nodes"][3]["evaluation"]["value"]["value"],
                r.to_string()
            );
            assert_eq!(result["nodes"][2]["sort"]["kind"], "integer");
        }
    }
    #[test]
    fn wide_integer_values_and_native_declines_keep_their_distinctions() {
        let huge = "340282366920938463463374607431768211456";
        let result = run(json!([
            {"op":"integer","value":huge},{"op":"integer","value":"1"},
            {"op":"binary","kind":"int_add","lhs":0,"rhs":1},
            {"op":"integer","value":i128::MAX.to_string()},
            {"op":"binary","kind":"int_add","lhs":3,"rhs":1},
            {"op":"integer","value":"127"},
            {"op":"unary","kind":"int_pow2","arg":5}
        ]));
        assert_eq!(
            result["nodes"][2]["evaluation"]["value"]["value"],
            "340282366920938463463374607431768211457"
        );
        for index in [4, 6] {
            assert_eq!(
                result["nodes"][index]["evaluation"]["reason"],
                "native_evaluation_declined"
            );
        }
        assert_eq!(result["kernel_admitted"], false);
    }
    #[test]
    fn integer_precision_growth_is_admitted_before_native_evaluation() {
        let value = "1".repeat(400);
        let result = run(json!([
            {"op":"integer","value":value},
            {"op":"binary","kind":"int_mul","lhs":0,"rhs":0},
            {"op":"binary","kind":"int_mul","lhs":1,"rhs":1}
        ]));
        assert_eq!(result["reason"], "ir_width_limit");
        assert_eq!(
            run(json!([{"op":"integer","value":"1".repeat(1024)}]))["reason"],
            "ir_width_limit"
        );
        for text in ["", "-", "+1", "1.5", " 1"] {
            assert_eq!(
                run(json!([{"op":"integer","value":text}]))["status"],
                "error"
            );
        }
    }
    #[test]
    fn symbolic_integer_domains_are_unrestricted_and_unevaluated() {
        let mut nodes = vec![json!({"op":"integer_variable","name":"x"})];
        for index in 0..100 {
            nodes.push(json!({"op":"binary","kind":"int_mul","lhs":index,"rhs":index}));
        }
        let result = run(json!(nodes));
        assert_eq!(result["status"], "ok");
        assert_eq!(result["nodes"][100]["sort"]["kind"], "integer");
        assert_eq!(
            result["nodes"][100]["evaluation"]["reason"],
            "unassigned_symbol_dependency"
        );
        assert_eq!(
            run(json!([{"op":"integer","value":"0001"},{"op":"integer","value":"1"}]))["native_nodes"],
            1
        );
    }
}

#[cfg(test)]
mod conversion_tests {
    use super::*;
    fn run(nodes: Value) -> Value {
        serde_json::from_str(&ir_json(&json!({"op":"build","nodes":nodes}).to_string())).unwrap()
    }
    #[test]
    fn closed_integer_crossings_have_exact_modular_bits() {
        for negative in [false, true] {
            let magnitude = "340282366920938463463374607431768211457";
            let literal = if negative {
                format!("-{magnitude}")
            } else {
                magnitude.into()
            };
            for width in [1, 7, 127, 128, 129, 257] {
                let result = run(json!([
                    {"op":"integer","value":literal},
                    {"op":"int_to_bit_vector","arg":0,"width":width}
                ]));
                let expected = (0..width)
                    .rev()
                    .map(|i| {
                        let bit = if negative {
                            i != 128
                        } else {
                            i == 0 || i == 128
                        };
                        if bit { '1' } else { '0' }
                    })
                    .collect::<String>();
                assert_eq!(result["status"], "ok");
                assert_eq!(
                    result["nodes"][1]["sort"],
                    json!({"kind":"bit_vector","width":width})
                );
                assert_eq!(result["nodes"][1]["evaluation"]["status"], "ok");
                assert_eq!(result["nodes"][1]["evaluation"]["value"]["bits"], expected);
            }
        }
    }
    #[test]
    fn reverse_crossings_preserve_native_declines_and_symbolic_domains() {
        for width in [7, 128, 129, 257] {
            let bits = format!("{}101010", "0".repeat(width - 6));
            let result = run(json!([
                {"op":"bit_vector","bits":bits},
                {"op":"bit_vector_to_integer","arg":0}
            ]));
            assert_eq!(result["nodes"][1]["evaluation"]["value"]["value"], "42");
        }
        for width in [128, 129, 257] {
            let result = run(json!([
                {"op":"bit_vector","bits":format!("1{}", "0".repeat(width - 1))},
                {"op":"bit_vector_to_integer","arg":0}
            ]));
            assert_eq!(result["nodes"][1]["evaluation"]["status"], "unknown");
            assert_eq!(
                result["nodes"][1]["evaluation"]["reason"],
                "native_evaluation_declined"
            );
        }
        let symbolic = run(json!([
            {"op":"integer_variable","name":"x"},
            {"op":"int_to_bit_vector","arg":0,"width":257},
            {"op":"bit_vector_to_integer","arg":1}
        ]));
        for index in [0, 1, 2] {
            assert_eq!(
                symbolic["nodes"][index]["evaluation"]["reason"],
                "unassigned_symbol_dependency"
            );
        }
        for nodes in [
            json!([{"op":"bool","value":true},{"op":"int_to_bit_vector","arg":0,"width":8}]),
            json!([{"op":"integer","value":"1"},{"op":"bit_vector_to_integer","arg":0}]),
            json!([{"op":"int_to_bit_vector","arg":0,"width":8}]),
        ] {
            assert_eq!(run(nodes)["status"], "error");
        }
    }
    #[test]
    fn conversion_accounting_preserves_operand_precision() {
        for width in [0, MAX_WIDTH + 1] {
            let result = run(json!([
                {"op":"integer","value":"1"},
                {"op":"int_to_bit_vector","arg":0,"width":width}
            ]));
            assert_eq!(
                result["status"],
                if width == 0 { "error" } else { "unknown" }
            );
            if width != 0 {
                assert_eq!(result["reason"], "ir_width_limit");
            }
        }
        let mut nodes = vec![json!({"op":"integer","value":"9".repeat(1023)})];
        for _ in 0..7 {
            nodes.push(json!({"op":"int_to_bit_vector","arg":0,"width":1}));
        }
        assert_eq!(run(json!(nodes))["reason"], "ir_work_limit");
    }
}

#[cfg(test)]
mod bv_builder_tests {
    use super::*;
    fn run(nodes: Value) -> Value {
        serde_json::from_str(&ir_json(&json!({"op":"build","nodes":nodes}).to_string())).unwrap()
    }
    #[test]
    fn structural_builders_preserve_order_and_normalized_sharing() {
        let bits = "1010011";
        let result = run(json!([
            {"op":"bit_vector","bits":bits},
            {"op":"zero_extend","arg":0,"by":2},
            {"op":"sign_extend","arg":0,"by":2},
            {"op":"rotate_left","arg":0,"by":9},
            {"op":"rotate_right","arg":0,"by":9},
            {"op":"repeat","arg":0,"count":3},
            {"op":"coerce_bit_vector","arg":0,"width":4},
            {"op":"coerce_bit_vector","arg":0,"width":9},
            {"op":"coerce_bit_vector","arg":0,"width":7},
            {"op":"repeat","arg":0,"count":1},
            {"op":"zero_extend","arg":0,"by":0},
            {"op":"sign_extend","arg":0,"by":0},
            {"op":"rotate_left","arg":0,"by":2}
        ]));
        assert_eq!(result["status"], "ok");
        for (index, expected) in [
            (1, "001010011"),
            (2, "111010011"),
            (3, "1001110"),
            (4, "1110100"),
            (5, "101001110100111010011"),
            (6, "0011"),
            (7, "001010011"),
            (10, bits),
            (11, bits),
        ] {
            assert_eq!(
                result["nodes"][index]["evaluation"]["value"]["bits"],
                expected
            );
        }
        for index in [8, 9] {
            assert_eq!(
                result["nodes"][0]["native_index"],
                result["nodes"][index]["native_index"]
            );
        }
        assert_eq!(
            result["nodes"][3]["native_index"],
            result["nodes"][12]["native_index"]
        );
        for width in [1, 128, 129, 257] {
            let bits = format!("1{}", "0".repeat(width - 1));
            let result = run(json!([
                {"op":"bit_vector","bits":bits},
                {"op":"zero_extend","arg":0,"by":1},
                {"op":"sign_extend","arg":0,"by":1}
            ]));
            assert_eq!(
                result["nodes"][1]["evaluation"]["value"]["bits"],
                format!("0{bits}")
            );
            assert_eq!(
                result["nodes"][2]["evaluation"]["value"]["bits"],
                format!("1{bits}")
            );
        }
    }
    #[test]
    fn overflow_predicates_cover_signed_corners_and_zero() {
        for width in [1, 7, 128, 129, 257] {
            let cases = [
                ("bv_uaddo", 0, 1, true),
                ("bv_saddo", 2, 2, true),
                ("bv_usubo", 3, 1, true),
                ("bv_ssubo", 4, 2, true),
                ("bv_umulo", 0, 3, false),
                ("bv_umulo", 0, 0, width > 1),
                ("bv_smulo", 2, 2, true),
            ];
            let mut nodes = vec![
                json!({"op":"bit_vector","bits":"1".repeat(width)}),
                json!({"op":"bit_vector","bits":format!("{}1","0".repeat(width-1))}),
                json!({"op":"bit_vector","bits":format!("1{}","0".repeat(width-1))}),
                json!({"op":"bit_vector","bits":"0".repeat(width)}),
                json!({"op":"bit_vector","bits":format!("0{}","1".repeat(width-1))}),
            ];
            for (kind, lhs, rhs, _) in cases {
                nodes.push(json!({"op":"binary","kind":kind,"lhs":lhs,"rhs":rhs}));
            }
            nodes.push(json!({"op":"unary","kind":"bv_nego","arg":2}));
            let result = run(json!(nodes));
            assert_eq!(result["status"], "ok");
            for (index, (_, _, _, expected)) in cases.into_iter().enumerate() {
                assert_eq!(
                    result["nodes"][index + 5]["evaluation"]["value"]["value"],
                    expected
                );
            }
            assert_eq!(result["nodes"][12]["evaluation"]["value"]["value"], true);
        }
    }
    #[test]
    fn declared_expansions_cover_native_allocation_and_depth() {
        for width in [1, 7, 128, 129, 257] {
            let mut requests = vec![
                json!({"op":"bit_vector_variable","name":"left","width":width}),
                json!({"op":"bit_vector_variable","name":"right","width":width}),
                json!({"op":"zero_extend","arg":0,"by":3}),
                json!({"op":"sign_extend","arg":0,"by":3}),
                json!({"op":"rotate_left","arg":0,"by":u32::MAX}),
                json!({"op":"rotate_right","arg":0,"by":u32::MAX}),
                json!({"op":"repeat","arg":0,"count":4}),
                json!({"op":"coerce_bit_vector","arg":0,"width":width+3}),
                json!({"op":"unary","kind":"bv_nego","arg":0}),
            ];
            for kind in [
                "bv_uaddo", "bv_saddo", "bv_usubo", "bv_ssubo", "bv_umulo", "bv_smulo",
            ] {
                requests.push(json!({"op":"binary","kind":kind,"lhs":0,"rhs":1}));
            }
            let nodes: Vec<Node> = serde_json::from_value(json!(requests)).unwrap();
            let shapes = admit(&nodes).unwrap();
            let mut arena = TermArena::new();
            let mut terms = Vec::new();
            for (node, shape) in nodes.into_iter().zip(shapes) {
                let before = arena.len();
                let term = node.native(&mut arena, &terms).unwrap();
                assert!(arena.len() - before <= shape.allocations as usize);
                assert!(
                    axeyum_ir::TermStats::compute(&arena, &[term]).max_depth
                        <= u64::from(shape.depth)
                );
                terms.push(term);
            }
        }
    }
    #[test]
    fn narrow_results_do_not_inherit_operand_precision() {
        let narrowed = run(json!([
            {"op":"bit_vector","bits":"0".repeat(4096)},
            {"op":"coerce_bit_vector","arg":0,"width":1},
            {"op":"repeat","arg":1,"count":100}
        ]));
        assert_eq!(narrowed["status"], "ok");
        assert_eq!(
            narrowed["nodes"][2]["evaluation"]["value"]["bits"],
            "0".repeat(100)
        );
        let compared = run(json!([
            {"op":"bit_vector","bits":"0".repeat(4096)},
            {"op":"bit_vector","bits":"1"},
            {"op":"binary","kind":"eq","lhs":0,"rhs":0},
            {"op":"ite","condition":2,"then_node":1,"else_node":1},
            {"op":"repeat","arg":3,"count":100}
        ]));
        assert_eq!(compared["status"], "ok");
        assert_eq!(
            compared["nodes"][4]["evaluation"]["value"]["bits"],
            "1".repeat(100)
        );
    }
    #[test]
    fn derived_native_node_budget_precedes_interning() {
        let mut nodes = vec![
            json!({"op":"bit_vector_variable","name":"left","width":1}),
            json!({"op":"bit_vector_variable","name":"right","width":1}),
        ];
        for _ in 0..1840 {
            nodes.push(json!({"op":"binary","kind":"bv_ssubo","lhs":0,"rhs":1}));
        }
        assert_eq!(run(json!(nodes))["reason"], "ir_native_node_limit");
    }
    #[test]
    fn repetition_depth_and_internal_widths_are_admitted() {
        for (node, reason) in [
            (json!({"op":"repeat","arg":0,"count":129}), "ir_depth_limit"),
            (
                json!({"op":"repeat","arg":0,"count":u32::MAX}),
                "ir_width_limit",
            ),
            (
                json!({"op":"zero_extend","arg":0,"by":u32::MAX}),
                "ir_width_limit",
            ),
            (
                json!({"op":"sign_extend","arg":0,"by":u32::MAX}),
                "ir_width_limit",
            ),
        ] {
            assert_eq!(
                run(json!([{"op":"bit_vector","bits":"1"},node]))["reason"],
                reason
            );
        }
        for (kind, width) in [("bv_uaddo", 4096), ("bv_smulo", 2049)] {
            let result = run(json!([
                {"op":"bit_vector_variable","name":"x","width":width},
                {"op":"binary","kind":kind,"lhs":0,"rhs":0}
            ]));
            assert_eq!(result["reason"], "ir_width_limit");
        }
        assert_eq!(
            run(json!([{"op":"bit_vector","bits":"1"},{"op":"repeat","arg":0,"count":128}]))["status"],
            "ok"
        );
        for node in [
            json!({"op":"repeat","arg":0,"count":0}),
            json!({"op":"coerce_bit_vector","arg":0,"width":0}),
        ] {
            assert_eq!(
                run(json!([{"op":"bit_vector","bits":"1"},node]))["status"],
                "error"
            );
        }
        assert_eq!(
            run(json!([{"op":"bool","value":true},{"op":"zero_extend","arg":0,"by":1}]))["status"],
            "error"
        );
    }
}

#[cfg(test)]
mod real_tests {
    use super::*;
    fn run(nodes: Value) -> Value {
        serde_json::from_str(&ir_json(&json!({"op":"build","nodes":nodes}).to_string())).unwrap()
    }
    fn real(numerator: &str, denominator: &str) -> Value {
        json!({"op":"real","numerator":numerator,"denominator":denominator})
    }
    #[test]
    fn rational_literals_normalize_and_arithmetic_is_native() {
        let result = run(json!([
            real("3","-6"),real("7","3"),
            {"op":"binary","kind":"real_add","lhs":0,"rhs":1},
            {"op":"binary","kind":"real_sub","lhs":0,"rhs":1},
            {"op":"binary","kind":"real_mul","lhs":0,"rhs":1},
            {"op":"binary","kind":"real_div","lhs":0,"rhs":1},
            {"op":"binary","kind":"real_lt","lhs":0,"rhs":1}
        ]));
        assert_eq!(result["status"], "ok");
        for (index, numerator, denominator) in [
            (0, "-1", "2"),
            (2, "11", "6"),
            (3, "-17", "6"),
            (4, "-7", "6"),
            (5, "-3", "14"),
        ] {
            assert_eq!(result["nodes"][index]["sort"]["kind"], "real");
            assert_eq!(
                result["nodes"][index]["evaluation"]["value"],
                json!({"kind":"real","numerator":numerator,"denominator":denominator})
            );
        }
        assert_eq!(result["nodes"][6]["evaluation"]["value"]["value"], true);
        assert_eq!(
            run(json!([real("2", "4"), real("1", "2")]))["native_nodes"],
            1
        );
    }
    #[test]
    fn promoted_rational_observations_and_integer_crossings_are_exact() {
        let large = (BigInt::from(1_u8) << 223_u32) + 17_u8;
        for numerator in [large.clone(), -large.clone()] {
            let mut expected = &numerator / BigInt::from(3);
            if numerator < BigInt::from(0) && &numerator % BigInt::from(3) != BigInt::from(0) {
                expected -= 1;
            }
            let result = run(json!([
                real(&numerator.to_string(),"3"),
                {"op":"unary","kind":"real_to_int","arg":0},
                {"op":"unary","kind":"real_is_int","arg":0}
            ]));
            assert_eq!(
                result["nodes"][1]["evaluation"]["value"]["value"],
                expected.to_string()
            );
            assert_eq!(result["nodes"][2]["evaluation"]["value"]["value"], false);
        }
        let result = run(json!([
            {"op":"integer","value":"-7"},
            {"op":"unary","kind":"int_to_real","arg":0},
            {"op":"integer","value":large.to_string()},
            {"op":"unary","kind":"int_to_real","arg":2}
        ]));
        assert_eq!(
            result["nodes"][1]["evaluation"]["value"],
            json!({"kind":"real","numerator":"-7","denominator":"1"})
        );
        assert_eq!(
            result["nodes"][3]["evaluation"]["reason"],
            "native_evaluation_declined"
        );
    }
    #[test]
    fn checked_real_declines_and_division_completion_remain_visible() {
        let result = run(json!([
            real(&i128::MIN.to_string(),"1"),real(&i128::MAX.to_string(),"1"),real("1","1"),real("0","1"),
            {"op":"unary","kind":"real_neg","arg":0},
            {"op":"binary","kind":"real_add","lhs":1,"rhs":2},
            {"op":"binary","kind":"real_div","lhs":0,"rhs":3}
        ]));
        for index in [4, 5] {
            assert_eq!(
                result["nodes"][index]["evaluation"]["reason"],
                "native_evaluation_declined"
            );
        }
        assert_eq!(
            result["nodes"][6]["evaluation"]["value"],
            json!({"kind":"real","numerator":"0","denominator":"1"})
        );
        let positive_boundary = (BigInt::from(1_u8) << 127_u32).to_string();
        let result =
            run(json!([real(&positive_boundary,"1"),{"op":"unary","kind":"real_neg","arg":0}]));
        assert_eq!(
            result["nodes"][1]["evaluation"]["value"]["numerator"],
            i128::MIN.to_string()
        );
    }
    #[test]
    fn symbolic_real_domains_and_sort_errors_are_preserved() {
        let mut nodes = vec![json!({"op":"real_variable","name":"x"})];
        for index in 0..100 {
            nodes.push(json!({"op":"binary","kind":"real_add","lhs":index,"rhs":index}));
        }
        let result = run(json!(nodes));
        assert_eq!(result["status"], "ok");
        assert_eq!(
            result["nodes"][100]["evaluation"]["reason"],
            "unassigned_symbol_dependency"
        );
        for nodes in [
            json!([real("1", "0")]),
            json!([real("+1", "1")]),
            json!([real("1", " 2")]),
            json!([{"op":"real_variable","name":"x"},{"op":"integer_variable","name":"x"}]),
            json!([{"op":"bool","value":true},{"op":"unary","kind":"real_neg","arg":0}]),
        ] {
            assert_eq!(run(nodes)["status"], "error");
        }
    }
    #[test]
    fn rational_component_precision_is_reserved_before_normalization() {
        assert_eq!(
            run(json!([real(&"9".repeat(900), &"9".repeat(900))]))["reason"],
            "ir_width_limit"
        );
        let mut nodes = vec![real("1", "3")];
        for index in 0..100 {
            nodes.push(json!({"op":"binary","kind":"real_mul","lhs":index,"rhs":0}));
        }
        // Native checked range eventually declines; the stored bounds of
        // successful intermediate fractions remain bounded, not exponential.
        let result = run(json!(nodes));
        assert_eq!(result["status"], "ok");
        assert_eq!(
            result["nodes"][100]["evaluation"]["reason"],
            "native_evaluation_declined"
        );
    }
    #[test]
    fn rational_pool_decline_is_unknown_without_exhausting_the_shared_pool() {
        let large = ((BigInt::from(1_u8) << 223_u32) + 17_u8).to_string();
        let failure = real_literal_with(&large, "1", |_| None).unwrap_err();
        assert_eq!(failure.json()["reason"], "rational_literal_pool_capacity");
        let failure = real_literal_with("1", "0", |_| {
            panic!("zero denominator must be rejected before normalization")
        })
        .unwrap_err();
        assert_eq!(failure.json()["status"], "error");
    }
}

#[cfg(test)]
mod function_build_tests {
    use super::*;
    #[test]
    fn typed_fp_and_rounding_conversions_preserve_native_classes() {
        let result = call(json!({"op":"build","nodes":[
            {"op":"bit_vector","bits":"01101"},
            {"op":"float_from_bits","arg":0,"exp":2,"sig":3},
            {"op":"bit_vector","bits":"11111"},
            {"op":"float_from_bits","arg":2,"exp":2,"sig":3},
            {"op":"binary","kind":"eq","lhs":1,"rhs":3},
            {"op":"bit_vector","bits":"111"},
            {"op":"rounding_mode_from_bits","arg":5}
        ]}));
        assert_eq!(result["status"], "ok", "{result}");
        assert_eq!(
            result["nodes"][1]["sort"],
            json!({"kind":"float","exp":2,"sig":3})
        );
        assert_eq!(
            result["nodes"][4]["evaluation"]["value"],
            json!({"kind":"bool","value":true})
        );
        assert_eq!(result["nodes"][6]["sort"], json!({"kind":"rounding_mode"}));
        assert_eq!(
            result["nodes"][6]["evaluation"]["value"],
            json!({"kind":"bit_vector","bits":"100"})
        );
    }
    #[test]
    fn fp_conversion_rejects_format_and_operand_errors_before_evaluation() {
        for node in [
            json!({"op":"float_from_bits","arg":0,"exp":1,"sig":4}),
            json!({"op":"float_from_bits","arg":0,"exp":2,"sig":4}),
            json!({"op":"rounding_mode_from_bits","arg":0}),
        ] {
            let result =
                call(json!({"op":"build","nodes":[{"op":"bit_vector","bits":"01101"},node]}));
            assert_eq!(result["status"], "error", "{result}");
        }
    }
    fn call(value: Value) -> Value {
        serde_json::from_str(&ir_json(&value.to_string())).unwrap()
    }
    fn request() -> Value {
        let declaration =
            json!({"name":"f","params":[{"kind":"integer"}],"result":{"kind":"bool"}});
        json!({"op":"build","functions":[declaration,declaration],"nodes":[
            {"op":"integer","value":"7"},{"op":"apply","function":0,"arguments":[0]},
            {"op":"apply","function":1,"arguments":[0]}]})
    }
    #[test]
    fn direct_build_inspects_typed_applications_and_native_aliases() {
        let result = call(request());
        assert_eq!(result["status"], "ok", "{result}");
        assert_eq!(result["native_functions"], 1);
        assert_eq!(result["function_declarations"], json!([0, 0]));
        assert_eq!(result["nodes"][1]["sort"], json!({"kind":"bool"}));
        assert_eq!(
            result["nodes"][1]["native_index"],
            result["nodes"][2]["native_index"]
        );
        assert_eq!(result["nodes"][1]["evaluation"]["status"], "unknown");
        let nullary = call(
            json!({"op":"build","functions":[{"name":"c","params":[],"result":{"kind":"bool"}}],"nodes":[{"op":"apply","function":0,"arguments":[]}]}),
        );
        assert_eq!(nullary["nodes"][0]["evaluation"]["status"], "unknown");
    }
    #[test]
    fn direct_build_checks_application_references_and_signatures() {
        let mut value = request();
        value["nodes"][1]["function"] = json!(2);
        assert_eq!(call(value)["status"], "error");
        let mut value = request();
        value["nodes"][1]["arguments"] = json!([]);
        assert_eq!(call(value)["status"], "error");
        let mut value = request();
        value["functions"][1]["result"] = json!({"kind":"integer"});
        assert_eq!(call(value)["status"], "error");
    }
}
