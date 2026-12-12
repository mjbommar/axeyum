//! Native IEEE classification, sign and comparison builders.
use super::*;
#[derive(Clone, Copy, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum Unary {
    IsNan,
    IsInfinite,
    IsZero,
    IsSubnormal,
    IsNormal,
    IsNegative,
    IsPositive,
    Abs,
    Neg,
}
impl Unary {
    pub(super) const NAMES: &[&str] = &[
        "is_nan",
        "is_infinite",
        "is_zero",
        "is_subnormal",
        "is_normal",
        "is_negative",
        "is_positive",
        "abs",
        "neg",
    ];
    pub(super) fn native(
        self,
        arena: &mut TermArena,
        exp: u32,
        sig: u32,
        arg: TermId,
    ) -> Result<TermId, IrError> {
        let fmt = axeyum_fp::FloatFormat {
            exp_bits: exp,
            sig_bits: sig,
        };
        let result = match self {
            Self::IsNan => axeyum_fp::is_nan(arena, fmt, arg)?,
            Self::IsInfinite => axeyum_fp::is_infinite(arena, fmt, arg)?,
            Self::IsZero => axeyum_fp::is_zero(arena, fmt, arg)?,
            Self::IsSubnormal => axeyum_fp::is_subnormal(arena, fmt, arg)?,
            Self::IsNormal => axeyum_fp::is_normal(arena, fmt, arg)?,
            Self::IsNegative => axeyum_fp::is_negative(arena, fmt, arg)?,
            Self::IsPositive => axeyum_fp::is_positive(arena, fmt, arg)?,
            Self::Abs => axeyum_fp::abs(arena, fmt, arg)?,
            Self::Neg => axeyum_fp::neg(arena, fmt, arg)?,
        };
        if matches!(self, Self::Abs | Self::Neg) {
            arena.fp_from_bits(result, exp, sig)
        } else {
            Ok(result)
        }
    }
}
#[derive(Clone, Copy, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum Binary {
    Eq,
    Lt,
    Leq,
    Gt,
    Geq,
}
impl Binary {
    pub(super) const NAMES: &[&str] = &["eq", "lt", "leq", "gt", "geq"];
    pub(super) fn native(
        self,
        arena: &mut TermArena,
        exp: u32,
        sig: u32,
        lhs: TermId,
        rhs: TermId,
    ) -> Result<TermId, IrError> {
        let fmt = axeyum_fp::FloatFormat {
            exp_bits: exp,
            sig_bits: sig,
        };
        let raw = |arena: &mut TermArena, term| {
            let found = arena.sort_of(term);
            let matches = match found {
                Sort::BitVec(width) => width == exp + sig,
                Sort::Float { exp: e, sig: s } => e == exp && s == sig,
                _ => false,
            };
            if !matches {
                return Err(IrError::SortMismatch {
                    expected: "BitVec or Float matching the float format width",
                    found,
                });
            }
            arena.extract(exp + sig - 1, 0, term)
        };
        let lhs = raw(arena, lhs)?;
        let rhs = raw(arena, rhs)?;
        let result = match self {
            Self::Eq => axeyum_fp::eq(arena, fmt, lhs, rhs)?,
            Self::Lt => axeyum_fp::lt(arena, fmt, lhs, rhs)?,
            Self::Leq => axeyum_fp::leq(arena, fmt, lhs, rhs)?,
            Self::Gt => axeyum_fp::gt(arena, fmt, lhs, rhs)?,
            Self::Geq => axeyum_fp::geq(arena, fmt, lhs, rhs)?,
        };
        Ok(result)
    }
}
pub(super) fn width(exp: u32, sig: u32) -> Result<u32, Failure> {
    if exp <= 1 || sig <= 1 {
        return Err(input("invalid floating-point format"));
    }
    let width = exp
        .checked_add(sig)
        .ok_or(Failure::Resource("native_fp_format_limit"))?;
    if width > 128 {
        return Err(Failure::Resource("native_fp_format_limit"));
    }
    Ok(width)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn build(nodes: Value) -> Value {
        serde_json::from_str(&ir_json(&json!({"op":"build","nodes":nodes}).to_string())).unwrap()
    }
    #[test]
    fn typed_operands_preserve_ieee_and_theory_equality_distinctions() {
        let result = build(json!([
            {"op":"bit_vector","bits":"00000"},
            {"op":"float_from_bits","arg":0,"exp":2,"sig":3},
            {"op":"bit_vector","bits":"10000"},
            {"op":"float_from_bits","arg":2,"exp":2,"sig":3},
            {"op":"binary","kind":"eq","lhs":1,"rhs":3},
            {"op":"fp_binary","kind":"eq","exp":2,"sig":3,"lhs":1,"rhs":2},
            {"op":"fp_unary","kind":"neg","exp":2,"sig":3,"arg":1},
            {"op":"fp_unary","kind":"is_negative","exp":2,"sig":3,"arg":6}
        ]));
        assert_eq!(result["status"], "ok", "{result}");
        assert_eq!(result["nodes"][4]["evaluation"]["value"]["value"], false);
        assert_eq!(result["nodes"][5]["evaluation"]["value"]["value"], true);
        assert_eq!(
            result["nodes"][6]["sort"],
            json!({"kind":"float","exp":2,"sig":3})
        );
        assert_eq!(result["nodes"][7]["evaluation"]["value"]["value"], true);
        let replay: Value=serde_json::from_str(&query_json(&json!({"op":"replay","source":{
            "nodes":[{"op":"float_variable","name":"x","exp":2,"sig":3},
                {"op":"fp_unary","kind":"is_zero","exp":2,"sig":3,"arg":0}],
            "assertions":[{"node":1}]},"bindings":[{"node":0,"value":{"kind":"bit_vector","bits":"10000"}}]}).to_string())).unwrap();
        assert_eq!(replay["status"], "verified", "{replay}");
    }
    #[test]
    fn builder_format_and_operand_limits_are_explicit() {
        for (exp, sig, status) in [
            (1, 4, "error"),
            (2, 130, "unknown"),
            (u32::MAX, 2, "unknown"),
            (2, 4, "error"),
        ] {
            let result = build(json!([{"op":"bit_vector","bits":"00000"},
                {"op":"fp_unary","kind":"is_nan","exp":exp,"sig":sig,"arg":0}]));
            assert_eq!(result["status"], status, "{result}");
        }
    }
    #[test]
    fn tiny_format_classification_and_ieee_equality_match_independent_bits() {
        for bits in 0_u32..32 {
            let exponent = (bits >> 2) & 3;
            let fraction = bits & 3;
            let nan = exponent == 3 && fraction != 0;
            let expected = [
                nan,
                exponent == 3 && fraction == 0,
                exponent == 0 && fraction == 0,
                exponent == 0 && fraction != 0,
                exponent != 0 && exponent != 3,
                bits & 16 != 0 && !nan,
                bits & 16 == 0 && !nan,
            ];
            for (kind, value) in Unary::NAMES.iter().take(7).zip(expected) {
                let result = build(json!([{"op":"bit_vector","bits":format!("{bits:05b}")},
                    {"op":"fp_unary","kind":kind,"exp":2,"sig":3,"arg":0}]));
                assert_eq!(result["status"], "ok", "{result}");
                assert_eq!(
                    result["nodes"][1]["evaluation"]["value"]["value"], value,
                    "{kind} {bits}"
                );
                assert!(result["native_nodes"].as_u64().unwrap() <= 129);
            }
        }
        for (a, b, expected) in [(0, 16, true), (13, 13, false), (4, 4, true), (4, 20, false)] {
            let result = build(json!([{"op":"bit_vector","bits":format!("{a:05b}")},
                {"op":"bit_vector","bits":format!("{b:05b}")},
                {"op":"fp_binary","kind":"eq","exp":2,"sig":3,"lhs":0,"rhs":1}]));
            assert_eq!(result["status"], "ok", "{result}");
            assert_eq!(result["nodes"][2]["evaluation"]["value"]["value"], expected);
        }
    }
}
