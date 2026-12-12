//! Admitted native arithmetic circuit construction; no host float conversion.
use super::*;
use axeyum_ir::{Op, TermNode};
#[derive(Clone, Copy, Debug, Default, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum Rounding {
    #[default]
    NearestEven,
    NearestAway,
    TowardZero,
    TowardPositive,
    TowardNegative,
}
impl Rounding {
    pub(super) const NAMES: &[&str] = &[
        "nearest_even",
        "nearest_away",
        "toward_zero",
        "toward_positive",
        "toward_negative",
    ];
    fn native(self) -> axeyum_fp::RoundingMode {
        match self {
            Self::NearestEven => axeyum_fp::RoundingMode::NearestEven,
            Self::NearestAway => axeyum_fp::RoundingMode::NearestAway,
            Self::TowardZero => axeyum_fp::RoundingMode::TowardZero,
            Self::TowardPositive => axeyum_fp::RoundingMode::TowardPositive,
            Self::TowardNegative => axeyum_fp::RoundingMode::TowardNegative,
        }
    }
}
#[derive(Clone, Copy, Debug, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum Kind {
    Add,
    Sub,
    Mul,
    Div,
    Sqrt,
    Fma,
    RoundToIntegral,
}
pub(super) struct Expansion {
    pub(super) peak: u32,
    pub(super) allocations: u32,
    pub(super) depth: u32,
    pub(super) output: u32,
}
impl Kind {
    pub(super) const NAMES: &[&str] = &[
        "add",
        "sub",
        "mul",
        "div",
        "sqrt",
        "fma",
        "round_to_integral",
    ];
    pub(super) fn arity(self) -> usize {
        match self {
            Self::Sqrt | Self::RoundToIntegral => 1,
            Self::Fma => 3,
            _ => 2,
        }
    }
    pub(super) fn expansion(self, exp: u32, sig: u32) -> Result<Expansion, Failure> {
        let output = fp::width(exp, sig)?;
        if exp >= 63 {
            return Err(Failure::Resource("native_fp_arithmetic_exponent_limit"));
        }
        let working = match self {
            Self::Add | Self::Sub | Self::Div => (2 * sig + 5).max(exp + 4),
            Self::Mul => (2 * sig + 3).max(exp + 4),
            Self::Fma => (3 * sig + 5).max(exp + 4),
            Self::RoundToIntegral => (sig + 4).max(exp + 4),
            Self::Sqrt => {
                let w = ((sig + 1) + 2 * ((sig + 1).div_ceil(2) + 3)).max(exp + 4);
                w + w % 2
            }
        };
        // Native helpers outside loops have a fixed call bound. CLZ and the
        // restoring square-root loop add linear expansions in working width.
        // These deliberately conservative reservations require structural tests
        // against the producer's actual nodes/depth when the producer changes.
        Ok(Expansion {
            peak: working.max(output),
            allocations: 1024 + 64 * working,
            depth: 128
                + if matches!(self, Self::Sqrt) {
                    12 * working
                } else {
                    8 * working
                },
            output,
        })
    }
    pub(super) fn native(
        self,
        arena: &mut TermArena,
        exp: u32,
        sig: u32,
        rounding: Rounding,
        arguments: &[TermId],
    ) -> Result<TermId, Failure> {
        if arguments.len() != self.arity() {
            return Err(input("FP arithmetic arity mismatch"));
        }
        self.expansion(exp, sig)?;
        let mut bits = Vec::with_capacity(arguments.len());
        for term in arguments {
            bits.push(raw(arena, *term, exp, sig)?);
        }
        let fmt = axeyum_fp::FloatFormat {
            exp_bits: exp,
            sig_bits: sig,
        };
        let mode = rounding.native();
        let result = match self {
            Self::Add => axeyum_fp::add(arena, fmt, bits[0], bits[1], mode),
            Self::Sub => axeyum_fp::sub(arena, fmt, bits[0], bits[1], mode),
            Self::Mul => axeyum_fp::mul(arena, fmt, bits[0], bits[1], mode),
            Self::Div => axeyum_fp::div(arena, fmt, bits[0], bits[1], mode),
            Self::Sqrt => axeyum_fp::sqrt(arena, fmt, bits[0], mode),
            Self::Fma => axeyum_fp::fma(arena, fmt, bits[0], bits[1], bits[2], mode),
            Self::RoundToIntegral => axeyum_fp::round_to_integral_sym(arena, fmt, mode, bits[0]),
        }
        .map_err(|error| match error {
            IrError::Unsupported(_) | IrError::InvalidWidth(_) => {
                Failure::Resource("native_fp_arithmetic_declined")
            }
            _ => Failure::from(error),
        })?;
        Ok(arena.fp_from_bits(result, exp, sig)?)
    }
}
fn raw(arena: &mut TermArena, term: TermId, exp: u32, sig: u32) -> Result<TermId, Failure> {
    let sort = arena.sort_of(term);
    match sort {
        Sort::BitVec(width) if width == exp + sig => return Ok(term),
        Sort::Float { exp: e, sig: s } if e == exp && s == sig => {}
        _ => return Err(input("FP arithmetic operand differs from requested format")),
    }
    // Keep native constant-fold routes available for typed literal conversions,
    // using native owning-sort canonicalization before exposing the raw bits.
    if let TermNode::App {
        op: Op::FpFromBits { .. },
        args,
    } = arena.node(term)
        && let TermNode::BvConst { value, .. } = arena.node(args[0])
    {
        let NativeValue::Bv { value, .. } = NativeValue::from_scalar_code(sort, *value) else {
            return Err(input("FP scalar-code invariant"));
        };
        return Ok(arena.bv_const(exp + sig, value)?);
    }
    Ok(arena.extract(exp + sig - 1, 0, term)?)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn allowance() -> Value {
        ConstructionLimits::capabilities()["ceilings"].clone()
    }
    fn build(nodes: Value) -> Value {
        serde_json::from_str(&ir_json(
            &json!({"op":"build","nodes":nodes,"limits":allowance()}).to_string(),
        ))
        .unwrap()
    }
    #[test]
    fn arithmetic_arity_formats_and_native_declines_are_explicit() {
        let bad_arity =
            build(json!([{"op":"fp_arithmetic","kind":"add","exp":8,"sig":24,"arguments":[]}]));
        assert_eq!(bad_arity["status"], "error");
        let unsupported = build(json!([{"op":"bit_vector_variable","name":"x","width":15},
            {"op":"fp_arithmetic","kind":"add","exp":12,"sig":3,"arguments":[0,0]}]));
        assert_eq!(unsupported["status"], "unknown", "{unsupported}");
        assert_eq!(unsupported["reason"], "native_fp_arithmetic_declined");
        let exponent = build(json!([{"op":"bit_vector","bits":"0".repeat(65)},
            {"op":"fp_arithmetic","kind":"round_to_integral","exp":63,"sig":2,"arguments":[0]}]));
        assert_eq!(exponent["status"], "unknown", "{exponent}");
        assert_eq!(exponent["reason"], "native_fp_arithmetic_exponent_limit");
    }
    #[test]
    fn symbolic_reservations_cover_small_and_standard_format_cases() {
        let mut formats = Vec::new();
        for exp in 2..=10 {
            for sig in 2..=11 {
                formats.push((exp, sig));
            }
        }
        formats.extend([(8, 24), (11, 53), (15, 64), (15, 113), (62, 2), (2, 126)]);
        for (exp, sig) in formats {
            for rounding in [
                Rounding::NearestEven,
                Rounding::NearestAway,
                Rounding::TowardZero,
                Rounding::TowardPositive,
                Rounding::TowardNegative,
            ] {
                for kind in [
                    Kind::Add,
                    Kind::Sub,
                    Kind::Mul,
                    Kind::Div,
                    Kind::Sqrt,
                    Kind::Fma,
                    Kind::RoundToIntegral,
                ] {
                    let bounds = kind.expansion(exp, sig).unwrap();
                    let mut arena = TermArena::new();
                    let args = (0..kind.arity())
                        .map(|index| arena.bv_var(&format!("x{index}"), exp + sig).unwrap())
                        .collect::<Vec<_>>();
                    let before = arena.len();
                    let result = kind.native(&mut arena, exp, sig, rounding, &args);
                    assert!(
                        arena.len() - before <= bounds.allocations as usize,
                        "{kind:?} ({exp},{sig}) {rounding:?} node reservation"
                    );
                    match result {
                        Ok(term) => {
                            assert_eq!(arena.sort_of(term), Sort::Float { exp, sig });
                            assert!(
                                axeyum_ir::TermStats::compute(&arena, &[term]).max_depth
                                    <= u64::from(bounds.depth) + 1
                            );
                            for index in before..arena.len() {
                                let sort = arena.sort_of(arena.term_by_index(index).unwrap());
                                let width = match sort {
                                    Sort::Bool => 1,
                                    Sort::BitVec(w) => w,
                                    Sort::Float { exp, sig } => exp + sig,
                                    _ => panic!("unexpected arithmetic sort"),
                                };
                                assert!(width <= bounds.peak);
                            }
                        }
                        Err(Failure::Resource("native_fp_arithmetic_declined")) => {}
                        Err(_) => panic!("unexpected native arithmetic failure"),
                    }
                }
            }
        }
    }
    #[test]
    fn arithmetic_values_and_original_replay_follow_native_circuits() {
        for (kind, inputs, expected) in [
            ("add", vec![0x3f800000_u32, 0x3f800000], 0x40000000_u32),
            ("sub", vec![0x40000000, 0x3f800000], 0x3f800000),
            ("mul", vec![0x40000000, 0x40000000], 0x40800000),
            ("div", vec![0x40000000, 0x40000000], 0x3f800000),
            ("sqrt", vec![0x40800000], 0x40000000),
            ("fma", vec![0x40000000, 0x40000000, 0x3f800000], 0x40a00000),
            ("round_to_integral", vec![0x3fc00000], 0x40000000),
        ] {
            let mut nodes = inputs
                .iter()
                .map(|value| json!({"op":"bit_vector","bits":format!("{value:032b}")}))
                .collect::<Vec<_>>();
            nodes.push(json!({"op":"fp_arithmetic","kind":kind,"exp":8,"sig":24,"arguments":(0..inputs.len()).collect::<Vec<_>>()}));
            let result = build(json!(nodes));
            assert_eq!(result["status"], "ok", "{kind}: {result}");
            assert_eq!(
                result["nodes"][inputs.len()]["evaluation"]["value"]["bits"],
                format!("{expected:032b}"),
                "{kind}"
            );
        }
        let source = json!({"construction_limits":allowance(),"nodes":[
            {"op":"float_variable","name":"x","exp":8,"sig":24},
            {"op":"bit_vector","bits":format!("{:032b}",0x3f800000_u32)},
            {"op":"fp_arithmetic","kind":"add","exp":8,"sig":24,"arguments":[0,1]},
            {"op":"bit_vector","bits":format!("{:032b}",0x40000000_u32)},
            {"op":"float_from_bits","arg":3,"exp":8,"sig":24},
            {"op":"binary","kind":"eq","lhs":2,"rhs":4}],"assertions":[{"node":5}]});
        let replay:Value=serde_json::from_str(&query_json(&json!({"op":"replay","source":source,
            "bindings":[{"node":0,"value":{"kind":"bit_vector","bits":format!("{:032b}",0x3f800000_u32)}}]}).to_string())).unwrap();
        assert_eq!(replay["status"], "verified", "{replay}");
    }
    #[test]
    fn typed_constants_preserve_native_exact_division_fallback() {
        let one = 2047_u32 << 2;
        let result = build(json!([
            {"op":"bit_vector","bits":format!("{one:015b}")},
            {"op":"float_from_bits","arg":0,"exp":12,"sig":3},
            {"op":"fp_arithmetic","kind":"div","exp":12,"sig":3,"arguments":[1,1]}]));
        assert_eq!(result["status"], "ok", "{result}");
        assert_eq!(
            result["nodes"][2]["evaluation"]["value"]["bits"],
            format!("{one:015b}")
        );
    }
}
