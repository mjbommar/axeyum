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
#[derive(Clone, Copy, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum Select {
    Min,
    Max,
}
impl Select {
    pub(super) fn completion_names(self, exp: u32, sig: u32) -> [String; 2] {
        let flavor = match self {
            Self::Min => "min",
            Self::Max => "max",
        };
        [
            format!("!fp.{flavor}.zero.{exp}.{sig}.pos_neg"),
            format!("!fp.{flavor}.zero.{exp}.{sig}.neg_pos"),
        ]
    }
    pub(super) fn native(
        self,
        arena: &mut TermArena,
        lhs: TermId,
        rhs: TermId,
        exp: u32,
        sig: u32,
    ) -> Result<TermId, Failure> {
        select_expansion(exp, sig)?;
        let lhs = raw(arena, lhs, exp, sig)?;
        let rhs = raw(arena, rhs, exp, sig)?;
        let mut choices = Vec::with_capacity(2);
        for name in self.completion_names(exp, sig) {
            let function = arena
                .find_internal_function(&name)
                .ok_or_else(|| input("missing FP min/max completion declaration"))?;
            choices.push(arena.apply(function, &[])?);
        }
        let fmt = axeyum_fp::FloatFormat {
            exp_bits: exp,
            sig_bits: sig,
        };
        let bits = match self {
            Self::Min => {
                axeyum_fp::min_with_zero_signs(arena, fmt, lhs, rhs, choices[0], choices[1])?
            }
            Self::Max => {
                axeyum_fp::max_with_zero_signs(arena, fmt, lhs, rhs, choices[0], choices[1])?
            }
        };
        Ok(arena.fp_from_bits(bits, exp, sig)?)
    }
}
pub(super) fn select_expansion(exp: u32, sig: u32) -> Result<Expansion, Failure> {
    let output = fp::width(exp, sig)?;
    if !(axeyum_fp::FloatFormat {
        exp_bits: exp,
        sig_bits: sig,
    })
    .is_ieee()
    {
        return Err(Failure::Resource("native_fp_select_format_declined"));
    }
    Ok(Expansion {
        peak: output,
        output,
        allocations: 256,
        depth: 64,
    })
}

pub(super) fn remainder_expansion(exp: u32, sig: u32) -> Result<Expansion, Failure> {
    let output = fp::width(exp, sig)?;
    let peak = match (exp, sig) {
        (5, 11) => sig + (1_u32 << exp) - 3 + 2,
        (8, 24) | (11, 53) => 2 * sig + 4,
        _ => return Err(Failure::Resource("native_fp_remainder_format_declined")),
    };
    Ok(Expansion {
        peak,
        output,
        allocations: 1028 + 64 * peak,
        depth: 132 + 8 * peak,
    })
}
pub(super) fn remainder(
    arena: &mut TermArena,
    lhs: TermId,
    rhs: TermId,
    exp: u32,
    sig: u32,
) -> Result<TermId, Failure> {
    remainder_expansion(exp, sig)?;
    let lhs = raw(arena, lhs, exp, sig)?;
    let rhs = raw(arena, rhs, exp, sig)?;
    let fmt = axeyum_fp::FloatFormat {
        exp_bits: exp,
        sig_bits: sig,
    };
    let bits = match axeyum_fp::rem(arena, fmt, lhs, rhs)? {
        Some(bits) => bits,
        None => axeyum_fp::rem_sym(arena, fmt, lhs, rhs)?,
    };
    Ok(arena.fp_from_bits(bits, exp, sig)?)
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

pub(super) fn real_expansion(exp: u32, sig: u32) -> Result<Expansion, Failure> {
    let encoded = fp::width(exp, sig)?;
    if exp >= 63 {
        return Err(Failure::Resource("native_fp_to_real_exponent_limit"));
    }
    if !(axeyum_fp::FloatFormat {
        exp_bits: exp,
        sig_bits: sig,
    })
    .is_ieee()
    {
        return Err(Failure::Resource("native_fp_to_real_format_declined"));
    }
    Ok(Expansion {
        peak: 255_u32.max(encoded),
        output: 255,
        allocations: 1028 + 64 * sig,
        depth: 132 + 8 * sig,
    })
}
pub(super) fn real_completion_name(exp: u32, sig: u32) -> String {
    format!("!fp.to_real.{exp}.{sig}")
}
pub(super) fn to_real(
    arena: &mut TermArena,
    arg: TermId,
    exp: u32,
    sig: u32,
) -> Result<TermId, Failure> {
    real_expansion(exp, sig)?;
    let bits = raw(arena, arg, exp, sig)?;
    let fmt = axeyum_fp::FloatFormat {
        exp_bits: exp,
        sig_bits: sig,
    };
    if let Some(value) = axeyum_fp::to_real(arena, fmt, bits)? {
        return Ok(value);
    }
    let typed = arena.fp_from_bits(bits, exp, sig)?;
    let function = arena
        .find_internal_function(&real_completion_name(exp, sig))
        .ok_or_else(|| input("missing FP Real completion declaration"))?;
    let exceptional = arena.apply(function, &[typed])?;
    axeyum_fp::to_real_sym(arena, fmt, bits, exceptional).map_err(|error| match error {
        IrError::Unsupported(_) | IrError::InvalidWidth(_) => {
            Failure::Resource("native_fp_to_real_conversion_declined")
        }
        _ => Failure::from(error),
    })
}

pub(super) fn to_integer_expansion(exp: u32, sig: u32, width: u32) -> Result<Expansion, Failure> {
    let encoded = fp::width(exp, sig)?;
    if width == 0 {
        return Err(input(
            "FP integer conversion requires positive output width",
        ));
    }
    if width > 128 {
        return Err(Failure::Resource("native_fp_to_integer_width_limit"));
    }
    if exp > 63 {
        return Err(Failure::Resource("native_fp_to_integer_exponent_limit"));
    }
    let working = (width + sig + 4).max(exp + 4);
    if working > 128 {
        return Err(Failure::Resource(
            "native_fp_to_integer_conversion_declined",
        ));
    }
    Ok(Expansion {
        peak: working.max(encoded).max(width),
        output: width,
        allocations: 1028 + 64 * working,
        depth: 132 + 8 * working,
    })
}
pub(super) fn integer_completion_name(
    exp: u32,
    sig: u32,
    width: u32,
    signed: bool,
    rounding: Rounding,
) -> String {
    format!(
        "!fp.to_{}.{exp}.{sig}.{width}.{rounding:?}",
        if signed { "sbv" } else { "ubv" }
    )
}
pub(super) fn to_integer_bits(
    arena: &mut TermArena,
    arg: TermId,
    exp: u32,
    sig: u32,
    width: u32,
    signed: bool,
    rounding: Rounding,
) -> Result<TermId, Failure> {
    to_integer_expansion(exp, sig, width)?;
    let bits = raw(arena, arg, exp, sig)?;
    let fmt = axeyum_fp::FloatFormat {
        exp_bits: exp,
        sig_bits: sig,
    };
    let folded = if signed {
        axeyum_fp::to_sbv(arena, fmt, rounding.native(), bits, width)?
    } else {
        axeyum_fp::to_ubv(arena, fmt, rounding.native(), bits, width)?
    };
    if let Some(value) = folded {
        return Ok(value);
    }
    let typed = arena.fp_from_bits(bits, exp, sig)?;
    let name = integer_completion_name(exp, sig, width, signed, rounding);
    let function = arena
        .find_internal_function(&name)
        .ok_or_else(|| input("missing FP conversion completion declaration"))?;
    let fallback = arena.apply(function, &[typed])?;
    let fmt = axeyum_fp::FloatFormat {
        exp_bits: exp,
        sig_bits: sig,
    };
    let result = if signed {
        axeyum_fp::to_sbv_sym(arena, fmt, rounding.native(), bits, width, fallback)
    } else {
        axeyum_fp::to_ubv_sym(arena, fmt, rounding.native(), bits, width, fallback)
    };
    result.map_err(|error| match error {
        IrError::Unsupported(_) | IrError::InvalidWidth(_) => {
            Failure::Resource("native_fp_to_integer_conversion_declined")
        }
        _ => Failure::from(error),
    })
}

pub(super) fn rational_expansion(
    numerator: &str,
    denominator: &str,
    exp: u32,
    sig: u32,
) -> Result<Expansion, Failure> {
    let output = fp::width(exp, sig)?;
    if exp >= 63 {
        return Err(Failure::Resource("native_fp_rational_exponent_limit"));
    }
    let components = integer_width(numerator)?.max(integer_width(denominator)?);
    let peak = components
        .checked_add(2 * sig + 8)
        .ok_or(Failure::Resource("ir_width_limit"))?
        .max(output);
    // Includes scratch precision for normalization and exact quotient/remainder
    // rounding. This is a conservative logical account, not a hard heap bound.
    Ok(Expansion {
        peak,
        output,
        allocations: 64,
        depth: 8,
    })
}
pub(super) fn from_rational(
    arena: &mut TermArena,
    numerator: &str,
    denominator: &str,
    exp: u32,
    sig: u32,
    rounding: Rounding,
) -> Result<TermId, Failure> {
    rational_expansion(numerator, denominator, exp, sig)?;
    let value = real_literal_with(numerator, denominator, Rational::from_big_rational)?;
    let fmt = axeyum_fp::FloatFormat {
        exp_bits: exp,
        sig_bits: sig,
    };
    let bits = axeyum_fp::from_real(arena, fmt, rounding.native(), value)?
        .ok_or(Failure::Resource("native_fp_rational_conversion_declined"))?;
    Ok(arena.fp_from_bits(bits, exp, sig)?)
}

pub(super) fn integer_expansion(width: u32, exp: u32, sig: u32) -> Result<Expansion, Failure> {
    let output = fp::width(exp, sig)?;
    if width == 0 {
        return Err(input("integer conversion requires positive source width"));
    }
    if width > 128 {
        return Err(Failure::Resource("native_fp_integer_width_limit"));
    }
    if exp >= 63 {
        return Err(Failure::Resource("native_fp_integer_exponent_limit"));
    }
    let working = width.max(exp).max(sig) + 4;
    if working > 128 {
        return Err(Failure::Resource("native_fp_integer_conversion_declined"));
    }
    Ok(Expansion {
        peak: working.max(output),
        allocations: 1024 + 64 * working,
        depth: 128 + 8 * working,
        output,
    })
}
pub(super) fn from_integer_bits(
    arena: &mut TermArena,
    arg: TermId,
    width: u32,
    exp: u32,
    sig: u32,
    signed: bool,
    rounding: Rounding,
) -> Result<TermId, Failure> {
    integer_expansion(width, exp, sig)?;
    if arena.sort_of(arg) != Sort::BitVec(width) {
        return Err(input(
            "integer conversion operand differs from source bit-vector width",
        ));
    }
    let fmt = axeyum_fp::FloatFormat {
        exp_bits: exp,
        sig_bits: sig,
    };
    let result = if signed {
        axeyum_fp::from_sbv(arena, fmt, rounding.native(), arg)
    } else {
        axeyum_fp::from_ubv(arena, fmt, rounding.native(), arg)
    }
    .map_err(|error| match error {
        IrError::Unsupported(_) | IrError::InvalidWidth(_) => {
            Failure::Resource("native_fp_integer_conversion_declined")
        }
        _ => Failure::from(error),
    })?;
    Ok(arena.fp_from_bits(result, exp, sig)?)
}

pub(super) fn conversion_expansion(
    source: (u32, u32),
    target: (u32, u32),
) -> Result<Expansion, Failure> {
    let source_width = fp::width(source.0, source.1)?;
    let output = fp::width(target.0, target.1)?;
    if source.0 > 63 || target.0 >= 63 {
        return Err(Failure::Resource("native_fp_conversion_exponent_limit"));
    }
    let working = source.0.max(source.1).max(target.0).max(target.1) + 4;
    if working > 128 {
        return Err(Failure::Resource("native_fp_conversion_declined"));
    }
    Ok(Expansion {
        peak: working.max(source_width).max(output),
        allocations: 1024 + 64 * working,
        depth: 128 + 8 * working,
        output,
    })
}
pub(super) fn convert(
    arena: &mut TermArena,
    source: (u32, u32),
    target: (u32, u32),
    rounding: Rounding,
    arg: TermId,
) -> Result<TermId, Failure> {
    conversion_expansion(source, target)?;
    let bits = raw(arena, arg, source.0, source.1)?;
    let src = axeyum_fp::FloatFormat {
        exp_bits: source.0,
        sig_bits: source.1,
    };
    let dst = axeyum_fp::FloatFormat {
        exp_bits: target.0,
        sig_bits: target.1,
    };
    let result =
        axeyum_fp::to_fp(arena, src, dst, rounding.native(), bits).map_err(
            |error| match error {
                IrError::Unsupported(_) | IrError::InvalidWidth(_) => {
                    Failure::Resource("native_fp_conversion_declined")
                }
                _ => Failure::from(error),
            },
        )?;
    Ok(arena.fp_from_bits(result, target.0, target.1)?)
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
    fn fp_select_reservations_cover_native_circuits_and_completions() {
        for (exp, sig) in [(2, 3), (5, 11), (8, 24), (11, 53), (15, 113), (63, 3)] {
            for kind in [Select::Min, Select::Max] {
                let input = Node::BitVectorVariable {
                    name: "x".into(),
                    width: exp + sig,
                };
                let dep = input.shape(&[]).unwrap();
                let node = Node::FpSelect {
                    kind,
                    lhs: 0,
                    rhs: 1,
                    exp,
                    sig,
                };
                let shape = node.shape(&[dep, dep]).unwrap();
                let mut declarations = Vec::new();
                query::function::append_completions(std::slice::from_ref(&node), &mut declarations)
                    .unwrap();
                let mut arena = TermArena::new();
                query::function::declare(
                    &declarations,
                    &mut arena,
                    &mut axeyum_ir::poly_big::admitted::Budget::new(Default::default()),
                )
                .unwrap();
                let x = input.native(&mut arena, &[]).unwrap();
                let y = Node::BitVectorVariable {
                    name: "y".into(),
                    width: exp + sig,
                }
                .native(&mut arena, &[])
                .unwrap();
                let before = arena.len();
                let term = node.native(&mut arena, &[x, y]).unwrap();
                assert_eq!(arena.sort_of(term), Sort::Float { exp, sig });
                assert!(arena.len() - before <= shape.allocations as usize);
                assert!(
                    axeyum_ir::TermStats::compute(&arena, &[term]).max_depth
                        <= u64::from(shape.depth)
                );
                for index in before..arena.len() {
                    if let Sort::BitVec(width) = arena.sort_of(arena.term_by_index(index).unwrap())
                    {
                        assert!(width <= shape.width);
                    }
                }
            }
        }
    }

    #[test]
    fn fp_select_completion_choices_preserve_order_flavor_and_replay() {
        let call = |request: Value| -> Value {
            serde_json::from_str(&query_json(&request.to_string())).unwrap()
        };
        let source = json!({"construction_limits":allowance(),"nodes":[
            {"op":"bit_vector","bits":"0".repeat(32)},
            {"op":"bit_vector","bits":format!("{:032b}",0x8000_0000_u32)},
            {"op":"fp_select","kind":"min","lhs":0,"rhs":1,"exp":8,"sig":24},
            {"op":"fp_select","kind":"min","lhs":1,"rhs":0,"exp":8,"sig":24},
            {"op":"fp_select","kind":"max","lhs":0,"rhs":1,"exp":8,"sig":24},
            {"op":"float_from_bits","arg":0,"exp":8,"sig":24},
            {"op":"float_from_bits","arg":1,"exp":8,"sig":24},
            {"op":"binary","kind":"eq","lhs":2,"rhs":6},
            {"op":"binary","kind":"eq","lhs":3,"rhs":5},
            {"op":"binary","kind":"eq","lhs":4,"rhs":5}],
            "assertions":[{"node":7},{"node":8},{"node":9}]});
        let planned = call(json!({"op":"plan","source":source}));
        assert_eq!(planned["status"], "ok", "{planned}");
        let signatures = planned["function_signatures"].as_array().unwrap();
        assert_eq!(signatures.len(), 4);
        let mut functions = Vec::new();
        for row in signatures {
            assert_eq!(row["params"], json!([]));
            assert_eq!(row["result"], json!({"kind":"bit_vector","width":1}));
            assert_eq!(row["completion"], true);
            let name = row["name"].as_str().unwrap();
            let sign = if name.contains(".min.") && name.ends_with(".pos_neg") {
                "1"
            } else {
                "0"
            };
            functions.push(json!({"function_name":name,"interpretation":{"params":[],"result":row["result"],"default":{"kind":"bit_vector","bits":sign}}}));
        }
        let replayed = call(json!({"op":"replay","source":source,"functions":functions}));
        assert_eq!(replayed["status"], "verified", "{replayed}");
        assert_eq!(replayed["source_sha256"], planned["source_sha256"]);
        let row = functions
            .iter_mut()
            .find(|row| {
                row["function_name"].as_str().unwrap().contains(".min.")
                    && row["function_name"].as_str().unwrap().ends_with(".pos_neg")
            })
            .unwrap();
        row["interpretation"]["default"]["bits"] = json!("0");
        let rejected = call(json!({"op":"replay","source":source,"functions":functions}));
        assert_eq!(rejected["status"], "rejected", "{rejected}");
    }

    #[test]
    fn fp_remainder_reservations_cover_native_symbolic_circuits() {
        for (exp, sig) in [(5, 11), (8, 24), (11, 53)] {
            let input = Node::BitVectorVariable {
                name: "x".into(),
                width: exp + sig,
            };
            let node = Node::FpRemainder {
                lhs: 0,
                rhs: 1,
                exp,
                sig,
            };
            let dep = input.shape(&[]).unwrap();
            let shape = node.shape(&[dep, dep]).unwrap();
            let mut arena = TermArena::new();
            let x = input.native(&mut arena, &[]).unwrap();
            let y = Node::BitVectorVariable {
                name: "y".into(),
                width: exp + sig,
            }
            .native(&mut arena, &[])
            .unwrap();
            let before = arena.len();
            let term = node.native(&mut arena, &[x, y]).unwrap();
            assert_eq!(arena.sort_of(term), Sort::Float { exp, sig });
            assert!(arena.len() - before <= shape.allocations as usize);
            assert!(
                axeyum_ir::TermStats::compute(&arena, &[term]).max_depth <= u64::from(shape.depth)
            );
            for index in before..arena.len() {
                if let Sort::BitVec(width) = arena.sort_of(arena.term_by_index(index).unwrap()) {
                    assert!(width <= shape.width);
                }
            }
        }
    }

    #[test]
    fn fp_remainder_replay_and_construction_limits_are_enforced() {
        let source = json!({"construction_limits":allowance(),"nodes":[
            {"op":"float_variable","name":"x","exp":8,"sig":24},
            {"op":"bit_vector","bits":format!("{:032b}",0x40000000_u32)},
            {"op":"fp_remainder","lhs":0,"rhs":1,"exp":8,"sig":24},
            {"op":"bit_vector","bits":format!("{:032b}",0xbf800000_u32)},
            {"op":"float_from_bits","arg":3,"exp":8,"sig":24},
            {"op":"binary","kind":"eq","lhs":2,"rhs":4}],"assertions":[{"node":5}]});
        for (bits, expected) in [(0x40e00000_u32, "verified"), (0x40a00000, "rejected")] {
            let result: Value = serde_json::from_str(&query_json(
                &json!({"op":"replay",
                "source":source,"bindings":[{"node":0,"value":{"kind":"bit_vector",
                "bits":format!("{bits:032b}")}}]})
                .to_string(),
            ))
            .unwrap();
            assert_eq!(result["status"], expected, "{result}");
        }
        let nodes = json!([
            {"op":"bit_vector_variable","name":"x","width":64},
            {"op":"fp_remainder","lhs":0,"rhs":0,"exp":11,"sig":53}]);
        for field in ["depth", "native_nodes", "cumulative_bits", "work"] {
            let mut limits = allowance();
            limits[field] = json!(1);
            let result: Value = serde_json::from_str(&ir_json(
                &json!({"op":"build",
                "nodes":nodes,"limits":limits})
                .to_string(),
            ))
            .unwrap();
            assert_eq!(result["status"], "unknown", "{field}: {result}");
        }
    }

    #[test]
    fn fp_remainder_ground_values_and_format_declines() {
        for (exp, sig) in [(5, 11), (8, 24), (11, 53)] {
            let mut arena = TermArena::new();
            let bias = (1_u128 << (exp - 1)) - 1;
            let seven = ((bias + 2) << (sig - 1)) | (3_u128 << (sig - 3));
            let two = (bias + 1) << (sig - 1);
            let negative_one = (1_u128 << (exp + sig - 1)) | (bias << (sig - 1));
            let x = arena.bv_const(exp + sig, seven).unwrap();
            let y = arena.bv_const(exp + sig, two).unwrap();
            let term = remainder(&mut arena, x, y, exp, sig).unwrap();
            let value = axeyum_ir::eval(&arena, term, &axeyum_ir::Assignment::new()).unwrap();
            assert_eq!(
                value,
                NativeValue::from_scalar_code(Sort::Float { exp, sig }, negative_one)
            );
        }
        for (exp, sig) in [(2, 3), (8, 8), (15, 113), (63, 3)] {
            assert!(matches!(
                remainder_expansion(exp, sig),
                Err(Failure::Resource("native_fp_remainder_format_declined"))
            ));
        }
        let result = build(json!([
            {"op":"bit_vector","bits":"0100011100000000"},
            {"op":"bit_vector","bits":"0100000000000000"},
            {"op":"fp_remainder","lhs":0,"rhs":1,"exp":5,"sig":11}
        ]));
        assert_eq!(result["status"], "ok", "{result}");
    }

    #[test]
    fn fp_real_bridge_reservations_cover_symbolic_format_circuits() {
        for (exp, sig) in [(2, 3), (5, 11), (8, 24), (11, 53), (15, 113), (62, 3)] {
            let node = Node::FpToReal { arg: 0, exp, sig };
            let input = Node::BitVectorVariable {
                name: "x".into(),
                width: exp + sig,
            };
            let shape = node.shape(&[input.shape(&[]).unwrap()]).unwrap();
            assert_eq!(shape.precision, 255);
            let mut declarations = Vec::new();
            query::function::append_completions(std::slice::from_ref(&node), &mut declarations)
                .unwrap();
            let mut arena = TermArena::new();
            query::function::declare(
                &declarations,
                &mut arena,
                &mut axeyum_ir::poly_big::admitted::Budget::new(Default::default()),
            )
            .unwrap();
            let arg = input.native(&mut arena, &[]).unwrap();
            let before = arena.len();
            let term = node.native(&mut arena, &[arg]).unwrap();
            assert_eq!(arena.sort_of(term), Sort::Real);
            assert!(arena.len() - before <= shape.allocations as usize);
            assert!(
                axeyum_ir::TermStats::compute(&arena, &[term]).max_depth <= u64::from(shape.depth)
            );
            for index in before..arena.len() {
                if let Sort::BitVec(width) = arena.sort_of(arena.term_by_index(index).unwrap()) {
                    assert!(width <= shape.width);
                }
            }
        }
    }
    #[test]
    fn fp_real_bridge_ground_values_and_declines_are_explicit() {
        for (exp, sig, bits, numerator, denominator) in [
            (8, 24, 0x3fc0_0000_u128, "3", "2"),
            (8, 24, 0xbfc0_0000, "-3", "2"),
            (8, 24, 0x8000_0000, "0", "1"),
            (15, 113, 16368_u128 << 112, "1", "32768"),
        ] {
            let result = build(
                json!([{"op":"bit_vector","bits":format!("{bits:0width$b}",width=(exp+sig) as usize)},
                {"op":"fp_to_real","arg":0,"exp":exp,"sig":sig}]),
            );
            assert_eq!(result["status"], "ok", "{result}");
            assert_eq!(result["nodes"][1]["sort"]["kind"], "real");
            assert_eq!(
                result["nodes"][1]["evaluation"]["value"],
                json!({"kind":"real","numerator":numerator,"denominator":denominator})
            );
        }
        for (exp, sig, status) in [(63, 3, "unknown"), (4, 4, "unknown"), (8, 1, "error")] {
            let result = build(
                json!([{"op":"bit_vector","bits":"0".repeat((exp+sig) as usize)},
                {"op":"fp_to_real","arg":0,"exp":exp,"sig":sig}]),
            );
            assert_eq!(result["status"], status, "{result}");
        }
    }
    #[test]
    fn fp_real_bridge_models_preserve_nan_identity_and_finite_numeric_declines() {
        let call = |request: Value| -> Value {
            serde_json::from_str(&query_json(&request.to_string())).unwrap()
        };
        let source = json!({"construction_limits":allowance(),"nodes":[
            {"op":"bit_vector","bits":format!("{:032b}",0x7fc0_0000_u32)},
            {"op":"fp_to_real","arg":0,"exp":8,"sig":24},
            {"op":"bit_vector","bits":format!("{:032b}",0xffc0_1234_u32)},
            {"op":"fp_to_real","arg":2,"exp":8,"sig":24},
            {"op":"binary","kind":"eq","lhs":1,"rhs":3},
            {"op":"real","numerator":"7","denominator":"1"},
            {"op":"binary","kind":"eq","lhs":1,"rhs":5}],"assertions":[{"node":4},{"node":6}]});
        let plan = call(json!({"op":"plan","source":source}));
        assert_eq!(plan["status"], "ok", "{plan}");
        assert_eq!(plan["function_signatures"].as_array().unwrap().len(), 1);
        let name = plan["function_signatures"][0]["name"].as_str().unwrap();
        let interpretation = json!({"params":[{"kind":"float","exp":8,"sig":24}],"result":{"kind":"real"},
            "default":{"kind":"real","numerator":"0","denominator":"1"},
            "entries":[{"arguments":[{"kind":"bit_vector","bits":format!("{:032b}",0x7fc0_0000_u32)}],"value":{"kind":"real","numerator":"7","denominator":"1"}}]});
        let result = call(
            json!({"op":"replay","source":source,"functions":[{"function_name":name,"interpretation":interpretation}]}),
        );
        assert_eq!(result["status"], "verified", "{result}");
        assert_eq!(result["original_terms_checked"], 2);
        assert_eq!(
            call(json!({"op":"replay","source":source}))["status"],
            "unknown"
        );
        for (bits, numerator, denominator, status) in [
            (
                16383_u128 << 112 | 1,
                (1_i128 << 112) + 1,
                1_i128 << 112,
                "verified",
            ),
            (1_u128, 7, 1, "unknown"),
        ] {
            let source = json!({"construction_limits":allowance(),"nodes":[
                {"op":"float_variable","name":"x","exp":15,"sig":113},
                {"op":"fp_to_real","arg":0,"exp":15,"sig":113},
                {"op":"real","numerator":numerator.to_string(),"denominator":denominator.to_string()},
                {"op":"binary","kind":"eq","lhs":1,"rhs":2}],"assertions":[{"node":3}]});
            let plan = call(json!({"op":"plan","source":source}));
            let name = plan["function_signatures"][0]["name"].as_str().unwrap();
            let result = call(
                json!({"op":"replay","source":source,"bindings":[{"node":0,"value":{"kind":"bit_vector","bits":format!("{bits:0128b}")}}],
                "functions":[{"function_name":name,"interpretation":{"params":[{"kind":"float","exp":15,"sig":113}],"result":{"kind":"real"},"default":{"kind":"real","numerator":"7","denominator":"1"}}}]}),
            );
            assert_eq!(result["status"], status, "{result}");
        }
    }
    #[test]
    fn fp_to_integer_reservations_include_shared_completion_applications() {
        for (exp, sig) in [(2, 3), (5, 11), (8, 24), (11, 53), (63, 3)] {
            for width in [1, 8, 32, 64] {
                for signed in [false, true] {
                    for rounding in [
                        Rounding::NearestEven,
                        Rounding::NearestAway,
                        Rounding::TowardZero,
                        Rounding::TowardPositive,
                        Rounding::TowardNegative,
                    ] {
                        let node = Node::FpToBitVector {
                            arg: 0,
                            exp,
                            sig,
                            width,
                            signed,
                            rounding,
                        };
                        let input = Node::BitVectorVariable {
                            name: "x".into(),
                            width: exp + sig,
                        };
                        let shape = node.shape(&[input.shape(&[]).unwrap()]).unwrap();
                        assert_eq!(shape.precision, width);
                        let mut declarations = Vec::new();
                        query::function::append_completions(
                            std::slice::from_ref(&node),
                            &mut declarations,
                        )
                        .unwrap();
                        let mut arena = TermArena::new();
                        query::function::declare(
                            &declarations,
                            &mut arena,
                            &mut axeyum_ir::poly_big::admitted::Budget::new(Default::default()),
                        )
                        .unwrap();
                        let arg = input.native(&mut arena, &[]).unwrap();
                        let before = arena.len();
                        let term = node.native(&mut arena, &[arg]).unwrap();
                        assert_eq!(arena.sort_of(term), Sort::BitVec(width));
                        assert!(arena.len() - before <= shape.allocations as usize);
                        assert!(
                            axeyum_ir::TermStats::compute(&arena, &[term]).max_depth
                                <= u64::from(shape.depth)
                        );
                        for index in before..arena.len() {
                            if let Sort::BitVec(w) =
                                arena.sort_of(arena.term_by_index(index).unwrap())
                            {
                                assert!(w <= shape.width);
                            }
                        }
                    }
                }
            }
        }
    }
    #[test]
    fn completion_registry_preserves_every_static_conversion_distinction() {
        let mut nodes = Vec::new();
        for (exp, sig) in [(2, 3), (5, 11), (8, 24), (11, 53), (63, 3)] {
            for width in [1, 8, 32, 64] {
                for signed in [false, true] {
                    for rounding in [
                        Rounding::NearestEven,
                        Rounding::NearestAway,
                        Rounding::TowardZero,
                        Rounding::TowardPositive,
                        Rounding::TowardNegative,
                    ] {
                        nodes.push(Node::FpToBitVector {
                            arg: 0,
                            exp,
                            sig,
                            width,
                            signed,
                            rounding,
                        });
                    }
                }
            }
        }
        let population = nodes.len();
        nodes.extend(nodes.clone());
        let mut declarations = Vec::new();
        query::function::append_completions(&nodes, &mut declarations).unwrap();
        let mut arena = TermArena::new();
        let mut budget = axeyum_ir::poly_big::admitted::Budget::new(Default::default());
        let ids = query::function::declare(&declarations, &mut arena, &mut budget).unwrap();
        assert_eq!(ids.len(), population);
        let rows = query::function::descriptions(&ids, &arena).unwrap();
        let rows = rows.as_array().unwrap();
        assert!(rows.iter().all(|row| row["completion"] == true));
        let names = rows
            .iter()
            .map(|row| row["name"].as_str().unwrap())
            .collect::<Vec<_>>();
        assert!(names.windows(2).all(|pair| pair[0] < pair[1]));
        query::function::append_completions(&nodes, &mut declarations).unwrap();
        let mut again = TermArena::new();
        let ids = query::function::declare(&declarations, &mut again, &mut budget).unwrap();
        assert_eq!(
            query::function::descriptions(&ids, &again).unwrap(),
            json!(rows)
        );
    }
    #[test]
    fn fp_to_integer_defined_values_and_resource_declines_are_distinct() {
        for (bits, signed, expected) in [(0x3fc0_0000_u32, false, 2), (0xbfc0_0000, true, 254)] {
            let result = build(json!([{"op":"bit_vector","bits":format!("{bits:032b}")},
                {"op":"fp_to_bit_vector","arg":0,"exp":8,"sig":24,"width":8,"signed":signed}]));
            assert_eq!(result["status"], "ok", "{result}");
            assert_eq!(
                result["nodes"][1]["evaluation"]["value"]["bits"],
                format!("{expected:08b}")
            );
            assert_eq!(result["function_signatures"][0]["completion"], true);
        }
        for (exp, sig, width, status) in [
            (8, 24, 0, "error"),
            (8, 24, 128, "unknown"),
            (64, 3, 8, "unknown"),
            (8, 1, 8, "error"),
        ] {
            let result = build(
                json!([{"op":"bit_vector","bits":"0".repeat((exp+sig) as usize)},
                {"op":"fp_to_bit_vector","arg":0,"exp":exp,"sig":sig,"width":width}]),
            );
            assert_eq!(result["status"], status, "{result}");
        }
    }
    #[test]
    fn fp_to_integer_completion_is_shared_for_semantically_equal_nan_inputs() {
        let source = json!({"construction_limits":allowance(),"nodes":[
            {"op":"bit_vector","bits":format!("{:032b}",0x7fc0_0000_u32)},
            {"op":"fp_to_bit_vector","arg":0,"exp":8,"sig":24,"width":8},
            {"op":"bit_vector","bits":format!("{:032b}",0xffc0_1234_u32)},
            {"op":"fp_to_bit_vector","arg":2,"exp":8,"sig":24,"width":8},
            {"op":"binary","kind":"eq","lhs":1,"rhs":3},
            {"op":"bit_vector","bits":"00101010"},{"op":"binary","kind":"eq","lhs":1,"rhs":5}],
            "assertions":[{"node":4},{"node":6}]});
        let call = |request: Value| -> Value {
            serde_json::from_str(&query_json(&request.to_string())).unwrap()
        };
        let plan = call(json!({"op":"plan","source":source}));
        assert_eq!(plan["status"], "ok", "{plan}");
        assert_eq!(plan["function_signatures"].as_array().unwrap().len(), 1);
        let name = plan["function_signatures"][0]["name"].as_str().unwrap();
        let interpretation = json!({"params":[{"kind":"float","exp":8,"sig":24}],"result":{"kind":"bit_vector","width":8},
            "default":{"kind":"bit_vector","bits":"00000000"},
            "entries":[{"arguments":[{"kind":"bit_vector","bits":format!("{:032b}",0x7fc0_0000_u32)}],
                "value":{"kind":"bit_vector","bits":"00101010"}}]});
        let replay = call(
            json!({"op":"replay","source":source,"expected_source_sha256":plan["source_sha256"],
            "functions":[{"function_name":name,"interpretation":interpretation}]}),
        );
        assert_eq!(replay["status"], "verified", "{replay}");
        assert_eq!(replay["original_terms_checked"], 2);
        let missing = call(json!({"op":"replay","source":source}));
        assert_eq!(missing["status"], "unknown", "{missing}");
    }
    #[test]
    fn rational_conversion_keeps_promoted_values_and_precision() {
        let denominator = (BigInt::from(1_u8) << 200_u32).to_string();
        let numerator = ((BigInt::from(1_u8) << 200_u32) + BigInt::from(1_u8)).to_string();
        for (rounding, expected) in [
            ("nearest_even", 0x3f80_0000_u32),
            ("toward_positive", 0x3f80_0001),
        ] {
            let node = json!({"op":"fp_from_rational","numerator":numerator,"denominator":denominator,
                "exp":8,"sig":24,"rounding":rounding});
            let result = build(json!([node]));
            assert_eq!(result["status"], "ok", "{result}");
            assert_eq!(
                result["nodes"][0]["evaluation"]["value"]["bits"],
                format!("{expected:032b}")
            );
        }
        let node = Node::FpFromRational {
            numerator,
            denominator,
            exp: 8,
            sig: 24,
            rounding: Rounding::NearestEven,
        };
        let shape = node.shape(&[]).unwrap();
        assert_eq!(shape.precision, 32);
        assert!(shape.width > shape.precision);
        let mut arena = TermArena::new();
        let before = arena.len();
        let term = node.native(&mut arena, &[]).unwrap();
        assert!(arena.len() - before <= shape.allocations as usize);
        assert!(axeyum_ir::TermStats::compute(&arena, &[term]).max_depth <= u64::from(shape.depth));
    }
    #[test]
    fn rational_conversion_normalization_errors_and_original_replay() {
        let result = build(json!([
            {"op":"fp_from_rational","numerator":"1","denominator":"3","exp":8,"sig":24},
            {"op":"fp_from_rational","numerator":"-2","denominator":"-6","exp":8,"sig":24}]));
        assert_eq!(result["status"], "ok", "{result}");
        assert_eq!(
            result["nodes"][0]["evaluation"],
            result["nodes"][1]["evaluation"]
        );
        for (numerator, denominator, status) in [
            ("x", "3", "error"),
            ("1", "0", "error"),
            ("1", "+3", "error"),
        ] {
            let result = build(json!([{"op":"fp_from_rational","numerator":numerator,
                "denominator":denominator,"exp":8,"sig":24}]));
            assert_eq!(result["status"], status, "{result}");
        }
        let source = json!({"construction_limits":allowance(),"nodes":[
            {"op":"fp_from_rational","numerator":"1","denominator":"3","exp":8,"sig":24},
            {"op":"float_variable","name":"x","exp":8,"sig":24},
            {"op":"binary","kind":"eq","lhs":0,"rhs":1}],"assertions":[{"node":2}]});
        for (bits, status) in [(0x3eaa_aaab_u32, "verified"), (0_u32, "rejected")] {
            let result:Value=serde_json::from_str(&query_json(&json!({"op":"replay","source":source,
                "bindings":[{"node":1,"value":{"kind":"bit_vector","bits":format!("{bits:032b}")}}]}).to_string())).unwrap();
            assert_eq!(result["status"], status, "{result}");
            if status == "rejected" {
                assert_eq!(result["reason"], "unsatisfied_original_term");
            }
        }
    }
    #[test]
    fn integer_conversion_reservations_cover_sources_formats_and_modes() {
        for width in [1, 8, 32, 64, 124] {
            for (exp, sig) in [(2, 3), (5, 11), (8, 24), (11, 53), (15, 113), (62, 2)] {
                for signed in [false, true] {
                    for rounding in [
                        Rounding::NearestEven,
                        Rounding::NearestAway,
                        Rounding::TowardZero,
                        Rounding::TowardPositive,
                        Rounding::TowardNegative,
                    ] {
                        let bounds = integer_expansion(width, exp, sig).unwrap();
                        let mut arena = TermArena::new();
                        let arg = arena.bv_var("x", width).unwrap();
                        let before = arena.len();
                        let term =
                            from_integer_bits(&mut arena, arg, width, exp, sig, signed, rounding)
                                .unwrap();
                        assert_eq!(arena.sort_of(term), Sort::Float { exp, sig });
                        assert!(arena.len() - before <= bounds.allocations as usize);
                        assert!(
                            axeyum_ir::TermStats::compute(&arena, &[term]).max_depth
                                <= u64::from(bounds.depth) + 1
                        );
                        for index in before..arena.len() {
                            if let Sort::BitVec(w) =
                                arena.sort_of(arena.term_by_index(index).unwrap())
                            {
                                assert!(w <= bounds.peak);
                            }
                        }
                    }
                }
            }
        }
    }
    #[test]
    fn integer_conversion_shape_and_original_replay_preserve_interpretation() {
        let input = Node::BitVectorVariable {
            name: "x".into(),
            width: 124,
        };
        let first = input.shape(&[]).unwrap();
        let convert = Node::FpFromBitVector {
            arg: 0,
            width: 124,
            exp: 8,
            sig: 24,
            signed: true,
            rounding: Rounding::NearestEven,
        };
        let shape = convert.shape(&[first]).unwrap();
        let bounds = integer_expansion(124, 8, 24).unwrap();
        assert_eq!(shape.width, bounds.peak);
        assert_eq!(shape.precision, 32);
        assert_eq!(shape.allocations, bounds.allocations);
        assert!(shape.depth >= bounds.depth);
        let source = json!({"construction_limits":allowance(),"nodes":[
            {"op":"bit_vector_variable","name":"x","width":8},
            {"op":"fp_from_bit_vector","arg":0,"width":8,"exp":8,"sig":24,"signed":true},
            {"op":"bit_vector","bits":format!("{:032b}",0xc0a00000_u32)},
            {"op":"float_from_bits","arg":2,"exp":8,"sig":24},
            {"op":"binary","kind":"eq","lhs":1,"rhs":3}],"assertions":[{"node":4}]});
        for (value, status) in [(251_u8, "verified"), (5, "rejected")] {
            let result: Value = serde_json::from_str(&query_json(
                &json!({"op":"replay",
                "source":source,"bindings":[{"node":0,"value":{"kind":"bit_vector",
                "bits":format!("{value:08b}")}}]})
                .to_string(),
            ))
            .unwrap();
            assert_eq!(result["status"], status, "{result}");
            if status == "verified" {
                assert_eq!(result["original_terms_checked"], 1);
            } else {
                assert_eq!(result["reason"], "unsatisfied_original_term");
            }
        }
    }
    #[test]
    fn integer_conversion_values_and_refusals_are_explicit() {
        for (signed, bits, expected) in [
            (false, "00000101", "01000000101000000000000000000000"),
            (true, "11111011", "11000000101000000000000000000000"),
        ] {
            let result = build(json!([{"op":"bit_vector","bits":bits},
                {"op":"fp_from_bit_vector","arg":0,"width":8,"exp":8,"sig":24,"signed":signed}]));
            assert_eq!(result["status"], "ok", "{result}");
            assert_eq!(result["nodes"][1]["evaluation"]["value"]["bits"], expected);
        }
        for (width, exp, sig, expected) in [
            (0, 8, 24, "error"),
            (128, 8, 24, "unknown"),
            (8, 63, 2, "unknown"),
            (8, 8, 1, "error"),
        ] {
            let result = build(json!([{"op":"bit_vector","bits":"00000101"},
                {"op":"fp_from_bit_vector","arg":0,"width":width,"exp":exp,"sig":sig}]));
            assert_eq!(result["status"], expected, "{result}");
        }
        let result = build(json!([{"op":"bit_vector","bits":"00000101"},
            {"op":"fp_from_bit_vector","arg":0,"width":7,"exp":8,"sig":24}]));
        assert_eq!(result["status"], "error", "{result}");
    }
    #[test]
    fn conversion_shapes_preserve_peak_and_output_precision() {
        for (source, target) in [
            ((8, 24), (11, 53)),
            ((63, 3), (10, 2)),
            ((15, 113), (10, 2)),
        ] {
            let node = Node::FpConvert {
                arg: 0,
                source_exp: source.0,
                source_sig: source.1,
                exp: target.0,
                sig: target.1,
                rounding: Rounding::NearestEven,
            };
            let input = Node::BitVectorVariable {
                name: "x".into(),
                width: source.0 + source.1,
            };
            let first = input.shape(&[]).unwrap();
            let shape = node.shape(&[first]).unwrap();
            let bounds = conversion_expansion(source, target).unwrap();
            assert!(shape.width >= bounds.peak);
            assert_eq!(shape.precision, target.0 + target.1);
            let mut arena = TermArena::new();
            let arg = input.native(&mut arena, &[]).unwrap();
            let before = arena.len();
            let term = node.native(&mut arena, &[arg]).unwrap();
            assert!(arena.len() - before <= shape.allocations as usize);
            assert!(
                axeyum_ir::TermStats::compute(&arena, &[term]).max_depth <= u64::from(shape.depth)
            );
            for index in before..arena.len() {
                if let Sort::BitVec(width) = arena.sort_of(arena.term_by_index(index).unwrap()) {
                    assert!(width <= shape.width);
                }
            }
            let consumer = Node::FpUnary {
                kind: fp::Unary::IsZero,
                exp: target.0,
                sig: target.1,
                arg: 1,
            };
            assert_eq!(
                consumer.shape(&[first, shape]).unwrap().width,
                target.0 + target.1
            );
        }
    }
    #[test]
    fn conversion_reservations_cover_format_pairs_and_modes() {
        let sources = [
            (2, 3),
            (5, 11),
            (8, 24),
            (11, 53),
            (15, 64),
            (15, 113),
            (10, 2),
            (15, 2),
            (63, 3),
        ];
        let targets = [
            (2, 3),
            (5, 11),
            (8, 24),
            (11, 53),
            (15, 64),
            (15, 113),
            (10, 2),
            (15, 2),
            (62, 2),
        ];
        for source in sources {
            for target in targets {
                for mode in [
                    Rounding::NearestEven,
                    Rounding::NearestAway,
                    Rounding::TowardZero,
                    Rounding::TowardPositive,
                    Rounding::TowardNegative,
                ] {
                    let bounds = conversion_expansion(source, target).unwrap();
                    let mut arena = TermArena::new();
                    let arg = arena.bv_var("x", source.0 + source.1).unwrap();
                    let before = arena.len();
                    let term = convert(&mut arena, source, target, mode, arg).unwrap();
                    assert!(
                        arena.len() - before <= bounds.allocations as usize,
                        "{source:?}->{target:?}"
                    );
                    assert!(
                        axeyum_ir::TermStats::compute(&arena, &[term]).max_depth
                            <= u64::from(bounds.depth) + 1
                    );
                    for index in before..arena.len() {
                        if let Sort::BitVec(width) =
                            arena.sort_of(arena.term_by_index(index).unwrap())
                        {
                            assert!(width <= bounds.peak);
                        }
                    }
                }
            }
        }
    }
    #[test]
    fn conversion_values_and_original_replay_preserve_exact_bits() {
        for (source, target, value, expected) in [
            ((8, 24), (11, 53), 0x3fc00000_u128, 0x3ff8000000000000_u128),
            ((11, 53), (8, 24), 0x3ff8000000000000, 0x3fc00000),
            ((15, 113), (11, 53), 16383_u128 << 112, 0x3ff0000000000000),
            ((63, 3), (10, 2), (((1_u128 << 62) - 1) << 2) | 1, 511 << 1),
        ] {
            let result = build(
                json!([{"op":"bit_vector","bits":format!("{value:0width$b}",width=(source.0+source.1) as usize)},
                {"op":"fp_convert","arg":0,"source_exp":source.0,"source_sig":source.1,"exp":target.0,"sig":target.1}]),
            );
            assert_eq!(result["status"], "ok", "{result}");
            assert_eq!(
                result["nodes"][1]["sort"],
                json!({"kind":"float","exp":target.0,"sig":target.1})
            );
            assert_eq!(
                result["nodes"][1]["evaluation"]["value"]["bits"],
                format!(
                    "{expected:0width$b}",
                    width = (target.0 + target.1) as usize
                )
            );
        }
        let source = json!({"construction_limits":allowance(),"nodes":[
            {"op":"float_variable","name":"x","exp":8,"sig":24},
            {"op":"fp_convert","arg":0,"source_exp":8,"source_sig":24,"exp":11,"sig":53},
            {"op":"bit_vector","bits":format!("{:064b}",0x3ff8000000000000_u64)},
            {"op":"float_from_bits","arg":2,"exp":11,"sig":53},
            {"op":"binary","kind":"eq","lhs":1,"rhs":3}],"assertions":[{"node":4}]});
        for (bits, status) in [(0x3fc00000_u32, "verified"), (0x40000000, "rejected")] {
            let result: Value = serde_json::from_str(&query_json(
                &json!({"op":"replay","source":source,"bindings":[
                {"node":0,"value":{"kind":"bit_vector","bits":format!("{bits:032b}")}}]})
                .to_string(),
            ))
            .unwrap();
            assert_eq!(result["status"], status, "{result}");
        }
    }
    #[test]
    fn conversion_format_and_operand_declines_are_explicit() {
        for (source_exp, source_sig, exp, sig, status) in [
            (1, 3, 8, 24, "error"),
            (8, 24, 2, 1, "error"),
            (64, 2, 8, 24, "unknown"),
            (8, 24, 63, 2, "unknown"),
            (2, 126, 8, 24, "unknown"),
        ] {
            let bits = "0".repeat((source_exp + source_sig) as usize);
            let result = build(json!([{"op":"bit_vector","bits":bits},
                {"op":"fp_convert","arg":0,"source_exp":source_exp,"source_sig":source_sig,"exp":exp,"sig":sig}]));
            assert_eq!(result["status"], status, "{result}");
        }
        let mismatch = build(json!([{"op":"bit_vector","bits":"0000"},
            {"op":"fp_convert","arg":0,"source_exp":8,"source_sig":24,"exp":11,"sig":53}]));
        assert_eq!(mismatch["status"], "error", "{mismatch}");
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
