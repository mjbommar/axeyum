//! Source-level FP refutations whose rules do not depend on BV translation.

use std::collections::{HashMap, HashSet};

use axeyum_smtlib::SExpr;

#[derive(Clone, Copy)]
pub(crate) enum SourceFpRule {
    NegativeAbs,
    IntegralIdempotence,
    ExactCancellation,
}

impl SourceFpRule {
    pub(crate) fn token(self) -> &'static str {
        match self {
            Self::NegativeAbs => "fp.abs",
            Self::IntegralIdempotence => "fp.roundToIntegral",
            Self::ExactCancellation => "fp.add",
        }
    }
}

pub(crate) fn refutes(commands: &[SExpr], rule: SourceFpRule) -> bool {
    let mut names = HashSet::new();
    let mut floats = HashMap::new();
    let mut contradiction = false;
    let mut rounds = HashSet::new();
    let mut distinct = HashSet::new();
    let mut checked = false;
    for command in commands {
        let Some((head, args)) = command.list().and_then(<[_]>::split_first) else {
            return false;
        };
        match (head.atom(), args) {
            (Some("set-logic" | "set-info" | "set-option"), _) => {}
            (Some("exit"), []) if checked => break,
            (Some("check-sat"), []) if !checked => checked = true,
            (Some("declare-const"), [name, sort]) if !checked => {
                if !bind_constant(name, sort, &mut names, &mut floats) {
                    return false;
                }
            }
            (Some("declare-fun"), [name, params, sort])
                if !checked && params.list() == Some(&[]) =>
            {
                if !bind_constant(name, sort, &mut names, &mut floats) {
                    return false;
                }
            }
            (Some("assert"), [term]) if !checked => {
                let mut pending = vec![term];
                while let Some(term) = pending.pop() {
                    if let Some([head, parts @ ..]) = term.list()
                        && head.atom() == Some("and")
                    {
                        pending.extend(parts);
                        continue;
                    }
                    match rule {
                        SourceFpRule::NegativeAbs => {
                            contradiction |= has_negative_absolute_value(term, &floats);
                        }
                        SourceFpRule::ExactCancellation => {
                            contradiction |= has_exact_cancellation_sign_conflict(term);
                        }
                        SourceFpRule::IntegralIdempotence => {
                            if let Some(round) = rounded_definition(term, &floats) {
                                rounds.insert(round);
                            }
                            if let Some(pair) = unequal_float_names(term, &floats) {
                                distinct.insert(pair);
                            }
                        }
                    }
                }
            }
            _ => return false,
        }
    }
    match rule {
        SourceFpRule::NegativeAbs | SourceFpRule::ExactCancellation => contradiction,
        SourceFpRule::IntegralIdempotence => {
            // A rounding result is integral or a fixed special value (signed
            // zero, infinity or NaN). Every mode leaves it unchanged on the
            // second application, under core FP equality.
            let rounded: HashSet<_> = rounds.iter().map(|&(_, result)| result).collect();
            rounds.iter().any(|&(value, result)| {
                rounded.contains(value)
                    && (distinct.contains(&(value, result)) || distinct.contains(&(result, value)))
            })
        }
    }
}

type FloatNames<'a> = HashMap<&'a str, (u32, u32)>;

fn bind_constant<'a>(
    name: &'a SExpr,
    sort: &SExpr,
    names: &mut HashSet<&'a str>,
    floats: &mut FloatNames<'a>,
) -> bool {
    let Some(name) = source_name(name) else {
        return false;
    };
    if matches!(
        name,
        "fp.abs"
            | "fp.neg"
            | "fp.isNegative"
            | "fp.roundToIntegral"
            | "fp.add"
            | "to_fp"
            | "and"
            | "not"
            | "="
    ) || rounding_mode(name)
        || !names.insert(name)
    {
        return false;
    }
    if let Some(format) = fp_format(sort) {
        floats.insert(name, format);
    }
    true
}

fn source_name(term: &SExpr) -> Option<&str> {
    term.atom().map(|name| name.trim_matches('|'))
}

fn rounding_mode(name: &str) -> bool {
    matches!(
        name,
        "RNE"
            | "RNA"
            | "RTP"
            | "RTN"
            | "RTZ"
            | "roundNearestTiesToEven"
            | "roundNearestTiesToAway"
            | "roundTowardPositive"
            | "roundTowardNegative"
            | "roundTowardZero"
    )
}

fn fp_format(sort: &SExpr) -> Option<(u32, u32)> {
    match sort.atom() {
        Some("Float16") => Some((5, 11)),
        Some("Float32") => Some((8, 24)),
        Some("Float64") => Some((11, 53)),
        Some("Float128") => Some((15, 113)),
        _ => {
            let [marker, constructor, exp, sig] = sort.list()? else {
                return None;
            };
            if marker.atom()? != "_" || constructor.atom()? != "FloatingPoint" {
                return None;
            }
            checked_fp_format(exp, sig)
        }
    }
}

fn checked_fp_format(exp: &SExpr, sig: &SExpr) -> Option<(u32, u32)> {
    let exp = decimal_index(exp)?;
    let sig = decimal_index(sig)?;
    (exp > 1 && sig > 1 && exp.checked_add(sig)? <= 128).then_some((exp, sig))
}

/// abs clears the sign of finite values, infinity and signed zero. NaN
/// also cannot satisfy the sign predicate.
fn has_negative_absolute_value(term: &SExpr, floats: &FloatNames<'_>) -> bool {
    let Some([head, body]) = term.list() else {
        return false;
    };
    let Some([abs, operand]) = body.list() else {
        return false;
    };
    let mut value = operand;
    if head.atom() != Some("fp.isNegative") || abs.atom() != Some("fp.abs") {
        return false;
    }
    while let Some([head, operand]) = value.list() {
        if !matches!(head.atom(), Some("fp.neg" | "fp.abs")) {
            return false;
        }
        value = operand;
    }
    source_name(value).is_some_and(|name| floats.contains_key(name))
}

fn rounded_definition<'a>(term: &'a SExpr, floats: &FloatNames<'_>) -> Option<(&'a str, &'a str)> {
    let [head, left, right] = term.list()? else {
        return None;
    };
    if head.atom()? != "=" {
        return None;
    }
    let oriented = |result: &'a SExpr, expression: &'a SExpr| {
        let result = source_name(result)?;
        let [op, mode, value] = expression.list()? else {
            return None;
        };
        if op.atom()? != "fp.roundToIntegral" || !rounding_mode(mode.atom()?) {
            return None;
        }
        let value = source_name(value)?;
        (floats.get(value)? == floats.get(result)?).then_some((value, result))
    };
    oriented(left, right).or_else(|| oriented(right, left))
}

fn unequal_float_names<'a>(term: &'a SExpr, floats: &FloatNames<'_>) -> Option<(&'a str, &'a str)> {
    let [negate, equality] = term.list()? else {
        return None;
    };
    let [equals, left, right] = equality.list()? else {
        return None;
    };
    if negate.atom()? != "not" || equals.atom()? != "=" {
        return None;
    }
    let left = source_name(left)?;
    let right = source_name(right)?;
    (floats.get(left)? == floats.get(right)?).then_some((left, right))
}

/// Equal finite nonzero magnitudes with opposite signs sum exactly to zero.
/// `RoundTowardNegative` gives the exact zero a negative sign.
fn has_exact_cancellation_sign_conflict(term: &SExpr) -> bool {
    let Some([negation, predicate]) = term.list() else {
        return false;
    };
    let Some([negative, sum]) = predicate.list() else {
        return false;
    };
    let Some([add, mode, left, right]) = sum.list() else {
        return false;
    };
    if negation.atom() != Some("not")
        || negative.atom() != Some("fp.isNegative")
        || add.atom() != Some("fp.add")
        || !matches!(mode.atom(), Some("RTN" | "roundTowardNegative"))
    {
        return false;
    }
    let Some((left_format, left)) = reinterpreted_fp_literal(left) else {
        return false;
    };
    let Some((right_format, right)) = reinterpreted_fp_literal(right) else {
        return false;
    };
    if left_format != right_format {
        return false;
    }
    let (exp, sig) = left_format;
    let sign = 1u128 << (exp + sig - 1);
    let magnitude = left & (sign - 1);
    let exponent_max = (1u128 << exp) - 1;
    left ^ right == sign && magnitude != 0 && (magnitude >> (sig - 1)) != exponent_max
}

/// The one-operand indexed `to_fp` form reinterprets a bit-vector of the
/// exact format width. No numeric conversion or rounding is involved.
fn reinterpreted_fp_literal(term: &SExpr) -> Option<((u32, u32), u128)> {
    let [operator, word] = term.list()? else {
        return None;
    };
    let [index, name, exp, sig] = operator.list()? else {
        return None;
    };
    if index.atom()? != "_" || name.atom()? != "to_fp" {
        return None;
    }
    let (exp, sig) = checked_fp_format(exp, sig)?;
    let (value, width) = literal_word(word)?;
    (width == exp + sig && (width == 128 || value < (1u128 << width)))
        .then_some(((exp, sig), value))
}

fn literal_word(term: &SExpr) -> Option<(u128, u32)> {
    if let Some(atom) = term.atom() {
        if let Some(bits) = atom.strip_prefix("#b") {
            if !bits.bytes().all(|bit| matches!(bit, b'0' | b'1')) {
                return None;
            }
            return Some((
                u128::from_str_radix(bits, 2).ok()?,
                u32::try_from(bits.len()).ok()?,
            ));
        }
        let digits = atom.strip_prefix("#x")?;
        if !digits.bytes().all(|digit| digit.is_ascii_hexdigit()) {
            return None;
        }
        return Some((
            u128::from_str_radix(digits, 16).ok()?,
            u32::try_from(digits.len()).ok()?.checked_mul(4)?,
        ));
    }
    let [index, value, width] = term.list()? else {
        return None;
    };
    if index.atom()? != "_" {
        return None;
    }
    let digits = value.atom()?.strip_prefix("bv")?;
    if !digits.bytes().all(|digit| digit.is_ascii_digit()) {
        return None;
    }
    Some((digits.parse().ok()?, decimal_index(width)?))
}

fn decimal_index(term: &SExpr) -> Option<u32> {
    let digits = term.atom()?;
    if !digits.bytes().all(|digit| digit.is_ascii_digit()) {
        return None;
    }
    digits.parse().ok()
}
