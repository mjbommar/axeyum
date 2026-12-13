//! Source-level FP refutations whose rules do not depend on BV translation.

use std::collections::{HashMap, HashSet};

use axeyum_smtlib::SExpr;

#[derive(Clone, Copy)]
pub(crate) enum SourceFpRule {
    NegativeAbs,
    IntegralIdempotence,
}

impl SourceFpRule {
    pub(crate) fn token(self) -> &'static str {
        match self {
            Self::NegativeAbs => "fp.abs",
            Self::IntegralIdempotence => "fp.roundToIntegral",
        }
    }
}

pub(crate) fn refutes(commands: &[SExpr], rule: SourceFpRule) -> bool {
    let mut names = HashSet::new();
    let mut floats = HashMap::new();
    let mut negative_abs = false;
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
                            negative_abs |= has_negative_absolute_value(term, &floats);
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
        SourceFpRule::NegativeAbs => negative_abs,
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
        "fp.abs" | "fp.neg" | "fp.isNegative" | "fp.roundToIntegral" | "and" | "not" | "="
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
            let exp = exp.atom()?.parse::<u32>().ok()?;
            let sig = sig.atom()?.parse::<u32>().ok()?;
            (exp > 1 && sig > 1 && exp.checked_add(sig)? <= 128).then_some((exp, sig))
        }
    }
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
