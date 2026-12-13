//! Source-level FP refutations whose rules do not depend on BV translation.

use std::collections::HashSet;

use axeyum_smtlib::SExpr;

/// A declared floating-point term remains floating-point under the two sign
/// operations. SMT-LIB `fp.abs` maps every non-NaN value, including negative
/// zero and negative infinity, to a nonnegative value. The sign predicate is
/// false on NaN. An asserted negative absolute value is therefore impossible.
pub(crate) fn refutes_negative_absolute_value(commands: &[SExpr]) -> bool {
    let mut names = HashSet::new();
    let mut floats = HashSet::new();
    let mut contradiction = false;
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
                contradiction |= has_negative_absolute_value(term, &floats);
            }
            _ => return false,
        }
    }
    contradiction
}

fn bind_constant<'a>(
    name: &'a SExpr,
    sort: &SExpr,
    names: &mut HashSet<&'a str>,
    floats: &mut HashSet<&'a str>,
) -> bool {
    let Some(name) = name.atom().map(|name| name.trim_matches('|')) else {
        return false;
    };
    if matches!(name, "fp.abs" | "fp.neg" | "fp.isNegative" | "and") || !names.insert(name) {
        return false;
    }
    if fp_format(sort).is_some() {
        floats.insert(name);
    }
    true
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

fn has_negative_absolute_value(term: &SExpr, floats: &HashSet<&str>) -> bool {
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        match term.list() {
            Some([head, parts @ ..]) if head.atom() == Some("and") => {
                pending.extend(parts);
            }
            Some([head, body]) if head.atom() == Some("fp.isNegative") => {
                if let Some([abs, value]) = body.list()
                    && abs.atom() == Some("fp.abs")
                    && declared_fp_leaf(value, floats)
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn declared_fp_leaf(mut term: &SExpr, floats: &HashSet<&str>) -> bool {
    while let Some([head, operand]) = term.list() {
        if !matches!(head.atom(), Some("fp.neg" | "fp.abs")) {
            return false;
        }
        term = operand;
    }
    term.atom()
        .is_some_and(|name| floats.contains(name.trim_matches('|')))
}
