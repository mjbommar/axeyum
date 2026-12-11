//! Machine-root computations with conversion and native work under one allowance.
use super::{Constant, Expr, Failure, Fraction, UnaryFunc, encode_variable, resources};
use axeyum_arith::big::ToPrimitive;
use axeyum_cas::{CasExpr, PolynomialLimit, sturm_admitted as native};
use axeyum_ir::Rational;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

#[derive(Debug, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
pub(super) struct Limits {
    max_degree: u32,
    max_work: String,
    max_coefficients: String,
    max_intervals: String,
    max_iterations: String,
    max_output_bytes: u32,
}
impl Default for Limits {
    fn default() -> Self {
        let n = native::RootLimits::default();
        Self {
            max_degree: n.max_degree,
            max_work: n.max_work.to_string(),
            max_coefficients: n.max_coefficients.to_string(),
            max_intervals: n.max_intervals.to_string(),
            max_iterations: n.max_iterations.to_string(),
            max_output_bytes: 4 * 1024 * 1024,
        }
    }
}
impl Limits {
    fn native(&self, outer: &resources::Limits) -> Result<native::RootLimits, Failure> {
        let parse = |s: &str| {
            s.parse::<u64>()
                .map_err(|_| Failure::Error("root limits require u64 decimal strings".into()))
        };
        Ok(native::RootLimits {
            polynomial: outer.polynomial()?,
            max_degree: self.max_degree,
            max_work: parse(&self.max_work)?,
            max_coefficients: parse(&self.max_coefficients)?,
            max_intervals: parse(&self.max_intervals)?,
            max_iterations: parse(&self.max_iterations)?,
        })
    }
}
#[derive(Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum Input {
    Expression { expr: Expr, var: String },
    Coefficients { values: Vec<Fraction> },
}
#[derive(Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum Operation {
    Count { lower: Fraction, upper: Fraction },
    Isolate {},
    Approximate { width: Fraction },
}
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Request {
    input: Input,
    operation: Operation,
    #[serde(default)]
    limits: Limits,
}
fn failure(error: native::RootError) -> Failure {
    use native::{RootError as E, RootLimit as L};
    Failure::Resource(match error {
        E::WideInput => "cas_root_wide_input",
        E::Limit(L::Degree) => "cas_root_degree_budget",
        E::Limit(L::Work) => "cas_root_work_budget",
        E::Limit(L::Coefficients) => "cas_root_coefficient_budget",
        E::Limit(L::Intervals) => "cas_root_interval_budget",
        E::Limit(L::Iterations) => "cas_root_iteration_budget",
        E::Limit(L::AddressSpace) => "cas_root_address_space",
        E::NormalizationLimited(PolynomialLimit::Nodes) => "cas_root_normalization_nodes",
        E::NormalizationLimited(PolynomialLimit::Depth) => "cas_root_normalization_depth",
        E::NormalizationLimited(PolynomialLimit::Terms) => "cas_root_normalization_terms",
        E::NormalizationLimited(PolynomialLimit::TermWork) => "cas_root_normalization_work",
        E::NormalizationLimited(PolynomialLimit::CloneBytes) => "cas_root_payload_budget",
        E::NormalizationDeclined => "cas_root_normalization_declined",
        E::NotUnivariate => "cas_root_not_univariate",
        E::Arithmetic => "cas_root_machine_arithmetic_declined",
        E::InfiniteRoots => "cas_root_infinite_roots",
        E::NonPositiveWidth => "cas_root_nonpositive_width",
        E::InconsistentCounts => "cas_root_inconsistent_counts",
    })
}
fn charge(b: &mut native::RootBudget, work: usize, bytes: usize) -> Result<(), Failure> {
    if bytes > isize::MAX as usize {
        return Err(Failure::Resource("cas_root_address_space"));
    }
    b.admit_conversion(
        u64::try_from(work).map_err(|_| Failure::Resource("cas_root_work_budget"))?,
        u64::try_from(bytes).map_err(|_| Failure::Resource("cas_root_address_space"))?,
    )
    .map_err(failure)
}
fn machine_component(text: &str) -> Result<Option<i128>, Failure> {
    match text.parse::<i128>() {
        Ok(value) => Ok(Some(value)),
        Err(e)
            if matches!(
                e.kind(),
                std::num::IntErrorKind::PosOverflow | std::num::IntErrorKind::NegOverflow
            ) =>
        {
            let digits = text
                .strip_prefix('+')
                .or_else(|| text.strip_prefix('-'))
                .unwrap_or(text);
            if digits.is_empty() || !digits.bytes().all(|byte| byte.is_ascii_digit()) {
                return Err(Failure::Error("invalid root rational integer".into()));
            }
            Ok(None)
        }
        Err(_) => Err(Failure::Error("invalid root rational integer".into())),
    }
}
fn normalization_admission(
    f: &Fraction,
    b: &mut native::RootBudget,
    outer: &resources::Limits,
) -> Result<(), Failure> {
    let bits = |text: &str| -> Result<u64, Failure> {
        let digits = text
            .trim_start_matches(['+', '-'])
            .trim_start_matches('0')
            .len();
        u64::try_from(digits)
            .ok()
            .and_then(|n| n.checked_mul(4))
            .and_then(|n| n.checked_add(1))
            .ok_or(Failure::Resource("cas_root_literal_bit_budget"))
    };
    let n = bits(&f.numerator)?;
    let d = bits(&f.denominator)?;
    if n > u64::from(outer.max_estimated_bits) || d > u64::from(outer.max_estimated_bits) {
        return Err(Failure::Resource("cas_root_literal_bit_budget"));
    }
    let total = n
        .checked_add(d)
        .ok_or(Failure::Resource("cas_root_work_budget"))?;
    // Portable parse/reduction work estimate, not a heap/time guarantee.
    let work = total
        .checked_mul(total)
        .and_then(|v| v.checked_add(total))
        .ok_or(Failure::Resource("cas_root_work_budget"))?;
    let bytes = total
        .div_ceil(8)
        .checked_mul(16)
        .and_then(|v| v.checked_add(256))
        .ok_or(Failure::Resource("cas_root_address_space"))?;
    if bytes > isize::MAX as u64 {
        return Err(Failure::Resource("cas_root_address_space"));
    }
    b.admit_conversion(work, bytes).map_err(failure)?;
    Ok(())
}
fn fraction(
    f: Fraction,
    b: &mut native::RootBudget,
    outer: &resources::Limits,
) -> Result<Rational, Failure> {
    let length = f
        .numerator
        .len()
        .checked_add(f.denominator.len())
        .ok_or(Failure::Resource("cas_root_work_budget"))?;
    charge(
        b,
        length
            .checked_mul(4)
            .ok_or(Failure::Resource("cas_root_work_budget"))?,
        0,
    )?;
    resources::literal(&f.numerator, outer)?;
    resources::literal(&f.denominator, outer)?;
    let n = machine_component(&f.numerator)?;
    let d = machine_component(&f.denominator)?;
    if d == Some(0) {
        return Err("rational denominator must be nonzero".into());
    }
    if let (Some(n), Some(d)) = (n, d) {
        return Rational::checked_new(n, d)
            .ok_or(Failure::Resource("cas_root_machine_literal_declined"));
    }
    normalization_admission(&f, b, outer)?;
    let value = f.big()?;
    // Reduce first, then demote directly; never insert an unsupported root input in the pool.
    value
        .numer()
        .to_i128()
        .zip(value.denom().to_i128())
        .and_then(|(n, d)| Rational::checked_new(n, d))
        .ok_or(Failure::Resource("cas_root_machine_literal_declined"))
}
fn name(s: &str, b: &mut native::RootBudget) -> Result<String, Failure> {
    let length = s
        .len()
        .checked_mul(2)
        .and_then(|n| n.checked_add(super::VARIABLE_PREFIX.len()))
        .ok_or(Failure::Resource("cas_root_address_space"))?;
    charge(b, length, length)?;
    Ok(encode_variable(s))
}
fn expression(
    e: Expr,
    b: &mut native::RootBudget,
    outer: &resources::Limits,
    depth: u32,
    nodes: &mut u32,
) -> Result<CasExpr, Failure> {
    *nodes = nodes
        .checked_add(1)
        .ok_or(Failure::Resource("cas_root_conversion_nodes"))?;
    if *nodes > outer.max_evaluation_nodes {
        return Err(Failure::Resource("cas_root_conversion_nodes"));
    }
    if depth > outer.max_polynomial_depth {
        return Err(Failure::Resource("cas_root_conversion_depth"));
    }
    charge(b, 4, 192)?;
    let next = depth
        .checked_add(1)
        .ok_or(Failure::Resource("cas_root_conversion_depth"))?;
    let add = matches!(&e, Expr::Add { .. });
    Ok(match e {
        Expr::Rational {
            numerator,
            denominator,
        } => CasExpr::Const(fraction(
            Fraction {
                numerator,
                denominator,
            },
            b,
            outer,
        )?),
        Expr::Var { name: s } => CasExpr::Var(name(&s, b)?),
        Expr::NamedConstant { name } => match name {
            Constant::Pi => CasExpr::var("pi"),
            Constant::ImaginaryUnit => CasExpr::imaginary_unit(),
        },
        Expr::CanonicalAtom { .. } => {
            return Err("canonical atoms are certificate output, not input variables".into());
        }
        Expr::Add { args } | Expr::Mul { args } => {
            let bytes = args
                .len()
                .checked_mul(192)
                .ok_or(Failure::Resource("cas_root_address_space"))?;
            charge(b, args.len(), bytes)?;
            let args = args
                .into_iter()
                .map(|a| expression(a, b, outer, next, nodes))
                .collect::<Result<Vec<_>, _>>()?;
            if add {
                CasExpr::Add(args)
            } else {
                CasExpr::Mul(args)
            }
        }
        Expr::Neg { arg } => CasExpr::Neg(Box::new(expression(*arg, b, outer, next, nodes)?)),
        Expr::Div {
            numerator,
            denominator,
        } => CasExpr::Div(
            Box::new(expression(*numerator, b, outer, next, nodes)?),
            Box::new(expression(*denominator, b, outer, next, nodes)?),
        ),
        Expr::Pow { base, exponent } => CasExpr::Pow(
            Box::new(expression(*base, b, outer, next, nodes)?),
            exponent,
        ),
        Expr::Call { function, arg } => {
            let f = UnaryFunc::from(function);
            if matches!(f, UnaryFunc::NthRoot(n) if n < 2) {
                return Err("root degree must be at least two".into());
            }
            CasExpr::Unary(f, Box::new(expression(*arg, b, outer, next, nodes)?))
        }
    })
}
fn prepare(
    input: Input,
    b: &mut native::RootBudget,
    outer: &resources::Limits,
) -> Result<native::RootAnalysis, Failure> {
    match input {
        Input::Coefficients { values } => {
            b.admit_coefficients(values.len()).map_err(failure)?;
            let values = values
                .into_iter()
                .map(|f| fraction(f, b, outer))
                .collect::<Result<Vec<_>, _>>()?;
            native::RootAnalysis::from_coefficients(&values, b).map_err(failure)
        }
        Input::Expression { expr, var } => {
            let var = name(&var, b)?;
            let expr = expression(expr, b, outer, 0, &mut 0)?;
            native::RootAnalysis::from_expr(&expr, &var, b).map_err(failure)
        }
    }
}
fn output(b: &mut native::RootBudget, count: usize, limits: &Limits) -> Result<(), Failure> {
    // Two i128 rational endpoints plus JSON shape, with fixed response metadata.
    let bytes = count
        .checked_mul(256)
        .and_then(|n| n.checked_add(2048))
        .ok_or(Failure::Resource("cas_root_output_budget"))?;
    if bytes > limits.max_output_bytes as usize {
        return Err(Failure::Resource("cas_root_output_budget"));
    }
    charge(b, bytes, bytes)
}
fn result(
    mut analysis: native::RootAnalysis,
    op: Operation,
    b: &mut native::RootBudget,
    limits: &Limits,
    outer: &resources::Limits,
) -> Result<Value, Failure> {
    match op {
        Operation::Count { lower, upper } => {
            let lower = fraction(lower, b, outer)?;
            let upper = fraction(upper, b, outer)?;
            let count = analysis.count(lower, upper, b).map_err(failure)?;
            output(b, 1, limits)?;
            Ok(
                json!({"status":"computed","count":count,"interval":"(lower, upper]","multiplicity":"distinct"}),
            )
        }
        Operation::Isolate {} => {
            let intervals = analysis.isolate(b).map_err(failure)?;
            output(b, intervals.len(), limits)?;
            let intervals = intervals
                .into_iter()
                .map(|(l, u)| [Fraction::from(l), Fraction::from(u)])
                .collect::<Vec<_>>();
            Ok(
                json!({"status":"computed","value":intervals,"interval":"(lower, upper]","multiplicity":"distinct"}),
            )
        }
        Operation::Approximate { width } => {
            let width = fraction(width, b, outer)?;
            let roots = analysis.approximate(width, b).map_err(failure)?;
            output(b, roots.len(), limits)?;
            let roots = roots.into_iter().map(Fraction::from).collect::<Vec<_>>();
            Ok(
                json!({"status":"computed","roots":roots,"absolute_error_at_most":Fraction::from(width),"multiplicity":"distinct"}),
            )
        }
    }
}
pub(super) fn run(request: Request, outer: &resources::Limits) -> Result<Value, Failure> {
    let n = request.limits.native(outer)?;
    let limits = Limits {
        max_degree: n.max_degree,
        max_work: n.max_work.to_string(),
        max_coefficients: n.max_coefficients.to_string(),
        max_intervals: n.max_intervals.to_string(),
        max_iterations: n.max_iterations.to_string(),
        max_output_bytes: request.limits.max_output_bytes,
    };
    let mut b = native::RootBudget::new(n);
    let analysis = prepare(request.input, &mut b, outer)?;
    let mut v = result(analysis, request.operation, &mut b, &limits, outer)?;
    let u = b.usage();
    v["root_resource_limits"] = json!(limits);
    v["root_resource_usage"] = json!({"work":u.work.to_string(),"coefficients":u.coefficients.to_string(),"intervals":u.intervals.to_string(),"iterations":u.iterations.to_string(),"normalization_nodes":u.normalization_nodes,"normalization_term_work":u.normalization_term_work.to_string(),"clone_bytes":u.clone_bytes.to_string()});
    Ok(v)
}
pub(super) fn legacy(expr: Expr, var: &str, outer: &resources::Limits) -> Result<Value, Failure> {
    let limits = Limits::default();
    let mut b = native::RootBudget::new(limits.native(outer)?);
    charge(&mut b, var.len(), var.len())?;
    let expr = expression(expr, &mut b, outer, 0, &mut 0)?;
    let analysis = native::RootAnalysis::from_expr(&expr, var, &mut b).map_err(failure)?;
    result(analysis, Operation::Isolate {}, &mut b, &limits, outer)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn f(n: i128, d: i128) -> Value {
        json!({"numerator":n.to_string(),"denominator":d.to_string()})
    }
    fn expr() -> Value {
        json!({"kind":"add","args":[{"kind":"pow","base":{"kind":"var","name":"λ"},"exponent":2},{"kind":"rational","numerator":"-2","denominator":"1"}]})
    }
    fn input() -> Value {
        json!({"kind":"expression","expr":expr(),"var":"λ"})
    }
    fn request(input: Value, op: Value, limits: Value) -> Value {
        json!({"op":"root_analysis","request":{"input":input,"operation":op,"limits":limits}})
    }
    fn call(r: &Value) -> Value {
        serde_json::from_str(&super::super::cas_json(&r.to_string())).unwrap()
    }
    #[test]
    fn native_root_expression_coefficients_and_legacy_isolation_agree() {
        let op = json!({"kind":"count","lower":f(-2,1),"upper":f(2,1)});
        let a = call(&request(input(), op.clone(), json!({})));
        let b = call(&request(
            json!({"kind":"coefficients","values":[f(-2,1),f(0,1),f(1,1)]}),
            op,
            json!({}),
        ));
        assert_eq!(a["status"], "computed");
        assert_eq!(a["count"], 2);
        assert_eq!(a["count"], b["count"]);
        assert!(
            a["root_resource_usage"]["work"]
                .as_str()
                .unwrap()
                .parse::<u64>()
                .unwrap()
                > 0
        );
        let a = call(&request(input(), json!({"kind":"isolate"}), json!({})));
        let b = call(&json!({"op":"real_root_intervals","expr":expr(),"var":"λ"}));
        assert_eq!(a["status"], "computed");
        assert_eq!(a["value"].as_array().unwrap().len(), 2);
        assert_eq!(a["value"], b["value"]);
        assert_eq!(a["interval"], "(lower, upper]");
    }
    #[test]
    fn native_root_approximation_checks_positive_width_and_reports_scope() {
        let a = call(&request(
            input(),
            json!({"kind":"approximate","width":f(1,100)}),
            json!({}),
        ));
        assert_eq!(a["status"], "computed");
        assert_eq!(a["roots"].as_array().unwrap().len(), 2);
        assert_eq!(a["absolute_error_at_most"], f(1, 100));
        assert_eq!(a["multiplicity"], "distinct");
        let b = call(&request(
            input(),
            json!({"kind":"approximate","width":f(0,1)}),
            json!({}),
        ));
        assert_eq!(b["reason"], "cas_root_nonpositive_width");
        assert!(b.get("roots").is_none());
    }
    #[test]
    fn native_root_refusals_do_not_publish_partial_results() {
        for (limits, reason) in [
            (json!({"max_degree":1}), "cas_root_degree_budget"),
            (json!({"max_work":"0"}), "cas_root_work_budget"),
            (
                json!({"max_coefficients":"0"}),
                "cas_root_coefficient_budget",
            ),
            (json!({"max_intervals":"0"}), "cas_root_interval_budget"),
            (json!({"max_iterations":"0"}), "cas_root_iteration_budget"),
            (json!({"max_output_bytes":0}), "cas_root_output_budget"),
        ] {
            let v = call(&request(input(), json!({"kind":"isolate"}), limits));
            assert_eq!(v["status"], "unknown", "{v}");
            assert_eq!(v["reason"], reason, "{v}");
            assert!(v.get("value").is_none());
            assert!(v.get("roots").is_none());
        }
        assert_eq!(
            call(&request(input(), json!({"kind":"isolate"}), json!({})))["status"],
            "computed"
        );
    }
    #[test]
    fn reducible_components_preserve_machine_value_with_bounded_normalization() {
        let scale = super::super::BigInt::from(1u32) << 128usize;
        let mut scaled = expr();
        scaled["args"][1]["numerator"] =
            json!((-super::super::BigInt::from(2u32) * &scale).to_string());
        scaled["args"][1]["denominator"] = json!(scale.to_string());
        let input = json!({"kind":"expression","expr":scaled,"var":"λ"});
        let req = request(input.clone(), json!({"kind":"isolate"}), json!({}));
        let positive = call(&req);
        assert_eq!(positive["status"], "computed", "{positive}");
        assert_eq!(positive["value"].as_array().unwrap().len(), 2);
        let canonical = call(&request(
            self::input(),
            json!({"kind":"isolate"}),
            json!({"max_work":"10000"}),
        ));
        assert_eq!(canonical["status"], "computed", "{canonical}");
        let capped = call(&request(
            input,
            json!({"kind":"isolate"}),
            json!({"max_work":"10000"}),
        ));
        assert_eq!(capped["reason"], "cas_root_work_budget", "{capped}");
        let bits: Value = serde_json::from_str(&super::super::cas_json_with_limits(
            &req.to_string(),
            r#"{"max_estimated_bits":128}"#,
        ))
        .unwrap();
        assert_eq!(bits["reason"], "cas_root_literal_bit_budget", "{bits}");
        assert!(bits.get("value").is_none());
    }
    #[test]
    fn native_root_conversion_and_analysis_share_request_allowance() {
        let mut b = native::RootBudget::new(native::RootLimits {
            max_work: 5,
            max_coefficients: 2,
            ..native::RootLimits::default()
        });
        b.admit_conversion(3, 17).unwrap();
        assert_eq!(b.usage().work, 3);
        assert_eq!(b.usage().clone_bytes, 17);
        b.admit_coefficients(2).unwrap();
        assert_eq!(b.usage().work, 5);
        assert_eq!(b.usage().coefficients, 2);
        assert!(matches!(
            native::RootAnalysis::from_coefficients(&[Rational::integer(1)], &mut b),
            Err(native::RootError::Limit(native::RootLimit::Work))
        ));
        let mut limits = native::RootLimits::default();
        limits.polynomial.max_clone_bytes = 0;
        let mut b = native::RootBudget::new(limits);
        assert_eq!(
            b.admit_conversion(0, 1),
            Err(native::RootError::NormalizationLimited(
                PolynomialLimit::CloneBytes
            ))
        );
    }
    #[test]
    fn native_root_input_scope_and_scalar_errors_are_explicit() {
        let constant = json!({"kind":"coefficients","values":[f(3,1)]});
        let zero = json!({"kind":"coefficients","values":[]});
        let op = json!({"kind":"isolate"});
        assert_eq!(
            call(&request(constant, op.clone(), json!({})))["value"],
            json!([])
        );
        assert_eq!(
            call(&request(zero, op.clone(), json!({})))["reason"],
            "cas_root_infinite_roots"
        );
        let large = json!({"kind":"coefficients","values":[{"numerator":"340282366920938463463374607431768211456","denominator":"1"}]});
        assert_eq!(
            call(&request(large, op.clone(), json!({})))["reason"],
            "cas_root_machine_literal_declined"
        );
        let malformed =
            json!({"kind":"coefficients","values":[{"numerator":"abc","denominator":"1"}]});
        assert_eq!(
            call(&request(malformed, op.clone(), json!({})))["status"],
            "error"
        );
        let invalid = json!({"kind":"coefficients","values":[f(1,0)]});
        assert_eq!(call(&request(invalid, op, json!({})))["status"], "error");
    }
}
