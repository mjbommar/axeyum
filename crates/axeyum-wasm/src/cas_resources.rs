//! Admission estimates before calling the native exact evaluator.
use super::Failure;
use axeyum_cas::CasExpr;
use axeyum_ir::Rational;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[path = "cas_matrix_clone.rs"]
mod matrix_clone;
pub(super) use matrix_clone::Work as CloneWork;
pub(super) const MATRIX_ENTRY_CLONE_NODE_BYTES: u64 = matrix_clone::NODE_BYTES;

#[derive(Debug, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
pub(super) struct Limits {
    pub max_input_bytes: u32,
    pub max_literal_digits: u32,
    pub max_estimated_bits: u32,
    pub max_evaluation_nodes: u32,
    pub max_estimated_work_bits: String,
    pub max_matrix_entry_clone_bytes: String,
    pub max_polynomial_terms: u32,
    pub max_polynomial_depth: u32,
    pub max_polynomial_term_work: String,
    pub max_polynomial_clone_bytes: String,
}
impl Default for Limits {
    fn default() -> Self {
        let polynomial = axeyum_cas::PolynomialLimits::default();
        Self {
            max_input_bytes: 64 * 1024 * 1024,
            max_literal_digits: 315_000,
            max_estimated_bits: 1_048_576,
            max_evaluation_nodes: 100_000,
            max_estimated_work_bits: "67108864".into(),
            max_matrix_entry_clone_bytes: "67108864".into(),
            max_polynomial_terms: polynomial.max_terms,
            max_polynomial_depth: polynomial.max_depth,
            max_polynomial_term_work: polynomial.max_term_work.to_string(),
            max_polynomial_clone_bytes: polynomial.max_clone_bytes.to_string(),
        }
    }
}
impl Limits {
    pub(super) fn polynomial(&self) -> Result<axeyum_cas::PolynomialLimits, Failure> {
        let parse = |value: &str, field: &str| {
            value
                .parse::<u64>()
                .map_err(|_| Failure::Error(format!("{field} must be a u64 decimal string")))
        };
        Ok(axeyum_cas::PolynomialLimits {
            max_nodes: self.max_evaluation_nodes,
            max_depth: self.max_polynomial_depth,
            max_terms: self.max_polynomial_terms,
            max_term_work: parse(&self.max_polynomial_term_work, "max_polynomial_term_work")?,
            max_clone_bytes: parse(
                &self.max_polynomial_clone_bytes,
                "max_polynomial_clone_bytes",
            )?,
        })
    }
    pub(super) fn clone_bytes(&self) -> Result<u64, Failure> {
        self.max_matrix_entry_clone_bytes.parse().map_err(|_| {
            Failure::Error("max_matrix_entry_clone_bytes must be a u64 decimal string".into())
        })
    }
    pub(super) fn work_bits(&self) -> Result<u64, Failure> {
        self.max_estimated_work_bits.parse().map_err(|_| {
            Failure::Error("max_estimated_work_bits must be a u64 decimal string".into())
        })
    }
}
pub(super) fn normalize(expr: &CasExpr, limits: &Limits) -> Result<Option<CasExpr>, Failure> {
    use axeyum_cas::{PolynomialLimit, PolynomialNormalization};
    match axeyum_cas::normalize_with_limits(expr, limits.polynomial()?) {
        PolynomialNormalization::Normalized(poly) => Ok(Some(poly.to_expr())),
        PolynomialNormalization::Declined => Ok(None),
        PolynomialNormalization::Limited(limit) => Err(Failure::Resource(match limit {
            PolynomialLimit::Nodes => "cas_normalization_node_budget",
            PolynomialLimit::Depth => "cas_normalization_depth_budget",
            PolynomialLimit::Terms => "cas_normalization_term_budget",
            PolynomialLimit::TermWork => "cas_normalization_work_budget",
            PolynomialLimit::CloneBytes => "cas_normalization_clone_budget",
        })),
    }
}
pub(super) fn literal(value: &str, limits: &Limits) -> Result<(), Failure> {
    let significant = value.trim_start_matches(['+', '-']).trim_start_matches('0');
    if significant.len() > limits.max_literal_digits as usize {
        return Err(Failure::Resource("cas_integer_literal_digits"));
    }
    Ok(())
}
#[derive(Clone, Copy)]
struct Bound {
    numerator: u64,
    denominator: u64,
    small: Option<Rational>,
}
impl Bound {
    fn rational(r: Rational) -> Self {
        if r.is_big() {
            let big = r.to_big_rational();
            Self {
                numerator: big.numer().bits(),
                denominator: big.denom().bits(),
                small: None,
            }
        } else {
            Self {
                numerator: u64::from(128 - r.numerator().unsigned_abs().leading_zeros()),
                denominator: u64::from(128 - r.denominator().unsigned_abs().leading_zeros()),
                small: Some(r),
            }
        }
    }
    fn combine(self, other: Self, division: bool) -> Self {
        if let (Some(a), Some(b)) = (self.small, other.small) {
            let r = if division {
                a.checked_div(b)
            } else {
                a.checked_mul(b)
            };
            if let Some(r) = r {
                return Self::rational(r);
            }
        }
        // Multiplication by units preserves the other value's bit widths.
        if !division
            && other
                .small
                .is_some_and(|r| r == Rational::integer(1) || r == Rational::integer(-1))
        {
            return Self {
                small: None,
                ..self
            };
        }
        if self.small.is_some_and(Rational::is_zero) && !division {
            return Self::rational(Rational::zero());
        }
        if other.small.is_some_and(Rational::is_zero) && !division {
            return Self::rational(Rational::zero());
        }
        let (n, d) = if division {
            (other.denominator, other.numerator)
        } else {
            (other.numerator, other.denominator)
        };
        Self {
            numerator: self.numerator.saturating_add(n),
            denominator: self.denominator.saturating_add(d),
            small: None,
        }
    }
    fn add(self, other: Self) -> Self {
        if let (Some(a), Some(b)) = (self.small, other.small)
            && let Some(r) = a.checked_add(b)
        {
            return Self::rational(r);
        }
        Self {
            numerator: self
                .numerator
                .saturating_add(other.denominator)
                .max(other.numerator.saturating_add(self.denominator))
                .saturating_add(1),
            denominator: self.denominator.saturating_add(other.denominator),
            small: None,
        }
    }
}
fn small_power(mut base: Rational, mut exp: u32) -> Option<Rational> {
    let mut result = Rational::integer(1);
    while exp > 0 {
        if exp & 1 == 1 {
            result = result.checked_mul(base)?;
        }
        exp >>= 1;
        if exp > 0 {
            base = base.checked_mul(base)?;
        }
    }
    Some(result)
}
struct Admission<'a> {
    limits: &'a Limits,
    remaining: u32,
    work_remaining: u64,
    clone_remaining: u64,
}
impl Admission<'_> {
    fn clones(&mut self, bytes: u64) -> Result<(), Failure> {
        self.clone_remaining = self
            .clone_remaining
            .checked_sub(bytes)
            .ok_or_else(matrix_clone::exhausted)?;
        Ok(())
    }
    fn node(&mut self) -> Result<(), Failure> {
        self.nodes(1)
    }
    fn nodes(&mut self, count: u64) -> Result<(), Failure> {
        self.remaining = u64::from(self.remaining)
            .checked_sub(count)
            .and_then(|n| u32::try_from(n).ok())
            .ok_or(Failure::Resource("cas_evaluation_node_budget"))?;
        Ok(())
    }
    fn bound(&mut self, b: Bound) -> Result<Bound, Failure> {
        if b.numerator.max(b.denominator) > u64::from(self.limits.max_estimated_bits) {
            return Err(Failure::Resource("cas_evaluation_growth_budget"));
        }
        self.work_remaining = self
            .work_remaining
            .checked_sub(b.numerator.saturating_add(b.denominator))
            .ok_or(Failure::Resource("cas_evaluation_work_budget"))?;
        Ok(b)
    }
    fn expression(
        &mut self,
        e: &CasExpr,
        env: &BTreeMap<String, Rational>,
    ) -> Result<Option<Bound>, Failure> {
        self.node()?;
        let value = match e {
            CasExpr::Const(r) => Bound::rational(*r),
            CasExpr::Var(v) => {
                let Some(r) = env.get(v) else { return Ok(None) };
                Bound::rational(*r)
            }
            CasExpr::Unary(_, _) => return Ok(None),
            CasExpr::Neg(a) => {
                let Some(mut b) = self.expression(a, env)? else {
                    return Ok(None);
                };
                b.small = b.small.and_then(Rational::checked_neg);
                b
            }
            CasExpr::Add(args) | CasExpr::Mul(args) => {
                let add = matches!(e, CasExpr::Add(_));
                let mut acc = Bound::rational(Rational::integer(i128::from(!add)));
                for arg in args {
                    let Some(b) = self.expression(arg, env)? else {
                        return Ok(None);
                    };
                    acc = self.bound(if add {
                        acc.add(b)
                    } else {
                        acc.combine(b, false)
                    })?;
                }
                acc
            }
            CasExpr::Div(a, b) => {
                let Some(denom) = self.expression(b, env)? else {
                    return Ok(None);
                };
                if denom.small.is_some_and(Rational::is_zero) {
                    return Ok(None);
                }
                let Some(numer) = self.expression(a, env)? else {
                    return Ok(None);
                };
                numer.combine(denom, true)
            }
            CasExpr::Pow(a, exp) => {
                let Some(b) = self.expression(a, env)? else {
                    return Ok(None);
                };
                if let Some(r) = b.small.and_then(|r| small_power(r, *exp)) {
                    Bound::rational(r)
                } else {
                    let value = Bound {
                        numerator: b.numerator.saturating_mul(u64::from(*exp)),
                        denominator: b.denominator.saturating_mul(u64::from(*exp)),
                        small: None,
                    };
                    // Sum of repeated-squaring factor and accumulator widths is
                    // bounded by four times this conservative final estimate.
                    for _ in 0..3 {
                        self.bound(value)?;
                    }
                    value
                }
            }
        };
        self.bound(value).map(Some)
    }
}
pub(super) struct Evaluation<'a> {
    admission: Admission<'a>,
}
impl<'a> Evaluation<'a> {
    pub(super) fn new(limits: &'a Limits) -> Result<Self, Failure> {
        Ok(Self {
            admission: Admission {
                limits,
                remaining: limits.max_evaluation_nodes,
                work_remaining: limits.work_bits()?,
                clone_remaining: limits.clone_bytes()?,
            },
        })
    }
    pub(super) fn matrix_entry_clones(
        &mut self,
        matrix: &axeyum_cas::Matrix,
        work: CloneWork,
    ) -> Result<(), Failure> {
        self.admission.clones(matrix_clone::estimate(matrix, work)?)
    }
    /// Raw Laplace recursion visits: T(0)=T(1)=1, T(n)=1+n*T(n-1).
    /// This covers structural recursion, not symbolic canonicalization cost.
    pub(super) fn cofactor_expansion(
        &mut self,
        dimension: usize,
        copies: usize,
    ) -> Result<(), Failure> {
        let copies = u64::try_from(copies).unwrap_or(u64::MAX);
        if copies == 0 {
            return Ok(());
        }
        let per_copy = u64::from(self.admission.remaining) / copies;
        let mut visits = 1_u64;
        if visits > per_copy {
            return Err(Failure::Resource("cas_evaluation_node_budget"));
        }
        for size in 2..=dimension {
            visits = visits
                .saturating_mul(u64::try_from(size).unwrap_or(u64::MAX))
                .saturating_add(1);
            if visits > per_copy {
                return Err(Failure::Resource("cas_evaluation_node_budget"));
            }
        }
        self.admission.nodes(visits.saturating_mul(copies))
    }
    /// Native Matrix::pow multiplies linearly in the exponent. Charge each
    /// loop and a dot-product visit estimate without constructing any matrices.
    pub(super) fn symbolic_matrix_power(
        &mut self,
        size: usize,
        exponent: u32,
    ) -> Result<(), Failure> {
        let size = u64::try_from(size).unwrap_or(u64::MAX);
        let per_step = size
            .saturating_mul(size)
            .saturating_mul(size.saturating_mul(2).saturating_add(1))
            .saturating_add(1);
        self.admission
            .nodes(per_step.saturating_mul(u64::from(exponent)))
    }
    /// A repeated-squaring iteration is charged even for empty matrices.
    pub(super) fn matrix_power_step(&mut self) -> Result<(), Failure> {
        self.admission.node()
    }
    /// Admit fully constant dot products before native arithmetic. Symbolic
    /// products retain their existing route and are outside this estimate.
    pub(super) fn matrix_product(
        &mut self,
        left: &axeyum_cas::Matrix,
        right: &axeyum_cas::Matrix,
    ) -> Result<(), Failure> {
        if left.cols() != right.rows() {
            return Ok(());
        }
        let constant = |m: &axeyum_cas::Matrix| {
            (0..m.rows())
                .all(|r| (0..m.cols()).all(|c| matches!(m.get(r, c), Some(CasExpr::Const(_)))))
        };
        if !constant(left) || !constant(right) {
            return Ok(());
        }
        for row in 0..left.rows() {
            for col in 0..right.cols() {
                self.admission.node()?;
                let mut acc = self.admission.bound(Bound::rational(Rational::zero()))?;
                for inner in 0..left.cols() {
                    self.admission.node()?;
                    let Some(CasExpr::Const(a)) = left.get(row, inner) else {
                        unreachable!()
                    };
                    let Some(CasExpr::Const(b)) = right.get(inner, col) else {
                        unreachable!()
                    };
                    let product = self
                        .admission
                        .bound(Bound::rational(*a).combine(Bound::rational(*b), false))?;
                    self.admission.node()?;
                    acc = self.admission.bound(acc.add(product))?;
                }
            }
        }
        Ok(())
    }
    pub(super) fn evaluate(
        &mut self,
        expr: &CasExpr,
        env: &BTreeMap<String, Rational>,
    ) -> Result<Option<Rational>, Failure> {
        if self.admission.expression(expr, env)?.is_none() {
            return Ok(None);
        }
        Ok(expr.eval_wide(env))
    }
}
pub(super) fn evaluate(
    expr: &CasExpr,
    env: &BTreeMap<String, Rational>,
    limits: &Limits,
) -> Result<Option<Rational>, Failure> {
    Evaluation::new(limits)?.evaluate(expr, env)
}

#[cfg(test)]
mod tests {
    use axeyum_arith::big::BigInt;
    use serde_json::{Value, json};
    fn rational(n: &str) -> Value {
        json!({"kind":"rational","numerator":n,"denominator":"1"})
    }
    fn limited(request: Value, limits: Value) -> Value {
        serde_json::from_str(&crate::cas_json_with_limits(
            &request.to_string(),
            &limits.to_string(),
        ))
        .unwrap()
    }
    fn power() -> Value {
        json!({"kind":"pow","base":rational("2"),"exponent":256})
    }
    #[test]
    fn polynomial_work_admission_and_effective_profile_replay() {
        let expr = json!({"kind":"mul","args":(0..6).map(|i| json!({"kind":"add","args":[{"kind":"var","name":format!("x{i}")},rational("1")]})).collect::<Vec<_>>()});
        let request = json!({"op":"normalize","expr":expr});
        assert_eq!(
            limited(request.clone(), json!({"max_polynomial_term_work":"32"}))["reason"],
            "cas_normalization_work_budget"
        );
        let admitted = limited(request.clone(), json!({}));
        assert_eq!(admitted["status"], "computed");
        assert_eq!(
            limited(request, admitted["resource_limits"].clone())["expr"],
            admitted["expr"]
        );
        let bindings = serde_json::Map::from_iter(
            (0..6).map(|i| (format!("x{i}"), json!({"numerator":"1","denominator":"1"}))),
        );
        assert_eq!(
            limited(
                json!({"op":"eval","expr":admitted["expr"],"bindings":bindings}),
                json!({})
            )["value"]["numerator"],
            "64"
        );
    }
    #[test]
    fn polynomial_terms_nodes_depth_and_bytes_have_positive_controls() {
        let expr = json!({"kind":"pow","base":{"kind":"add","args":[{"kind":"var","name":"x"},{"kind":"var","name":"y"}]},"exponent":10});
        let request = json!({"op":"normalize","expr":expr});
        assert_eq!(
            limited(request.clone(), json!({"max_polynomial_terms":10}))["reason"],
            "cas_normalization_term_budget"
        );
        assert_eq!(
            limited(request.clone(), json!({"max_evaluation_nodes":3}))["reason"],
            "cas_normalization_node_budget"
        );
        assert_eq!(
            limited(request.clone(), json!({"max_polynomial_depth":1}))["reason"],
            "cas_normalization_depth_budget"
        );
        assert_eq!(
            limited(
                request,
                json!({"max_polynomial_terms":11,"max_evaluation_nodes":4,"max_polynomial_depth":2})
            )["status"],
            "computed"
        );
        let variable = json!({"op":"normalize","expr":{"kind":"var","name":"λ".repeat(100)}});
        assert_eq!(
            limited(variable.clone(), json!({"max_polynomial_clone_bytes":"1"}))["reason"],
            "cas_normalization_clone_budget"
        );
        assert_eq!(
            limited(variable, json!({"max_polynomial_clone_bytes":"10000"}))["expr"]["name"],
            "λ".repeat(100)
        );
        let bad: Value = serde_json::from_str(&crate::cas_json_with_limits(
            "not JSON",
            r#"{"max_polynomial_term_work":"bad"}"#,
        ))
        .unwrap();
        assert_eq!(
            bad["detail"],
            "max_polynomial_term_work must be a u64 decimal string"
        );
    }
    #[test]
    fn polynomial_normalization_preserves_large_degree_and_native_declines() {
        let expr = json!({"kind":"pow","base":{"kind":"add","args":[{"kind":"var","name":"x"},{"kind":"var","name":"y"}]},"exponent":100});
        let result = limited(
            json!({"op":"normalize","expr":expr}),
            json!({"max_polynomial_terms":101}),
        );
        assert_eq!(result["expr"]["args"].as_array().unwrap().len(), 101);
        let expr = json!({"kind":"pow","base":{"kind":"var","name":"x"},"exponent":u32::MAX});
        assert_eq!(
            limited(json!({"op":"normalize","expr":expr}), json!({}))["expr"],
            expr
        );
        let undefined =
            json!({"kind":"div","numerator":{"kind":"var","name":"x"},"denominator":rational("0")});
        let r = limited(
            json!({"op":"normalize","expr":undefined}),
            json!({"max_evaluation_nodes":0}),
        );
        assert_eq!(r["status"], "unknown");
        assert_eq!(r["reason"], Value::Null);
    }

    #[test]
    fn byte_admission_precedes_request_decode_and_counts_utf8() {
        let r: Value = serde_json::from_str(&crate::cas_json_with_limits(
            "not JSON",
            r#"{"max_input_bytes":0}"#,
        ))
        .unwrap();
        assert_eq!(r["reason"], "cas_input_byte_budget");
        let request=json!({"op":"eval","expr":{"kind":"var","name":"π"},"bindings":{"π":{"numerator":"7","denominator":"1"}}}).to_string();
        let denied: Value = serde_json::from_str(&crate::cas_json_with_limits(
            &request,
            &json!({"max_input_bytes":request.len()-1}).to_string(),
        ))
        .unwrap();
        assert_eq!(denied["reason"], "cas_input_byte_budget");
        let admitted: Value = serde_json::from_str(&crate::cas_json_with_limits(
            &request,
            &json!({"max_input_bytes":request.len()}).to_string(),
        ))
        .unwrap();
        assert_eq!(admitted["value"]["numerator"], "7");
        assert_eq!(
            admitted["resource_limits"]["max_input_bytes"],
            request.len()
        );
        let config: Value =
            serde_json::from_str(&crate::cas_json_with_limits("{}", &" ".repeat(8193))).unwrap();
        assert_eq!(config["reason"], "cas_limits_byte_budget");
        assert_eq!(
            limited(
                json!({"op":"capabilities"}),
                json!({"max_estimated_work_bits":"bad"})
            )["status"],
            "error"
        );
    }
    #[test]
    fn growth_admission_declines_safe_counterexample_before_native_work() {
        let request = json!({"op":"eval","expr":power(),"bindings":{}});
        assert_eq!(
            limited(request.clone(), json!({"max_estimated_bits":128}))["reason"],
            "cas_evaluation_growth_budget"
        );
        assert_eq!(
            limited(request, json!({"max_estimated_bits":512}))["value"]["numerator"],
            (BigInt::from(1) << 256_u32).to_string()
        );
        let matrix = json!({"rows":1,"cols":1,"data":[power()]});
        assert_eq!(
            limited(
                json!({"op":"matrix","request":{"operation":{"op":"inverse","input":matrix}}}),
                json!({"max_estimated_bits":128})
            )["reason"],
            "cas_evaluation_growth_budget"
        );
    }
    #[test]
    fn cumulative_work_admission_limits_intermediate_volume() {
        let request = json!({"op":"eval","expr":{"kind":"add","args":[rational("2"),rational("3")]},"bindings":{}});
        assert_eq!(
            limited(request.clone(), json!({"max_estimated_work_bits":"1"}))["reason"],
            "cas_evaluation_work_budget"
        );
        assert_eq!(
            limited(request, json!({"max_estimated_work_bits":"100"}))["value"]["numerator"],
            "5"
        );
    }
    #[test]
    fn literal_and_node_admission_have_positive_controls() {
        let request = json!({"op":"eval","expr":rational("000123"),"bindings":{}});
        assert_eq!(
            limited(request.clone(), json!({"max_literal_digits":2}))["reason"],
            "cas_integer_literal_digits"
        );
        assert_eq!(
            limited(request, json!({"max_literal_digits":3}))["value"]["numerator"],
            "123"
        );
        assert_eq!(
            limited(
                json!({"op":"integer_gcd","left":"123","right":"0"}),
                json!({"max_literal_digits":2})
            )["reason"],
            "cas_integer_literal_digits"
        );
        assert_eq!(
            limited(
                json!({"op":"eval","expr":rational("2"),"bindings":{}}),
                json!({"max_evaluation_nodes":0})
            )["reason"],
            "cas_evaluation_node_budget"
        );
    }
    #[test]
    fn native_identity_and_undefined_semantics_are_preserved() {
        let p = json!({"kind":"pow","base":rational("-1"),"exponent":u32::MAX});
        assert_eq!(
            limited(json!({"op":"eval","expr":p,"bindings":{}}), json!({}))["value"]["numerator"],
            "-1"
        );
        let p = json!({"kind":"pow","base":rational("0"),"exponent":0});
        assert_eq!(
            limited(json!({"op":"eval","expr":p,"bindings":{}}), json!({}))["value"]["numerator"],
            "1"
        );
        let p = json!({"kind":"div","numerator":power(),"denominator":rational("0")});
        assert_eq!(
            limited(json!({"op":"eval","expr":p,"bindings":{}}), json!({}))["status"],
            "unknown"
        );
    }
    #[test]
    fn numeric_matrix_inputs_share_one_admission_context() {
        let left = json!({"rows":2,"cols":1,"data":[rational("2"),rational("3")]});
        let right = json!({"rows":1,"cols":1,"data":[rational("1")]});
        let request =
            json!({"op":"matrix","request":{"operation":{"op":"mul","left":left,"right":right}}});
        assert_eq!(
            limited(request.clone(), json!({"max_evaluation_nodes":2}))["reason"],
            "cas_evaluation_node_budget"
        );
        assert_eq!(
            limited(request.clone(), json!({"max_estimated_work_bits":"7"}))["reason"],
            "cas_evaluation_work_budget"
        );
        assert_eq!(
            limited(
                request,
                json!({"max_evaluation_nodes":9,"max_estimated_work_bits":"22"})
            )["status"],
            "computed"
        );
    }
}
