//! Direct exact native statistics; no symbolic normalization or copied formulas.
use super::{Failure, Fraction, resources};
use axeyum_cas::stats;
use axeyum_ir::Rational;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

#[derive(Debug, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
struct Limits {
    max_values: u32,
    max_component_bits: u32,
    max_estimated_work_bits: String,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            max_values: 100_000,
            max_component_bits: 1_048_576,
            max_estimated_work_bits: "67108864".into(),
        }
    }
}
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Request {
    #[serde(default)]
    limits: Limits,
    operation: Operation,
}
macro_rules! operations {
    ($( $name:ident => $wire:literal { $( $field:ident : $ty:ty ),* } ),* $(,)?) => {
        #[derive(Debug, Deserialize)]
        #[serde(tag = "op", deny_unknown_fields)]
        enum Operation { $( #[serde(rename=$wire)] $name { $( $field: $ty ),* } ),* }
        const OPERATIONS: &[&str] = &[ $( $wire ),* ];
    };
}
operations! {
    Capabilities => "capabilities" {},
    Mean => "mean" { input: Vec<Fraction> },
    Median => "median" { input: Vec<Fraction> },
    Mode => "mode" { input: Vec<Fraction> },
    Variance => "variance" { input: Vec<Fraction> },
    SampleVariance => "sample_variance" { input: Vec<Fraction> },
    Covariance => "covariance" { xs: Vec<Fraction>, ys: Vec<Fraction> },
}
fn exceeded() -> Failure {
    Failure::Resource("statistics_work_budget")
}
fn add(a: u64, b: u64) -> Result<u64, Failure> {
    a.checked_add(b).ok_or_else(exceeded)
}
fn mul(a: u64, b: u64) -> Result<u64, Failure> {
    a.checked_mul(b).ok_or_else(exceeded)
}
fn admit(
    operation: &Operation,
    limits: &Limits,
    global: &resources::Limits,
) -> Result<(), Failure> {
    let work_limit = limits
        .max_estimated_work_bits
        .parse::<u64>()
        .map_err(|_| "max_estimated_work_bits must be a u64 decimal string")?;
    let datasets = match operation {
        Operation::Capabilities {} => vec![],
        Operation::Mean { input }
        | Operation::Median { input }
        | Operation::Mode { input }
        | Operation::Variance { input }
        | Operation::SampleVariance { input } => vec![input.as_slice()],
        Operation::Covariance { xs, ys } => vec![xs.as_slice(), ys.as_slice()],
    };
    let count = datasets
        .iter()
        .try_fold(0_u64, |n, data| add(n, data.len() as u64))?;
    if count > u64::from(limits.max_values) {
        return Err(Failure::Resource("statistics_value_budget"));
    }
    let mut width = 0;
    let mut text_bytes = 0;
    for value in datasets.iter().flat_map(|data| data.iter()) {
        for component in [&value.numerator, &value.denominator] {
            resources::literal(component, global)?;
            text_bytes = add(text_bytes, component.len() as u64)?;
            let digits = component
                .trim_start_matches(['+', '-'])
                .trim_start_matches('0')
                .len() as u64;
            // 3.322 > log2(10): upper bound before BigInt parsing/reduction.
            let bits = (add(mul(digits, 3322)?, 999)? / 1000).max(1);
            if bits > u64::from(limits.max_component_bits) {
                return Err(Failure::Resource("statistics_component_bit_budget"));
            }
            width = width.max(bits);
        }
    }
    let factor = match operation {
        Operation::Capabilities {} => 0,
        Operation::Mean { .. } => 8,
        Operation::Median { .. } | Operation::Mode { .. } => {
            let log = u64::from(64 - count.saturating_sub(1).leading_zeros());
            add(6, mul(2, log)?)?
        }
        Operation::Variance { .. }
        | Operation::SampleVariance { .. }
        | Operation::Covariance { .. } => 16,
    };
    // Nominal component/temporary bit volume, not comparisons, gcd steps or CPU.
    let work = add(
        mul(mul(count, factor)?, add(mul(4, width)?, 4)?)?,
        mul(4, text_bytes)?,
    )?;
    if work > work_limit {
        return Err(exceeded());
    }
    Ok(())
}
fn decode(input: Vec<Fraction>, limits: &resources::Limits) -> Result<Vec<Rational>, Failure> {
    input
        .into_iter()
        .map(|value| value.native_limited(limits))
        .collect()
}
fn scalar(value: Option<Rational>, undefined: bool) -> Value {
    value.map_or_else(
        || json!({"status":"unknown", "reason":if undefined {"statistics_undefined"} else {"statistics_native_arithmetic_decline"}}),
        |value| json!({"status":"computed", "value":Fraction::from(value)}),
    )
}
fn execute(operation: Operation, limits: &resources::Limits) -> Result<Value, Failure> {
    Ok(match operation {
        Operation::Capabilities {} => json!({"status":"ok", "operations":OPERATIONS,
            "default_limits":Limits::default(), "input":"exact rational decimal components",
            "arithmetic":"native checked rational arithmetic: arithmetic intermediates must demote to i128 components; wide comparison and retained mode/odd median values remain available",
            "variance":"population", "covariance":"population; equal dataset lengths required",
            "work_scope":"nominal component/temporary bit volume and raw literal bytes; not gcd steps, comparisons, CPU or total heap",
            "enclosing_limits":"CAS request bytes and literal digits; other statistics controls are domain limits"}),
        Operation::Mean { input } => {
            let undefined = input.is_empty();
            scalar(stats::mean(&decode(input, limits)?), undefined)
        }
        Operation::Median { input } => {
            let undefined = input.is_empty();
            scalar(stats::median(&decode(input, limits)?), undefined)
        }
        Operation::Mode { input } => {
            json!({"status":"computed", "values":stats::mode(&decode(input, limits)?).into_iter().map(Fraction::from).collect::<Vec<_>>()})
        }
        Operation::Variance { input } => {
            let undefined = input.is_empty();
            scalar(stats::variance(&decode(input, limits)?), undefined)
        }
        Operation::SampleVariance { input } => {
            let undefined = input.len() < 2;
            scalar(stats::sample_variance(&decode(input, limits)?), undefined)
        }
        Operation::Covariance { xs, ys } => {
            if xs.len() != ys.len() {
                return Ok(
                    json!({"status":"invalid", "detail":"covariance requires equal dataset lengths"}),
                );
            }
            let undefined = xs.is_empty();
            scalar(
                stats::covariance(&decode(xs, limits)?, &decode(ys, limits)?),
                undefined,
            )
        }
    })
}
pub(super) fn run(request: Request, global: &resources::Limits) -> Value {
    let Request { limits, operation } = request;
    let result = admit(&operation, &limits, global).and_then(|()| execute(operation, global));
    let mut result = result.unwrap_or_else(|failure| failure.response());
    result["effective_limits"] = json!(limits);
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    fn fraction(n: impl ToString) -> Value {
        json!({"numerator":n.to_string(),"denominator":"1"})
    }
    fn call(operation: Value, limits: Value) -> Value {
        serde_json::from_str(&super::super::cas_json(
            &json!({"op":"statistics","request":{"operation":operation,"limits":limits}})
                .to_string(),
        ))
        .unwrap()
    }
    fn data() -> Value {
        json!([2, 4, 4, 4, 5, 5, 7, 9].map(fraction))
    }
    #[test]
    fn native_statistics_retain_population_and_sample_semantics() {
        for (op, n, d) in [
            ("mean", "5", "1"),
            ("median", "9", "2"),
            ("variance", "4", "1"),
            ("sample_variance", "32", "7"),
        ] {
            assert_eq!(
                call(json!({"op":op,"input":data()}), json!({}))["value"],
                json!({"numerator":n,"denominator":d})
            );
        }
        assert_eq!(
            call(json!({"op":"mode","input":data()}), json!({}))["values"],
            json!([fraction(4)])
        );
        assert_eq!(
            call(
                json!({"op":"covariance","xs":[fraction(1),fraction(2),fraction(3)],"ys":[fraction(3),fraction(2),fraction(1)]}),
                json!({})
            )["value"],
            json!({"numerator":"-2","denominator":"3"})
        );
    }
    #[test]
    fn promoted_order_values_and_native_declines_are_preserved() {
        let big = "1".to_owned() + &"0".repeat(100);
        assert_eq!(
            call(
                json!({"op":"median","input":[fraction(&big),fraction(0),fraction(&big)]}),
                json!({})
            )["value"],
            fraction(&big)
        );
        assert_eq!(
            call(
                json!({"op":"mode","input":[fraction(&big),fraction(0),fraction(&big)]}),
                json!({})
            )["values"],
            json!([fraction(&big)])
        );
        assert_eq!(
            call(json!({"op":"mean","input":[fraction(&big)]}), json!({}))["reason"],
            "statistics_native_arithmetic_decline"
        );
        assert_eq!(
            call(
                json!({"op":"median","input":[fraction(format!("-{big}")),fraction(&big)]}),
                json!({})
            )["value"],
            fraction(0)
        );
        assert_eq!(
            call(
                json!({"op":"mean","input":[fraction(i128::MAX),fraction(i128::MAX)]}),
                json!({})
            )["reason"],
            "statistics_native_arithmetic_decline"
        );
    }
    #[test]
    fn admission_has_raised_limit_positive_controls() {
        let operation = json!({"op":"mean","input":[fraction(1),fraction(2)]});
        assert_eq!(
            call(operation.clone(), json!({"max_values":1}))["reason"],
            "statistics_value_budget"
        );
        assert_eq!(
            call(operation.clone(), json!({"max_estimated_work_bits":"0"}))["reason"],
            "statistics_work_budget"
        );
        assert_eq!(
            call(
                json!({"op":"mode","input":[fraction("1000000000000000")]}),
                json!({"max_component_bits":8})
            )["reason"],
            "statistics_component_bit_budget"
        );
        assert_eq!(
            call(
                operation,
                json!({"max_values":2,"max_estimated_work_bits":"10000"})
            )["value"],
            json!({"numerator":"3","denominator":"2"})
        );
        assert_eq!(
            call(
                json!({"op":"capabilities"}),
                json!({"max_estimated_work_bits":"bad"})
            )["status"],
            "error"
        );
        assert_eq!(
            call(
                json!({"op":"capabilities"}),
                json!({"max_estimated_work_bits":"18446744073709551615"})
            )["effective_limits"]["max_estimated_work_bits"],
            "18446744073709551615"
        );
    }
    #[test]
    fn undefined_invalid_and_empty_mode_have_distinct_outcomes() {
        for op in ["mean", "median", "variance", "sample_variance"] {
            assert_eq!(
                call(json!({"op":op,"input":[]}), json!({}))["reason"],
                "statistics_undefined"
            );
        }
        assert_eq!(
            call(
                json!({"op":"sample_variance","input":[fraction(1)]}),
                json!({})
            )["reason"],
            "statistics_undefined"
        );
        assert_eq!(
            call(
                json!({"op":"mode","input":[]}),
                json!({"max_values":0,"max_component_bits":0,"max_estimated_work_bits":"0"})
            )["values"],
            json!([])
        );
        assert_eq!(
            call(
                json!({"op":"covariance","xs":[],"ys":[fraction(0)]}),
                json!({})
            )["status"],
            "invalid"
        );
        assert_eq!(
            call(
                json!({"op":"mean","input":[{"numerator":"1","denominator":"0"}]}),
                json!({})
            )["status"],
            "error"
        );
    }
}
