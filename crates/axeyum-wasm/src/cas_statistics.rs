//! Direct exact native statistics; no symbolic normalization or copied formulas.
use super::{Failure, Fraction, resources};
use axeyum_arith::big::BigRational;
use axeyum_cas::stats::bounded::{self, Error, Limit};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

#[derive(Debug, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
struct Limits {
    max_values: u32,
    max_component_bits: u32,
    max_intermediate_bits: u32,
    max_estimated_work_bits: String,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            max_values: 100_000,
            max_component_bits: 1_048_576,
            max_intermediate_bits: 4_194_304,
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
) -> Result<u64, Failure> {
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
    Ok(work)
}
fn decode(input: Vec<Fraction>, limits: &resources::Limits) -> Result<Vec<BigRational>, Failure> {
    input
        .into_iter()
        .map(|value| value.big_limited(limits))
        .collect()
}
fn wire(value: BigRational) -> Fraction {
    Fraction {
        numerator: value.numer().to_string(),
        denominator: value.denom().to_string(),
    }
}
fn execute(
    operation: Operation,
    global: &resources::Limits,
    limits: &Limits,
    used: &mut u64,
) -> Result<Value, Failure> {
    let (op, input, second) = match operation {
        Operation::Capabilities {} => {
            return Ok(json!({"status":"ok", "operations":OPERATIONS,
            "default_limits":Limits::default(), "input":"exact rational decimal components",
            "arithmetic":"native bounded arbitrary-precision rational arithmetic; no shared rational-pool promotion",
            "variance":"population", "covariance":"population; equal dataset lengths required",
            "work_scope":"raw preflight estimate plus charged native component/temporary/copy/index bit volume; not gcd steps, CPU or total heap",
            "enclosing_limits":"CAS request bytes and literal digits; other statistics controls are domain limits"}));
        }
        Operation::Mean { input } => (bounded::Operation::Mean, input, vec![]),
        Operation::Median { input } => (bounded::Operation::Median, input, vec![]),
        Operation::Mode { input } => (bounded::Operation::Mode, input, vec![]),
        Operation::Variance { input } => (bounded::Operation::Variance, input, vec![]),
        Operation::SampleVariance { input } => (bounded::Operation::SampleVariance, input, vec![]),
        Operation::Covariance { xs, ys } => {
            if xs.len() != ys.len() {
                return Ok(
                    json!({"status":"invalid","detail":"covariance requires equal dataset lengths"}),
                );
            }
            (bounded::Operation::Covariance, xs, ys)
        }
    };
    let total = limits
        .max_estimated_work_bits
        .parse::<u64>()
        .map_err(|_| "max_estimated_work_bits must be a u64 decimal string")?;
    let native_limits = bounded::Limits {
        max_values: limits.max_values,
        max_component_bits: limits.max_component_bits,
        max_intermediate_bits: limits.max_intermediate_bits,
        max_work_bits: total.checked_sub(*used).ok_or_else(exceeded)?,
    };
    let computed = bounded::compute(
        op,
        &decode(input, global)?,
        &decode(second, global)?,
        native_limits,
    );
    *used = add(*used, computed.work_bits_used)?;
    match computed.values {
        Ok(values) => {
            if op == bounded::Operation::Mode {
                Ok(
                    json!({"status":"computed","values":values.into_iter().map(wire).collect::<Vec<_>>()}),
                )
            } else {
                let mut values = values.into_iter();
                let value = values
                    .next()
                    .ok_or("native statistics returned no scalar")?;
                if values.next().is_some() {
                    return Err("native statistics returned multiple scalar values".into());
                }
                Ok(json!({"status":"computed","value":wire(value)}))
            }
        }
        Err(Error::Undefined) => Ok(json!({"status":"unknown","reason":"statistics_undefined"})),
        Err(Error::MismatchedLengths | Error::UnexpectedSecondDataset) => {
            Ok(json!({"status":"invalid","detail":"invalid native statistics dataset shape"}))
        }
        Err(Error::InvalidRational) => {
            Err("native statistics requires positive rational denominators".into())
        }
        Err(Error::Limited(limit)) => Err(Failure::Resource(match limit {
            Limit::Values => "statistics_value_budget",
            Limit::ComponentBits => "statistics_component_bit_budget",
            Limit::IntermediateBits => "statistics_intermediate_bit_budget",
            Limit::WorkBits => "statistics_work_budget",
            Limit::AddressSpace => "statistics_address_space_limit",
        })),
    }
}
pub(super) fn run(request: Request, global: &resources::Limits) -> Value {
    let Request { limits, operation } = request;
    let mut used = 0;
    let result = admit(&operation, &limits, global).and_then(|raw| {
        used = raw;
        execute(operation, global, &limits, &mut used)
    });
    let mut result = result.unwrap_or_else(|failure| failure.response());
    result["effective_limits"] = json!(limits);
    result["work_bits_used"] = json!(used.to_string());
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
    fn wide_order_values_and_arithmetic_are_preserved() {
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
            call(json!({"op":"mean","input":[fraction(&big)]}), json!({}))["value"],
            fraction(&big)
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
            )["value"],
            fraction(i128::MAX)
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
    #[test]
    fn raw_predecode_admission_controls_are_independent() {
        let global = resources::Limits::default();
        for (profile, reason) in [
            (json!({"max_values":1}), "statistics_value_budget"),
            (
                json!({"max_component_bits":3}),
                "statistics_component_bit_budget",
            ),
            (
                json!({"max_estimated_work_bits":"335"}),
                "statistics_work_budget",
            ),
        ] {
            let limits: Limits = serde_json::from_value(profile).unwrap();
            let op: Operation =
                serde_json::from_value(json!({"op":"mean","input":[fraction(1),fraction(2)]}))
                    .unwrap();
            assert!(
                matches!(admit(&op,&limits,&global),Err(Failure::Resource(actual)) if actual==reason)
            );
        }
    }
    #[test]
    fn bounded_native_work_and_intermediate_limits_are_reported() {
        let mean = json!({"op":"mean","input":[fraction(1),fraction(2)]});
        let complete = call(mean.clone(), json!({}));
        assert_eq!(complete["work_bits_used"], "367");
        assert_eq!(
            call(mean.clone(), json!({"max_estimated_work_bits":"366"}))["reason"],
            "statistics_work_budget"
        );
        assert_eq!(
            call(mean.clone(), json!({"max_estimated_work_bits":"367"}))["value"],
            json!({"numerator":"3","denominator":"2"})
        );
        assert_eq!(
            call(mean.clone(), json!({"max_intermediate_bits":2}))["reason"],
            "statistics_intermediate_bit_budget"
        );
        assert_eq!(
            call(mean, json!({"max_intermediate_bits":4}))["status"],
            "computed"
        );
    }
    #[test]
    fn wide_moments_keep_small_differences_exact() {
        let big = "1".to_owned() + &"0".repeat(100);
        let next = "1".to_owned() + &"0".repeat(99) + "1";
        let input = json!([fraction(&big), fraction(&next)]);
        assert_eq!(
            call(json!({"op":"variance","input":input}), json!({}))["value"],
            json!({"numerator":"1","denominator":"4"})
        );
        assert_eq!(
            call(json!({"op":"sample_variance","input":input}), json!({}))["value"],
            json!({"numerator":"1","denominator":"2"})
        );
        assert_eq!(
            call(
                json!({"op":"covariance","xs":input,"ys":[fraction(&next),fraction(&big)]}),
                json!({})
            )["value"],
            json!({"numerator":"-1","denominator":"4"})
        );
    }
}
