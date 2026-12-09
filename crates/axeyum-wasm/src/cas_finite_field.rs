//! Exact prime-field polynomial projection; no probable-prime field claims.

use axeyum_cas::{gfp, ntheory};
use serde::Deserialize;
use serde_json::{Value, json};

fn default_coefficients() -> u32 {
    4096
}
fn default_matrix_cells() -> u32 {
    1_000_000
}
fn default_field_elements() -> String {
    "65536".to_owned()
}
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Request {
    prime: Option<String>,
    #[serde(default = "default_coefficients")]
    max_coefficients: u32,
    #[serde(default = "default_matrix_cells")]
    max_matrix_cells: u32,
    #[serde(default = "default_field_elements")]
    max_field_elements: String,
    operation: Operation,
}
macro_rules! operations {
    ($( $name:ident => $wire:literal { $( $field:ident : $ty:ty ),* } ),* $(,)?) => {
        #[derive(Debug, Deserialize)]
        #[serde(tag="op", deny_unknown_fields)]
        enum Operation { $( #[serde(rename=$wire)] $name { $( $field: $ty ),* } ),* }
        const OPERATIONS: &[&str] = &[ $( $wire ),* ];
    };
}
operations! {
    Capabilities => "capabilities" {},
    Normalize => "normalize" { input: Vec<String> },
    Add => "add" { left: Vec<String>, right: Vec<String> },
    Sub => "sub" { left: Vec<String>, right: Vec<String> },
    Mul => "mul" { left: Vec<String>, right: Vec<String> },
    Scale => "scale" { input: Vec<String>, scalar: String },
    Neg => "neg" { input: Vec<String> },
    DivRem => "div_rem" { left: Vec<String>, right: Vec<String> },
    Gcd => "gcd" { left: Vec<String>, right: Vec<String> },
    PowMod => "pow_mod" { input: Vec<String>, exponent: String, modulus: Vec<String> },
    Irreducible => "is_irreducible" { input: Vec<String> },
    Factor => "factor_berlekamp" { input: Vec<String> },
    Roots => "roots" { input: Vec<String> },
}
#[derive(Debug)]
enum Fault {
    Invalid(String),
    Unknown(&'static str),
}
fn integer(value: &str) -> Result<i128, Fault> {
    value
        .parse()
        .map_err(|_| Fault::Invalid("field integers must be i128 decimal strings".to_owned()))
}
fn length(count: usize, limit: u32) -> Result<(), Fault> {
    if u64::try_from(count).unwrap_or(u64::MAX) > u64::from(limit) {
        Err(Fault::Unknown("finite_field_coefficient_budget"))
    } else {
        Ok(())
    }
}
fn polynomial(input: Vec<String>, p: i128, limit: u32) -> Result<Vec<i128>, Fault> {
    length(input.len(), limit)?;
    let coeffs = input
        .into_iter()
        .map(|value| integer(&value))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(gfp::add(&coeffs, &[], p))
}
fn wire(input: &[i128]) -> Vec<String> {
    input.iter().map(ToString::to_string).collect()
}
fn poly(input: Vec<i128>, limit: u32) -> Result<Value, Fault> {
    length(input.len(), limit)?;
    Ok(json!({"status":"computed", "coefficients":wire(&input)}))
}
fn convolution(left: usize, right: usize, limit: u32) -> Result<(), Fault> {
    if left == 0 || right == 0 {
        return Ok(());
    }
    length(
        left.checked_add(right)
            .and_then(|n| n.checked_sub(1))
            .ok_or(Fault::Unknown("finite_field_coefficient_budget"))?,
        limit,
    )
}
fn frobenius(input: &[i128], p: i128, limit: u32) -> Result<(), Fault> {
    if input.len() > 2 && u64::try_from(p).is_err() {
        return Err(Fault::Unknown("finite_field_frobenius_modulus"));
    }
    convolution(
        input.len().saturating_sub(1),
        input.len().saturating_sub(1),
        limit,
    )
}
fn splitting(
    input: &[i128],
    p: i128,
    coefficients: u32,
    matrix: u32,
    elements: u64,
) -> Result<(), Fault> {
    frobenius(input, p, coefficients)?;
    if input.len() > 2 {
        if p > i128::from(elements) {
            return Err(Fault::Unknown("finite_field_element_budget"));
        }
        let degree = u64::try_from(input.len() - 1)
            .map_err(|_| Fault::Unknown("finite_field_matrix_budget"))?;
        if degree
            .checked_mul(degree)
            .is_none_or(|cells| cells > u64::from(matrix))
        {
            return Err(Fault::Unknown("finite_field_matrix_budget"));
        }
    }
    Ok(())
}
// The degree guard prevents malformed multiplicities from expanding unboundedly.
fn recheck_factors(source: &[i128], unit: i128, factors: &[(Vec<i128>, u32)], p: i128) -> bool {
    if source.is_empty() || source.last() != Some(&unit) {
        return false;
    }
    let mut degree = 0_u64;
    let mut product = vec![unit];
    for (factor, multiplicity) in factors {
        if factor.len() < 2
            || factor.last() != Some(&1)
            || *multiplicity == 0
            || factor.iter().any(|value| !(0..p).contains(value))
        {
            return false;
        }
        let Some(total) = u64::try_from(factor.len() - 1)
            .ok()
            .and_then(|d| d.checked_mul(u64::from(*multiplicity)))
            .and_then(|d| degree.checked_add(d))
        else {
            return false;
        };
        if total > u64::try_from(source.len() - 1).unwrap_or(u64::MAX)
            || gfp::is_irreducible(factor, p) != Some(true)
        {
            return false;
        }
        degree = total;
        for _ in 0..*multiplicity {
            product = gfp::mul(&product, factor, p);
        }
    }
    product == source
}

pub(super) fn run(request: Request) -> Result<Value, String> {
    match execute(request) {
        Ok(value) => Ok(value),
        Err(Fault::Invalid(detail)) => Err(detail),
        Err(Fault::Unknown(reason)) => Ok(json!({"status":"unknown", "reason":reason})),
    }
}
#[allow(clippy::too_many_lines)] // Exhaustive dispatch over the native field operations.
fn execute(request: Request) -> Result<Value, Fault> {
    if matches!(request.operation, Operation::Capabilities {}) {
        return Ok(json!({"status":"ok", "operations":OPERATIONS,
            "prime_exact_limit_exclusive":ntheory::DETERMINISTIC_PRIME_LIMIT.to_string(),
            "coefficient_order":"constant first; zero is []", "integer_encoding":"decimal strings",
            "default_max_coefficients":default_coefficients(), "default_max_matrix_cells":default_matrix_cells(),
            "default_max_field_elements":default_field_elements(),
            "assurance":"computed; factor products and irreducibility rechecked; no kernel theorem",
            "limits":"coefficient vectors including convolution workspace; individual matrix cells; splitting field size; no hard heap or time bound"}));
    }
    let p = integer(
        request
            .prime
            .as_deref()
            .ok_or_else(|| Fault::Invalid("prime is required".to_owned()))?,
    )?;
    if p < 2 {
        return Err(Fault::Invalid("prime must be at least 2".to_owned()));
    }
    if p >= ntheory::DETERMINISTIC_PRIME_LIMIT {
        return Err(Fault::Unknown("finite_field_prime_exactness_limit"));
    }
    if !ntheory::is_prime(p) {
        return Err(Fault::Invalid("modulus is composite".to_owned()));
    }
    let elements = request.max_field_elements.parse::<u64>().map_err(|_| {
        Fault::Invalid("max_field_elements must be a u64 decimal string".to_owned())
    })?;
    let limit = request.max_coefficients;
    let read = |input| polynomial(input, p, limit);
    let roots = matches!(&request.operation, Operation::Roots { .. });
    let result = match request.operation {
        Operation::Capabilities {} => unreachable!("handled before field admission"),
        Operation::Normalize { input } => read(input)?,
        Operation::Add { left, right } => gfp::add(&read(left)?, &read(right)?, p),
        Operation::Sub { left, right } => gfp::sub(&read(left)?, &read(right)?, p),
        Operation::Mul { left, right } => {
            let a = read(left)?;
            let b = read(right)?;
            convolution(a.len(), b.len(), limit)?;
            gfp::mul(&a, &b, p)
        }
        Operation::Scale { input, scalar } => gfp::scale(&read(input)?, integer(&scalar)?, p),
        Operation::Neg { input } => gfp::neg(&read(input)?, p),
        Operation::DivRem { left, right } => {
            let (quotient, remainder) = gfp::div_rem(&read(left)?, &read(right)?, p)
                .ok_or(Fault::Unknown("finite_field_zero_divisor"))?;
            length(quotient.len(), limit)?;
            length(remainder.len(), limit)?;
            return Ok(
                json!({"status":"computed", "quotient":wire(&quotient), "remainder":wire(&remainder)}),
            );
        }
        Operation::Gcd { left, right } => gfp::gcd(&read(left)?, &read(right)?, p),
        Operation::PowMod {
            input,
            exponent,
            modulus,
        } => {
            let a = read(input)?;
            let modulus = read(modulus)?;
            let exponent = exponent
                .parse::<u64>()
                .map_err(|_| Fault::Invalid("exponent must be a u64 decimal string".to_owned()))?;
            convolution(
                modulus.len().saturating_sub(1),
                modulus.len().saturating_sub(1),
                limit,
            )?;
            gfp::pow_mod(&a, exponent, &modulus, p)
                .ok_or(Fault::Unknown("finite_field_zero_modulus"))?
        }
        Operation::Irreducible { input } => {
            let input = read(input)?;
            frobenius(&input, p, limit)?;
            let irreducible = gfp::is_irreducible(&input, p)
                .ok_or(Fault::Unknown("finite_field_irreducibility_undefined"))?;
            return Ok(json!({"status":"computed", "irreducible":irreducible}));
        }
        Operation::Factor { input } | Operation::Roots { input } => {
            let input = read(input)?;
            if input.is_empty() && roots {
                return Ok(
                    json!({"status":"computed", "all_field_elements":true, "roots":Value::Null}),
                );
            }
            splitting(&input, p, limit, request.max_matrix_cells, elements)?;
            let factors = gfp::factor_berlekamp(&input, p)
                .ok_or(Fault::Unknown("finite_field_factorization_undefined"))?;
            let unit = *input
                .last()
                .ok_or(Fault::Unknown("finite_field_factorization_undefined"))?;
            if !recheck_factors(&input, unit, &factors, p) {
                return Err(Fault::Invalid("native finite-field factorization failed reconstruction or irreducibility replay".to_owned()));
            }
            if roots {
                let mut values: Vec<_> = factors
                    .iter()
                    .filter(|(factor, _)| factor.len() == 2)
                    .map(|(factor, _)| if factor[0] == 0 { 0 } else { p - factor[0] })
                    .collect();
                values.sort_unstable();
                values.dedup();
                return Ok(
                    json!({"status":"computed", "roots":wire(&values), "all_field_elements":false, "factorization_rechecked":true}),
                );
            }
            let factors: Vec<_> = factors.iter().map(|(factor, multiplicity)| json!({"coefficients":wire(factor), "multiplicity":multiplicity})).collect();
            return Ok(
                json!({"status":"computed", "unit":unit.to_string(), "factors":factors, "factorization_rechecked":true}),
            );
        }
    };
    poly(result, limit)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn call(operation: Value, prime: &str, limits: Value) -> Value {
        let mut request = json!({"prime":prime, "operation":operation});
        for (key, value) in limits.as_object().unwrap() {
            request[key] = value.clone();
        }
        run(serde_json::from_value(request).unwrap()).unwrap()
    }
    #[test]
    fn arithmetic_normalizes_and_division_reconstructs() {
        assert_eq!(
            call(
                json!({"op":"normalize","input":["-1","10","0"]}),
                "5",
                json!({})
            )["coefficients"],
            json!(["4"])
        );
        let product = call(
            json!({"op":"mul","left":["1","1"],"right":["4","1"]}),
            "5",
            json!({}),
        );
        assert_eq!(product["coefficients"], json!(["4", "0", "1"]));
        let division = call(
            json!({"op":"div_rem","left":product["coefficients"],"right":["4","1"]}),
            "5",
            json!({}),
        );
        assert_eq!(division["quotient"], json!(["1", "1"]));
        assert_eq!(division["remainder"], json!([]));
        assert_eq!(
            call(
                json!({"op":"normalize","input":[i128::MIN.to_string()]}),
                "5",
                json!({})
            )["coefficients"],
            json!(["2"])
        );
    }
    #[test]
    fn factors_preserve_units_multiplicities_and_complete_roots() {
        let result = call(
            json!({"op":"factor_berlekamp","input":["2","0","2"]}),
            "5",
            json!({}),
        );
        assert_eq!(result["unit"], "2");
        assert_eq!(result["factorization_rechecked"], true);
        assert_eq!(
            result["factors"],
            json!([{"coefficients":["2","1"],"multiplicity":1},{"coefficients":["3","1"],"multiplicity":1}])
        );
        let repeated = call(
            json!({"op":"factor_berlekamp","input":["1","0","1"]}),
            "2",
            json!({}),
        );
        assert_eq!(
            repeated["factors"],
            json!([{"coefficients":["1","1"],"multiplicity":2}])
        );
        assert_eq!(
            call(json!({"op":"roots","input":["2","0","2"]}), "5", json!({}))["roots"],
            json!(["2", "3"])
        );
        assert_eq!(
            call(json!({"op":"roots","input":["5","0"]}), "5", json!({}))["all_field_elements"],
            true
        );
        assert_eq!(
            call(json!({"op":"roots","input":["1"]}), "5", json!({}))["roots"],
            json!([])
        );
        assert_eq!(
            call(json!({"op":"roots","input":["2","0","1"]}), "5", json!({}))["roots"],
            json!([])
        );
    }
    #[test]
    fn primality_target_and_workspace_limits_are_explicit() {
        let request = json!({"prime":"15","operation":{"op":"normalize","input":[]}});
        assert!(run(serde_json::from_value(request).unwrap()).is_err());
        assert_eq!(
            call(
                json!({"op":"add","left":[],"right":[]}),
                &ntheory::DETERMINISTIC_PRIME_LIMIT.to_string(),
                json!({})
            )["reason"],
            "finite_field_prime_exactness_limit"
        );
        assert_eq!(
            call(
                json!({"op":"mul","left":["1","1"],"right":["1","1"]}),
                "5",
                json!({"max_coefficients":2})
            )["reason"],
            "finite_field_coefficient_budget"
        );
        assert_eq!(
            call(
                json!({"op":"factor_berlekamp","input":["1","0","1"]}),
                "5",
                json!({"max_matrix_cells":3})
            )["reason"],
            "finite_field_matrix_budget"
        );
        assert_eq!(
            call(
                json!({"op":"factor_berlekamp","input":["1","0","1"]}),
                "5",
                json!({"max_field_elements":"4"})
            )["reason"],
            "finite_field_element_budget"
        );
        let p = "18446744073709551629";
        assert_eq!(
            call(json!({"op":"roots","input":["-1","1"]}), p, json!({}))["roots"],
            json!(["1"])
        );
        assert_eq!(
            call(
                json!({"op":"is_irreducible","input":["1","0","1"]}),
                p,
                json!({})
            )["reason"],
            "finite_field_frobenius_modulus"
        );
    }
    #[test]
    fn degenerate_divisor_seed_class_always_emits_normalized_zero() {
        let mut state = 0x6178_6579_u64;
        let mut declined = 0;
        let mut computed = 0;
        for seed in 0..128 {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
            let input = vec![(state % 100).to_string(), ((state >> 16) % 100).to_string()];
            let divisor = match seed % 4 {
                0 => vec![],
                1 => vec!["0"],
                2 => vec!["5", "0"],
                _ => vec!["1", "1"],
            };
            for operation in [
                json!({"op":"div_rem","left":input,"right":divisor}),
                json!({"op":"pow_mod","input":input,"exponent":if seed % 2 == 0 {"0"} else {"18446744073709551615"},"modulus":divisor}),
            ] {
                let result = call(operation, "5", json!({}));
                if seed % 4 < 3 {
                    assert_eq!(result["status"], "unknown");
                    declined += 1;
                } else {
                    assert_eq!(result["status"], "computed");
                    computed += 1;
                }
            }
        }
        assert_eq!((declined, computed), (192, 64));
    }
    #[test]
    fn roots_match_exhaustive_small_field_evaluation() {
        let mut state = 0x6766_7066_u64;
        for p in [2_i128, 3, 5, 7, 11] {
            for seed in 0..64 {
                state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
                let a = i128::from(state % u64::try_from(p).unwrap());
                let input = match seed % 5 {
                    0 => vec![],
                    1 => vec![p, 0],
                    2 => vec![a * a, -2 * a, 1],
                    3 => vec![a + 1],
                    _ => vec![
                        a,
                        i128::from((state >> 8) % 23),
                        i128::from((state >> 16) % 23),
                        1,
                    ],
                };
                let result = call(
                    json!({"op":"roots", "input":wire(&input)}),
                    &p.to_string(),
                    json!({}),
                );
                assert_eq!(result["status"], "computed");
                if input
                    .iter()
                    .all(|coefficient| coefficient.rem_euclid(p) == 0)
                {
                    assert_eq!(result["all_field_elements"], true);
                    assert!(result["roots"].is_null());
                } else {
                    let expected: Vec<_> = (0..p)
                        .filter(|root| {
                            input.iter().rev().fold(0_i128, |value, coefficient| {
                                (value * root + coefficient).rem_euclid(p)
                            }) == 0
                        })
                        .map(|root| root.to_string())
                        .collect();
                    assert_eq!(result["all_field_elements"], false);
                    assert_eq!(result["roots"], json!(expected));
                }
            }
        }
    }

    #[test]
    fn factor_replay_rejects_wrong_product() {
        let factors = vec![(vec![1, 1], 1), (vec![4, 1], 1)];
        assert!(recheck_factors(&[4, 0, 1], 1, &factors, 5));
        assert!(!recheck_factors(&[1, 0, 1], 1, &factors, 5));
    }
    #[test]
    fn factor_replay_rejects_reducible_parts_even_when_product_matches() {
        assert!(!recheck_factors(&[4, 0, 1], 1, &[(vec![4, 0, 1], 1)], 5));
    }

    #[test]
    fn malformed_factor_multiplicity_is_rejected_before_expansion() {
        assert!(!recheck_factors(&[0, 1], 1, &[(vec![0, 1], u32::MAX)], 5));
        assert!(!recheck_factors(&[0, 1], 1, &[(vec![0, 1], 0)], 5));
    }
}
