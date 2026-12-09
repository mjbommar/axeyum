//! Bounded binary polynomial arithmetic and independently replayable Rabin evidence.
use axeyum_cas::gf2::{
    self, FrobeniusReduction, Gf2Context, Gf2Error, Gf2Limits, Gf2Poly, IrreducibilityCertificate,
    RabinBezout,
};
use axeyum_cas::gf2_independent::{
    IndependentCheckLimits, check_irreducible_certificate_independent,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Request {
    #[serde(default)]
    limits: Limits,
    operation: Operation,
}
#[derive(Debug, Deserialize)]
#[serde(default, deny_unknown_fields)]
struct Limits {
    max_input_degree: u32,
    max_intermediate_degree: u32,
    max_frobenius_steps: u32,
    max_word_ops: String,
    max_coefficient_ops: String,
    max_exponents: u32,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            max_input_degree: 4096,
            max_intermediate_degree: 8192,
            max_frobenius_steps: 4096,
            max_word_ops: "50000000".into(),
            max_coefficient_ops: "500000000".into(),
            max_exponents: 100_000,
        }
    }
}
#[derive(Debug, Deserialize)]
#[serde(tag = "op", deny_unknown_fields)]
enum Operation {
    #[serde(rename = "capabilities")]
    Capabilities,
    #[serde(rename = "normalize")]
    Normalize { input: Vec<u32> },
    #[serde(rename = "add")]
    Add { left: Vec<u32>, right: Vec<u32> },
    #[serde(rename = "mul")]
    Mul { left: Vec<u32>, right: Vec<u32> },
    #[serde(rename = "square")]
    Square { input: Vec<u32> },
    #[serde(rename = "div_rem")]
    DivRem { left: Vec<u32>, right: Vec<u32> },
    #[serde(rename = "gcd")]
    Gcd { left: Vec<u32>, right: Vec<u32> },
    #[serde(rename = "certify_irreducible")]
    Certify { input: Vec<u32> },
    #[serde(rename = "check_irreducible_certificate")]
    Check {
        input: Vec<u32>,
        certificate: Certificate,
    },
}
#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Reduction {
    quotient: Vec<u32>,
    remainder: Vec<u32>,
}
#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Bezout {
    prime_divisor: u32,
    polynomial_coefficient: Vec<u32>,
    frobenius_coefficient: Vec<u32>,
}
#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Certificate {
    polynomial: Vec<u32>,
    frobenius: Vec<Reduction>,
    bezout: Vec<Bezout>,
}
// Two dense polynomial degrees plus one must fit wasm32 Vec<u8> capacity.
const MAX_PORTABLE_DEGREE: u32 = 1_073_741_822;

struct Admission {
    limits: Gf2Limits,
    remaining: usize,
}
impl Admission {
    fn poly(&mut self, input: &[u32], candidate: bool) -> Result<Gf2Poly, Value> {
        self.remaining = self
            .remaining
            .checked_sub(input.len())
            .ok_or_else(|| unknown("gf2_exponent_budget"))?;
        let exponents: Vec<_> = input.iter().map(|&n| n as usize).collect();
        let mut limits = self.limits;
        if candidate {
            limits.max_intermediate_degree =
                limits.max_intermediate_degree.min(limits.max_input_degree);
        }
        Gf2Poly::from_exponents(&exponents, limits).map_err(failure)
    }
    fn output(&mut self, p: &Gf2Poly) -> Result<Vec<u32>, Value> {
        let values = p.exponents();
        self.remaining = self
            .remaining
            .checked_sub(values.len())
            .ok_or_else(|| unknown("gf2_exponent_budget"))?;
        values
            .into_iter()
            .map(|v| u32::try_from(v).map_err(|_| unknown("gf2_degree_limit")))
            .collect()
    }
    fn certificate(&mut self, c: &IrreducibilityCertificate) -> Result<Certificate, Value> {
        Ok(Certificate {
            polynomial: self.output(&c.polynomial)?,
            frobenius: c
                .frobenius
                .iter()
                .map(|r| {
                    Ok(Reduction {
                        quotient: self.output(&r.quotient)?,
                        remainder: self.output(&r.remainder)?,
                    })
                })
                .collect::<Result<_, Value>>()?,
            bezout: c
                .bezout
                .iter()
                .map(|b| {
                    Ok(Bezout {
                        prime_divisor: u32::try_from(b.prime_divisor)
                            .map_err(|_| unknown("gf2_degree_limit"))?,
                        polynomial_coefficient: self.output(&b.polynomial_coefficient)?,
                        frobenius_coefficient: self.output(&b.frobenius_coefficient)?,
                    })
                })
                .collect::<Result<_, Value>>()?,
        })
    }
    fn decode(&mut self, c: Certificate) -> Result<IrreducibilityCertificate, Value> {
        if c.frobenius.len() > self.limits.max_frobenius_steps
            || c.bezout.len() > self.limits.max_input_degree
        {
            return Err(unknown("gf2_certificate_record_budget"));
        }
        Ok(IrreducibilityCertificate {
            polynomial: self.poly(&c.polynomial, true)?,
            frobenius: c
                .frobenius
                .into_iter()
                .map(|r| {
                    Ok(FrobeniusReduction {
                        quotient: self.poly(&r.quotient, false)?,
                        remainder: self.poly(&r.remainder, false)?,
                    })
                })
                .collect::<Result<_, Value>>()?,
            bezout: c
                .bezout
                .into_iter()
                .map(|b| {
                    Ok(RabinBezout {
                        prime_divisor: b.prime_divisor as usize,
                        polynomial_coefficient: self.poly(&b.polynomial_coefficient, false)?,
                        frobenius_coefficient: self.poly(&b.frobenius_coefficient, false)?,
                    })
                })
                .collect::<Result<_, Value>>()?,
        })
    }
}
fn unknown(reason: &str) -> Value {
    json!({"status":"unknown","reason":reason})
}
fn failure(e: Gf2Error) -> Value {
    match e {
        Gf2Error::InvalidCertificate(reason) => json!({"status":"invalid","reason":reason}),
        Gf2Error::NotPositiveDegree => unknown("gf2_not_positive_degree"),
        Gf2Error::DivisionByZero => unknown("gf2_division_by_zero"),
        Gf2Error::DegreeLimit { .. } => unknown("gf2_degree_limit"),
        Gf2Error::FrobeniusLimit { .. } => unknown("gf2_frobenius_limit"),
        Gf2Error::WorkLimit { .. } => unknown("gf2_work_limit"),
    }
}
pub(super) fn run(request: Request) -> Result<Value, String> {
    if matches!(request.operation, Operation::Capabilities) {
        return Ok(
            json!({"status":"ok","operations":["capabilities","normalize","add","mul","square","div_rem","gcd","certify_irreducible","check_irreducible_certificate"],"polynomial_encoding":"u32 exponents; repeated exponents cancel modulo two; zero is []","evidence_scope":"cas-internal Rabin identities; no kernel admission","checkers":["packed_rabin","dense_coefficients"],"max_portable_degree":MAX_PORTABLE_DEGREE,"default_limits":{"max_input_degree":4096,"max_intermediate_degree":8192,"max_frobenius_steps":4096,"max_word_ops":"50000000","max_coefficient_ops":"500000000","max_exponents":100000},"limits":"degree, native word work, Frobenius records; shared input/output exponent admission; not a hard JSON/heap/time bound"}),
        );
    }
    if request.limits.max_input_degree > MAX_PORTABLE_DEGREE
        || request.limits.max_intermediate_degree > MAX_PORTABLE_DEGREE
    {
        return Ok(unknown("gf2_addressable_degree_limit"));
    }
    let limits = Gf2Limits {
        max_input_degree: request.limits.max_input_degree as usize,
        max_intermediate_degree: request.limits.max_intermediate_degree as usize,
        max_frobenius_steps: request.limits.max_frobenius_steps as usize,
        max_word_ops: request
            .limits
            .max_word_ops
            .parse()
            .map_err(|_| "max_word_ops must be a u64 decimal string")?,
    };
    let independent_limits = IndependentCheckLimits {
        max_degree: limits.max_input_degree,
        max_coefficient_ops: request
            .limits
            .max_coefficient_ops
            .parse()
            .map_err(|_| "max_coefficient_ops must be a u64 decimal string")?,
    };
    let replay = |c: &IrreducibilityCertificate| -> Result<(), Value> {
        gf2::check_irreducible_certificate(c, limits).map_err(failure)?;
        check_irreducible_certificate_independent(c, independent_limits).map_err(|e| {
            let mut value = failure(e);
            value["phase"] = json!("dense_coefficients");
            value
        })
    };
    let mut admission = Admission {
        limits,
        remaining: request.limits.max_exponents as usize,
    };
    let result = (|| -> Result<Value, Value> {
        let mut context = Gf2Context::new(limits);
        let binary_kind = match &request.operation {
            Operation::Add { .. } => 0,
            Operation::Mul { .. } => 1,
            Operation::Gcd { .. } => 2,
            _ => 3,
        };
        let value = match request.operation {
            Operation::Capabilities => unreachable!(),
            Operation::Normalize { input } => admission.poly(&input, true)?,
            Operation::Add { left, right }
            | Operation::Mul { left, right }
            | Operation::DivRem { left, right }
            | Operation::Gcd { left, right } => {
                let a = admission.poly(&left, true)?;
                let b = admission.poly(&right, true)?;
                match binary_kind {
                    0 => context.add(&a, &b).map_err(failure)?,
                    1 => context.multiply(&a, &b).map_err(failure)?,
                    2 => context.gcd(&a, &b).map_err(failure)?,
                    _ => {
                        let (q, r) = context.div_rem(&a, &b).map_err(failure)?;
                        return Ok(
                            json!({"status":"computed","quotient":admission.output(&q)?,"remainder":admission.output(&r)?,"word_ops":context.word_ops().to_string()}),
                        );
                    }
                }
            }
            Operation::Square { input } => context
                .square(&admission.poly(&input, true)?)
                .map_err(failure)?,
            Operation::Certify { input } => {
                let p = admission.poly(&input, true)?;
                let Some(c) = gf2::certify_irreducible(&p, limits).map_err(failure)? else {
                    return Ok(json!({"status":"computed","irreducible":false,"certificate":null}));
                };
                replay(&c)?;
                return Ok(
                    json!({"status":"computed","irreducible":true,"verification":"rabin_identity_replay","checkers":["packed_rabin","dense_coefficients"],"evidence_scope":"cas-internal","certificate":admission.certificate(&c)?}),
                );
            }
            Operation::Check { input, certificate } => {
                let p = admission.poly(&input, true)?;
                let c = admission.decode(certificate)?;
                if c.polynomial != p {
                    return Err(
                        json!({"status":"invalid","reason":"gf2_certificate_subject_mismatch"}),
                    );
                }
                replay(&c)?;
                return Ok(
                    json!({"status":"checked","valid":true,"checkers":["packed_rabin","dense_coefficients"],"evidence_scope":"cas-internal","polynomial":admission.output(&p)?}),
                );
            }
        };
        Ok(
            json!({"status":"computed","exponents":admission.output(&value)?,"word_ops":context.word_ops().to_string()}),
        )
    })();
    Ok(result.unwrap_or_else(|e| e))
}

#[cfg(test)]
mod tests {
    use super::*;
    fn call(operation: Value) -> Value {
        call_limits(operation, json!({}))
    }
    fn call_limits(operation: Value, limits: Value) -> Value {
        serde_json::from_str(&crate::cas_json(
            &json!({"op":"gf2","request":{"operation":operation,"limits":limits}}).to_string(),
        ))
        .unwrap()
    }
    #[test]
    fn binary_arithmetic_preserves_parity_and_division() {
        assert_eq!(
            call(json!({"op":"normalize","input":[3,0,3,1]}))["exponents"],
            json!([0, 1])
        );
        assert_eq!(
            call(json!({"op":"add","left":[0,1],"right":[1,2]}))["exponents"],
            json!([0, 2])
        );
        assert_eq!(
            call(json!({"op":"mul","left":[0,1],"right":[0,1]}))["exponents"],
            json!([0, 2])
        );
        assert_eq!(
            call(json!({"op":"square","input":[0,1]}))["exponents"],
            json!([0, 2])
        );
        let division = call(json!({"op":"div_rem","left":[0,2],"right":[0,1]}));
        assert_eq!(division["quotient"], json!([0, 1]));
        assert_eq!(division["remainder"], json!([]));
        assert_eq!(
            call(json!({"op":"gcd","left":[],"right":[]}))["exponents"],
            json!([])
        );
        assert_eq!(
            call(json!({"op":"div_rem","left":[0],"right":[]}))["reason"],
            "gf2_division_by_zero"
        );
    }
    #[test]
    fn rabin_receipt_replays_and_tampered_identities_fail() {
        for p in [
            json!([1]),
            json!([0, 1]),
            json!([0, 1, 2]),
            json!([0, 1, 3]),
        ] {
            let result = call(json!({"op":"certify_irreducible","input":p}));
            assert_eq!(result["irreducible"], true, "{result}");
            let certificate = result["certificate"].clone();
            assert_eq!(
                call(
                    json!({"op":"check_irreducible_certificate","input":p,"certificate":certificate})
                )["status"],
                "checked"
            );
        }
        let result = call(json!({"op":"certify_irreducible","input":[0,1,2]}));
        let mut certificate = result["certificate"].clone();
        certificate["frobenius"][0]["quotient"] = json!([]);
        assert_eq!(
            call(
                json!({"op":"check_irreducible_certificate","input":[0,1,2],"certificate":certificate})
            )["status"],
            "invalid"
        );
        assert_eq!(
            call(json!({"op":"certify_irreducible","input":[0,2]}))["irreducible"],
            false
        );
        assert_eq!(
            call(json!({"op":"certify_irreducible","input":[]}))["reason"],
            "gf2_not_positive_degree"
        );
    }
    #[test]
    fn certificate_is_bound_to_requested_polynomial() {
        let c = call(json!({"op":"certify_irreducible","input":[0,1,2]}))["certificate"].clone();
        assert_eq!(
            call(json!({"op":"check_irreducible_certificate","input":[0,1,3],"certificate":c}))["reason"],
            "gf2_certificate_subject_mismatch"
        );
    }
    #[test]
    fn explicit_limits_decline_before_unbounded_work() {
        assert_eq!(
            call_limits(
                json!({"op":"mul","left":[1],"right":[1]}),
                json!({"max_word_ops":"0"})
            )["reason"],
            "gf2_work_limit"
        );
        assert_eq!(
            call_limits(
                json!({"op":"normalize","input":[5]}),
                json!({"max_input_degree":4})
            )["reason"],
            "gf2_degree_limit"
        );
        assert_eq!(
            call_limits(
                json!({"op":"normalize","input":[0,1]}),
                json!({"max_exponents":1})
            )["reason"],
            "gf2_exponent_budget"
        );
        assert_eq!(
            call_limits(
                json!({"op":"certify_irreducible","input":[0,1,3]}),
                json!({"max_frobenius_steps":2})
            )["reason"],
            "gf2_frobenius_limit"
        );
        assert_eq!(
            call_limits(
                json!({"op":"normalize","input":[]}),
                json!({"max_intermediate_degree":u32::MAX})
            )["reason"],
            "gf2_addressable_degree_limit"
        );
        let bounded = call_limits(
            json!({"op":"certify_irreducible","input":[0,1,2]}),
            json!({"max_coefficient_ops":"0"}),
        );
        assert_eq!(bounded["reason"], "gf2_work_limit");
        assert_eq!(bounded["phase"], "dense_coefficients");
        assert_eq!(
            call(json!({"op":"normalize","input":[-1]}))["status"],
            "error"
        );
    }
}
