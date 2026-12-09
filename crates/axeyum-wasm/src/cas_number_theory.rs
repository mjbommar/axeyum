//! Portable, statement-bound native number-theory receipts.
use axeyum_cas::ntheory_certify as native;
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
    max_producer_abs: String,
    max_certificate_units: u32,
    max_certificate_depth: u32,
    max_residues: u32,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            max_producer_abs: "1000000000".into(),
            max_certificate_units: 4096,
            max_certificate_depth: 64,
            max_residues: 256,
        }
    }
}
#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Pratt {
    witness: String,
    factors: Vec<(String, u32)>,
    subcerts: Vec<Pratt>,
}
#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Factorization {
    factors: Vec<(String, u32)>,
    primality: Vec<Pratt>,
}
#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Composite {
    divisor: String,
}
#[derive(Debug, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum Crt {
    Solution { solution: String, modulus: String },
    Inconsistent { left: u32, right: u32 },
}
macro_rules! operations {
    ($( $variant:ident => $wire:literal { $( $field:ident : $ty:ty ),* } ),* $(,)?) => {
        #[derive(Debug, Deserialize)]
        #[serde(tag="op", deny_unknown_fields)]
        enum Operation { $( #[serde(rename=$wire)] $variant { $( $field:$ty ),* } ),* }
        const OPERATIONS:&[&str]=&[$($wire),*];
    };
}
operations! {
    Capabilities => "capabilities" {},
    Prime => "certify_prime" { input:String },
    CheckPrime => "check_primality_certificate" { input:String, certificate:Pratt },
    Composite => "certify_composite" { input:String },
    CheckComposite => "check_composite_certificate" { input:String, certificate:Composite },
    Factor => "certify_factorization" { input:String },
    CheckFactor => "check_factorization_certificate" { input:String, certificate:Factorization },
    Crt => "certify_crt" { residues:Vec<[String;2]> },
    CheckCrt => "check_crt_certificate" { residues:Vec<[String;2]>, certificate:Crt },
}
#[derive(Debug)]
enum Fault {
    Error(String),
    Invalid(&'static str),
    Unknown(&'static str),
}
fn integer(s: &str) -> Result<i128, Fault> {
    s.parse()
        .map_err(|_| Fault::Error("integers must be i128 decimal strings".into()))
}
struct Budget {
    remaining: usize,
    max_depth: u32,
}
impl Budget {
    fn charge(&mut self, n: usize) -> Result<(), Fault> {
        self.remaining = self
            .remaining
            .checked_sub(n)
            .ok_or(Fault::Unknown("ntheory_certificate_budget"))?;
        Ok(())
    }
    fn node(&mut self, depth: u32, factors: usize, children: usize) -> Result<(), Fault> {
        if depth > self.max_depth {
            return Err(Fault::Unknown("ntheory_certificate_depth"));
        }
        self.charge(1)?;
        self.charge(factors)?;
        self.charge(children)
    }
    fn decode_pratt(&mut self, p: &Pratt, depth: u32) -> Result<native::PrattCertificate, Fault> {
        self.node(depth, p.factors.len(), p.subcerts.len())?;
        Ok(native::PrattCertificate {
            witness: integer(&p.witness)?,
            factors: decode_factors(&p.factors)?,
            subcerts: p
                .subcerts
                .iter()
                .map(|c| self.decode_pratt(c, depth + 1))
                .collect::<Result<_, _>>()?,
        })
    }
    fn encode_pratt(&mut self, p: &native::PrattCertificate, depth: u32) -> Result<Pratt, Fault> {
        self.node(depth, p.factors.len(), p.subcerts.len())?;
        Ok(Pratt {
            witness: p.witness.to_string(),
            factors: encode_factors(&p.factors),
            subcerts: p
                .subcerts
                .iter()
                .map(|c| self.encode_pratt(c, depth + 1))
                .collect::<Result<_, _>>()?,
        })
    }
}
fn decode_factors(input: &[(String, u32)]) -> Result<Vec<(i128, u32)>, Fault> {
    input
        .iter()
        .map(|(base, exponent)| {
            let base = integer(base)?;
            // A genuine i128 subject cannot contain a larger prime power. Reject
            // base0/1 before the native product's per-exponent loop can spin.
            if base < 2 || *exponent == 0 || *exponent > 128 {
                return Err(Fault::Invalid("ntheory_invalid_prime_power"));
            }
            Ok((base, *exponent))
        })
        .collect()
}
fn encode_factors(input: &[(i128, u32)]) -> Vec<(String, u32)> {
    input.iter().map(|(p, e)| (p.to_string(), *e)).collect()
}
fn decode_crt(c: Crt) -> Result<native::CrtCertificate, Fault> {
    Ok(match c {
        Crt::Solution { solution, modulus } => native::CrtCertificate::Solution {
            solution: integer(&solution)?,
            modulus: integer(&modulus)?,
        },
        Crt::Inconsistent { left, right } => native::CrtCertificate::Inconsistent {
            left: left as usize,
            right: right as usize,
        },
    })
}
fn encode_crt(c: &native::CrtCertificate) -> Result<Crt, Fault> {
    Ok(match *c {
        native::CrtCertificate::Solution { solution, modulus } => Crt::Solution {
            solution: solution.to_string(),
            modulus: modulus.to_string(),
        },
        native::CrtCertificate::Inconsistent { left, right } => Crt::Inconsistent {
            left: u32::try_from(left).map_err(|_| Fault::Unknown("ntheory_index_range"))?,
            right: u32::try_from(right).map_err(|_| Fault::Unknown("ntheory_index_range"))?,
        },
    })
}
fn checked(valid: bool, subject: Value) -> Value {
    json!({"status":if valid {"checked"} else {"invalid"},"valid":valid,"subject":subject,"evidence_scope":"cas-internal; no kernel admission"})
}
fn produced(certificate: impl Serialize, subject: Value) -> Value {
    json!({"status":"certified","subject":subject,"certificate":certificate,"evidence_scope":"cas-internal; no kernel admission"})
}
fn admit_producer(n: i128, limit: u128) -> Result<(), Fault> {
    if n.unsigned_abs() > limit {
        Err(Fault::Unknown("ntheory_producer_input_budget"))
    } else {
        Ok(())
    }
}
fn residues(input: Vec<[String; 2]>, limit: u32) -> Result<Vec<(i128, i128)>, Fault> {
    if u64::try_from(input.len()).unwrap_or(u64::MAX) > u64::from(limit) {
        return Err(Fault::Unknown("ntheory_residue_budget"));
    }
    input
        .into_iter()
        .map(|[a, m]| Ok((integer(&a)?, integer(&m)?)))
        .collect()
}
pub(super) fn run(request: Request) -> Result<Value, String> {
    match execute(request) {
        Ok(v) => Ok(v),
        Err(Fault::Error(e)) => Err(e),
        Err(Fault::Invalid(r)) => Ok(json!({"status":"invalid","valid":false,"reason":r})),
        Err(Fault::Unknown(r)) => Ok(json!({"status":"unknown","reason":r})),
    }
}
#[allow(clippy::too_many_lines)] // Exhaustive dispatch over producer/checker pairs.
fn execute(request: Request) -> Result<Value, Fault> {
    if matches!(request.operation, Operation::Capabilities {}) {
        return Ok(
            json!({"status":"ok","operations":OPERATIONS,"integer_encoding":"i128 decimal strings; factorization certifies absolute value","default_limits":{"max_producer_abs":"1000000000","max_certificate_units":4096,"max_certificate_depth":64,"max_residues":256},"limits":"units count nodes plus factor/child slots; depth before conversion; producer magnitude admission only; no native work/time or hard JSON/heap bound","evidence_scope":"cas-internal; no kernel admission","producer_none":"unknown; never a primality, compositeness or inconsistency verdict"}),
        );
    }
    if request.limits.max_certificate_depth > 128 {
        return Err(Fault::Unknown("ntheory_stack_admission"));
    }
    let producer_limit = request
        .limits
        .max_producer_abs
        .parse::<u128>()
        .map_err(|_| Fault::Error("max_producer_abs must be a u128 decimal string".into()))?;
    let mut budget = Budget {
        remaining: request.limits.max_certificate_units as usize,
        max_depth: request.limits.max_certificate_depth,
    };
    let unavailable = Fault::Unknown("ntheory_native_certificate_unavailable");
    Ok(match request.operation {
        Operation::Capabilities {} => unreachable!(),
        Operation::Prime { input } => {
            let n = integer(&input)?;
            admit_producer(n, producer_limit)?;
            if budget.remaining == 0 {
                return Err(Fault::Unknown("ntheory_certificate_budget"));
            }
            let c = native::certify_prime(n).ok_or(unavailable)?;
            if !native::check_primality_certificate(n, &c) {
                return Err(Fault::Invalid("ntheory_producer_replay_failed"));
            }
            produced(
                budget.encode_pratt(&c, 0)?,
                json!({"kind":"prime","input":n.to_string()}),
            )
        }
        Operation::CheckPrime { input, certificate } => {
            let n = integer(&input)?;
            let c = budget.decode_pratt(&certificate, 0)?;
            checked(
                native::check_primality_certificate(n, &c),
                json!({"kind":"prime","input":n.to_string()}),
            )
        }
        Operation::Composite { input } => {
            let n = integer(&input)?;
            admit_producer(n, producer_limit)?;
            budget.charge(1)?;
            let c = native::certify_composite(n).ok_or(unavailable)?;
            if !native::check_composite_certificate(n, &c) {
                return Err(Fault::Invalid("ntheory_producer_replay_failed"));
            }
            produced(
                Composite {
                    divisor: c.divisor.to_string(),
                },
                json!({"kind":"composite","input":n.to_string()}),
            )
        }
        Operation::CheckComposite { input, certificate } => {
            budget.charge(1)?;
            let n = integer(&input)?;
            checked(
                native::check_composite_certificate(
                    n,
                    &native::CompositeCertificate {
                        divisor: integer(&certificate.divisor)?,
                    },
                ),
                json!({"kind":"composite","input":n.to_string()}),
            )
        }
        Operation::Factor { input } => {
            let n = integer(&input)?;
            admit_producer(n, producer_limit)?;
            if budget.remaining == 0 {
                return Err(Fault::Unknown("ntheory_certificate_budget"));
            }
            let c = native::certify_factorization(n).ok_or(unavailable)?;
            if !native::check_factorization_certificate(n, &c) {
                return Err(Fault::Invalid("ntheory_producer_replay_failed"));
            }
            budget.node(0, c.factors.len(), c.primality.len())?;
            let wire = Factorization {
                factors: encode_factors(&c.factors),
                primality: c
                    .primality
                    .iter()
                    .map(|p| budget.encode_pratt(p, 1))
                    .collect::<Result<_, _>>()?,
            };
            produced(
                wire,
                json!({"kind":"prime_factorization_of_absolute_value","input":n.to_string(),"unit":n.signum().to_string()}),
            )
        }
        Operation::CheckFactor { input, certificate } => {
            let n = integer(&input)?;
            budget.node(0, certificate.factors.len(), certificate.primality.len())?;
            let c = native::FactorizationCertificate {
                factors: decode_factors(&certificate.factors)?,
                primality: certificate
                    .primality
                    .iter()
                    .map(|p| budget.decode_pratt(p, 1))
                    .collect::<Result<_, _>>()?,
            };
            checked(
                native::check_factorization_certificate(n, &c),
                json!({"kind":"prime_factorization_of_absolute_value","input":n.to_string(),"unit":n.signum().to_string()}),
            )
        }
        Operation::Crt { residues: input } => {
            let values = residues(input, request.limits.max_residues)?;
            budget.charge(1)?;
            let c = native::certify_crt(&values).ok_or(unavailable)?;
            if !native::check_crt_certificate(&values, &c) {
                return Err(Fault::Invalid("ntheory_producer_replay_failed"));
            }
            produced(
                encode_crt(&c)?,
                json!({"kind":"crt","residues":values.iter().map(|(a,m)|[a.to_string(),m.to_string()]).collect::<Vec<_>>()}),
            )
        }
        Operation::CheckCrt {
            residues: input,
            certificate,
        } => {
            let values = residues(input, request.limits.max_residues)?;
            budget.charge(1)?;
            let c = decode_crt(certificate)?;
            let valid = native::check_crt_certificate(&values, &c);
            checked(
                valid,
                json!({"kind":"crt","residues":values.iter().map(|(a,m)|[a.to_string(),m.to_string()]).collect::<Vec<_>>()}),
            )
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    fn call(operation: Value) -> Value {
        limited(operation, json!({}))
    }
    fn limited(operation: Value, limits: Value) -> Value {
        serde_json::from_str(&crate::cas_json(
            &json!({"op":"number_theory","request":{"operation":operation,"limits":limits}})
                .to_string(),
        ))
        .unwrap()
    }
    #[test]
    fn producer_receipts_round_trip_with_explicit_subjects() {
        for (producer, checker, n) in [
            ("certify_prime", "check_primality_certificate", "131"),
            ("certify_composite", "check_composite_certificate", "91"),
            (
                "certify_factorization",
                "check_factorization_certificate",
                "-360",
            ),
            (
                "certify_factorization",
                "check_factorization_certificate",
                "1",
            ),
            (
                "certify_factorization",
                "check_factorization_certificate",
                "-1",
            ),
        ] {
            let p = call(json!({"op":producer,"input":n}));
            assert_eq!(p["status"], "certified", "{p}");
            assert_eq!(
                call(json!({"op":checker,"input":n,"certificate":p["certificate"]}))["status"],
                "checked"
            );
        }
        assert_eq!(
            call(json!({"op":"certify_factorization","input":"-360"}))["subject"]["unit"],
            "-1"
        );
        let even = (i128::MAX - 1).to_string();
        assert_eq!(
            call(
                json!({"op":"check_composite_certificate","input":even,"certificate":{"divisor":"2"}})
            )["status"],
            "checked"
        );
        for (op, input) in [
            ("certify_prime", "1"),
            ("certify_composite", "7"),
            ("certify_factorization", "0"),
        ] {
            assert_eq!(call(json!({"op":op,"input":input}))["status"], "unknown");
        }
    }
    #[test]
    fn crt_receipts_preserve_both_directions_and_extreme_residues() {
        for input in [
            json!([]),
            json!([["1", "4"], ["3", "6"]]),
            json!([["0", "2"], ["1", "4"]]),
            json!([[i128::MIN.to_string(), "3"]]),
        ] {
            let p = call(json!({"op":"certify_crt","residues":input}));
            assert_eq!(p["status"], "certified", "{p}");
            assert_eq!(
                call(
                    json!({"op":"check_crt_certificate","residues":input,"certificate":p["certificate"]})
                )["status"],
                "checked"
            );
        }
    }
    #[test]
    fn crt_replay_rejects_false_receipts() {
        for (input, c) in [
            (
                json!([[i128::MIN.to_string(), "3"]]),
                json!({"kind":"solution","solution":"2","modulus":"3"}),
            ),
            (
                json!([[i128::MIN.to_string(), "3"], [i128::MAX.to_string(), "3"]]),
                json!({"kind":"inconsistent","left":0,"right":1}),
            ),
            (
                json!([["1", "4"], ["3", "6"]]),
                json!({"kind":"solution","solution":"9","modulus":"24"}),
            ),
            (
                json!([["1", "0"]]),
                json!({"kind":"solution","solution":"0","modulus":"1"}),
            ),
            (
                json!([["1", "3"]]),
                json!({"kind":"inconsistent","left":0,"right":u32::MAX}),
            ),
        ] {
            assert_eq!(
                call(json!({"op":"check_crt_certificate","residues":input,"certificate":c}))["status"],
                "invalid"
            );
        }
    }
    #[test]
    fn wire_admission_precedes_native_receipt_work() {
        assert_eq!(
            limited(
                json!({"op":"certify_prime","input":"7"}),
                json!({"max_producer_abs":"6"})
            )["reason"],
            "ntheory_producer_input_budget"
        );
        assert_eq!(
            limited(
                json!({"op":"certify_composite","input":"9"}),
                json!({"max_certificate_units":0})
            )["reason"],
            "ntheory_certificate_budget"
        );
        assert_eq!(
            limited(
                json!({"op":"certify_crt","residues":[["1","3"]]}),
                json!({"max_residues":0})
            )["reason"],
            "ntheory_residue_budget"
        );
        let c = call(json!({"op":"certify_prime","input":"7"}))["certificate"].clone();
        assert_eq!(
            limited(
                json!({"op":"check_primality_certificate","input":"7","certificate":c}),
                json!({"max_certificate_depth":0})
            )["reason"],
            "ntheory_certificate_depth"
        );
        assert_eq!(
            call(
                json!({"op":"check_factorization_certificate","input":"1","certificate":{"factors":[["1",u32::MAX]],"primality":[]}})
            )["status"],
            "invalid"
        );
        assert_eq!(
            call(json!({"op":"certify_prime","input":"not-an-integer"}))["status"],
            "error"
        );
        assert_eq!(
            call(json!({"op":"certify_crt","residues":[["0","0"]]}))["status"],
            "unknown"
        );
    }
}
