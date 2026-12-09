//! Arbitrary-precision native formal series and statement-bound identity replay.
#[path = "cas_fps_analytic.rs"]
pub(super) mod analytic;

#[path = "cas_fps_sequences.rs"]
pub(super) mod sequences;

use super::{Failure, Fraction, resources};
use axeyum_arith::big::{BigRational, One, Zero};
use axeyum_cas::fps::{FormalPowerSeries as Series, RecurrenceCertificate, TruncationIdentity};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

#[derive(Debug, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
struct Limits {
    max_order: u32,
    max_coefficients: u32,
    max_component_bits: u32,
    max_estimated_work_bits: String,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            max_order: 128,
            max_coefficients: 65_536,
            max_component_bits: 1_048_576,
            max_estimated_work_bits: "8589934592".into(),
        }
    }
}
#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct WireSeries {
    order: u32,
    coefficients: Vec<Fraction>,
}
#[derive(Debug, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum Certificate {
    Inverse {
        series: WireSeries,
        inverse: WireSeries,
        order: u32,
    },
    Reversion {
        series: WireSeries,
        reversion: WireSeries,
        order: u32,
    },
    RationalExpansion {
        numerator: Vec<Fraction>,
        denominator: Vec<Fraction>,
        expansion: WireSeries,
        order: u32,
    },
    Recurrence {
        coefficients: Vec<Fraction>,
        terms: Vec<Fraction>,
        order: u32,
        terms_fitted: u32,
    },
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
        #[serde(tag="op", deny_unknown_fields)]
        enum Operation { $( #[serde(rename=$wire)] $name { $( $field: $ty ),* } ),* }
        const OPERATIONS: &[&str] = &[ $( $wire ),* ];
    };
}
operations! {
    Capabilities => "capabilities" {},
    Construct => "from_coefficients" { input: WireSeries },
    Zero => "zero" { order: u32 },
    One => "one" { order: u32 },
    Constant => "constant" { value: Fraction, order: u32 },
    Identity => "identity" { order: u32 },
    Coefficient => "coefficient" { input: WireSeries, index: u32 },
    Truncate => "truncate" { input: WireSeries, order: u32 },
    Add => "add" { left: WireSeries, right: WireSeries },
    Sub => "sub" { left: WireSeries, right: WireSeries },
    Mul => "mul" { left: WireSeries, right: WireSeries },
    Neg => "neg" { input: WireSeries },
    Scale => "scale" { input: WireSeries, factor: Fraction },
    ShiftLeft => "shift_left" { input: WireSeries, amount: u32 },
    ShiftRight => "shift_right" { input: WireSeries, amount: u32 },
    Derivative => "derivative" { input: WireSeries },
    Integral => "integral" { input: WireSeries },
    Compose => "compose" { outer: WireSeries, inner: WireSeries },
    Inverse => "inverse" { input: WireSeries },
    Reversion => "reversion" { input: WireSeries },
    RationalExpansion => "rational_expansion" { numerator: Vec<Fraction>, denominator: Vec<Fraction>, order: u32 },
    FromRecurrence => "from_recurrence" { coefficients: Vec<Fraction>, initial_terms: Vec<Fraction>, order: u32 },
    Check => "check" { certificate: Certificate },
}
fn wire_fraction(c: &BigRational) -> Fraction {
    Fraction {
        numerator: c.numer().to_string(),
        denominator: c.denom().to_string(),
    }
}
fn wire(series: &Series) -> WireSeries {
    WireSeries {
        order: series.order() as u32,
        coefficients: series.coefficients().iter().map(wire_fraction).collect(),
    }
}
impl From<&TruncationIdentity> for Certificate {
    fn from(c: &TruncationIdentity) -> Self {
        match c {
            TruncationIdentity::Inverse {
                series,
                inverse,
                order,
            } => Self::Inverse {
                series: wire(series),
                inverse: wire(inverse),
                order: *order as u32,
            },
            TruncationIdentity::Reversion {
                series,
                reversion,
                order,
            } => Self::Reversion {
                series: wire(series),
                reversion: wire(reversion),
                order: *order as u32,
            },
            TruncationIdentity::RationalExpansion {
                numerator,
                denominator,
                expansion,
                order,
            } => Self::RationalExpansion {
                numerator: numerator.iter().map(wire_fraction).collect(),
                denominator: denominator.iter().map(wire_fraction).collect(),
                expansion: wire(expansion),
                order: *order as u32,
            },
        }
    }
}
impl From<&RecurrenceCertificate> for Certificate {
    fn from(c: &RecurrenceCertificate) -> Self {
        Self::Recurrence {
            coefficients: c.coefficients.iter().map(wire_fraction).collect(),
            terms: c.terms.iter().map(wire_fraction).collect(),
            order: c.order as u32,
            terms_fitted: c.terms_fitted as u32,
        }
    }
}
#[derive(Debug)]
struct Fault(Value);
impl From<Failure> for Fault {
    fn from(f: Failure) -> Self {
        Self(f.response())
    }
}
type Reply<T> = Result<T, Fault>;
fn unknown(reason: &str) -> Value {
    json!({"status":"unknown","reason":reason})
}
fn limited(reason: &str) -> Fault {
    Fault(unknown(reason))
}
fn invalid(detail: &str) -> Fault {
    Fault(json!({"status":"invalid","detail":detail}))
}
fn overflow() -> Fault {
    limited("fps_work_budget")
}
fn sum(a: u64, b: u64) -> Reply<u64> {
    a.checked_add(b).ok_or_else(overflow)
}
fn product(a: u64, b: u64) -> Reply<u64> {
    a.checked_mul(b).ok_or_else(overflow)
}
fn log(n: u64) -> u64 {
    u64::from(64 - n.saturating_sub(1).leading_zeros())
}
fn addressable(order: usize) -> Reply<usize> {
    let count = order
        .checked_add(1)
        .ok_or_else(|| limited("fps_address_space_limit"))?;
    let slot = size_of::<BigRational>()
        .max(size_of::<Value>())
        .max(size_of::<Fraction>());
    if count > isize::MAX as usize / slot {
        return Err(limited("fps_address_space_limit"));
    }
    Ok(count)
}
// A common-denominator magnitude estimate: maximum numerator bits plus the
// sum of non-unit denominator bits. Zero coefficients contribute no growth.
fn magnitude(coefficients: &[BigRational]) -> Reply<u64> {
    let mut numerator = 0;
    let mut denominator = 0;
    for c in coefficients.iter().filter(|c| !c.is_zero()) {
        numerator = numerator.max(c.numer().bits());
        if !c.denom().is_one() {
            denominator = sum(denominator, c.denom().bits())?;
        }
    }
    sum(numerator, denominator)
}
fn degree(series: &Series) -> usize {
    series
        .coefficients()
        .iter()
        .rposition(|c| !c.is_zero())
        .unwrap_or(0)
}
enum Expected<'a> {
    Inverse(&'a Series),
    Reversion(&'a Series),
    RationalExpansion {
        numerator: &'a [BigRational],
        denominator: &'a [BigRational],
        order: usize,
    },
}
struct Budget<'a> {
    limits: &'a Limits,
    global: &'a resources::Limits,
    remaining: u64,
    initial: u64,
    coefficients: u64,
}
impl<'a> Budget<'a> {
    fn new(limits: &'a Limits, global: &'a resources::Limits) -> Reply<Self> {
        let work=limits.max_estimated_work_bits.parse::<u64>().map_err(|_|Fault(json!({"status":"error","detail":"max_estimated_work_bits must be a u64 decimal string"})))?;
        Ok(Self {
            limits,
            global,
            remaining: work,
            initial: work,
            coefficients: u64::from(limits.max_coefficients),
        })
    }
    fn order(&self, order: usize) -> Reply<u64> {
        if order > self.limits.max_order as usize {
            return Err(limited("fps_order_budget"));
        }
        Ok(addressable(order)? as u64)
    }
    fn charge(&mut self, amount: u64) -> Reply<()> {
        self.remaining=self.remaining.checked_sub(amount).ok_or_else(|| {
            let required=(self.initial-self.remaining).checked_add(amount).map(|n|n.to_string());
            Fault(json!({"status":"unknown","reason":"fps_work_budget","required_work_bits":required}))
        })?;
        Ok(())
    }
    fn work(&mut self, units: u64, width: u64) -> Reply<()> {
        self.charge(product(product(units, sum(width, 64)?)?, 8)?)
    }
    fn raw(&mut self, values: Vec<Fraction>) -> Reply<Vec<BigRational>> {
        self.coefficients = self
            .coefficients
            .checked_sub(values.len() as u64)
            .ok_or_else(|| limited("fps_coefficient_budget"))?;
        for value in &values {
            for text in [&value.numerator, &value.denominator] {
                resources::literal(text, self.global)?;
                let digits = text
                    .trim_start_matches(['+', '-'])
                    .trim_start_matches('0')
                    .len() as u64;
                let bits = (sum(product(digits, 3322)?, 999)? / 1000).max(1);
                if bits > u64::from(self.limits.max_component_bits) {
                    return Err(limited("fps_component_bit_budget"));
                }
                self.charge(sum(product(text.len() as u64, 4)?, bits)?)?;
            }
        }
        values
            .into_iter()
            .map(|v| v.big_limited(self.global).map_err(Fault::from))
            .collect()
    }
    fn series(&mut self, input: WireSeries, strict: bool) -> Reply<Series> {
        let n = self.order(input.order as usize)?;
        if strict && input.coefficients.len() as u64 != n {
            return Err(Fault(
                json!({"status":"rejected","reason":"fps_noncanonical_certificate_series"}),
            ));
        }
        let values = self.raw(input.coefficients)?;
        self.work(sum(n, values.len() as u64)?, magnitude(&values)?)?;
        Ok(Series::from_coefficients(&values, input.order as usize))
    }
    fn operation(&mut self, order: usize, width: u64, units: u64, growth: u64) -> Reply<()> {
        let n = self.order(order)?;
        let estimate = product(4, product(growth, sum(width, sum(log(n), 1)?)?)?)?;
        self.work(units, estimate)
    }
    fn product_work(&mut self, a: &Series, b: &Series) -> Reply<()> {
        let order = a.order().min(b.order());
        let n = self.order(order)?;
        self.operation(
            order,
            sum(magnitude(a.coefficients())?, magnitude(b.coefficients())?)?,
            product(n, n)?,
            1,
        )
    }
    fn compose_work(&mut self, a: &Series, b: &Series) -> Reply<()> {
        let order = a.order().min(b.order());
        let n = self.order(order)?;
        let stages = sum(degree(a).min(order) as u64, 2)?;
        self.operation(
            order,
            sum(magnitude(a.coefficients())?, magnitude(b.coefficients())?)?,
            product(product(n, n)?, stages)?,
            n,
        )
    }
    fn wire(&mut self, series: &Series) -> Reply<WireSeries> {
        let n = self.order(series.order())?;
        self.work(n, magnitude(series.coefficients())?)?;
        Ok(wire(series))
    }
    fn computed(&mut self, series: &Series) -> Reply<Value> {
        Ok(json!({"status":"computed","series":self.wire(series)?}))
    }
    fn identity_work(&mut self, certificate: &TruncationIdentity) -> Reply<()> {
        match certificate {
            TruncationIdentity::Inverse {
                series, inverse, ..
            } => self.product_work(series, inverse)?,
            TruncationIdentity::Reversion {
                series, reversion, ..
            } => self.compose_work(series, reversion)?,
            TruncationIdentity::RationalExpansion {
                numerator,
                denominator,
                expansion,
                order,
            } => {
                let n = self.order(*order)?;
                self.operation(
                    *order,
                    sum(
                        sum(magnitude(numerator)?, magnitude(denominator)?)?,
                        magnitude(expansion.coefficients())?,
                    )?,
                    product(n, n)?,
                    1,
                )?;
            }
        }
        Ok(())
    }
    fn verify_identity(&mut self, certificate: &TruncationIdentity) -> Reply<bool> {
        self.identity_work(certificate)?;
        Ok(certificate.verify().is_ok())
    }
    fn verify_recurrence(&mut self, c: &RecurrenceCertificate) -> Reply<bool> {
        self.order(c.order)?;
        // terms_fitted is checked as data, not used as an allocation/work count.
        let count = c.terms.len() as u64;
        let width = sum(magnitude(&c.coefficients)?, magnitude(&c.terms)?)?;
        self.work(
            product(count, sum(c.coefficients.len() as u64, 1)?)?,
            product(4, sum(width, log(count))?)?,
        )?;
        Ok(c.verify().is_ok())
    }
    fn publish(
        &mut self,
        certificate: &TruncationIdentity,
        result: &Series,
        expected: Expected<'_>,
    ) -> Reply<Value> {
        let bound = match (certificate, expected) {
            (
                TruncationIdentity::Inverse {
                    series,
                    inverse,
                    order,
                },
                Expected::Inverse(input),
            ) => series == input && inverse == result && *order == input.order(),
            (
                TruncationIdentity::Reversion {
                    series,
                    reversion,
                    order,
                },
                Expected::Reversion(input),
            ) => series == input && reversion == result && *order == input.order(),
            (
                TruncationIdentity::RationalExpansion {
                    numerator,
                    denominator,
                    expansion,
                    order,
                },
                Expected::RationalExpansion {
                    numerator: p,
                    denominator: q,
                    order: n,
                },
            ) => numerator == p && denominator == q && expansion == result && *order == n,
            _ => false,
        };
        if !bound {
            return Err(Fault(
                json!({"status":"error","detail":"native series certificate describes a different statement"}),
            ));
        }
        if !self.verify_identity(certificate)? {
            return Err(Fault(
                json!({"status":"error","detail":"native series certificate failed revalidation"}),
            ));
        }
        self.work(
            self.order(result.order())?,
            magnitude(result.coefficients())?,
        )?;
        Ok(
            json!({"status":"certified","assurance":"fps_identity_rechecked","series":self.wire(result)?,"certificate":Certificate::from(certificate)}),
        )
    }
    fn decode_identity(&mut self, certificate: Certificate) -> Reply<TruncationIdentity> {
        Ok(match certificate {
            Certificate::Inverse {
                series,
                inverse,
                order,
            } => {
                self.order(order as usize)?;
                TruncationIdentity::Inverse {
                    series: self.series(series, true)?,
                    inverse: self.series(inverse, true)?,
                    order: order as usize,
                }
            }
            Certificate::Reversion {
                series,
                reversion,
                order,
            } => {
                self.order(order as usize)?;
                TruncationIdentity::Reversion {
                    series: self.series(series, true)?,
                    reversion: self.series(reversion, true)?,
                    order: order as usize,
                }
            }
            Certificate::RationalExpansion {
                numerator,
                denominator,
                expansion,
                order,
            } => {
                self.order(order as usize)?;
                TruncationIdentity::RationalExpansion {
                    numerator: self.raw(numerator)?,
                    denominator: self.raw(denominator)?,
                    expansion: self.series(expansion, true)?,
                    order: order as usize,
                }
            }
            Certificate::Recurrence { .. } => {
                return Err(Fault(
                    json!({"status":"rejected","reason":"fps_identity_certificate_required"}),
                ));
            }
        })
    }
    fn decode_recurrence(&mut self, certificate: Certificate) -> Reply<RecurrenceCertificate> {
        let Certificate::Recurrence {
            coefficients,
            terms,
            order,
            terms_fitted,
        } = certificate
        else {
            return Err(Fault(
                json!({"status":"rejected","reason":"sequence_recurrence_certificate_required"}),
            ));
        };
        self.order(order as usize)?;
        Ok(RecurrenceCertificate {
            coefficients: self.raw(coefficients)?,
            terms: self.raw(terms)?,
            order: order as usize,
            terms_fitted: terms_fitted as usize,
        })
    }
    fn check(&mut self, certificate: Certificate) -> Reply<Value> {
        let (valid, kind, order) = match certificate {
            c @ Certificate::Recurrence { .. } => {
                let c = self.decode_recurrence(c)?;
                (self.verify_recurrence(&c)?, "recurrence", c.order as u32)
            }
            c => {
                let c = self.decode_identity(c)?;
                let kind = match &c {
                    TruncationIdentity::Inverse { .. } => "inverse",
                    TruncationIdentity::Reversion { .. } => "reversion",
                    TruncationIdentity::RationalExpansion { .. } => "rational_expansion",
                };
                (self.verify_identity(&c)?, kind, c.order() as u32)
            }
        };
        if !valid {
            return Ok(json!({"status":"rejected","reason":"fps_certificate_rejected"}));
        }
        Ok(
            json!({"status":"verified","assurance":"fps_identity_rechecked","kind":kind,"order":order}),
        )
    }
    #[allow(clippy::too_many_lines)] // Exhaustive dispatch over the domain's wire operations.
    fn execute(&mut self, operation: Operation) -> Reply<Value> {
        let binary = match &operation {
            Operation::Add { .. } => 0,
            Operation::Sub { .. } => 1,
            _ => 2,
        };
        let shift_left = matches!(&operation, Operation::ShiftLeft { .. });
        let revert = matches!(&operation, Operation::Reversion { .. });
        Ok(match operation {
            Operation::Capabilities {} => {
                json!({"status":"ok","operations":OPERATIONS,"default_limits":Limits::default(),
                "coefficients":"arbitrary-precision rational decimal components, low degree first; no IR promotion pool",
                "order":"known coefficients 0..=order; binary operations take the minimum input order",
                "claims":"finite truncation identities or recurrence equations, not kernel proofs or analytic convergence",
                "work_scope":"conservative nominal rational-operation/coefficient-bit volume; not a CPU or heap cap"})
            }
            Operation::Construct { input } => {
                let s = self.series(input, false)?;
                self.computed(&s)?
            }
            Operation::Zero { order }
            | Operation::One { order }
            | Operation::Identity { order } => {
                let n = self.order(order as usize)?;
                self.work(n, 1)?;
                let s = match operation {
                    Operation::Zero { .. } => Series::zero(order as usize),
                    Operation::One { .. } => Series::one(order as usize),
                    _ => Series::identity(order as usize),
                };
                self.computed(&s)?
            }
            Operation::Constant { value, order } => {
                let n = self.order(order as usize)?;
                let value = self.raw(vec![value])?.remove(0);
                self.work(n, magnitude(std::slice::from_ref(&value))?)?;
                self.computed(&Series::constant(&value, order as usize))?
            }
            Operation::Coefficient { input, index } => {
                let s = self.series(input, false)?;
                s.coefficient(index as usize).map_or_else(
                    || unknown("fps_coefficient_unknown"),
                    |c| json!({"status":"computed","value":wire_fraction(c)}),
                )
            }
            Operation::Truncate { input, order } => {
                let s = self.series(input, false)?;
                self.work(self.order(s.order())?, magnitude(s.coefficients())?)?;
                self.computed(&s.truncated(order as usize))?
            }
            Operation::Add { left, right }
            | Operation::Sub { left, right }
            | Operation::Mul { left, right } => {
                let a = self.series(left, false)?;
                let b = self.series(right, false)?;
                self.product_work(&a, &b)?;
                let result = match binary {
                    0 => a.add(&b),
                    1 => a.sub(&b),
                    _ => a.mul(&b),
                };
                self.computed(&result)?
            }
            Operation::Neg { input } => {
                let s = self.series(input, false)?;
                self.work(self.order(s.order())?, magnitude(s.coefficients())?)?;
                self.computed(&s.neg())?
            }
            Operation::Scale { input, factor } => {
                let s = self.series(input, false)?;
                let factor = self.raw(vec![factor])?.remove(0);
                self.operation(
                    s.order(),
                    sum(
                        magnitude(s.coefficients())?,
                        magnitude(std::slice::from_ref(&factor))?,
                    )?,
                    self.order(s.order())?,
                    1,
                )?;
                self.computed(&s.scale(&factor))?
            }
            Operation::ShiftLeft { input, amount } | Operation::ShiftRight { input, amount } => {
                let s = self.series(input, false)?;
                self.work(self.order(s.order())?, magnitude(s.coefficients())?)?;
                if shift_left {
                    let result = if amount as usize > s.order() {
                        Series::zero(s.order())
                    } else {
                        s.mul_by_x_pow(amount as usize)
                    };
                    self.computed(&result)?
                } else {
                    match s.div_by_x_pow(amount as usize) {
                        Some(result) => self.computed(&result)?,
                        None => unknown("fps_native_decline"),
                    }
                }
            }
            Operation::Derivative { input } => {
                let s = self.series(input, false)?;
                if s.order() == 0 {
                    return Ok(unknown("fps_derivative_precision"));
                }
                self.operation(
                    s.order(),
                    magnitude(s.coefficients())?,
                    self.order(s.order())?,
                    1,
                )?;
                self.computed(&s.derivative())?
            }
            Operation::Integral { input } => {
                let s = self.series(input, false)?;
                let order = s
                    .order()
                    .checked_add(1)
                    .ok_or_else(|| limited("fps_address_space_limit"))?;
                self.operation(order, magnitude(s.coefficients())?, self.order(order)?, 1)?;
                self.computed(&s.integral())?
            }
            Operation::Compose { outer, inner } => {
                let a = self.series(outer, false)?;
                let b = self.series(inner, false)?;
                self.compose_work(&a, &b)?;
                match a.compose(&b) {
                    Some(s) => self.computed(&s)?,
                    None => unknown("fps_native_decline"),
                }
            }
            Operation::Inverse { input } | Operation::Reversion { input } => {
                let s = self.series(input, false)?;
                let n = self.order(s.order())?;
                let units = if revert {
                    product(product(n, n)?, product(n, sum(degree(&s) as u64, 2)?)?)?
                } else {
                    product(n, n)?
                };
                self.operation(
                    s.order(),
                    magnitude(s.coefficients())?,
                    units,
                    if revert { product(n, n)? } else { sum(n, 1)? },
                )?;
                let produced = if revert { s.reversion() } else { s.inverse() };
                match produced {
                    None => unknown("fps_native_decline"),
                    Some((result, c)) => {
                        let expected = if revert {
                            Expected::Reversion(&s)
                        } else {
                            Expected::Inverse(&s)
                        };
                        self.publish(&c, &result, expected)?
                    }
                }
            }
            Operation::RationalExpansion {
                numerator,
                denominator,
                order,
            } => {
                let n = self.order(order as usize)?;
                let p = self.raw(numerator)?;
                let q = self.raw(denominator)?;
                self.operation(
                    order as usize,
                    sum(magnitude(&p)?, magnitude(&q)?)?,
                    product(2, product(n, n)?)?,
                    sum(n, 1)?,
                )?;
                match Series::from_rational_function(&p, &q, order as usize) {
                    None => unknown("fps_native_decline"),
                    Some((s, c)) => self.publish(
                        &c,
                        &s,
                        Expected::RationalExpansion {
                            numerator: &p,
                            denominator: &q,
                            order: order as usize,
                        },
                    )?,
                }
            }
            Operation::FromRecurrence {
                coefficients,
                initial_terms,
                order,
            } => {
                let n = self.order(order as usize)?;
                let coefficients = self.raw(coefficients)?;
                let initial = self.raw(initial_terms)?;
                let prefix = initial.len().min(n as usize);
                if prefix > coefficients.len() {
                    let c = RecurrenceCertificate::new(
                        coefficients.clone(),
                        initial[..prefix].to_vec(),
                    );
                    if !self.verify_recurrence(&c)? {
                        return Err(invalid("initial terms contradict the recurrence"));
                    }
                }
                self.operation(
                    order as usize,
                    sum(magnitude(&coefficients)?, magnitude(&initial)?)?,
                    product(n, sum(coefficients.len() as u64, 1)?)?,
                    sum(n, 1)?,
                )?;
                let specification = RecurrenceCertificate::new(coefficients, Vec::new());
                match Series::from_recurrence(&specification, &initial, order as usize) {
                    None => unknown("fps_native_decline"),
                    Some((s, c)) => {
                        let bound = c.coefficients == specification.coefficients
                            && c.terms == s.coefficients()
                            && c.terms[..prefix] == initial[..prefix]
                            && c.order == specification.order
                            && c.terms_fitted == n as usize;
                        if !bound {
                            return Err(Fault(
                                json!({"status":"error","detail":"native recurrence certificate describes a different statement"}),
                            ));
                        }
                        if !self.verify_recurrence(&c)? {
                            return Err(Fault(
                                json!({"status":"error","detail":"native recurrence certificate failed revalidation"}),
                            ));
                        }
                        json!({"status":"certified","assurance":"fps_identity_rechecked","series":self.wire(&s)?,"certificate":Certificate::from(&c),"equations_checked":c.equations_checked()})
                    }
                }
            }
            Operation::Check { certificate } => self.check(certificate)?,
        })
    }
}
pub(super) fn run(request: Request, global: &resources::Limits) -> Value {
    let Request { limits, operation } = request;
    let mut result = match Budget::new(&limits, global) {
        Err(f) => f.0,
        Ok(mut b) => {
            let result = b.execute(operation);
            let mut value = result.unwrap_or_else(|f| f.0);
            value["work_bits_used"] = json!((b.initial - b.remaining).to_string());
            value
        }
    };
    result["effective_limits"] = json!(limits);
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    fn f(n: impl ToString) -> Value {
        json!({"numerator":n.to_string(),"denominator":"1"})
    }
    fn s(order: u32, coefficients: &[i32]) -> Value {
        json!({"order":order,"coefficients":coefficients.iter().map(f).collect::<Vec<_>>()})
    }
    fn call(operation: Value, limits: Value) -> Value {
        serde_json::from_str(&super::super::cas_json(
            &json!({"op":"fps","request":{"operation":operation,"limits":limits}}).to_string(),
        ))
        .unwrap()
    }
    #[test]
    fn native_ring_precision_and_large_shifts_are_preserved() {
        let a = s(3, &[1, 2]);
        let b = s(1, &[3, 4]);
        assert_eq!(
            call(json!({"op":"add","left":a,"right":b}), json!({}))["series"],
            s(1, &[4, 6])
        );
        assert_eq!(
            call(json!({"op":"sub","left":a,"right":b}), json!({}))["series"],
            s(1, &[-2, -2])
        );
        assert_eq!(
            call(json!({"op":"mul","left":a,"right":b}), json!({}))["series"],
            s(1, &[3, 10])
        );
        assert_eq!(
            call(
                json!({"op":"shift_left","input":a,"amount":u32::MAX}),
                json!({})
            )["series"],
            s(3, &[0, 0, 0, 0])
        );
        assert_eq!(
            call(
                json!({"op":"shift_right","input":s(3,&[0,0,2,3]),"amount":2}),
                json!({})
            )["series"],
            s(1, &[2, 3])
        );
        assert_eq!(
            call(json!({"op":"derivative","input":s(0,&[1])}), json!({}))["reason"],
            "fps_derivative_precision"
        );
        assert_eq!(
            call(
                json!({"op":"derivative","input":s(3,&[1,2,3,4])}),
                json!({})
            )["series"],
            s(2, &[2, 6, 12])
        );
        assert_eq!(
            call(
                json!({"op":"coefficient","input":a,"index":u32::MAX}),
                json!({})
            )["reason"],
            "fps_coefficient_unknown"
        );
        let big = "1".to_owned() + &"0".repeat(100);
        assert_eq!(
            call(
                json!({"op":"from_coefficients","input":{"order":0,"coefficients":[f(&big)]}}),
                json!({})
            )["series"]["coefficients"],
            json!([f(&big)])
        );
    }
    #[test]
    fn producers_return_reusable_checked_identity_and_recurrence_data() {
        for operation in [
            json!({"op":"inverse","input":s(8,&[1,-1])}),
            json!({"op":"reversion","input":s(8,&[0,1,1])}),
            json!({"op":"rational_expansion","numerator":[f(1)],"denominator":[f(1),f(-1),f(-1)],"order":8}),
            json!({"op":"from_recurrence","coefficients":[f(1),f(1)],"initial_terms":[f(0),f(1)],"order":8}),
        ] {
            let result = call(operation, json!({}));
            assert_eq!(result["status"], "certified", "{result}");
            assert_eq!(
                call(
                    json!({"op":"check","certificate":result["certificate"]}),
                    json!({})
                )["status"],
                "verified"
            );
        }
        let result = call(json!({"op":"inverse","input":s(128,&[1,-1])}), json!({}));
        assert_eq!(result["status"], "certified", "{result}");
        assert!(
            result["series"]["coefficients"]
                .as_array()
                .unwrap()
                .iter()
                .all(|x| x == &f(1))
        );
    }
    #[test]
    fn stored_certificates_preserve_rejected_data_and_metadata() {
        let valid =
            call(json!({"op":"inverse","input":s(3,&[1,-1])}), json!({}))["certificate"].clone();
        let mut changed = valid.clone();
        changed["inverse"]["coefficients"][1] = f(2);
        assert_eq!(
            call(json!({"op":"check","certificate":changed}), json!({}))["status"],
            "rejected"
        );
        changed = valid.clone();
        changed["order"] = json!(2);
        assert_eq!(
            call(json!({"op":"check","certificate":changed}), json!({}))["status"],
            "rejected"
        );
        changed = valid;
        changed["series"]["coefficients"]
            .as_array_mut()
            .unwrap()
            .push(f(0));
        assert_eq!(
            call(json!({"op":"check","certificate":changed}), json!({}))["status"],
            "rejected"
        );
        for certificate in [
            json!({"kind":"recurrence","coefficients":[f(1)],"terms":[f(1),f(2)],"order":1,"terms_fitted":2}),
            json!({"kind":"recurrence","coefficients":[f(1)],"terms":[f(1),f(1)],"order":1,"terms_fitted":99}),
            json!({"kind":"recurrence","coefficients":[f(1)],"terms":[f(1)],"order":1,"terms_fitted":1}),
        ] {
            assert_eq!(
                call(json!({"op":"check","certificate":certificate}), json!({}))["status"],
                "rejected"
            );
        }
    }
    #[test]
    fn producer_binding_cannot_be_replaced_by_an_unrelated_valid_identity() {
        let limits = Limits::default();
        let global = resources::Limits::default();
        let mut b = Budget::new(&limits, &global).unwrap();
        let (result, certificate) = Series::one(2).inverse().unwrap();
        assert_eq!(
            b.publish(
                &certificate,
                &result,
                Expected::Inverse(&Series::one(2).neg())
            )
            .unwrap_err()
            .0["status"],
            "error"
        );
    }
    #[test]
    fn admission_limits_have_raised_and_empty_positive_controls() {
        assert_eq!(
            call(json!({"op":"zero","order":3}), json!({"max_order":2}))["reason"],
            "fps_order_budget"
        );
        assert_eq!(
            call(
                json!({"op":"from_coefficients","input":s(1,&[1,2])}),
                json!({"max_coefficients":1})
            )["reason"],
            "fps_coefficient_budget"
        );
        assert_eq!(
            call(
                json!({"op":"constant","value":f(1000),"order":0}),
                json!({"max_component_bits":2})
            )["reason"],
            "fps_component_bit_budget"
        );
        assert_eq!(
            call(
                json!({"op":"zero","order":0}),
                json!({"max_estimated_work_bits":"0"})
            )["reason"],
            "fps_work_budget"
        );
        assert_eq!(
            call(json!({"op":"zero","order":3}), json!({"max_order":3}))["series"],
            s(3, &[0, 0, 0, 0])
        );
        assert_eq!(
            call(json!({"op":"zero","order":u32::MAX}), json!({}))["reason"],
            "fps_order_budget"
        );
        assert_eq!(
            call(
                json!({"op":"capabilities"}),
                json!({"max_estimated_work_bits":"bad"})
            )["status"],
            "error"
        );
        for operation in [
            json!({"op":"inverse","input":s(3,&[0,1])}),
            json!({"op":"reversion","input":s(3,&[1,1])}),
            json!({"op":"compose","outer":s(3,&[1,1]),"inner":s(3,&[1])}),
            json!({"op":"shift_right","input":s(3,&[1]),"amount":1}),
        ] {
            assert_eq!(call(operation, json!({}))["reason"], "fps_native_decline");
        }
    }
    #[test]
    fn vector_capacity_is_checked_before_native_construction() {
        assert!(addressable(0).is_ok());
        assert!(addressable(usize::MAX).is_err());
        assert!(addressable(isize::MAX as usize).is_err());
    }
}
