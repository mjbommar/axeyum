//! Native analytic-series certificates with explicit finite-sample scope.
use super::{
    Budget, Fault, Fraction, Reply, addressable, limited, log, magnitude, product, resources, sum,
    wire_fraction,
};
use axeyum_arith::big::{BigRational, Zero};
use axeyum_cas::{fps_amplitude as amp, fps_analytic as native};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

#[derive(Debug, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
struct Limits {
    max_polynomial_degree: u32,
    max_analysis_degree: u32,
    max_factors: u32,
    max_total_multiplicity: u32,
    max_sample_index: u32,
    max_samples: u32,
    max_coefficients: u32,
    max_component_bits: u32,
    max_estimated_work_bits: String,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            max_polynomial_degree: 32,
            max_analysis_degree: 512,
            max_factors: 32,
            max_total_multiplicity: 32,
            max_sample_index: 2048,
            max_samples: 128,
            max_coefficients: 65536,
            max_component_bits: 1048576,
            max_estimated_work_bits: "1125899906842624".into(),
        }
    }
}
impl Limits {
    fn shared(&self) -> super::Limits {
        super::Limits {
            max_order: self
                .max_polynomial_degree
                .max(self.max_analysis_degree)
                .max(self.max_sample_index),
            max_coefficients: self.max_coefficients,
            max_component_bits: self.max_component_bits,
            max_estimated_work_bits: self.max_estimated_work_bits.clone(),
        }
    }
}
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Request {
    #[serde(default)]
    limits: Limits,
    operation: Operation,
}
#[derive(Debug, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
enum Operation {
    Capabilities {},
    RadiusOfConvergence {
        numerator: Vec<Fraction>,
        denominator: Vec<Fraction>,
    },
    CoefficientAsymptotics {
        numerator: Vec<Fraction>,
        denominator: Vec<Fraction>,
        base: u32,
    },
    DominantPoleAmplitude {
        numerator: Vec<Fraction>,
        denominator: Vec<Fraction>,
        base: u32,
    },
    Check {
        certificate: Certificate,
    },
}
const OPERATIONS: &[&str] = &[
    "capabilities",
    "radius_of_convergence",
    "coefficient_asymptotics",
    "dominant_pole_amplitude",
    "check",
];
fn wp(p: &[BigRational]) -> Vec<Fraction> {
    p.iter().map(wire_fraction).collect()
}
fn scalar(value: Fraction, b: &mut Budget<'_>) -> Reply<BigRational> {
    Ok(b.raw(vec![value])?.remove(0))
}
fn bounded(actual: usize, limit: u32, reason: &str) -> Reply<()> {
    if actual > limit as usize {
        Err(limited(reason))
    } else {
        Ok(())
    }
}
fn polynomial(values: Vec<Fraction>, cap: u32, b: &mut Budget<'_>) -> Reply<Vec<BigRational>> {
    bounded(
        values.len().saturating_sub(1),
        cap,
        "analytic_degree_budget",
    )?;
    addressable(values.len().saturating_sub(1))?;
    b.raw(values)
}
#[derive(Debug, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
enum Route {
    AllRealRoots,
    ConjugatePair,
    PairwiseResultant,
    ReciprocalCauchy,
}
impl From<&native::ModulusRoute> for Route {
    fn from(r: &native::ModulusRoute) -> Self {
        match r {
            native::ModulusRoute::AllRealRoots => Self::AllRealRoots,
            native::ModulusRoute::ConjugatePair => Self::ConjugatePair,
            native::ModulusRoute::PairwiseResultant => Self::PairwiseResultant,
            native::ModulusRoute::ReciprocalCauchy => Self::ReciprocalCauchy,
        }
    }
}
impl Route {
    fn native(self) -> native::ModulusRoute {
        match self {
            Self::AllRealRoots => native::ModulusRoute::AllRealRoots,
            Self::ConjugatePair => native::ModulusRoute::ConjugatePair,
            Self::PairwiseResultant => native::ModulusRoute::PairwiseResultant,
            Self::ReciprocalCauchy => native::ModulusRoute::ReciprocalCauchy,
        }
    }
}
#[derive(Debug, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum RadiusValue {
    Infinite {},
    Exact {
        value: Fraction,
    },
    LowerBound {
        value: Fraction,
    },
    Algebraic {
        polynomial: Vec<Fraction>,
        coarse_lower: Fraction,
        coarse_upper: Fraction,
        lower: Fraction,
        upper: Fraction,
    },
}
impl From<&native::RadiusOfConvergence> for RadiusValue {
    fn from(c: &native::RadiusOfConvergence) -> Self {
        match c {
            native::RadiusOfConvergence::Infinite => Self::Infinite {},
            native::RadiusOfConvergence::Exact(value) => Self::Exact {
                value: wire_fraction(value),
            },
            native::RadiusOfConvergence::LowerBound(value) => Self::LowerBound {
                value: wire_fraction(value),
            },
            native::RadiusOfConvergence::Algebraic(c) => Self::Algebraic {
                polynomial: wp(&c.polynomial),
                coarse_lower: wire_fraction(&c.coarse_lower),
                coarse_upper: wire_fraction(&c.coarse_upper),
                lower: wire_fraction(&c.lower),
                upper: wire_fraction(&c.upper),
            },
        }
    }
}
impl RadiusValue {
    fn decode(self, b: &mut Budget<'_>, l: &Limits) -> Reply<native::RadiusOfConvergence> {
        Ok(match self {
            Self::Infinite {} => native::RadiusOfConvergence::Infinite,
            Self::Exact { value } => native::RadiusOfConvergence::Exact(scalar(value, b)?),
            Self::LowerBound { value } => {
                native::RadiusOfConvergence::LowerBound(scalar(value, b)?)
            }
            Self::Algebraic {
                polynomial: p,
                coarse_lower,
                coarse_upper,
                lower,
                upper,
            } => native::RadiusOfConvergence::Algebraic(Box::new(native::AlgebraicRadius {
                polynomial: polynomial(p, l.max_analysis_degree, b)?,
                coarse_lower: scalar(coarse_lower, b)?,
                coarse_upper: scalar(coarse_upper, b)?,
                lower: scalar(lower, b)?,
                upper: scalar(upper, b)?,
            })),
        })
    }
}
#[derive(Debug, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum Pole {
    Rational {
        value: Fraction,
    },
    Algebraic {
        minimal_polynomial: Vec<Fraction>,
        lower: Fraction,
        upper: Fraction,
    },
}
impl From<&amp::DominantPole> for Pole {
    fn from(c: &amp::DominantPole) -> Self {
        match c {
            amp::DominantPole::Rational(value) => Self::Rational {
                value: wire_fraction(value),
            },
            amp::DominantPole::Algebraic {
                minimal_polynomial,
                lower,
                upper,
            } => Self::Algebraic {
                minimal_polynomial: wp(minimal_polynomial),
                lower: wire_fraction(lower),
                upper: wire_fraction(upper),
            },
        }
    }
}
impl Pole {
    fn decode(self, b: &mut Budget<'_>, l: &Limits) -> Reply<amp::DominantPole> {
        Ok(match self {
            Self::Rational { value } => amp::DominantPole::Rational(scalar(value, b)?),
            Self::Algebraic {
                minimal_polynomial: p,
                lower,
                upper,
            } => amp::DominantPole::Algebraic {
                minimal_polynomial: polynomial(p, l.max_polynomial_degree, b)?,
                lower: scalar(lower, b)?,
                upper: scalar(upper, b)?,
            },
        })
    }
}
#[derive(Debug, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum Amplitude {
    Rational { value: Fraction },
    Algebraic { coefficients: Vec<Fraction> },
}
impl From<&amp::Amplitude> for Amplitude {
    fn from(c: &amp::Amplitude) -> Self {
        match c {
            amp::Amplitude::Rational(value) => Self::Rational {
                value: wire_fraction(value),
            },
            amp::Amplitude::Algebraic { coefficients } => Self::Algebraic {
                coefficients: wp(coefficients),
            },
        }
    }
}
impl Amplitude {
    fn decode(self, b: &mut Budget<'_>, l: &Limits) -> Reply<amp::Amplitude> {
        Ok(match self {
            Self::Rational { value } => amp::Amplitude::Rational(scalar(value, b)?),
            Self::Algebraic { coefficients } => amp::Amplitude::Algebraic {
                coefficients: polynomial(coefficients, l.max_polynomial_degree, b)?,
            },
        })
    }
}
#[derive(Debug, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum Tail {
    OnlySingularity { searched_to: Fraction },
    AtLeast { value: Fraction },
}
impl From<&amp::TailGap> for Tail {
    fn from(c: &amp::TailGap) -> Self {
        match c {
            amp::TailGap::OnlySingularity { searched_to } => Self::OnlySingularity {
                searched_to: wire_fraction(searched_to),
            },
            amp::TailGap::AtLeast(value) => Self::AtLeast {
                value: wire_fraction(value),
            },
        }
    }
}
impl Tail {
    fn decode(self, b: &mut Budget<'_>, _l: &Limits) -> Reply<amp::TailGap> {
        Ok(match self {
            Self::OnlySingularity { searched_to } => amp::TailGap::OnlySingularity {
                searched_to: scalar(searched_to, b)?,
            },
            Self::AtLeast { value } => amp::TailGap::AtLeast(scalar(value, b)?),
        })
    }
}
#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Factor {
    factor: Vec<Fraction>,
    multiplicity: u32,
    route: Route,
    modulus_polynomial: Vec<Fraction>,
    lower: Fraction,
}
impl From<&native::FactorModulusBound> for Factor {
    fn from(c: &native::FactorModulusBound) -> Self {
        Self {
            factor: wp(&c.factor),
            multiplicity: c.multiplicity,
            route: Route::from(&c.route),
            modulus_polynomial: wp(&c.modulus_polynomial),
            lower: wire_fraction(&c.lower),
        }
    }
}
impl Factor {
    fn decode(self, b: &mut Budget<'_>, l: &Limits) -> Reply<native::FactorModulusBound> {
        Ok(native::FactorModulusBound {
            factor: polynomial(self.factor, l.max_polynomial_degree, b)?,
            multiplicity: self.multiplicity,
            route: self.route.native(),
            modulus_polynomial: polynomial(self.modulus_polynomial, l.max_analysis_degree, b)?,
            lower: scalar(self.lower, b)?,
        })
    }
}
#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Radius {
    numerator: Vec<Fraction>,
    denominator: Vec<Fraction>,
    common_factor: Vec<Fraction>,
    reduced_numerator: Vec<Fraction>,
    reduced_denominator: Vec<Fraction>,
    bezout_numerator: Vec<Fraction>,
    bezout_denominator: Vec<Fraction>,
    content: Fraction,
    factors: Vec<Factor>,
    radius: RadiusValue,
}
impl From<&native::RadiusCertificate> for Radius {
    fn from(c: &native::RadiusCertificate) -> Self {
        Self {
            numerator: wp(&c.numerator),
            denominator: wp(&c.denominator),
            common_factor: wp(&c.common_factor),
            reduced_numerator: wp(&c.reduced_numerator),
            reduced_denominator: wp(&c.reduced_denominator),
            bezout_numerator: wp(&c.bezout_numerator),
            bezout_denominator: wp(&c.bezout_denominator),
            content: wire_fraction(&c.content),
            factors: c.factors.iter().map(Factor::from).collect(),
            radius: RadiusValue::from(&c.radius),
        }
    }
}
impl Radius {
    fn decode(self, b: &mut Budget<'_>, l: &Limits) -> Reply<native::RadiusCertificate> {
        bounded(self.factors.len(), l.max_factors, "analytic_factor_budget")?;
        Ok(native::RadiusCertificate {
            numerator: polynomial(self.numerator, l.max_polynomial_degree, b)?,
            denominator: polynomial(self.denominator, l.max_polynomial_degree, b)?,
            common_factor: polynomial(self.common_factor, l.max_polynomial_degree, b)?,
            reduced_numerator: polynomial(self.reduced_numerator, l.max_polynomial_degree, b)?,
            reduced_denominator: polynomial(self.reduced_denominator, l.max_polynomial_degree, b)?,
            bezout_numerator: polynomial(self.bezout_numerator, l.max_polynomial_degree, b)?,
            bezout_denominator: polynomial(self.bezout_denominator, l.max_polynomial_degree, b)?,
            content: scalar(self.content, b)?,
            factors: self
                .factors
                .into_iter()
                .map(|v| v.decode(b, l))
                .collect::<Reply<_>>()?,
            radius: self.radius.decode(b, l)?,
        })
    }
}
#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Asymptotics {
    numerator: Vec<Fraction>,
    denominator: Vec<Fraction>,
    radius: Radius,
    rho: Fraction,
    exponent: u32,
    samples: Vec<u32>,
    coefficients: Vec<Fraction>,
    ratios: Vec<Fraction>,
    relative_errors: Vec<Fraction>,
    tolerance: Fraction,
}
impl From<&native::CoefficientAsymptotics> for Asymptotics {
    fn from(c: &native::CoefficientAsymptotics) -> Self {
        Self {
            numerator: wp(&c.numerator),
            denominator: wp(&c.denominator),
            radius: Radius::from(&c.radius),
            rho: wire_fraction(&c.rho),
            exponent: c.exponent,
            samples: c.samples.iter().map(|n| *n as u32).collect(),
            coefficients: wp(&c.coefficients),
            ratios: wp(&c.ratios),
            relative_errors: wp(&c.relative_errors),
            tolerance: wire_fraction(&c.tolerance),
        }
    }
}
impl Asymptotics {
    fn decode(self, b: &mut Budget<'_>, l: &Limits) -> Reply<native::CoefficientAsymptotics> {
        bounded(
            self.samples.len(),
            l.max_samples,
            "analytic_sample_count_budget",
        )?;
        Ok(native::CoefficientAsymptotics {
            numerator: polynomial(self.numerator, l.max_polynomial_degree, b)?,
            denominator: polynomial(self.denominator, l.max_polynomial_degree, b)?,
            radius: self.radius.decode(b, l)?,
            rho: scalar(self.rho, b)?,
            exponent: self.exponent,
            samples: self.samples.into_iter().map(|n| n as usize).collect(),
            coefficients: b.raw(self.coefficients)?,
            ratios: b.raw(self.ratios)?,
            relative_errors: b.raw(self.relative_errors)?,
            tolerance: scalar(self.tolerance, b)?,
        })
    }
}
#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Sample {
    index: u32,
    coefficient: Fraction,
    error_bound: Fraction,
}
impl From<&amp::AmplitudeSample> for Sample {
    fn from(c: &amp::AmplitudeSample) -> Self {
        Self {
            index: c.index as u32,
            coefficient: wire_fraction(&c.coefficient),
            error_bound: wire_fraction(&c.error_bound),
        }
    }
}
impl Sample {
    fn decode(self, b: &mut Budget<'_>, _l: &Limits) -> Reply<amp::AmplitudeSample> {
        Ok(amp::AmplitudeSample {
            index: self.index as usize,
            coefficient: scalar(self.coefficient, b)?,
            error_bound: scalar(self.error_bound, b)?,
        })
    }
}
#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct AmplitudeData {
    numerator: Vec<Fraction>,
    denominator: Vec<Fraction>,
    radius: Radius,
    dominant_factor: Vec<Fraction>,
    multiplicity: u32,
    cofactor: Vec<Fraction>,
    pole: Pole,
    amplitude: Amplitude,
    tail: Tail,
    samples: Vec<Sample>,
    tolerance: Fraction,
}
impl From<&amp::AmplitudeCertificate> for AmplitudeData {
    fn from(c: &amp::AmplitudeCertificate) -> Self {
        Self {
            numerator: wp(&c.numerator),
            denominator: wp(&c.denominator),
            radius: Radius::from(&c.radius),
            dominant_factor: wp(&c.dominant_factor),
            multiplicity: c.multiplicity,
            cofactor: wp(&c.cofactor),
            pole: Pole::from(&c.pole),
            amplitude: Amplitude::from(&c.amplitude),
            tail: Tail::from(&c.tail),
            samples: c.samples.iter().map(Sample::from).collect(),
            tolerance: wire_fraction(&c.tolerance),
        }
    }
}
impl AmplitudeData {
    fn decode(self, b: &mut Budget<'_>, l: &Limits) -> Reply<amp::AmplitudeCertificate> {
        bounded(
            self.samples.len(),
            l.max_samples,
            "analytic_sample_count_budget",
        )?;
        Ok(amp::AmplitudeCertificate {
            numerator: polynomial(self.numerator, l.max_polynomial_degree, b)?,
            denominator: polynomial(self.denominator, l.max_polynomial_degree, b)?,
            radius: self.radius.decode(b, l)?,
            dominant_factor: polynomial(self.dominant_factor, l.max_polynomial_degree, b)?,
            multiplicity: self.multiplicity,
            cofactor: polynomial(self.cofactor, l.max_polynomial_degree, b)?,
            pole: self.pole.decode(b, l)?,
            amplitude: self.amplitude.decode(b, l)?,
            tail: self.tail.decode(b, l)?,
            samples: self
                .samples
                .into_iter()
                .map(|v| v.decode(b, l))
                .collect::<Reply<_>>()?,
            tolerance: scalar(self.tolerance, b)?,
        })
    }
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(
    tag = "kind",
    content = "data",
    rename_all = "snake_case",
    deny_unknown_fields
)]
enum Certificate {
    Radius(Box<Radius>),
    CoefficientAsymptotics(Box<Asymptotics>),
    DominantPoleAmplitude(Box<AmplitudeData>),
    FactorModulusBound(Box<Factor>),
}
enum Native {
    Radius(Box<native::RadiusCertificate>),
    Asymptotics(Box<native::CoefficientAsymptotics>),
    Amplitude(Box<amp::AmplitudeCertificate>),
    Factor(Box<native::FactorModulusBound>),
}
impl Certificate {
    fn decode(self, b: &mut Budget<'_>, l: &Limits) -> Reply<Native> {
        Ok(match self {
            Self::Radius(c) => Native::Radius(Box::new((*c).decode(b, l)?)),
            Self::CoefficientAsymptotics(c) => Native::Asymptotics(Box::new((*c).decode(b, l)?)),
            Self::DominantPoleAmplitude(c) => Native::Amplitude(Box::new((*c).decode(b, l)?)),
            Self::FactorModulusBound(c) => Native::Factor(Box::new((*c).decode(b, l)?)),
        })
    }
}
impl Native {
    fn wire(&self) -> Certificate {
        match self {
            Self::Radius(c) => Certificate::Radius(Box::new(Radius::from(c.as_ref()))),
            Self::Asymptotics(c) => {
                Certificate::CoefficientAsymptotics(Box::new(Asymptotics::from(c.as_ref())))
            }
            Self::Amplitude(c) => {
                Certificate::DominantPoleAmplitude(Box::new(AmplitudeData::from(c.as_ref())))
            }
            Self::Factor(c) => Certificate::FactorModulusBound(Box::new(Factor::from(c.as_ref()))),
        }
    }
    fn verify(&self) -> Result<(), CheckError> {
        match self {
            Self::Radius(c) => c.verify().map_err(CheckError::Analytic),
            Self::Asymptotics(c) => c.verify().map_err(CheckError::Analytic),
            Self::Amplitude(c) => c.verify().map_err(CheckError::Amplitude),
            Self::Factor(c) => c.verify(0).map_err(CheckError::Analytic),
        }
    }
    fn labels(&self, producer: bool) -> Value {
        match self {
            Self::Radius(_) => {
                json!({"status":if producer {"certified"}else{"verified"},"assurance":"analytic_radius_rechecked","claim_scope":"rational function radius: exact, algebraic, infinite or lower-bound as carried"})
            }
            Self::Asymptotics(c) => {
                json!({"status":if producer {"sampled"}else{"verified"},"assurance":"asymptotic_verified_at_finite_n","claim_scope":"carried finite coefficient samples, ratios and relative errors; nested radius and exponent rechecked","sample_indices":c.samples})
            }
            Self::Amplitude(c) => {
                json!({"status":if producer {"certified"}else{"verified"},"assurance":"dominant_pole_amplitude_rechecked","claim_scope":"dominant-pole amplitude and tail gap, with a finite coefficient cross-check window","sample_indices":c.samples.iter().map(|s|s.index).collect::<Vec<_>>()})
            }
            Self::Factor(_) => {
                json!({"status":"verified","assurance":"factor_modulus_bound_rechecked","claim_scope":"factor root-modulus route and strict lower bound"})
            }
        }
    }
}
// Nominal multiphase bit-work admission, not a hard allocator or CPU limit.
#[derive(Default)]
struct Shape {
    coefficients: u64,
    width: u64,
    polynomial: u64,
    analysis: u64,
    factors: u64,
    multiplicity: u64,
    samples: u64,
    sample_index: u64,
    exponent: u64,
}
impl Shape {
    fn values(&mut self, p: &[BigRational], cap: u32, l: &Limits) -> Reply<()> {
        let degree = p.len().saturating_sub(1);
        bounded(degree, cap, "analytic_degree_budget")?;
        addressable(degree)?;
        self.coefficients = sum(self.coefficients, p.len() as u64)?;
        if self.coefficients > u64::from(l.max_coefficients) {
            return Err(limited("analytic_coefficient_budget"));
        }
        for c in p {
            if c.numer().bits() > u64::from(l.max_component_bits)
                || c.denom().bits() > u64::from(l.max_component_bits)
            {
                return Err(limited("analytic_component_bit_budget"));
            }
        }
        self.width = sum(self.width, magnitude(p)?)?;
        Ok(())
    }
    fn scalar(&mut self, v: &BigRational, l: &Limits) -> Reply<()> {
        self.values(std::slice::from_ref(v), 0, l)
    }
    fn poly(&mut self, p: &[BigRational], l: &Limits) -> Reply<()> {
        self.values(p, l.max_polynomial_degree, l)?;
        self.polynomial = self.polynomial.max(p.len().saturating_sub(1) as u64);
        Ok(())
    }
    fn analysis_poly(&mut self, p: &[BigRational], l: &Limits) -> Reply<()> {
        self.values(p, l.max_analysis_degree, l)?;
        self.analysis = self.analysis.max(p.len().saturating_sub(1) as u64);
        Ok(())
    }
    fn expanded_degree(&mut self, n: u64, l: &Limits) -> Reply<()> {
        if n > u64::from(l.max_polynomial_degree) {
            return Err(limited("analytic_expanded_degree_budget"));
        }
        let degree = usize::try_from(n).map_err(|_| limited("fps_address_space_limit"))?;
        addressable(degree)?;
        self.polynomial = self.polynomial.max(n);
        Ok(())
    }
    fn analysis_degree(&mut self, n: u64, l: &Limits) -> Reply<()> {
        if n > u64::from(l.max_analysis_degree) {
            return Err(limited("analytic_analysis_degree_budget"));
        }
        let size = usize::try_from(n).map_err(|_| limited("fps_address_space_limit"))?;
        addressable(size)?;
        self.analysis = self.analysis.max(n);
        Ok(())
    }
    fn index(&mut self, n: usize, l: &Limits) -> Reply<()> {
        bounded(n, l.max_sample_index, "analytic_sample_index_budget")?;
        addressable(n)?;
        self.sample_index = self.sample_index.max(n as u64);
        Ok(())
    }
    fn sample_count(&mut self, n: usize, l: &Limits) -> Reply<()> {
        bounded(n, l.max_samples, "analytic_sample_count_budget")?;
        self.samples = sum(self.samples, n as u64)?;
        if self.samples > u64::from(l.max_samples) {
            return Err(limited("analytic_sample_count_budget"));
        }
        Ok(())
    }
    fn power(&mut self, n: u32, l: &Limits) -> Reply<()> {
        if n > l.max_total_multiplicity {
            return Err(limited("analytic_multiplicity_budget"));
        }
        self.exponent = self.exponent.max(u64::from(n));
        Ok(())
    }
    fn factor(&mut self, c: &native::FactorModulusBound, l: &Limits) -> Reply<u64> {
        self.poly(&c.factor, l)?;
        self.analysis_poly(&c.modulus_polynomial, l)?;
        self.scalar(&c.lower, l)?;
        self.multiplicity = sum(self.multiplicity, u64::from(c.multiplicity))?;
        if self.multiplicity > u64::from(l.max_total_multiplicity) {
            return Err(limited("analytic_multiplicity_budget"));
        }
        let d = c.factor.len().saturating_sub(1) as u64;
        let expected = match c.route {
            native::ModulusRoute::AllRealRoots => product(2, d)?,
            native::ModulusRoute::ConjugatePair => 2,
            native::ModulusRoute::PairwiseResultant => product(2, product(d, d)?)?,
            native::ModulusRoute::ReciprocalCauchy => 0,
        };
        self.analysis_degree(expected, l)?;
        Ok(expected.max(c.modulus_polynomial.len().saturating_sub(1) as u64))
    }
    fn radius(&mut self, c: &native::RadiusCertificate, l: &Limits) -> Reply<()> {
        for p in [
            &c.numerator,
            &c.denominator,
            &c.common_factor,
            &c.reduced_numerator,
            &c.reduced_denominator,
            &c.bezout_numerator,
            &c.bezout_denominator,
        ] {
            self.poly(p, l)?;
        }
        self.scalar(&c.content, l)?;
        bounded(c.factors.len(), l.max_factors, "analytic_factor_budget")?;
        self.factors = sum(self.factors, c.factors.len() as u64)?;
        let mut expanded = 0;
        let mut global = 0;
        for f in &c.factors {
            expanded = sum(
                expanded,
                product(
                    f.factor.len().saturating_sub(1) as u64,
                    u64::from(f.multiplicity),
                )?,
            )?;
            global = sum(global, self.factor(f, l)?)?;
        }
        self.expanded_degree(expanded, l)?;
        self.analysis_degree(global, l)?;
        match &c.radius {
            native::RadiusOfConvergence::Infinite => {}
            native::RadiusOfConvergence::Exact(v) | native::RadiusOfConvergence::LowerBound(v) => {
                self.scalar(v, l)?
            }
            native::RadiusOfConvergence::Algebraic(c) => {
                self.analysis_poly(&c.polynomial, l)?;
                for v in [&c.coarse_lower, &c.coarse_upper, &c.lower, &c.upper] {
                    self.scalar(v, l)?;
                }
            }
        }
        Ok(())
    }
    fn asymptotics(&mut self, c: &native::CoefficientAsymptotics, l: &Limits) -> Reply<()> {
        self.radius(&c.radius, l)?;
        self.poly(&c.numerator, l)?;
        self.poly(&c.denominator, l)?;
        self.scalar(&c.rho, l)?;
        self.scalar(&c.tolerance, l)?;
        self.power(c.exponent, l)?;
        self.sample_count(c.samples.len(), l)?;
        for n in &c.samples {
            self.index(*n, l)?;
        }
        if let Some(base) = c.samples.first() {
            self.index(
                base.checked_mul(4)
                    .ok_or_else(|| limited("fps_address_space_limit"))?,
                l,
            )?;
        }
        for p in [&c.coefficients, &c.ratios, &c.relative_errors] {
            bounded(p.len(), l.max_samples, "analytic_sample_count_budget")?;
            self.values(p, l.max_samples, l)?;
        }
        Ok(())
    }
    fn amplitude(&mut self, c: &amp::AmplitudeCertificate, l: &Limits) -> Reply<()> {
        self.radius(&c.radius, l)?;
        self.poly(&c.numerator, l)?;
        self.poly(&c.denominator, l)?;
        self.poly(&c.dominant_factor, l)?;
        self.poly(&c.cofactor, l)?;
        self.power(c.multiplicity, l)?;
        let expanded = sum(
            product(
                c.dominant_factor.len().saturating_sub(1) as u64,
                u64::from(c.multiplicity),
            )?,
            c.cofactor.len().saturating_sub(1) as u64,
        )?;
        self.expanded_degree(expanded, l)?;
        self.scalar(&c.tolerance, l)?;
        let d = c.dominant_factor.len().saturating_sub(1) as u64;
        self.analysis_degree(product(2, product(d, d)?)?, l)?;
        match &c.pole {
            amp::DominantPole::Rational(v) => self.scalar(v, l)?,
            amp::DominantPole::Algebraic {
                minimal_polynomial,
                lower,
                upper,
            } => {
                self.poly(minimal_polynomial, l)?;
                self.scalar(lower, l)?;
                self.scalar(upper, l)?;
            }
        }
        match &c.amplitude {
            amp::Amplitude::Rational(v) => self.scalar(v, l)?,
            amp::Amplitude::Algebraic { coefficients } => self.poly(coefficients, l)?,
        }
        match &c.tail {
            amp::TailGap::OnlySingularity { searched_to } => self.scalar(searched_to, l)?,
            amp::TailGap::AtLeast(v) => self.scalar(v, l)?,
        }
        self.sample_count(c.samples.len(), l)?;
        if let Some(first) = c.samples.first() {
            self.index(
                first
                    .index
                    .checked_add(c.samples.len().saturating_sub(1))
                    .ok_or_else(|| limited("fps_address_space_limit"))?,
                l,
            )?;
        }
        for sample in &c.samples {
            self.index(sample.index, l)?;
            self.scalar(&sample.coefficient, l)?;
            self.scalar(&sample.error_bound, l)?;
        }
        Ok(())
    }
    fn charge(&self, b: &mut Budget<'_>) -> Reply<()> {
        let n = sum(self.polynomial.max(self.analysis), 1)?;
        let n2 = product(n, n)?;
        let width = sum(self.width, sum(log(n), 1)?)?;
        let root_units = product(product(n2, n2)?, sum(self.factors, 1)?)?;
        let root_growth = product(8, product(n, product(width, sum(self.multiplicity, 1)?)?)?)?;
        b.work(product(8, root_units)?, root_growth)?;
        if self.samples > 0 {
            let count = sum(self.sample_index, 1)?;
            let series_units = product(
                product(count, count)?,
                product(sum(self.samples, 1)?, sum(self.polynomial, 1)?)?,
            )?;
            let series_growth = product(
                8,
                product(
                    count,
                    sum(width, product(sum(self.exponent, 1)?, sum(log(count), 1)?)?)?,
                )?,
            )?;
            b.work(product(8, series_units)?, series_growth)?;
        }
        Ok(())
    }
}
fn admit(c: &Native, b: &mut Budget<'_>, l: &Limits) -> Reply<()> {
    let mut s = Shape::default();
    match c {
        Native::Radius(c) => s.radius(c, l)?,
        Native::Asymptotics(c) => s.asymptotics(c, l)?,
        Native::Amplitude(c) => s.amplitude(c, l)?,
        Native::Factor(c) => {
            bounded(1, l.max_factors, "analytic_factor_budget")?;
            s.factors = 1;
            s.factor(c, l)?;
        }
    }
    s.charge(b)
}
fn admit_producer(
    p: &[BigRational],
    q: &[BigRational],
    base: Option<(usize, bool)>,
    b: &mut Budget<'_>,
    l: &Limits,
) -> Reply<()> {
    let mut s = Shape::default();
    s.poly(p, l)?;
    s.poly(q, l)?;
    let d = q.len().saturating_sub(1) as u64;
    if d > u64::from(l.max_factors) || d > u64::from(l.max_total_multiplicity) {
        return Err(limited("analytic_factorization_shape_budget"));
    }
    s.factors = d;
    s.multiplicity = d;
    // Each exact factor route has modulus degree at most 12*factor_degree;
    // higher-degree non-real factors use the native lower-bound route.
    s.analysis_degree(product(12, d)?, l)?;
    if let Some((base, amplitude)) = base {
        if amplitude {
            s.analysis_degree(product(2, product(d, d)?)?, l)?;
            s.sample_count(4, l)?;
            s.index(
                base.checked_add(3)
                    .ok_or_else(|| limited("fps_address_space_limit"))?,
                l,
            )?;
        } else {
            s.sample_count(3, l)?;
            s.index(
                base.checked_mul(4)
                    .ok_or_else(|| limited("fps_address_space_limit"))?,
                l,
            )?;
        }
        s.index(base, l)?;
        s.exponent = d;
    }
    s.charge(b)
}
#[derive(Debug)]
enum CheckError {
    Analytic(native::AnalyticError),
    Amplitude(amp::AmplitudeError),
}
fn analytic_declined(e: &native::AnalyticError) -> bool {
    matches!(
        e,
        native::AnalyticError::SturmDeclined
            | native::AnalyticError::ResultantDeclined { .. }
            | native::AnalyticError::SeriesDeclined
    )
}
impl CheckError {
    fn declined(&self) -> bool {
        match self {
            Self::Analytic(e) => analytic_declined(e),
            Self::Amplitude(amp::AmplitudeError::Radius(e)) => analytic_declined(e),
            Self::Amplitude(e) => matches!(
                e,
                amp::AmplitudeError::ResultantDeclined
                    | amp::AmplitudeError::NotAFieldGenerator
                    | amp::AmplitudeError::SeriesDeclined
                    | amp::AmplitudeError::SturmDeclined
                    | amp::AmplitudeError::FieldArithmeticDeclined
            ),
        }
    }
    fn detail(&self) -> String {
        match self {
            Self::Analytic(e) => e.to_string(),
            Self::Amplitude(e) => e.to_string(),
        }
    }
}
fn accept_verification(result: Result<(), CheckError>, producer: bool) -> Reply<()> {
    if let Err(error) = result {
        let status = if error.declined() {
            "unknown"
        } else if producer {
            "error"
        } else {
            "rejected"
        };
        return Err(Fault(
            json!({"status":status,"reason":if error.declined(){"analytic_checker_declined"}else{"analytic_certificate_rejected"},"detail":error.detail()}),
        ));
    }
    Ok(())
}
fn trim(p: &[BigRational]) -> &[BigRational] {
    &p[..p.iter().rposition(|c| !c.is_zero()).map_or(0, |i| i + 1)]
}
fn bound(c: &Native, p: &[BigRational], q: &[BigRational], base: Option<usize>) -> bool {
    match c {
        Native::Radius(c) => c.numerator == trim(p) && c.denominator == trim(q) && base.is_none(),
        Native::Asymptotics(c) => {
            c.numerator == trim(p)
                && c.denominator == trim(q)
                && base.is_some_and(|n| {
                    n.checked_mul(2)
                        .zip(n.checked_mul(4))
                        .is_some_and(|(twice, four)| c.samples == [n, twice, four])
                })
        }
        Native::Amplitude(c) => {
            c.numerator == trim(p)
                && c.denominator == trim(q)
                && base.is_some_and(|n| {
                    c.samples.len() == 4
                        && c.samples
                            .iter()
                            .enumerate()
                            .all(|(i, s)| n.checked_add(i) == Some(s.index))
                })
        }
        Native::Factor(_) => false,
    }
}
fn publish(
    c: Native,
    p: &[BigRational],
    q: &[BigRational],
    base: Option<usize>,
    b: &mut Budget<'_>,
    l: &Limits,
) -> Reply<Value> {
    if !bound(&c, p, q, base) {
        return Err(Fault(
            json!({"status":"error","detail":"native analytic certificate describes a different request"}),
        ));
    }
    admit(&c, b, l)?;
    accept_verification(c.verify(), true)?;
    let mut result = c.labels(true);
    result["certificate"] = serde_json::to_value(c.wire())
        .map_err(|e| Fault(json!({"status":"error","detail":e.to_string()})))?;
    Ok(result)
}
fn analytic_decline(e: native::AnalyticDecline, b: &mut Budget<'_>, l: &Limits) -> Reply<Value> {
    use native::AnalyticDecline as E;
    let (kind, fields) = match &e {
        E::EmptyDenominator => ("empty_denominator", json!({})),
        E::SingularAtZero => ("singular_at_zero", json!({})),
        E::FactorizationDeclined => ("factorization_declined", json!({})),
        E::SturmDeclined => ("sturm_declined", json!({})),
        E::IsolationDeclined => ("isolation_declined", json!({})),
        E::CertificateRefused(_) => ("certificate_refused", json!({})),
        E::RadiusNotExact => ("radius_not_exact", json!({})),
        E::NoDominantFactor => ("no_dominant_factor", json!({})),
        E::SeriesDeclined => ("series_declined", json!({})),
        E::ZeroCoefficient { index } => ("zero_coefficient", json!({"index":index})),
        E::ErrorsDoNotShrink => ("errors_do_not_shrink", json!({})),
        E::ToleranceExceeded { error } => {
            let mut s = Shape::default();
            s.scalar(error, l)?;
            s.charge(b)?;
            ("tolerance_exceeded", json!({"error":wire_fraction(error)}))
        }
        E::SampleTooSmall => ("sample_too_small", json!({})),
    };
    Ok(
        json!({"status":if matches!(e,E::CertificateRefused(_)){"error"}else{"unknown"},"reason":"analytic_native_decline","native_decline":kind,"fields":fields,"detail":e.to_string()}),
    )
}
fn amplitude_decline(e: amp::AmplitudeDecline, b: &mut Budget<'_>, l: &Limits) -> Reply<Value> {
    use amp::AmplitudeDecline as E;
    if let E::Radius(inner) = e {
        let cause = analytic_decline(inner, b, l)?;
        let status = cause["status"].clone();
        return Ok(
            json!({"status":status,"reason":"analytic_native_decline","native_decline":"radius","fields":{"cause":cause}}),
        );
    }
    let (kind, fields) = match &e {
        E::Radius(_) => unreachable!(),
        E::RadiusNotUsable => ("radius_not_usable", json!({})),
        E::SharedDominantModulus { factors } => {
            ("shared_dominant_modulus", json!({"factors":factors}))
        }
        E::DominantModulusNotSimple => ("dominant_modulus_not_simple", json!({})),
        E::ResultantDeclined => ("resultant_declined", json!({})),
        E::SturmDeclined => ("sturm_declined", json!({})),
        E::NotAFieldGenerator => ("not_a_field_generator", json!({})),
        E::FieldArithmeticDeclined => ("field_arithmetic_declined", json!({})),
        E::PartialFractionDisagrees => ("partial_fraction_disagrees", json!({})),
        E::TailBoundDeclined => ("tail_bound_declined", json!({})),
        E::SeriesDeclined => ("series_declined", json!({})),
        E::SampleTooSmall => ("sample_too_small", json!({})),
        E::ToleranceExceeded { n, error } => {
            let mut s = Shape::default();
            s.scalar(error, l)?;
            s.charge(b)?;
            (
                "tolerance_exceeded",
                json!({"n":n,"error":wire_fraction(error)}),
            )
        }
        E::ErrorDoesNotShrink => ("error_does_not_shrink", json!({})),
        E::CertificateRefused(_) => ("certificate_refused", json!({})),
    };
    Ok(
        json!({"status":if matches!(e,E::CertificateRefused(_)|E::PartialFractionDisagrees){"error"}else{"unknown"},"reason":"analytic_native_decline","native_decline":kind,"fields":fields,"detail":e.to_string()}),
    )
}
fn execute(op: Operation, b: &mut Budget<'_>, l: &Limits) -> Reply<Value> {
    match op {
        Operation::Capabilities {} => Ok(
            json!({"status":"ok","operations":OPERATIONS,"certificate_kinds":["radius","coefficient_asymptotics","dominant_pole_amplitude","factor_modulus_bound"],"default_limits":Limits::default(),"asymptotic_tolerance":wire_fraction(&native::asymptotic_tolerance()),"amplitude_tolerance":wire_fraction(&amp::amplitude_tolerance()),"assurance":"native analytic replay; finite coefficient-asymptotic samples are not a limit proof","work_scope":"nominal multiphase bit-work admission, not a hard CPU or allocator limit"}),
        ),
        Operation::RadiusOfConvergence {
            numerator,
            denominator,
        } => {
            let p = polynomial(numerator, l.max_polynomial_degree, b)?;
            let q = polynomial(denominator, l.max_polynomial_degree, b)?;
            admit_producer(&p, &q, None, b, l)?;
            match native::radius_of_convergence(&p, &q) {
                Ok(c) => publish(Native::Radius(Box::new(c)), &p, &q, None, b, l),
                Err(e) => analytic_decline(e, b, l),
            }
        }
        Operation::CoefficientAsymptotics {
            numerator,
            denominator,
            base,
        } => {
            let p = polynomial(numerator, l.max_polynomial_degree, b)?;
            let q = polynomial(denominator, l.max_polynomial_degree, b)?;
            let base = base as usize;
            admit_producer(&p, &q, Some((base, false)), b, l)?;
            match native::coefficient_asymptotics(&p, &q, base) {
                Ok(c) => publish(Native::Asymptotics(Box::new(c)), &p, &q, Some(base), b, l),
                Err(e) => analytic_decline(e, b, l),
            }
        }
        Operation::DominantPoleAmplitude {
            numerator,
            denominator,
            base,
        } => {
            let p = polynomial(numerator, l.max_polynomial_degree, b)?;
            let q = polynomial(denominator, l.max_polynomial_degree, b)?;
            let base = base as usize;
            admit_producer(&p, &q, Some((base, true)), b, l)?;
            match amp::dominant_pole_amplitude(&p, &q, base) {
                Ok(c) => publish(Native::Amplitude(Box::new(c)), &p, &q, Some(base), b, l),
                Err(e) => amplitude_decline(e, b, l),
            }
        }
        Operation::Check { certificate } => {
            let c = certificate.decode(b, l)?;
            admit(&c, b, l)?;
            accept_verification(c.verify(), false)?;
            Ok(c.labels(false))
        }
    }
}
pub(crate) fn run(request: Request, global: &resources::Limits) -> Value {
    let Request { limits, operation } = request;
    let shared = limits.shared();
    let mut result = match Budget::new(&shared, global) {
        Err(f) => f.0,
        Ok(mut b) => {
            let mut result = execute(operation, &mut b, &limits).unwrap_or_else(|f| f.0);
            result["work_bits_used"] = json!((b.initial - b.remaining).to_string());
            result
        }
    };
    result["effective_limits"] = json!(limits);
    result
}
#[cfg(test)]
mod tests {
    use super::*;
    use axeyum_arith::big::One;
    fn f(n: impl ToString) -> Value {
        json!({"numerator":n.to_string(),"denominator":"1"})
    }
    fn poly(ns: &[i32]) -> Value {
        json!(ns.iter().map(f).collect::<Vec<_>>())
    }
    fn call(operation: Value, limits: Value) -> Value {
        serde_json::from_str(&crate::cas_json(
            &json!({"op":"analytic_series","request":{"operation":operation,"limits":limits}})
                .to_string(),
        ))
        .unwrap()
    }
    fn max_work() -> Value {
        json!({"max_estimated_work_bits":"18446744073709551615"})
    }
    fn radius(p: &[i32], q: &[i32]) -> Value {
        call(
            json!({"op":"radius_of_convergence","numerator":poly(p),"denominator":poly(q)}),
            max_work(),
        )
    }
    #[test]
    fn radius_grades_and_factor_routes_roundtrip_complete_data() {
        for (p, q, kind) in [
            (vec![1], vec![2], "infinite"),
            (vec![1, -1], vec![1, -1], "infinite"),
            (vec![1], vec![1, -1], "exact"),
            (vec![1], vec![1, 0, 1], "exact"),
            (vec![1], vec![1, -1, -1], "algebraic"),
            (
                vec![1],
                vec![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
                "lower_bound",
            ),
        ] {
            let result = radius(&p, &q);
            assert_eq!(result["status"], "certified", "{result}");
            assert_eq!(result["certificate"]["data"]["radius"]["kind"], kind);
            assert_eq!(
                call(
                    json!({"op":"check","certificate":result["certificate"]}),
                    max_work()
                )["status"],
                "verified"
            );
            let c: Certificate = serde_json::from_value(result["certificate"].clone()).unwrap();
            let limits = Limits::default();
            let shared = limits.shared();
            let global = resources::Limits::default();
            let mut b = Budget::new(&shared, &global).unwrap();
            let Native::Radius(native) = c.decode(&mut b, &limits).unwrap() else {
                panic!("radius kind")
            };
            let original = native::radius_of_convergence(
                &p.iter()
                    .map(|n| BigRational::from_integer((*n).into()))
                    .collect::<Vec<_>>(),
                &q.iter()
                    .map(|n| BigRational::from_integer((*n).into()))
                    .collect::<Vec<_>>(),
            )
            .unwrap();
            assert_eq!(*native, original);
            for factor in result["certificate"]["data"]["factors"].as_array().unwrap() {
                assert_eq!(
                    call(
                        json!({"op":"check","certificate":{"kind":"factor_modulus_bound","data":factor}}),
                        max_work()
                    )["status"],
                    "verified"
                );
            }
        }
    }
    #[test]
    fn coefficient_samples_keep_finite_scope_and_exact_quantities() {
        let result = call(
            json!({"op":"coefficient_asymptotics","numerator":poly(&[1]),"denominator":poly(&[1,-1]),"base":8}),
            json!({}),
        );
        assert_eq!(result["status"], "sampled", "{result}");
        assert_eq!(result["assurance"], "asymptotic_verified_at_finite_n");
        assert_eq!(result["sample_indices"], json!([8, 16, 32]));
        assert_eq!(
            result["certificate"]["data"]["coefficients"],
            poly(&[1, 1, 1])
        );
        assert_eq!(
            result["certificate"]["data"]["relative_errors"],
            poly(&[0, 0, 0])
        );
        let checked = call(
            json!({"op":"check","certificate":result["certificate"]}),
            json!({}),
        );
        assert_eq!(checked["status"], "verified");
        assert_eq!(checked["assurance"], result["assurance"]);
        let c: Certificate = serde_json::from_value(result["certificate"].clone()).unwrap();
        let limits = Limits::default();
        let shared = limits.shared();
        let global = resources::Limits::default();
        let mut b = Budget::new(&shared, &global).unwrap();
        let Native::Asymptotics(c) = c.decode(&mut b, &limits).unwrap() else {
            panic!("sample kind")
        };
        assert_eq!(
            *c,
            native::coefficient_asymptotics(
                &[BigRational::one()],
                &[BigRational::one(), -BigRational::one()],
                8
            )
            .unwrap()
        );
    }
    #[test]
    fn rational_algebraic_and_wide_amplitudes_roundtrip() {
        for q in [&[1, -1][..], &[1, -1, -1][..]] {
            let result = call(
                json!({"op":"dominant_pole_amplitude","numerator":poly(&[1]),"denominator":poly(q),"base":16}),
                max_work(),
            );
            assert_eq!(result["status"], "certified", "{result}");
            assert_eq!(
                call(
                    json!({"op":"check","certificate":result["certificate"]}),
                    max_work()
                )["status"],
                "verified"
            );
            let c: Certificate = serde_json::from_value(result["certificate"].clone()).unwrap();
            let limits = Limits::default();
            let shared = limits.shared();
            let global = resources::Limits::default();
            let mut b = Budget::new(&shared, &global).unwrap();
            let Native::Amplitude(c) = c.decode(&mut b, &limits).unwrap() else {
                panic!("amplitude kind")
            };
            assert_eq!(
                *c,
                amp::dominant_pole_amplitude(
                    &[BigRational::one()],
                    &q.iter()
                        .map(|n| BigRational::from_integer((*n).into()))
                        .collect::<Vec<_>>(),
                    16
                )
                .unwrap()
            );
        }
        let wide = "1000000000000000000000000000000000000000000000000000000000001";
        let result = call(
            json!({"op":"dominant_pole_amplitude","numerator":[f(wide)],"denominator":poly(&[1,-1]),"base":8}),
            max_work(),
        );
        assert_eq!(result["status"], "certified", "{result}");
        assert_eq!(
            result["certificate"]["data"]["amplitude"],
            json!({"kind":"rational","value":f(wide)})
        );
    }
    #[test]
    fn native_declines_and_degenerate_denominators_are_preserved() {
        for p in [&[-1][..], &[0][..], &[1][..]] {
            for (q, kind) in [
                (&[][..], "empty_denominator"),
                (&[0][..], "empty_denominator"),
                (&[0, 0][..], "empty_denominator"),
                (&[0, 1][..], "singular_at_zero"),
            ] {
                let r = radius(p, q);
                assert_eq!(r["status"], "unknown", "{r}");
                assert_eq!(r["native_decline"], kind);
            }
        }
        let periodic = call(
            json!({"op":"dominant_pole_amplitude","numerator":poly(&[1]),"denominator":poly(&[1,0,-1]),"base":8}),
            max_work(),
        );
        assert_eq!(periodic["status"], "unknown");
        assert_eq!(periodic["native_decline"], "shared_dominant_modulus");
        assert_eq!(periodic["fields"]["factors"], 2);
        let short = call(
            json!({"op":"coefficient_asymptotics","numerator":poly(&[1]),"denominator":poly(&[1,-1]),"base":0}),
            json!({}),
        );
        assert_eq!(short["native_decline"], "sample_too_small");
    }
    #[test]
    fn actual_admission_limits_have_raised_positive_controls() {
        let op = json!({"op":"radius_of_convergence","numerator":poly(&[1]),"denominator":poly(&[1,-1])});
        let good = call(op.clone(), json!({}));
        assert_eq!(good["status"], "certified", "{good}");
        for (limits, reason) in [
            (json!({"max_polynomial_degree":0}), "analytic_degree_budget"),
            (
                json!({"max_analysis_degree":0}),
                "analytic_analysis_degree_budget",
            ),
            (
                json!({"max_factors":0}),
                "analytic_factorization_shape_budget",
            ),
            (
                json!({"max_total_multiplicity":0}),
                "analytic_factorization_shape_budget",
            ),
            (json!({"max_coefficients":1}), "fps_coefficient_budget"),
            (json!({"max_component_bits":1}), "fps_component_bit_budget"),
            (json!({"max_estimated_work_bits":"0"}), "fps_work_budget"),
        ] {
            let r = call(op.clone(), limits);
            assert_eq!(r["reason"], reason, "{r}");
            assert_eq!(call(op.clone(), json!({}))["status"], "certified");
        }
        let c = good["certificate"].clone();
        assert_eq!(
            call(
                json!({"op":"check","certificate":c}),
                json!({"max_total_multiplicity":0})
            )["reason"],
            "analytic_multiplicity_budget"
        );
        assert_eq!(
            call(
                json!({"op":"check","certificate":c}),
                json!({"max_analysis_degree":2})
            )["status"],
            "verified"
        );
        let factor = json!({"kind":"factor_modulus_bound","data":c["data"]["factors"][0]});
        assert_eq!(
            call(
                json!({"op":"check","certificate":factor}),
                json!({"max_factors":0})
            )["reason"],
            "analytic_factor_budget"
        );
        let sampled = json!({"op":"coefficient_asymptotics","numerator":poly(&[1]),"denominator":poly(&[1,-1]),"base":8});
        assert_eq!(
            call(sampled.clone(), json!({"max_sample_index":16}))["reason"],
            "analytic_sample_index_budget"
        );
        assert_eq!(
            call(sampled, json!({"max_sample_index":32}))["status"],
            "sampled"
        );
        let growing = json!({"op":"coefficient_asymptotics","numerator":poly(&[1]),"denominator":poly(&[1,-2]),"base":32});
        assert_eq!(
            call(growing.clone(), json!({"max_component_bits":64}))["reason"],
            "analytic_component_bit_budget"
        );
        assert_eq!(
            call(growing, json!({"max_component_bits":1024}))["status"],
            "sampled"
        );
        let growing_denominator = json!({"op":"coefficient_asymptotics","numerator":poly(&[1]),"denominator":[f(1),{"numerator":"-1","denominator":"2"}],"base":32});
        assert_eq!(
            call(
                growing_denominator.clone(),
                json!({"max_component_bits":64})
            )["reason"],
            "analytic_component_bit_budget"
        );
        assert_eq!(
            call(growing_denominator, json!({"max_component_bits":1024}))["status"],
            "sampled"
        );

        assert_eq!(
            call(json!({"op":"capabilities","unexpected":1}), json!({}))["status"],
            "error"
        );
        for limits in [
            json!({"typo":1}),
            json!({"max_estimated_work_bits":1}),
            json!({"max_estimated_work_bits":"18446744073709551616"}),
        ] {
            assert_eq!(
                call(json!({"op":"capabilities"}), limits)["status"],
                "error"
            );
        }
        let limits = Limits::default();
        let mut shape = Shape::default();
        shape.expanded_degree(32, &limits).unwrap();
        assert_eq!(shape.polynomial, 32);
        assert!(shape.expanded_degree(33, &limits).is_err());
        let large_limits = Limits {
            max_polynomial_degree: u32::MAX,
            max_estimated_work_bits: "18446744073709551615".into(),
            ..Limits::default()
        };
        let mut large = Shape::default();
        #[cfg(target_pointer_width = "64")]
        {
            large
                .expanded_degree(u64::from(u32::MAX), &large_limits)
                .unwrap();
            let shared = large_limits.shared();
            let global = resources::Limits::default();
            let mut budget = Budget::new(&shared, &global).unwrap();
            assert!(large.charge(&mut budget).is_err());
        }
        #[cfg(target_pointer_width = "32")]
        assert!(
            large
                .expanded_degree(u64::from(u32::MAX), &large_limits)
                .is_err()
        );
    }
    #[test]
    fn valid_results_are_bound_to_the_requested_function_and_samples() {
        let one = BigRational::one();
        let p = [one.clone()];
        let q = [one.clone(), -one.clone()];
        let limits = Limits::default();
        let shared = limits.shared();
        let global = resources::Limits::default();
        let mut b = Budget::new(&shared, &global).unwrap();
        let radius = native::radius_of_convergence(&p, &q).unwrap();
        assert!(radius.verify().is_ok());
        assert!(
            publish(
                Native::Radius(Box::new(radius)),
                &[&one + &one],
                &q,
                None,
                &mut b,
                &limits
            )
            .is_err()
        );
        let samples = native::coefficient_asymptotics(&p, &q, 8).unwrap();
        assert!(samples.verify().is_ok());
        assert!(
            publish(
                Native::Asymptotics(Box::new(samples)),
                &p,
                &q,
                Some(16),
                &mut b,
                &limits
            )
            .is_err()
        );
    }
    #[test]
    fn checker_result_errors_cannot_be_published_as_success() {
        assert!(accept_verification(Ok(()), false).is_ok());
        for producer in [true, false] {
            let failure = accept_verification(
                Err(CheckError::Analytic(native::AnalyticError::NotARoot)),
                producer,
            )
            .unwrap_err();
            assert_eq!(
                failure.0["status"],
                if producer { "error" } else { "rejected" }
            );
        }
        for error in [
            CheckError::Analytic(native::AnalyticError::SturmDeclined),
            CheckError::Analytic(native::AnalyticError::SeriesDeclined),
            CheckError::Amplitude(amp::AmplitudeError::NotAFieldGenerator),
            CheckError::Amplitude(amp::AmplitudeError::FieldArithmeticDeclined),
        ] {
            assert_eq!(
                accept_verification(Err(error), false).unwrap_err().0["status"],
                "unknown"
            );
        }
    }
}
