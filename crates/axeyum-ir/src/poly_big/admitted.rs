//! Request admission for exact arbitrary-precision polynomial/root computation.
//!
//! Limits describe deterministic logical work and cumulative nominal storage,
//! not allocator bytes or a wall-clock deadline. Preparation and subsequent
//! interval queries must retain the same budget. This is computed analysis,
//! not a kernel proof or an imported certificate.
use axeyum_arith::big::{BigInt, BigRational, Zero};
use core::cmp::Ordering;

#[path = "admitted_algebraic.rs"]
mod algebraic;
#[path = "admitted_determinant.rs"]
mod determinant;
pub(crate) use algebraic::{compare_isolated, isolated_payload, sign_isolated};
pub use determinant::determinant;
#[path = "admitted_field.rs"]
mod field;
pub(super) use field::Input as FieldInput;
pub(crate) use field::{combine_admitted, negate_admitted};
#[path = "admitted_value.rs"]
mod value;
pub(crate) use value::{
    compare_algebraic, compare_algebraic_unbounded, lift_rational, linear_rational,
    linear_rational_unbounded,
};

#[path = "admitted_decimal.rs"]
mod decimal;
#[path = "admitted_decimal_format.rs"]
mod decimal_format;

/// Request-wide numeric limits. All counters are cumulative; none is refunded.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// Mathematical degree after trimming trailing zeros.
    pub degree: usize,
    /// Largest admitted numerator or denominator, including predicted temporaries.
    pub component_bits: u64,
    /// Numeric visits plus squared bit-size estimates for rational operations.
    pub work: u64,
    /// Cumulative vector coefficient slots, including copies.
    pub coefficients: u64,
    /// Cumulative nominal vector/payload/temporary bytes.
    pub bytes: u64,
    /// Cumulative interval bisections across comparisons.
    pub refinements: u64,
    /// Largest admitted polynomial-entry determinant dimension.
    pub matrix_dimension: usize,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            degree: 256,
            component_bits: 16_384,
            work: 100_000_000,
            coefficients: 1_000_000,
            bytes: 64_000_000,
            refinements: 256,
            matrix_dimension: 24,
        }
    }
}
/// Cumulative logical consumption, available even after a declined operation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Usage {
    /// Visits and arithmetic bit-work estimates.
    pub work: u64,
    /// Vector coefficient slots admitted before allocation.
    pub coefficients: u64,
    /// Nominal storage admitted before copies and arithmetic.
    pub bytes: u64,
    /// Interval bisections admitted before midpoint arithmetic.
    pub refinements: u64,
}
/// Typed refusal. No variant supplies a partial root conclusion.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Degree allowance exhausted.
    Degree,
    /// Matrix dimension allowance exhausted.
    Dimension,
    /// Component precision allowance exhausted.
    Precision,
    /// Cumulative work allowance exhausted.
    Work,
    /// Cumulative coefficient-slot allowance exhausted.
    Coefficients,
    /// Cumulative nominal storage allowance exhausted.
    Storage,
    /// Vector dimension cannot be addressed on this target.
    AddressSpace,
    /// Cumulative interval refinement allowance exhausted.
    Refinements,
    /// Zero polynomial, invalid interval, or failed exact arithmetic invariant.
    Arithmetic,
    /// A native structural/round guard declined the computed field operation.
    Declined,
    /// The shared append-only rational pool declined a promoted result.
    RationalPool,
}
/// One mutable allowance shared by preparation and every later query.
pub struct Budget {
    limits: Limits,
    used: Usage,
}
impl Budget {
    /// Start a request with explicit limits.
    #[must_use]
    pub fn new(limits: Limits) -> Self {
        Self {
            limits,
            used: Usage::default(),
        }
    }
    /// Admit ground-evaluation work, nominal storage and predicted component width.
    /// This shares the numeric request allowance rather than resetting per node.
    pub(crate) fn admit_evaluation(
        &mut self,
        work: u64,
        bytes: u64,
        component_bits: u64,
    ) -> Result<(), Error> {
        if component_bits > self.limits.component_bits {
            return Err(Error::Precision);
        }
        self.charge(work, 0, bytes)
    }
    /// Admit boundary work and nominal storage before copying or formatting.
    /// Uses the same cumulative allowance as numeric evaluation and root analysis.
    /// This is a logical accounting contract, not a hard allocator or time limit.
    ///
    /// # Errors
    /// Returns precision, work or storage refusal without resetting consumption.
    pub fn admit_boundary(
        &mut self,
        work: u64,
        bytes: u64,
        component_bits: u64,
    ) -> Result<(), Error> {
        self.admit_evaluation(work, bytes, component_bits)
    }
    /// Read cumulative consumption without resetting it.
    #[must_use]
    pub fn usage(&self) -> Usage {
        self.used
    }
    fn refinement(&mut self) -> Result<(), Error> {
        let next = self
            .used
            .refinements
            .checked_add(1)
            .ok_or(Error::Refinements)?;
        if next > self.limits.refinements {
            return Err(Error::Refinements);
        }
        self.charge(1, 0, 0)?;
        self.used.refinements = next;
        Ok(())
    }
    fn charge(&mut self, work: u64, coefficients: u64, bytes: u64) -> Result<(), Error> {
        let next = Usage {
            work: self.used.work.checked_add(work).ok_or(Error::Work)?,
            coefficients: self
                .used
                .coefficients
                .checked_add(coefficients)
                .ok_or(Error::Coefficients)?,
            bytes: self.used.bytes.checked_add(bytes).ok_or(Error::Storage)?,
            ..self.used
        };
        if next.work > self.limits.work {
            return Err(Error::Work);
        }
        if next.coefficients > self.limits.coefficients {
            return Err(Error::Coefficients);
        }
        if next.bytes > self.limits.bytes {
            return Err(Error::Storage);
        }
        self.used = next;
        Ok(())
    }
}

// Both the legacy native helpers and admitted analysis use these exact bodies.
// `None` preserves the legacy unbounded coefficient representation.
pub(super) struct Arithmetic<'a> {
    budget: Option<&'a mut Budget>,
}
impl<'a> Arithmetic<'a> {
    pub(super) fn unlimited() -> Self {
        Self { budget: None }
    }
    fn admitted(budget: &'a mut Budget) -> Self {
        Self {
            budget: Some(budget),
        }
    }
    fn refine(&mut self) -> Result<(), Error> {
        if let Some(budget) = &mut self.budget {
            budget.refinement()?;
        }
        Ok(())
    }
    fn visits(&mut self, n: usize) -> Result<(), Error> {
        if let Some(b) = &mut self.budget {
            b.charge(u64::try_from(n).map_err(|_| Error::Work)?, 0, 0)?;
        }
        Ok(())
    }
    fn precision(&self, n: u64, d: u64) -> Result<(), Error> {
        if self
            .budget
            .as_ref()
            .is_some_and(|b| n.max(d) > b.limits.component_bits)
        {
            return Err(Error::Precision);
        }
        Ok(())
    }
    fn value(&mut self, n: u64, d: u64, operation: bool) -> Result<(), Error> {
        self.precision(n, d)?;
        if let Some(b) = &mut self.budget {
            let bits = n.checked_add(d).ok_or(Error::Storage)?;
            // Eight nominal payload copies reserve rational normalization and
            // cross-product temporaries. This is an admission metric, not a
            // promise about a particular BigInt allocator/algorithm.
            let bytes = bits
                .checked_add(7)
                .and_then(|v| v.checked_div(8))
                .and_then(|v| v.checked_mul(8))
                .and_then(|v| v.checked_add(128))
                .ok_or(Error::Storage)?;
            let work = if operation {
                bits.checked_add(1)
                    .and_then(|v| v.checked_mul(v))
                    .ok_or(Error::Work)?
            } else {
                bits.checked_add(1).ok_or(Error::Work)?
            };
            b.charge(work, 0, bytes)?;
        }
        Ok(())
    }
    fn dimensions<T>(&mut self, n: usize, coefficient: bool) -> Result<(), Error> {
        let actual = n
            .checked_mul(size_of::<T>())
            .and_then(|v| v.checked_add(size_of::<Vec<T>>()))
            .ok_or(Error::AddressSpace)?;
        if actual > isize::MAX as usize {
            return Err(Error::AddressSpace);
        }
        if let Some(b) = &mut self.budget {
            let count = u64::try_from(n).map_err(|_| Error::AddressSpace)?;
            let bytes = count
                .checked_mul(64)
                .and_then(|v| v.checked_add(32))
                .ok_or(Error::Storage)?;
            b.charge(count, if coefficient { count } else { 0 }, bytes)?;
        }
        Ok(())
    }
    pub(super) fn degree(&mut self, p: &[BigRational]) -> Result<Option<usize>, Error> {
        self.visits(p.len())?;
        let d = super::big_degree(p);
        if self
            .budget
            .as_ref()
            .is_some_and(|b| d.is_some_and(|d| d > b.limits.degree))
        {
            return Err(Error::Degree);
        }
        Ok(d)
    }
    fn clone_value(&mut self, v: &BigRational) -> Result<BigRational, Error> {
        self.value(v.numer().bits(), v.denom().bits(), false)?;
        Ok(v.clone())
    }
    fn copy(&mut self, p: &[BigRational]) -> Result<Vec<BigRational>, Error> {
        self.dimensions::<BigRational>(p.len(), true)?;
        let mut out = Vec::with_capacity(p.len());
        for v in p {
            out.push(self.clone_value(v)?);
        }
        Ok(out)
    }
    fn input(&mut self, p: &[BigInt]) -> Result<Vec<BigRational>, Error> {
        self.visits(p.len())?;
        let len = p.iter().rposition(|v| !v.is_zero()).map_or(0, |i| i + 1);
        if self
            .budget
            .as_ref()
            .is_some_and(|b| len.saturating_sub(1) > b.limits.degree)
        {
            return Err(Error::Degree);
        }
        // Inspect every live component before constructing the first rational.
        self.visits(len)?;
        for v in &p[..len] {
            self.precision(v.bits(), 1)?;
        }
        self.dimensions::<BigRational>(len, true)?;
        let mut out = Vec::with_capacity(len);
        for v in &p[..len] {
            self.value(v.bits(), 1, false)?;
            out.push(BigRational::from(v.clone()));
        }
        Ok(out)
    }
    fn binary(&mut self, a: &BigRational, b: &BigRational, op: u8) -> Result<BigRational, Error> {
        let (an, ad, bn, bd) = (
            a.numer().bits(),
            a.denom().bits(),
            b.numer().bits(),
            b.denom().bits(),
        );
        self.precision(an, ad)?;
        self.precision(bn, bd)?;
        let add = |a: u64, b: u64| a.checked_add(b).ok_or(Error::Precision);
        let (n, d) = match op {
            0 | 1 => (add(add(an, bd)?.max(add(bn, ad)?), 1)?, add(ad, bd)?),
            2 => (add(an, bn)?, add(ad, bd)?),
            3 if !b.is_zero() => (add(an, bd)?, add(ad, bn)?),
            _ => return Err(Error::Arithmetic),
        };
        self.value(n, d, true)?;
        Ok(match op {
            0 => a + b,
            1 => a - b,
            2 => a * b,
            _ => a / b,
        })
    }
    pub(super) fn eval(
        &mut self,
        p: &[BigRational],
        x: &BigRational,
    ) -> Result<BigRational, Error> {
        self.visits(p.len())?;
        self.value(0, 1, false)?;
        let mut acc = BigRational::zero();
        for c in p.iter().rev() {
            let product = self.binary(&acc, x, 2)?;
            acc = self.binary(&product, c, 0)?;
        }
        Ok(acc)
    }
    pub(super) fn derivative(&mut self, p: &[BigRational]) -> Result<Vec<BigRational>, Error> {
        self.visits(p.len())?;
        self.dimensions::<BigRational>(p.len().saturating_sub(1), true)?;
        let mut out = Vec::with_capacity(p.len().saturating_sub(1));
        for (i, c) in p.iter().enumerate().skip(1) {
            self.value(u64::from(usize::BITS - i.leading_zeros()), 1, false)?;
            out.push(self.binary(c, &BigRational::from(BigInt::from(i)), 2)?);
        }
        Ok(super::big_trim(out))
    }
    pub(super) fn monic(&mut self, p: &[BigRational]) -> Result<Vec<BigRational>, Error> {
        let Some(d) = self.degree(p)? else {
            return Ok(Vec::new());
        };
        self.dimensions::<BigRational>(d + 1, true)?;
        let mut out = Vec::with_capacity(d + 1);
        for c in &p[..=d] {
            out.push(self.binary(c, &p[d], 3)?);
        }
        Ok(out)
    }
    pub(super) fn division(
        &mut self,
        a: &[BigRational],
        b: &[BigRational],
        exact: bool,
    ) -> Result<Vec<BigRational>, Error> {
        let db = self.degree(b)?.ok_or(Error::Arithmetic)?;
        let mut r = super::big_trim(self.copy(a)?);
        let Some(da) = self.degree(&r)? else {
            return Ok(Vec::new());
        };
        if exact && da < db {
            return Err(Error::Arithmetic);
        }
        let mut quotient = if exact {
            let len = da - db + 1;
            self.dimensions::<BigRational>(len, true)?;
            self.value(0, 1, false)?;
            vec![BigRational::zero(); len]
        } else {
            Vec::new()
        };
        while let Some(dr) = self.degree(&r)? {
            if dr < db {
                break;
            }
            let coefficient = self.binary(&r[dr], &b[db], 3)?;
            let shift = dr - db;
            if exact {
                quotient[shift] = self.clone_value(&coefficient)?;
            }
            for (j, bj) in b[..=db].iter().enumerate() {
                let sub = self.binary(&coefficient, bj, 2)?;
                r[j + shift] = self.binary(&r[j + shift], &sub, 1)?;
            }
            r = super::big_trim(r);
            if self.degree(&r)?.is_some_and(|d| d >= dr) {
                return Err(Error::Arithmetic);
            }
        }
        if exact {
            if self.degree(&r)?.is_some() {
                return Err(Error::Arithmetic);
            }
            Ok(super::big_trim(quotient))
        } else {
            Ok(r)
        }
    }
    pub(super) fn gcd(
        &mut self,
        a: &[BigRational],
        b: &[BigRational],
        max_degree: usize,
    ) -> Result<Vec<BigRational>, Error> {
        let mut a = super::big_trim(self.copy(a)?);
        let mut b = super::big_trim(self.copy(b)?);
        for _ in 0..max_degree.checked_add(4).ok_or(Error::Degree)? {
            if self.degree(&b)?.is_none() {
                return self.monic(&a);
            }
            let r = self.division(&a, &b, false)?;
            a = b;
            b = r;
        }
        Err(Error::Arithmetic)
    }
    pub(super) fn squarefree(
        &mut self,
        p: &[BigRational],
        max_degree: usize,
    ) -> Result<Vec<BigRational>, Error> {
        if self.degree(p)?.ok_or(Error::Arithmetic)? == 0 {
            return Err(Error::Arithmetic);
        }
        let derivative = self.derivative(p)?;
        let g = self.gcd(p, &derivative, max_degree)?;
        match self.degree(&g)? {
            Some(0) | None => Ok(super::big_trim(self.copy(p)?)),
            Some(_) => self.division(p, &g, true),
        }
    }
    pub(super) fn chain(
        &mut self,
        p: &[BigRational],
        max_degree: usize,
    ) -> Result<Vec<Vec<BigRational>>, Error> {
        let degree = self.degree(p)?.ok_or(Error::Arithmetic)?;
        let capacity = degree.checked_add(2).ok_or(Error::AddressSpace)?;
        self.dimensions::<Vec<BigRational>>(capacity, false)?;
        let mut chain = Vec::with_capacity(capacity);
        chain.push(self.copy(p)?);
        let derivative = self.derivative(p)?;
        self.degree(&derivative)?.ok_or(Error::Arithmetic)?;
        chain.push(derivative);
        for _ in 0..max_degree.checked_add(2).ok_or(Error::Degree)? {
            let len = chain.len();
            let mut r = self.division(&chain[len - 2], &chain[len - 1], false)?;
            if self.degree(&r)?.is_none() {
                return Ok(chain);
            }
            if r.len() >= chain[len - 1].len() {
                return Err(Error::Arithmetic);
            }
            for c in &mut r {
                self.value(c.numer().bits(), c.denom().bits(), false)?;
                *c = -&*c;
            }
            chain.push(r);
        }
        Err(Error::Arithmetic)
    }
    fn compare(&mut self, a: &BigRational, b: &BigRational) -> Result<Ordering, Error> {
        // Exact subtraction admits cross-products before the comparison.
        Ok(match super::big_sign(&self.binary(a, b, 1)?) {
            crate::Sign::Neg => Ordering::Less,
            crate::Sign::Zero => Ordering::Equal,
            crate::Sign::Pos => Ordering::Greater,
        })
    }
    fn changes(&mut self, chain: &[Vec<BigRational>], at: &BigRational) -> Result<usize, Error> {
        self.visits(chain.len())?;
        let mut previous = None;
        let mut changes = 0;
        for p in chain {
            let sign = super::big_sign(&self.eval(p, at)?);
            if sign == crate::Sign::Zero {
                continue;
            }
            if previous.is_some_and(|prev| prev != sign) {
                changes += 1;
            }
            previous = Some(sign);
        }
        Ok(changes)
    }
}

/// Exact distinct-root analysis with private, computed Sturm data.
/// Retain the request budget for every interval query; do not reset it per root.
pub struct RootAnalysis {
    chain: Vec<Vec<BigRational>>,
    constant: bool,
}
impl RootAnalysis {
    /// Prepare a bignum-integer polynomial in ascending coefficient order.
    ///
    /// # Errors
    /// Returns admission refusal or `Arithmetic` for the zero polynomial.
    pub fn new(coefficients: &[BigInt], budget: &mut Budget) -> Result<Self, Error> {
        let mut arithmetic = Arithmetic::admitted(budget);
        let p = arithmetic.input(coefficients)?;
        Self::prepare(&p, &mut arithmetic)
    }
    fn prepare(p: &[BigRational], arithmetic: &mut Arithmetic<'_>) -> Result<Self, Error> {
        let degree = arithmetic.degree(p)?.ok_or(Error::Arithmetic)?;
        if degree == 0 {
            return Ok(Self {
                chain: Vec::new(),
                constant: true,
            });
        }
        let sf = arithmetic.squarefree(p, degree)?;
        let chain = arithmetic.chain(&sf, degree)?;
        Ok(Self {
            chain,
            constant: false,
        })
    }
    /// Count distinct roots strictly inside an interval, excluding either endpoint.
    /// This is exact computed analysis, not a kernel-admitted theorem.
    ///
    /// # Errors
    /// Returns admission refusal or `Arithmetic` for a nonincreasing interval.
    pub fn count_open(
        &self,
        lo: &BigRational,
        hi: &BigRational,
        budget: &mut Budget,
    ) -> Result<usize, Error> {
        self.count_open_using(lo, hi, &mut Arithmetic::admitted(budget))
    }
    fn count_open_using(
        &self,
        lo: &BigRational,
        hi: &BigRational,
        arithmetic: &mut Arithmetic<'_>,
    ) -> Result<usize, Error> {
        if arithmetic.compare(lo, hi)? != Ordering::Less {
            return Err(Error::Arithmetic);
        }
        if self.constant {
            return Ok(0);
        }
        let count = arithmetic
            .changes(&self.chain, lo)?
            .checked_sub(arithmetic.changes(&self.chain, hi)?)
            .ok_or(Error::Arithmetic)?;
        if arithmetic.eval(&self.chain[0], hi)?.is_zero() {
            count.checked_sub(1).ok_or(Error::Arithmetic)
        } else {
            Ok(count)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn polynomial(values: &[i64]) -> Vec<BigInt> {
        values.iter().copied().map(BigInt::from).collect()
    }
    fn integer(n: i64) -> BigRational {
        BigRational::from(BigInt::from(n))
    }
    fn roomy() -> Limits {
        Limits {
            work: 10_000_000_000,
            bytes: 100_000_000,
            ..Limits::default()
        }
    }
    #[test]
    fn exact_distinct_roots_and_open_endpoints() {
        let mut budget = Budget::new(roomy());
        let analysis = RootAnalysis::new(&polynomial(&[-1, 0, 1]), &mut budget).unwrap();
        assert_eq!(
            analysis.count_open(&integer(-2), &integer(2), &mut budget),
            Ok(2)
        );
        assert_eq!(
            analysis.count_open(&integer(-1), &integer(1), &mut budget),
            Ok(0)
        );
        assert_eq!(
            analysis.count_open(&integer(-2), &integer(1), &mut budget),
            Ok(1)
        );
        let analysis = RootAnalysis::new(&polynomial(&[-2, 0, 1]), &mut budget).unwrap();
        assert_eq!(
            analysis.count_open(&integer(1), &integer(2), &mut budget),
            Ok(1)
        );
    }
    #[test]
    fn promoted_linear_coefficients_remain_exact() {
        let mut budget = Budget::new(roomy());
        let wide = BigInt::from(1u32) << 160usize;
        let coefficients = vec![-(&wide + BigInt::from(1)), wide];
        let analysis = RootAnalysis::new(&coefficients, &mut budget).unwrap();
        assert_eq!(
            analysis.count_open(&integer(1), &integer(2), &mut budget),
            Ok(1)
        );
    }
    #[test]
    fn degree_is_admitted_before_numeric_copy() {
        let mut budget = Budget::new(Limits {
            degree: 1,
            ..roomy()
        });
        assert!(matches!(
            RootAnalysis::new(&polynomial(&[-2, 0, 1]), &mut budget),
            Err(Error::Degree)
        ));
        assert_eq!(budget.usage().coefficients, 0);
        assert_eq!(budget.usage().bytes, 0);
    }
    #[test]
    fn input_precision_is_admitted_before_numeric_copy() {
        let mut budget = Budget::new(Limits {
            component_bits: 1,
            ..roomy()
        });
        assert!(matches!(
            RootAnalysis::new(&polynomial(&[-2, 1]), &mut budget),
            Err(Error::Precision)
        ));
        assert_eq!(budget.usage().coefficients, 0);
        assert_eq!(budget.usage().bytes, 0);
    }
    #[test]
    fn cumulative_coefficient_slots_precede_allocation() {
        let mut budget = Budget::new(Limits {
            coefficients: 1,
            ..roomy()
        });
        assert!(matches!(
            RootAnalysis::new(&polynomial(&[-2, 1]), &mut budget),
            Err(Error::Coefficients)
        ));
        assert_eq!(budget.usage().coefficients, 0);
    }
    #[test]
    fn cumulative_nominal_storage_precedes_allocation() {
        let mut budget = Budget::new(Limits {
            bytes: 1,
            ..roomy()
        });
        assert!(matches!(
            RootAnalysis::new(&polynomial(&[-2, 1]), &mut budget),
            Err(Error::Storage)
        ));
        assert_eq!(budget.usage().bytes, 0);
    }
    #[test]
    fn arithmetic_growth_is_admitted_before_operations() {
        let mut budget = Budget::new(Limits {
            component_bits: 3,
            ..roomy()
        });
        let mut arithmetic = Arithmetic::admitted(&mut budget);
        let a = integer(7);
        assert_eq!(arithmetic.binary(&a, &a, 2), Err(Error::Precision));
        assert_eq!(budget.usage(), Usage::default());
    }
    #[test]
    fn work_is_cumulative_across_interval_queries() {
        let mut budget = Budget::new(roomy());
        let analysis = RootAnalysis::new(&polynomial(&[-2, 0, 1]), &mut budget).unwrap();
        assert_eq!(
            analysis.count_open(&integer(1), &integer(2), &mut budget),
            Ok(1)
        );
        let spent = budget.usage();
        budget.limits.work = spent.work;
        assert_eq!(
            analysis.count_open(&integer(1), &integer(2), &mut budget),
            Err(Error::Work)
        );
        assert_eq!(budget.usage(), spent);
    }
    #[test]
    fn checked_algebraic_constructor_uses_computed_isolation() {
        let mut budget = Budget::new(roomy());
        let polynomial = polynomial(&[-2, 0, 1]);
        let lower = integer(1);
        let upper = integer(2);
        let value =
            crate::RealAlgebraic::new_big_admitted(&polynomial, &lower, &upper, &mut budget)
                .unwrap()
                .unwrap();
        assert_eq!(value.defining_poly(), polynomial.as_slice());
        assert_eq!(value.interval_ref(), (&lower, &upper));
        let used = budget.usage();
        let mut short = Budget::new(Limits {
            bytes: used.bytes - 1,
            ..roomy()
        });
        assert!(matches!(
            crate::RealAlgebraic::new_big_admitted(&polynomial, &lower, &upper, &mut short),
            Err(Error::Storage)
        ));
    }
    #[test]
    fn admitted_algebraic_comparison_refines_exact_brackets() {
        let mut budget = Budget::new(roomy());
        let value = crate::RealAlgebraic::new_big_admitted(
            &polynomial(&[-2, 0, 1]),
            &integer(1),
            &integer(2),
            &mut budget,
        )
        .unwrap()
        .unwrap();
        let three_halves = BigRational::new(BigInt::from(3), BigInt::from(2));
        let four_thirds = BigRational::new(BigInt::from(4), BigInt::from(3));
        assert_eq!(
            value.compare_big_rational_admitted(&three_halves, &mut budget),
            Ok(Ordering::Less)
        );
        assert_eq!(
            value.compare_big_rational_admitted(&four_thirds, &mut budget),
            Ok(Ordering::Greater)
        );
        assert_eq!(
            value.compare_big_rational_admitted(&integer(1), &mut budget),
            Ok(Ordering::Greater)
        );
        assert_eq!(
            value.compare_big_rational_admitted(&integer(2), &mut budget),
            Ok(Ordering::Less)
        );
    }
    #[test]
    fn admitted_algebraic_comparison_preserves_promoted_components() {
        let mut budget = Budget::new(roomy());
        let q = BigInt::from(1u32) << 160usize;
        let p = &q + BigInt::from(1);
        let coefficients = vec![-&p, q.clone()];
        let value = crate::RealAlgebraic::new_big_admitted(
            &coefficients,
            &integer(1),
            &integer(2),
            &mut budget,
        )
        .unwrap()
        .unwrap();
        let exact = BigRational::new(p, q);
        assert_eq!(
            value.compare_big_rational_admitted(&exact, &mut budget),
            Ok(Ordering::Equal)
        );
        assert_eq!(budget.usage().refinements, 0);
    }
    #[test]
    fn interval_refinement_is_cumulative_across_comparisons() {
        let mut budget = Budget::new(Limits {
            refinements: 1,
            ..roomy()
        });
        let value = crate::RealAlgebraic::new_big_admitted(
            &polynomial(&[-2, 0, 1]),
            &integer(1),
            &integer(2),
            &mut budget,
        )
        .unwrap()
        .unwrap();
        let other = BigRational::new(BigInt::from(3), BigInt::from(2));
        assert_eq!(
            value.compare_big_rational_admitted(&other, &mut budget),
            Ok(Ordering::Less)
        );
        assert_eq!(budget.usage().refinements, 1);
        assert_eq!(
            value.compare_big_rational_admitted(&other, &mut budget),
            Err(Error::Refinements)
        );
        assert_eq!(budget.usage().refinements, 1);
        // Sign analysis spends the same request-wide bisection allowance.
        let mut signs = Budget::new(Limits {
            refinements: 3,
            ..roomy()
        });
        assert_eq!(
            value.sign_at_big_admitted(&polynomial(&[-4, 3]), &mut signs),
            Ok(crate::Sign::Pos)
        );
        assert_eq!(signs.usage().refinements, 3);
        assert_eq!(
            value.sign_at_big_admitted(&polynomial(&[-4, 3]), &mut signs),
            Err(Error::Refinements)
        );
        assert_eq!(signs.usage().refinements, 3);
        let mut comparisons = Budget::new(Limits {
            refinements: 2,
            ..roomy()
        });
        let sqrt3 = crate::RealAlgebraic::new_big_admitted(
            &polynomial(&[-3, 0, 1]),
            &integer(1),
            &integer(2),
            &mut comparisons,
        )
        .unwrap()
        .unwrap();
        assert_eq!(
            value.compare_admitted(&sqrt3, &mut comparisons),
            Ok(Ordering::Less)
        );
        assert_eq!(comparisons.usage().refinements, 2);
        assert_eq!(
            value.compare_admitted(&sqrt3, &mut comparisons),
            Err(Error::Refinements)
        );
        assert_eq!(comparisons.usage().refinements, 2);
    }
    #[test]
    fn admitted_polynomial_signs_are_exact() {
        let mut budget = Budget::new(roomy());
        let value = crate::RealAlgebraic::new_big_admitted(
            &polynomial(&[-2, 0, 1]),
            &integer(1),
            &integer(2),
            &mut budget,
        )
        .unwrap()
        .unwrap();
        for (query, expected) in [
            (vec![0, 1], crate::Sign::Pos),
            (vec![-2, 1], crate::Sign::Neg),
            (vec![-2, 0, 1], crate::Sign::Zero),
            (vec![7], crate::Sign::Pos),
            (vec![-7], crate::Sign::Neg),
            (vec![0], crate::Sign::Zero),
        ] {
            assert_eq!(
                value.sign_at_big_admitted(&polynomial(&query), &mut budget),
                Ok(expected)
            );
        }
        let rational = crate::RealAlgebraic::new_big_admitted(
            &polynomial(&[-2, 1]),
            &integer(1),
            &integer(3),
            &mut budget,
        )
        .unwrap()
        .unwrap();
        assert_eq!(
            rational.sign_at_big_admitted(&polynomial(&[-3, 2]), &mut budget),
            Ok(crate::Sign::Pos)
        );
        let reversed = crate::RealAlgebraic::new_big_admitted(
            &polynomial(&[2, 0, -1]),
            &integer(1),
            &integer(2),
            &mut budget,
        )
        .unwrap()
        .unwrap();
        assert_eq!(
            reversed.sign_at_big_admitted(&polynomial(&[-4, 3]), &mut budget),
            Ok(crate::Sign::Pos)
        );
    }
    #[test]
    fn admitted_common_factor_identifies_exact_zero_at_the_isolated_root() {
        let mut budget = Budget::new(roomy());
        // The interval isolates sqrt(2) in (x^2-2)(x^2-3).
        let upper = BigRational::new(BigInt::from(3), BigInt::from(2));
        let value = crate::RealAlgebraic::new_big_admitted(
            &polynomial(&[6, 0, -5, 0, 1]),
            &integer(1),
            &upper,
            &mut budget,
        )
        .unwrap()
        .unwrap();
        assert_eq!(
            value.sign_at_big_admitted(&polynomial(&[-2, 0, 1]), &mut budget),
            Ok(crate::Sign::Zero)
        );
        assert_eq!(
            value.sign_at_big_admitted(&polynomial(&[-3, 0, 1]), &mut budget),
            Ok(crate::Sign::Neg)
        );
    }
    #[test]
    fn admitted_polynomial_signs_preserve_promoted_coefficients() {
        let mut budget = Budget::new(roomy());
        let value = crate::RealAlgebraic::new_big_admitted(
            &polynomial(&[-2, 0, 1]),
            &integer(1),
            &integer(2),
            &mut budget,
        )
        .unwrap()
        .unwrap();
        let wide = BigInt::from(1u32) << 160usize;
        let positive = vec![BigInt::from(-1), wide.clone()];
        assert_eq!(
            value.sign_at_big_admitted(&positive, &mut budget),
            Ok(crate::Sign::Pos)
        );
        let negative = vec![BigInt::from(1), -&wide];
        assert_eq!(
            value.sign_at_big_admitted(&negative, &mut budget),
            Ok(crate::Sign::Neg)
        );
        let zero = vec![-(&wide * BigInt::from(2)), BigInt::from(0), wide];
        assert_eq!(
            value.sign_at_big_admitted(&zero, &mut budget),
            Ok(crate::Sign::Zero)
        );
    }
    #[test]
    fn admitted_linear_sign_grid_matches_integer_square_comparisons() {
        let mut budget = Budget::new(Limits {
            refinements: 10_000,
            ..roomy()
        });
        let value = crate::RealAlgebraic::new_big_admitted(
            &polynomial(&[-2, 0, 1]),
            &integer(1),
            &integer(2),
            &mut budget,
        )
        .unwrap()
        .unwrap();
        for n in 1i64..=4 {
            for m in 0i64..=8 {
                let (positive, negative) = if 2 * n * n > m * m {
                    (crate::Sign::Pos, crate::Sign::Neg)
                } else {
                    (crate::Sign::Neg, crate::Sign::Pos)
                };
                assert_eq!(
                    value.sign_at_big_admitted(&polynomial(&[-m, n]), &mut budget),
                    Ok(positive),
                    "n={n},m={m}"
                );
                assert_eq!(
                    value.sign_at_big_admitted(&polynomial(&[m, -n]), &mut budget),
                    Ok(negative),
                    "n={n},m={m}"
                );
            }
        }
    }
    #[test]
    fn shared_squarefree_copy_trims_trailing_zero_coefficients() {
        let p = vec![integer(-2), integer(0), integer(1), integer(0)];
        let out = Arithmetic::unlimited().squarefree(&p, 2).unwrap();
        assert_eq!(out, p[..3]);
    }
    #[test]
    fn repeated_roots_are_counted_once() {
        let mut budget = Budget::new(roomy());
        // (x - 1)^2 is an ordinary input to distinct-root analysis.
        let analysis = RootAnalysis::new(&polynomial(&[1, -2, 1]), &mut budget).unwrap();
        assert_eq!(
            analysis.count_open(&integer(0), &integer(2), &mut budget),
            Ok(1)
        );
    }
}
