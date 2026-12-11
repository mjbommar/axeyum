//! One arithmetic context through resultant construction and result isolation.
use super::super::{
    BIG_COMBINE_REFINE_ROUNDS, BIG_MAX_DEGREE, BIG_MAX_DEGREE_GUARD, BIG_MAX_SYLVESTER_DIM,
    BigAlgebraic, Combine, big_sign, big_trim,
};
use super::algebraic::{midpoint, validate_isolation};
use super::{Arithmetic, Budget, Error, RootAnalysis};
use crate::{RealAlgebraic, Sign};
use axeyum_arith::big::{BigInt, BigRational, Integer, Zero};
use core::cmp::Ordering;
type Polynomial = Vec<BigRational>;

#[derive(Clone, Copy)]
pub(in crate::poly_big) struct Input<'a> {
    pub(in crate::poly_big) polynomial: &'a [BigInt],
    pub(in crate::poly_big) lo: &'a BigRational,
    pub(in crate::poly_big) hi: &'a BigRational,
}
impl<'a> Input<'a> {
    fn value(value: &'a RealAlgebraic) -> Self {
        let (lo, hi) = value.interval_ref();
        Self {
            polynomial: value.defining_poly(),
            lo,
            hi,
        }
    }
}
pub(super) struct Operand {
    pub(super) polynomial: Polynomial,
    pub(super) lo: BigRational,
    pub(super) hi: BigRational,
}
impl Operand {
    pub(super) fn refine(&mut self, arithmetic: &mut Arithmetic<'_>) -> Result<Sign, Error> {
        let mid = midpoint(&self.lo, &self.hi, arithmetic)?;
        let sign = big_sign(&arithmetic.eval(&self.polynomial, &mid)?);
        if sign == Sign::Zero {
            self.lo = arithmetic.clone_value(&mid)?;
            self.hi = mid;
        } else if big_sign(&arithmetic.eval(&self.polynomial, &self.lo)?) == sign {
            self.lo = mid;
        } else {
            self.hi = mid;
        }
        Ok(sign)
    }
}

pub(crate) fn combine_admitted(
    a: &RealAlgebraic,
    b: &RealAlgebraic,
    how: Combine,
    budget: &mut Budget,
) -> Result<BigAlgebraic, Error> {
    Arithmetic::admitted(budget).field_result(Input::value(a), Input::value(b), how)
}
pub(crate) fn negate_admitted(
    value: &RealAlgebraic,
    budget: &mut Budget,
) -> Result<BigAlgebraic, Error> {
    let mut arithmetic = Arithmetic::admitted(budget);
    let input = Input::value(value);
    let original = arithmetic.input(input.polynomial)?;
    validate_isolation(&original, input.lo, input.hi, &mut arithmetic)?.ok_or(Error::Arithmetic)?;
    let mut polynomial = arithmetic.copy_integers(input.polynomial)?;
    for (i, coefficient) in polynomial.iter_mut().enumerate() {
        arithmetic.visits(1)?;
        if i % 2 == 1 {
            *coefficient = -core::mem::take(coefficient);
        }
    }
    let lo = -arithmetic.clone_value(input.hi)?;
    let hi = -arithmetic.clone_value(input.lo)?;
    arithmetic.checked_field_result(polynomial, lo, hi)
}

impl Arithmetic<'_> {
    fn zero_polynomial(&mut self, length: usize) -> Result<Polynomial, Error> {
        self.dimensions::<BigRational>(length, true)?;
        Ok(vec![self.index(0)?; length])
    }
    fn copy_integers(&mut self, values: &[BigInt]) -> Result<Vec<BigInt>, Error> {
        self.dimensions::<BigInt>(values.len(), true)?;
        let mut result = Vec::with_capacity(values.len());
        for value in values {
            self.value(value.bits(), 1, false)?;
            result.push(value.clone());
        }
        Ok(result)
    }
    /// Exact denominator clearing, shared with the legacy native helper.
    pub(in crate::poly_big) fn integer_polynomial(
        &mut self,
        values: &[BigRational],
    ) -> Result<Vec<BigInt>, Error> {
        if values.is_empty() {
            return Err(Error::Arithmetic);
        }
        self.visits(values.len())?;
        self.value(1, 1, false)?;
        let mut lcm = BigInt::from(1);
        for value in values {
            self.precision(value.numer().bits(), value.denom().bits())?;
            let bits = lcm
                .bits()
                .checked_add(value.denom().bits())
                .ok_or(Error::Precision)?;
            self.value(bits, 1, true)?;
            lcm = lcm.lcm(value.denom());
        }
        self.dimensions::<BigInt>(values.len(), true)?;
        let mut result = Vec::with_capacity(values.len());
        for value in values {
            let bits = value
                .numer()
                .bits()
                .checked_add(lcm.bits())
                .ok_or(Error::Precision)?;
            self.value(bits, 1, true)?;
            let scaled = value.numer() * &lcm;
            let bits = scaled
                .bits()
                .checked_add(value.denom().bits())
                .ok_or(Error::Precision)?;
            self.value(bits, 1, true)?;
            let (quotient, remainder) = scaled.div_rem(value.denom());
            if !remainder.is_zero() {
                return Err(Error::Arithmetic);
            }
            result.push(quotient);
        }
        self.visits(result.len())?;
        while result.len() > 1 && result.last().is_some_and(Zero::is_zero) {
            result.pop();
        }
        Ok(result)
    }
    fn binomial(&mut self, n: usize, k: usize) -> Result<BigRational, Error> {
        if n > BIG_MAX_DEGREE || k > n {
            return Err(Error::Declined);
        }
        let k = k.min(n - k);
        self.visits(k + 1)?;
        // All callers establish n <=24 before this bounded machine computation.
        let mut value = 1u128;
        for i in 0..k {
            value = value
                .checked_mul((n - i) as u128)
                .ok_or(Error::Arithmetic)?
                / (i + 1) as u128;
        }
        self.value(u64::from(u128::BITS - value.leading_zeros()), 1, false)?;
        Ok(BigRational::from(BigInt::from(value)))
    }
    fn constant_coefficients(
        &mut self,
        polynomial: &[BigRational],
    ) -> Result<Vec<Polynomial>, Error> {
        self.dimensions::<Polynomial>(polynomial.len(), false)?;
        let mut result = Vec::with_capacity(polynomial.len());
        for coefficient in polynomial {
            self.dimensions::<BigRational>(1, true)?;
            result.push(vec![self.clone_value(coefficient)?]);
        }
        Ok(result)
    }
    fn beta(&mut self, polynomial: &[BigRational], how: Combine) -> Result<Vec<Polynomial>, Error> {
        let n = self.degree(polynomial)?.ok_or(Error::Declined)?;
        if n == 0 || n > BIG_MAX_DEGREE {
            return Err(Error::Declined);
        }
        self.dimensions::<Polynomial>(n + 1, false)?;
        let mut result = Vec::with_capacity(n + 1);
        match how {
            Combine::Sum => {
                for i in 0..=n {
                    let mut coefficients = self.zero_polynomial(n - i + 1)?;
                    for j in i..=n {
                        self.visits(1)?;
                        if polynomial[j].is_zero() {
                            continue;
                        }
                        let binomial = self.binomial(j, i)?;
                        let term = self.binary(&polynomial[j], &binomial, 2)?;
                        let term = if i % 2 == 0 { term } else { -term };
                        coefficients[j - i] = self.binary(&coefficients[j - i], &term, 0)?;
                    }
                    result.push(coefficients);
                }
            }
            Combine::Product => {
                for _ in 0..=n {
                    result.push(self.zero_polynomial(1)?);
                }
                for (j, coefficient) in polynomial.iter().enumerate() {
                    self.visits(1)?;
                    if coefficient.is_zero() {
                        continue;
                    }
                    let mut coefficients = self.zero_polynomial(j + 1)?;
                    coefficients[j] = self.clone_value(coefficient)?;
                    result[n - j] = coefficients;
                }
            }
        }
        Ok(result)
    }
    fn field_dimension(&mut self, m: usize, n: usize) -> Result<usize, Error> {
        if m == 0 || n == 0 {
            return Err(Error::Declined);
        }
        let dimension = m.checked_add(n).ok_or(Error::AddressSpace)?;
        if dimension > BIG_MAX_SYLVESTER_DIM {
            return Err(Error::Dimension);
        }
        self.matrix_dimension(dimension)?;
        Ok(dimension)
    }
    fn sylvester(
        &mut self,
        a: &[Polynomial],
        b: &[Polynomial],
    ) -> Result<Vec<Vec<Polynomial>>, Error> {
        let m = a.len().checked_sub(1).ok_or(Error::Declined)?;
        let n = b.len().checked_sub(1).ok_or(Error::Declined)?;
        let dimension = self.field_dimension(m, n)?;
        self.dimensions::<Vec<Polynomial>>(dimension, false)?;
        let mut matrix = Vec::with_capacity(dimension);
        for _ in 0..dimension {
            self.dimensions::<Polynomial>(dimension, false)?;
            let mut row = Vec::with_capacity(dimension);
            for _ in 0..dimension {
                row.push(self.zero_polynomial(1)?);
            }
            matrix.push(row);
        }
        for (i, row) in matrix.iter_mut().take(n).enumerate() {
            for (j, coefficient) in a.iter().rev().enumerate() {
                row[i + j] = self.copy(coefficient)?;
            }
        }
        for (i, row) in matrix.iter_mut().skip(n).take(m).enumerate() {
            for (j, coefficient) in b.iter().rev().enumerate() {
                row[i + j] = self.copy(coefficient)?;
            }
        }
        Ok(matrix)
    }
    fn resultant(&mut self, a: &[Polynomial], b: &[Polynomial]) -> Result<Vec<BigInt>, Error> {
        let matrix = self.sylvester(a, b)?;
        let determinant = self.determinant(&matrix)?;
        if self.degree(&determinant)?.is_none() {
            return Err(Error::Declined);
        }
        let integers = self.integer_polynomial(&determinant)?;
        if integers.len() <= 1 {
            return Err(Error::Declined);
        }
        let rational = self.input(&integers)?;
        let squarefree = self.squarefree(&rational, BIG_MAX_DEGREE_GUARD)?;
        let result = self.integer_polynomial(&squarefree)?;
        if result.len() <= 1 || result.last().is_some_and(Zero::is_zero) {
            return Err(Error::Declined);
        }
        Ok(result)
    }
    fn polynomial_add(
        &mut self,
        a: &[BigRational],
        b: &[BigRational],
    ) -> Result<Polynomial, Error> {
        let mut result = self.zero_polynomial(a.len().max(b.len()))?;
        for (i, slot) in result.iter_mut().enumerate() {
            if let Some(value) = a.get(i) {
                *slot = self.binary(slot, value, 0)?;
            }
            if let Some(value) = b.get(i) {
                *slot = self.binary(slot, value, 0)?;
            }
        }
        Ok(result)
    }
    fn polynomial_mul(
        &mut self,
        a: &[BigRational],
        b: &[BigRational],
    ) -> Result<Polynomial, Error> {
        if a.is_empty() || b.is_empty() {
            return self.zero_polynomial(1);
        }
        let length = a
            .len()
            .checked_add(b.len())
            .and_then(|n| n.checked_sub(1))
            .ok_or(Error::AddressSpace)?;
        let mut result = self.zero_polynomial(length)?;
        for (i, left) in a.iter().enumerate() {
            self.visits(1)?;
            if left.is_zero() {
                continue;
            }
            for (j, right) in b.iter().enumerate() {
                let product = self.binary(left, right, 2)?;
                result[i + j] = self.binary(&result[i + j], &product, 0)?;
            }
        }
        Ok(result)
    }
    fn shift(&mut self, polynomial: &[BigRational], c: &BigRational) -> Result<Polynomial, Error> {
        self.dimensions::<BigRational>(2, true)?;
        let linear = vec![-self.clone_value(c)?, self.index(1)?];
        let mut result = self.zero_polynomial(1)?;
        for coefficient in polynomial.iter().rev() {
            let product = self.polynomial_mul(&result, &linear)?;
            result = self.polynomial_add(&product, core::slice::from_ref(coefficient))?;
        }
        Ok(big_trim(result))
    }
    fn scale(&mut self, polynomial: &[BigRational], c: &BigRational) -> Result<Polynomial, Error> {
        let mut power = self.index(1)?;
        self.dimensions::<BigRational>(polynomial.len(), true)?;
        let mut result = Vec::with_capacity(polynomial.len());
        for (i, coefficient) in polynomial.iter().enumerate() {
            result.push(self.binary(coefficient, &power, 3)?);
            if i + 1 < polynomial.len() {
                power = self.binary(&power, c, 2)?;
            }
        }
        Ok(big_trim(result))
    }
    fn combined_interval(
        &mut self,
        a: &Operand,
        b: &Operand,
        how: Combine,
    ) -> Result<(BigRational, BigRational), Error> {
        match how {
            Combine::Sum => Ok((self.binary(&a.lo, &b.lo, 0)?, self.binary(&a.hi, &b.hi, 0)?)),
            Combine::Product => {
                let values = [
                    self.binary(&a.lo, &b.lo, 2)?,
                    self.binary(&a.lo, &b.hi, 2)?,
                    self.binary(&a.hi, &b.lo, 2)?,
                    self.binary(&a.hi, &b.hi, 2)?,
                ];
                let mut lo = self.clone_value(&values[0])?;
                let mut hi = self.clone_value(&values[0])?;
                for value in &values[1..] {
                    if self.compare(value, &lo)? == Ordering::Less {
                        lo = self.clone_value(value)?;
                    }
                    if self.compare(value, &hi)? == Ordering::Greater {
                        hi = self.clone_value(value)?;
                    }
                }
                Ok((lo, hi))
            }
        }
    }
    fn field_payload(
        &mut self,
        polynomial: Vec<BigInt>,
        lo: BigRational,
        hi: BigRational,
    ) -> Result<BigAlgebraic, Error> {
        self.dimensions::<BigAlgebraic>(1, false)?;
        Ok(BigAlgebraic {
            poly: polynomial,
            lo,
            hi,
        })
    }
    pub(super) fn checked_field_result(
        &mut self,
        polynomial: Vec<BigInt>,
        lo: BigRational,
        hi: BigRational,
    ) -> Result<BigAlgebraic, Error> {
        let rational = self.input(&polynomial)?;
        validate_isolation(&rational, &lo, &hi, self)?.ok_or(Error::Declined)?;
        self.field_payload(polynomial, lo, hi)
    }
    fn rational_result(
        &mut self,
        other: &Operand,
        c: &BigRational,
        how: Combine,
    ) -> Result<BigAlgebraic, Error> {
        if self.compare(&other.lo, &other.hi)? != Ordering::Less {
            return Err(Error::Declined);
        }
        let (composed, lo, hi) = match how {
            Combine::Sum => (
                self.shift(&other.polynomial, c)?,
                self.binary(&other.lo, c, 0)?,
                self.binary(&other.hi, c, 0)?,
            ),
            Combine::Product => {
                if c.is_zero() {
                    self.dimensions::<BigInt>(2, true)?;
                    self.value(0, 1, false)?;
                    self.value(1, 1, false)?;
                    let polynomial = vec![BigInt::from(0), BigInt::from(1)];
                    let lo = -self.index(1)?;
                    let hi = self.index(1)?;
                    return self.checked_field_result(polynomial, lo, hi);
                }
                let x = self.binary(&other.lo, c, 2)?;
                let y = self.binary(&other.hi, c, 2)?;
                let (lo, hi) = if self.compare(&x, &y)? == Ordering::Less {
                    (x, y)
                } else {
                    (y, x)
                };
                (self.scale(&other.polynomial, c)?, lo, hi)
            }
        };
        let squarefree = self.squarefree(&composed, BIG_MAX_DEGREE_GUARD)?;
        let polynomial = self.integer_polynomial(&squarefree)?;
        self.checked_field_result(polynomial, lo, hi)
    }
    fn isolate_result(
        &mut self,
        mut a: Operand,
        mut b: Operand,
        polynomial: &[BigInt],
        how: Combine,
    ) -> Result<BigAlgebraic, Error> {
        let rational = self.input(polynomial)?;
        let counter = RootAnalysis {
            chain: self.chain(&rational, BIG_MAX_DEGREE_GUARD)?,
            constant: false,
        };
        for _ in 0..BIG_COMBINE_REFINE_ROUNDS {
            let (lo, hi) = self.combined_interval(&a, &b, how)?;
            if self.compare(&lo, &hi)? != Ordering::Less {
                return Err(Error::Declined);
            }
            let left = big_sign(&self.eval(&rational, &lo)?);
            let right = big_sign(&self.eval(&rational, &hi)?);
            if matches!(
                (left, right),
                (Sign::Neg, Sign::Pos) | (Sign::Pos, Sign::Neg)
            ) && counter.count_open_using(&lo, &hi, self)? == 1
            {
                let polynomial = self.copy_integers(polynomial)?;
                return self.field_payload(polynomial, lo, hi);
            }
            if a.refine(self)? == Sign::Zero {
                return self.rational_result(&b, &a.lo, how);
            }
            if b.refine(self)? == Sign::Zero {
                return self.rational_result(&a, &b.lo, how);
            }
        }
        Err(Error::Declined)
    }
    /// Same resultant/refinement body for native legacy and admitted field calls.
    pub(in crate::poly_big) fn field_result(
        &mut self,
        a: Input<'_>,
        b: Input<'_>,
        how: Combine,
    ) -> Result<BigAlgebraic, Error> {
        let visits = a
            .polynomial
            .len()
            .checked_add(b.polynomial.len())
            .ok_or(Error::Work)?;
        self.visits(visits)?;
        let m = a
            .polynomial
            .iter()
            .rposition(|v| !v.is_zero())
            .ok_or(Error::Declined)?;
        let n = b
            .polynomial
            .iter()
            .rposition(|v| !v.is_zero())
            .ok_or(Error::Declined)?;
        // Establish the dimension before bivariate or dense matrix construction.
        self.field_dimension(m, n)?;
        let pa = self.input(a.polynomial)?;
        let pb = self.input(b.polynomial)?;
        if self.budget.is_some() {
            validate_isolation(&pa, a.lo, a.hi, self)?.ok_or(Error::Arithmetic)?;
            validate_isolation(&pb, b.lo, b.hi, self)?.ok_or(Error::Arithmetic)?;
        }
        let coefficients_a = self.constant_coefficients(&pa)?;
        let coefficients_b = self.beta(&pb, how)?;
        let result = self.resultant(&coefficients_a, &coefficients_b)?;
        let a = Operand {
            polynomial: pa,
            lo: self.clone_value(a.lo)?,
            hi: self.clone_value(a.hi)?,
        };
        let b = Operand {
            polynomial: pb,
            lo: self.clone_value(b.lo)?,
            hi: self.clone_value(b.hi)?,
        };
        self.isolate_result(a, b, &result, how)
    }
}

#[cfg(test)]
mod tests {
    use super::super::Limits;
    use super::*;
    fn integer(n: i64) -> BigRational {
        BigRational::from(BigInt::from(n))
    }
    fn polynomial(values: &[i64]) -> Vec<BigInt> {
        values.iter().copied().map(BigInt::from).collect()
    }
    fn roomy() -> Budget {
        Budget::new(Limits {
            work: 100_000_000_000,
            bytes: 1_000_000_000,
            refinements: 10_000,
            ..Limits::default()
        })
    }
    fn root(n: i64, budget: &mut Budget) -> RealAlgebraic {
        RealAlgebraic::new_big_admitted(&polynomial(&[-n, 0, 1]), &integer(1), &integer(2), budget)
            .unwrap()
            .unwrap()
    }
    #[test]
    fn general_field_values_replay_against_known_polynomials() {
        let mut budget = Budget::new(Limits::default());
        let a = root(2, &mut budget);
        let b = root(3, &mut budget);
        let sum = a.add_admitted(&b, &mut budget).unwrap();
        assert_eq!(
            sum.sign_at_big_admitted(&polynomial(&[1, 0, -10, 0, 1]), &mut budget),
            Ok(Sign::Zero)
        );
        assert_eq!(
            sum.compare_big_rational_admitted(
                &BigRational::new(BigInt::from(31), BigInt::from(10)),
                &mut budget
            ),
            Ok(Ordering::Greater)
        );
        assert_eq!(
            sum.compare_big_rational_admitted(
                &BigRational::new(BigInt::from(32), BigInt::from(10)),
                &mut budget
            ),
            Ok(Ordering::Less)
        );
        let product = a.mul_admitted(&b, &mut budget).unwrap();
        assert_eq!(
            product.sign_at_big_admitted(&polynomial(&[-6, 0, 1]), &mut budget),
            Ok(Sign::Zero)
        );
        let negative = a.neg_admitted(&mut budget).unwrap();
        assert_eq!(
            negative.sign_at_big_admitted(&polynomial(&[-2, 0, 1]), &mut budget),
            Ok(Sign::Zero)
        );
        assert_eq!(
            negative.compare_big_rational_admitted(&integer(0), &mut budget),
            Ok(Ordering::Less)
        );
    }
    #[test]
    fn rational_collapse_preserves_exact_scaling_and_operand_order() {
        let mut budget = roomy();
        let a = root(2, &mut budget);
        let third = RealAlgebraic::from_rational(crate::Rational::new(1, 3)).unwrap();
        for product in [
            a.mul_admitted(&third, &mut budget).unwrap(),
            third.mul_admitted(&a, &mut budget).unwrap(),
        ] {
            assert_eq!(
                product.sign_at_big_admitted(&polynomial(&[-2, 0, 9]), &mut budget),
                Ok(Sign::Zero)
            );
            assert_eq!(
                product.compare_big_rational_admitted(&integer(0), &mut budget),
                Ok(Ordering::Greater)
            );
        }
        let negative = RealAlgebraic::from_rational(crate::Rational::new(-1, 3)).unwrap();
        let product = a.mul_admitted(&negative, &mut budget).unwrap();
        assert_eq!(
            product.sign_at_big_admitted(&polynomial(&[-2, 0, 9]), &mut budget),
            Ok(Sign::Zero)
        );
        assert_eq!(
            product.compare_big_rational_admitted(&integer(0), &mut budget),
            Ok(Ordering::Less)
        );
        let sum = a.add_admitted(&third, &mut budget).unwrap();
        assert_eq!(
            sum.sign_at_big_admitted(&polynomial(&[-17, -6, 9]), &mut budget),
            Ok(Sign::Zero)
        );
    }
    #[test]
    fn genuine_zero_operand_collapse_produces_exact_zero() {
        let mut budget = roomy();
        let quarter = BigRational::new(BigInt::from(1), BigInt::from(4));
        let zero = RealAlgebraic::new_big_admitted(
            &polynomial(&[0, -1, 3]),
            &(-&quarter),
            &quarter,
            &mut budget,
        )
        .unwrap()
        .unwrap();
        let a = root(2, &mut budget);
        let product = zero.mul_admitted(&a, &mut budget).unwrap();
        assert_eq!(
            product.compare_big_rational_admitted(&integer(0), &mut budget),
            Ok(Ordering::Equal)
        );
        assert_eq!(product.defining_poly(), polynomial(&[0, 1]).as_slice());
    }
    #[test]
    fn promoted_rational_field_operand_preserves_exact_coefficients() {
        let mut budget = roomy();
        let a = root(2, &mut budget);
        let wide = (BigInt::from(1u32) << 140usize) + BigInt::from(1);
        let rational =
            crate::Rational::from_big_rational(&BigRational::from(wide.clone())).unwrap();
        let value = RealAlgebraic::from_rational(rational).unwrap();
        let sum = a.add_admitted(&value, &mut budget).unwrap();
        let query = vec![
            &wide * &wide - BigInt::from(2),
            -&wide * BigInt::from(2),
            BigInt::from(1),
        ];
        assert_eq!(
            sum.sign_at_big_admitted(&query, &mut budget),
            Ok(Sign::Zero)
        );
        assert_eq!(
            sum.compare_big_rational_admitted(&BigRational::from(wide), &mut budget),
            Ok(Ordering::Greater)
        );
    }
    #[test]
    fn field_work_uses_the_cumulative_request_allowance() {
        let mut budget = roomy();
        let a = root(2, &mut budget);
        let b = root(3, &mut budget);
        let _sum = a.add_admitted(&b, &mut budget).unwrap();
        let spent = budget.usage();
        assert!(spent.work > 0 && spent.coefficients > 0 && spent.bytes > 0);
        budget.limits.work = spent.work;
        assert!(matches!(a.mul_admitted(&b, &mut budget), Err(Error::Work)));
        assert_eq!(budget.usage(), spent);
    }
    #[test]
    fn denominator_clearing_is_exact_and_admitted() {
        let values = vec![
            BigRational::new(BigInt::from(1), BigInt::from(2)),
            BigRational::new(BigInt::from(1), BigInt::from(3)),
        ];
        let mut budget = roomy();
        assert_eq!(
            Arithmetic::admitted(&mut budget).integer_polynomial(&values),
            Ok(polynomial(&[3, 2]))
        );
        let mut small = Budget::new(Limits {
            component_bits: 2,
            ..Limits::default()
        });
        assert_eq!(
            Arithmetic::admitted(&mut small).integer_polynomial(&values),
            Err(Error::Precision)
        );
    }
}
