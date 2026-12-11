//! Exact value conversions and numeric comparison, separate from representation Eq.
use super::algebraic::validate_isolation;
use super::field::Operand;
use super::{Arithmetic, Budget, Error, RootAnalysis};
use crate::{Rational, RealAlgebraic};
use axeyum_arith::big::{BigInt, BigRational, Zero};
use core::cmp::Ordering;

pub(crate) fn lift_rational(
    value: Rational,
    budget: &mut Budget,
) -> Result<super::super::BigAlgebraic, Error> {
    let mut arithmetic = Arithmetic::admitted(budget);
    let (n, d) = value.component_bits();
    arithmetic.value(n, d, false)?;
    let exact = value.to_big_rational();
    arithmetic.dimensions::<BigInt>(2, true)?;
    arithmetic.value(n, 1, false)?;
    let numerator = -exact.numer().clone();
    arithmetic.value(d, 1, false)?;
    let denominator = exact.denom().clone();
    let polynomial = vec![numerator, denominator];
    let one = arithmetic.index(1)?;
    let lo = arithmetic.binary(&exact, &one, 1)?;
    let hi = arithmetic.binary(&exact, &one, 0)?;
    arithmetic.checked_field_result(polynomial, lo, hi)
}

pub(crate) fn linear_rational(
    value: &RealAlgebraic,
    budget: &mut Budget,
) -> Result<Option<Rational>, Error> {
    Arithmetic::admitted(budget).linear_rational(value.defining_poly())
}
pub(crate) fn linear_rational_unbounded(value: &RealAlgebraic) -> Result<Option<Rational>, Error> {
    Arithmetic::unlimited().linear_rational(value.defining_poly())
}
pub(crate) fn compare_algebraic(
    a: &RealAlgebraic,
    b: &RealAlgebraic,
    budget: &mut Budget,
) -> Result<Ordering, Error> {
    Arithmetic::admitted(budget).compare_algebraic(a, b)
}
pub(crate) fn compare_algebraic_unbounded(
    a: &RealAlgebraic,
    b: &RealAlgebraic,
) -> Result<Ordering, Error> {
    Arithmetic::unlimited().compare_algebraic(a, b)
}

impl Arithmetic<'_> {
    fn linear_rational(&mut self, polynomial: &[BigInt]) -> Result<Option<Rational>, Error> {
        self.visits(polynomial.len())?;
        let length = polynomial
            .iter()
            .rposition(|value| !value.is_zero())
            .map_or(0, |i| i + 1);
        if length != 2 {
            return Ok(None);
        }
        self.precision(polynomial[0].bits(), 1)?;
        self.precision(polynomial[1].bits(), 1)?;
        self.value(polynomial[0].bits(), 1, false)?;
        let numerator = BigRational::from(-polynomial[0].clone());
        self.value(polynomial[1].bits(), 1, false)?;
        let denominator = BigRational::from(polynomial[1].clone());
        let exact = self.binary(&numerator, &denominator, 3)?;
        self.value(exact.numer().bits(), exact.denom().bits(), false)?;
        Rational::from_big_rational(&exact)
            .map(Some)
            .ok_or(Error::RationalPool)
    }
    fn probe(&mut self, value: &RealAlgebraic) -> Result<Operand, Error> {
        let polynomial = self.input(value.defining_poly())?;
        let (lo, hi) = value.interval_ref();
        validate_isolation(&polynomial, lo, hi, self)?.ok_or(Error::Arithmetic)?;
        Ok(Operand {
            polynomial,
            lo: self.clone_value(lo)?,
            hi: self.clone_value(hi)?,
        })
    }
    fn compare_algebraic(
        &mut self,
        a: &RealAlgebraic,
        b: &RealAlgebraic,
    ) -> Result<Ordering, Error> {
        let mut a = self.probe(a)?;
        let mut b = self.probe(b)?;
        if self.compare(&a.hi, &b.lo)? != Ordering::Greater {
            return Ok(Ordering::Less);
        }
        if self.compare(&b.hi, &a.lo)? != Ordering::Greater {
            return Ok(Ordering::Greater);
        }
        let lower = if self.compare(&a.lo, &b.lo)? == Ordering::Greater {
            &a.lo
        } else {
            &b.lo
        };
        let upper = if self.compare(&a.hi, &b.hi)? == Ordering::Less {
            &a.hi
        } else {
            &b.hi
        };
        let degree = a.polynomial.len().max(b.polynomial.len()) - 1;
        let common = self.gcd(&a.polynomial, &b.polynomial, degree)?;
        if self.degree(&common)?.is_some_and(|degree| degree > 0) {
            let counter = RootAnalysis::prepare(&common, self)?;
            match counter.count_open_using(lower, upper, self)? {
                0 => {}
                1 => return Ok(Ordering::Equal),
                _ => return Err(Error::Arithmetic),
            }
        }
        let mut rounds = 0usize;
        loop {
            let a_point = self.compare(&a.lo, &a.hi)? == Ordering::Equal;
            let b_point = self.compare(&b.lo, &b.hi)? == Ordering::Equal;
            if a_point && b_point {
                return self.compare(&a.lo, &b.lo);
            }
            if self.compare(&a.hi, &b.lo)? != Ordering::Greater {
                return Ok(Ordering::Less);
            }
            if self.compare(&b.hi, &a.lo)? != Ordering::Greater {
                return Ok(Ordering::Greater);
            }
            if self.budget.is_none() && rounds >= 256 {
                return Err(Error::Declined);
            }
            rounds = rounds.checked_add(1).ok_or(Error::Work)?;
            if !a_point {
                a.refine(self)?;
            }
            if !b_point {
                b.refine(self)?;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::Limits;
    use super::*;
    use crate::{Assignment, Sort, TermArena, Value, eval};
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
    fn root(values: &[i64], budget: &mut Budget) -> RealAlgebraic {
        RealAlgebraic::new_big_admitted(&polynomial(values), &integer(1), &integer(2), budget)
            .unwrap()
            .unwrap()
    }
    #[test]
    fn copy_lift_and_linear_collapse_preserve_promoted_components() {
        let mut budget = roomy();
        let exact = BigRational::new(
            (BigInt::from(1u32) << 160usize) + BigInt::from(1),
            (BigInt::from(1u32) << 145usize) + BigInt::from(3),
        );
        let rational = Rational::from_big_rational(&exact).unwrap();
        let value = RealAlgebraic::from_rational_admitted(rational, &mut budget).unwrap();
        let copy = value.clone_admitted(&mut budget).unwrap();
        assert_eq!(
            copy.compare_admitted(&value, &mut budget),
            Ok(Ordering::Equal)
        );
        assert_eq!(copy.as_rational_admitted(&mut budget), Ok(Some(rational)));
        assert_eq!(
            copy.compare_big_rational_admitted(&exact, &mut budget),
            Ok(Ordering::Equal)
        );
    }
    #[test]
    fn nonlinear_representation_is_not_forced_to_rational() {
        let mut budget = roomy();
        let value = root(&[-2, 0, 1], &mut budget);
        assert_eq!(value.as_rational_admitted(&mut budget), Ok(None));
    }
    #[test]
    fn numeric_comparison_uses_common_roots_across_polynomials() {
        let mut budget = roomy();
        let a = root(&[-2, 0, 1], &mut budget);
        let scaled = root(&[-4, 0, 2], &mut budget);
        assert_eq!(
            a.compare_admitted(&scaled, &mut budget),
            Ok(Ordering::Equal)
        );
        let upper = BigRational::new(BigInt::from(3), BigInt::from(2));
        let expanded = RealAlgebraic::new_big_admitted(
            &polynomial(&[6, 0, -5, 0, 1]),
            &integer(1),
            &upper,
            &mut budget,
        )
        .unwrap()
        .unwrap();
        assert_eq!(
            expanded.compare_admitted(&a, &mut budget),
            Ok(Ordering::Equal)
        );
    }
    #[test]
    fn numeric_comparison_refines_natural_overlapping_brackets() {
        let mut budget = roomy();
        let a = root(&[-2, 0, 1], &mut budget);
        let b = root(&[-3, 0, 1], &mut budget);
        assert_eq!(a.compare_admitted(&b, &mut budget), Ok(Ordering::Less));
        assert_eq!(b.compare_admitted(&a, &mut budget), Ok(Ordering::Greater));
        let rational =
            RealAlgebraic::from_rational_admitted(Rational::new(3, 2), &mut budget).unwrap();
        assert_eq!(
            rational.compare_admitted(&a, &mut budget),
            Ok(Ordering::Greater)
        );
        assert_eq!(
            a.compare_admitted(&rational, &mut budget),
            Ok(Ordering::Less)
        );
    }
    #[test]
    fn copy_and_lift_admission_precedes_payload_allocation() {
        let mut setup = roomy();
        let value = root(&[-2, 0, 1], &mut setup);
        let mut storage = Budget::new(Limits {
            bytes: 1,
            ..Limits::default()
        });
        assert!(matches!(
            value.clone_admitted(&mut storage),
            Err(Error::Storage)
        ));
        assert_eq!(storage.usage().coefficients, 0);
        assert_eq!(storage.usage().bytes, 0);
        let mut precision = Budget::new(Limits {
            component_bits: 1,
            ..Limits::default()
        });
        assert!(matches!(
            RealAlgebraic::from_rational_admitted(Rational::integer(7), &mut precision),
            Err(Error::Precision)
        ));
        assert_eq!(precision.usage().bytes, 0);
    }
    #[test]
    fn native_scalar_equality_and_normalization_use_exact_real_values() {
        let mut budget = roomy();
        let sqrt_two = root(&[-2, 0, 1], &mut budget);
        let scaled_root = root(&[-4, 0, 2], &mut budget);
        let mut arena = TermArena::new();
        let left_symbol = arena.declare("left_symbol", Sort::Real).unwrap();
        let right_symbol = arena.declare("right_symbol", Sort::Real).unwrap();
        let left_term = arena.var(left_symbol);
        let right_term = arena.var(right_symbol);
        let equal = arena.eq(left_term, right_term).unwrap();
        let mut assignment = Assignment::new();
        assignment.set(left_symbol, Value::RealAlgebraic(sqrt_two));
        assignment.set(right_symbol, Value::RealAlgebraic(scaled_root));
        assert_eq!(eval(&arena, equal, &assignment), Ok(Value::Bool(true)));
        let sqrt_three = root(&[-3, 0, 1], &mut budget);
        assignment.set(right_symbol, Value::RealAlgebraic(sqrt_three));
        let less = arena.real_lt(left_term, right_term).unwrap();
        assert_eq!(eval(&arena, less, &assignment), Ok(Value::Bool(true)));
        let exact = BigRational::from((BigInt::from(1u32) << 140usize) + BigInt::from(1));
        let rational = Rational::from_big_rational(&exact).unwrap();
        assignment.set(
            left_symbol,
            Value::RealAlgebraic(
                RealAlgebraic::from_rational_admitted(rational, &mut budget).unwrap(),
            ),
        );
        let literal = arena.real_const(rational);
        let equal = arena.eq(left_term, literal).unwrap();
        assert_eq!(eval(&arena, equal, &assignment), Ok(Value::Bool(true)));
        let neg = arena.real_neg(left_term).unwrap();
        assert_eq!(
            eval(&arena, neg, &assignment),
            Ok(Value::Real(Rational::from_big_rational(&(-exact)).unwrap()))
        );
    }
}
