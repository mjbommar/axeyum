//! Admitted isolation, exact algebraic signs and rational comparisons.
use super::super::big_sign;
use super::{Arithmetic, Budget, Error, RootAnalysis};
use crate::Sign;
use axeyum_arith::big::{BigInt, BigRational, Zero};
use core::cmp::Ordering;

// Revalidate the defining interval once, without copying its polynomial twice.
fn isolated_polynomial(
    polynomial: &[BigInt],
    lo: &BigRational,
    hi: &BigRational,
    arithmetic: &mut Arithmetic<'_>,
) -> Result<Option<(Vec<BigRational>, Sign)>, Error> {
    let original = arithmetic.input(polynomial)?;
    let Some(sign) = validate_isolation(&original, lo, hi, arithmetic)? else {
        return Ok(None);
    };
    Ok(Some((original, sign)))
}

pub(super) fn validate_isolation(
    original: &[BigRational],
    lo: &BigRational,
    hi: &BigRational,
    arithmetic: &mut Arithmetic<'_>,
) -> Result<Option<Sign>, Error> {
    let analysis = RootAnalysis::prepare(original, arithmetic)?;
    if analysis.count_open_using(lo, hi, arithmetic)? != 1 {
        return Ok(None);
    }
    let left = big_sign(&arithmetic.eval(original, lo)?);
    let right = big_sign(&arithmetic.eval(original, hi)?);
    if !matches!(
        (left, right),
        (Sign::Neg, Sign::Pos) | (Sign::Pos, Sign::Neg)
    ) {
        return Ok(None);
    }
    Ok(Some(left))
}

// One cumulative bisection allowance, also used by rational comparison.
pub(super) fn midpoint(
    lo: &BigRational,
    hi: &BigRational,
    arithmetic: &mut Arithmetic<'_>,
) -> Result<BigRational, Error> {
    arithmetic.refine()?;
    arithmetic.value(2, 1, false)?;
    let two = BigRational::from(BigInt::from(2));
    let sum = arithmetic.binary(lo, hi, 0)?;
    arithmetic.binary(&sum, &two, 3)
}

/// Exact sign with independently checked isolation and a root-free side condition.
pub(crate) fn sign_isolated(
    polynomial: &[BigInt],
    lower: &BigRational,
    upper: &BigRational,
    query: &[BigInt],
    budget: &mut Budget,
) -> Result<Sign, Error> {
    let mut arithmetic = Arithmetic::admitted(budget);
    let (original, left_sign) =
        isolated_polynomial(polynomial, lower, upper, &mut arithmetic)?.ok_or(Error::Arithmetic)?;
    let q = arithmetic.input(query)?;
    let Some(query_degree) = arithmetic.degree(&q)? else {
        return Ok(Sign::Zero);
    };
    if query_degree == 0 {
        return Ok(big_sign(&q[0]));
    }
    // A common root in this unique-root bracket is the represented value.
    // This covers proper common factors as well as whole-polynomial divisibility.
    let max_degree = query_degree.max(original.len() - 1);
    let gcd = arithmetic.gcd(&original, &q, max_degree)?;
    if arithmetic.degree(&gcd)?.is_some_and(|degree| degree > 0) {
        let common = RootAnalysis::prepare(&gcd, &mut arithmetic)?;
        match common.count_open_using(lower, upper, &mut arithmetic)? {
            0 => {}
            1 => return Ok(Sign::Zero),
            _ => return Err(Error::Arithmetic),
        }
    }
    let counter = RootAnalysis::prepare(&q, &mut arithmetic)?;
    let mut lo = arithmetic.clone_value(lower)?;
    let mut hi = arithmetic.clone_value(upper)?;
    loop {
        if counter.count_open_using(&lo, &hi, &mut arithmetic)? == 0 {
            // With no query root strictly inside, continuity transfers a
            // nonzero endpoint sign throughout the open defining interval.
            let left = big_sign(&arithmetic.eval(&q, &lo)?);
            if left != Sign::Zero {
                return Ok(left);
            }
            let right = big_sign(&arithmetic.eval(&q, &hi)?);
            if right != Sign::Zero {
                return Ok(right);
            }
        }
        let mid = midpoint(&lo, &hi, &mut arithmetic)?;
        let sign = big_sign(&arithmetic.eval(&original, &mid)?);
        if sign == Sign::Zero {
            return Ok(big_sign(&arithmetic.eval(&q, &mid)?));
        }
        if sign == left_sign {
            lo = mid;
        } else {
            hi = mid;
        }
    }
}

/// Compare an independently isolated algebraic value with an exact rational.
pub(crate) fn compare_isolated(
    polynomial: &[BigInt],
    lower: &BigRational,
    upper: &BigRational,
    other: &BigRational,
    budget: &mut Budget,
) -> Result<Ordering, Error> {
    let mut arithmetic = Arithmetic::admitted(budget);
    let (original, left_sign) =
        isolated_polynomial(polynomial, lower, upper, &mut arithmetic)?.ok_or(Error::Arithmetic)?;
    if arithmetic.compare(other, lower)? != Ordering::Greater {
        return Ok(Ordering::Greater);
    }
    if arithmetic.compare(other, upper)? != Ordering::Less {
        return Ok(Ordering::Less);
    }
    if arithmetic.eval(&original, other)?.is_zero() {
        return Ok(Ordering::Equal);
    }
    let mut lo = arithmetic.clone_value(lower)?;
    let mut hi = arithmetic.clone_value(upper)?;
    loop {
        let midpoint = midpoint(&lo, &hi, &mut arithmetic)?;
        let sign = big_sign(&arithmetic.eval(&original, &midpoint)?);
        if sign == crate::Sign::Zero {
            return arithmetic.compare(&midpoint, other);
        }
        if sign == left_sign {
            lo = midpoint;
        } else {
            hi = midpoint;
        }
        if arithmetic.compare(other, &lo)? != Ordering::Greater {
            return Ok(Ordering::Greater);
        }
        if arithmetic.compare(other, &hi)? != Ordering::Less {
            return Ok(Ordering::Less);
        }
    }
}

/// Independently establish the native sign bracket and unique-root invariant,
/// then admit the owned payload before constructing a native algebraic value.
pub(crate) struct IsolatedPayload {
    pub(crate) polynomial: Vec<BigInt>,
    pub(crate) lo: BigRational,
    pub(crate) hi: BigRational,
}

pub(crate) fn isolated_payload(
    polynomial: &[BigInt],
    lo: &BigRational,
    hi: &BigRational,
    budget: &mut Budget,
) -> Result<Option<IsolatedPayload>, Error> {
    let mut arithmetic = Arithmetic::admitted(budget);
    if isolated_polynomial(polynomial, lo, hi, &mut arithmetic)?.is_none() {
        return Ok(None);
    }
    arithmetic.dimensions::<(Vec<BigInt>, BigRational, BigRational)>(1, false)?;
    arithmetic.dimensions::<BigInt>(polynomial.len(), true)?;
    let mut owned = Vec::with_capacity(polynomial.len());
    for coefficient in polynomial {
        arithmetic.value(coefficient.bits(), 1, false)?;
        owned.push(coefficient.clone());
    }
    let lo = arithmetic.clone_value(lo)?;
    let hi = arithmetic.clone_value(hi)?;
    Ok(Some(IsolatedPayload {
        polynomial: owned,
        lo,
        hi,
    }))
}
