//! Arbitrary-precision rational statistics with explicit per-call admission.
//!
//! These are computed exact values, not proof certificates. Admission charges
//! nominal component/temporary bit volume before arithmetic and copies; it is
//! not a bound on gcd steps, CPU time, allocator overhead or total heap.
use num_rational::BigRational;
use num_traits::Zero;
use std::cmp::Ordering;

/// Which exact statistic to compute. Covariance uses population normalization.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operation {
    /// Arithmetic average; empty input is undefined.
    Mean,
    /// Middle sorted value or mean of the two middle values.
    Median,
    /// All most frequent values, sorted ascending; empty input returns none.
    Mode,
    /// Population centered second moment, divisor n.
    Variance,
    /// Bessel-corrected centered second moment, divisor n minus one.
    SampleVariance,
    /// Population covariance of two equal-length datasets.
    Covariance,
}
/// Independent limits for one computation; no global rational pool is used.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// Total values across both datasets.
    pub max_values: u32,
    /// Actual numerator/denominator width of every input and returned value.
    pub max_component_bits: u32,
    /// Conservative unreduced arithmetic and comparison component width.
    pub max_intermediate_bits: u32,
    /// Cumulative nominal component/copy/index bit volume.
    pub max_work_bits: u64,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            max_values: 100_000,
            max_component_bits: 1_048_576,
            max_intermediate_bits: 4_194_304,
            max_work_bits: 67_108_864,
        }
    }
}
/// The independently measured dimension that exhausted admission.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Limit {
    /// Total source population.
    Values,
    /// Actual input or output numerator/denominator width.
    ComponentBits,
    /// Conservative unreduced arithmetic/comparison width.
    IntermediateBits,
    /// Cumulative nominal bit volume.
    WorkBits,
    /// Target vector addressing capacity.
    AddressSpace,
}
/// Undefined statistics and invalid dataset shapes are distinct from limits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Empty population, or fewer than two sample-variance values.
    Undefined,
    /// Covariance populations differ in length.
    MismatchedLengths,
    /// A second dataset was supplied to a unary statistic.
    UnexpectedSecondDataset,
    /// A configured or target admission limit was reached.
    Limited(Limit),
    /// A raw `BigRational` input has a zero or negative denominator.
    InvalidRational,
}
/// A completed statistic or decline, plus nominal work actually admitted.
#[derive(Debug)]
pub struct Computation {
    /// Mode returns every tied value in ascending order; other operations one value.
    pub values: std::result::Result<Vec<BigRational>, Error>,
    /// Decimal-safe callers may render this counter as a string.
    pub work_bits_used: u64,
}
type Result<T> = std::result::Result<T, Error>;
fn limited(l: Limit) -> Error {
    Error::Limited(l)
}
fn add(a: u64, b: u64) -> Result<u64> {
    a.checked_add(b).ok_or(limited(Limit::WorkBits))
}
fn addressable(count: usize) -> Result<()> {
    let slot = std::mem::size_of::<BigRational>().max(std::mem::size_of::<usize>());
    if count > isize::MAX as usize / slot {
        return Err(limited(Limit::AddressSpace));
    }
    Ok(())
}
fn width(v: &BigRational) -> (u64, u64) {
    (v.numer().bits().max(1), v.denom().bits().max(1))
}
struct Budget {
    limits: Limits,
    used: u64,
}
impl Budget {
    fn charge(&mut self, bits: u64) -> Result<()> {
        let next = add(self.used, bits)?;
        if next > self.limits.max_work_bits {
            return Err(limited(Limit::WorkBits));
        }
        self.used = next;
        Ok(())
    }
    fn component(&self, v: &BigRational) -> Result<()> {
        let (n, d) = width(v);
        if n.max(d) > u64::from(self.limits.max_component_bits) {
            return Err(limited(Limit::ComponentBits));
        }
        Ok(())
    }
    fn temporaries(&mut self, widths: &[u64]) -> Result<()> {
        if widths
            .iter()
            .any(|n| *n > u64::from(self.limits.max_intermediate_bits))
        {
            return Err(limited(Limit::IntermediateBits));
        }
        self.charge(widths.iter().try_fold(0, |total, n| add(total, *n))?)
    }
    fn copy(&mut self, v: &BigRational) -> Result<BigRational> {
        let (n, d) = width(v);
        self.charge(add(n, d)?)?;
        Ok(v.clone())
    }
    fn sum(&mut self, a: &BigRational, b: &BigRational, subtract: bool) -> Result<BigRational> {
        let (an, ad) = width(a);
        let (bn, bd) = width(b);
        let x = add(an, bd)?;
        let y = add(bn, ad)?;
        self.temporaries(&[x, y, add(x.max(y), 1)?, add(ad, bd)?])?;
        Ok(if subtract { a - b } else { a + b })
    }
    fn product(&mut self, a: &BigRational, b: &BigRational) -> Result<BigRational> {
        let (an, ad) = width(a);
        let (bn, bd) = width(b);
        self.temporaries(&[add(an, bn)?, add(ad, bd)?])?;
        Ok(a * b)
    }
    fn divide_count(&mut self, a: &BigRational, n: usize) -> Result<BigRational> {
        if n == 0 {
            return Err(Error::Undefined);
        }
        let b = BigRational::from_integer(n.into());
        let (an, ad) = width(a);
        let (bn, bd) = width(&b);
        self.temporaries(&[add(an, bd)?, add(ad, bn)?])?;
        Ok(a / b)
    }
    fn compare(&mut self, a: &BigRational, b: &BigRational) -> Result<Ordering> {
        let (an, ad) = width(a);
        let (bn, bd) = width(b);
        self.temporaries(&[add(an, bd)?, add(bn, ad)?])?;
        Ok((a.numer() * b.denom()).cmp(&(b.numer() * a.denom())))
    }
    fn sorted(&mut self, data: &[BigRational]) -> Result<Vec<usize>> {
        let n = data.len();
        addressable(n)?;
        self.charge(
            (n as u64)
                .checked_mul(128)
                .ok_or(limited(Limit::WorkBits))?,
        )?;
        let mut order: Vec<usize> = (0..n).collect();
        let mut scratch = vec![0; n];
        let mut span = 1usize;
        while span < n {
            let mut start = 0;
            while start < n {
                let mid = start.saturating_add(span).min(n);
                let end = mid.saturating_add(span).min(n);
                let (mut left, mut right) = (start, mid);
                for slot in &mut scratch[start..end] {
                    self.charge(64)?;
                    if right == end
                        || (left < mid
                            && self.compare(&data[order[left]], &data[order[right]])?
                                != Ordering::Greater)
                    {
                        *slot = order[left];
                        left += 1;
                    } else {
                        *slot = order[right];
                        right += 1;
                    }
                }
                start = end;
            }
            std::mem::swap(&mut order, &mut scratch);
            span = span.saturating_mul(2);
        }
        Ok(order)
    }
    fn mean(&mut self, data: &[BigRational]) -> Result<BigRational> {
        if data.is_empty() {
            return Err(Error::Undefined);
        }
        let mut total = BigRational::zero();
        for v in data {
            total = self.sum(&total, v, false)?;
        }
        self.divide_count(&total, data.len())
    }
    fn execute(
        &mut self,
        op: Operation,
        xs: &[BigRational],
        ys: &[BigRational],
    ) -> Result<Vec<BigRational>> {
        if op != Operation::Covariance && !ys.is_empty() {
            return Err(Error::UnexpectedSecondDataset);
        }
        let count = xs
            .len()
            .checked_add(ys.len())
            .ok_or(limited(Limit::Values))?;
        if count as u64 > u64::from(self.limits.max_values) {
            return Err(limited(Limit::Values));
        }
        addressable(count)?;
        for v in xs.iter().chain(ys) {
            if v.denom() <= &num_bigint::BigInt::zero() {
                return Err(Error::InvalidRational);
            }
            self.component(v)?;
            let (n, d) = width(v);
            self.charge(add(n, d)?)?;
        }
        let values = match op {
            Operation::Mean => vec![self.mean(xs)?],
            Operation::Median => {
                if xs.is_empty() {
                    return Err(Error::Undefined);
                }
                let indices = self.sorted(xs)?;
                let mid = xs.len() / 2;
                let v = if xs.len() % 2 == 1 {
                    self.copy(&xs[indices[mid]])?
                } else {
                    let sum = self.sum(&xs[indices[mid - 1]], &xs[indices[mid]], false)?;
                    self.divide_count(&sum, 2)?
                };
                vec![v]
            }
            Operation::Mode => {
                let indices = self.sorted(xs)?;
                let mut best = 0;
                let mut result = Vec::new();
                let mut start = 0;
                while start < indices.len() {
                    let mut end = start + 1;
                    while end < indices.len()
                        && self.compare(&xs[indices[start]], &xs[indices[end]])? == Ordering::Equal
                    {
                        end += 1;
                    }
                    let count = end - start;
                    if count > best {
                        result.clear();
                        best = count;
                    }
                    if count == best {
                        result.push(self.copy(&xs[indices[start]])?);
                    }
                    start = end;
                }
                result
            }
            Operation::Variance | Operation::SampleVariance => {
                let divisor = if op == Operation::SampleVariance {
                    xs.len()
                        .checked_sub(1)
                        .filter(|n| *n > 0)
                        .ok_or(Error::Undefined)?
                } else {
                    xs.len()
                };
                let mean = self.mean(xs)?;
                let mut total = BigRational::zero();
                for x in xs {
                    let deviation = self.sum(x, &mean, true)?;
                    let square = self.product(&deviation, &deviation)?;
                    total = self.sum(&total, &square, false)?;
                }
                vec![self.divide_count(&total, divisor)?]
            }
            Operation::Covariance => {
                if xs.len() != ys.len() {
                    return Err(Error::MismatchedLengths);
                }
                let mx = self.mean(xs)?;
                let my = self.mean(ys)?;
                let mut total = BigRational::zero();
                for (x, y) in xs.iter().zip(ys) {
                    let dx = self.sum(x, &mx, true)?;
                    let dy = self.sum(y, &my, true)?;
                    let product = self.product(&dx, &dy)?;
                    total = self.sum(&total, &product, false)?;
                }
                vec![self.divide_count(&total, xs.len())?]
            }
        };
        for v in &values {
            self.component(v)?;
        }
        Ok(values)
    }
}
/// Compute exact statistics without interning in the shared Rational pool.
/// Raw inputs must have positive denominators; invalid raw representations decline.
/// Limits also apply to comparisons and source/result copies. Conservative
/// unreduced bounds can decline work whose reduced result would be small.
#[must_use]
pub fn compute(
    op: Operation,
    xs: &[BigRational],
    ys: &[BigRational],
    limits: Limits,
) -> Computation {
    let mut b = Budget { limits, used: 0 };
    let values = b.execute(op, xs, ys);
    Computation {
        values,
        work_bits_used: b.used,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigInt;
    fn q(n: i64) -> BigRational {
        BigRational::from_integer(n.into())
    }
    fn run(op: Operation, xs: &[BigRational], ys: &[BigRational]) -> Vec<BigRational> {
        compute(op, xs, ys, Limits::default()).values.unwrap()
    }
    #[test]
    fn wide_offsets_and_pairwise_reference_are_exact() {
        let offset = BigRational::from_integer(BigInt::from(1) << 300);
        let xs: Vec<_> = [-3, 0, 2, 7].into_iter().map(|x| &offset + q(x)).collect();
        assert_eq!(
            run(Operation::Mean, &xs, &[]),
            vec![&offset + BigRational::new(3.into(), 2.into())]
        );
        let mut pairs = BigRational::zero();
        for x in &xs {
            for y in &xs {
                let d = x - y;
                pairs += &d * &d;
            }
        }
        assert_eq!(run(Operation::Variance, &xs, &[]), vec![&pairs / q(32)]);
        assert_eq!(
            run(Operation::SampleVariance, &xs, &[]),
            vec![&pairs / q(24)]
        );
        let ys: Vec<_> = xs.iter().map(|x| q(11) - x * q(2)).collect();
        let mut cross = BigRational::zero();
        for i in 0..xs.len() {
            for j in 0..xs.len() {
                cross += (&xs[i] - &xs[j]) * (&ys[i] - &ys[j]);
            }
        }
        assert_eq!(run(Operation::Covariance, &xs, &ys), vec![cross / q(32)]);
        let wide = BigRational::new((BigInt::from(1) << 200) + 1, (BigInt::from(1) << 151) + 3);
        assert_eq!(
            run(Operation::Mean, std::slice::from_ref(&wide), &[]),
            vec![wide]
        );
    }
    #[test]
    fn finite_small_population_matches_legacy_statistics() {
        use axeyum_ir::Rational;
        for len in 0..=4u32 {
            for code in 0..5u32.pow(len) {
                let mut rest = code;
                let mut small = Vec::new();
                for _ in 0..len {
                    small.push(Rational::integer(i128::from(rest % 5) - 2));
                    rest /= 5;
                }
                let big: Vec<_> = small.iter().map(|v| v.to_big_rational()).collect();
                for (op, old) in [
                    (Operation::Mean, super::super::mean(&small)),
                    (Operation::Median, super::super::median(&small)),
                    (Operation::Variance, super::super::variance(&small)),
                    (
                        Operation::SampleVariance,
                        super::super::sample_variance(&small),
                    ),
                ] {
                    let got = compute(op, &big, &[], Limits::default()).values;
                    match old {
                        Some(v) => assert_eq!(got.unwrap(), vec![v.to_big_rational()]),
                        None => assert_eq!(got, Err(Error::Undefined)),
                    }
                }
                assert_eq!(
                    run(Operation::Mode, &big, &[]),
                    super::super::mode(&small)
                        .into_iter()
                        .map(Rational::to_big_rational)
                        .collect::<Vec<_>>()
                );
                let reversed: Vec<_> = small.iter().rev().copied().collect();
                let rb: Vec<_> = big.iter().rev().cloned().collect();
                match super::super::covariance(&small, &reversed) {
                    Some(v) => assert_eq!(
                        run(Operation::Covariance, &big, &rb),
                        vec![v.to_big_rational()]
                    ),
                    None => assert_eq!(
                        compute(Operation::Covariance, &big, &rb, Limits::default()).values,
                        Err(Error::Undefined)
                    ),
                }
            }
        }
    }
    #[test]
    fn wide_modes_and_even_medians_sort_exactly() {
        let wide = BigRational::from_integer(BigInt::from(1) << 200);
        let low = &wide + BigRational::new(1.into(), 3.into());
        let high = &wide + BigRational::new(1.into(), 2.into());
        let xs = [high.clone(), low.clone(), high.clone(), low.clone()];
        assert_eq!(
            run(Operation::Mode, &xs, &[]),
            vec![low.clone(), high.clone()]
        );
        assert_eq!(
            run(Operation::Median, &xs, &[]),
            vec![&wide + BigRational::new(5.into(), 12.into())]
        );
        assert_eq!(run(Operation::Mode, &[], &[]), Vec::<BigRational>::new());
    }
    #[test]
    fn native_value_admission_has_positive_control() {
        let xs = [q(1), q(2)];
        let mut l = Limits {
            max_values: 1,
            ..Limits::default()
        };
        assert_eq!(
            compute(Operation::Mean, &xs, &[], l).values,
            Err(limited(Limit::Values))
        );
        l.max_values = 2;
        assert!(compute(Operation::Mean, &xs, &[], l).values.is_ok());
    }
    #[test]
    fn native_component_admission_checks_inputs_and_results() {
        let xs = [q(4), q(-4)];
        let mut l = Limits {
            max_component_bits: 2,
            ..Limits::default()
        };
        assert_eq!(
            compute(Operation::Variance, &xs, &[], l).values,
            Err(limited(Limit::ComponentBits))
        );
        l.max_component_bits = 3;
        assert_eq!(
            compute(Operation::Variance, &xs, &[], l).values,
            Err(limited(Limit::ComponentBits))
        );
        l.max_component_bits = 5;
        assert_eq!(
            compute(Operation::Variance, &xs, &[], l).values.unwrap(),
            vec![q(16)]
        );
    }
    #[test]
    fn native_intermediate_admission_precedes_arithmetic_and_comparison() {
        let xs = [q(4), q(-4)];
        let mut l = Limits {
            max_intermediate_bits: 3,
            ..Limits::default()
        };
        assert_eq!(
            compute(Operation::Mean, &xs, &[], l).values,
            Err(limited(Limit::IntermediateBits))
        );
        assert_eq!(
            compute(Operation::Mode, &xs, &[], l).values,
            Err(limited(Limit::IntermediateBits))
        );
        l.max_intermediate_bits = 32;
        assert_eq!(
            compute(Operation::Mean, &xs, &[], l).values.unwrap(),
            vec![q(0)]
        );
        assert_eq!(
            compute(Operation::Mode, &xs, &[], l).values.unwrap(),
            vec![q(-4), q(4)]
        );
    }
    #[test]
    fn native_work_admission_has_exact_boundaries() {
        let xs = [q(1), q(2), q(3)];
        for op in [
            Operation::Mean,
            Operation::Median,
            Operation::Mode,
            Operation::Variance,
            Operation::SampleVariance,
            Operation::Covariance,
        ] {
            let ys = if op == Operation::Covariance {
                &xs[..]
            } else {
                &[][..]
            };
            let complete = compute(op, &xs, ys, Limits::default());
            assert!(complete.values.is_ok());
            let used = complete.work_bits_used;
            assert!(used > 0);
            let mut l = Limits {
                max_work_bits: used - 1,
                ..Limits::default()
            };
            assert_eq!(
                compute(op, &xs, ys, l).values,
                Err(limited(Limit::WorkBits))
            );
            l.max_work_bits = used;
            assert_eq!(compute(op, &xs, ys, l).values, complete.values);
        }
    }
    #[test]
    fn invalid_shapes_and_undefined_statistics_remain_distinct() {
        assert_eq!(
            compute(Operation::Covariance, &[q(1)], &[], Limits::default()).values,
            Err(Error::MismatchedLengths)
        );
        assert_eq!(
            compute(Operation::Mean, &[], &[q(1)], Limits::default()).values,
            Err(Error::UnexpectedSecondDataset)
        );
        assert_eq!(
            compute(Operation::SampleVariance, &[q(1)], &[], Limits::default()).values,
            Err(Error::Undefined)
        );
        assert_eq!(
            compute(Operation::Mean, &[], &[], Limits::default()).values,
            Err(Error::Undefined)
        );
    }
    #[test]
    fn nominal_copy_sort_and_arithmetic_work_are_accounted() {
        let mut b = Budget {
            limits: Limits::default(),
            used: 0,
        };
        assert_eq!(b.copy(&q(4)).unwrap(), q(4));
        assert_eq!(b.used, 4);
        b.used = 0;
        assert_eq!(b.sorted(&[q(2), q(1)]).unwrap(), vec![1, 0]);
        assert_eq!(b.used, 389);
        assert_eq!(
            compute(Operation::Mean, &[q(1), q(2)], &[], Limits::default()).work_bits_used,
            31
        );
    }
    #[test]
    fn address_admission_is_independent_of_caller_limits() {
        assert_eq!(addressable(usize::MAX), Err(limited(Limit::AddressSpace)));
        assert!(addressable(0).is_ok());
        assert!(addressable(2).is_ok());
    }
    #[test]
    fn raw_invalid_denominators_are_rejected_before_arithmetic() {
        for denominator in [0, -1] {
            let raw = BigRational::new_raw(1.into(), denominator.into());
            assert_eq!(
                compute(Operation::Mean, &[raw], &[], Limits::default()).values,
                Err(Error::InvalidRational)
            );
        }
    }
}
