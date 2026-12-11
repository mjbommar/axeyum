//! One request allowance for symbolic preprocessing and exact machine-root work.
use super::{RootError, RootLimit};
use crate::{CasExpr, PolynomialLimit, PolynomialLimits, PolynomialNormalization, bounded_poly};
use axeyum_ir::{Rational, poly};

/// Portable logical admission; not a hard heap or elapsed-time cap.
#[derive(Clone, Copy, Debug)]
pub struct RootLimits {
    /// Symbolic normalization's node/depth/term/payload controls, shared across calls.
    pub polynomial: PolynomialLimits,
    /// Maximum mathematical degree, checked before dense expression conversion.
    pub max_degree: u32,
    /// Cumulative normalization term work plus numeric visits/operation estimates.
    pub max_work: u64,
    /// Cumulative numeric coefficient slots, including temporary copies.
    pub max_coefficients: u64,
    /// Cumulative worklist and output interval tuples.
    pub max_intervals: u64,
    /// Cumulative isolation/refinement iterations across all operations.
    pub max_iterations: u64,
}
impl Default for RootLimits {
    fn default() -> Self {
        Self {
            polynomial: PolynomialLimits::default(),
            max_degree: 256,
            max_work: 100_000_000,
            max_coefficients: 4_000_000,
            max_intervals: 100_000,
            max_iterations: 100_000,
        }
    }
}
/// Cumulative admission already consumed by a request.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RootUsage {
    /// Normalization work and conservative numeric operation/visit estimates.
    pub work: u64,
    /// Numeric coefficient slots admitted before vector construction.
    pub coefficients: u64,
    /// Worklist/output interval tuples admitted before growth.
    pub intervals: u64,
    /// Isolation/refinement iterations.
    pub iterations: u64,
    /// Symbolic AST visits.
    pub normalization_nodes: u32,
    /// Symbolic constructor/key/term-pair work, included in `work`.
    pub normalization_term_work: u64,
    /// Shared nominal symbolic payload and numeric workspace bytes.
    pub clone_bytes: u64,
}
/// Mutable request allowance; callers retain one across preprocessing and analysis.
pub struct RootBudget {
    pub(super) limits: RootLimits,
    pub(super) used: RootUsage,
    normalization: bounded_poly::Budget,
}
impl RootBudget {
    /// Start a request with explicit limits.
    pub fn new(limits: RootLimits) -> Self {
        Self {
            normalization: bounded_poly::Budget::new(limits.polynomial),
            limits,
            used: RootUsage::default(),
        }
    }
    /// Read cumulative consumption without resetting any allowance.
    pub fn usage(&self) -> RootUsage {
        let (nodes, work, bytes) = self.normalization.usage();
        RootUsage {
            normalization_nodes: nodes,
            normalization_term_work: work,
            clone_bytes: bytes,
            ..self.used
        }
    }
    /// Charge binding conversion visits and nominal payload before allocation.
    /// This shares normalization and numeric work/storage allowance.
    ///
    /// # Errors
    /// Returns work or shared payload refusal without admitting the allocation.
    pub fn admit_conversion(&mut self, work: u64, nominal_bytes: u64) -> Result<(), RootError> {
        self.tick(work)?;
        self.normalization
            .charge_storage(nominal_bytes)
            .map_err(RootError::NormalizationLimited)
    }
    /// Admit a binding's coefficient vector before constructing it.
    ///
    /// # Errors
    /// Returns cumulative coefficient/storage/work refusal.
    pub fn admit_coefficients(&mut self, count: usize) -> Result<(), RootError> {
        self.visits(count)?;
        self.coefficients(count)
    }
    pub(super) fn tick(&mut self, amount: u64) -> Result<(), RootError> {
        let next = self.used.work.checked_add(amount).ok_or(RootLimit::Work)?;
        if next > self.limits.max_work {
            return Err(RootLimit::Work.into());
        }
        self.used.work = next;
        Ok(())
    }
    pub(super) fn visits(&mut self, count: usize) -> Result<(), RootError> {
        self.tick(u64::try_from(count).map_err(|_| RootLimit::Work)?)
    }
    pub(super) fn storage<T>(
        &mut self,
        count: usize,
        nominal_item_bytes: u64,
    ) -> Result<(), RootError> {
        let bytes = count
            .checked_mul(2)
            .and_then(|n| n.checked_mul(size_of::<T>()))
            .and_then(|n| n.checked_add(size_of::<Vec<T>>()))
            .ok_or(RootLimit::AddressSpace)?;
        if bytes > isize::MAX as usize {
            return Err(RootLimit::AddressSpace.into());
        }
        let nominal = u64::try_from(count)
            .map_err(|_| RootLimit::AddressSpace)?
            .checked_mul(2)
            .and_then(|n| n.checked_mul(nominal_item_bytes))
            .and_then(|n| n.checked_add(32))
            .ok_or(RootLimit::AddressSpace)?;
        self.normalization
            .charge_storage(nominal)
            .map_err(RootError::NormalizationLimited)
    }
    pub(super) fn coefficients(&mut self, count: usize) -> Result<(), RootError> {
        let next = self
            .used
            .coefficients
            .checked_add(u64::try_from(count).map_err(|_| RootLimit::Coefficients)?)
            .ok_or(RootLimit::Coefficients)?;
        if next > self.limits.max_coefficients {
            return Err(RootLimit::Coefficients.into());
        }
        self.storage::<Rational>(count, 32)?;
        self.used.coefficients = next;
        Ok(())
    }
    pub(super) fn interval(&mut self) -> Result<(), RootError> {
        let next = self
            .used
            .intervals
            .checked_add(1)
            .ok_or(RootLimit::Intervals)?;
        if next > self.limits.max_intervals {
            return Err(RootLimit::Intervals.into());
        }
        self.storage::<(Rational, Rational, usize)>(4, 80)?;
        self.used.intervals = next;
        Ok(())
    }
    pub(super) fn step(&mut self) -> Result<(), RootError> {
        let next = self
            .used
            .iterations
            .checked_add(1)
            .ok_or(RootLimit::Iterations)?;
        if next > self.limits.max_iterations {
            return Err(RootLimit::Iterations.into());
        }
        self.tick(1)?;
        self.used.iterations = next;
        Ok(())
    }
    pub(super) fn degree(&mut self, p: &[Rational]) -> Result<Option<usize>, RootError> {
        self.visits(p.len())?;
        let degree = poly::rat_degree(p);
        if degree.is_some_and(|n| n > self.limits.max_degree as usize) {
            return Err(RootLimit::Degree.into());
        }
        Ok(degree)
    }
    pub(super) fn copy(&mut self, p: &[Rational]) -> Result<Vec<Rational>, RootError> {
        self.visits(p.len())?;
        self.coefficients(p.len())?;
        Ok(p.to_vec())
    }
    pub(super) fn input(&mut self, p: &[Rational]) -> Result<Vec<Rational>, RootError> {
        self.visits(p.len())?;
        if p.iter().any(|coefficient| coefficient.is_big()) {
            return Err(RootError::WideInput);
        }
        match self.degree(p)? {
            None => Ok(Vec::new()),
            Some(degree) => self.copy(&p[..=degree]),
        }
    }
    pub(super) fn expression(
        &mut self,
        expr: &CasExpr,
        var: &str,
    ) -> Result<Vec<Rational>, RootError> {
        self.tick(1)?;
        let cap = self.limits.max_work - self.used.work;
        let (result, spent, global_cap, wide) =
            self.normalization.normalize_machine_capped(expr, cap);
        self.tick(spent)?;
        if wide {
            return Err(RootError::WideInput);
        }
        let polynomial = match result {
            PolynomialNormalization::Normalized(poly) => poly,
            PolynomialNormalization::Declined => return Err(RootError::NormalizationDeclined),
            PolynomialNormalization::Limited(PolynomialLimit::TermWork) if global_cap => {
                return Err(RootLimit::Work.into());
            }
            PolynomialNormalization::Limited(limit) => {
                return Err(RootError::NormalizationLimited(limit));
            }
        };
        let mut degree = None;
        for monomial in polynomial.terms.keys() {
            self.visits(
                monomial
                    .powers
                    .len()
                    .checked_add(1)
                    .ok_or(RootLimit::Work)?,
            )?;
            let mut exponent = 0usize;
            for (name, power) in &monomial.powers {
                self.visits(name.len().checked_add(var.len()).ok_or(RootLimit::Work)?)?;
                if name != var {
                    return Err(RootError::NotUnivariate);
                }
                exponent = usize::try_from(*power).map_err(|_| RootLimit::Degree)?;
            }
            if exponent > self.limits.max_degree as usize {
                return Err(RootLimit::Degree.into());
            }
            degree = Some(degree.map_or(exponent, |n: usize| n.max(exponent)));
        }
        let Some(degree) = degree else {
            return Ok(Vec::new());
        };
        let length = degree.checked_add(1).ok_or(RootLimit::AddressSpace)?;
        self.coefficients(length)?;
        self.visits(length)?;
        let mut coefficients = vec![Rational::zero(); length];
        for (monomial, coefficient) in &polynomial.terms {
            self.visits(
                monomial
                    .powers
                    .len()
                    .checked_add(1)
                    .ok_or(RootLimit::Work)?,
            )?;
            let exponent = monomial.powers.values().next().copied().unwrap_or(0);
            coefficients[usize::try_from(exponent).map_err(|_| RootLimit::Degree)?] = *coefficient;
        }
        Ok(coefficients)
    }
    // Bound the existing long-division primitive's visits/arithmetic and one copy.
    pub(super) fn division(
        &mut self,
        a: &[Rational],
        b: &[Rational],
        exact: bool,
    ) -> Result<Vec<Rational>, RootError> {
        let n = u64::try_from(a.len()).map_err(|_| RootLimit::Work)?;
        let m = u64::try_from(b.len()).map_err(|_| RootLimit::Work)?;
        let work = n
            .checked_add(1)
            .and_then(|x| {
                n.checked_add(m)
                    .and_then(|v| v.checked_add(1))
                    .and_then(|v| x.checked_mul(v))
            })
            .and_then(|v| v.checked_mul(5))
            .ok_or(RootLimit::Work)?;
        self.tick(work)?;
        self.coefficients(
            a.len()
                .checked_mul(if exact { 2 } else { 1 })
                .ok_or(RootLimit::Coefficients)?,
        )?;
        if exact {
            poly::rat_exact_div(a, b)
        } else {
            poly::rat_rem(a, b)
        }
        .ok_or(RootError::Arithmetic)
    }
    pub(super) fn derivative(&mut self, p: &[Rational]) -> Result<Vec<Rational>, RootError> {
        self.visits(p.len())?;
        self.coefficients(p.len().saturating_sub(1))?;
        poly::rat_derivative(p).ok_or(RootError::Arithmetic)
    }
    pub(super) fn monic(&mut self, p: &[Rational]) -> Result<Vec<Rational>, RootError> {
        self.visits(p.len())?;
        self.coefficients(p.len())?;
        poly::rat_make_monic(p).ok_or(RootError::Arithmetic)
    }
    pub(super) fn value(&mut self, p: &[Rational], at: Rational) -> Result<Rational, RootError> {
        self.visits(
            p.len()
                .checked_mul(2)
                .and_then(|n| n.checked_add(1))
                .ok_or(RootLimit::Work)?,
        )?;
        poly::eval_rat_poly(p, at).ok_or(RootError::Arithmetic)
    }
}
