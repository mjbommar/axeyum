//! Cumulative admission for exact machine-rational root analysis.
//!
//! This is a computed root-analysis route, not a kernel proof or wire certificate.
//! The legacy machine Sturm and independent bignum routes remain unchanged.
use crate::{CasExpr, PolynomialLimit};
use axeyum_ir::Rational;
use core::cmp::Ordering;
#[path = "sturm_admitted_budget.rs"]
mod budget;
pub use budget::{RootBudget, RootLimits, RootUsage};

/// The allowance which prevented complete root analysis.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RootLimit {
    /// Mathematical degree, checked before dense expression allocation.
    Degree,
    /// Cumulative work.
    Work,
    /// Cumulative numeric coefficient slots.
    Coefficients,
    /// Worklist and output interval tuples.
    Intervals,
    /// Isolation/refinement iterations.
    Iterations,
    /// Checked vector dimension or target addressability.
    AddressSpace,
}
/// A typed refusal; none of these supplies a partial mathematical result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RootError {
    /// An input uses the promoted representation outside this machine route.
    WideInput,
    /// A shared root allowance was exhausted.
    Limit(RootLimit),
    /// Symbolic preprocessing or shared payload allowance was exhausted.
    NormalizationLimited(PolynomialLimit),
    /// Symbolic normalization declined unsupported syntax or coefficient/exponent representation.
    NormalizationDeclined,
    /// A coefficient mentions a variable other than the requested one.
    NotUnivariate,
    /// The checked machine-rational arithmetic or primitive declined.
    Arithmetic,
    /// A nonempty domain of the zero polynomial has infinitely many roots.
    InfiniteRoots,
    /// Approximation requires strictly positive width.
    NonPositiveWidth,
    /// A computed chain/count/interval did not satisfy its required invariant.
    InconsistentCounts,
}
impl From<RootLimit> for RootError {
    fn from(limit: RootLimit) -> Self {
        Self::Limit(limit)
    }
}
fn arithmetic<T>(value: Option<T>) -> Result<T, RootError> {
    value.ok_or(RootError::Arithmetic)
}
fn midpoint(
    lower: Rational,
    upper: Rational,
    budget: &mut RootBudget,
) -> Result<Rational, RootError> {
    budget.tick(2)?;
    arithmetic(
        lower
            .checked_add(upper)
            .and_then(|sum| sum.checked_div(Rational::integer(2))),
    )
}
fn compare(
    left: Rational,
    right: Rational,
    budget: &mut RootBudget,
) -> Result<Ordering, RootError> {
    budget.tick(1)?;
    arithmetic(left.checked_cmp(&right))
}
fn squarefree(p: &[Rational], budget: &mut RootBudget) -> Result<Vec<Rational>, RootError> {
    let mut a = budget.copy(p)?;
    let mut b = budget.derivative(p)?;
    while budget.degree(&b)?.is_some() {
        budget.tick(1)?;
        let remainder = budget.division(&a, &b, false)?;
        a = b;
        b = remainder;
    }
    let gcd = budget.monic(&a)?;
    match budget.degree(&gcd)? {
        Some(0) => budget.copy(p),
        Some(_) => budget.division(p, &gcd, true),
        None => Err(RootError::InconsistentCounts),
    }
}
fn chain(p: &[Rational], budget: &mut RootBudget) -> Result<Vec<Vec<Rational>>, RootError> {
    budget.storage::<Vec<Rational>>(p.len().checked_add(1).ok_or(RootLimit::AddressSpace)?, 32)?;
    let mut chain = Vec::with_capacity(p.len().checked_add(1).ok_or(RootLimit::AddressSpace)?);
    chain.push(budget.copy(p)?);
    let derivative = budget.derivative(p)?;
    if budget.degree(&derivative)?.is_none() {
        return Ok(chain);
    }
    chain.push(derivative);
    loop {
        budget.tick(1)?;
        let len = chain.len();
        let mut remainder = budget.division(&chain[len - 2], &chain[len - 1], false)?;
        if budget.degree(&remainder)?.is_none() {
            break;
        }
        if remainder.len() >= chain[len - 1].len() {
            return Err(RootError::InconsistentCounts);
        }
        budget.visits(remainder.len())?;
        for coefficient in &mut remainder {
            *coefficient = arithmetic(coefficient.checked_neg())?;
        }
        chain.push(remainder);
    }
    Ok(chain)
}
/// Reusable checked-machine analysis; preparation and later operations share a budget.
/// Its private fields cannot be supplied as an imported mathematical certificate.
#[derive(Debug)]
pub struct RootAnalysis {
    original: Vec<Rational>,
    squarefree: Vec<Rational>,
    chain: Vec<Vec<Rational>>,
    bound: Option<Rational>,
}
impl RootAnalysis {
    /// Prepare a normalized LSB-first coefficient input without retaining trailing zeros.
    ///
    /// # Errors
    /// Returns resource admission or checked arithmetic refusal.
    pub fn from_coefficients(
        coefficients: &[Rational],
        budget: &mut RootBudget,
    ) -> Result<Self, RootError> {
        budget.tick(1)?;
        let original = budget.input(coefficients)?;
        Self::from_owned(original, budget)
    }
    /// Normalize and admit dense coefficients before preparing the analysis.
    ///
    /// # Errors
    /// Returns symbolic/degree/storage/work or checked arithmetic refusal.
    pub fn from_expr(
        expr: &CasExpr,
        var: &str,
        budget: &mut RootBudget,
    ) -> Result<Self, RootError> {
        let original = budget.expression(expr, var)?;
        Self::from_owned(original, budget)
    }
    fn from_owned(original: Vec<Rational>, budget: &mut RootBudget) -> Result<Self, RootError> {
        budget.storage::<Self>(1, 160)?;
        if original.len() <= 1 {
            return Ok(Self {
                original,
                squarefree: Vec::new(),
                chain: Vec::new(),
                bound: None,
            });
        }
        let squarefree = squarefree(&original, budget)?;
        if squarefree.len() <= 1 || squarefree.len() > original.len() {
            return Err(RootError::InconsistentCounts);
        }
        let chain = chain(&squarefree, budget)?;
        Ok(Self {
            original,
            squarefree,
            chain,
            bound: None,
        })
    }
    /// The normalized source coefficients, borrowed without a new allocation.
    pub fn coefficients(&self) -> &[Rational] {
        &self.original
    }
    fn variations(&self, at: Rational, budget: &mut RootBudget) -> Result<usize, RootError> {
        let mut previous = None;
        let mut count = 0usize;
        for member in &self.chain {
            let value = budget.value(member, at)?;
            budget.tick(1)?;
            if value.is_zero() {
                continue;
            }
            let positive = value.numerator() > 0;
            if previous.is_some_and(|sign| sign != positive) {
                count = count.checked_add(1).ok_or(RootLimit::AddressSpace)?;
            }
            previous = Some(positive);
        }
        Ok(count)
    }
    /// Count distinct roots in `(lower, upper]`; an empty interval has count zero.
    ///
    /// # Errors
    /// The zero polynomial on a nonempty interval, resource refusal or arithmetic decline.
    pub fn count(
        &self,
        lower: Rational,
        upper: Rational,
        budget: &mut RootBudget,
    ) -> Result<usize, RootError> {
        budget.tick(1)?;
        if lower.is_big() || upper.is_big() {
            return Err(RootError::WideInput);
        }
        if compare(lower, upper, budget)? != Ordering::Less {
            return Ok(0);
        }
        if self.original.is_empty() {
            return Err(RootError::InfiniteRoots);
        }
        if self.original.len() == 1 {
            return Ok(0);
        }
        let left = self.variations(lower, budget)?;
        let right = self.variations(upper, budget)?;
        left.checked_sub(right).ok_or(RootError::InconsistentCounts)
    }
    fn cauchy_bound(&mut self, budget: &mut RootBudget) -> Result<Rational, RootError> {
        if let Some(bound) = self.bound {
            return Ok(bound);
        }
        let leading = *self
            .squarefree
            .last()
            .ok_or(RootError::InconsistentCounts)?;
        let mut maximum = Rational::zero();
        for coefficient in &self.squarefree[..self.squarefree.len() - 1] {
            budget.tick(3)?;
            let ratio = arithmetic(coefficient.checked_div(leading))?;
            let absolute = if ratio.numerator() < 0 {
                arithmetic(ratio.checked_neg())?
            } else {
                ratio
            };
            if compare(absolute, maximum, budget)? == Ordering::Greater {
                maximum = absolute;
            }
        }
        budget.tick(1)?;
        let bound = arithmetic(maximum.checked_add(Rational::integer(1)))?;
        self.bound = Some(bound);
        Ok(bound)
    }
    /// Return sorted disjoint half-open intervals, each containing exactly one root.
    /// Multiplicities are collapsed. No partial list is returned on refusal.
    ///
    /// # Errors
    /// Returns an infinite-root, resource, arithmetic or checked-count refusal.
    pub fn isolate(
        &mut self,
        budget: &mut RootBudget,
    ) -> Result<Vec<(Rational, Rational)>, RootError> {
        budget.tick(1)?;
        if self.original.is_empty() {
            return Err(RootError::InfiniteRoots);
        }
        budget.storage::<(Rational, Rational)>(0, 64)?;
        if self.original.len() == 1 {
            return Ok(Vec::new());
        }
        let upper = self.cauchy_bound(budget)?;
        budget.tick(1)?;
        let lower = arithmetic(upper.checked_neg())?;
        let total = self.count(lower, upper, budget)?;
        if total == 0 {
            return Ok(Vec::new());
        }
        budget.interval()?;
        let mut pending = vec![(lower, upper, total)];
        let mut isolated = Vec::new();
        while let Some((lower, upper, count)) = pending.pop() {
            budget.step()?;
            if count == 0 {
                continue;
            }
            if count == 1 {
                budget.interval()?;
                isolated.push((lower, upper));
                continue;
            }
            let middle = midpoint(lower, upper, budget)?;
            let left = self.count(lower, middle, budget)?;
            let right = self.count(middle, upper, budget)?;
            if left.checked_add(right) != Some(count) {
                return Err(RootError::InconsistentCounts);
            }
            if right > 0 {
                budget.interval()?;
                pending.push((middle, upper, right));
            }
            if left > 0 {
                budget.interval()?;
                pending.push((lower, middle, left));
            }
        }
        if isolated.len() != total {
            return Err(RootError::InconsistentCounts);
        }
        for (index, &(lower, upper)) in isolated.iter().enumerate() {
            if self.count(lower, upper, budget)? != 1 {
                return Err(RootError::InconsistentCounts);
            }
            if index > 0 && compare(isolated[index - 1].1, lower, budget)? == Ordering::Greater {
                return Err(RootError::InconsistentCounts);
            }
        }
        Ok(isolated)
    }
    fn refine(
        &self,
        mut lower: Rational,
        mut upper: Rational,
        width: Rational,
        budget: &mut RootBudget,
    ) -> Result<Rational, RootError> {
        if self.count(lower, upper, budget)? != 1 {
            return Err(RootError::InconsistentCounts);
        }
        loop {
            budget.tick(1)?;
            let current_width = arithmetic(upper.checked_sub(lower))?;
            if compare(current_width, width, budget)? != Ordering::Greater {
                // This success path has established width, independent of any iteration exit.
                return midpoint(lower, upper, budget);
            }
            budget.step()?;
            let middle = midpoint(lower, upper, budget)?;
            if budget.value(&self.original, middle)?.is_zero() {
                return Ok(middle);
            }
            match self.count(lower, middle, budget)? {
                1 => upper = middle,
                0 => lower = middle,
                _ => return Err(RootError::InconsistentCounts),
            }
        }
    }
    /// Approximate every distinct real root to within positive `width`.
    /// Success requires an exact root or a checked sufficiently narrow interval.
    ///
    /// # Errors
    /// Returns invalid width, infinite-root, resource, arithmetic or count refusal.
    pub fn approximate(
        &mut self,
        width: Rational,
        budget: &mut RootBudget,
    ) -> Result<Vec<Rational>, RootError> {
        budget.tick(1)?;
        if width.is_big() {
            return Err(RootError::WideInput);
        }
        if width.numerator() <= 0 {
            return Err(RootError::NonPositiveWidth);
        }
        let intervals = self.isolate(budget)?;
        budget.coefficients(intervals.len())?;
        let mut roots = Vec::with_capacity(intervals.len());
        for (lower, upper) in intervals {
            roots.push(self.refine(lower, upper, width, budget)?);
        }
        Ok(roots)
    }
}
#[cfg(test)]
#[path = "sturm_admitted_tests.rs"]
mod tests;
