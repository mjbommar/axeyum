//! Explicitly budgeted orchestration of the existing polynomial arithmetic.
use crate::{CasExpr, MultiPoly};
use axeyum_ir::Rational;

/// Admission for polynomial normalization; it is not a total heap/time cap.
#[derive(Clone, Copy, Debug)]
pub struct PolynomialLimits {
    /// Maximum visited polynomial AST nodes.
    pub max_nodes: u32,
    /// Maximum AST depth, with the root at depth zero.
    pub max_depth: u32,
    /// Maximum terms in each completed intermediate polynomial.
    pub max_terms: u32,
    /// Cumulative constructor/key visits and multiplication term pairs.
    pub max_term_work: u64,
    /// Nominal monomial/name payload cloned or constructed by arithmetic.
    pub max_clone_bytes: u64,
}
impl Default for PolynomialLimits {
    fn default() -> Self {
        Self {
            max_nodes: 100_000,
            max_depth: 128,
            max_terms: 65_536,
            max_term_work: 1_048_576,
            max_clone_bytes: 67_108_864,
        }
    }
}
/// The admission which declined a polynomial normalization.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PolynomialLimit {
    /// AST node visits.
    Nodes,
    /// AST recursion depth.
    Depth,
    /// Terms in a completed polynomial.
    Terms,
    /// Constructor/key visits or term pairs.
    TermWork,
    /// Nominal monomial/name payload volume.
    CloneBytes,
}
/// A native polynomial result or an explicit decline, without a proof claim.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PolynomialNormalization {
    /// The same canonical polynomial as the unrestricted normalizer.
    Normalized(MultiPoly),
    /// Native coefficient/exponent overflow or a non-polynomial expression.
    Declined,
    /// Configured admission was exhausted.
    Limited(PolynomialLimit),
}
/// Normalize using the existing native polynomial operations under explicit
/// admission. Other callers of [`crate::normalize`] remain unrestricted.
/// Work and nominal payload are admitted before native arithmetic; term counts
/// are checked on completed polynomials, not as a peak-allocation guarantee.
#[must_use]
pub fn normalize_with_limits(expr: &CasExpr, limits: PolynomialLimits) -> PolynomialNormalization {
    let mut budget = Budget::new(limits);
    match budget.normalize(expr, 0) {
        Ok(Some(poly)) => PolynomialNormalization::Normalized(poly),
        Ok(None) => PolynomialNormalization::Declined,
        Err(limit) => PolynomialNormalization::Limited(limit),
    }
}
pub(crate) struct Budget {
    limits: PolynomialLimits,
    nodes: u32,
    work: u64,
    bytes: u64,
    machine_only: bool,
    rejected_wide: bool,
}
type Limited<T> = Result<T, PolynomialLimit>;
fn count(n: usize) -> Limited<u64> {
    u64::try_from(n).map_err(|_| PolynomialLimit::TermWork)
}
fn sum(a: u64, b: u64, limit: PolynomialLimit) -> Limited<u64> {
    a.checked_add(b).ok_or(limit)
}
fn product(a: u64, b: u64, limit: PolynomialLimit) -> Limited<u64> {
    a.checked_mul(b).ok_or(limit)
}
// Portable nominal payload: 64 per monomial and 64 + UTF8 bytes per power key.
fn payload(poly: &MultiPoly) -> Limited<u64> {
    poly.terms.keys().try_fold(0, |total, mono| {
        let bytes = mono.powers.keys().try_fold(64, |bytes, name| {
            sum(
                bytes,
                sum(64, count(name.len())?, PolynomialLimit::CloneBytes)?,
                PolynomialLimit::CloneBytes,
            )
        })?;
        sum(total, bytes, PolynomialLimit::CloneBytes)
    })
}
impl Budget {
    pub(crate) fn new(limits: PolynomialLimits) -> Self {
        Self {
            limits,
            nodes: limits.max_nodes,
            work: limits.max_term_work,
            bytes: limits.max_clone_bytes,
            machine_only: false,
            rejected_wide: false,
        }
    }
    pub(crate) fn usage(&self) -> (u32, u64, u64) {
        (
            self.limits.max_nodes - self.nodes,
            self.limits.max_term_work - self.work,
            self.limits.max_clone_bytes - self.bytes,
        )
    }
    pub(crate) fn charge_storage(&mut self, bytes: u64) -> Limited<()> {
        self.charge(0, bytes)
    }
    pub(crate) fn normalize_machine_capped(
        &mut self,
        expr: &CasExpr,
        work_cap: u64,
    ) -> (PolynomialNormalization, u64, bool, bool) {
        self.machine_only = true;
        self.rejected_wide = false;
        let original = self.work;
        self.work = original.min(work_cap);
        let available = self.work;
        let result = self.normalize(expr, 0);
        let spent = available - self.work;
        self.work = original - spent;
        let result = match result {
            Ok(Some(poly)) => PolynomialNormalization::Normalized(poly),
            Ok(None) => PolynomialNormalization::Declined,
            Err(limit) => PolynomialNormalization::Limited(limit),
        };
        (result, spent, work_cap < original, self.rejected_wide)
    }
    fn charge(&mut self, work: u64, bytes: u64) -> Limited<()> {
        self.work = self
            .work
            .checked_sub(work)
            .ok_or(PolynomialLimit::TermWork)?;
        self.bytes = self
            .bytes
            .checked_sub(bytes)
            .ok_or(PolynomialLimit::CloneBytes)?;
        Ok(())
    }
    fn terms(&self, poly: MultiPoly) -> Limited<MultiPoly> {
        if count(poly.terms.len())? > u64::from(self.limits.max_terms) {
            return Err(PolynomialLimit::Terms);
        }
        Ok(poly)
    }
    fn constant(&mut self, value: Rational) -> Limited<MultiPoly> {
        let terms = u64::from(!value.is_zero());
        if terms > u64::from(self.limits.max_terms) {
            return Err(PolynomialLimit::Terms);
        }
        self.charge(terms, terms * 64)?;
        Ok(MultiPoly::constant(value))
    }
    fn variable(&mut self, name: &str) -> Limited<MultiPoly> {
        if self.limits.max_terms == 0 {
            return Err(PolynomialLimit::Terms);
        }
        self.charge(
            1,
            sum(128, count(name.len())?, PolynomialLimit::CloneBytes)?,
        )?;
        Ok(MultiPoly::single_var(name))
    }
    fn binary(
        &mut self,
        a: &MultiPoly,
        b: &MultiPoly,
        multiply: bool,
    ) -> Limited<Option<MultiPoly>> {
        let (left, right) = (count(a.terms.len())?, count(b.terms.len())?);
        let (work, bytes) = if multiply {
            (
                product(left, right, PolynomialLimit::TermWork)?,
                sum(
                    product(payload(a)?, right, PolynomialLimit::CloneBytes)?,
                    product(payload(b)?, left, PolynomialLimit::CloneBytes)?,
                    PolynomialLimit::CloneBytes,
                )?,
            )
        } else {
            (
                sum(left, right, PolynomialLimit::TermWork)?,
                sum(payload(a)?, payload(b)?, PolynomialLimit::CloneBytes)?,
            )
        };
        self.charge(work, bytes)?;
        let result = if multiply { a.mul(b) } else { a.add(b) };
        result.map(|poly| self.terms(poly)).transpose()
    }
    fn power(&mut self, mut base: MultiPoly, mut exp: u32) -> Limited<Option<MultiPoly>> {
        let mut acc = self.constant(Rational::integer(1))?;
        if exp == 0 {
            return Ok(Some(acc));
        }
        loop {
            if exp & 1 == 1 {
                let Some(next) = self.binary(&acc, &base, true)? else {
                    return Ok(None);
                };
                acc = next;
            }
            exp >>= 1;
            if exp == 0 {
                return Ok(Some(acc));
            }
            let Some(square) = self.binary(&base, &base, true)? else {
                return Ok(None);
            };
            base = square;
        }
    }
    fn normalize(&mut self, expr: &CasExpr, depth: u32) -> Limited<Option<MultiPoly>> {
        // The native normalizer declines these heads without visiting children.
        if matches!(expr, CasExpr::Div(..) | CasExpr::Unary(..)) {
            return Ok(None);
        }
        if depth > self.limits.max_depth {
            return Err(PolynomialLimit::Depth);
        }
        self.nodes = self.nodes.checked_sub(1).ok_or(PolynomialLimit::Nodes)?;
        let child = depth.checked_add(1).ok_or(PolynomialLimit::Depth)?;
        Ok(Some(match expr {
            CasExpr::Const(r) => {
                if self.machine_only && r.is_big() {
                    self.rejected_wide = true;
                    return Ok(None);
                }
                self.constant(*r)?
            }
            CasExpr::Var(v) => self.variable(v)?,
            CasExpr::Add(args) | CasExpr::Mul(args) => {
                let multiply = matches!(expr, CasExpr::Mul(_));
                let mut acc = self.constant(Rational::integer(i128::from(multiply)))?;
                for arg in args {
                    let Some(value) = self.normalize(arg, child)? else {
                        return Ok(None);
                    };
                    let Some(next) = self.binary(&acc, &value, multiply)? else {
                        return Ok(None);
                    };
                    acc = next;
                }
                acc
            }
            CasExpr::Neg(arg) => {
                let Some(value) = self.normalize(arg, child)? else {
                    return Ok(None);
                };
                self.charge(count(value.terms.len())?, payload(&value)?)?;
                let Some(negated) = value.neg() else {
                    return Ok(None);
                };
                self.terms(negated)?
            }
            CasExpr::Pow(arg, exp) => {
                let Some(value) = self.normalize(arg, child)? else {
                    return Ok(None);
                };
                let Some(power) = self.power(value, *exp)? else {
                    return Ok(None);
                };
                power
            }
            CasExpr::Div(..) | CasExpr::Unary(..) => unreachable!(),
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn binomial() -> CasExpr {
        CasExpr::var("x") + CasExpr::var("y")
    }
    fn limited(expr: &CasExpr, limit: PolynomialLimit, limits: PolynomialLimits) {
        assert_eq!(
            normalize_with_limits(expr, limits),
            PolynomialNormalization::Limited(limit)
        );
    }
    fn normalized(expr: &CasExpr, limits: PolynomialLimits) -> MultiPoly {
        let PolynomialNormalization::Normalized(poly) = normalize_with_limits(expr, limits) else {
            panic!("expected admitted polynomial")
        };
        poly
    }
    #[test]
    fn term_work_declines_safe_expansion_and_can_be_raised() {
        let expr = CasExpr::Mul(
            (0..6)
                .map(|i| CasExpr::var(&format!("x{i}")) + CasExpr::int(1))
                .collect(),
        );
        limited(
            &expr,
            PolynomialLimit::TermWork,
            PolynomialLimits {
                max_term_work: 32,
                ..PolynomialLimits::default()
            },
        );
        assert_eq!(
            normalized(&expr, PolynomialLimits::default()),
            crate::normalize(&expr).unwrap()
        );
        assert_eq!(
            normalized(&expr, PolynomialLimits::default()).terms.len(),
            64
        );
    }
    #[test]
    fn completed_terms_preserve_binomial_and_cancellation_capability() {
        let expr = binomial().pow(100);
        assert_eq!(
            normalized(
                &expr,
                PolynomialLimits {
                    max_terms: 101,
                    ..PolynomialLimits::default()
                }
            )
            .terms
            .len(),
            101
        );
        limited(
            &expr,
            PolynomialLimit::Terms,
            PolynomialLimits {
                max_terms: 100,
                ..PolynomialLimits::default()
            },
        );
        limited(
            &CasExpr::var("x"),
            PolynomialLimit::Terms,
            PolynomialLimits {
                max_terms: 0,
                ..PolynomialLimits::default()
            },
        );
        let cancel = CasExpr::var("x") - CasExpr::var("x");
        assert!(
            normalized(
                &cancel,
                PolynomialLimits {
                    max_terms: 1,
                    ..PolynomialLimits::default()
                }
            )
            .is_zero()
        );
    }
    #[test]
    fn clone_bytes_admit_before_variable_allocation() {
        let name = "λ".repeat(100);
        let expr = CasExpr::var(&name);
        let exact = 128 + u64::try_from(name.len()).unwrap();
        limited(
            &expr,
            PolynomialLimit::CloneBytes,
            PolynomialLimits {
                max_clone_bytes: exact - 1,
                ..PolynomialLimits::default()
            },
        );
        assert_eq!(
            normalized(
                &expr,
                PolynomialLimits {
                    max_clone_bytes: exact,
                    ..PolynomialLimits::default()
                }
            ),
            crate::normalize(&expr).unwrap()
        );
    }
    #[test]
    fn input_nodes_and_depth_have_positive_controls() {
        let expr = binomial().pow(2);
        limited(
            &expr,
            PolynomialLimit::Nodes,
            PolynomialLimits {
                max_nodes: 3,
                ..PolynomialLimits::default()
            },
        );
        assert_eq!(
            normalized(
                &expr,
                PolynomialLimits {
                    max_nodes: 4,
                    ..PolynomialLimits::default()
                }
            ),
            crate::normalize(&expr).unwrap()
        );
        limited(
            &expr,
            PolynomialLimit::Depth,
            PolynomialLimits {
                max_depth: 1,
                ..PolynomialLimits::default()
            },
        );
        assert_eq!(
            normalized(
                &expr,
                PolynomialLimits {
                    max_depth: 2,
                    ..PolynomialLimits::default()
                }
            ),
            crate::normalize(&expr).unwrap()
        );
    }
    #[test]
    fn native_values_overflow_and_fragment_declines_are_preserved() {
        let mut examples = vec![
            CasExpr::zero(),
            CasExpr::int(7),
            CasExpr::var("x"),
            CasExpr::Add(vec![]),
            CasExpr::Mul(vec![]),
            -CasExpr::var("x"),
            CasExpr::var("x") * CasExpr::var("y"),
            CasExpr::int(1) / CasExpr::int(0),
            CasExpr::var("x").sin(),
        ];
        examples.extend([0, 1, 2, 5, 10, 100, 131, u32::MAX].map(|n| {
            if n == u32::MAX {
                CasExpr::var("x").pow(n)
            } else {
                binomial().pow(n)
            }
        }));
        for expr in examples {
            let expected = crate::normalize(&expr);
            let actual = normalize_with_limits(&expr, PolynomialLimits::default());
            assert_eq!(
                actual,
                expected.map_or(
                    PolynomialNormalization::Declined,
                    PolynomialNormalization::Normalized
                )
            );
        }
        let none = PolynomialLimits {
            max_nodes: 0,
            max_depth: 0,
            max_terms: 0,
            max_term_work: 0,
            max_clone_bytes: 0,
        };
        assert!(
            normalized(
                &CasExpr::zero(),
                PolynomialLimits {
                    max_nodes: 1,
                    ..none
                }
            )
            .is_zero()
        );
        limited(
            &CasExpr::int(1),
            PolynomialLimit::Terms,
            PolynomialLimits {
                max_nodes: 1,
                ..none
            },
        );
        assert_eq!(
            normalize_with_limits(&(CasExpr::int(1) / CasExpr::int(0)), none),
            PolynomialNormalization::Declined
        );
    }
}
