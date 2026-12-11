//! Exact evaluation/interpolation determinant with admission before numeric work.
use super::{Arithmetic, Budget, Error};
use axeyum_arith::big::{BigInt, BigRational, Zero};

type Polynomial = Vec<BigRational>;

/// Compute a polynomial-entry determinant under a cumulative request allowance.
/// Rows must form a square matrix; each entry is an ascending coefficient vector.
/// This uses the same exact body as the legacy native determinant. The independent
/// Leibniz reference remains a separate algorithm in the parent module.
///
/// # Errors
/// Returns dimension, arithmetic or resource refusal without a partial result.
pub fn determinant(matrix: &[Vec<Polynomial>], budget: &mut Budget) -> Result<Polynomial, Error> {
    Arithmetic::admitted(budget).determinant(matrix)
}

impl Arithmetic<'_> {
    pub(super) fn index(&mut self, value: usize) -> Result<BigRational, Error> {
        self.value(u64::from(usize::BITS - value.leading_zeros()), 1, false)?;
        Ok(BigRational::from(BigInt::from(value)))
    }
    fn single(&mut self, value: usize) -> Result<Polynomial, Error> {
        self.dimensions::<BigRational>(1, true)?;
        Ok(vec![self.index(value)?])
    }
    pub(super) fn matrix_dimension(&mut self, n: usize) -> Result<(), Error> {
        if self
            .budget
            .as_ref()
            .is_some_and(|b| n > b.limits.matrix_dimension)
        {
            return Err(Error::Dimension);
        }
        Ok(())
    }
    /// Native and admitted determinant callers share this implementation.
    pub(in crate::poly_big) fn determinant(
        &mut self,
        matrix: &[Vec<Polynomial>],
    ) -> Result<Polynomial, Error> {
        let n = matrix.len();
        self.matrix_dimension(n)?;
        self.visits(n)?;
        if matrix.iter().any(|row| row.len() != n) {
            return Err(Error::Arithmetic);
        }
        if n == 0 {
            return self.single(1);
        }
        let mut bound = 0usize;
        for row in matrix {
            self.visits(row.len())?;
            let mut row_max = None;
            for entry in row {
                if let Some(degree) = self.degree(entry)? {
                    row_max = Some(row_max.map_or(degree, |previous: usize| previous.max(degree)));
                }
            }
            let Some(degree) = row_max else {
                return self.single(0);
            };
            bound = bound.checked_add(degree).ok_or(Error::AddressSpace)?;
        }
        let points = bound.checked_add(1).ok_or(Error::AddressSpace)?;
        self.dimensions::<BigRational>(points, true)?;
        self.dimensions::<BigRational>(points, true)?;
        let mut xs = Vec::with_capacity(points);
        let mut ys = Vec::with_capacity(points);
        for k in 0..points {
            let x = self.index(k)?;
            let scalar = self.evaluate_matrix(matrix, &x)?;
            let determinant = self.bareiss(&scalar)?;
            xs.push(x);
            ys.push(determinant);
        }
        Ok(super::super::big_trim(self.interpolate(&xs, &ys)?))
    }
    fn evaluate_matrix(
        &mut self,
        matrix: &[Vec<Polynomial>],
        x: &BigRational,
    ) -> Result<Vec<Vec<BigRational>>, Error> {
        self.dimensions::<Vec<BigRational>>(matrix.len(), false)?;
        let mut scalar = Vec::with_capacity(matrix.len());
        for row in matrix {
            self.dimensions::<BigRational>(row.len(), true)?;
            let mut values = Vec::with_capacity(row.len());
            for entry in row {
                values.push(self.eval(entry, x)?);
            }
            scalar.push(values);
        }
        Ok(scalar)
    }
    fn bareiss(&mut self, matrix: &[Vec<BigRational>]) -> Result<BigRational, Error> {
        let n = matrix.len();
        if n == 0 {
            return self.index(1);
        }
        self.dimensions::<Vec<BigRational>>(n, false)?;
        let mut a = Vec::with_capacity(n);
        for row in matrix {
            a.push(self.copy(row)?);
        }
        let mut negative = false;
        let mut previous = self.index(1)?;
        for k in 0..n {
            self.visits(1)?;
            if a[k][k].is_zero() {
                let mut swap_row = None;
                for (i, row) in a.iter().enumerate().skip(k + 1) {
                    self.visits(1)?;
                    if !row[k].is_zero() {
                        swap_row = Some(i);
                        break;
                    }
                }
                let Some(i) = swap_row else {
                    return self.index(0);
                };
                a.swap(k, i);
                negative = !negative;
            }
            let pivot = self.clone_value(&a[k][k])?;
            for i in (k + 1)..n {
                for j in (k + 1)..n {
                    let left = self.binary(&a[i][j], &pivot, 2)?;
                    let right = self.binary(&a[i][k], &a[k][j], 2)?;
                    let numerator = self.binary(&left, &right, 1)?;
                    a[i][j] = self.binary(&numerator, &previous, 3)?;
                }
                a[i][k] = self.index(0)?;
            }
            previous = pivot;
        }
        let result = self.clone_value(&a[n - 1][n - 1])?;
        Ok(if negative { -result } else { result })
    }
    fn interpolate(&mut self, xs: &[BigRational], ys: &[BigRational]) -> Result<Polynomial, Error> {
        let n = xs.len();
        if n != ys.len() {
            return Err(Error::Arithmetic);
        }
        if n == 0 {
            return self.single(0);
        }
        let mut coefficients = self.copy(ys)?;
        for level in 1..n {
            for i in (level..n).rev() {
                let numerator = self.binary(&coefficients[i], &coefficients[i - 1], 1)?;
                let denominator = self.binary(&xs[i], &xs[i - level], 1)?;
                coefficients[i] = self.binary(&numerator, &denominator, 3)?;
            }
        }
        self.dimensions::<BigRational>(1, true)?;
        let mut result = vec![self.clone_value(&coefficients[n - 1])?];
        for k in (0..n - 1).rev() {
            let length = result.len().checked_add(1).ok_or(Error::AddressSpace)?;
            self.dimensions::<BigRational>(length, true)?;
            let mut next = vec![self.index(0)?; length];
            for (i, c) in result.iter().enumerate() {
                next[i + 1] = self.binary(&next[i + 1], c, 0)?;
            }
            for (i, c) in result.iter().enumerate() {
                let product = self.binary(c, &xs[k], 2)?;
                next[i] = self.binary(&next[i], &product, 1)?;
            }
            next[0] = self.binary(&next[0], &coefficients[k], 0)?;
            result = next;
        }
        Ok(result)
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Limits, Usage};
    use super::*;
    fn integer(value: i64) -> BigRational {
        BigRational::from(BigInt::from(value))
    }
    fn matrix() -> Vec<Vec<Polynomial>> {
        vec![
            vec![vec![integer(0), integer(1)], vec![integer(1)]],
            vec![vec![integer(1)], vec![integer(0), integer(1)]],
        ]
    }
    #[test]
    fn known_polynomial_fractional_and_singular_determinants() {
        let mut budget = Budget::new(Limits::default());
        assert_eq!(
            determinant(&matrix(), &mut budget),
            Ok(vec![integer(-1), integer(0), integer(1)])
        );
        assert_eq!(determinant(&[], &mut budget), Ok(vec![integer(1)]));
        let half = BigRational::new(BigInt::from(1), BigInt::from(2));
        let third = BigRational::new(BigInt::from(1), BigInt::from(3));
        let fractional = vec![
            vec![vec![half], vec![integer(0)]],
            vec![vec![integer(0)], vec![third]],
        ];
        let sixth = BigRational::new(BigInt::from(1), BigInt::from(6));
        assert_eq!(determinant(&fractional, &mut budget), Ok(vec![sixth]));
        let singular = vec![
            vec![vec![integer(1)], vec![integer(1)]],
            vec![vec![integer(1)], vec![integer(1)]],
        ];
        assert_eq!(determinant(&singular, &mut budget), Ok(Vec::new()));
        let zero_row = vec![
            vec![vec![integer(0)], vec![integer(0)]],
            vec![vec![integer(1)], vec![integer(1)]],
        ];
        assert_eq!(determinant(&zero_row, &mut budget), Ok(vec![integer(0)]));
    }
    #[test]
    fn promoted_determinant_coefficients_are_exact() {
        let mut budget = Budget::new(Limits {
            work: 10_000_000_000,
            ..Limits::default()
        });
        let wide = BigInt::from(1u32) << 160usize;
        let coefficient = BigRational::from(wide.clone());
        let values = vec![
            vec![vec![coefficient.clone()], vec![integer(0)]],
            vec![vec![integer(0)], vec![coefficient]],
        ];
        assert_eq!(
            determinant(&values, &mut budget),
            Ok(vec![BigRational::from(&wide * &wide)])
        );
    }
    #[test]
    fn admission_precedes_matrix_workspace_and_products() {
        let mut dimension = Budget::new(Limits {
            matrix_dimension: 1,
            ..Limits::default()
        });
        assert_eq!(
            determinant(&matrix(), &mut dimension),
            Err(Error::Dimension)
        );
        assert_eq!(dimension.usage(), Usage::default());
        let mut storage = Budget::new(Limits {
            bytes: 0,
            ..Limits::default()
        });
        assert_eq!(determinant(&matrix(), &mut storage), Err(Error::Storage));
        assert_eq!(storage.usage().bytes, 0);
        let mut work = Budget::new(Limits {
            work: 0,
            ..Limits::default()
        });
        assert_eq!(determinant(&matrix(), &mut work), Err(Error::Work));
        assert_eq!(work.usage(), Usage::default());
        let wide = BigRational::from(BigInt::from(1u32) << 160usize);
        let values = vec![
            vec![vec![wide.clone()], vec![integer(0)]],
            vec![vec![integer(0)], vec![wide]],
        ];
        let mut precision = Budget::new(Limits {
            component_bits: 200,
            work: 10_000_000_000,
            ..Limits::default()
        });
        assert_eq!(determinant(&values, &mut precision), Err(Error::Precision));
    }
}
