//! Portable nominal payload cloned by native Laplace construction, before
//! canonicalization. Counts source-entry trees, not allocator or total heap use.
use super::super::Failure;
use axeyum_cas::{CasExpr, Matrix};

pub(super) const NODE_BYTES: u64 = 64;
#[derive(Clone, Copy)]
pub(crate) enum Work {
    Determinant,
    Cofactor { row: usize, col: usize },
    Adjugate,
}
pub(super) fn exhausted() -> Failure {
    Failure::Resource("cas_matrix_entry_clone_budget")
}
fn add(a: u64, b: u64) -> Result<u64, Failure> {
    a.checked_add(b).ok_or_else(exhausted)
}
fn mul(a: u64, b: u64) -> Result<u64, Failure> {
    a.checked_mul(b).ok_or_else(exhausted)
}
fn count(n: usize) -> Result<u64, Failure> {
    u64::try_from(n).map_err(|_| exhausted())
}
fn payload(expr: &CasExpr) -> Result<u64, Failure> {
    let children = match expr {
        CasExpr::Const(_) => 0,
        CasExpr::Var(name) => count(name.len())?,
        CasExpr::Neg(a) | CasExpr::Pow(a, _) | CasExpr::Unary(_, a) => payload(a)?,
        CasExpr::Div(a, b) => add(payload(a)?, payload(b)?)?,
        CasExpr::Add(args) | CasExpr::Mul(args) => {
            args.iter().try_fold(0, |sum, a| add(sum, payload(a)?))?
        }
    };
    add(NODE_BYTES, children)
}
// Row weights inside cofactor_det: C(1,0)=1, C(n,0)=1 and
// C(n,r)=(n-1)*(1+C(n-1,r-1)). Columns are symmetric.
fn weights(n: usize) -> Result<Vec<u64>, Failure> {
    if n == 0 {
        return Ok(Vec::new());
    }
    let mut result = vec![1];
    for size in 2..=n {
        let mut next = Vec::with_capacity(size);
        next.push(1);
        for &previous in &result {
            next.push(mul(count(size - 1)?, add(1, previous)?)?);
        }
        result = next;
    }
    Ok(result)
}
pub(super) fn estimate(matrix: &Matrix, work: Work) -> Result<u64, Failure> {
    let n = matrix.rows();
    if n != matrix.cols() || n == 0 {
        return Ok(0);
    }
    if let Work::Cofactor { row, col } = work
        && (row >= n || col >= n)
    {
        return Ok(0);
    }
    let coefficients = weights(match work {
        Work::Determinant => n,
        Work::Cofactor { .. } | Work::Adjugate => n - 1,
    })?;
    let mut total = 0;
    for row in 0..n {
        let base = match work {
            Work::Determinant => add(1, coefficients[row])?, // to_grid + recursion
            Work::Cofactor { .. } => 1, // every cofactor first clones the full grid
            Work::Adjugate => {
                let above = if row > 0 {
                    mul(count(row)?, add(1, coefficients[row - 1])?)?
                } else {
                    0
                };
                let below = if row < n - 1 {
                    mul(count(n - 1 - row)?, add(1, coefficients[row])?)?
                } else {
                    0
                };
                add(
                    mul(count(n)?, count(n)?)?,
                    mul(count(n - 1)?, add(above, below)?)?,
                )?
            }
        };
        for col in 0..n {
            let coefficient = if let Work::Cofactor {
                row: removed_row,
                col: removed_col,
            } = work
            {
                if row != removed_row && col != removed_col {
                    let relative = row - usize::from(row > removed_row);
                    add(2, coefficients[relative])? // full grid + minor + recursion
                } else {
                    base
                }
            } else {
                base
            };
            let entry = matrix.get(row, col).expect("matrix indices in bounds");
            total = add(total, mul(coefficient, payload(entry)?)?)?;
        }
    }
    Ok(total)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn minor(grid: &[Vec<u64>], row: usize, col: usize) -> Vec<Vec<u64>> {
        grid.iter()
            .enumerate()
            .filter(|(r, _)| *r != row)
            .map(|(_, v)| {
                v.iter()
                    .enumerate()
                    .filter(|(c, _)| *c != col)
                    .map(|(_, x)| *x)
                    .collect()
            })
            .collect()
    }
    fn sum(grid: &[Vec<u64>]) -> u64 {
        grid.iter().flatten().sum()
    }
    // Independently trace the native clone actions, rather than row coefficients.
    fn recurse(grid: &[Vec<u64>]) -> u64 {
        match grid.len() {
            0 => 0,
            1 => grid[0][0],
            n => (0..n)
                .map(|col| {
                    let sub = minor(grid, 0, col);
                    sum(&sub) + recurse(&sub) + grid[0][col]
                })
                .sum(),
        }
    }
    fn cofactor(grid: &[Vec<u64>], row: usize, col: usize) -> u64 {
        let sub = minor(grid, row, col);
        sum(grid) + sum(&sub) + recurse(&sub)
    }
    #[test]
    fn closed_form_matches_small_native_clone_action_traces() {
        for n in 0..=6 {
            let data: Vec<_> = (0..n * n)
                .map(|i| CasExpr::var(&"x".repeat(i + 1)))
                .collect();
            let grid: Vec<Vec<_>> = (0..n)
                .map(|r| {
                    (0..n)
                        .map(|c| NODE_BYTES + (r * n + c + 1) as u64)
                        .collect()
                })
                .collect();
            let matrix = Matrix::new(n, n, data).unwrap();
            assert_eq!(
                estimate(&matrix, Work::Determinant).unwrap(),
                sum(&grid) + recurse(&grid)
            );
            let mut adj = 0;
            for r in 0..n {
                for c in 0..n {
                    let traced = cofactor(&grid, r, c);
                    assert_eq!(
                        estimate(&matrix, Work::Cofactor { row: r, col: c }).unwrap(),
                        traced
                    );
                    adj += traced;
                }
            }
            assert_eq!(estimate(&matrix, Work::Adjugate).unwrap(), adj);
        }
    }
    #[test]
    fn payload_counts_nested_nodes_and_utf8_without_platform_sizes() {
        let expr = CasExpr::Add(vec![
            CasExpr::var("λ"),
            CasExpr::Pow(Box::new(CasExpr::var("xy")), 7),
            CasExpr::Unary(
                axeyum_cas::UnaryFunc::Sin,
                Box::new(CasExpr::Neg(Box::new(CasExpr::Div(
                    Box::new(CasExpr::int(1)),
                    Box::new(CasExpr::int(2)),
                )))),
            ),
            CasExpr::Mul(vec![CasExpr::int(3), CasExpr::int(4)]),
        ]);
        assert_eq!(payload(&expr).unwrap(), 12 * 64 + 4);
        assert!(std::mem::size_of::<CasExpr>() <= NODE_BYTES as usize);
        assert!(weights(100).is_err()); // checked overflow, never a saturated admission
    }
}
