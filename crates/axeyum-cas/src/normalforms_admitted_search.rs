//! Budgeted integer search; the independent engine checker admits its output.
use super::{
    Error, HermiteCertificate, IntegerMatrix, Limit, Matrix, NormalformBudget, Result,
    SmithCertificate, copy, count, identity, product_work, scratch, work,
};
use crate::normalforms::{
    add_row_multiple, combine_columns, combine_rows, negate_row, swap_columns,
};
type Transform = (i128, i128, i128, i128);

fn transform(pivot: i128, other: i128, budget: &mut NormalformBudget) -> Result<Transform> {
    scratch(budget, 20)?;
    work(budget, 5)?;
    if other.checked_rem(pivot) == Some(0) {
        let quotient = other.checked_div(pivot).ok_or(Error::Arithmetic)?;
        return Ok((1, 0, quotient.checked_neg().ok_or(Error::Arithmetic)?, 1));
    }
    let (mut old_r, mut r) = (pivot, other);
    let (mut old_x, mut x) = (1i128, 0i128);
    let (mut old_y, mut y) = (0i128, 1i128);
    while r != 0 {
        budget.admit_iteration(10)?;
        let quotient = old_r.checked_div(r).ok_or(Error::Arithmetic)?;
        let next_r = old_r.checked_rem(r).ok_or(Error::Arithmetic)?;
        let next_x = old_x
            .checked_sub(quotient.checked_mul(x).ok_or(Error::Arithmetic)?)
            .ok_or(Error::Arithmetic)?;
        let next_y = old_y
            .checked_sub(quotient.checked_mul(y).ok_or(Error::Arithmetic)?)
            .ok_or(Error::Arithmetic)?;
        (old_r, r) = (r, next_r);
        (old_x, x) = (x, next_x);
        (old_y, y) = (y, next_y);
    }
    if old_r < 0 {
        old_r = old_r.checked_neg().ok_or(Error::Arithmetic)?;
        old_x = old_x.checked_neg().ok_or(Error::Arithmetic)?;
        old_y = old_y.checked_neg().ok_or(Error::Arithmetic)?;
    }
    let other_ratio = other.checked_div(old_r).ok_or(Error::Arithmetic)?;
    let pivot_ratio = pivot.checked_div(old_r).ok_or(Error::Arithmetic)?;
    Ok((
        old_x,
        old_y,
        other_ratio.checked_neg().ok_or(Error::Arithmetic)?,
        pivot_ratio,
    ))
}
fn rows(
    primary: &mut IntegerMatrix,
    auxiliary: &mut IntegerMatrix,
    first: usize,
    second: usize,
    col: usize,
    budget: &mut NormalformBudget,
) -> Result<()> {
    let coefficients = transform(primary.data[first][col], primary.data[second][col], budget)?;
    work(
        budget,
        count(primary.cols)?
            .checked_add(count(auxiliary.cols)?)
            .and_then(|n| n.checked_mul(6))
            .ok_or(Limit::Work)?,
    )?;
    scratch(budget, 16)?;
    combine_rows(&mut primary.data, first, second, coefficients).ok_or(Error::Arithmetic)?;
    combine_rows(&mut auxiliary.data, first, second, coefficients).ok_or(Error::Arithmetic)
}
fn columns(
    primary: &mut IntegerMatrix,
    auxiliary: &mut IntegerMatrix,
    first: usize,
    second: usize,
    row: usize,
    budget: &mut NormalformBudget,
) -> Result<()> {
    let coefficients = transform(primary.data[row][first], primary.data[row][second], budget)?;
    work(
        budget,
        count(primary.rows)?
            .checked_add(count(auxiliary.rows)?)
            .and_then(|n| n.checked_mul(6))
            .ok_or(Limit::Work)?,
    )?;
    scratch(budget, 16)?;
    combine_columns(&mut primary.data, first, second, coefficients).ok_or(Error::Arithmetic)?;
    combine_columns(&mut auxiliary.data, first, second, coefficients).ok_or(Error::Arithmetic)
}
fn negate(
    primary: &mut IntegerMatrix,
    auxiliary: &mut IntegerMatrix,
    row: usize,
    budget: &mut NormalformBudget,
) -> Result<()> {
    work(
        budget,
        count(primary.cols)?
            .checked_add(count(auxiliary.cols)?)
            .ok_or(Limit::Work)?,
    )?;
    negate_row(&mut primary.data, row).ok_or(Error::Arithmetic)?;
    negate_row(&mut auxiliary.data, row).ok_or(Error::Arithmetic)
}
fn add_row(
    primary: &mut IntegerMatrix,
    auxiliary: &mut IntegerMatrix,
    target: usize,
    source: usize,
    factor: i128,
    budget: &mut NormalformBudget,
) -> Result<()> {
    work(
        budget,
        count(primary.cols)?
            .checked_add(count(auxiliary.cols)?)
            .and_then(|n| n.checked_mul(2))
            .ok_or(Limit::Work)?,
    )?;
    scratch(budget, 4)?;
    add_row_multiple(&mut primary.data, target, source, factor).ok_or(Error::Arithmetic)?;
    add_row_multiple(&mut auxiliary.data, target, source, factor).ok_or(Error::Arithmetic)
}
fn find_pivot(
    matrix: &IntegerMatrix,
    start: usize,
    budget: &mut NormalformBudget,
) -> Result<Option<(usize, usize)>> {
    product_work(budget, matrix.rows - start, matrix.cols - start, 1)?;
    let mut best: Option<(usize, usize, u128)> = None;
    for row in start..matrix.rows {
        for col in start..matrix.cols {
            let value = matrix.data[row][col];
            if value != 0 {
                let magnitude = value.unsigned_abs();
                if best.is_none_or(|(_, _, old)| magnitude < old) {
                    best = Some((row, col, magnitude));
                    if magnitude == 1 {
                        return Ok(Some((row, col)));
                    }
                }
            }
        }
    }
    Ok(best.map(|(row, col, _)| (row, col)))
}
pub(super) fn smith(source: &Matrix, budget: &mut NormalformBudget) -> Result<SmithCertificate> {
    let source = budget.read_matrix(source)?;
    let mut diagonal = copy(&source, budget)?;
    let mut left = identity(source.rows, budget)?;
    let mut right = identity(source.cols, budget)?;
    'positions: for pos in 0..source.rows.min(source.cols) {
        loop {
            budget.admit_iteration(1)?;
            if diagonal.data[pos][pos] == 0 {
                let Some((row, col)) = find_pivot(&diagonal, pos, budget)? else {
                    break 'positions;
                };
                work(budget, 2)?;
                diagonal.data.swap(pos, row);
                left.data.swap(pos, row);
                work(
                    budget,
                    count(diagonal.rows)?
                        .checked_add(count(right.rows)?)
                        .ok_or(Limit::Work)?,
                )?;
                swap_columns(&mut diagonal.data, pos, col);
                swap_columns(&mut right.data, pos, col);
            }
            work(
                budget,
                count(source.rows)?
                    .checked_add(count(source.cols)?)
                    .ok_or(Limit::Work)?,
            )?;
            for row in pos + 1..source.rows {
                if diagonal.data[row][pos] != 0 {
                    rows(&mut diagonal, &mut left, pos, row, pos, budget)?;
                }
            }
            for col in pos + 1..source.cols {
                if diagonal.data[pos][col] != 0 {
                    columns(&mut diagonal, &mut right, pos, col, pos, budget)?;
                }
            }
            work(
                budget,
                count(source.rows)?
                    .checked_add(count(source.cols)?)
                    .ok_or(Limit::Work)?,
            )?;
            if (pos + 1..source.rows).any(|row| diagonal.data[row][pos] != 0)
                || (pos + 1..source.cols).any(|col| diagonal.data[pos][col] != 0)
            {
                continue;
            }
            if diagonal.data[pos][pos] < 0 {
                negate(&mut diagonal, &mut left, pos, budget)?;
            }
            let pivot = diagonal.data[pos][pos];
            if pivot <= 0 {
                return Err(Error::Arithmetic);
            }
            product_work(budget, source.rows - pos - 1, source.cols - pos - 1, 1)?;
            let mut adjusted = false;
            'search: for row in pos + 1..source.rows {
                for col in pos + 1..source.cols {
                    if diagonal.data[row][col]
                        .checked_rem(pivot)
                        .ok_or(Error::Arithmetic)?
                        != 0
                    {
                        add_row(&mut diagonal, &mut left, pos, row, 1, budget)?;
                        adjusted = true;
                        break 'search;
                    }
                }
            }
            if !adjusted {
                break;
            }
        }
    }
    Ok(SmithCertificate {
        source,
        left,
        diagonal,
        right,
    })
}
pub(super) fn hermite(
    source: &Matrix,
    budget: &mut NormalformBudget,
) -> Result<HermiteCertificate> {
    let source = budget.read_matrix(source)?;
    let mut hermite = copy(&source, budget)?;
    let mut left = identity(source.rows, budget)?;
    let mut pivot_row = 0;
    for col in 0..source.cols {
        if pivot_row == source.rows {
            break;
        }
        budget.admit_iteration(count(source.rows)?)?;
        for lower in pivot_row + 1..source.rows {
            if hermite.data[lower][col] != 0 {
                rows(&mut hermite, &mut left, pivot_row, lower, col, budget)?;
            }
        }
        if hermite.data[pivot_row][col] == 0 {
            continue;
        }
        if hermite.data[pivot_row][col] < 0 {
            negate(&mut hermite, &mut left, pivot_row, budget)?;
        }
        let pivot = hermite.data[pivot_row][col];
        work(budget, count(pivot_row)?.checked_mul(3).ok_or(Limit::Work)?)?;
        for above in 0..pivot_row {
            let quotient = hermite.data[above][col]
                .checked_div_euclid(pivot)
                .ok_or(Error::Arithmetic)?;
            if quotient != 0 {
                let factor = quotient.checked_neg().ok_or(Error::Arithmetic)?;
                add_row(&mut hermite, &mut left, above, pivot_row, factor, budget)?;
            }
        }
        pivot_row += 1;
    }
    Ok(HermiteCertificate {
        source,
        left,
        hermite,
    })
}
