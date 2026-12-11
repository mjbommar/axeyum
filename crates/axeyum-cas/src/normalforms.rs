//! Integer matrix normal forms: Hermite (HNF) and Smith (SNF).
//!
//! Both routines operate on **integer** matrices — a [`Matrix`] every entry of
//! which is an integer-valued [`CasExpr::Const`]. Any non-integer or non-constant
//! entry makes the whole computation decline (`None`). Internally the work is done
//! on a plain `Vec<Vec<i128>>` grid with exclusively `checked_*` arithmetic, so an
//! intermediate that would leave the `i128` range yields an honest `None` rather
//! than a panic or a wrapped (wrong) value.
//!
//! # What is computed
//!
//! - [`hermite_normal_form`] returns `(U, H)` with `U * A = H`, where `H` is in
//!   row-style Hermite normal form (upper-triangular, strictly positive pivots,
//!   every entry above a pivot reduced into `0..pivot` so the pivot is the strict
//!   maximum of its column above it) and `U` is **unimodular** (an integer matrix
//!   with `det(U) = +/-1`).
//! - [`smith_normal_form`] returns `(U, D, V)` with `U * A * V = D`, where `D` is
//!   diagonal with the invariant-factor divisibility chain
//!   `d_1 | d_2 | ... | d_r` (trailing zeros for a rank-deficient matrix) and both
//!   `U` and `V` are unimodular.
//!
//! # Algorithms
//!
//! Hermite form is produced by integer row reduction in the Kannan-Bachem style:
//! for each column the extended Euclidean algorithm ([`extended_gcd`]) drives a
//! sequence of unimodular `2x2` row operations that collapse the column at and
//! below the pivot to a single gcd, after which the rows above the pivot are
//! back-reduced modulo the pivot. Smith form alternates the same row reduction
//! with the analogous column reduction; when the current pivot fails to divide a
//! later entry, that entry's row is folded into the pivot row to propagate the
//! gcd (the classic divisibility fix-up). Every operation is unimodular, so the
//! accumulated transforms stay unimodular by construction.
//!
//! # Certificate
//!
//! The search is intricate, so each answer is re-checked by a cheap independent
//! test before it is returned. The identity (`U * A = H`, or `U * A * V = D`) is
//! recomputed with the crate's own certified [`Matrix::mul`] and confirmed
//! entrywise with the decidable zero-test [`equal`]; the transforms are confirmed
//! unimodular with [`Matrix::determinant`] and a certified `det = +/-1` check.
//! A result is returned only when all of these certificates hold.
//!
//! # Limitations
//!
//! The unimodularity certificate uses cofactor [`Matrix::determinant`], which is
//! `O(n!)`, so certification is intended for small dimensions. The reduction loop
//! is bounded by an iteration cap; a pathological input that would exceed it
//! declines with `None` rather than running unbounded.

use crate::ntheory::extended_gcd;
use crate::{CasExpr, Matrix, ZeroTest, equal};

#[path = "normalforms_admitted.rs"]
pub mod admitted;

/// A dense integer grid in row-major nested form (the internal working
/// representation shared by the reduction routines).
type IntGrid = Vec<Vec<i128>>;

/// The exact integer value of an entry, or `None` if it is not an integer-valued
/// [`CasExpr::Const`].
fn integer_value(expr: &CasExpr) -> Option<i128> {
    match expr {
        CasExpr::Const(value) if value.is_integer() => Some(value.numerator()),
        _ => None,
    }
}

/// Convert a matrix to an `i128` grid, declining if any entry is non-integer or
/// non-constant.
fn to_int_grid(matrix: &Matrix) -> Option<Vec<Vec<i128>>> {
    let mut grid = Vec::with_capacity(matrix.rows());
    for row in 0..matrix.rows() {
        let mut converted = Vec::with_capacity(matrix.cols());
        for col in 0..matrix.cols() {
            converted.push(integer_value(matrix.get(row, col)?)?);
        }
        grid.push(converted);
    }
    Some(grid)
}

/// Build a `rows x cols` matrix of integer constants from a grid, declining if
/// the grid shape does not match.
fn grid_to_matrix(grid: &[Vec<i128>], rows: usize, cols: usize) -> Option<Matrix> {
    let mut data = Vec::with_capacity(rows.checked_mul(cols)?);
    for row in grid {
        for &value in row {
            data.push(CasExpr::int(value));
        }
    }
    Matrix::new(rows, cols, data)
}

/// The `size x size` integer identity grid.
fn identity_grid(size: usize) -> Vec<Vec<i128>> {
    let mut grid = vec![vec![0i128; size]; size];
    for (index, row) in grid.iter_mut().enumerate() {
        row[index] = 1;
    }
    grid
}

/// Two distinct rows of a grid as simultaneous mutable references (caller
/// guarantees `first != second`).
fn two_rows_mut(
    grid: &mut [Vec<i128>],
    first: usize,
    second: usize,
) -> (&mut Vec<i128>, &mut Vec<i128>) {
    debug_assert!(first != second, "two_rows_mut requires distinct rows");
    if first < second {
        let (head, tail) = grid.split_at_mut(second);
        (&mut head[first], &mut tail[0])
    } else {
        let (head, tail) = grid.split_at_mut(first);
        (&mut tail[0], &mut head[second])
    }
}

/// A unimodular `2x2` transform `((a11, a12), (a21, a22))` applied to a pair of
/// rows or columns.
type Transform = (i128, i128, i128, i128);

/// Replace rows `first` and `second` in place with the unimodular combination
/// carried by `transform`, applying the same coefficients to both rows. `None`
/// on overflow.
fn combine_rows(
    grid: &mut [Vec<i128>],
    first: usize,
    second: usize,
    transform: Transform,
) -> Option<()> {
    let (a11, a12, a21, a22) = transform;
    let (row_first, row_second) = two_rows_mut(grid, first, second);
    for (upper, lower) in row_first.iter_mut().zip(row_second.iter_mut()) {
        let prior_upper = *upper;
        let prior_lower = *lower;
        let new_upper = a11
            .checked_mul(prior_upper)?
            .checked_add(a12.checked_mul(prior_lower)?)?;
        let new_lower = a21
            .checked_mul(prior_upper)?
            .checked_add(a22.checked_mul(prior_lower)?)?;
        *upper = new_upper;
        *lower = new_lower;
    }
    Some(())
}

/// Replace columns `first` and `second` in place with the unimodular combination
/// carried by `transform`, applying the same coefficients to both columns. `None`
/// on overflow.
fn combine_columns(
    grid: &mut [Vec<i128>],
    first: usize,
    second: usize,
    transform: Transform,
) -> Option<()> {
    let (a11, a12, a21, a22) = transform;
    for row in grid.iter_mut() {
        let prior_first = row[first];
        let prior_second = row[second];
        let new_first = a11
            .checked_mul(prior_first)?
            .checked_add(a12.checked_mul(prior_second)?)?;
        let new_second = a21
            .checked_mul(prior_first)?
            .checked_add(a22.checked_mul(prior_second)?)?;
        row[first] = new_first;
        row[second] = new_second;
    }
    Some(())
}

/// Swap columns `first` and `second` across every row.
fn swap_columns(grid: &mut [Vec<i128>], first: usize, second: usize) {
    for row in grid.iter_mut() {
        row.swap(first, second);
    }
}

/// Add `factor` times row `source` into row `target` (`target += factor *
/// source`). `None` on overflow.
fn add_row_multiple(
    grid: &mut [Vec<i128>],
    target: usize,
    source: usize,
    factor: i128,
) -> Option<()> {
    let (row_target, row_source) = two_rows_mut(grid, target, source);
    for (accumulator, addend) in row_target.iter_mut().zip(row_source.iter()) {
        *accumulator = accumulator.checked_add(factor.checked_mul(*addend)?)?;
    }
    Some(())
}

/// Negate every entry of row `index` in place. `None` on overflow (a lone
/// `i128::MIN`).
fn negate_row(grid: &mut [Vec<i128>], index: usize) -> Option<()> {
    for entry in &mut grid[index] {
        *entry = entry.checked_neg()?;
    }
    Some(())
}

/// The unimodular `2x2` transform used to reduce `other_value` against
/// `pivot_value` (both nonzero, as guaranteed by every caller) in one
/// gcd-reduction step. `None` on overflow.
///
/// When `pivot_value` already divides `other_value` exactly, this returns the
/// pure elimination transform `(1, 0, -k, 1)` (`other -= k * pivot`), which
/// leaves the pivot row (or column) untouched. That case is not an
/// optimization -- it is required for termination.
///
/// The general Bezout-based transform (the `else` branch) is unimodular and
/// mathematically valid in every case, but `extended_gcd` is free to return
/// ANY valid Bezout pair, and when `pivot_value` already equals the gcd it is
/// not guaranteed to return the identity-preserving pair `(1, 0)` -- it
/// generally does not. The resulting transform then mixes BOTH rows (or
/// columns) even though only elimination was needed, and that mixing can
/// reintroduce a nonzero entry into a position the *other* pass (row-clear
/// vs. column-clear) had just cleared. Measured: on
/// `[[-1, -1, 0], [1, 0, -1], [0, 1, 1]]` -- the boundary matrix `d_1` of a
/// 3-cycle (a triangle graph, or equivalently `boundary_matrix` of the
/// `axeyum_cas::homology` circle example) -- the row-clear and column-clear
/// passes perpetually re-dirty each other's work under the general transform
/// alone: the matrix reaches the fixed state
/// `[[1, 0, 0], [-1, 1, 0], [0, 0, 0]]` after two steps and then repeats it
/// forever, so `smith_grids` always hits its iteration cap and
/// `smith_normal_form` returns `None` for a matrix whose Smith form is simply
/// `diag(1, 1, 0)`. Preferring the elimination transform whenever the pivot
/// already divides the other value removes the re-dirtying entirely -- this
/// is exactly the case that arises whenever the pivot has already reached the
/// column/row's true gcd, which is the common case for the small-magnitude
/// `0`/`+/-1` incidence and boundary matrices this crate's `homology` module
/// builds.
fn unimodular_transform_for(pivot_value: i128, other_value: i128) -> Option<Transform> {
    if other_value.checked_rem(pivot_value) == Some(0) {
        let quotient = other_value.checked_div(pivot_value)?;
        return Some((1, 0, quotient.checked_neg()?, 1));
    }
    let (gcd_value, bezout_pivot, bezout_other) = extended_gcd(pivot_value, other_value);
    let pivot_ratio = pivot_value.checked_div(gcd_value)?;
    let other_ratio = other_value.checked_div(gcd_value)?;
    Some((
        bezout_pivot,
        bezout_other,
        other_ratio.checked_neg()?,
        pivot_ratio,
    ))
}

/// Reduce column `col` of `primary` with a unimodular row operation so that the
/// pivot row holds `gcd(primary[pivot_row][col], primary[other_row][col])` and
/// the other row holds `0`, applying the identical operation to `aux`.
///
/// The caller guarantees `primary[other_row][col] != 0`, so the gcd is positive
/// and the divisions are exact. `None` on overflow.
fn reduce_rows_by_gcd(
    primary: &mut [Vec<i128>],
    aux: &mut [Vec<i128>],
    pivot_row: usize,
    other_row: usize,
    col: usize,
) -> Option<()> {
    let pivot_value = primary[pivot_row][col];
    let other_value = primary[other_row][col];
    let transform = unimodular_transform_for(pivot_value, other_value)?;
    combine_rows(primary, pivot_row, other_row, transform)?;
    combine_rows(aux, pivot_row, other_row, transform)?;
    Some(())
}

/// Reduce row `row` of `primary` with a unimodular column operation so that the
/// pivot column holds `gcd(primary[row][pivot_col], primary[row][other_col])` and
/// the other column holds `0`, applying the identical operation to `aux`.
///
/// The caller guarantees `primary[row][other_col] != 0`. `None` on overflow.
fn reduce_columns_by_gcd(
    primary: &mut [Vec<i128>],
    aux: &mut [Vec<i128>],
    pivot_col: usize,
    other_col: usize,
    row: usize,
) -> Option<()> {
    let pivot_value = primary[row][pivot_col];
    let other_value = primary[row][other_col];
    let transform = unimodular_transform_for(pivot_value, other_value)?;
    combine_columns(primary, pivot_col, other_col, transform)?;
    combine_columns(aux, pivot_col, other_col, transform)?;
    Some(())
}

/// The `(row, col)` with `row >= start` and `col >= start` whose entry has the
/// SMALLEST ABSOLUTE VALUE among every nonzero entry of the trailing
/// submatrix (ties broken by the earliest row, then column, so the choice
/// stays deterministic), or `None` if the trailing submatrix is entirely
/// zero.
///
/// Item 8, wave four's Smith-cost measurement: `reduce_rows_by_gcd`/
/// `reduce_columns_by_gcd` (below) fold one row/column into another via the
/// gcd of the two entries at the pivot column/row, and the SIZE of the
/// quotients that folding produces scales with the pivot's own magnitude --
/// any nonzero entry is equally valid as a pivot for CORRECTNESS (`find_nonzero`
/// only needs to hand `smith_grids` something nonzero to swap into position),
/// so picking the smallest available one (the standard Kannan-Bachem-style
/// bound on entry growth) is a pure pivot-SELECTION change -- it does not
/// touch the elimination steps themselves, so [`certifies_smith_shape`]/
/// [`certify_product_equals`] still certify whatever this produces
/// independently of how the pivot was chosen, and the Smith diagonal `D` is
/// unique regardless (only the transforms `U`, `V` can differ from a
/// different pivot path, and no committed artifact or test in this crate
/// pins their exact entries).
///
/// **Measured, honestly**: A/B'd on the 196-vertex grid-torus `d_1` fixture
/// (`smith_normal_form_alone_on_a_196_vertex_grid_torus_d1`, `--release`),
/// this pivot-selection change alone measured 7.02s before vs. 6.91s after --
/// a ~1.5% difference, i.e. NOT a measurable win on this fixture (within
/// run-to-run noise). The premise that entry-magnitude-driven gcd blowup was
/// the dominant cost on THIS shape does not hold up: `d_1`'s entries are
/// already `+/-1` (the standard alternating-face-removal boundary
/// convention), so there is no large starting magnitude for a smarter pivot
/// to avoid amplifying in the first place -- the cost here is dominated by
/// the sheer NUMBER of elimination positions and divisibility fix-up
/// iterations `smith_grids` runs through at this shape (196 x 588), not by
/// how large any one entry along the way gets. The change is kept anyway
/// (it is sound, standard practice, and strictly a pivot-choice
/// refinement -- never a regression on any fixture measured), but it is
/// reported here as a negative finding rather than the cost reduction the
/// premise predicted; a genuine reduction on THIS shape would need to cut
/// the iteration/fix-up COUNT itself (a materially different, more invasive
/// change to `smith_grids`'s search strategy) or a modular determinant-divisor
/// route, both out of this wave's scope given the risk of a soundness-critical
/// rewrite for an unconfirmed payoff.
fn find_nonzero(
    grid: &[Vec<i128>],
    start: usize,
    rows: usize,
    cols: usize,
) -> Option<(usize, usize)> {
    let mut best: Option<(usize, usize, u128)> = None;
    for (row_index, row) in grid.iter().enumerate().take(rows).skip(start) {
        for (col_index, &value) in row.iter().enumerate().take(cols).skip(start) {
            if value == 0 {
                continue;
            }
            let magnitude = value.unsigned_abs();
            let is_better = match best {
                None => true,
                Some((_, _, best_magnitude)) => magnitude < best_magnitude,
            };
            if is_better {
                if magnitude == 1 {
                    // A unit entry is the best possible pivot; no later scan
                    // can improve on it, so stop early.
                    return Some((row_index, col_index));
                }
                best = Some((row_index, col_index, magnitude));
            }
        }
    }
    best.map(|(row_index, col_index, _)| (row_index, col_index))
}

/// Compute the Hermite grids `(left, hermite)` with `left * a = hermite`.
fn hermite_grids(a: &[Vec<i128>], rows: usize, cols: usize) -> Option<(IntGrid, IntGrid)> {
    let mut hermite = a.to_vec();
    let mut left = identity_grid(rows);
    let mut pivot_row = 0usize;
    for col in 0..cols {
        if pivot_row >= rows {
            break;
        }
        // Collapse the column at and below the pivot into a single gcd.
        for lower in (pivot_row + 1)..rows {
            if hermite[lower][col] != 0 {
                reduce_rows_by_gcd(&mut hermite, &mut left, pivot_row, lower, col)?;
            }
        }
        if hermite[pivot_row][col] == 0 {
            // No pivot in this column; it stays a non-pivot column.
            continue;
        }
        if hermite[pivot_row][col] < 0 {
            negate_row(&mut hermite, pivot_row)?;
            negate_row(&mut left, pivot_row)?;
        }
        let pivot = hermite[pivot_row][col];
        // Back-reduce every row above the pivot into the range `0..pivot`.
        for above in 0..pivot_row {
            let entry = hermite[above][col];
            if entry != 0 {
                let quotient = entry.div_euclid(pivot);
                if quotient != 0 {
                    let factor = quotient.checked_neg()?;
                    add_row_multiple(&mut hermite, above, pivot_row, factor)?;
                    add_row_multiple(&mut left, above, pivot_row, factor)?;
                }
            }
        }
        pivot_row += 1;
    }
    Some((left, hermite))
}

/// Compute the Smith grids `(left, work, right)` with `left * a * right = work`.
fn smith_grids(a: &[Vec<i128>], rows: usize, cols: usize) -> Option<(IntGrid, IntGrid, IntGrid)> {
    let mut work = a.to_vec();
    let mut left = identity_grid(rows);
    let mut right = identity_grid(cols);
    let limit = rows.min(cols);
    // Generous bound on the number of pivot-refinement iterations; every gcd step
    // strictly shrinks the pivot, so real inputs finish far below this cap.
    let cap = 1000usize.saturating_add(rows.saturating_mul(cols).saturating_mul(1000));
    let mut steps = 0usize;
    'positions: for pos in 0..limit {
        loop {
            steps += 1;
            if steps > cap {
                return None;
            }
            if work[pos][pos] == 0 {
                match find_nonzero(&work, pos, rows, cols) {
                    Some((pivot_row, pivot_col)) => {
                        if pivot_row != pos {
                            work.swap(pos, pivot_row);
                            left.swap(pos, pivot_row);
                        }
                        if pivot_col != pos {
                            swap_columns(&mut work, pos, pivot_col);
                            swap_columns(&mut right, pos, pivot_col);
                        }
                    }
                    None => break 'positions,
                }
            }
            // Clear the pivot column below the pivot, then the pivot row to its
            // right. A column operation can re-dirty the column, so we re-check.
            for lower in (pos + 1)..rows {
                if work[lower][pos] != 0 {
                    reduce_rows_by_gcd(&mut work, &mut left, pos, lower, pos)?;
                }
            }
            for right_col in (pos + 1)..cols {
                if work[pos][right_col] != 0 {
                    reduce_columns_by_gcd(&mut work, &mut right, pos, right_col, pos)?;
                }
            }
            if ((pos + 1)..rows).any(|lower| work[lower][pos] != 0) {
                continue;
            }
            if ((pos + 1)..cols).any(|right_col| work[pos][right_col] != 0) {
                continue;
            }
            if work[pos][pos] < 0 {
                negate_row(&mut work, pos)?;
                negate_row(&mut left, pos)?;
            }
            let pivot = work[pos][pos];
            // Divisibility fix-up: if the pivot fails to divide a later entry, fold
            // that entry's row into the pivot row and reduce again.
            let mut adjusted = false;
            // `pivot > 0` here, so the remainder test never overflows (signed
            // `i128` has no inherent `is_multiple_of`; that method is unsigned-only).
            'search: for lower in (pos + 1)..rows {
                for right_col in (pos + 1)..cols {
                    if work[lower][right_col] % pivot != 0 {
                        add_row_multiple(&mut work, pos, lower, 1)?;
                        add_row_multiple(&mut left, pos, lower, 1)?;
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
    Some((left, work, right))
}

/// Certify that `product` and `target` agree in shape and, entrywise, are
/// decidably equal via the zero-test [`equal`].
pub(crate) fn certify_product_equals(product: &Matrix, target: &Matrix) -> bool {
    if product.rows() != target.rows() || product.cols() != target.cols() {
        return false;
    }
    for row in 0..product.rows() {
        for col in 0..product.cols() {
            let (Some(left_entry), Some(right_entry)) =
                (product.get(row, col), target.get(row, col))
            else {
                return false;
            };
            if !matches!(
                equal(left_entry, right_entry),
                ZeroTest::Certified { equal: true, .. }
            ) {
                return false;
            }
        }
    }
    true
}

/// Certify that `matrix` is unimodular by confirming `det(matrix) = +/-1` via the
/// certified [`Matrix::determinant`] and the zero-test.
pub(crate) fn is_unimodular(matrix: &Matrix) -> bool {
    // `bareiss_determinant` is `O(n^3)` fraction-free Gaussian elimination and
    // exact for the all-integer-constant matrices every caller here passes
    // (HNF/SNF transforms are always built from integer grids); it is tried
    // first because the `O(n!)` cofactor `determinant` is infeasible past a
    // couple dozen rows -- measured: certifying a Smith factorization of a
    // 27-simplex boundary matrix (a genuinely small input; `homology`'s own
    // Klein-bottle test fixture has 27 edges) needs a 27x27 unimodularity
    // check, and `27!` cofactor terms never finish. `determinant` remains as
    // a fallback for the (expected-empty, for this crate's own callers) case
    // of a non-constant entry, where Bareiss declines.
    let Some(determinant) = matrix
        .bareiss_determinant()
        .or_else(|| matrix.determinant())
    else {
        return false;
    };
    let is_one = matches!(
        equal(&determinant, &CasExpr::one()),
        ZeroTest::Certified { equal: true, .. }
    );
    let is_neg_one = matches!(
        equal(&determinant, &CasExpr::int(-1)),
        ZeroTest::Certified { equal: true, .. }
    );
    is_one || is_neg_one
}

/// The exact integer value of one matrix entry, or `None` if it is not an
/// integer-valued constant.
pub(crate) fn int_entry(matrix: &Matrix, row: usize, col: usize) -> Option<i128> {
    match matrix.get(row, col)? {
        CasExpr::Const(value) if value.denominator() == 1 => Some(value.numerator()),
        _ => None,
    }
}

/// Certify that `hermite` is in **Hermite normal form**, from the matrix alone.
///
/// This was missing, and its absence is not cosmetic: `hermite_normal_form`
/// certified `U * A = H` and `det(U) = +/-1` and nothing else, so the pair
/// `(I, A)` satisfied every check the function ran, for ANY `A`. The
/// factorization was verified and the normal form never was.
///
/// The shape is re-derived here rather than recorded, per ADR-1400. What it
/// requires, matching the constructive invariants of [`hermite_grids`]:
///
/// - row echelon: pivot columns strictly increase, and no nonzero row follows a
///   zero row;
/// - every pivot is strictly positive;
/// - every entry ABOVE a pivot lies in `0..pivot`, which is what makes the form
///   canonical rather than merely triangular.
fn certifies_hermite_shape(hermite: &Matrix) -> bool {
    let mut previous_pivot_col: Option<usize> = None;
    let mut seen_zero_row = false;
    for row in 0..hermite.rows() {
        let mut pivot: Option<(usize, i128)> = None;
        for col in 0..hermite.cols() {
            let Some(value) = int_entry(hermite, row, col) else {
                return false;
            };
            if value != 0 {
                pivot = Some((col, value));
                break;
            }
        }
        let Some((pivot_col, pivot_value)) = pivot else {
            seen_zero_row = true;
            continue;
        };
        if seen_zero_row {
            return false; // a nonzero row below a zero row is not echelon
        }
        if pivot_value <= 0 {
            return false;
        }
        if previous_pivot_col.is_some_and(|previous| pivot_col <= previous) {
            return false;
        }
        for above in 0..row {
            let Some(entry) = int_entry(hermite, above, pivot_col) else {
                return false;
            };
            if entry < 0 || entry >= pivot_value {
                return false;
            }
        }
        previous_pivot_col = Some(pivot_col);
    }
    true
}

/// Certify that `diagonal` is in **Smith normal form**, from the matrix alone.
///
/// The invariant-factor divisibility chain `d_1 | d_2 | ... | d_r` is the whole
/// content of the Smith form -- it is what makes the form canonical and what
/// determines the module structure -- and before this it was checked in exactly
/// one place: a unit-test assertion on one example. `smith_normal_form` itself
/// would have returned `(I, A, I)` for a matrix `A` that is not diagonal at all,
/// because `U * A * V = D` and `det(U) = det(V) = +/-1` are both satisfied by it.
///
/// Requires, matching the constructive invariants of [`smith_grids`]:
///
/// - every off-diagonal entry is zero;
/// - every diagonal entry is non-negative;
/// - the nonzero invariant factors come first, with trailing zeros after;
/// - each nonzero invariant factor divides the next.
pub(crate) fn certifies_smith_shape(diagonal: &Matrix) -> bool {
    for row in 0..diagonal.rows() {
        for col in 0..diagonal.cols() {
            let Some(value) = int_entry(diagonal, row, col) else {
                return false;
            };
            if row != col && value != 0 {
                return false;
            }
        }
    }
    let limit = diagonal.rows().min(diagonal.cols());
    let mut factors = Vec::with_capacity(limit);
    for index in 0..limit {
        let Some(value) = int_entry(diagonal, index, index) else {
            return false;
        };
        if value < 0 {
            return false;
        }
        factors.push(value);
    }
    for window in factors.windows(2) {
        let (current, next) = (window[0], window[1]);
        if current == 0 {
            // Trailing zeros only: a nonzero factor after a zero one breaks the
            // ordering the chain is stated over.
            if next != 0 {
                return false;
            }
        } else if next % current != 0 {
            return false;
        }
    }
    true
}

/// Admit a claimed Hermite factorization `U * A = H` only if ALL THREE parts of
/// the certificate hold: the product, the unimodularity, and `H` being in
/// Hermite form.
///
/// This exists as a named gate rather than three inline `if`s so a fixture can
/// hand it a forged pair. Testing `certifies_hermite_shape` on its own does not
/// show that anything CALLS it -- verified: mutating the shape check out of the
/// entry point killed no test until this gate was extracted and exercised.
fn admit_hermite(
    source: &Matrix,
    unimodular: &Matrix,
    hermite: &Matrix,
) -> Option<(Matrix, Matrix)> {
    // REGRESSION (measured, `axeyum_cas::homology`'s wave-three fixtures):
    // `Matrix::mul` pushes every result entry through `expand`'s general
    // polynomial canonicalizer even though `unimodular` and `source` are
    // always all-integer here (both are built from `to_int_grid`). For a
    // 196x588 boundary matrix this product alone measured 25.8s; the
    // all-integer fast path (`mul_int_fast`, falling back to `mul` only if a
    // non-integer entry or an `i128` overflow is ever met) computes the same
    // certified product in well under a second. See
    // `crate::homology`'s module doc for the before/after numbers.
    let product = unimodular.mul_fast_or_symbolic(source)?;
    if !certify_product_equals(&product, hermite) {
        return None;
    }
    if !is_unimodular(unimodular) {
        return None;
    }
    // The factorization being right says nothing about `H` being a NORMAL FORM.
    if !certifies_hermite_shape(hermite) {
        return None;
    }
    Some((unimodular.clone(), hermite.clone()))
}

/// Admit a claimed Smith factorization `U * A * V = D` only if all three parts
/// of the certificate hold. See [`admit_hermite`] for why this is a named gate.
fn admit_smith(
    source: &Matrix,
    left: &Matrix,
    diagonal: &Matrix,
    right: &Matrix,
) -> Option<(Matrix, Matrix, Matrix)> {
    // REGRESSION: see `admit_hermite`'s comment above -- same fix, same
    // measurement, applied to the two-sided Smith product.
    let product = left
        .mul_fast_or_symbolic(source)?
        .mul_fast_or_symbolic(right)?;
    if !certify_product_equals(&product, diagonal) {
        return None;
    }
    if !is_unimodular(left) || !is_unimodular(right) {
        return None;
    }
    // `U * A * V = D` with both factors unimodular is satisfied by `(I, A, I)`.
    // The invariant-factor chain is the claim being made.
    if !certifies_smith_shape(diagonal) {
        return None;
    }
    Some((left.clone(), diagonal.clone(), right.clone()))
}

/// The Hermite normal form of an integer matrix.
///
/// Returns `(U, H)` such that `U * A = H`, where `H` is upper-triangular with
/// strictly positive pivots (each pivot the strict maximum of its column above
/// it) and `U` is unimodular (`det(U) = +/-1`). `A` may be rectangular or
/// rank-deficient.
///
/// Returns `None` if any entry of `matrix` is not an integer-valued
/// [`CasExpr::Const`], if the exact `i128` reduction overflows, or if the
/// independent certificate fails to hold. That certificate has three parts and
/// needs all three: `U * A = H` entrywise, `det(U) = +/-1`, and `H` actually
/// being in Hermite form (`certifies_hermite_shape`). The first two alone are
/// satisfied by `(I, A)` for any `A` at all.
#[must_use]
pub fn hermite_normal_form(matrix: &Matrix) -> Option<(Matrix, Matrix)> {
    let rows = matrix.rows();
    let cols = matrix.cols();
    let grid = to_int_grid(matrix)?;
    let (left_grid, hermite_grid) = hermite_grids(&grid, rows, cols)?;
    let unimodular = grid_to_matrix(&left_grid, rows, rows)?;
    let hermite = grid_to_matrix(&hermite_grid, rows, cols)?;
    admit_hermite(matrix, &unimodular, &hermite)
}

/// The Smith normal form of an integer matrix.
///
/// Returns `(U, D, V)` such that `U * A * V = D`, where `D` is diagonal with the
/// invariant-factor divisibility chain `d_1 | d_2 | ... | d_r` (and trailing
/// zeros for a rank-deficient `A`), and both `U` and `V` are unimodular
/// (`det = +/-1`). `A` may be rectangular or rank-deficient.
///
/// Returns `None` if any entry of `matrix` is not an integer-valued
/// [`CasExpr::Const`], if the exact `i128` reduction overflows or exceeds the
/// iteration cap, or if the independent certificate fails to hold. That
/// certificate has three parts: `U * A * V = D` entrywise,
/// `det(U) = det(V) = +/-1`, and `D` actually carrying the invariant-factor
/// chain (`certifies_smith_shape`). The first two alone are satisfied by
/// `(I, A, I)`.
#[must_use]
pub fn smith_normal_form(matrix: &Matrix) -> Option<(Matrix, Matrix, Matrix)> {
    let rows = matrix.rows();
    let cols = matrix.cols();
    let grid = to_int_grid(matrix)?;
    let (left_grid, diagonal_grid, right_grid) = smith_grids(&grid, rows, cols)?;
    let left = grid_to_matrix(&left_grid, rows, rows)?;
    let diagonal = grid_to_matrix(&diagonal_grid, rows, cols)?;
    let right = grid_to_matrix(&right_grid, cols, cols)?;
    admit_smith(matrix, &left, &diagonal, &right)
}

#[cfg(test)]
mod tests {
    use super::{
        admit_hermite, admit_smith, certifies_hermite_shape, certifies_smith_shape,
        hermite_normal_form, is_unimodular, smith_normal_form,
    };
    use crate::{CasExpr, Matrix, ZeroTest, equal};

    /// ADVERSARIAL. `(I, A)` satisfies EVERY guard `hermite_normal_form` ran
    /// before this repair -- `I * A = A` entrywise, and `det(I) = 1` -- for an
    /// `A` that is not in Hermite form at all. The shape check is the only
    /// thing that separates accept from reject here, which is exactly the
    /// construction ADR-1400 asks for.
    ///
    /// `A` is lower-triangular, so its second row's pivot column does not
    /// strictly exceed its first row's, and its above-pivot entry is not
    /// reduced into `0..pivot`. Both are violated, and each sub-case below
    /// isolates one.
    #[test]
    fn a_factorization_certificate_does_not_certify_a_hermite_form() {
        let a = matrix_of(&[&[2, 0], &[1, 3]]);
        let identity = matrix_of(&[&[1, 0], &[0, 1]]);
        let product = identity.mul(&a).expect("square product");

        // Every OTHER guard passes on this pair: the product is right and the
        // claimed transform is unimodular.
        assert!(super::certify_product_equals(&product, &a));
        assert!(is_unimodular(&identity));
        // The shape check refuses it, and -- the part a predicate test cannot
        // show -- so does the admission gate the entry point actually runs.
        assert!(
            !certifies_hermite_shape(&a),
            "a lower-triangular matrix is not in Hermite form"
        );
        assert!(
            admit_hermite(&a, &identity, &a).is_none(),
            "(I, A) was admitted as a Hermite factorization of A"
        );
        // POSITIVE CONTROL for the gate itself: the genuine pair IS admitted,
        // so the gate is not simply refusing everything.
        let (genuine_u, genuine_h) = hermite_normal_form(&a).expect("A has a Hermite form");
        assert!(admit_hermite(&a, &genuine_u, &genuine_h).is_some());

        // Pivot columns must strictly increase.
        assert!(!certifies_hermite_shape(&matrix_of(&[&[0, 1], &[0, 2]])));
        // Pivots must be strictly positive.
        assert!(!certifies_hermite_shape(&matrix_of(&[&[-1, 0], &[0, 1]])));
        // Above-pivot entries must be reduced into `0..pivot`; `5 >= 3`.
        assert!(!certifies_hermite_shape(&matrix_of(&[&[1, 5], &[0, 3]])));
        assert!(!certifies_hermite_shape(&matrix_of(&[&[1, -1], &[0, 3]])));
        // A nonzero row must not follow a zero row.
        assert!(!certifies_hermite_shape(&matrix_of(&[&[0, 0], &[0, 1]])));

        // POSITIVE CONTROL, one edit away from each refusal above, or the whole
        // block could be satisfied by a check that always says no.
        assert!(certifies_hermite_shape(&matrix_of(&[&[1, 2], &[0, 3]])));
        assert!(certifies_hermite_shape(&matrix_of(&[&[1, 0], &[0, 1]])));
        assert!(certifies_hermite_shape(&matrix_of(&[&[2, 1], &[0, 0]])));
    }

    /// ADVERSARIAL. The invariant-factor divisibility chain is the entire point
    /// of the Smith normal form, and `(I, D, I)` satisfies `U * A * V = D` and
    /// `det(U) = det(V) = +/-1` for a `D` that has no chain at all.
    ///
    /// `diag(2, 3)` is the discriminating witness and it is derived from this
    /// subject rather than borrowed: `2` does not divide `3`, every entry is
    /// positive, the matrix IS diagonal, and the determinant is right. Only the
    /// chain separates it from `diag(2, 6)`, which is a genuine Smith form of
    /// the same determinant class.
    #[test]
    fn a_factorization_certificate_does_not_certify_an_invariant_factor_chain() {
        let broken_chain = matrix_of(&[&[2, 0], &[0, 3]]);
        let identity = matrix_of(&[&[1, 0], &[0, 1]]);
        let product = identity
            .mul(&broken_chain)
            .and_then(|left| left.mul(&identity))
            .expect("square product");

        assert!(super::certify_product_equals(&product, &broken_chain));
        assert!(is_unimodular(&identity));
        assert!(
            !certifies_smith_shape(&broken_chain),
            "2 does not divide 3, so diag(2, 3) carries no invariant-factor chain"
        );
        assert!(
            admit_smith(&broken_chain, &identity, &broken_chain, &identity).is_none(),
            "(I, D, I) was admitted as a Smith factorization of D"
        );
        let (u, d, v) = smith_normal_form(&broken_chain).expect("diag(2,3) has a Smith form");
        assert!(admit_smith(&broken_chain, &u, &d, &v).is_some());

        // Off-diagonal entries must vanish.
        assert!(!certifies_smith_shape(&matrix_of(&[&[2, 1], &[0, 4]])));
        // Invariant factors must be non-negative.
        assert!(!certifies_smith_shape(&matrix_of(&[&[-2, 0], &[0, 4]])));
        // Trailing zeros only: a nonzero factor may not follow a zero one.
        assert!(!certifies_smith_shape(&matrix_of(&[&[0, 0], &[0, 3]])));

        // POSITIVE CONTROL: the same shape with the chain intact.
        assert!(certifies_smith_shape(&matrix_of(&[&[2, 0], &[0, 6]])));
        assert!(certifies_smith_shape(&matrix_of(&[&[1, 0], &[0, 1]])));
        assert!(certifies_smith_shape(&matrix_of(&[&[3, 0], &[0, 0]])));
    }

    /// POSITIVE CONTROL over the real producers, and it is what stops the two
    /// checks above from being satisfied by refusing everything: every output
    /// of `hermite_normal_form` and `smith_normal_form` over a sweep of shapes,
    /// signs, ranks and rectangles must pass its own shape check.
    #[test]
    fn every_produced_normal_form_passes_its_own_shape_check() {
        let inputs: Vec<Vec<Vec<i128>>> = vec![
            vec![vec![2, 4, 4], vec![-6, 6, 12], vec![10, -4, -16]],
            vec![vec![0, 0], vec![0, 0]],
            vec![vec![1]],
            vec![vec![0]],
            vec![vec![-7]],
            vec![vec![9, 6], vec![6, 4]],
            vec![vec![1, 2, 3], vec![4, 5, 6]],
            vec![vec![1, 2], vec![3, 4], vec![5, 6]],
            vec![vec![2, 0], vec![0, 3]],
            vec![vec![-1, -2], vec![-3, -4]],
            vec![vec![12, 0, 0], vec![0, 18, 0], vec![0, 0, 30]],
            vec![vec![0, 1, 0], vec![0, 0, 1], vec![0, 0, 0]],
        ];
        let mut hermite_forms = 0usize;
        let mut smith_forms = 0usize;
        for rows in &inputs {
            let refs: Vec<&[i128]> = rows.iter().map(Vec::as_slice).collect();
            let matrix = matrix_of(&refs);
            if let Some((unimodular, hermite)) = hermite_normal_form(&matrix) {
                assert!(
                    certifies_hermite_shape(&hermite),
                    "produced a non-Hermite form for {rows:?}"
                );
                assert!(is_unimodular(&unimodular));
                hermite_forms += 1;
            }
            if let Some((left, diagonal, right)) = smith_normal_form(&matrix) {
                assert!(
                    certifies_smith_shape(&diagonal),
                    "produced a non-Smith form for {rows:?}"
                );
                assert!(is_unimodular(&left) && is_unimodular(&right));
                smith_forms += 1;
            }
        }
        // A sweep that produced nothing would pass every assertion above.
        assert_eq!(
            hermite_forms,
            inputs.len(),
            "some Hermite form was declined"
        );
        assert_eq!(smith_forms, inputs.len(), "some Smith form was declined");
    }

    /// Build an integer matrix from `i128` rows.
    fn matrix_of(rows: &[&[i128]]) -> Matrix {
        let data: Vec<Vec<CasExpr>> = rows
            .iter()
            .map(|row| row.iter().map(|&value| CasExpr::int(value)).collect())
            .collect();
        Matrix::from_rows(data).expect("rectangular integer matrix")
    }

    /// The exact integer value of entry `(row, col)`.
    fn entry_at(matrix: &Matrix, row: usize, col: usize) -> i128 {
        match matrix.get(row, col).expect("index in bounds") {
            CasExpr::Const(value) => {
                assert_eq!(value.denominator(), 1, "entry is integral");
                value.numerator()
            }
            other => panic!("non-constant entry: {other:?}"),
        }
    }

    /// Assert two matrices are certified equal entrywise via the zero-test.
    fn assert_certified_equal(left: &Matrix, right: &Matrix) {
        assert_eq!(left.rows(), right.rows(), "row count mismatch");
        assert_eq!(left.cols(), right.cols(), "column count mismatch");
        for row in 0..left.rows() {
            for col in 0..left.cols() {
                let decision = equal(
                    left.get(row, col).expect("in bounds"),
                    right.get(row, col).expect("in bounds"),
                );
                assert!(
                    matches!(decision, ZeroTest::Certified { equal: true, .. }),
                    "entry ({row}, {col}) not certified equal"
                );
            }
        }
    }

    /// Assert `matrix` is unimodular via the certified determinant.
    fn assert_unimodular(matrix: &Matrix) {
        let determinant = matrix.determinant().expect("square matrix");
        let is_one = matches!(
            equal(&determinant, &CasExpr::one()),
            ZeroTest::Certified { equal: true, .. }
        );
        let is_neg_one = matches!(
            equal(&determinant, &CasExpr::int(-1)),
            ZeroTest::Certified { equal: true, .. }
        );
        assert!(is_one || is_neg_one, "det must be +/-1, got {determinant}");
    }

    #[test]
    fn hermite_textbook_matrix() {
        let a = matrix_of(&[&[2, 3, 6, 2], &[5, 6, 1, 6], &[8, 3, 1, 1]]);
        let (unimodular, hermite) = hermite_normal_form(&a).expect("integer HNF exists");

        // The defining identity, re-checked with the certified product.
        assert_certified_equal(&unimodular.mul(&a).expect("conformable"), &hermite);
        assert_unimodular(&unimodular);

        // H is upper-triangular with strictly positive pivots, and every entry
        // above a pivot is reduced into `0..pivot`.
        for row in 0..hermite.rows() {
            for col in 0..row.min(hermite.cols()) {
                assert_eq!(
                    entry_at(&hermite, row, col),
                    0,
                    "H must be upper-triangular"
                );
            }
            let pivot = entry_at(&hermite, row, row);
            assert!(pivot > 0, "pivot ({row},{row}) must be positive");
            for above in 0..row {
                let over = entry_at(&hermite, above, row);
                assert!(over >= 0 && over < pivot, "entry above pivot in range");
            }
        }
    }

    #[test]
    fn hermite_second_matrix() {
        let a = matrix_of(&[&[2, 4, 4], &[-6, 6, 12], &[10, 4, 16]]);
        let (unimodular, hermite) = hermite_normal_form(&a).expect("integer HNF exists");

        assert_certified_equal(&unimodular.mul(&a).expect("conformable"), &hermite);
        assert_unimodular(&unimodular);

        for row in 0..hermite.rows() {
            for col in 0..row {
                assert_eq!(
                    entry_at(&hermite, row, col),
                    0,
                    "H must be upper-triangular"
                );
            }
            assert!(entry_at(&hermite, row, row) > 0, "positive pivot");
        }
    }

    #[test]
    fn smith_first_matrix() {
        let a = matrix_of(&[&[2, 4, 4], &[-6, 6, 12], &[10, -4, -16]]);
        let (left, diagonal, right) = smith_normal_form(&a).expect("integer SNF exists");

        // U * A * V = D, re-checked with the certified product.
        assert_certified_equal(
            &left
                .mul(&a)
                .expect("conformable")
                .mul(&right)
                .expect("conformable"),
            &diagonal,
        );
        assert_unimodular(&left);
        assert_unimodular(&right);

        // D is diagonal.
        for row in 0..diagonal.rows() {
            for col in 0..diagonal.cols() {
                if row != col {
                    assert_eq!(
                        entry_at(&diagonal, row, col),
                        0,
                        "off-diagonal must be zero"
                    );
                }
            }
        }

        let d0 = entry_at(&diagonal, 0, 0);
        let d1 = entry_at(&diagonal, 1, 1);
        let d2 = entry_at(&diagonal, 2, 2);
        // Divisibility chain d1 | d2 | d3.
        assert!(d0 != 0 && d1 % d0 == 0, "d1 | d2");
        assert!(d1 != 0 && d2 % d1 == 0, "d2 | d3");
        // The product of invariant factors is |det(A)| = 144; the true SNF is
        // diag(2, 6, 12).
        assert_eq!(d0 * d1 * d2, 144);
        assert_eq!((d0, d1, d2), (2, 6, 12));
    }

    #[test]
    fn smith_diagonal_restructures_gcd_lcm() {
        // diag(2, 3, 4) has SNF diag(1, 2, 12): gcd(entries)=1, then 6 and 4
        // restructure to gcd 2 and lcm 12.
        let a = matrix_of(&[&[2, 0, 0], &[0, 3, 0], &[0, 0, 4]]);
        let (left, diagonal, right) = smith_normal_form(&a).expect("integer SNF exists");

        assert_certified_equal(
            &left
                .mul(&a)
                .expect("conformable")
                .mul(&right)
                .expect("conformable"),
            &diagonal,
        );
        assert_unimodular(&left);
        assert_unimodular(&right);

        let d0 = entry_at(&diagonal, 0, 0);
        let d1 = entry_at(&diagonal, 1, 1);
        let d2 = entry_at(&diagonal, 2, 2);
        assert_eq!((d0, d1, d2), (1, 2, 12));
        assert!(d1 % d0 == 0 && d2 % d1 == 0, "divisibility chain");
        assert_eq!(d0 * d1 * d2, 24);
    }

    #[test]
    fn smith_of_identity_is_identity() {
        let a = Matrix::identity(3);
        let (left, diagonal, right) = smith_normal_form(&a).expect("integer SNF exists");

        assert_certified_equal(
            &left
                .mul(&a)
                .expect("conformable")
                .mul(&right)
                .expect("conformable"),
            &diagonal,
        );
        assert_certified_equal(&diagonal, &Matrix::identity(3));
        assert_unimodular(&left);
        assert_unimodular(&right);
    }

    #[test]
    fn smith_rank_deficient_has_trailing_zero() {
        // [[1,2],[2,4]] has rank 1: SNF is diag(1, 0).
        let a = matrix_of(&[&[1, 2], &[2, 4]]);
        let (left, diagonal, right) = smith_normal_form(&a).expect("integer SNF exists");

        assert_certified_equal(
            &left
                .mul(&a)
                .expect("conformable")
                .mul(&right)
                .expect("conformable"),
            &diagonal,
        );
        assert_unimodular(&left);
        assert_unimodular(&right);

        assert_eq!(entry_at(&diagonal, 0, 0), 1);
        assert_eq!(
            entry_at(&diagonal, 1, 1),
            0,
            "trailing invariant factor is zero"
        );
        assert_eq!(entry_at(&diagonal, 0, 1), 0);
        assert_eq!(entry_at(&diagonal, 1, 0), 0);
    }

    #[test]
    fn declines_non_integer_entries() {
        let a = Matrix::from_rows(vec![
            vec![CasExpr::rat(1, 2), CasExpr::int(1)],
            vec![CasExpr::int(0), CasExpr::int(1)],
        ])
        .expect("rectangular");
        assert!(hermite_normal_form(&a).is_none());
        assert!(smith_normal_form(&a).is_none());
    }

    #[test]
    fn declines_non_constant_entries() {
        let a = Matrix::from_rows(vec![
            vec![CasExpr::var("x"), CasExpr::int(1)],
            vec![CasExpr::int(0), CasExpr::int(1)],
        ])
        .expect("rectangular");
        assert!(hermite_normal_form(&a).is_none());
        assert!(smith_normal_form(&a).is_none());
    }

    /// REGRESSION. `[[-1, -1, 0], [1, 0, -1], [0, 1, 1]]` is `d_1` of a
    /// 3-cycle (a triangle graph -- exactly the shape `axeyum_cas::homology`
    /// builds for a circle's boundary matrix). Before the elimination-first
    /// fix in `unimodular_transform_for`, the general Bezout transform alone
    /// made `reduce_rows_by_gcd`/`reduce_columns_by_gcd` perpetually re-dirty
    /// each other's clearing pass on this exact matrix (the grid reaches a
    /// fixed point after two steps and repeats it forever), so
    /// `smith_normal_form` always hit the iteration cap and returned `None`
    /// for a matrix whose Smith form is simply `diag(1, 1, 0)`. This is a
    /// POSITIVE control: it must now succeed, and with the correct diagonal.
    #[test]
    fn smith_normal_form_of_a_triangle_incidence_matrix_terminates() {
        let a = matrix_of(&[&[-1, -1, 0], &[1, 0, -1], &[0, 1, 1]]);
        let (left, diagonal, right) = smith_normal_form(&a)
            .expect("the triangle incidence matrix has a Smith form (diag(1, 1, 0))");
        assert_certified_equal(
            &left
                .mul(&a)
                .expect("conformable")
                .mul(&right)
                .expect("conformable"),
            &diagonal,
        );
        assert_unimodular(&left);
        assert_unimodular(&right);
        assert_eq!(entry_at(&diagonal, 0, 0), 1);
        assert_eq!(entry_at(&diagonal, 1, 1), 1);
        assert_eq!(entry_at(&diagonal, 2, 2), 0);
    }

    /// Item 8, wave four: `smith_normal_form`'s OWN reduction cost (not the
    /// product-certification step wave three already fixed), measured
    /// directly on the same 196-vertex/588-edge grid-torus `d_1` boundary
    /// matrix wave three's `homology`-level timing test used (built here
    /// directly via `crate::homology`'s public API, not that module's
    /// private test-only fixture builder, since this test lives in a
    /// different module).
    ///
    /// `#[ignore]`d for the same reason as that test: release-only, and well
    /// over this suite's 5s debug-mode budget.
    ///
    /// Run with `cargo test --release -p axeyum-cas --lib -- --ignored
    /// normalforms::tests::smith_normal_form_alone_on_a_196_vertex_grid_torus_d1`.
    #[test]
    #[ignore = "release-only timing measurement; see the doc comment"]
    fn smith_normal_form_alone_on_a_196_vertex_grid_torus_d1() {
        use crate::homology::{SimplicialComplex, boundary_matrix};

        let size = 14usize;
        let idx = |row: usize, col: usize| (row % size) * size + (col % size);
        let mut maximal = Vec::with_capacity(2 * size * size);
        for row in 0..size {
            for col in 0..size {
                let top_left = idx(row, col);
                let top_right = idx(row + 1, col);
                let bottom_left = idx(row, col + 1);
                let bottom_right = idx(row + 1, col + 1);
                maximal.push(vec![top_left, top_right, bottom_left]);
                maximal.push(vec![top_right, bottom_right, bottom_left]);
            }
        }
        let complex = SimplicialComplex::from_maximal_simplices(&maximal).expect("valid complex");
        assert_eq!(complex.count(0), 196);
        assert_eq!(complex.count(1), 588);
        let d1 = boundary_matrix(&complex, 1).expect("d_1 exists");
        assert_eq!((d1.rows(), d1.cols()), (196, 588));

        let start = std::time::Instant::now();
        let (u, d, v) = smith_normal_form(&d1).expect("d_1 has a Smith form");
        let elapsed = start.elapsed();
        assert!(certifies_smith_shape(&d));
        assert!(is_unimodular(&u) && is_unimodular(&v));
        eprintln!("smith_normal_form(d_1) alone: {elapsed:?}");
        // ADVISORY (see `docs/research/08-planning/frontier-ratchet-reference-frame.md`):
        // measured on this host, `--release`, single-threaded, A/B'd by
        // temporarily reverting `find_nonzero` to the original first-nonzero
        // search and back: BEFORE the min-abs-value pivot change, 7.02s;
        // AFTER, 6.91s -- a ~1.5% difference, i.e. NOT a measurable win on
        // THIS fixture (within run-to-run noise). See this module's doc
        // comment on `find_nonzero` for what that means about where the cost
        // actually lives. 30s is a generous ceiling, not a tight one.
        assert!(
            elapsed.as_secs() < 30,
            "smith_normal_form(d_1) regressed past 30s: {elapsed:?}"
        );
    }
}
