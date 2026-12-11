//! Integer-only production and independent replay, with one shared allowance.
use super::{
    IntegerMatrix, NormalformBudget, NormalformError as Error, NormalformLimit as Limit,
    NormalformUsage,
};
use crate::Matrix;
#[path = "normalforms_admitted_search.rs"]
mod search;
type Result<T> = core::result::Result<T, Error>;

/// Carried Smith identity, unimodularity and canonical invariant factors.
/// Fields alone establish no conclusion; call `verify` with the expected source.
#[derive(Debug)]
pub struct SmithCertificate {
    /// Complete original integer source.
    pub source: IntegerMatrix,
    /// Left unimodular transform.
    pub left: IntegerMatrix,
    /// Nonnegative diagonal Smith form.
    pub diagonal: IntegerMatrix,
    /// Right unimodular transform.
    pub right: IntegerMatrix,
}
/// Carried row-style Hermite identity, unimodularity and canonical pivots.
/// Fields alone establish no conclusion; call `verify` with the expected source.
#[derive(Debug)]
pub struct HermiteCertificate {
    /// Complete original integer source.
    pub source: IntegerMatrix,
    /// Left unimodular transform.
    pub left: IntegerMatrix,
    /// Row-style Hermite form.
    pub hermite: IntegerMatrix,
}
fn work(budget: &mut NormalformBudget, amount: u64) -> Result<()> {
    budget.admit_conversion(amount, 0)
}
fn count(value: usize) -> Result<u64> {
    u64::try_from(value).map_err(|_| Limit::Work.into())
}
fn product_work(
    budget: &mut NormalformBudget,
    first: usize,
    second: usize,
    factor: u64,
) -> Result<()> {
    let amount = count(first)?
        .checked_mul(count(second)?)
        .and_then(|n| n.checked_mul(factor))
        .ok_or(Limit::Work)?;
    work(budget, amount)
}
fn scratch(budget: &mut NormalformBudget, cells: u64) -> Result<()> {
    let bytes = cells.checked_mul(16).ok_or(Limit::Storage)?;
    budget.reserve(NormalformUsage {
        coefficients: cells,
        storage_bytes: bytes,
        ..NormalformUsage::default()
    })
}
fn zeroes(rows: usize, cols: usize, budget: &mut NormalformBudget) -> Result<IntegerMatrix> {
    budget.admit_matrix(rows, cols)?;
    let mut data = Vec::with_capacity(rows);
    for _ in 0..rows {
        data.push(vec![0; cols]);
    }
    Ok(IntegerMatrix { rows, cols, data })
}
fn copy(input: &IntegerMatrix, budget: &mut NormalformBudget) -> Result<IntegerMatrix> {
    budget.admit_matrix(input.rows, input.cols)?;
    let data = input.data.clone();
    Ok(IntegerMatrix {
        rows: input.rows,
        cols: input.cols,
        data,
    })
}
fn identity(size: usize, budget: &mut NormalformBudget) -> Result<IntegerMatrix> {
    let mut result = zeroes(size, size, budget)?;
    work(budget, count(size)?)?;
    for index in 0..size {
        result.data[index][index] = 1;
    }
    Ok(result)
}
fn multiply(
    left: &IntegerMatrix,
    right: &IntegerMatrix,
    budget: &mut NormalformBudget,
) -> Result<IntegerMatrix> {
    if left.cols != right.rows {
        return Err(Error::InvalidCertificate);
    }
    let operations = count(left.rows)?
        .checked_mul(count(right.cols)?)
        .and_then(|n| n.checked_mul(count(left.cols).ok()?))
        .and_then(|n| n.checked_mul(2))
        .ok_or(Limit::Work)?;
    work(budget, operations)?;
    scratch(budget, 4)?;
    let mut result = zeroes(left.rows, right.cols, budget)?;
    for row in 0..left.rows {
        for col in 0..right.cols {
            let mut sum = 0i128;
            for inner in 0..left.cols {
                let term = left.data[row][inner]
                    .checked_mul(right.data[inner][col])
                    .ok_or(Error::Arithmetic)?;
                sum = sum.checked_add(term).ok_or(Error::Arithmetic)?;
            }
            result.data[row][col] = sum;
        }
    }
    Ok(result)
}
fn equal(
    left: &IntegerMatrix,
    right: &IntegerMatrix,
    budget: &mut NormalformBudget,
) -> Result<bool> {
    product_work(budget, left.rows, left.cols, 1)?;
    work(budget, count(left.rows)?.checked_add(4).ok_or(Limit::Work)?)?;
    Ok(left == right)
}
fn product_matches(
    product: &IntegerMatrix,
    claimed: &IntegerMatrix,
    budget: &mut NormalformBudget,
) -> Result<()> {
    if !equal(product, claimed, budget)? {
        return Err(Error::InvalidCertificate);
    }
    Ok(())
}

/// Check complete expected-source equality before decoding or replaying transforms.
/// This establishes source identity only, not normal-form correctness.
///
/// # Errors
/// Returns input/domain refusal, source mismatch or exhausted shared allowance.
pub fn bind_source(
    expected: &Matrix,
    source: &IntegerMatrix,
    budget: &mut NormalformBudget,
) -> Result<()> {
    let expected = budget.read_matrix(expected)?;
    if !equal(&expected, source, budget)? {
        return Err(Error::SourceMismatch);
    }
    Ok(())
}
fn determinant(matrix: &IntegerMatrix, budget: &mut NormalformBudget) -> Result<i128> {
    if matrix.rows != matrix.cols {
        return Err(Error::InvalidCertificate);
    }
    scratch(budget, 8)?;
    let mut grid = copy(matrix, budget)?;
    let size = grid.rows;
    if size == 0 {
        return Ok(1);
    }
    let mut sign = 1i128;
    let mut previous = 1i128;
    for pivot_col in 0..size - 1 {
        budget.admit_iteration(count(size - pivot_col)?)?;
        let Some(pivot_row) = (pivot_col..size).find(|&row| grid.data[row][pivot_col] != 0) else {
            return Ok(0);
        };
        if pivot_row != pivot_col {
            grid.data.swap(pivot_row, pivot_col);
            sign = sign.checked_neg().ok_or(Error::Arithmetic)?;
        }
        let pivot = grid.data[pivot_col][pivot_col];
        product_work(budget, size - pivot_col - 1, size - pivot_col - 1, 8)?;
        for row in pivot_col + 1..size {
            for col in pivot_col + 1..size {
                let first = grid.data[row][col]
                    .checked_mul(pivot)
                    .ok_or(Error::Arithmetic)?;
                let second = grid.data[row][pivot_col]
                    .checked_mul(grid.data[pivot_col][col])
                    .ok_or(Error::Arithmetic)?;
                let numerator = first.checked_sub(second).ok_or(Error::Arithmetic)?;
                if numerator.checked_rem(previous) != Some(0) {
                    return Err(Error::Arithmetic);
                }
                grid.data[row][col] = numerator.checked_div(previous).ok_or(Error::Arithmetic)?;
            }
            grid.data[row][pivot_col] = 0;
        }
        previous = pivot;
    }
    sign.checked_mul(grid.data[size - 1][size - 1])
        .ok_or(Error::Arithmetic)
}
fn unimodular(matrix: &IntegerMatrix, budget: &mut NormalformBudget) -> Result<()> {
    if !matches!(determinant(matrix, budget)?, -1 | 1) {
        return Err(Error::InvalidCertificate);
    }
    Ok(())
}
fn smith_shape(matrix: &IntegerMatrix, budget: &mut NormalformBudget) -> Result<()> {
    product_work(budget, matrix.rows, matrix.cols, 1)?;
    work(budget, count(matrix.rows.min(matrix.cols))?)?;
    for row in 0..matrix.rows {
        for col in 0..matrix.cols {
            if row != col && matrix.data[row][col] != 0 {
                return Err(Error::InvalidCertificate);
            }
        }
    }
    let mut previous = None;
    for index in 0..matrix.rows.min(matrix.cols) {
        let value = matrix.data[index][index];
        if value < 0 {
            return Err(Error::InvalidCertificate);
        }
        if let Some(prior) = previous
            && ((prior == 0 && value != 0) || (prior != 0 && value.checked_rem(prior) != Some(0)))
        {
            return Err(Error::InvalidCertificate);
        }
        previous = Some(value);
    }
    Ok(())
}
fn hermite_shape(matrix: &IntegerMatrix, budget: &mut NormalformBudget) -> Result<()> {
    product_work(budget, matrix.rows, matrix.cols, 1)?;
    product_work(budget, matrix.rows, matrix.rows, 1)?;
    let mut previous = None;
    let mut seen_zero = false;
    for row in 0..matrix.rows {
        let pivot = matrix.data[row].iter().position(|value| *value != 0);
        let Some(col) = pivot else {
            seen_zero = true;
            continue;
        };
        let value = matrix.data[row][col];
        if seen_zero || value <= 0 || previous.is_some_and(|prior| prior >= col) {
            return Err(Error::InvalidCertificate);
        }
        for above in 0..row {
            if matrix.data[above][col] < 0 || matrix.data[above][col] >= value {
                return Err(Error::InvalidCertificate);
            }
        }
        previous = Some(col);
    }
    Ok(())
}
impl SmithCertificate {
    /// Recheck source, integer product, unimodularity and canonical Smith shape.
    ///
    /// # Errors
    /// Returns source/identity/shape refusal, checked arithmetic decline or quota exhaustion.
    pub fn verify(&self, expected: &Matrix, budget: &mut NormalformBudget) -> Result<()> {
        bind_source(expected, &self.source, budget)?;
        let rows = self.source.rows;
        let cols = self.source.cols;
        if (self.left.rows, self.left.cols) != (rows, rows)
            || (self.right.rows, self.right.cols) != (cols, cols)
            || (self.diagonal.rows, self.diagonal.cols) != (rows, cols)
        {
            return Err(Error::InvalidCertificate);
        }
        let first = multiply(&self.left, &self.source, budget)?;
        let product = multiply(&first, &self.right, budget)?;
        product_matches(&product, &self.diagonal, budget)?;
        unimodular(&self.left, budget)?;
        unimodular(&self.right, budget)?;
        smith_shape(&self.diagonal, budget)?;
        Ok(())
    }
}
impl HermiteCertificate {
    /// Recheck source, integer product, unimodularity and canonical Hermite shape.
    ///
    /// # Errors
    /// Returns source/identity/shape refusal, checked arithmetic decline or quota exhaustion.
    pub fn verify(&self, expected: &Matrix, budget: &mut NormalformBudget) -> Result<()> {
        bind_source(expected, &self.source, budget)?;
        let rows = self.source.rows;
        if (self.left.rows, self.left.cols) != (rows, rows)
            || (self.hermite.rows, self.hermite.cols) != (rows, self.source.cols)
        {
            return Err(Error::InvalidCertificate);
        }
        let product = multiply(&self.left, &self.source, budget)?;
        product_matches(&product, &self.hermite, budget)?;
        unimodular(&self.left, budget)?;
        hermite_shape(&self.hermite, budget)?;
        Ok(())
    }
}
/// Produce and independently recheck an admitted machine-integer Smith form.
///
/// # Errors
/// Returns input/representation refusal, exhausted shared allowance or failed replay.
pub fn smith_normal_form(
    source: &Matrix,
    budget: &mut NormalformBudget,
) -> Result<SmithCertificate> {
    let certificate = search::smith(source, budget)?;
    certificate.verify(source, budget)?;
    Ok(certificate)
}
/// Produce and independently recheck an admitted row-style integer Hermite form.
///
/// # Errors
/// Returns input/representation refusal, exhausted shared allowance or failed replay.
pub fn hermite_normal_form(
    source: &Matrix,
    budget: &mut NormalformBudget,
) -> Result<HermiteCertificate> {
    let certificate = search::hermite(source, budget)?;
    certificate.verify(source, budget)?;
    Ok(certificate)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::normalforms_admitted::NormalformLimits;
    fn budget() -> NormalformBudget {
        NormalformBudget::new(NormalformLimits::default())
    }
    fn matrix(rows: usize, cols: usize, entries: &[i128]) -> Matrix {
        Matrix::new(
            rows,
            cols,
            entries.iter().copied().map(crate::CasExpr::int).collect(),
        )
        .unwrap()
    }
    fn square() -> Matrix {
        matrix(2, 2, &[4, 6, 2, 8])
    }
    fn total(first: NormalformUsage, second: NormalformUsage) -> NormalformUsage {
        NormalformUsage {
            work: first.work + second.work,
            coefficients: first.coefficients + second.coefficients,
            storage_bytes: first.storage_bytes + second.storage_bytes,
            iterations: first.iterations + second.iterations,
        }
    }
    #[test]
    fn product_equality_is_an_independent_matrix_question() {
        let first = budget().read_matrix(&square()).unwrap();
        let second = budget().read_matrix(&matrix(2, 2, &[4, 6, 2, 9])).unwrap();
        assert_eq!(
            product_matches(&first, &second, &mut budget()),
            Err(Error::InvalidCertificate)
        );
        product_matches(&first, &first, &mut budget()).unwrap();
    }

    #[test]
    fn square_forms_have_explicit_invariants_and_replay() {
        let source = square();
        let smith = smith_normal_form(&source, &mut budget()).unwrap();
        assert_eq!(smith.diagonal.data(), &[vec![2, 0], vec![0, 10]]);
        smith.verify(&source, &mut budget()).unwrap();
        let hermite = hermite_normal_form(&source, &mut budget()).unwrap();
        assert_eq!(hermite.hermite.data(), &[vec![2, 8], vec![0, 10]]);
        hermite.verify(&source, &mut budget()).unwrap();
    }
    #[test]
    fn rectangular_and_rank_deficient_forms_keep_their_scope() {
        let rectangular = matrix(2, 3, &[2, 4, 4, 6, 6, 12]);
        let smith = smith_normal_form(&rectangular, &mut budget()).unwrap();
        assert_eq!(smith.diagonal.data(), &[vec![2, 0, 0], vec![0, 6, 0]]);
        let deficient = matrix(2, 2, &[-2, -4, 4, 8]);
        let smith = smith_normal_form(&deficient, &mut budget()).unwrap();
        assert_eq!(smith.diagonal.data(), &[vec![2, 0], vec![0, 0]]);
        hermite_normal_form(&deficient, &mut budget()).unwrap();
    }
    #[test]
    fn empty_axes_survive_production_and_full_replay() {
        for (rows, cols) in [(0, 0), (0, 3), (3, 0)] {
            let source = matrix(rows, cols, &[]);
            let smith = smith_normal_form(&source, &mut budget()).unwrap();
            assert_eq!((smith.diagonal.rows(), smith.diagonal.cols()), (rows, cols));
            smith.verify(&source, &mut budget()).unwrap();
            let hermite = hermite_normal_form(&source, &mut budget()).unwrap();
            assert_eq!(
                (hermite.hermite.rows(), hermite.hermite.cols()),
                (rows, cols)
            );
            hermite.verify(&source, &mut budget()).unwrap();
        }
    }
    #[test]
    fn unchanged_genuine_receipts_bind_the_complete_expected_source() {
        let source = square();
        let other = matrix(2, 2, &[4, 6, 2, 9]);
        let smith = smith_normal_form(&source, &mut budget()).unwrap();
        assert_eq!(
            smith.verify(&other, &mut budget()),
            Err(Error::SourceMismatch)
        );
        smith.verify(&source, &mut budget()).unwrap();
        let hermite = hermite_normal_form(&source, &mut budget()).unwrap();
        assert_eq!(
            hermite.verify(&other, &mut budget()),
            Err(Error::SourceMismatch)
        );
        hermite.verify(&source, &mut budget()).unwrap();
    }
    #[test]
    fn successive_producers_share_the_retained_cell_allowance() {
        let source = square();
        let mut measured = budget();
        smith_normal_form(&source, &mut measured).unwrap();
        let mut shared = NormalformBudget::new(NormalformLimits {
            coefficients: measured.usage().coefficients,
            ..NormalformLimits::default()
        });
        smith_normal_form(&source, &mut shared).unwrap();
        assert!(matches!(
            hermite_normal_form(&source, &mut shared),
            Err(Error::Limit(Limit::Coefficients))
        ));
        hermite_normal_form(&source, &mut budget()).unwrap();
    }
    #[test]
    fn genuine_replay_refuses_zero_work_with_a_positive_control() {
        let source = square();
        let smith = smith_normal_form(&source, &mut budget()).unwrap();
        let mut zero = NormalformBudget::new(NormalformLimits {
            work: 0,
            ..NormalformLimits::default()
        });
        assert_eq!(
            smith.verify(&source, &mut zero),
            Err(Error::Limit(Limit::Work))
        );
        smith.verify(&source, &mut budget()).unwrap();
    }
    #[test]
    fn publication_includes_independently_measured_replay_for_both_producers() {
        let source = square();
        let mut search_budget = budget();
        let raw = search::smith(&source, &mut search_budget).unwrap();
        let mut replay = budget();
        raw.verify(&source, &mut replay).unwrap();
        let mut published = budget();
        smith_normal_form(&source, &mut published).unwrap();
        assert_eq!(
            published.usage(),
            total(search_budget.usage(), replay.usage())
        );
        let mut search_budget = budget();
        let raw = search::hermite(&source, &mut search_budget).unwrap();
        let mut replay = budget();
        raw.verify(&source, &mut replay).unwrap();
        let mut published = budget();
        hermite_normal_form(&source, &mut published).unwrap();
        assert_eq!(
            published.usage(),
            total(search_budget.usage(), replay.usage())
        );
    }
    #[test]
    fn smith_shape_is_an_independent_ordinary_matrix_question() {
        for entries in [[2, 0, 0, 3], [0, 0, 0, 1], [-1, 0, 0, 2], [1, 1, 0, 1]] {
            let input = budget().read_matrix(&matrix(2, 2, &entries)).unwrap();
            assert_eq!(
                smith_shape(&input, &mut budget()),
                Err(Error::InvalidCertificate)
            );
        }
        let input = budget().read_matrix(&matrix(2, 2, &[2, 0, 0, 4])).unwrap();
        smith_shape(&input, &mut budget()).unwrap();
    }
    #[test]
    fn hermite_shape_is_an_independent_ordinary_matrix_question() {
        for entries in [[0, 1, 1, 0], [2, 5, 0, 3], [-1, 0, 0, 2], [0, 0, 0, 1]] {
            let input = budget().read_matrix(&matrix(2, 2, &entries)).unwrap();
            assert_eq!(
                hermite_shape(&input, &mut budget()),
                Err(Error::InvalidCertificate)
            );
        }
        let input = budget().read_matrix(&matrix(2, 2, &[2, 1, 0, 3])).unwrap();
        hermite_shape(&input, &mut budget()).unwrap();
    }
    #[test]
    fn unimodularity_is_checked_as_an_integer_determinant_question() {
        let nonunit = budget().read_matrix(&matrix(2, 2, &[2, 0, 0, 1])).unwrap();
        assert_eq!(
            unimodular(&nonunit, &mut budget()),
            Err(Error::InvalidCertificate)
        );
        let unit = budget().read_matrix(&matrix(2, 2, &[0, 1, 1, 0])).unwrap();
        unimodular(&unit, &mut budget()).unwrap();
    }
    #[test]
    fn search_iterations_are_admitted_before_refinement() {
        let source = matrix(2, 2, &[2, 0, 0, 4]);
        let mut zero = NormalformBudget::new(NormalformLimits {
            iterations: 0,
            ..NormalformLimits::default()
        });
        assert!(matches!(
            search::smith(&source, &mut zero),
            Err(Error::Limit(Limit::Iterations))
        ));
        search::smith(&source, &mut budget()).unwrap();
        smith_normal_form(&source, &mut budget()).unwrap();
    }
    #[test]
    fn copying_admits_the_actual_numeric_grid_before_allocation() {
        let input = budget().read_matrix(&square()).unwrap();
        let mut starved = NormalformBudget::new(NormalformLimits {
            coefficients: 3,
            ..NormalformLimits::default()
        });
        assert_eq!(
            copy(&input, &mut starved),
            Err(Error::Limit(Limit::Coefficients))
        );
        assert_eq!(copy(&input, &mut budget()).unwrap(), input);
    }
}
