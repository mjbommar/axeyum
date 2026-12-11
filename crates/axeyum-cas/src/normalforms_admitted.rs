//! Shared admission and machine-integer input for normal-form computations.
//!
//! Production and independent replay use the same cumulative allowance.
//! Native replay is not kernel admission. Logical counters are not hard
//! allocator or time limits; arithmetic refusals provide no partial claim.
use crate::{CasExpr, Matrix};
#[path = "normalforms_admitted_engine.rs"]
mod engine;
pub use engine::{
    HermiteCertificate, SmithCertificate, bind_source, hermite_normal_form, smith_normal_form,
};

/// Which cumulative allowance or representation bound refused admission.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NormalformLimit {
    /// Scalar operations and visits.
    Work,
    /// Numeric cells, including copies and temporaries.
    Coefficients,
    /// Nominal numeric payload and row/vector headers.
    Storage,
    /// Search iterations across all matrices in the request.
    Iterations,
    /// Dimensions or allocation sizes are not target-addressable.
    AddressSpace,
}
/// Refusal without a partial mathematical conclusion.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NormalformError {
    /// A shared allowance or target representation was exhausted.
    Limit(NormalformLimit),
    /// The machine path does not inspect promoted rational payloads.
    WideInput,
    /// An entry is symbolic or not an integer.
    NonInteger,
    /// Matrix metadata and entries disagree.
    InvalidShape,
    /// Checked exact arithmetic cannot represent an intermediate.
    Arithmetic,
    /// The carried source differs from the complete expected matrix.
    SourceMismatch,
    /// A source-bound identity, unimodularity or canonical shape check failed.
    InvalidCertificate,
}
impl From<NormalformLimit> for NormalformError {
    fn from(value: NormalformLimit) -> Self {
        Self::Limit(value)
    }
}
/// Request-wide limits, shared by conversion, production and replay callers.
#[derive(Clone, Copy, Debug)]
pub struct NormalformLimits {
    /// Cumulative visits and nominal scalar work.
    pub work: u64,
    /// Cumulative admitted numeric cells.
    pub coefficients: u64,
    /// Cumulative nominal bytes; dropping temporaries does not refund these.
    pub storage_bytes: u64,
    /// Cumulative search iterations.
    pub iterations: u64,
}
impl Default for NormalformLimits {
    fn default() -> Self {
        Self {
            work: 100_000_000,
            coefficients: 4_000_000,
            storage_bytes: 128 * 1024 * 1024,
            iterations: 100_000,
        }
    }
}
/// Advisory cumulative consumption, never a mathematical receipt.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NormalformUsage {
    /// Work reserved before execution.
    pub work: u64,
    /// Numeric cells reserved before allocation.
    pub coefficients: u64,
    /// Nominal payload/header bytes reserved before allocation.
    pub storage_bytes: u64,
    /// Iterations admitted before entering search steps.
    pub iterations: u64,
}
/// An immutable exact integer input with shape preserved even for empty axes.
/// No `Clone` implementation bypasses cumulative copy admission.
#[derive(Debug, PartialEq, Eq)]
pub struct IntegerMatrix {
    rows: usize,
    cols: usize,
    data: Vec<Vec<i128>>,
}
impl IntegerMatrix {
    /// Number of rows.
    #[must_use]
    pub fn rows(&self) -> usize {
        self.rows
    }
    /// Number of columns, retained when there are no rows.
    #[must_use]
    pub fn cols(&self) -> usize {
        self.cols
    }
    /// Borrow the rows without making an unadmitted copy.
    #[must_use]
    pub fn data(&self) -> &[Vec<i128>] {
        &self.data
    }
}
/// Caller-owned allowance; reusing it across phases never replenishes counters.
pub struct NormalformBudget {
    limits: NormalformLimits,
    used: NormalformUsage,
}
impl NormalformBudget {
    /// Start one request with explicit limits.
    #[must_use]
    pub fn new(limits: NormalformLimits) -> Self {
        Self {
            limits,
            used: NormalformUsage::default(),
        }
    }
    /// Observe consumption without resetting any allowance.
    #[must_use]
    pub fn usage(&self) -> NormalformUsage {
        self.used
    }
    fn reserve(&mut self, charge: NormalformUsage) -> Result<(), NormalformError> {
        let next = NormalformUsage {
            work: self
                .used
                .work
                .checked_add(charge.work)
                .ok_or(NormalformLimit::Work)?,
            coefficients: self
                .used
                .coefficients
                .checked_add(charge.coefficients)
                .ok_or(NormalformLimit::Coefficients)?,
            storage_bytes: self
                .used
                .storage_bytes
                .checked_add(charge.storage_bytes)
                .ok_or(NormalformLimit::Storage)?,
            iterations: self
                .used
                .iterations
                .checked_add(charge.iterations)
                .ok_or(NormalformLimit::Iterations)?,
        };
        if next.work > self.limits.work {
            return Err(NormalformLimit::Work.into());
        }
        if next.coefficients > self.limits.coefficients {
            return Err(NormalformLimit::Coefficients.into());
        }
        if next.storage_bytes > self.limits.storage_bytes {
            return Err(NormalformLimit::Storage.into());
        }
        if next.iterations > self.limits.iterations {
            return Err(NormalformLimit::Iterations.into());
        }
        self.used = next;
        Ok(())
    }
    /// Admit scalar work and binding payload before conversion or copying.
    ///
    /// # Errors
    /// Returns cumulative work/storage refusal, leaving counters unchanged.
    pub fn admit_conversion(
        &mut self,
        work: u64,
        storage_bytes: u64,
    ) -> Result<(), NormalformError> {
        self.reserve(NormalformUsage {
            work,
            storage_bytes,
            ..NormalformUsage::default()
        })
    }
    /// Admit a search iteration plus its nominal work before executing it.
    ///
    /// # Errors
    /// Returns cumulative iteration/work refusal, leaving counters unchanged.
    pub fn admit_iteration(&mut self, work: u64) -> Result<(), NormalformError> {
        self.reserve(NormalformUsage {
            work,
            iterations: 1,
            ..NormalformUsage::default()
        })
    }
    /// Admit one numeric grid and its row headers before allocating it.
    /// Nominal headers use 24 bytes per row and 40 per matrix, conservatively
    /// covering the current 32/64-bit vector and shape representation.
    ///
    /// # Errors
    /// Returns addressability or cumulative work/cell/storage refusal.
    pub fn admit_matrix(&mut self, rows: usize, cols: usize) -> Result<(), NormalformError> {
        let address = || NormalformError::Limit(NormalformLimit::AddressSpace);
        if rows > isize::MAX as usize || cols > isize::MAX as usize {
            return Err(address());
        }
        let cells = rows.checked_mul(cols).ok_or_else(address)?;
        let cell_bytes = cells.checked_mul(size_of::<i128>()).ok_or_else(address)?;
        let row_bytes = rows
            .checked_mul(size_of::<Vec<i128>>())
            .ok_or_else(address)?;
        if cell_bytes > isize::MAX as usize || row_bytes > isize::MAX as usize {
            return Err(address());
        }
        let rows = u64::try_from(rows).map_err(|_| address())?;
        let cols = u64::try_from(cols).map_err(|_| address())?;
        let cells = u64::try_from(cells).map_err(|_| address())?;
        let work = cells
            .checked_add(rows)
            .and_then(|n| n.checked_add(cols))
            .and_then(|n| n.checked_add(1))
            .ok_or_else(address)?;
        let storage_bytes = cells
            .checked_mul(16)
            .and_then(|n| {
                rows.checked_mul(24)
                    .and_then(|headers| n.checked_add(headers))
            })
            .and_then(|n| n.checked_add(40))
            .ok_or_else(address)?;
        self.reserve(NormalformUsage {
            work,
            coefficients: cells,
            storage_bytes,
            iterations: 0,
        })
    }
    /// Copy a native matrix into admitted machine-integer storage.
    /// The caller separately admits any prior construction of the source.
    /// Promoted payloads are refused before inspecting or converting them.
    ///
    /// # Errors
    /// Returns resource/addressability refusal, noninteger/wide input, or bad shape.
    /// Admission already consumed by a failed conversion is not refunded.
    pub fn read_matrix(&mut self, source: &Matrix) -> Result<IntegerMatrix, NormalformError> {
        self.admit_matrix(source.rows(), source.cols())?;
        let mut data = Vec::with_capacity(source.rows());
        for row in 0..source.rows() {
            let mut entries = Vec::with_capacity(source.cols());
            for col in 0..source.cols() {
                let CasExpr::Const(value) =
                    source.get(row, col).ok_or(NormalformError::InvalidShape)?
                else {
                    return Err(NormalformError::NonInteger);
                };
                if value.is_big() {
                    return Err(NormalformError::WideInput);
                }
                if value.checked_denominator() != Some(1) {
                    return Err(NormalformError::NonInteger);
                }
                entries.push(
                    value
                        .checked_numerator()
                        .ok_or(NormalformError::WideInput)?,
                );
            }
            data.push(entries);
        }
        Ok(IntegerMatrix {
            rows: source.rows(),
            cols: source.cols(),
            data,
        })
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use axeyum_ir::Rational;
    fn matrix() -> Matrix {
        Matrix::new(1, 2, vec![CasExpr::int(2), CasExpr::int(-3)]).unwrap()
    }
    #[test]
    fn repeated_input_copies_share_cell_admission_with_a_positive_control() {
        let limits = NormalformLimits {
            coefficients: 3,
            ..NormalformLimits::default()
        };
        let mut budget = NormalformBudget::new(limits);
        let first = budget.read_matrix(&matrix()).unwrap();
        assert_eq!(first.data(), &[vec![2, -3]]);
        let used = budget.usage();
        assert_eq!(
            budget.read_matrix(&matrix()),
            Err(NormalformLimit::Coefficients.into())
        );
        assert_eq!(budget.usage(), used);
        assert_eq!(
            NormalformBudget::new(NormalformLimits::default())
                .read_matrix(&matrix())
                .unwrap(),
            first
        );
    }
    #[test]
    fn payload_reservations_share_storage_and_reject_atomically() {
        let mut budget = NormalformBudget::new(NormalformLimits {
            storage_bytes: 5,
            ..NormalformLimits::default()
        });
        budget.admit_conversion(1, 4).unwrap();
        let used = budget.usage();
        assert_eq!(
            budget.admit_conversion(1, 2),
            Err(NormalformLimit::Storage.into())
        );
        assert_eq!(budget.usage(), used);
        budget.admit_conversion(1, 1).unwrap();
    }
    #[test]
    fn iteration_and_conversion_work_share_one_allowance() {
        let mut budget = NormalformBudget::new(NormalformLimits {
            work: 3,
            iterations: 2,
            ..NormalformLimits::default()
        });
        budget.admit_conversion(1, 0).unwrap();
        budget.admit_iteration(2).unwrap();
        let used = budget.usage();
        assert_eq!(budget.admit_iteration(1), Err(NormalformLimit::Work.into()));
        assert_eq!(budget.usage(), used);
        budget.admit_iteration(0).unwrap();
        assert_eq!(
            budget.admit_iteration(0),
            Err(NormalformLimit::Iterations.into())
        );
    }
    #[test]
    fn addressability_is_checked_without_constructing_the_grid() {
        let mut budget = NormalformBudget::new(NormalformLimits::default());
        assert_eq!(
            budget.admit_matrix(usize::MAX, 2),
            Err(NormalformLimit::AddressSpace.into())
        );
        assert_eq!(budget.usage(), NormalformUsage::default());
        budget.admit_matrix(1, 2).unwrap();
    }
    #[test]
    fn input_conversion_preserves_empty_axes_and_refuses_nonintegers() {
        let mut budget = NormalformBudget::new(NormalformLimits::default());
        for (rows, cols) in [(0, 3), (3, 0)] {
            let input = Matrix::new(rows, cols, vec![]).unwrap();
            let converted = budget.read_matrix(&input).unwrap();
            assert_eq!((converted.rows(), converted.cols()), (rows, cols));
        }
        let half = Matrix::new(1, 1, vec![CasExpr::Const(Rational::new(1, 2))]).unwrap();
        assert_eq!(budget.read_matrix(&half), Err(NormalformError::NonInteger));
        assert!(budget.read_matrix(&matrix()).is_ok());
    }
}
