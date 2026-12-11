//! Admitted finite-field arithmetic prerequisites for matrix-group actions.
//! ADR-4500: nominal cumulative work and byte estimates, not heap/time quotas.
#[path = "matgroup_points_admitted.rs"]
mod points;
pub use points::action_points_admitted;

#[path = "matgroup_action_admitted.rs"]
mod action;
pub use action::{
    MatrixActionError, matrix_action_admitted, verify_matrix_action_and_order_admitted,
};

use crate::ntheory::{DETERMINISTIC_PRIME_LIMIT, is_prime, mul_mod};
use crate::permgroup::{GroupBudget, GroupLimit, GroupLimits, GroupUsage};

/// Matrix-specific request ceilings; downstream group work uses `GroupLimits`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MatrixLimits {
    /// Maximum square matrix dimension, checked before row traversal.
    pub max_dimension: u64,
    /// Cumulative nominal matrix and arithmetic workspace bytes.
    pub max_bytes: u64,
}
impl Default for MatrixLimits {
    fn default() -> Self {
        Self {
            max_dimension: 64,
            max_bytes: 32 * 1024 * 1024,
        }
    }
}
/// Matrix-specific cumulative usage. Temporaries do not refund admission.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MatrixUsage {
    /// Nominal storage/workspace bytes admitted so far.
    pub bytes: u64,
}
/// Invalid matrix, unavailable field evidence or admission refusal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MatrixError {
    /// The modulus is below two or the exact-domain predicate finds composite.
    InvalidPrime,
    /// This modulus needs exact evidence beyond the deterministic predicate.
    ExactPrimeEvidenceRequired,
    /// The matrix is not square.
    DimensionMismatch,
    /// A group action requires a positive dimension.
    InvalidDimension,
    /// An entry is outside the canonical residue interval.
    EntryOutOfRange,
    /// The dimension exceeds the caller's profile.
    DimensionLimit,
    /// Nominal cumulative byte admission is exhausted.
    ByteLimit,
    /// A checked size or target-addressability bound failed.
    AddressSpace,
    /// The shared downstream group allowance refused work.
    Group(GroupLimit),
}
impl From<GroupLimit> for MatrixError {
    fn from(value: GroupLimit) -> Self {
        Self::Group(value)
    }
}
/// A reusable caller-owned allowance shared by matrix and permutation phases.
#[derive(Clone, Debug)]
pub struct MatrixBudget {
    limits: MatrixLimits,
    usage: MatrixUsage,
    group: GroupBudget,
}
impl MatrixBudget {
    /// Start a request; caller-owned input storage is not an allocator quota.
    #[must_use]
    pub fn new(limits: MatrixLimits, group_limits: GroupLimits) -> Self {
        Self {
            limits,
            usage: MatrixUsage::default(),
            group: GroupBudget::new(group_limits),
        }
    }
    /// Matrix-specific usage, including admitted temporaries.
    #[must_use]
    pub fn usage(&self) -> MatrixUsage {
        self.usage
    }
    /// Shared work and downstream permutation usage.
    #[must_use]
    pub fn group_usage(&self) -> GroupUsage {
        self.group.usage()
    }
    /// Continue downstream construction/checking with the same allowance.
    pub fn group_mut(&mut self) -> &mut GroupBudget {
        &mut self.group
    }
    fn work(&mut self, work: u64) -> Result<(), MatrixError> {
        self.group.external_work(work)?;
        Ok(())
    }
    fn bytes(&mut self, bytes: u64) -> Result<(), MatrixError> {
        let next = self
            .usage
            .bytes
            .checked_add(bytes)
            .ok_or(MatrixError::AddressSpace)?;
        if next > self.limits.max_bytes {
            return Err(MatrixError::ByteLimit);
        }
        if next > isize::MAX as u64 {
            return Err(MatrixError::AddressSpace);
        }
        self.usage.bytes = next;
        Ok(())
    }
}
fn bit_length(value: u128) -> u64 {
    u64::from(128 - value.leading_zeros())
}

fn prime(p: i128, budget: &mut MatrixBudget) -> Result<u128, MatrixError> {
    budget.work(1)?;
    if p < 2 {
        return Err(MatrixError::InvalidPrime);
    }
    if p >= DETERMINISTIC_PRIME_LIMIT {
        return Err(MatrixError::ExactPrimeEvidenceRequired);
    }
    let bits = bit_length(p.unsigned_abs());
    // Thirteen Miller--Rabin rounds. Each modular exponentiation retains at
    // most one residue per exponent bit in PlainModRing, with bounded-width
    // products/reductions. These are nominal pre-admission estimates, not
    // allocator or deadline promises.
    let span = bits + 1;
    budget.work(13 * span * span * span * 16)?;
    budget.bytes(13 * span * (256 + 16 * (2 * bits).div_ceil(8)))?;
    if !is_prime(p) {
        return Err(MatrixError::InvalidPrime);
    }
    Ok(p.unsigned_abs())
}
fn product(a: u128, b: u128, p: u128, budget: &mut MatrixBudget) -> Result<u128, MatrixError> {
    // The shared primitive accepts unreduced operands and requires nonzero
    // modulus below 2^127; all callers here have a validated positive i128 p.
    budget.work(8 * bit_length(p) + 1)?;
    Ok(mul_mod(a, b, p))
}
fn inverse(a: u128, p: u128, budget: &mut MatrixBudget) -> Result<u128, MatrixError> {
    // Nonzero field pivot: Fermat exponentiation avoids signed Euclid
    // coefficient intermediates. The fixed scalar workspace is on the stack.
    let (mut base, mut exponent, mut acc) = (a, p - 2, 1);
    while exponent != 0 {
        budget.work(1)?;
        if exponent & 1 != 0 {
            acc = product(acc, base, p, budget)?;
        }
        exponent >>= 1;
        if exponent != 0 {
            base = product(base, base, p, budget)?;
        }
    }
    Ok(acc)
}

/// Compute the exact determinant in the validated prime field under admission.
///
/// Zero is a valid singular determinant; the empty determinant is one. The
/// result is computed, with no proof receipt or kernel-admission claim.
///
/// # Errors
/// Returns typed invalid-input, exact-field-evidence or resource refusals.
pub fn determinant_mod_p_admitted(
    matrix: &[Vec<i128>],
    p: i128,
    budget: &mut MatrixBudget,
) -> Result<i128, MatrixError> {
    budget.work(1)?;
    let n = matrix.len();
    let n64 = u64::try_from(n).map_err(|_| MatrixError::AddressSpace)?;
    if n64 > budget.limits.max_dimension {
        return Err(MatrixError::DimensionLimit);
    }
    let modulus = prime(p, budget)?;
    for row in matrix {
        budget.work(1)?;
        if row.len() != n {
            return Err(MatrixError::DimensionMismatch);
        }
        for &entry in row {
            budget.work(1)?;
            if entry < 0 || entry >= p {
                return Err(MatrixError::EntryOutOfRange);
            }
        }
    }
    let cells = n64.checked_mul(n64).ok_or(MatrixError::AddressSpace)?;
    let bytes = cells
        .checked_mul(size_of::<i128>() as u64)
        .and_then(|b| {
            n64.checked_add(1)?
                .checked_mul(size_of::<Vec<i128>>() as u64)?
                .checked_add(b)
        })
        .and_then(|b| b.checked_mul(2))
        .ok_or(MatrixError::AddressSpace)?;
    // Actual scalar and row-header sizes, with capacity headroom, before clone.
    budget.bytes(bytes)?;
    budget.work(cells.checked_add(n64).ok_or(MatrixError::AddressSpace)?)?;
    let mut m = matrix.to_vec();
    let mut det = 1u128;
    for col in 0..n {
        let mut pivot = None;
        for (r, row) in m.iter().enumerate().skip(col) {
            budget.work(1)?;
            if row[col] != 0 {
                pivot = Some(r);
                break;
            }
        }
        let Some(pivot) = pivot else {
            return Ok(0);
        };
        if pivot != col {
            budget.work(1)?;
            m.swap(pivot, col);
            if det != 0 {
                det = modulus - det;
            }
        }
        let pivot_value = m[col][col].unsigned_abs();
        det = product(det, pivot_value, modulus, budget)?;
        let inv = inverse(pivot_value, modulus, budget)?;
        for row in col + 1..n {
            budget.work(1)?;
            let factor = product(m[row][col].unsigned_abs(), inv, modulus, budget)?;
            if factor == 0 {
                continue;
            }
            let (upper, lower) = m.split_at_mut(row);
            for (target, &pv) in lower[0].iter_mut().zip(&upper[col]).skip(col) {
                let delta = product(factor, pv.unsigned_abs(), modulus, budget)?;
                let value = target.unsigned_abs();
                let reduced = if value >= delta {
                    value - delta
                } else {
                    modulus - (delta - value)
                };
                *target = i128::try_from(reduced).map_err(|_| MatrixError::AddressSpace)?;
            }
        }
    }
    i128::try_from(det).map_err(|_| MatrixError::AddressSpace)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn budget() -> MatrixBudget {
        MatrixBudget::new(MatrixLimits::default(), GroupLimits::default())
    }
    #[test]
    fn ordinary_determinants_keep_sign_singularity_and_empty_convention() {
        assert_eq!(
            determinant_mod_p_admitted(&[vec![1, 2], vec![3, 4]], 7, &mut budget()),
            Ok(5)
        );
        assert_eq!(
            determinant_mod_p_admitted(&[vec![3, 4], vec![1, 2]], 7, &mut budget()),
            Ok(2)
        );
        assert_eq!(
            determinant_mod_p_admitted(&[vec![1, 2], vec![2, 4]], 7, &mut budget()),
            Ok(0)
        );
        assert_eq!(determinant_mod_p_admitted(&[], 7, &mut budget()), Ok(1));
    }
    #[test]
    fn field_evidence_and_input_errors_remain_distinct() {
        assert_eq!(
            determinant_mod_p_admitted(&[], 4, &mut budget()),
            Err(MatrixError::InvalidPrime)
        );
        assert_eq!(
            determinant_mod_p_admitted(&[], DETERMINISTIC_PRIME_LIMIT, &mut budget()),
            Err(MatrixError::ExactPrimeEvidenceRequired)
        );
        assert_eq!(
            determinant_mod_p_admitted(&[vec![1, 2]], 7, &mut budget()),
            Err(MatrixError::DimensionMismatch)
        );
        assert_eq!(
            determinant_mod_p_admitted(&[vec![-1]], 7, &mut budget()),
            Err(MatrixError::EntryOutOfRange)
        );
    }
    #[test]
    fn primality_work_is_shared_with_downstream_group_allowance() {
        let mut b = MatrixBudget::new(
            MatrixLimits::default(),
            GroupLimits {
                max_work: 2,
                ..GroupLimits::default()
            },
        );
        assert_eq!(
            determinant_mod_p_admitted(&[], 7, &mut b),
            Err(MatrixError::Group(GroupLimit::Work))
        );
        let mut admitted = budget();
        assert_eq!(determinant_mod_p_admitted(&[], 7, &mut admitted), Ok(1));
        assert!(admitted.group_mut().usage().work > 2);
    }
    #[test]
    fn matrix_copy_is_admitted_before_allocation() {
        // Fixed scalar case: the prime workspace and empty-copy admission fit;
        // the additional one-cell copy does not. Do not calibrate from usage.
        let limits = MatrixLimits {
            max_bytes: 10_656,
            ..MatrixLimits::default()
        };
        let mut positive = MatrixBudget::new(limits, GroupLimits::default());
        assert_eq!(determinant_mod_p_admitted(&[], 2, &mut positive), Ok(1));
        let mut b = MatrixBudget::new(limits, GroupLimits::default());
        assert_eq!(
            determinant_mod_p_admitted(&[vec![1]], 2, &mut b),
            Err(MatrixError::ByteLimit)
        );
        assert_eq!(b.usage().bytes, 10_608);
        assert_eq!(
            determinant_mod_p_admitted(&[vec![1]], 2, &mut budget()),
            Ok(1)
        );
    }
    #[test]
    fn modular_products_use_the_shared_unsigned_arithmetic() {
        let p = (1u128 << 70) + 47;
        assert_eq!(product(3, 5, p, &mut budget()), Ok(15));
        assert_eq!(product(p - 1, p - 1, p, &mut budget()), Ok(1));
    }
}
