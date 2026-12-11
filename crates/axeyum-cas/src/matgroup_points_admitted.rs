//! Canonical action points with counts and full output admission before growth.
use super::{MatrixBudget, MatrixError, prime};
use crate::matgroup::ActionKind;
use crate::permgroup::GroupLimit;

fn extend_count(current: u128, p: u128, increment: u128, limit: u128) -> Result<u128, MatrixError> {
    // Validated field p >= 2. Compare before multiplying, so a refusal does
    // not require forming p^n (or a target-width conversion of p).
    if increment > limit || current > (limit - increment) / p {
        return Err(MatrixError::Group(GroupLimit::Degree));
    }
    Ok(current * p + increment)
}
fn row(n: usize, n64: u64, budget: &mut MatrixBudget) -> Result<Vec<i128>, MatrixError> {
    budget.work(
        n64.checked_mul(2)
            .and_then(|v| v.checked_add(1))
            .ok_or(MatrixError::AddressSpace)?,
    )?;
    Ok(vec![0; n])
}
fn digits(out: &mut [i128], mut code: u128, p: u128) -> Result<(), MatrixError> {
    for slot in out.iter_mut().rev() {
        *slot = i128::try_from(code % p).map_err(|_| MatrixError::AddressSpace)?;
        code /= p;
    }
    Ok(())
}

/// Enumerate canonical nonzero vectors or projective lines in lexicographic order.
///
/// Projective lines are generated directly with first nonzero entry one; no
/// scan of all scalar multiples or sorted-set deduplication is needed. This
/// computes point data only, not a group action or a proof receipt.
///
/// # Errors
/// Invalid dimensions/field data, unavailable exact primality evidence, target
/// addressing or cumulative resource admission returns a typed refusal.
pub fn action_points_admitted(
    p: i128,
    n: usize,
    action: ActionKind,
    budget: &mut MatrixBudget,
) -> Result<Vec<Vec<i128>>, MatrixError> {
    budget.work(1)?;
    if n == 0 {
        return Err(MatrixError::InvalidDimension);
    }
    let n64 = u64::try_from(n).map_err(|_| MatrixError::AddressSpace)?;
    if n64 > budget.limits.max_dimension {
        return Err(MatrixError::DimensionLimit);
    }
    let modulus = prime(p, budget)?;
    let limit = u128::from(budget.group.external_degree_limit());
    let increment = match action {
        ActionKind::Vector => modulus - 1,
        ActionKind::Projective => 1,
    };
    let mut count = 0;
    for _ in 0..n {
        budget.work(1)?;
        count = extend_count(count, modulus, increment, limit)?;
    }
    let count64 = u64::try_from(count).map_err(|_| MatrixError::AddressSpace)?;
    let capacity = usize::try_from(count64).map_err(|_| MatrixError::AddressSpace)?;
    budget.group.external_degree(capacity)?;
    let bytes = count64
        .checked_mul(n64)
        .and_then(|v| v.checked_mul(size_of::<i128>() as u64))
        .and_then(|v| {
            count64
                .checked_add(1)?
                .checked_mul(size_of::<Vec<i128>>() as u64)?
                .checked_add(v)
        })
        .and_then(|v| v.checked_mul(2))
        .ok_or(MatrixError::AddressSpace)?;
    budget.bytes(bytes)?;
    let mut points = Vec::with_capacity(capacity);
    match action {
        ActionKind::Vector => {
            for code in 1..=count64 {
                let mut point = row(n, n64, budget)?;
                digits(&mut point, u128::from(code), modulus)?;
                points.push(point);
            }
        }
        ActionKind::Projective => {
            let mut block = 1u128;
            for head in (0..n).rev() {
                let block64 = u64::try_from(block).map_err(|_| MatrixError::AddressSpace)?;
                for code in 0..block64 {
                    let mut point = row(n, n64, budget)?;
                    point[head] = 1;
                    digits(&mut point[head + 1..], u128::from(code), modulus)?;
                    points.push(point);
                }
                if head != 0 {
                    block = block
                        .checked_mul(modulus)
                        .ok_or(MatrixError::AddressSpace)?;
                }
            }
        }
    }
    Ok(points)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::matgroup::{MatrixLimits, enumerate_points};
    use crate::ntheory::DETERMINISTIC_PRIME_LIMIT;
    use crate::permgroup::GroupLimits;
    fn budget() -> MatrixBudget {
        MatrixBudget::new(MatrixLimits::default(), GroupLimits::default())
    }
    #[test]
    fn ordinary_point_sets_match_independent_legacy_enumeration() {
        for p in [2, 3, 5] {
            for n in 1..=3 {
                for action in [ActionKind::Vector, ActionKind::Projective] {
                    assert_eq!(
                        action_points_admitted(p, n, action, &mut budget()).unwrap(),
                        enumerate_points(p, n, action).unwrap()
                    );
                }
            }
        }
    }
    #[test]
    fn projective_points_preserve_canonical_order_and_cardinality() {
        let points = action_points_admitted(3, 2, ActionKind::Projective, &mut budget()).unwrap();
        assert_eq!(points, vec![vec![0, 1], vec![1, 0], vec![1, 1], vec![1, 2]]);
        assert_eq!(
            action_points_admitted(3, 2, ActionKind::Vector, &mut budget())
                .unwrap()
                .len(),
            8
        );
    }
    #[test]
    fn degree_refusal_has_an_independent_positive_control() {
        assert_eq!(extend_count(0, 3, 1, 3), Ok(1));
        assert_eq!(
            extend_count(1, 3, 1, 3),
            Err(MatrixError::Group(GroupLimit::Degree))
        );
        let limits = GroupLimits {
            max_degree: 3,
            ..GroupLimits::default()
        };
        assert_eq!(
            action_points_admitted(
                2,
                2,
                ActionKind::Projective,
                &mut MatrixBudget::new(MatrixLimits::default(), limits)
            )
            .unwrap()
            .len(),
            3
        );
        assert_eq!(
            action_points_admitted(
                3,
                2,
                ActionKind::Projective,
                &mut MatrixBudget::new(MatrixLimits::default(), limits)
            ),
            Err(MatrixError::Group(GroupLimit::Degree))
        );
    }
    #[test]
    fn full_point_storage_is_admitted_before_output_allocation() {
        let limits = MatrixLimits {
            max_bytes: 10_900,
            ..MatrixLimits::default()
        };
        let mut positive = MatrixBudget::new(limits, GroupLimits::default());
        assert_eq!(
            action_points_admitted(3, 1, ActionKind::Projective, &mut positive).unwrap(),
            vec![vec![1]]
        );
        let mut refused = MatrixBudget::new(limits, GroupLimits::default());
        assert_eq!(
            action_points_admitted(3, 2, ActionKind::Projective, &mut refused),
            Err(MatrixError::ByteLimit)
        );
        assert_eq!(refused.usage().bytes, 10_608);
    }
    #[test]
    fn input_scope_and_unavailable_exact_field_evidence_are_distinct() {
        assert_eq!(
            action_points_admitted(3, 0, ActionKind::Vector, &mut budget()),
            Err(MatrixError::InvalidDimension)
        );
        assert_eq!(
            action_points_admitted(4, 1, ActionKind::Projective, &mut budget()),
            Err(MatrixError::InvalidPrime)
        );
        assert_eq!(
            action_points_admitted(
                DETERMINISTIC_PRIME_LIMIT,
                1,
                ActionKind::Projective,
                &mut budget()
            ),
            Err(MatrixError::ExactPrimeEvidenceRequired)
        );
    }
}
