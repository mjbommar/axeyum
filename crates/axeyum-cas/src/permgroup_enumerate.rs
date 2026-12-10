//! Admitted, canonical finite action closure without constructing a group order.
use super::{GroupBudget, GroupLimit};
use crate::Permutation;
use std::collections::BTreeMap;

/// Why explicit element enumeration could not complete.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GroupEnumerationError {
    /// Shared lifetime work or storage admission declined.
    Limit(GroupLimit),
    /// A source generator acts on a different degree.
    DegreeMismatch,
    /// Closure requires more elements than this call admits.
    ElementLimit,
}
impl From<GroupLimit> for GroupEnumerationError {
    fn from(limit: GroupLimit) -> Self {
        Self::Limit(limit)
    }
}
pub(super) fn key(
    permutation: &Permutation,
    degree: usize,
    budget: &mut GroupBudget,
) -> Result<Vec<usize>, GroupLimit> {
    budget.charge(degree.max(1) as u64, degree as u64, 0, 1)?;
    Ok((0..degree)
        .map(|point| permutation.apply(point).expect("validated action degree"))
        .collect())
}
pub(super) fn lookup_work(
    degree: usize,
    count: usize,
    budget: &mut GroupBudget,
) -> Result<(), GroupLimit> {
    // Logical key-comparison work, not a wall-clock or heap measurement.
    let depth = (usize::BITS - count.leading_zeros()) as usize + 1;
    budget.tick(degree.max(1).checked_mul(depth).ok_or(GroupLimit::Work)?)
}
/// Enumerate the exact generated group in lexicographic image order.
///
/// No group-order certificate or Schreier–Sims construction is needed. The
/// independent element ceiling and shared cumulative native budget must both
/// admit the operation. A refusal returns no partial group claim.
///
/// # Panics
/// Never panics: action degrees and retained element indices are validated
/// before the internal permutation and index operations.
///
/// # Errors
/// Returns incompatible action dimensions, element-ceiling exhaustion or native
/// work/storage refusal. Caller-owned source permutations are borrowed.
pub fn enumerate_group_admitted(
    generators: &[Permutation],
    degree: usize,
    max_elements: usize,
    budget: &mut GroupBudget,
) -> Result<Vec<Permutation>, GroupEnumerationError> {
    budget.degree(degree)?;
    budget.tick(generators.len())?;
    for generator in generators {
        if generator.len() != degree {
            return Err(GroupEnumerationError::DegreeMismatch);
        }
    }
    if max_elements == 0 {
        return Err(GroupEnumerationError::ElementLimit);
    }
    let identity = budget.identity(degree)?;
    let identity_key = key(&identity, degree, budget)?;
    budget.nodes(2)?;
    let mut index = BTreeMap::from([(identity_key, 0usize)]);
    let mut elements = vec![identity];
    let mut cursor = 0;
    while cursor < elements.len() {
        budget.tick(1)?;
        for generator in generators {
            let product = budget.compose(&elements[cursor], generator)?;
            let images = key(&product, degree, budget)?;
            lookup_work(degree, index.len(), budget)?;
            if index.contains_key(&images) {
                continue;
            }
            if elements.len() >= max_elements {
                return Err(GroupEnumerationError::ElementLimit);
            }
            lookup_work(degree, index.len(), budget)?;
            budget.nodes(2)?;
            index.insert(images, elements.len());
            elements.push(product);
        }
        cursor += 1;
    }
    // Move into canonical map order without permutation clones or allocating
    // image keys during a sort. Admit both descriptor vectors before growth.
    budget.nodes(elements.len())?;
    let mut slots: Vec<Option<Permutation>> = elements.into_iter().map(Some).collect();
    budget.nodes(slots.len())?;
    let mut result = Vec::with_capacity(slots.len());
    for position in index.into_values() {
        budget.tick(1)?;
        result.push(
            slots[position]
                .take()
                .expect("unique retained element index"),
        );
    }
    Ok(result)
}
#[cfg(test)]
mod tests {
    use super::*;
    use crate::permgroup::{GroupLimits, PermutationGroup};
    fn budget() -> GroupBudget {
        GroupBudget::new(GroupLimits::default())
    }
    fn symmetric_generators(n: usize) -> Vec<Permutation> {
        (1..n)
            .map(|i| Permutation::from_cycles(&[vec![i - 1, i]], n).unwrap())
            .collect()
    }
    fn images(p: &Permutation) -> Vec<usize> {
        (0..p.len()).map(|i| p.apply(i).unwrap()).collect()
    }
    #[test]
    fn complete_enumerations_match_native_orders_and_canonical_elements() {
        for n in 0..=5 {
            let source = symmetric_generators(n);
            let group = PermutationGroup::from_generators(source.clone(), n).unwrap();
            let elements = enumerate_group_admitted(&source, n, 120, &mut budget()).unwrap();
            assert_eq!(elements.len() as u128, group.order());
            assert!(elements.windows(2).all(|p| images(&p[0]) < images(&p[1])));
            for element in &elements {
                assert!(matches!(
                    group.contains(element),
                    super::super::MembershipCertificate::Member { .. }
                ));
            }
            let reversed: Vec<_> = source.iter().rev().cloned().collect();
            assert_eq!(
                enumerate_group_admitted(&reversed, n, 120, &mut budget()).unwrap(),
                elements
            );
        }
    }
    #[test]
    fn standalone_large_actions_do_not_need_order_construction() {
        let n = 129;
        let source = [Permutation::from_cycles(&[(0..n).collect()], n).unwrap()];
        let elements = enumerate_group_admitted(&source, n, n, &mut budget()).unwrap();
        assert_eq!(elements.len(), n);
        assert!(elements.windows(2).all(|p| images(&p[0]) < images(&p[1])));
        assert_eq!(
            enumerate_group_admitted(&[], 4096, 1, &mut budget()).unwrap(),
            vec![Permutation::identity(4096)]
        );
    }
    #[test]
    fn element_ceiling_declines_instead_of_publishing_a_prefix() {
        let source = symmetric_generators(3);
        assert_eq!(
            enumerate_group_admitted(&source, 3, 5, &mut budget()),
            Err(GroupEnumerationError::ElementLimit)
        );
        assert_eq!(
            enumerate_group_admitted(&[], 0, 0, &mut budget()),
            Err(GroupEnumerationError::ElementLimit)
        );
        assert_eq!(
            enumerate_group_admitted(&[], 0, 1, &mut budget()).unwrap(),
            vec![Permutation::identity(0)]
        );
    }
    #[test]
    fn action_dimensions_cover_degenerate_sources() {
        for n in 0..=3 {
            let source = [Permutation::identity(n + 1)];
            assert_eq!(
                enumerate_group_admitted(&source, n, 10, &mut budget()),
                Err(GroupEnumerationError::DegreeMismatch)
            );
            enumerate_group_admitted(&[Permutation::identity(n)], n, 1, &mut budget()).unwrap();
        }
    }
    #[test]
    fn native_profiles_charge_keys_and_retained_nodes_before_growth() {
        for (limits, expected) in [
            (
                GroupLimits {
                    max_work: 0,
                    ..GroupLimits::default()
                },
                GroupLimit::Work,
            ),
            (
                GroupLimits {
                    max_images: 2,
                    ..GroupLimits::default()
                },
                GroupLimit::Images,
            ),
            (
                GroupLimits {
                    max_nodes: 0,
                    ..GroupLimits::default()
                },
                GroupLimit::Nodes,
            ),
            (
                GroupLimits {
                    max_degree: 1,
                    ..GroupLimits::default()
                },
                GroupLimit::Degree,
            ),
        ] {
            assert_eq!(
                enumerate_group_admitted(&[], 2, 1, &mut GroupBudget::new(limits)),
                Err(GroupEnumerationError::Limit(expected))
            );
        }
        let mut measured = budget();
        enumerate_group_admitted(&[], 2, 1, &mut measured).unwrap();
        assert_eq!(measured.usage().images, 4);
        assert_eq!(measured.usage().word_codes, 0);
        let limits = GroupLimits {
            max_work: measured.usage().work,
            ..GroupLimits::default()
        };
        let mut shared = GroupBudget::new(limits);
        enumerate_group_admitted(&[], 2, 1, &mut shared).unwrap();
        assert_eq!(
            enumerate_group_admitted(&[], 2, 1, &mut shared),
            Err(GroupEnumerationError::Limit(GroupLimit::Work))
        );
        assert_eq!(shared.usage(), measured.usage());
    }
}
