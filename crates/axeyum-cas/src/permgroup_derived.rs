//! Admitted exact commutator subgroup construction and independent replay.
use super::{
    BTreeMap, DerivedSubgroupCertificate, DerivedSubgroupFailure, GroupBudget, GroupBuildError,
    GroupCheckError, GroupEnumerationError, GroupLimit, OrderCertificate, Permutation,
    PermutationGroup, enumerate, enumerate_group_admitted,
};

/// Why admitted derived-subgroup production or checking declined.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DerivedError {
    /// The shared cumulative native allowance was exhausted.
    Limit(GroupLimit),
    /// Exact enumeration exceeds the caller's element ceiling.
    ElementLimit,
    /// Source and result actions have different dimensions.
    DegreeMismatch,
    /// Admitted subgroup construction declined.
    Source(GroupBuildError),
    /// A mathematical receipt obligation failed.
    Invalid(DerivedSubgroupFailure),
    /// Enumeration disagreed with a complete certified order.
    EnumerationMismatch,
}
impl From<GroupLimit> for DerivedError {
    fn from(value: GroupLimit) -> Self {
        Self::Limit(value)
    }
}
impl From<GroupBuildError> for DerivedError {
    fn from(value: GroupBuildError) -> Self {
        match value {
            GroupBuildError::Limit(limit) => Self::Limit(limit),
            GroupBuildError::DegreeMismatch => Self::DegreeMismatch,
            other => Self::Source(other),
        }
    }
}
impl From<GroupEnumerationError> for DerivedError {
    fn from(value: GroupEnumerationError) -> Self {
        match value {
            GroupEnumerationError::Limit(limit) => Self::Limit(limit),
            GroupEnumerationError::ElementLimit => Self::ElementLimit,
            GroupEnumerationError::DegreeMismatch => Self::DegreeMismatch,
        }
    }
}
fn same_action(left: usize, right: usize) -> Result<(), DerivedError> {
    if left != right {
        return Err(DerivedError::DegreeMismatch);
    }
    Ok(())
}
fn cardinality(actual: usize, order: u128) -> Result<(), DerivedError> {
    if actual as u128 != order {
        return Err(DerivedError::EnumerationMismatch);
    }
    Ok(())
}
fn exact_set(expected: &[Permutation], claimed: &[Permutation]) -> Result<(), DerivedError> {
    if expected != claimed {
        return Err(DerivedError::Invalid(DerivedSubgroupFailure::SetMismatch));
    }
    Ok(())
}
fn order_check(
    order: &OrderCertificate,
    failure: DerivedSubgroupFailure,
    budget: &mut GroupBudget,
) -> Result<(), DerivedError> {
    order.verify_admitted(budget).map_err(|error| match error {
        GroupCheckError::Limit(limit) => DerivedError::Limit(limit),
        GroupCheckError::Invalid(_) => DerivedError::Invalid(failure),
    })
}
// All ordered-pair commutators generate [G,G]. Retain only distinct images,
// while charging every attempted product, inverse, lookup and retained entry.
fn commutators(
    elements: &[Permutation],
    degree: usize,
    budget: &mut GroupBudget,
) -> Result<Vec<Permutation>, DerivedError> {
    budget.degree(degree)?;
    budget.tick(elements.len())?;
    for element in elements {
        same_action(degree, element.len())?;
    }
    budget.nodes(elements.len())?;
    let mut inverses = Vec::with_capacity(elements.len());
    for element in elements {
        inverses.push(budget.inverse(element)?);
    }
    let mut unique = BTreeMap::new();
    for (g, gi) in elements.iter().zip(&inverses) {
        for (h, hi) in elements.iter().zip(&inverses) {
            budget.tick(1)?;
            let gh = budget.compose(g, h)?;
            let hgh = budget.compose(hi, &gh)?;
            let commutator = budget.compose(gi, &hgh)?;
            let key = enumerate::key(&commutator, degree, budget)?;
            enumerate::lookup_work(degree, unique.len(), budget)?;
            if let std::collections::btree_map::Entry::Vacant(entry) = unique.entry(key) {
                budget.nodes(1)?;
                entry.insert(commutator);
            }
        }
    }
    budget.nodes(unique.len())?;
    Ok(unique.into_values().collect())
}
impl PermutationGroup {
    /// Construct the exact derived subgroup with cumulative native admission.
    /// Every ordered pair is considered, but duplicate commutators are not retained.
    /// Both complete receipt copies and subgroup construction share `budget`.
    ///
    /// # Errors
    /// Returns element/resource refusal or inconsistent native construction.
    pub fn derived_subgroup_admitted(
        &self,
        max_elements: usize,
        budget: &mut GroupBudget,
    ) -> Result<(Self, DerivedSubgroupCertificate), DerivedError> {
        if self.order() > max_elements as u128 {
            return Err(DerivedError::ElementLimit);
        }
        let elements =
            enumerate_group_admitted(self.generators(), self.degree(), max_elements, budget)?;
        cardinality(elements.len(), self.order())?;
        let generators = commutators(&elements, self.degree(), budget)?;
        let derived = Self::from_generators_admitted(generators, self.degree(), budget)?;
        let receipt = DerivedSubgroupCertificate {
            group_order: budget.clone_order(self.order_certificate())?,
            derived_order: budget.clone_order(derived.order_certificate())?,
        };
        Ok((derived, receipt))
    }
}
impl DerivedSubgroupCertificate {
    /// Independently check both orders and recompute the exact commutator closure.
    /// The caller's element ceiling applies to each exact finite enumeration.
    ///
    /// # Errors
    /// Returns action mismatch, failed evidence, or cumulative resource refusal.
    pub fn verify_admitted(
        &self,
        max_elements: usize,
        budget: &mut GroupBudget,
    ) -> Result<(), DerivedError> {
        same_action(self.group_order.degree, self.derived_order.degree)?;
        order_check(
            &self.group_order,
            DerivedSubgroupFailure::GroupCertificateInvalid,
            budget,
        )?;
        order_check(
            &self.derived_order,
            DerivedSubgroupFailure::DerivedCertificateInvalid,
            budget,
        )?;
        if self.group_order.claimed_order > max_elements as u128
            || self.derived_order.claimed_order > max_elements as u128
        {
            return Err(DerivedError::ElementLimit);
        }
        let degree = self.group_order.degree;
        let ambient = enumerate_group_admitted(
            &self.group_order.original_generators,
            degree,
            max_elements,
            budget,
        )?;
        cardinality(ambient.len(), self.group_order.claimed_order)?;
        let generators = commutators(&ambient, degree, budget)?;
        let expected = enumerate_group_admitted(&generators, degree, max_elements, budget)?;
        let claimed = enumerate_group_admitted(
            &self.derived_order.original_generators,
            degree,
            max_elements,
            budget,
        )?;
        cardinality(claimed.len(), self.derived_order.claimed_order)?;
        budget.tick(expected.len())?;
        budget.tick(claimed.len())?;
        for element in expected.iter().chain(&claimed) {
            budget.tick(element.len())?;
        }
        exact_set(&expected, &claimed)
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use crate::permgroup::GroupLimits;
    fn budget() -> GroupBudget {
        GroupBudget::new(GroupLimits::default())
    }
    fn symmetric(n: usize) -> PermutationGroup {
        let generators = if n < 2 {
            vec![]
        } else {
            vec![
                Permutation::from_cycles(&[(0..n).collect()], n).unwrap(),
                Permutation::from_cycles(&[vec![0, 1]], n).unwrap(),
            ]
        };
        PermutationGroup::from_generators(generators, n).unwrap()
    }
    #[test]
    fn genuine_derived_groups_match_legacy_and_replay() {
        for n in 0..=4 {
            let group = symmetric(n);
            let (derived, receipt) = group.derived_subgroup_admitted(24, &mut budget()).unwrap();
            assert_eq!(
                derived.order(),
                match n {
                    0..=2 => 1,
                    3 => 3,
                    _ => 12,
                }
            );
            assert_eq!(derived.order(), group.derived_subgroup().unwrap().0.order());
            receipt.verify_admitted(24, &mut budget()).unwrap();
            receipt.verify().unwrap();
        }
    }
    #[test]
    fn element_ceiling_and_shared_work_are_enforced() {
        let group = symmetric(3);
        assert_eq!(
            group
                .derived_subgroup_admitted(5, &mut budget())
                .unwrap_err(),
            DerivedError::ElementLimit
        );
        let (_, receipt) = group.derived_subgroup_admitted(6, &mut budget()).unwrap();
        assert_eq!(
            receipt.verify_admitted(5, &mut budget()),
            Err(DerivedError::ElementLimit)
        );
        let limits = GroupLimits {
            max_work: 0,
            ..GroupLimits::default()
        };
        assert_eq!(
            group
                .derived_subgroup_admitted(6, &mut GroupBudget::new(limits))
                .unwrap_err(),
            DerivedError::Limit(GroupLimit::Work)
        );
        assert_eq!(
            receipt.verify_admitted(6, &mut GroupBudget::new(limits)),
            Err(DerivedError::Limit(GroupLimit::Work))
        );
    }
    #[test]
    fn ordinary_action_cardinality_and_set_predicates_discriminate() {
        assert_eq!(same_action(3, 4), Err(DerivedError::DegreeMismatch));
        assert_eq!(same_action(3, 3), Ok(()));
        assert_eq!(cardinality(3, 4), Err(DerivedError::EnumerationMismatch));
        assert_eq!(cardinality(3, 3), Ok(()));
        let identity = vec![Permutation::identity(3)];
        let transposition = vec![Permutation::from_cycles(&[vec![0, 1]], 3).unwrap()];
        assert_eq!(exact_set(&identity, &identity), Ok(()));
        assert_eq!(
            exact_set(&identity, &transposition),
            Err(DerivedError::Invalid(DerivedSubgroupFailure::SetMismatch))
        );
    }
    #[test]
    fn commutator_storage_is_admitted_and_deduplicated() {
        let group = symmetric(3);
        let elements = enumerate_group_admitted(group.generators(), 3, 6, &mut budget()).unwrap();
        let unique = commutators(&elements, 3, &mut budget()).unwrap();
        assert_eq!(unique.len(), 3);
        let limits = GroupLimits {
            max_nodes: 0,
            ..GroupLimits::default()
        };
        assert_eq!(
            commutators(&elements, 3, &mut GroupBudget::new(limits)),
            Err(DerivedError::Limit(GroupLimit::Nodes))
        );
    }
}
