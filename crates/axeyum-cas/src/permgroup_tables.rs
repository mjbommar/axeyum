//! Admitted finite group tables and coset partitions.
use super::{
    CayleyTableCertificate, CayleyTableFailure, CosetCertificate, CosetFailure, GroupBudget,
    GroupCheckError, GroupEnumerationError, GroupLimit, OrderCertificate, PermutationGroup,
    cayley_action_degree, enumerate, enumerate_group_admitted,
};
use crate::Permutation;
use std::collections::{BTreeMap, BTreeSet};

/// Why a bounded table or coset producer could not complete.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GroupTableBuildError {
    /// Native lifetime admission declined.
    Limit(GroupLimit),
    /// The explicit element ceiling was insufficient.
    ElementLimit,
    /// Source actions have incompatible dimensions.
    DegreeMismatch,
    /// The proposed subgroup is not contained in the ambient group.
    NotSubgroup,
    /// Independent enumeration disagreed with cached group bookkeeping.
    EnumerationMismatch,
}
impl From<GroupLimit> for GroupTableBuildError {
    fn from(limit: GroupLimit) -> Self {
        Self::Limit(limit)
    }
}
impl From<GroupEnumerationError> for GroupTableBuildError {
    fn from(error: GroupEnumerationError) -> Self {
        match error {
            GroupEnumerationError::Limit(l) => Self::Limit(l),
            GroupEnumerationError::ElementLimit => Self::ElementLimit,
            GroupEnumerationError::DegreeMismatch => Self::DegreeMismatch,
        }
    }
}
/// Bounded Cayley replay refusal or failed evidence obligation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CayleyCheckError {
    /// Shared native admission declined.
    Limit(GroupLimit),
    /// The explicit element ceiling was insufficient.
    ElementLimit,
    /// A mathematical or source obligation failed.
    Invalid(CayleyTableFailure),
}
impl From<GroupLimit> for CayleyCheckError {
    fn from(limit: GroupLimit) -> Self {
        Self::Limit(limit)
    }
}
impl From<CayleyTableFailure> for CayleyCheckError {
    fn from(failure: CayleyTableFailure) -> Self {
        Self::Invalid(failure)
    }
}
/// Bounded coset replay refusal or failed evidence obligation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CosetCheckError {
    /// Shared native admission declined.
    Limit(GroupLimit),
    /// The explicit element ceiling was insufficient.
    ElementLimit,
    /// A mathematical or source obligation failed.
    Invalid(CosetFailure),
}
impl From<GroupLimit> for CosetCheckError {
    fn from(limit: GroupLimit) -> Self {
        Self::Limit(limit)
    }
}
impl From<CosetFailure> for CosetCheckError {
    fn from(failure: CosetFailure) -> Self {
        Self::Invalid(failure)
    }
}
impl From<GroupEnumerationError> for CosetCheckError {
    fn from(error: GroupEnumerationError) -> Self {
        match error {
            GroupEnumerationError::Limit(l) => Self::Limit(l),
            GroupEnumerationError::ElementLimit => Self::ElementLimit,
            GroupEnumerationError::DegreeMismatch => Self::Invalid(CosetFailure::DegreeMismatch),
        }
    }
}
type Index = BTreeMap<Vec<usize>, usize>;
fn element_index(
    elements: &[Permutation],
    degree: usize,
    budget: &mut GroupBudget,
) -> Result<Index, CayleyCheckError> {
    budget.tick(elements.len())?;
    cayley_action_degree(elements, degree)?;
    budget.nodes(elements.len())?;
    budget.slots(elements.len())?;
    let mut index = BTreeMap::new();
    for (position, permutation) in elements.iter().enumerate() {
        let key = enumerate::key(permutation, degree, budget)?;
        enumerate::lookup_work(degree, index.len(), budget)?;
        let previous = index.insert(key, position);
        if previous.is_some() {
            return Err(CayleyTableFailure::DuplicateElements.into());
        }
    }
    Ok(index)
}
fn build_index(
    elements: &[Permutation],
    degree: usize,
    budget: &mut GroupBudget,
) -> Result<Index, GroupTableBuildError> {
    element_index(elements, degree, budget).map_err(|e| match e {
        CayleyCheckError::Limit(l) => GroupTableBuildError::Limit(l),
        _ => GroupTableBuildError::EnumerationMismatch,
    })
}
fn exact_entry(
    actual: usize,
    claimed: usize,
    i: usize,
    j: usize,
) -> Result<(), CayleyTableFailure> {
    if actual != claimed {
        return Err(CayleyTableFailure::WrongEntry { i, j });
    }
    Ok(())
}
fn cayley_order(c: &OrderCertificate, budget: &mut GroupBudget) -> Result<(), CayleyCheckError> {
    c.verify_admitted(budget).map_err(|e| match e {
        GroupCheckError::Limit(l) => CayleyCheckError::Limit(l),
        GroupCheckError::Invalid(_) => {
            CayleyCheckError::Invalid(CayleyTableFailure::GroupCertificateInvalid)
        }
    })
}
fn coset_order(
    c: &OrderCertificate,
    failure: CosetFailure,
    budget: &mut GroupBudget,
) -> Result<(), CosetCheckError> {
    c.verify_admitted(budget).map_err(|e| match e {
        GroupCheckError::Limit(l) => CosetCheckError::Limit(l),
        GroupCheckError::Invalid(_) => CosetCheckError::Invalid(failure),
    })
}
fn index_for_cosets(
    elements: &[Permutation],
    degree: usize,
    budget: &mut GroupBudget,
) -> Result<Index, CosetCheckError> {
    element_index(elements, degree, budget).map_err(|e| match e {
        CayleyCheckError::Limit(l) => CosetCheckError::Limit(l),
        _ => CosetCheckError::Invalid(CosetFailure::CosetsDoNotCoverGroup),
    })
}
fn retain_disjoint(
    covered: &mut BTreeSet<Vec<usize>>,
    key: Vec<usize>,
    degree: usize,
    budget: &mut GroupBudget,
) -> Result<(), CosetCheckError> {
    enumerate::lookup_work(degree, covered.len(), budget)?;
    budget.nodes(1)?;
    let inserted = covered.insert(key);
    if !inserted {
        return Err(CosetFailure::CosetsOverlap.into());
    }
    Ok(())
}
fn complete_cover(group: &Index, covered: &BTreeSet<Vec<usize>>) -> Result<(), CosetFailure> {
    if !group.keys().eq(covered.iter()) {
        return Err(CosetFailure::CosetsDoNotCoverGroup);
    }
    Ok(())
}
impl PermutationGroup {
    /// Produce a canonical multiplication table under an explicit element ceiling.
    ///
    /// # Errors
    /// Declines on resource/element limits or inconsistent native bookkeeping.
    pub fn cayley_table_admitted(
        &self,
        max_elements: usize,
        budget: &mut GroupBudget,
    ) -> Result<CayleyTableCertificate, GroupTableBuildError> {
        if self.order() > max_elements as u128 {
            return Err(GroupTableBuildError::ElementLimit);
        }
        let degree = self.degree();
        let elements = enumerate_group_admitted(self.generators(), degree, max_elements, budget)?;
        if elements.len() as u128 != self.order() {
            return Err(GroupTableBuildError::EnumerationMismatch);
        }
        let index = build_index(&elements, degree, budget)?;
        let n = elements.len();
        let cells = n.checked_mul(n).ok_or(GroupLimit::WordCodes)?;
        budget.nodes(n.checked_add(1).ok_or(GroupLimit::Nodes)?)?;
        budget.slots(cells)?;
        let mut table = Vec::with_capacity(n);
        for a in &elements {
            let mut row = Vec::with_capacity(n);
            for b in &elements {
                let product = budget.compose(a, b)?;
                let key = enumerate::key(&product, degree, budget)?;
                enumerate::lookup_work(degree, index.len(), budget)?;
                row.push(
                    *index
                        .get(&key)
                        .ok_or(GroupTableBuildError::EnumerationMismatch)?,
                );
            }
            table.push(row);
        }
        Ok(CayleyTableCertificate {
            group_order: budget.clone_order(self.order_certificate())?,
            elements,
            table,
        })
    }
    /// Produce left-coset representatives with shared enumeration/storage admission.
    ///
    /// # Errors
    /// Declines on limits, incompatible actions, non-containment or inconsistent bookkeeping.
    pub fn cosets_admitted(
        &self,
        subgroup: &Self,
        max_elements: usize,
        budget: &mut GroupBudget,
    ) -> Result<CosetCertificate, GroupTableBuildError> {
        if self.degree() != subgroup.degree() {
            return Err(GroupTableBuildError::DegreeMismatch);
        }
        if self.order() > max_elements as u128 || subgroup.order() > max_elements as u128 {
            return Err(GroupTableBuildError::ElementLimit);
        }
        let degree = self.degree();
        let elements = enumerate_group_admitted(self.generators(), degree, max_elements, budget)?;
        let h = enumerate_group_admitted(subgroup.generators(), degree, max_elements, budget)?;
        if elements.len() as u128 != self.order() || h.len() as u128 != subgroup.order() {
            return Err(GroupTableBuildError::EnumerationMismatch);
        }
        let mut remaining = build_index(&elements, degree, budget)?;
        for element in &h {
            let key = enumerate::key(element, degree, budget)?;
            enumerate::lookup_work(degree, remaining.len(), budget)?;
            if !remaining.contains_key(&key) {
                return Err(GroupTableBuildError::NotSubgroup);
            }
        }
        let mut representatives = Vec::new();
        while let Some(&position) = remaining.first_key_value().map(|(_, position)| position) {
            let representative = budget.clone_perm(
                elements
                    .get(position)
                    .ok_or(GroupTableBuildError::EnumerationMismatch)?,
            )?;
            for element in &h {
                let product = budget.compose(&representative, element)?;
                let key = enumerate::key(&product, degree, budget)?;
                enumerate::lookup_work(degree, remaining.len(), budget)?;
                if remaining.remove(&key).is_none() {
                    return Err(GroupTableBuildError::EnumerationMismatch);
                }
            }
            budget.nodes(1)?;
            representatives.push(representative);
        }
        Ok(CosetCertificate {
            group_order: budget.clone_order(self.order_certificate())?,
            subgroup_order: budget.clone_order(subgroup.order_certificate())?,
            representatives,
        })
    }
}
impl CayleyTableCertificate {
    /// Independently check source binding and every exact product under admission.
    /// Group laws follow from the identified finite group of permutations.
    ///
    /// # Errors
    /// Distinguishes resource/element refusal from failed certificate obligations.
    pub fn verify_admitted(
        &self,
        max_elements: usize,
        budget: &mut GroupBudget,
    ) -> Result<(), CayleyCheckError> {
        let n = self.elements.len();
        if n > max_elements {
            return Err(CayleyCheckError::ElementLimit);
        }
        cayley_order(&self.group_order, budget)?;
        let degree = self.group_order.degree;
        if n as u128 != self.group_order.claimed_order {
            return Err(CayleyTableFailure::ElementCountMismatch.into());
        }
        budget.tick(self.table.len())?;
        if self.table.len() != n || self.table.iter().any(|row| row.len() != n) {
            return Err(CayleyTableFailure::TableShapeMismatch.into());
        }
        let index = element_index(&self.elements, degree, budget)?;
        budget.tick(self.group_order.original_generators.len())?;
        for (generator, permutation) in self.group_order.original_generators.iter().enumerate() {
            let key = enumerate::key(permutation, degree, budget)?;
            enumerate::lookup_work(degree, index.len(), budget)?;
            if !index.contains_key(&key) {
                return Err(CayleyTableFailure::SourceGeneratorMissing { generator }.into());
            }
        }
        budget.slots(n.checked_mul(n).ok_or(GroupLimit::WordCodes)?)?;
        for (i, a) in self.elements.iter().enumerate() {
            for (j, b) in self.elements.iter().enumerate() {
                let product = budget.compose(a, b)?;
                let key = enumerate::key(&product, degree, budget)?;
                enumerate::lookup_work(degree, index.len(), budget)?;
                let actual = *index
                    .get(&key)
                    .ok_or(CayleyTableFailure::NotClosed { i, j })?;
                exact_entry(actual, self.table[i][j], i, j)?;
            }
        }
        Ok(())
    }
}
impl CosetCertificate {
    /// Independently recompute both source actions and check a disjoint exact cover.
    ///
    /// # Errors
    /// Distinguishes resource/element refusal from failed certificate obligations.
    pub fn verify_admitted(
        &self,
        max_elements: usize,
        budget: &mut GroupBudget,
    ) -> Result<(), CosetCheckError> {
        if self.group_order.claimed_order > max_elements as u128
            || self.subgroup_order.claimed_order > max_elements as u128
            || self.representatives.len() > max_elements
        {
            return Err(CosetCheckError::ElementLimit);
        }
        coset_order(
            &self.group_order,
            CosetFailure::GroupCertificateInvalid,
            budget,
        )?;
        coset_order(
            &self.subgroup_order,
            CosetFailure::SubgroupCertificateInvalid,
            budget,
        )?;
        let degree = self.group_order.degree;
        if self.subgroup_order.degree != degree {
            return Err(CosetFailure::DegreeMismatch.into());
        }
        budget.tick(self.representatives.len())?;
        if self.representatives.iter().any(|p| p.len() != degree) {
            return Err(CosetFailure::DegreeMismatch.into());
        }
        let g = enumerate_group_admitted(
            &self.group_order.original_generators,
            degree,
            max_elements,
            budget,
        )?;
        let h = enumerate_group_admitted(
            &self.subgroup_order.original_generators,
            degree,
            max_elements,
            budget,
        )?;
        if g.len() as u128 != self.group_order.claimed_order
            || h.len() as u128 != self.subgroup_order.claimed_order
        {
            return Err(CosetFailure::CosetsDoNotCoverGroup.into());
        }
        let index = index_for_cosets(&g, degree, budget)?;
        let mut covered = BTreeSet::new();
        for representative in &self.representatives {
            for element in &h {
                let product = budget.compose(representative, element)?;
                let key = enumerate::key(&product, degree, budget)?;
                retain_disjoint(&mut covered, key, degree, budget)?;
            }
        }
        let comparisons = index
            .len()
            .checked_add(covered.len())
            .and_then(|n| n.checked_mul(degree.max(1)))
            .ok_or(GroupLimit::Work)?;
        budget.tick(comparisons)?;
        complete_cover(&index, &covered)?;
        Ok(())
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
        let generators = (1..n)
            .map(|i| Permutation::from_cycles(&[vec![i - 1, i]], n).unwrap())
            .collect();
        PermutationGroup::from_generators(generators, n).unwrap()
    }
    fn fixing_zero(n: usize) -> PermutationGroup {
        let generators = (2..n)
            .map(|i| Permutation::from_cycles(&[vec![i - 1, i]], n).unwrap())
            .collect();
        PermutationGroup::from_generators(generators, n).unwrap()
    }
    #[test]
    fn native_cayley_receipts_match_legacy_tables_and_replay() {
        for n in 0..=5 {
            let group = symmetric(n);
            let certificate = group.cayley_table_admitted(120, &mut budget()).unwrap();
            assert_eq!(certificate, group.cayley_table().unwrap());
            certificate.verify().unwrap();
            certificate.verify_admitted(120, &mut budget()).unwrap();
        }
    }
    #[test]
    fn caller_element_ceiling_can_exceed_the_legacy_table_bound() {
        let n = 129;
        let group = PermutationGroup::from_generators(
            vec![Permutation::from_cycles(&[(0..n).collect()], n).unwrap()],
            n,
        )
        .unwrap();
        assert_eq!(
            group.cayley_table_admitted(120, &mut budget()),
            Err(GroupTableBuildError::ElementLimit)
        );
        let mut shared = budget();
        let certificate = group.cayley_table_admitted(n, &mut shared).unwrap();
        assert_eq!(certificate.elements.len(), n);
        assert_eq!(
            certificate.verify_admitted(120, &mut budget()),
            Err(CayleyCheckError::ElementLimit)
        );
        certificate.verify_admitted(n, &mut shared).unwrap();
    }
    #[test]
    fn native_coset_receipts_match_legacy_partitions_and_replay() {
        for n in 1..=4 {
            let group = symmetric(n);
            for subgroup in [
                fixing_zero(n),
                symmetric(n),
                PermutationGroup::from_generators(vec![], n).unwrap(),
            ] {
                let certificate = group.cosets_admitted(&subgroup, 24, &mut budget()).unwrap();
                assert_eq!(certificate, group.cosets(&subgroup).unwrap());
                assert_eq!(
                    certificate.representatives.len() as u128 * subgroup.order(),
                    group.order()
                );
                certificate.verify().unwrap();
                certificate.verify_admitted(24, &mut budget()).unwrap();
            }
        }
        let zero = symmetric(0);
        let receipt = zero.cosets_admitted(&zero, 1, &mut budget()).unwrap();
        receipt.verify_admitted(1, &mut budget()).unwrap();
    }
    #[test]
    fn ordinary_non_nested_actions_are_declined_before_receipt_publication() {
        let a = PermutationGroup::from_generators(
            vec![Permutation::from_cycles(&[vec![0, 1]], 3).unwrap()],
            3,
        )
        .unwrap();
        let b = PermutationGroup::from_generators(
            vec![Permutation::from_cycles(&[vec![1, 2]], 3).unwrap()],
            3,
        )
        .unwrap();
        assert_eq!(
            a.cosets_admitted(&b, 6, &mut budget()),
            Err(GroupTableBuildError::NotSubgroup)
        );
        assert_eq!(
            a.cosets_admitted(&symmetric(2), 6, &mut budget()),
            Err(GroupTableBuildError::DegreeMismatch)
        );
        assert_eq!(
            a.cosets_admitted(&a, 1, &mut budget()),
            Err(GroupTableBuildError::ElementLimit)
        );
    }
    #[test]
    fn native_table_storage_and_lifetime_profiles_are_admitted() {
        let zero = symmetric(0);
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
                    max_word_codes: 0,
                    ..GroupLimits::default()
                },
                GroupLimit::WordCodes,
            ),
            (
                GroupLimits {
                    max_word_codes: 1,
                    ..GroupLimits::default()
                },
                GroupLimit::WordCodes,
            ),
            (
                GroupLimits {
                    max_nodes: 0,
                    ..GroupLimits::default()
                },
                GroupLimit::Nodes,
            ),
        ] {
            assert_eq!(
                zero.cayley_table_admitted(1, &mut GroupBudget::new(limits)),
                Err(GroupTableBuildError::Limit(expected))
            );
        }
        let group = symmetric(3);
        let mut measured = budget();
        group.cayley_table_admitted(6, &mut measured).unwrap();
        let mut shared = GroupBudget::new(GroupLimits {
            max_work: measured.usage().work,
            ..GroupLimits::default()
        });
        let receipt = group.cayley_table_admitted(6, &mut shared).unwrap();
        assert_eq!(
            receipt.verify_admitted(6, &mut shared),
            Err(CayleyCheckError::Limit(GroupLimit::Work))
        );
    }
    #[test]
    fn cayley_replay_spends_the_source_order_check() {
        let receipt = symmetric(3)
            .cayley_table_admitted(6, &mut budget())
            .unwrap();
        let limits = GroupLimits {
            max_word_codes: 0,
            ..GroupLimits::default()
        };
        let mut expected = GroupBudget::new(limits);
        assert_eq!(
            receipt.group_order.verify_admitted(&mut expected),
            Err(GroupCheckError::Limit(GroupLimit::WordCodes))
        );
        let mut actual = GroupBudget::new(limits);
        assert_eq!(
            receipt.verify_admitted(6, &mut actual),
            Err(CayleyCheckError::Limit(GroupLimit::WordCodes))
        );
        assert_eq!(actual.usage(), expected.usage());
    }
    #[test]
    fn coset_replay_spends_both_source_order_checks() {
        let group = symmetric(4);
        let receipt = group.cosets_admitted(&group, 24, &mut budget()).unwrap();
        let mut one_order = budget();
        receipt.group_order.verify_admitted(&mut one_order).unwrap();
        assert!(one_order.usage().word_codes > 0);
        let limits = GroupLimits {
            max_word_codes: one_order.usage().word_codes,
            ..GroupLimits::default()
        };
        let mut expected = GroupBudget::new(limits);
        receipt.group_order.verify_admitted(&mut expected).unwrap();
        assert_eq!(
            receipt.subgroup_order.verify_admitted(&mut expected),
            Err(GroupCheckError::Limit(GroupLimit::WordCodes))
        );
        let mut actual = GroupBudget::new(limits);
        assert_eq!(
            receipt.verify_admitted(24, &mut actual),
            Err(CosetCheckError::Limit(GroupLimit::WordCodes))
        );
        assert_eq!(actual.usage(), expected.usage());
    }
    #[test]
    fn native_element_index_preserves_action_and_uniqueness() {
        for n in 0..=3 {
            let identity = Permutation::identity(n);
            assert_eq!(
                element_index(std::slice::from_ref(&identity), n, &mut budget())
                    .unwrap()
                    .len(),
                1
            );
            assert_eq!(
                element_index(&[identity.clone(), identity], n, &mut budget()),
                Err(CayleyCheckError::Invalid(
                    CayleyTableFailure::DuplicateElements
                ))
            );
            assert_eq!(
                element_index(&[Permutation::identity(n + 1)], n, &mut budget()),
                Err(CayleyCheckError::Invalid(
                    CayleyTableFailure::ElementDegreeMismatch { element: 0 }
                ))
            );
        }
    }
    #[test]
    fn exact_product_entry_predicate_compares_ordinary_indices() {
        exact_entry(0, 0, 0, 0).unwrap();
        assert_eq!(
            exact_entry(0, 1, 0, 1),
            Err(CayleyTableFailure::WrongEntry { i: 0, j: 1 })
        );
    }
    #[test]
    fn exact_cover_and_disjointness_compare_ordinary_sets() {
        let group = BTreeMap::from([(vec![0, 1], 0)]);
        complete_cover(&group, &BTreeSet::from([vec![0, 1]])).unwrap();
        assert_eq!(
            complete_cover(&group, &BTreeSet::new()),
            Err(CosetFailure::CosetsDoNotCoverGroup)
        );
        let mut covered = BTreeSet::new();
        retain_disjoint(&mut covered, vec![0, 1], 2, &mut budget()).unwrap();
        assert_eq!(
            retain_disjoint(&mut covered, vec![0, 1], 2, &mut budget()),
            Err(CosetCheckError::Invalid(CosetFailure::CosetsOverlap))
        );
    }
}
