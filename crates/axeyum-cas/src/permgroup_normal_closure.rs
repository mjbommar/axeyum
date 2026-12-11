//! Admitted normal-closure construction and exact independent replay.
use super::{
    BTreeMap, GroupBudget, GroupBuildError, GroupCheckError, GroupEnumerationError, GroupLimit,
    NormalClosureCertificate, NormalClosureFailure, OrderCertificate, Permutation,
    PermutationGroup, SiftOutcome, admitted, enumerate, enumerate_group_admitted,
};

/// Failed normal-closure evidence or cumulative resource refusal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NormalClosureError {
    /// A shared native resource allowance was exhausted.
    Limit(GroupLimit),
    /// A group exceeds the caller's finite element ceiling.
    ElementLimit,
    /// The supplied groups act on different points.
    DegreeMismatch,
    /// The source subgroup is not contained in the ambient group.
    SubgroupNotContainedInGroup,
    /// Admitted closure construction declined.
    Source(GroupBuildError),
    /// Independent mathematical evidence failed.
    Invalid(NormalClosureFailure),
    /// A complete certified order disagrees with exact enumeration.
    EnumerationMismatch,
}
impl From<GroupLimit> for NormalClosureError {
    fn from(value: GroupLimit) -> Self {
        Self::Limit(value)
    }
}
impl From<GroupBuildError> for NormalClosureError {
    fn from(value: GroupBuildError) -> Self {
        match value {
            GroupBuildError::Limit(limit) => Self::Limit(limit),
            GroupBuildError::DegreeMismatch => Self::DegreeMismatch,
            other => Self::Source(other),
        }
    }
}
impl From<GroupEnumerationError> for NormalClosureError {
    fn from(value: GroupEnumerationError) -> Self {
        match value {
            GroupEnumerationError::Limit(limit) => Self::Limit(limit),
            GroupEnumerationError::ElementLimit => Self::ElementLimit,
            GroupEnumerationError::DegreeMismatch => Self::DegreeMismatch,
        }
    }
}
fn same_action(left: usize, right: usize) -> Result<(), NormalClosureError> {
    if left != right {
        return Err(NormalClosureError::DegreeMismatch);
    }
    Ok(())
}
fn cardinality(actual: usize, order: u128) -> Result<(), NormalClosureError> {
    if actual as u128 != order {
        return Err(NormalClosureError::EnumerationMismatch);
    }
    Ok(())
}
fn exact_set(expected: &[Permutation], claimed: &[Permutation]) -> Result<(), NormalClosureError> {
    if expected != claimed {
        return Err(NormalClosureError::Invalid(
            NormalClosureFailure::SetMismatch,
        ));
    }
    Ok(())
}
fn order_check(
    order: &OrderCertificate,
    failure: NormalClosureFailure,
    budget: &mut GroupBudget,
) -> Result<(), NormalClosureError> {
    order.verify_admitted(budget).map_err(|error| match error {
        GroupCheckError::Limit(limit) => NormalClosureError::Limit(limit),
        GroupCheckError::Invalid(_) => NormalClosureError::Invalid(failure),
    })
}
// The caller establishes that `order` is a complete valid stabilizer chain.
fn contained(
    generators: &[Permutation],
    order: &OrderCertificate,
    budget: &mut GroupBudget,
) -> Result<bool, NormalClosureError> {
    budget.tick(generators.len())?;
    for generator in generators {
        same_action(generator.len(), order.degree)?;
        if let SiftOutcome::Failure { .. } = admitted::trace(
            generator,
            &order.base,
            &order.transversals,
            &order.strong_generators,
            order.degree,
            budget,
        )? {
            return Ok(false);
        }
    }
    Ok(true)
}
fn conjugates(
    ambient: &[Permutation],
    generators: &[Permutation],
    degree: usize,
    budget: &mut GroupBudget,
) -> Result<Vec<Permutation>, NormalClosureError> {
    budget.degree(degree)?;
    budget.tick(ambient.len())?;
    budget.tick(generators.len())?;
    for element in ambient.iter().chain(generators) {
        same_action(element.len(), degree)?;
    }
    let mut unique = BTreeMap::new();
    for g in ambient {
        budget.tick(1)?;
        let inverse = budget.inverse(g)?;
        for h in generators {
            budget.tick(1)?;
            let product = budget.compose(g, h)?;
            let conjugate = budget.compose(&product, &inverse)?;
            let key = enumerate::key(&conjugate, degree, budget)?;
            enumerate::lookup_work(degree, unique.len(), budget)?;
            if let std::collections::btree_map::Entry::Vacant(entry) = unique.entry(key) {
                budget.nodes(1)?;
                entry.insert(conjugate);
            }
        }
    }
    budget.nodes(unique.len())?;
    Ok(unique.into_values().collect())
}
fn ceiling(order: u128, max_elements: usize) -> Result<(), NormalClosureError> {
    if order > max_elements as u128 {
        return Err(NormalClosureError::ElementLimit);
    }
    Ok(())
}
impl PermutationGroup {
    /// Construct the exact normal closure under one cumulative native budget.
    /// Both complete source receipts and the result receipt are retained.
    ///
    /// # Errors
    /// Returns action/containment failure, construction or resource refusal.
    pub fn normal_closure_admitted(
        &self,
        subgroup: &Self,
        max_elements: usize,
        budget: &mut GroupBudget,
    ) -> Result<(Self, NormalClosureCertificate), NormalClosureError> {
        same_action(self.degree(), subgroup.degree())?;
        ceiling(self.order(), max_elements)?;
        ceiling(subgroup.order(), max_elements)?;
        if !contained(subgroup.generators(), self.order_certificate(), budget)? {
            return Err(NormalClosureError::SubgroupNotContainedInGroup);
        }
        let ambient =
            enumerate_group_admitted(self.generators(), self.degree(), max_elements, budget)?;
        cardinality(ambient.len(), self.order())?;
        let generators = conjugates(&ambient, subgroup.generators(), self.degree(), budget)?;
        let closure = Self::from_generators_admitted(generators, self.degree(), budget)?;
        ceiling(closure.order(), max_elements)?;
        let receipt = NormalClosureCertificate {
            group_order: budget.clone_order(self.order_certificate())?,
            subgroup_order: budget.clone_order(subgroup.order_certificate())?,
            closure_order: budget.clone_order(closure.order_certificate())?,
        };
        Ok((closure, receipt))
    }
}
impl NormalClosureCertificate {
    /// Verify all three orders and independently regenerate the exact closure.
    /// Every finite enumeration and retained representation shares admission.
    ///
    /// # Errors
    /// Returns failed evidence, incompatible actions or cumulative refusal.
    pub fn verify_admitted(
        &self,
        max_elements: usize,
        budget: &mut GroupBudget,
    ) -> Result<(), NormalClosureError> {
        same_action(self.group_order.degree, self.subgroup_order.degree)?;
        same_action(self.group_order.degree, self.closure_order.degree)?;
        for (order, failure) in [
            (
                &self.group_order,
                NormalClosureFailure::GroupCertificateInvalid,
            ),
            (
                &self.subgroup_order,
                NormalClosureFailure::SubgroupCertificateInvalid,
            ),
            (
                &self.closure_order,
                NormalClosureFailure::ClosureCertificateInvalid,
            ),
        ] {
            order_check(order, failure, budget)?;
            ceiling(order.claimed_order, max_elements)?;
        }
        if !contained(
            &self.subgroup_order.original_generators,
            &self.group_order,
            budget,
        )? {
            return Err(NormalClosureError::SubgroupNotContainedInGroup);
        }
        if !contained(
            &self.subgroup_order.original_generators,
            &self.closure_order,
            budget,
        )? {
            return Err(NormalClosureError::Invalid(
                NormalClosureFailure::SubgroupNotContainedInClosure,
            ));
        }
        if !contained(
            &self.closure_order.original_generators,
            &self.group_order,
            budget,
        )? {
            return Err(NormalClosureError::Invalid(
                NormalClosureFailure::ClosureNotContainedInGroup,
            ));
        }
        let degree = self.group_order.degree;
        let ambient = enumerate_group_admitted(
            &self.group_order.original_generators,
            degree,
            max_elements,
            budget,
        )?;
        cardinality(ambient.len(), self.group_order.claimed_order)?;
        let generators = conjugates(
            &ambient,
            &self.subgroup_order.original_generators,
            degree,
            budget,
        )?;
        let expected = enumerate_group_admitted(&generators, degree, max_elements, budget)?;
        let claimed = enumerate_group_admitted(
            &self.closure_order.original_generators,
            degree,
            max_elements,
            budget,
        )?;
        cardinality(claimed.len(), self.closure_order.claimed_order)?;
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
    use crate::permgroup::{GroupLimits, GroupUsage};

    fn budget() -> GroupBudget {
        GroupBudget::new(GroupLimits::default())
    }
    fn group(degree: usize, cycles: &[Vec<usize>]) -> PermutationGroup {
        let generators = cycles
            .iter()
            .map(|c| Permutation::from_cycles(std::slice::from_ref(c), degree).unwrap())
            .collect();
        PermutationGroup::from_generators_admitted(generators, degree, &mut budget()).unwrap()
    }
    fn symmetric(degree: usize) -> PermutationGroup {
        let cycles: Vec<_> = (1..degree).map(|i| vec![i - 1, i]).collect();
        group(degree, &cycles)
    }
    #[test]
    fn genuine_normal_closures_have_known_orders_and_replay() {
        for degree in 0..=4 {
            let ambient = symmetric(degree);
            for subgroup in [group(degree, &[]), symmetric(degree)] {
                let expected = subgroup.order();
                let (closure, receipt) = ambient
                    .normal_closure_admitted(&subgroup, 24, &mut budget())
                    .unwrap();
                assert_eq!(closure.order(), expected);
                receipt.verify_admitted(24, &mut budget()).unwrap();
                receipt.verify().unwrap();
            }
        }
        for (degree, generator, expected) in [
            (3, vec![0, 1], 6),
            (3, vec![0, 1, 2], 3),
            (4, vec![0, 1], 24),
            (4, vec![0, 1, 2], 12),
        ] {
            let ambient = symmetric(degree);
            let subgroup = group(degree, &[generator]);
            let (closure, receipt) = ambient
                .normal_closure_admitted(&subgroup, 24, &mut budget())
                .unwrap();
            assert_eq!(closure.order(), expected);
            receipt.verify_admitted(24, &mut budget()).unwrap();
            receipt.verify().unwrap();
            assert!(matches!(
                ambient
                    .is_normal_admitted(&closure, 24, &mut budget())
                    .unwrap(),
                super::super::NormalityCertificate::Normal { .. }
            ));
        }
        let ambient = symmetric(4);
        let subgroup = group(4, &[vec![0, 1], vec![0, 1]]);
        let (closure, receipt) = ambient
            .normal_closure_admitted(&subgroup, 24, &mut budget())
            .unwrap();
        assert_eq!(closure.generators().len(), 6);
        assert_eq!(receipt.subgroup_order.original_generators.len(), 2);
        receipt.verify_admitted(24, &mut budget()).unwrap();
    }
    #[test]
    fn ordinary_action_cardinality_and_set_predicates_discriminate() {
        same_action(0, 0).unwrap();
        assert_eq!(same_action(2, 3), Err(NormalClosureError::DegreeMismatch));
        cardinality(3, 3).unwrap();
        assert_eq!(
            cardinality(2, 3),
            Err(NormalClosureError::EnumerationMismatch)
        );
        let ambient = symmetric(3);
        let cyclic = group(3, &[vec![0, 1, 2]]);
        let left = enumerate_group_admitted(ambient.generators(), 3, 6, &mut budget()).unwrap();
        let right = enumerate_group_admitted(cyclic.generators(), 3, 6, &mut budget()).unwrap();
        exact_set(&left, &left).unwrap();
        assert_eq!(
            exact_set(&left, &right),
            Err(NormalClosureError::Invalid(
                NormalClosureFailure::SetMismatch
            ))
        );
    }
    #[test]
    fn genuine_source_domains_and_element_limits_are_explicit() {
        let ambient = symmetric(3);
        let subgroup = group(3, &[vec![0, 1]]);
        assert!(matches!(
            ambient.normal_closure_admitted(&symmetric(2), 6, &mut budget()),
            Err(NormalClosureError::DegreeMismatch)
        ));
        assert!(matches!(
            subgroup.normal_closure_admitted(&group(3, &[vec![0, 1, 2]]), 6, &mut budget()),
            Err(NormalClosureError::SubgroupNotContainedInGroup)
        ));
        assert!(matches!(
            ambient.normal_closure_admitted(&subgroup, 5, &mut budget()),
            Err(NormalClosureError::ElementLimit)
        ));
        let (_, receipt) = ambient
            .normal_closure_admitted(&subgroup, 6, &mut budget())
            .unwrap();
        assert_eq!(
            receipt.verify_admitted(5, &mut budget()),
            Err(NormalClosureError::ElementLimit)
        );
    }
    fn limits(usage: GroupUsage) -> GroupLimits {
        GroupLimits {
            max_degree: 3,
            max_work: usage.work,
            max_images: usage.images,
            max_word_codes: usage.word_codes,
            max_nodes: usage.nodes,
        }
    }
    #[test]
    fn production_and_replay_have_independent_cumulative_resource_boundaries() {
        let ambient = symmetric(3);
        let subgroup = group(3, &[vec![0, 1]]);
        let mut measured = budget();
        let (_, receipt) = ambient
            .normal_closure_admitted(&subgroup, 6, &mut measured)
            .unwrap();
        let production = limits(measured.usage());
        let mut shared = GroupBudget::new(production);
        ambient
            .normal_closure_admitted(&subgroup, 6, &mut shared)
            .unwrap();
        assert!(matches!(
            ambient.normal_closure_admitted(&subgroup, 6, &mut shared),
            Err(NormalClosureError::Limit(_))
        ));
        let mut measured = budget();
        receipt.verify_admitted(6, &mut measured).unwrap();
        let replay = limits(measured.usage());
        let mut shared = GroupBudget::new(replay);
        receipt.verify_admitted(6, &mut shared).unwrap();
        assert!(matches!(
            receipt.verify_admitted(6, &mut shared),
            Err(NormalClosureError::Limit(_))
        ));
        for (checking, profile) in [(false, production), (true, replay)] {
            assert!(
                profile.max_work > 0
                    && profile.max_images > 0
                    && profile.max_word_codes > 0
                    && profile.max_nodes > 0
            );
            for dimension in 0..5 {
                let mut reduced = profile;
                match dimension {
                    0 => reduced.max_degree -= 1,
                    1 => reduced.max_work -= 1,
                    2 => reduced.max_images -= 1,
                    3 => reduced.max_word_codes -= 1,
                    _ => reduced.max_nodes -= 1,
                }
                let result = if checking {
                    receipt.verify_admitted(6, &mut GroupBudget::new(reduced))
                } else {
                    ambient
                        .normal_closure_admitted(&subgroup, 6, &mut GroupBudget::new(reduced))
                        .map(|_| ())
                };
                assert!(
                    matches!(result, Err(NormalClosureError::Limit(_))),
                    "dimension {dimension}: {result:?}"
                );
            }
        }
    }
}
