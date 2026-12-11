//! Shared native admission for exact conjugacy-class production and replay.
use super::{
    BTreeMap, BTreeSet, ConjugacyClassCertificate, ConjugacyClassFailure, GroupBudget,
    GroupCheckError, GroupEnumerationError, GroupLimit, Permutation, PermutationGroup, enumerate,
    enumerate_group_admitted,
};

/// A conjugacy operation stopped without a complete checked partition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConjugacyError {
    /// Shared lifetime work/storage admission declined.
    Limit(GroupLimit),
    /// The explicit element ceiling was insufficient.
    ElementLimit,
    /// An action dimension differs from the source.
    DegreeMismatch,
    /// A mathematical receipt obligation failed.
    Invalid(ConjugacyClassFailure),
    /// Independent enumeration disagreed with native producer bookkeeping.
    EnumerationMismatch,
}
impl From<GroupLimit> for ConjugacyError {
    fn from(value: GroupLimit) -> Self {
        Self::Limit(value)
    }
}
impl From<GroupEnumerationError> for ConjugacyError {
    fn from(value: GroupEnumerationError) -> Self {
        match value {
            GroupEnumerationError::Limit(limit) => Self::Limit(limit),
            GroupEnumerationError::ElementLimit => Self::ElementLimit,
            GroupEnumerationError::DegreeMismatch => Self::DegreeMismatch,
        }
    }
}
fn dimension(expected: usize, actual: usize) -> Result<(), ConjugacyError> {
    if expected != actual {
        return Err(ConjugacyError::DegreeMismatch);
    }
    Ok(())
}
fn orbit(
    seed: &Permutation,
    generators: &[Permutation],
    degree: usize,
    max_elements: usize,
    budget: &mut GroupBudget,
) -> Result<Vec<Permutation>, ConjugacyError> {
    budget.degree(degree)?;
    dimension(degree, seed.len())?;
    budget.tick(generators.len())?;
    for generator in generators {
        dimension(degree, generator.len())?;
    }
    if max_elements == 0 {
        return Err(ConjugacyError::ElementLimit);
    }
    budget.nodes(generators.len().checked_add(1).ok_or(GroupLimit::Nodes)?)?;
    let mut inverses = Vec::with_capacity(generators.len());
    for generator in generators {
        inverses.push(budget.inverse(generator)?);
    }
    let key = enumerate::key(seed, degree, budget)?;
    budget.nodes(4)?;
    let mut members = BTreeMap::from([(key, budget.clone_perm(seed)?)]);
    let mut frontier = vec![budget.clone_perm(seed)?];
    let mut cursor = 0;
    while cursor < frontier.len() {
        budget.tick(1)?;
        for (generator, inverse) in generators.iter().zip(&inverses) {
            let left = budget.compose(generator, &frontier[cursor])?;
            let conjugate = budget.compose(&left, inverse)?;
            let key = enumerate::key(&conjugate, degree, budget)?;
            enumerate::lookup_work(degree, members.len(), budget)?;
            if members.contains_key(&key) {
                continue;
            }
            if members.len() >= max_elements {
                return Err(ConjugacyError::ElementLimit);
            }
            enumerate::lookup_work(degree, members.len(), budget)?;
            budget.nodes(2)?;
            frontier.push(budget.clone_perm(&conjugate)?);
            members.insert(key, conjugate);
        }
        cursor += 1;
    }
    budget.nodes(members.len().checked_add(1).ok_or(GroupLimit::Nodes)?)?;
    Ok(members.into_values().collect())
}
fn partition(
    elements: &[Permutation],
    generators: &[Permutation],
    degree: usize,
    max_elements: usize,
    budget: &mut GroupBudget,
) -> Result<Vec<Vec<Permutation>>, ConjugacyError> {
    budget.nodes(2)?;
    let mut assigned = BTreeSet::new();
    let mut classes = Vec::new();
    for element in elements {
        dimension(degree, element.len())?;
        let key = enumerate::key(element, degree, budget)?;
        enumerate::lookup_work(degree, assigned.len(), budget)?;
        if assigned.contains(&key) {
            continue;
        }
        let class = orbit(element, generators, degree, max_elements, budget)?;
        for member in &class {
            let key = enumerate::key(member, degree, budget)?;
            enumerate::lookup_work(degree, assigned.len(), budget)?;
            budget.nodes(1)?;
            if !assigned.insert(key) {
                return Err(ConjugacyError::EnumerationMismatch);
            }
        }
        budget.nodes(1)?;
        classes.push(class);
    }
    if assigned.len() != elements.len() {
        return Err(ConjugacyError::EnumerationMismatch);
    }
    Ok(classes)
}
impl PermutationGroup {
    /// Produce exact classes as canonical orbits of generator conjugation.
    /// All retained order, permutation, key and frontier copies share `budget`.
    ///
    /// # Errors
    /// Returns admission/element refusal or inconsistent enumeration bookkeeping.
    pub fn conjugacy_classes_admitted(
        &self,
        max_elements: usize,
        budget: &mut GroupBudget,
    ) -> Result<ConjugacyClassCertificate, ConjugacyError> {
        if self.order() > max_elements as u128 {
            return Err(ConjugacyError::ElementLimit);
        }
        let elements =
            enumerate_group_admitted(self.generators(), self.degree(), max_elements, budget)?;
        if elements.len() as u128 != self.order() {
            return Err(ConjugacyError::EnumerationMismatch);
        }
        let classes = partition(
            &elements,
            self.generators(),
            self.degree(),
            max_elements,
            budget,
        )?;
        Ok(ConjugacyClassCertificate {
            group_order: budget.clone_order(self.order_certificate())?,
            classes,
        })
    }
}
impl ConjugacyClassCertificate {
    /// Verify source order and independently recompute every exact conjugation orbit.
    /// Class/member presentation order is immaterial; duplicate members are rejected.
    ///
    /// # Errors
    /// Returns admission/element refusal, action mismatch or failed evidence.
    pub fn verify_admitted(
        &self,
        max_elements: usize,
        budget: &mut GroupBudget,
    ) -> Result<(), ConjugacyError> {
        use ConjugacyClassFailure as F;
        self.group_order
            .verify_admitted(budget)
            .map_err(|e| match e {
                GroupCheckError::Limit(limit) => ConjugacyError::Limit(limit),
                GroupCheckError::Invalid(_) => ConjugacyError::Invalid(F::GroupCertificateInvalid),
            })?;
        if self.group_order.claimed_order > max_elements as u128 {
            return Err(ConjugacyError::ElementLimit);
        }
        let degree = self.group_order.degree;
        let elements = enumerate_group_admitted(
            &self.group_order.original_generators,
            degree,
            max_elements,
            budget,
        )?;
        if elements.len() as u128 != self.group_order.claimed_order {
            return Err(ConjugacyError::Invalid(F::ClassEquationMismatch {
                computed: elements.len() as u128,
                claimed: self.group_order.claimed_order,
            }));
        }
        let expected = partition(
            &elements,
            &self.group_order.original_generators,
            degree,
            max_elements,
            budget,
        )?;
        if self.classes.len() != expected.len() {
            return Err(ConjugacyError::Invalid(F::ClassesDoNotCoverGroup));
        }
        budget.nodes(2)?;
        let mut index = BTreeMap::new();
        for (class_index, class) in expected.iter().enumerate() {
            for member in class {
                let key = enumerate::key(member, degree, budget)?;
                enumerate::lookup_work(degree, index.len(), budget)?;
                budget.nodes(1)?;
                index.insert(key, class_index);
            }
        }
        let mut covered = BTreeSet::new();
        for (position, class) in self.classes.iter().enumerate() {
            budget.tick(1)?;
            let first = class
                .first()
                .ok_or(ConjugacyError::Invalid(F::EmptyClass { index: position }))?;
            dimension(degree, first.len())?;
            let key = enumerate::key(first, degree, budget)?;
            enumerate::lookup_work(degree, index.len(), budget)?;
            let target = *index
                .get(&key)
                .ok_or(ConjugacyError::Invalid(F::ElementNotInGroup {
                    index: position,
                }))?;
            if class.len() != expected[target].len() {
                return Err(ConjugacyError::Invalid(F::ClassNotSingleOrbit {
                    index: position,
                }));
            }
            for member in class {
                dimension(degree, member.len())?;
                let key = enumerate::key(member, degree, budget)?;
                enumerate::lookup_work(degree, index.len(), budget)?;
                if index.get(&key) != Some(&target) {
                    return Err(ConjugacyError::Invalid(F::ClassNotSingleOrbit {
                        index: position,
                    }));
                }
                enumerate::lookup_work(degree, covered.len(), budget)?;
                budget.nodes(1)?;
                if !covered.insert(key) {
                    return Err(ConjugacyError::Invalid(F::ClassesOverlap));
                }
            }
        }
        if covered.len() != elements.len() {
            return Err(ConjugacyError::Invalid(F::ClassesDoNotCoverGroup));
        }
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
    fn symmetric(degree: usize) -> PermutationGroup {
        let generators = (1..degree)
            .map(|point| Permutation::from_cycles(&[vec![point - 1, point]], degree).unwrap())
            .collect();
        PermutationGroup::from_generators(generators, degree).unwrap()
    }

    #[test]
    fn admitted_classes_agree_with_native_production_and_replay() {
        for degree in 0..=5 {
            let group = symmetric(degree);
            let receipt = group
                .conjugacy_classes_admitted(120, &mut budget())
                .unwrap();
            assert_eq!(receipt, group.conjugacy_classes().unwrap());
            receipt.verify().unwrap();
            receipt.verify_admitted(120, &mut budget()).unwrap();
            assert_eq!(
                receipt.classes.iter().map(Vec::len).sum::<usize>() as u128,
                group.order()
            );
        }
    }

    #[test]
    fn explicit_element_ceiling_applies_to_production_and_replay() {
        let generator = Permutation::from_cycles(&[(0..7).collect()], 7).unwrap();
        let group = PermutationGroup::from_generators(vec![generator], 7).unwrap();
        let receipt = group.conjugacy_classes_admitted(7, &mut budget()).unwrap();
        assert_eq!(receipt.classes.len(), 7);
        assert!(receipt.classes.iter().all(|class| class.len() == 1));
        receipt.verify_admitted(7, &mut budget()).unwrap();
        assert_eq!(
            group.conjugacy_classes_admitted(6, &mut budget()),
            Err(ConjugacyError::ElementLimit)
        );
        assert_eq!(
            receipt.verify_admitted(6, &mut budget()),
            Err(ConjugacyError::ElementLimit)
        );
        let trivial = symmetric(0);
        assert_eq!(
            trivial.conjugacy_classes_admitted(0, &mut budget()),
            Err(ConjugacyError::ElementLimit)
        );
        trivial
            .conjugacy_classes_admitted(1, &mut budget())
            .unwrap();
    }

    #[test]
    fn orbit_and_partition_storage_are_admitted_before_growth() {
        let identity = Permutation::identity(3);
        let mut empty_nodes = GroupBudget::new(GroupLimits {
            max_nodes: 0,
            ..GroupLimits::default()
        });
        assert_eq!(
            partition(&[], &[], 0, 1, &mut empty_nodes),
            Err(ConjugacyError::Limit(GroupLimit::Nodes))
        );
        let mut nodes = GroupBudget::new(GroupLimits {
            max_nodes: 0,
            ..GroupLimits::default()
        });
        assert_eq!(
            orbit(&identity, &[], 3, 1, &mut nodes),
            Err(ConjugacyError::Limit(GroupLimit::Nodes))
        );
        let mut nodes = GroupBudget::new(GroupLimits {
            max_nodes: 0,
            ..GroupLimits::default()
        });
        assert_eq!(
            partition(std::slice::from_ref(&identity), &[], 3, 1, &mut nodes),
            Err(ConjugacyError::Limit(GroupLimit::Nodes))
        );
        let mut images = GroupBudget::new(GroupLimits {
            max_images: 0,
            ..GroupLimits::default()
        });
        assert_eq!(
            orbit(&identity, &[], 3, 1, &mut images),
            Err(ConjugacyError::Limit(GroupLimit::Images))
        );
    }

    #[test]
    fn genuine_receipt_replay_spends_native_order_budget_first() {
        let receipt = symmetric(3).conjugacy_classes().unwrap();
        let limits = GroupLimits {
            max_work: 1,
            ..GroupLimits::default()
        };
        let mut direct = GroupBudget::new(limits);
        let expected = receipt.group_order.verify_admitted(&mut direct);
        assert_eq!(expected, Err(GroupCheckError::Limit(GroupLimit::Work)));
        let mut complete = GroupBudget::new(limits);
        assert_eq!(
            receipt.verify_admitted(6, &mut complete),
            Err(ConjugacyError::Limit(GroupLimit::Work))
        );
        assert_eq!(complete.usage(), direct.usage());
    }
}
