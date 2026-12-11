//! Cumulative native invariant composition and independent component replay.
use super::{
    AbelianCertificate, AbelianCheckError, BTreeMap, CenterBuildError, CenterCheckError,
    ConjugacyError, DerivedError, GroupBudget, GroupBuildError, GroupCheckError,
    GroupEnumerationError, GroupLimit, Invariants, InvariantsCertificate, InvariantsFailure,
    OrderCertificate, Permutation, PermutationGroup, abelian, element_order,
    enumerate_group_admitted,
};

/// A bounded composite stopped without a checked invariant tuple.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InvariantsError {
    /// The shared cumulative allowance was exhausted.
    Limit(GroupLimit),
    /// The explicit finite element ceiling was insufficient.
    ElementLimit,
    /// A component or tuple obligation failed independent replay.
    Invalid(InvariantsFailure),
    /// Native construction, enumeration or scalar arithmetic declined.
    ConstructionFailed,
}
impl From<GroupLimit> for InvariantsError {
    fn from(limit: GroupLimit) -> Self {
        Self::Limit(limit)
    }
}
impl From<GroupEnumerationError> for InvariantsError {
    fn from(error: GroupEnumerationError) -> Self {
        match error {
            GroupEnumerationError::Limit(limit) => Self::Limit(limit),
            GroupEnumerationError::ElementLimit => Self::ElementLimit,
            GroupEnumerationError::DegreeMismatch => Self::ConstructionFailed,
        }
    }
}
fn order_comparison_work(
    order: &OrderCertificate,
    budget: &mut GroupBudget,
) -> Result<(), GroupLimit> {
    budget.tick(2)?;
    budget.slots(order.base.len())?;
    budget.tick(order.original_generators.len())?;
    budget.tick(order.strong_generators.len())?;
    for permutation in order
        .original_generators
        .iter()
        .chain(&order.strong_generators)
    {
        budget.tick(permutation.len())?;
    }
    budget.tick(order.strong_generator_words.len())?;
    for word in &order.strong_generator_words {
        budget.slots(word.len())?;
    }
    budget.tick(order.transversals.len())?;
    for level in &order.transversals {
        budget.tick(level.len())?;
        for word in level.values() {
            budget.slots(word.len())?;
        }
    }
    Ok(())
}
fn same_order(
    left: &OrderCertificate,
    right: &OrderCertificate,
    budget: &mut GroupBudget,
) -> Result<bool, GroupLimit> {
    order_comparison_work(left, budget)?;
    order_comparison_work(right, budget)?;
    Ok(left == right)
}
fn histogram(
    generators: &[Permutation],
    degree: usize,
    claimed_order: u128,
    max_elements: usize,
    budget: &mut GroupBudget,
) -> Result<BTreeMap<u128, usize>, InvariantsError> {
    let elements = enumerate_group_admitted(generators, degree, max_elements, budget)?;
    if elements.len() as u128 != claimed_order {
        return Err(InvariantsError::ConstructionFailed);
    }
    budget.nodes(1)?;
    let mut counts = BTreeMap::new();
    for element in elements {
        let order =
            element_order::order(&element, budget)?.ok_or(InvariantsError::ConstructionFailed)?;
        // Conservative allowance for lookup/update and a possible new entry.
        budget.tick(counts.len().saturating_mul(2).saturating_add(2))?;
        budget.nodes(1)?;
        let count = counts.entry(order).or_insert(0usize);
        *count = count
            .checked_add(1)
            .ok_or(InvariantsError::ConstructionFailed)?;
    }
    Ok(counts)
}
fn class_sizes(
    classes: &[Vec<Permutation>],
    budget: &mut GroupBudget,
) -> Result<Vec<u128>, GroupLimit> {
    budget.nodes(classes.len() + 1)?;
    budget.tick(classes.len())?;
    // A quadratic allowance conservatively covers the in-place comparison sort.
    budget.tick(
        classes
            .len()
            .checked_mul(classes.len())
            .ok_or(GroupLimit::Work)?,
    )?;
    let mut sizes = classes
        .iter()
        .map(|class| class.len() as u128)
        .collect::<Vec<_>>();
    sizes.sort_unstable();
    Ok(sizes)
}
fn derived_error(error: &DerivedError, failure: InvariantsFailure) -> InvariantsError {
    match error {
        DerivedError::Limit(limit) => InvariantsError::Limit(*limit),
        DerivedError::ElementLimit => InvariantsError::ElementLimit,
        _ => InvariantsError::Invalid(failure),
    }
}
fn conjugacy_error(error: &ConjugacyError) -> InvariantsError {
    match error {
        ConjugacyError::Limit(limit) => InvariantsError::Limit(*limit),
        ConjugacyError::ElementLimit => InvariantsError::ElementLimit,
        _ => InvariantsError::Invalid(InvariantsFailure::ConjugacyCertificateInvalid),
    }
}
impl PermutationGroup {
    /// Produce a complete finite tuple using one cumulative native allowance.
    /// The returned receipt still requires independent replay before publication.
    ///
    /// # Errors
    /// Returns resource/element refusal, component failure or scalar decline.
    pub fn invariants_admitted(
        &self,
        max_elements: usize,
        budget: &mut GroupBudget,
    ) -> Result<InvariantsCertificate, InvariantsError> {
        if self.order() > max_elements as u128 {
            return Err(InvariantsError::ElementLimit);
        }
        let abelian = abelian::abelian_admitted(self.generators(), self.degree(), budget).map_err(
            |error| match error {
                GroupBuildError::Limit(limit) => InvariantsError::Limit(limit),
                _ => InvariantsError::ConstructionFailed,
            },
        )?;
        let (_, center) =
            self.center_admitted(max_elements, budget)
                .map_err(|error| match error {
                    CenterBuildError::Limit(limit) => InvariantsError::Limit(limit),
                    CenterBuildError::ElementLimit => InvariantsError::ElementLimit,
                    _ => InvariantsError::ConstructionFailed,
                })?;
        let (_, derived) = self
            .derived_subgroup_admitted(max_elements, budget)
            .map_err(|error| derived_error(&error, InvariantsFailure::DerivedCertificateInvalid))?;
        let conjugacy = self
            .conjugacy_classes_admitted(max_elements, budget)
            .map_err(|error| conjugacy_error(&error))?;
        let element_order_counts = histogram(
            self.generators(),
            self.degree(),
            self.order(),
            max_elements,
            budget,
        )?;
        let conjugacy_class_sizes = class_sizes(&conjugacy.classes, budget)?;
        let invariants = Invariants {
            order: self.order(),
            abelian: matches!(abelian, AbelianCertificate::Abelian),
            center_order: center.center_order.claimed_order,
            derived_order: derived.derived_order.claimed_order,
            element_order_counts,
            conjugacy_class_sizes,
        };
        Ok(InvariantsCertificate {
            group_order: budget.clone_order(self.order_certificate())?,
            abelian,
            center,
            derived,
            conjugacy,
            invariants,
        })
    }
}
impl InvariantsCertificate {
    /// Independently replay all components, source bindings and tuple fields.
    ///
    /// # Errors
    /// Returns resource/element refusal or the first failed receipt obligation.
    pub fn verify_admitted(
        &self,
        max_elements: usize,
        budget: &mut GroupBudget,
    ) -> Result<(), InvariantsError> {
        use InvariantsFailure as F;
        if self.group_order.claimed_order > max_elements as u128 {
            return Err(InvariantsError::ElementLimit);
        }
        self.group_order
            .verify_admitted(budget)
            .map_err(|error| match error {
                GroupCheckError::Limit(limit) => InvariantsError::Limit(limit),
                GroupCheckError::Invalid(_) => InvariantsError::Invalid(F::GroupCertificateInvalid),
            })?;
        self.abelian
            .verify_admitted(
                &self.group_order.original_generators,
                self.group_order.degree,
                budget,
            )
            .map_err(|error| match error {
                AbelianCheckError::Limit(limit) => InvariantsError::Limit(limit),
                _ => InvariantsError::Invalid(F::AbelianCertificateInvalid),
            })?;
        self.center
            .verify_admitted(max_elements, budget)
            .map_err(|error| match error {
                CenterCheckError::Limit(limit) => InvariantsError::Limit(limit),
                CenterCheckError::ElementLimit => InvariantsError::ElementLimit,
                _ => InvariantsError::Invalid(F::CenterCertificateInvalid),
            })?;
        self.derived
            .verify_admitted(max_elements, budget)
            .map_err(|error| derived_error(&error, F::DerivedCertificateInvalid))?;
        self.conjugacy
            .verify_admitted(max_elements, budget)
            .map_err(|error| conjugacy_error(&error))?;
        for source in [
            &self.center.group_order,
            &self.derived.group_order,
            &self.conjugacy.group_order,
        ] {
            if !same_order(source, &self.group_order, budget)? {
                return Err(InvariantsError::Invalid(F::CertificateGroupMismatch));
            }
        }
        budget.tick(1)?;
        if self.invariants.order != self.group_order.claimed_order {
            return Err(InvariantsError::Invalid(F::OrderMismatch));
        }
        budget.tick(1)?;
        if self.invariants.abelian != matches!(self.abelian, AbelianCertificate::Abelian) {
            return Err(InvariantsError::Invalid(F::AbelianFieldMismatch));
        }
        budget.tick(1)?;
        if self.invariants.center_order != self.center.center_order.claimed_order {
            return Err(InvariantsError::Invalid(F::CenterOrderMismatch));
        }
        budget.tick(1)?;
        if self.invariants.derived_order != self.derived.derived_order.claimed_order {
            return Err(InvariantsError::Invalid(F::DerivedOrderMismatch));
        }
        let expected = histogram(
            &self.group_order.original_generators,
            self.group_order.degree,
            self.group_order.claimed_order,
            max_elements,
            budget,
        )?;
        budget.tick(expected.len())?;
        budget.tick(self.invariants.element_order_counts.len())?;
        if expected != self.invariants.element_order_counts {
            return Err(InvariantsError::Invalid(F::ElementOrderCountsMismatch));
        }
        let expected = class_sizes(&self.conjugacy.classes, budget)?;
        budget.tick(expected.len())?;
        budget.tick(self.invariants.conjugacy_class_sizes.len())?;
        if expected != self.invariants.conjugacy_class_sizes {
            return Err(InvariantsError::Invalid(F::ConjugacyClassSizesMismatch));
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
        PermutationGroup::from_generators_admitted(generators, degree, &mut budget()).unwrap()
    }
    #[test]
    fn genuine_invariant_receipts_replay_all_components() {
        for degree in [0, 3, 4] {
            let group = symmetric(degree);
            let receipt = group.invariants_admitted(24, &mut budget()).unwrap();
            assert_eq!(receipt.invariants, group.invariants().unwrap().invariants);
            receipt.verify().unwrap();
            receipt.verify_admitted(24, &mut budget()).unwrap();
            assert_eq!(
                receipt.verify_admitted(0, &mut budget()),
                Err(InvariantsError::ElementLimit)
            );
            assert_eq!(
                group.invariants_admitted(0, &mut budget()),
                Err(InvariantsError::ElementLimit)
            );
        }
        let receipt = symmetric(3).invariants_admitted(6, &mut budget()).unwrap();
        assert_eq!(receipt.invariants.order, 6);
        assert!(!receipt.invariants.abelian);
        assert_eq!(
            (
                receipt.invariants.center_order,
                receipt.invariants.derived_order
            ),
            (1, 3)
        );
        assert_eq!(
            receipt.invariants.element_order_counts,
            BTreeMap::from([(1, 1), (2, 3), (3, 2)])
        );
        assert_eq!(receipt.invariants.conjugacy_class_sizes, vec![1, 2, 3]);
    }
    #[test]
    fn ordinary_source_comparison_preserves_ordered_generator_identity() {
        let generators = [vec![0, 1, 2], vec![0, 2, 1]]
            .map(|cycle| vec![Permutation::from_cycles(&[cycle], 3).unwrap()]);
        let [left, right] = generators.map(|generators| {
            PermutationGroup::from_generators_admitted(generators, 3, &mut budget()).unwrap()
        });
        assert_eq!(left.order(), right.order());
        assert!(
            same_order(
                left.order_certificate(),
                left.order_certificate(),
                &mut budget()
            )
            .unwrap()
        );
        assert!(
            !same_order(
                left.order_certificate(),
                right.order_certificate(),
                &mut budget()
            )
            .unwrap()
        );
        let limits = GroupLimits {
            max_work: 0,
            ..GroupLimits::default()
        };
        assert_eq!(
            same_order(
                left.order_certificate(),
                right.order_certificate(),
                &mut GroupBudget::new(limits)
            ),
            Err(GroupLimit::Work)
        );
    }
    fn exact(used: super::super::GroupUsage) -> GroupLimits {
        GroupLimits {
            max_work: used.work,
            max_images: used.images,
            max_word_codes: used.word_codes,
            max_nodes: used.nodes,
            ..GroupLimits::default()
        }
    }
    fn lower(mut limits: GroupLimits, dimension: usize) -> GroupLimits {
        match dimension {
            0 => limits.max_work -= 1,
            1 => limits.max_images -= 1,
            2 => limits.max_word_codes -= 1,
            _ => limits.max_nodes -= 1,
        }
        limits
    }
    #[test]
    fn production_and_replay_keep_all_component_budget_usage() {
        let group = symmetric(3);
        let mut measured = budget();
        let receipt = group.invariants_admitted(6, &mut measured).unwrap();
        let production = exact(measured.usage());
        group
            .invariants_admitted(6, &mut GroupBudget::new(production))
            .unwrap();
        for dimension in 0..4 {
            assert!(matches!(
                group.invariants_admitted(6, &mut GroupBudget::new(lower(production, dimension))),
                Err(InvariantsError::Limit(_))
            ));
        }
        let mut measured = budget();
        receipt.verify_admitted(6, &mut measured).unwrap();
        let replay = exact(measured.usage());
        receipt
            .verify_admitted(6, &mut GroupBudget::new(replay))
            .unwrap();
        for dimension in 0..4 {
            assert!(matches!(
                receipt.verify_admitted(6, &mut GroupBudget::new(lower(replay, dimension))),
                Err(InvariantsError::Limit(_))
            ));
        }
        let mut shared = GroupBudget::new(production);
        let receipt = group.invariants_admitted(6, &mut shared).unwrap();
        assert!(matches!(
            receipt.verify_admitted(6, &mut shared),
            Err(InvariantsError::Limit(_))
        ));
    }
}
