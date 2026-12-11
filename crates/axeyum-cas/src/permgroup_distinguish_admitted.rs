//! Cumulative comparison of independently checked finite group invariants.
use super::{
    DistinguishCertificate, DistinguishFailure, GroupBudget, GroupLimit, InvariantField,
    Invariants, InvariantsError, PermutationGroup,
};

/// A two-source invariant comparison stopped without a checked conclusion.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DistinguishError {
    /// The shared cumulative allowance was exhausted.
    Limit(GroupLimit),
    /// Either source exceeds the explicit finite element ceiling.
    ElementLimit,
    /// The left source's invariant computation or replay declined.
    Left(InvariantsError),
    /// The right source's invariant computation or replay declined.
    Right(InvariantsError),
    /// The carried difference does not match the checked tuples.
    Invalid(DistinguishFailure),
}
impl From<GroupLimit> for DistinguishError {
    fn from(limit: GroupLimit) -> Self {
        Self::Limit(limit)
    }
}
fn component_error(error: InvariantsError, left: bool) -> DistinguishError {
    match error {
        InvariantsError::Limit(limit) => DistinguishError::Limit(limit),
        InvariantsError::ElementLimit => DistinguishError::ElementLimit,
        other => {
            if left {
                DistinguishError::Left(other)
            } else {
                DistinguishError::Right(other)
            }
        }
    }
}
fn first_difference(
    left: &Invariants,
    right: &Invariants,
    budget: &mut GroupBudget,
) -> Result<Option<InvariantField>, GroupLimit> {
    budget.tick(1)?;
    if left.order != right.order {
        return Ok(Some(InvariantField::Order));
    }
    budget.tick(1)?;
    if left.abelian != right.abelian {
        return Ok(Some(InvariantField::Abelian));
    }
    budget.tick(1)?;
    if left.center_order != right.center_order {
        return Ok(Some(InvariantField::CenterOrder));
    }
    budget.tick(1)?;
    if left.derived_order != right.derived_order {
        return Ok(Some(InvariantField::DerivedOrder));
    }
    budget.tick(left.element_order_counts.len())?;
    budget.tick(right.element_order_counts.len())?;
    if left.element_order_counts != right.element_order_counts {
        return Ok(Some(InvariantField::ElementOrderCounts));
    }
    budget.tick(left.conjugacy_class_sizes.len())?;
    budget.tick(right.conjugacy_class_sizes.len())?;
    if left.conjugacy_class_sizes != right.conjugacy_class_sizes {
        return Ok(Some(InvariantField::ConjugacyClassSizes));
    }
    Ok(None)
}
fn difference_claim(
    expected: Option<InvariantField>,
    claimed: Option<InvariantField>,
    budget: &mut GroupBudget,
) -> Result<(), DistinguishError> {
    budget.tick(1)?;
    if expected != claimed {
        return Err(DistinguishError::Invalid(
            DistinguishFailure::DifferenceMismatch { expected },
        ));
    }
    Ok(())
}
/// Compare two complete invariant tuples under one cumulative allowance.
/// Sources may have different action degrees. Agreement certifies no isomorphism.
/// The returned receipt requires independent replay before publication.
///
/// # Errors
/// Returns resource/element refusal or either source's failed computation.
pub fn distinguish_admitted(
    left: &PermutationGroup,
    right: &PermutationGroup,
    max_elements: usize,
    budget: &mut GroupBudget,
) -> Result<DistinguishCertificate, DistinguishError> {
    let left = left
        .invariants_admitted(max_elements, budget)
        .map_err(|error| component_error(error, true))?;
    let right = right
        .invariants_admitted(max_elements, budget)
        .map_err(|error| component_error(error, false))?;
    let difference = first_difference(&left.invariants, &right.invariants, budget)?;
    Ok(DistinguishCertificate {
        left,
        right,
        difference,
    })
}
impl DistinguishCertificate {
    /// Independently replay both source tuples and their first differing field.
    ///
    /// # Errors
    /// Returns cumulative refusal, a failed source, or a mismatched difference.
    pub fn verify_admitted(
        &self,
        max_elements: usize,
        budget: &mut GroupBudget,
    ) -> Result<(), DistinguishError> {
        self.left
            .verify_admitted(max_elements, budget)
            .map_err(|error| component_error(error, true))?;
        self.right
            .verify_admitted(max_elements, budget)
            .map_err(|error| component_error(error, false))?;
        let expected = first_difference(&self.left.invariants, &self.right.invariants, budget)?;
        difference_claim(expected, self.difference, budget)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::permgroup::{GroupLimits, GroupUsage, Permutation};
    fn budget() -> GroupBudget {
        GroupBudget::new(GroupLimits::default())
    }
    fn group(cycles: &[Vec<usize>], degree: usize) -> PermutationGroup {
        let generators = cycles
            .iter()
            .map(|cycle| Permutation::from_cycles(std::slice::from_ref(cycle), degree).unwrap())
            .collect();
        PermutationGroup::from_generators_admitted(generators, degree, &mut budget()).unwrap()
    }
    fn cyclic(degree: usize) -> PermutationGroup {
        group(&[(0..degree).collect()], degree)
    }
    #[test]
    fn genuine_distinction_and_agreement_receipts_replay() {
        let pairs = [
            (cyclic(4), cyclic(3), Some(InvariantField::Order)),
            (
                cyclic(6),
                group(&[vec![0, 1], vec![1, 2]], 3),
                Some(InvariantField::Abelian),
            ),
            (
                group(&[vec![0, 1], vec![1, 2]], 3),
                group(&[vec![0, 2], vec![1, 2]], 3),
                None,
            ),
        ];
        for (left, right, expected) in pairs {
            let receipt = distinguish_admitted(&left, &right, 24, &mut budget()).unwrap();
            assert_eq!(receipt.difference, expected);
            assert_eq!(receipt.left.group_order.degree, left.degree());
            assert_eq!(receipt.right.group_order.degree, right.degree());
            receipt.verify().unwrap();
            receipt.verify_admitted(24, &mut budget()).unwrap();
        }
    }
    #[test]
    fn different_actions_preserve_element_order_distinction() {
        let left = group(&[vec![0, 1, 2, 3], vec![1, 3]], 4);
        let generators = [vec![2, 3, 1, 0, 6, 7, 5, 4], vec![4, 5, 7, 6, 1, 0, 2, 3]]
            .into_iter()
            .map(|images| Permutation::from_images(images).unwrap())
            .collect();
        let right =
            PermutationGroup::from_generators_admitted(generators, 8, &mut budget()).unwrap();
        assert_eq!((left.order(), right.order()), (8, 8));
        let receipt = distinguish_admitted(&left, &right, 8, &mut budget()).unwrap();
        assert_eq!(receipt.difference, Some(InvariantField::ElementOrderCounts));
        assert_eq!(
            (
                receipt.left.group_order.degree,
                receipt.right.group_order.degree
            ),
            (4, 8)
        );
        receipt.verify().unwrap();
        receipt.verify_admitted(8, &mut budget()).unwrap();
    }
    #[test]
    fn difference_predicate_is_an_independent_scalar_check() {
        assert_eq!(difference_claim(None, None, &mut budget()), Ok(()));
        assert_eq!(
            difference_claim(
                Some(InvariantField::Order),
                Some(InvariantField::Order),
                &mut budget()
            ),
            Ok(())
        );
        assert_eq!(
            difference_claim(Some(InvariantField::Order), None, &mut budget()),
            Err(DistinguishError::Invalid(
                DistinguishFailure::DifferenceMismatch {
                    expected: Some(InvariantField::Order)
                }
            ))
        );
        let limits = GroupLimits {
            max_work: 0,
            ..GroupLimits::default()
        };
        assert_eq!(
            difference_claim(None, None, &mut GroupBudget::new(limits)),
            Err(DistinguishError::Limit(GroupLimit::Work))
        );
    }
    fn exact(usage: GroupUsage) -> GroupLimits {
        GroupLimits {
            max_work: usage.work,
            max_images: usage.images,
            max_word_codes: usage.word_codes,
            max_nodes: usage.nodes,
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
    fn cumulative_two_source_production_and_replay_limits() {
        let left = cyclic(6);
        let right = group(&[vec![0, 1], vec![1, 2]], 3);
        let mut measured = budget();
        let receipt = distinguish_admitted(&left, &right, 6, &mut measured).unwrap();
        let production = exact(measured.usage());
        distinguish_admitted(&left, &right, 6, &mut GroupBudget::new(production)).unwrap();
        for dimension in 0..4 {
            assert!(matches!(
                distinguish_admitted(
                    &left,
                    &right,
                    6,
                    &mut GroupBudget::new(lower(production, dimension))
                ),
                Err(DistinguishError::Limit(_))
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
                Err(DistinguishError::Limit(_))
            ));
        }
        let mut shared = GroupBudget::new(production);
        let receipt = distinguish_admitted(&left, &right, 6, &mut shared).unwrap();
        assert!(matches!(
            receipt.verify_admitted(6, &mut shared),
            Err(DistinguishError::Limit(_))
        ));
        assert_eq!(
            distinguish_admitted(&left, &right, 0, &mut budget()),
            Err(DistinguishError::ElementLimit)
        );
    }
}
