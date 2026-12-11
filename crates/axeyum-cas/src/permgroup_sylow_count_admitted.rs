//! Exact admitted Sylow counts with an independently checked Sylow premise.
use super::{
    GroupBudget, GroupEnumerationError, GroupLimit, OrderCertificate, PermutationGroup,
    SylowCertificate, SylowCheckError, SylowCountCertificate, SylowCountFailure, enumerate,
    enumerate_group_admitted,
};
use std::collections::BTreeSet;

/// Resource refusal or failed evidence during exact Sylow counting.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SylowCountError {
    /// Shared cumulative admission was exhausted.
    Limit(GroupLimit),
    /// An order or enumeration exceeds the caller's element ceiling.
    ElementLimit,
    /// The supplied source/subgroup/prime do not establish a Sylow premise.
    Premise(SylowCheckError),
    /// A count obligation failed.
    Invalid(SylowCountFailure),
    /// Enumeration disagrees with a complete checked order.
    EnumerationMismatch,
}
impl From<GroupLimit> for SylowCountError {
    fn from(value: GroupLimit) -> Self {
        Self::Limit(value)
    }
}
impl From<SylowCheckError> for SylowCountError {
    fn from(value: SylowCheckError) -> Self {
        match value {
            SylowCheckError::Limit(limit) => Self::Limit(limit),
            SylowCheckError::ElementLimit => Self::ElementLimit,
            other => Self::Premise(other),
        }
    }
}
impl From<GroupEnumerationError> for SylowCountError {
    fn from(value: GroupEnumerationError) -> Self {
        match value {
            GroupEnumerationError::Limit(limit) => Self::Limit(limit),
            GroupEnumerationError::ElementLimit => Self::ElementLimit,
            GroupEnumerationError::DegreeMismatch => {
                Self::Invalid(SylowCountFailure::DegreeMismatch)
            }
        }
    }
}
// Copying the existing two-order receipt into the independent subgroup premise
// is intentional: all copies and the complete premise replay are admitted.
fn premise(
    group: &OrderCertificate,
    subgroup: &OrderCertificate,
    prime: u128,
    max_elements: usize,
    budget: &mut GroupBudget,
) -> Result<u128, SylowCountError> {
    if group.claimed_order > max_elements as u128 || subgroup.claimed_order > max_elements as u128 {
        return Err(SylowCountError::ElementLimit);
    }
    let (exponent, power) = super::sylow_admitted::prime_part(group.claimed_order, prime, budget)?;
    let receipt = SylowCertificate {
        group_order: budget.clone_order(group)?,
        prime,
        exponent,
        sylow_order: budget.clone_order(subgroup)?,
    };
    receipt.verify_admitted(max_elements, budget)?;
    Ok(power)
}
// Only called after the same-input prime/full-prime-part premise succeeds.
fn count_conditions(
    order: u128,
    prime: u128,
    power: u128,
    count: u128,
) -> Result<(), SylowCountError> {
    if count == 0 || count % prime != 1 {
        return Err(SylowCountError::Invalid(
            SylowCountFailure::NotCongruentToOneModPrime,
        ));
    }
    if !(order / power).is_multiple_of(count) {
        return Err(SylowCountError::Invalid(
            SylowCountFailure::DoesNotDivideCofactor,
        ));
    }
    Ok(())
}
// Both complete orders, action equality and subgroup containment were checked
// by premise before entering this exact conjugate-set computation.
fn exact_count(
    group: &OrderCertificate,
    subgroup: &OrderCertificate,
    max_elements: usize,
    budget: &mut GroupBudget,
) -> Result<u128, SylowCountError> {
    let degree = group.degree;
    let ambient =
        enumerate_group_admitted(&group.original_generators, degree, max_elements, budget)?;
    let elements =
        enumerate_group_admitted(&subgroup.original_generators, degree, max_elements, budget)?;
    if ambient.len() as u128 != group.claimed_order
        || elements.len() as u128 != subgroup.claimed_order
    {
        return Err(SylowCountError::EnumerationMismatch);
    }
    let key_width = elements.len().checked_mul(degree).ok_or(GroupLimit::Work)?;
    let sort_work = elements
        .len()
        .checked_mul(elements.len())
        .and_then(|n| n.checked_mul(degree.max(1)))
        .ok_or(GroupLimit::Work)?;
    let mut distinct = BTreeSet::new();
    for conjugator in &ambient {
        budget.tick(1)?;
        let inverse = budget.inverse(conjugator)?;
        budget.nodes(elements.len())?;
        let mut keys = Vec::with_capacity(elements.len());
        for element in &elements {
            let product = budget.compose(conjugator, element)?;
            let conjugate = budget.compose(&product, &inverse)?;
            keys.push(enumerate::key(&conjugate, degree, budget)?);
        }
        // Conservative comparison-volume admission before sorting nested keys.
        budget.tick(sort_work)?;
        keys.sort();
        enumerate::lookup_work(key_width, distinct.len(), budget)?;
        budget.nodes(1)?;
        distinct.insert(keys);
    }
    Ok(distinct.len() as u128)
}
fn claimed_count(computed: u128, claimed: u128) -> Result<(), SylowCountError> {
    if computed != claimed {
        return Err(SylowCountError::Invalid(SylowCountFailure::CountMismatch {
            computed,
            claimed,
        }));
    }
    Ok(())
}
impl PermutationGroup {
    /// Count all Sylow subgroups by exact conjugation of a checked Sylow subgroup.
    /// Prime arithmetic, independent premise replay, enumerations, retained
    /// nested keys and both receipt copies share the caller's native allowance.
    ///
    /// # Errors
    /// Returns a failed premise, inconsistent enumeration or resource refusal.
    pub fn sylow_count_admitted(
        &self,
        subgroup: &Self,
        prime: u128,
        max_elements: usize,
        budget: &mut GroupBudget,
    ) -> Result<SylowCountCertificate, SylowCountError> {
        let power = premise(
            self.order_certificate(),
            subgroup.order_certificate(),
            prime,
            max_elements,
            budget,
        )?;
        let n_p = exact_count(
            self.order_certificate(),
            subgroup.order_certificate(),
            max_elements,
            budget,
        )?;
        budget.tick(1)?;
        count_conditions(self.order(), prime, power, n_p)?;
        Ok(SylowCountCertificate {
            group_order: budget.clone_order(self.order_certificate())?,
            sylow_order: budget.clone_order(subgroup.order_certificate())?,
            prime,
            n_p,
        })
    }
}
impl SylowCountCertificate {
    /// Independently establish the same-input Sylow premise, check count
    /// arithmetic and recompute every distinct conjugate subgroup exactly.
    ///
    /// # Errors
    /// Returns failed evidence or cumulative/element resource refusal.
    pub fn verify_admitted(
        &self,
        max_elements: usize,
        budget: &mut GroupBudget,
    ) -> Result<(), SylowCountError> {
        let power = premise(
            &self.group_order,
            &self.sylow_order,
            self.prime,
            max_elements,
            budget,
        )?;
        budget.tick(1)?;
        count_conditions(self.group_order.claimed_order, self.prime, power, self.n_p)?;
        let computed = exact_count(&self.group_order, &self.sylow_order, max_elements, budget)?;
        claimed_count(computed, self.n_p)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::permgroup::{GroupLimits, Permutation};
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
    fn genuine_sylow_counts_and_ordinary_subgroup_questions() {
        for (degree, prime, expected) in [(3, 2, 3), (3, 3, 1), (4, 2, 3), (4, 3, 4)] {
            let group = symmetric(degree);
            let (subgroup, _) = group
                .sylow_subgroup_admitted(prime, 24, &mut budget())
                .unwrap();
            let receipt = group
                .sylow_count_admitted(&subgroup, prime, 24, &mut budget())
                .unwrap();
            assert_eq!(receipt.n_p, expected);
            receipt.verify().unwrap();
            receipt.verify_admitted(24, &mut budget()).unwrap();
        }
        let group = symmetric(3);
        assert!(matches!(
            group.sylow_count_admitted(&group, 2, 24, &mut budget()),
            Err(SylowCountError::Premise(_))
        ));
        let other_action = symmetric(2);
        assert!(matches!(
            group.sylow_count_admitted(&other_action, 2, 24, &mut budget()),
            Err(SylowCountError::Premise(SylowCheckError::Invalid(
                super::super::SylowFailure::DegreeMismatch
            )))
        ));
    }
    #[test]
    fn count_arithmetic_and_equality_are_ordinary_scalar_predicates() {
        count_conditions(6, 2, 2, 3).unwrap();
        count_conditions(12, 3, 3, 4).unwrap();
        // Divides the cofactor but fails the prime congruence: each guard
        // must discriminate independently, without assembling a receipt.
        assert_eq!(
            count_conditions(12, 3, 3, 2),
            Err(SylowCountError::Invalid(
                SylowCountFailure::NotCongruentToOneModPrime
            ))
        );
        assert!(count_conditions(6, 2, 2, 0).is_err());
        assert!(count_conditions(6, 2, 2, 2).is_err());
        assert!(count_conditions(12, 3, 3, 7).is_err());
        claimed_count(3, 3).unwrap();
        assert!(claimed_count(3, 1).is_err());
    }
    #[test]
    fn cumulative_count_production_and_replay_boundaries() {
        let group = symmetric(3);
        let (subgroup, _) = group.sylow_subgroup_admitted(2, 6, &mut budget()).unwrap();
        let receipt = group
            .sylow_count_admitted(&subgroup, 2, 6, &mut budget())
            .unwrap();
        for replay in [false, true] {
            let run = |budget: &mut GroupBudget| {
                if replay {
                    receipt.verify_admitted(6, budget)
                } else {
                    group
                        .sylow_count_admitted(&subgroup, 2, 6, budget)
                        .map(|_| ())
                }
            };
            let mut measured = budget();
            run(&mut measured).unwrap();
            let used = measured.usage();
            let exact = GroupLimits {
                max_work: used.work,
                max_images: used.images,
                max_word_codes: used.word_codes,
                max_nodes: used.nodes,
                ..GroupLimits::default()
            };
            run(&mut GroupBudget::new(exact)).unwrap();
            for dimension in 0..4 {
                let mut lower = exact;
                match dimension {
                    0 => lower.max_work -= 1,
                    1 => lower.max_images -= 1,
                    2 => lower.max_word_codes -= 1,
                    _ => lower.max_nodes -= 1,
                }
                assert!(matches!(
                    run(&mut GroupBudget::new(lower)),
                    Err(SylowCountError::Limit(_))
                ));
            }
        }
        assert_eq!(
            receipt.verify_admitted(1, &mut budget()),
            Err(SylowCountError::ElementLimit)
        );
    }
}
