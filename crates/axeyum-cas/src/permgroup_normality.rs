//! Exact finite normality and quotient-order checks with cumulative admission.
use super::{
    GroupBudget, GroupCheckError, GroupEnumerationError, GroupLimit, NormalityCertificate,
    NormalityFailure, OrderCertificate, Permutation, PermutationGroup, QuotientOrderCertificate,
    QuotientOrderFailure, enumerate, enumerate_group_admitted,
};

/// Admission refusal or a failed normality/quotient-order obligation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NormalityError {
    /// Shared cumulative native allowance exhausted.
    Limit(GroupLimit),
    /// A complete enumeration exceeds the caller's ceiling.
    ElementLimit,
    /// Ambient and subgroup actions differ.
    DegreeMismatch,
    /// Normality evidence failed independent checking.
    Invalid(NormalityFailure),
    /// Enumeration cardinality differs from a complete source order.
    EnumerationMismatch,
    /// A quotient was requested for a non-normal subgroup.
    NotNormal,
    /// The quotient-order arithmetic obligation failed.
    Quotient(QuotientOrderFailure),
}
impl From<GroupLimit> for NormalityError {
    fn from(value: GroupLimit) -> Self {
        Self::Limit(value)
    }
}
impl From<GroupEnumerationError> for NormalityError {
    fn from(value: GroupEnumerationError) -> Self {
        match value {
            GroupEnumerationError::Limit(limit) => Self::Limit(limit),
            GroupEnumerationError::ElementLimit => Self::ElementLimit,
            GroupEnumerationError::DegreeMismatch => Self::DegreeMismatch,
        }
    }
}
fn same_action(left: usize, right: usize) -> Result<(), NormalityError> {
    if left != right {
        return Err(NormalityError::DegreeMismatch);
    }
    Ok(())
}
fn cardinality(actual: usize, expected: u128) -> Result<(), NormalityError> {
    if actual as u128 != expected {
        return Err(NormalityError::EnumerationMismatch);
    }
    Ok(())
}
fn order_check(
    order: &OrderCertificate,
    failure: NormalityFailure,
    budget: &mut GroupBudget,
) -> Result<(), NormalityError> {
    order.verify_admitted(budget).map_err(|error| match error {
        GroupCheckError::Limit(limit) => NormalityError::Limit(limit),
        GroupCheckError::Invalid(_) => NormalityError::Invalid(failure),
    })
}
fn keys(
    elements: &[Permutation],
    degree: usize,
    budget: &mut GroupBudget,
) -> Result<Vec<Vec<usize>>, NormalityError> {
    budget.nodes(elements.len())?;
    elements
        .iter()
        .map(|p| enumerate::key(p, degree, budget).map_err(Into::into))
        .collect()
}
fn contains(
    keys: &[Vec<usize>],
    subject: &Permutation,
    degree: usize,
    budget: &mut GroupBudget,
) -> Result<bool, NormalityError> {
    same_action(degree, subject.len())?;
    let key = enumerate::key(subject, degree, budget)?;
    enumerate::lookup_work(degree, keys.len(), budget)?;
    Ok(keys.binary_search(&key).is_ok())
}
struct Domain {
    ambient: Vec<Permutation>,
    subgroup: Vec<Permutation>,
    ambient_keys: Vec<Vec<usize>>,
    subgroup_keys: Vec<Vec<usize>>,
    degree: usize,
}
fn domain(
    ambient: &OrderCertificate,
    subgroup: &OrderCertificate,
    max_elements: usize,
    budget: &mut GroupBudget,
) -> Result<Domain, NormalityError> {
    same_action(ambient.degree, subgroup.degree)?;
    if ambient.claimed_order > max_elements as u128 || subgroup.claimed_order > max_elements as u128
    {
        return Err(NormalityError::ElementLimit);
    }
    let degree = ambient.degree;
    let g = enumerate_group_admitted(&ambient.original_generators, degree, max_elements, budget)?;
    let h = enumerate_group_admitted(&subgroup.original_generators, degree, max_elements, budget)?;
    cardinality(g.len(), ambient.claimed_order)?;
    cardinality(h.len(), subgroup.claimed_order)?;
    let ambient_keys = keys(&g, degree, budget)?;
    let subgroup_keys = keys(&h, degree, budget)?;
    for generator in &subgroup.original_generators {
        if !contains(&ambient_keys, generator, degree, budget)? {
            return Err(NormalityError::Invalid(
                NormalityFailure::SubgroupNotContainedInGroup,
            ));
        }
    }
    Ok(Domain {
        ambient: g,
        subgroup: h,
        ambient_keys,
        subgroup_keys,
        degree,
    })
}
fn conjugate(
    g: &Permutation,
    h: &Permutation,
    gi: &Permutation,
    budget: &mut GroupBudget,
) -> Result<Permutation, NormalityError> {
    let product = budget.compose(g, h)?;
    Ok(budget.compose(&product, gi)?)
}
fn escaping_pair(
    action: &Domain,
    budget: &mut GroupBudget,
) -> Result<Option<(usize, usize)>, NormalityError> {
    for (i, g) in action.ambient.iter().enumerate() {
        budget.tick(1)?;
        let gi = budget.inverse(g)?;
        for (j, h) in action.subgroup.iter().enumerate() {
            budget.tick(1)?;
            let image = conjugate(g, h, &gi, budget)?;
            if !contains(&action.subgroup_keys, &image, action.degree, budget)? {
                return Ok(Some((i, j)));
            }
        }
    }
    Ok(None)
}
impl PermutationGroup {
    /// Decide normality by exact conjugation under one shared native budget.
    ///
    /// # Errors
    /// Returns incompatible actions, containment failure or resource refusal.
    pub fn is_normal_admitted(
        &self,
        subgroup: &Self,
        max_elements: usize,
        budget: &mut GroupBudget,
    ) -> Result<NormalityCertificate, NormalityError> {
        let action = domain(
            self.order_certificate(),
            subgroup.order_certificate(),
            max_elements,
            budget,
        )?;
        let witness = escaping_pair(&action, budget)?;
        let group_order = budget.clone_order(self.order_certificate())?;
        let subgroup_order = budget.clone_order(subgroup.order_certificate())?;
        Ok(match witness {
            None => NormalityCertificate::Normal {
                group_order,
                subgroup_order,
            },
            Some((g, h)) => NormalityCertificate::NotNormal {
                group_order,
                subgroup_order,
                conjugating_element: budget.clone_perm(&action.ambient[g])?,
                subgroup_element: budget.clone_perm(&action.subgroup[h])?,
            },
        })
    }
    /// Return the exact quotient order, composing admitted normality.
    ///
    /// # Errors
    /// Returns non-normality, invalid input or shared resource refusal.
    pub fn quotient_order_admitted(
        &self,
        subgroup: &Self,
        max_elements: usize,
        budget: &mut GroupBudget,
    ) -> Result<QuotientOrderCertificate, NormalityError> {
        let normality = self.is_normal_admitted(subgroup, max_elements, budget)?;
        let NormalityCertificate::Normal {
            group_order,
            subgroup_order,
        } = &normality
        else {
            return Err(NormalityError::NotNormal);
        };
        let quotient_order = quotient(
            group_order.claimed_order,
            subgroup_order.claimed_order,
            budget,
        )?;
        Ok(QuotientOrderCertificate {
            normality,
            quotient_order,
        })
    }
}
impl NormalityCertificate {
    /// Independently verify complete orders, containment and the conjugation claim.
    ///
    /// # Errors
    /// Returns failed mathematical obligations or cumulative admission refusal.
    pub fn verify_admitted(
        &self,
        max_elements: usize,
        budget: &mut GroupBudget,
    ) -> Result<(), NormalityError> {
        let (g, h) = match self {
            Self::Normal {
                group_order,
                subgroup_order,
            }
            | Self::NotNormal {
                group_order,
                subgroup_order,
                ..
            } => (group_order, subgroup_order),
        };
        same_action(g.degree, h.degree)?;
        order_check(g, NormalityFailure::GroupCertificateInvalid, budget)?;
        order_check(h, NormalityFailure::SubgroupCertificateInvalid, budget)?;
        let action = domain(g, h, max_elements, budget)?;
        match self {
            Self::Normal { .. } => {
                if escaping_pair(&action, budget)?.is_some() {
                    return Err(NormalityError::Invalid(NormalityFailure::NotActuallyNormal));
                }
            }
            Self::NotNormal {
                conjugating_element,
                subgroup_element,
                ..
            } => {
                if !contains(
                    &action.ambient_keys,
                    conjugating_element,
                    action.degree,
                    budget,
                )? {
                    return Err(NormalityError::Invalid(
                        NormalityFailure::ConjugatingElementNotInGroup,
                    ));
                }
                if !contains(
                    &action.subgroup_keys,
                    subgroup_element,
                    action.degree,
                    budget,
                )? {
                    return Err(NormalityError::Invalid(
                        NormalityFailure::SubgroupElementNotInSubgroup,
                    ));
                }
                let gi = budget.inverse(conjugating_element)?;
                let image = conjugate(conjugating_element, subgroup_element, &gi, budget)?;
                if contains(&action.subgroup_keys, &image, action.degree, budget)? {
                    return Err(NormalityError::Invalid(
                        NormalityFailure::WitnessActuallyNormal,
                    ));
                }
            }
        }
        Ok(())
    }
}
fn quotient(group: u128, subgroup: u128, budget: &mut GroupBudget) -> Result<u128, NormalityError> {
    budget.tick(1)?;
    if subgroup == 0 || !group.is_multiple_of(subgroup) {
        return Err(NormalityError::Quotient(
            QuotientOrderFailure::SubgroupOrderDoesNotDivideGroupOrder,
        ));
    }
    Ok(group / subgroup)
}
impl QuotientOrderCertificate {
    /// Replay admitted normality and independently check exact quotient arithmetic.
    ///
    /// # Errors
    /// Returns invalid evidence, non-normality or cumulative resource refusal.
    pub fn verify_admitted(
        &self,
        max_elements: usize,
        budget: &mut GroupBudget,
    ) -> Result<(), NormalityError> {
        self.normality.verify_admitted(max_elements, budget)?;
        let NormalityCertificate::Normal {
            group_order,
            subgroup_order,
        } = &self.normality
        else {
            return Err(NormalityError::NotNormal);
        };
        let computed = quotient(
            group_order.claimed_order,
            subgroup_order.claimed_order,
            budget,
        )?;
        if computed != self.quotient_order {
            return Err(NormalityError::Quotient(
                QuotientOrderFailure::QuotientOrderMismatch {
                    computed,
                    claimed: self.quotient_order,
                },
            ));
        }
        Ok(())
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
    fn genuine_normal_and_non_normal_receipts_replay() {
        for degree in 0..=4 {
            let ambient = symmetric(degree);
            let trivial = group(degree, &[]);
            for subgroup in [&ambient, &trivial] {
                let receipt = ambient
                    .is_normal_admitted(subgroup, 24, &mut budget())
                    .unwrap();
                assert!(matches!(receipt, NormalityCertificate::Normal { .. }));
                receipt.verify_admitted(24, &mut budget()).unwrap();
                receipt.verify().unwrap();
                let quotient = ambient
                    .quotient_order_admitted(subgroup, 24, &mut budget())
                    .unwrap();
                assert_eq!(quotient.quotient_order, ambient.order() / subgroup.order());
                quotient.verify_admitted(24, &mut budget()).unwrap();
                quotient.verify().unwrap();
            }
        }
        let ambient = symmetric(3);
        let cyclic = group(3, &[vec![0, 1, 2]]);
        let receipt = ambient
            .is_normal_admitted(&cyclic, 6, &mut budget())
            .unwrap();
        assert!(matches!(receipt, NormalityCertificate::Normal { .. }));
        receipt.verify_admitted(6, &mut budget()).unwrap();
        assert_eq!(
            ambient
                .quotient_order_admitted(&cyclic, 6, &mut budget())
                .unwrap()
                .quotient_order,
            2
        );
        let reflection = group(3, &[vec![0, 1]]);
        let receipt = ambient
            .is_normal_admitted(&reflection, 6, &mut budget())
            .unwrap();
        assert!(matches!(receipt, NormalityCertificate::NotNormal { .. }));
        receipt.verify_admitted(6, &mut budget()).unwrap();
        receipt.verify().unwrap();
        assert_eq!(
            ambient.quotient_order_admitted(&reflection, 6, &mut budget()),
            Err(NormalityError::NotNormal)
        );
    }
    #[test]
    fn ordinary_domain_and_arithmetic_predicates() {
        assert_eq!(same_action(2, 3), Err(NormalityError::DegreeMismatch));
        same_action(0, 0).unwrap();
        assert_eq!(cardinality(2, 3), Err(NormalityError::EnumerationMismatch));
        cardinality(3, 3).unwrap();
        assert_eq!(quotient(6, 3, &mut budget()).unwrap(), 2);
        for divisor in [0, 4] {
            assert_eq!(
                quotient(6, divisor, &mut budget()),
                Err(NormalityError::Quotient(
                    QuotientOrderFailure::SubgroupOrderDoesNotDivideGroupOrder
                ))
            );
        }
        let subgroup = group(3, &[vec![0, 1]]);
        let elements =
            enumerate_group_admitted(subgroup.generators(), 3, 6, &mut budget()).unwrap();
        let images = keys(&elements, 3, &mut budget()).unwrap();
        assert!(
            contains(
                &images,
                &Permutation::from_cycles(&[vec![0, 1]], 3).unwrap(),
                3,
                &mut budget()
            )
            .unwrap()
        );
        assert!(
            !contains(
                &images,
                &Permutation::from_cycles(&[vec![0, 1, 2]], 3).unwrap(),
                3,
                &mut budget()
            )
            .unwrap()
        );
    }
    #[test]
    fn genuine_inputs_refuse_incompatible_or_unadmitted_domains() {
        let ambient = symmetric(3);
        assert_eq!(
            ambient.is_normal_admitted(&symmetric(2), 6, &mut budget()),
            Err(NormalityError::DegreeMismatch)
        );
        let smaller = group(3, &[vec![0, 1]]);
        let outside = group(3, &[vec![0, 1, 2]]);
        assert_eq!(
            smaller.is_normal_admitted(&outside, 6, &mut budget()),
            Err(NormalityError::Invalid(
                NormalityFailure::SubgroupNotContainedInGroup
            ))
        );
        assert_eq!(
            ambient.is_normal_admitted(&smaller, 5, &mut budget()),
            Err(NormalityError::ElementLimit)
        );
        let receipt = ambient
            .is_normal_admitted(&smaller, 6, &mut budget())
            .unwrap();
        assert_eq!(
            receipt.verify_admitted(5, &mut budget()),
            Err(NormalityError::ElementLimit)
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
    fn production_and_replay_share_cumulative_admission() {
        let ambient = symmetric(3);
        let subgroup = group(3, &[vec![0, 1, 2]]);
        let mut measured = budget();
        let receipt = ambient
            .is_normal_admitted(&subgroup, 6, &mut measured)
            .unwrap();
        let exact = limits(measured.usage());
        let mut shared = GroupBudget::new(exact);
        ambient
            .is_normal_admitted(&subgroup, 6, &mut shared)
            .unwrap();
        assert!(matches!(
            ambient.is_normal_admitted(&subgroup, 6, &mut shared),
            Err(NormalityError::Limit(_))
        ));
        let mut measured = budget();
        receipt.verify_admitted(6, &mut measured).unwrap();
        let replay = limits(measured.usage());
        receipt
            .verify_admitted(6, &mut GroupBudget::new(replay))
            .unwrap();
        for profile in [exact, replay] {
            for dimension in 0..5 {
                let mut reduced = profile;
                match dimension {
                    0 => reduced.max_degree -= 1,
                    1 => reduced.max_work -= 1,
                    2 => reduced.max_images -= 1,
                    3 => reduced.max_word_codes -= 1,
                    _ => reduced.max_nodes -= 1,
                }
                let result = if profile == exact {
                    ambient
                        .is_normal_admitted(&subgroup, 6, &mut GroupBudget::new(reduced))
                        .map(|_| ())
                } else {
                    receipt.verify_admitted(6, &mut GroupBudget::new(reduced))
                };
                assert!(
                    matches!(result, Err(NormalityError::Limit(_))),
                    "dimension {dimension}: {result:?}"
                );
            }
        }
        let quotient = ambient
            .quotient_order_admitted(&subgroup, 6, &mut budget())
            .unwrap();
        let mut measured = budget();
        quotient.verify_admitted(6, &mut measured).unwrap();
        let mut shared = GroupBudget::new(limits(measured.usage()));
        quotient.verify_admitted(6, &mut shared).unwrap();
        assert!(matches!(
            quotient.verify_admitted(6, &mut shared),
            Err(NormalityError::Limit(_))
        ));
    }
}
