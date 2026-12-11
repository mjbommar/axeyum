//! Positive isomorphism replay with cumulative native admission.
use super::{IsoCertificate, IsoFailure, Relator};
use crate::permgroup::{
    BTreeSet, GroupBudget, GroupCheckError, GroupLimit, OrderCertificate, Permutation, SiftOutcome,
    admitted, element_order,
};

/// Why admitted positive isomorphism replay declined or rejected a receipt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IsoCheckError {
    /// The shared request allowance was exhausted.
    Limit(GroupLimit),
    /// An existing mathematical receipt obligation failed.
    Invalid(IsoFailure),
    /// An exact element order exceeded the native integer representation.
    ElementOrderOverflow,
    /// A relation could not be derived within the native representation.
    RelationConstructionFailed,
}
impl From<GroupLimit> for IsoCheckError {
    fn from(value: GroupLimit) -> Self {
        Self::Limit(value)
    }
}
fn order_check(
    receipt: &OrderCertificate,
    failure: IsoFailure,
    budget: &mut GroupBudget,
) -> Result<(), IsoCheckError> {
    receipt
        .verify_admitted(budget)
        .map_err(|error| match error {
            GroupCheckError::Limit(limit) => IsoCheckError::Limit(limit),
            GroupCheckError::Invalid(_) => IsoCheckError::Invalid(failure),
        })
}
fn same_images(
    left: &[Permutation],
    right: &[Permutation],
    budget: &mut GroupBudget,
) -> Result<bool, GroupLimit> {
    budget.tick(1)?;
    if left.len() != right.len() {
        return Ok(false);
    }
    for (a, b) in left.iter().zip(right) {
        budget.tick(a.len().saturating_add(1))?;
        if a != b {
            return Ok(false);
        }
    }
    Ok(true)
}
fn code(index: usize, inverse: bool) -> Result<i64, IsoCheckError> {
    let value = i64::try_from(index).map_err(|_| IsoCheckError::RelationConstructionFailed)?;
    Ok(if inverse { !value } else { value })
}
fn signed_relation(
    word_p: &[usize],
    index: usize,
    word_x: &[usize],
    factorization: &[usize],
    budget: &mut GroupBudget,
) -> Result<Relator, IsoCheckError> {
    let length = word_p
        .len()
        .checked_add(1)
        .and_then(|n| n.checked_add(word_x.len()))
        .and_then(|n| n.checked_add(factorization.len()))
        .ok_or(GroupLimit::WordCodes)?;
    budget.slots(length)?;
    budget.nodes(1)?;
    let mut relation = Vec::with_capacity(length);
    for &i in word_p.iter().rev() {
        relation.push(code(i, true)?);
    }
    relation.push(code(index, false)?);
    for &i in word_x {
        relation.push(code(i, false)?);
    }
    for &i in factorization.iter().rev() {
        relation.push(code(i, true)?);
    }
    Ok(relation)
}
// Input order is checked by the caller before indexed chain access. The output
// matches the legacy sorted Schreier relators; no producer completion flag is
// reused. Temporary words and conservative tree comparisons are admitted too.
pub(super) fn relators(
    order: &OrderCertificate,
    budget: &mut GroupBudget,
) -> Result<Vec<Relator>, IsoCheckError> {
    let degree = order.degree;
    let generators = &order.strong_generators;
    budget.nodes(1)?;
    let mut result: BTreeSet<Relator> = BTreeSet::new();
    for level in 0..order.base.len() {
        budget.tick(1)?;
        budget.nodes(1)?;
        budget.slots(generators.len())?;
        let mut indices = Vec::with_capacity(generators.len());
        for (index, generator) in generators.iter().enumerate() {
            if budget.fixes(generator, &order.base[..level])? {
                indices.push(index);
            }
        }
        let orbit = &order.transversals[level];
        for (&point, word_x) in orbit {
            budget.tick(1)?;
            let Some(tx) = budget.product(generators, word_x, degree)? else {
                return Err(IsoCheckError::RelationConstructionFailed);
            };
            for &index in &indices {
                budget.tick(1)?;
                let generator = &generators[index];
                let image = generator
                    .apply(point)
                    .ok_or(IsoCheckError::RelationConstructionFailed)?;
                budget.tick(orbit.len())?;
                let word_p = orbit
                    .get(&image)
                    .ok_or(IsoCheckError::RelationConstructionFailed)?;
                let tp = budget
                    .product(generators, word_p, degree)?
                    .ok_or(IsoCheckError::RelationConstructionFailed)?;
                let sx = budget.compose(generator, &tx)?;
                let inverse = budget.inverse(&tp)?;
                let schreier = budget.compose(&inverse, &sx)?;
                let SiftOutcome::Success { factorization } = admitted::trace(
                    &schreier,
                    &order.base,
                    &order.transversals,
                    generators,
                    degree,
                    budget,
                )?
                else {
                    return Err(IsoCheckError::RelationConstructionFailed);
                };
                let relation = signed_relation(word_p, index, word_x, &factorization, budget)?;
                budget.nodes(1)?;
                for retained in &result {
                    budget.tick(retained.len().min(relation.len()).saturating_add(1))?;
                }
                result.insert(relation);
            }
        }
    }
    budget.nodes(result.len().checked_add(1).ok_or(GroupLimit::Nodes)?)?;
    Ok(result.into_iter().collect())
}
impl IsoCertificate {
    /// Check all positive-isomorphism obligations under one shared allowance.
    ///
    /// # Errors
    /// Returns a resource/representation decline or the failed native receipt
    /// obligation. This does not perform isomorphism search or kernel admission.
    pub fn verify_admitted(&self, budget: &mut GroupBudget) -> Result<(), IsoCheckError> {
        use IsoFailure as F;
        order_check(&self.left, F::LeftCertificateInvalid, budget)?;
        order_check(&self.right, F::RightCertificateInvalid, budget)?;
        order_check(&self.image_order, F::ImageCertificateInvalid, budget)?;
        budget.tick(4)?;
        if self.left.claimed_order != self.right.claimed_order {
            return Err(IsoCheckError::Invalid(F::OrderMismatch));
        }
        if self.generator_images.len() != self.left.strong_generators.len() {
            return Err(IsoCheckError::Invalid(F::ImageCountMismatch));
        }
        for image in &self.generator_images {
            budget.tick(1)?;
            if image.len() != self.right.degree {
                return Err(IsoCheckError::Invalid(F::ImageDegreeMismatch));
            }
        }
        if self.image_order.degree != self.right.degree
            || !same_images(
                &self.image_order.original_generators,
                &self.generator_images,
                budget,
            )?
        {
            return Err(IsoCheckError::Invalid(F::ImageCertificateMismatch));
        }
        for image in &self.generator_images {
            if let SiftOutcome::Failure { .. } = admitted::trace(
                image,
                &self.right.base,
                &self.right.transversals,
                &self.right.strong_generators,
                self.right.degree,
                budget,
            )? {
                return Err(IsoCheckError::Invalid(F::ImageNotInGroup));
            }
        }
        for (index, (generator, image)) in self
            .left
            .strong_generators
            .iter()
            .zip(&self.generator_images)
            .enumerate()
        {
            let left = element_order::order(generator, budget)?
                .ok_or(IsoCheckError::ElementOrderOverflow)?;
            let right =
                element_order::order(image, budget)?.ok_or(IsoCheckError::ElementOrderOverflow)?;
            if left != right {
                return Err(IsoCheckError::Invalid(F::ElementOrderNotPreserved {
                    index,
                }));
            }
        }
        for (relator_index, relation) in relators(&self.left, budget)?.iter().enumerate() {
            let product = budget
                .signed_product(&self.generator_images, relation, self.right.degree)?
                .ok_or(IsoCheckError::Invalid(F::RelationNotPreserved {
                    relator_index,
                }))?;
            if !budget.identity_test(&product, self.right.degree)? {
                return Err(IsoCheckError::Invalid(F::RelationNotPreserved {
                    relator_index,
                }));
            }
        }
        budget.tick(1)?;
        if self.image_order.claimed_order != self.right.claimed_order {
            return Err(IsoCheckError::Invalid(F::ImageNotFullOrder));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::permgroup::{GroupLimits, IsomorphismDecision, PermutationGroup, isomorphism};
    fn group(degree: usize) -> PermutationGroup {
        let generators = if degree < 2 {
            vec![]
        } else {
            vec![
                Permutation::from_cycles(&[(0..degree).collect()], degree).unwrap(),
                Permutation::from_cycles(&[vec![0, 1]], degree).unwrap(),
            ]
        };
        PermutationGroup::from_generators(generators, degree).unwrap()
    }
    fn receipt() -> IsoCertificate {
        let left = group(3);
        let right = PermutationGroup::from_generators(
            vec![
                Permutation::from_cycles(&[vec![0, 2]], 4).unwrap(),
                Permutation::from_cycles(&[vec![1, 2]], 4).unwrap(),
            ],
            4,
        )
        .unwrap();
        let IsomorphismDecision::Isomorphic(receipt) = isomorphism(&left, &right) else {
            panic!("genuine S3 actions are isomorphic")
        };
        *receipt
    }
    #[test]
    fn genuine_relators_match_legacy_and_evaluate_to_identity() {
        for degree in [0, 1, 3, 4] {
            let source = group(degree);
            let order = source.order_certificate();
            let relations = relators(order, &mut GroupBudget::new(GroupLimits::default())).unwrap();
            assert_eq!(relations, super::super::schreier_relators(order));
            for relation in relations {
                let value = crate::permgroup::signed_word_to_perm(
                    &order.strong_generators,
                    &relation,
                    degree,
                )
                .unwrap();
                assert!(crate::permgroup::is_identity(&value, degree));
            }
        }
    }
    #[test]
    fn genuine_different_actions_replay_all_positive_obligations() {
        let receipt = receipt();
        assert_ne!(receipt.left.degree, receipt.right.degree);
        receipt.verify().unwrap();
        receipt
            .verify_admitted(&mut GroupBudget::new(GroupLimits::default()))
            .unwrap();
    }
    #[test]
    fn ordered_image_lists_use_exact_source_equality() {
        let source = group(3);
        let generators = source.generators();
        let mut budget = GroupBudget::new(GroupLimits::default());
        assert!(same_images(generators, generators, &mut budget).unwrap());
        let reversed: Vec<_> = generators.iter().rev().cloned().collect();
        assert!(!same_images(generators, &reversed, &mut budget).unwrap());
        assert!(!same_images(generators, &generators[..1], &mut budget).unwrap());
    }
    #[test]
    fn relation_word_growth_spends_admission() {
        let source = PermutationGroup::from_generators(
            vec![Permutation::from_cycles(&[vec![0, 1, 2]], 3).unwrap()],
            3,
        )
        .unwrap();
        source.order_certificate().verify().unwrap();
        let limits = GroupLimits {
            max_word_codes: 3,
            ..GroupLimits::default()
        };
        let mut measured = GroupBudget::new(limits);
        let relation = signed_relation(&[], 0, &[0, 0], &[], &mut measured).unwrap();
        assert_eq!(relation, vec![0, 0, 0]);
        assert!(super::super::schreier_relators(source.order_certificate()).contains(&relation));
        assert!(crate::permgroup::is_identity(
            &crate::permgroup::signed_word_to_perm(
                &source.order_certificate().strong_generators,
                &relation,
                3
            )
            .unwrap(),
            3
        ));
        assert_eq!(measured.usage().word_codes, 3);
        assert_eq!(
            signed_relation(&[], 0, &[0, 0], &[], &mut measured),
            Err(IsoCheckError::Limit(GroupLimit::WordCodes))
        );
        let mut lower = GroupBudget::new(GroupLimits {
            max_word_codes: 2,
            ..limits
        });
        assert_eq!(
            signed_relation(&[], 0, &[0, 0], &[], &mut lower),
            Err(IsoCheckError::Limit(GroupLimit::WordCodes))
        );
        assert_eq!(lower.usage(), crate::permgroup::GroupUsage::default());
    }
    #[test]
    fn exact_lower_and_shared_work_allowances() {
        let receipt = receipt();
        let mut measured = GroupBudget::new(GroupLimits::default());
        receipt.verify_admitted(&mut measured).unwrap();
        let work = measured.usage().work;
        let limits = GroupLimits {
            max_work: work,
            ..GroupLimits::default()
        };
        let mut exact = GroupBudget::new(limits);
        receipt.verify_admitted(&mut exact).unwrap();
        assert_eq!(
            receipt.verify_admitted(&mut exact),
            Err(IsoCheckError::Limit(GroupLimit::Work))
        );
        let mut lower = GroupBudget::new(GroupLimits {
            max_work: work - 1,
            ..limits
        });
        assert_eq!(
            receipt.verify_admitted(&mut lower),
            Err(IsoCheckError::Limit(GroupLimit::Work))
        );
        assert!(
            measured.usage().images > 0
                && measured.usage().word_codes > 0
                && measured.usage().nodes > 0
        );
    }
}
