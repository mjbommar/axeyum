//! Cumulative admission for Sylow subgroup evidence.
use super::{
    GroupBudget, GroupCheckError, GroupLimit, OrderCertificate, SiftOutcome, SylowCertificate,
    SylowFailure, admitted,
};

/// A mathematical rejection or cumulative resource refusal during Sylow replay.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SylowCheckError {
    /// The caller's shared native allowance was exhausted.
    Limit(GroupLimit),
    /// A complete group order exceeds the explicit finite element ceiling.
    ElementLimit,
    /// The requested base is not a prime.
    InvalidPrime,
    /// An independently checked mathematical obligation failed.
    Invalid(SylowFailure),
}
impl From<GroupLimit> for SylowCheckError {
    fn from(value: GroupLimit) -> Self {
        Self::Limit(value)
    }
}
fn order_check(
    order: &OrderCertificate,
    failure: SylowFailure,
    budget: &mut GroupBudget,
) -> Result<(), SylowCheckError> {
    order.verify_admitted(budget).map_err(|error| match error {
        GroupCheckError::Limit(limit) => SylowCheckError::Limit(limit),
        GroupCheckError::Invalid(_) => SylowCheckError::Invalid(failure),
    })
}
// The caller admits the order ceiling before this arithmetic. Trial division
// establishes primality explicitly without entering unconfigured factorization.
pub(super) fn prime_part(
    order: u128,
    prime: u128,
    budget: &mut GroupBudget,
) -> Result<(u32, u128), SylowCheckError> {
    budget.tick(1)?;
    if prime < 2 {
        return Err(SylowCheckError::InvalidPrime);
    }
    if prime > order || !order.is_multiple_of(prime) {
        return Err(SylowCheckError::Invalid(
            SylowFailure::PrimeDoesNotDivideOrder,
        ));
    }
    let mut divisor = 2_u128;
    while divisor <= prime / divisor {
        budget.tick(1)?;
        if prime.is_multiple_of(divisor) {
            return Err(SylowCheckError::InvalidPrime);
        }
        divisor += 1;
    }
    let mut remaining = order;
    let mut exponent = 0_u32;
    let mut power = 1_u128;
    loop {
        budget.tick(1)?;
        if !remaining.is_multiple_of(prime) {
            break;
        }
        remaining /= prime;
        exponent += 1;
        power = power
            .checked_mul(prime)
            .ok_or(SylowCheckError::Invalid(SylowFailure::Overflow))?;
    }
    Ok((exponent, power))
}
impl SylowCertificate {
    /// Check complete source/subgroup orders, prime domain, full prime part and
    /// subgroup-generator containment using one cumulative native allowance.
    /// The finite element ceiling bounds each order before prime arithmetic.
    ///
    /// # Errors
    /// Returns a resource refusal or the first failed mathematical obligation.
    pub fn verify_admitted(
        &self,
        max_elements: usize,
        budget: &mut GroupBudget,
    ) -> Result<(), SylowCheckError> {
        if self.group_order.claimed_order > max_elements as u128
            || self.sylow_order.claimed_order > max_elements as u128
        {
            return Err(SylowCheckError::ElementLimit);
        }
        order_check(
            &self.group_order,
            SylowFailure::GroupCertificateInvalid,
            budget,
        )?;
        order_check(
            &self.sylow_order,
            SylowFailure::SylowCertificateInvalid,
            budget,
        )?;
        if self.group_order.degree != self.sylow_order.degree {
            return Err(SylowCheckError::Invalid(SylowFailure::DegreeMismatch));
        }
        let (expected, power) = prime_part(self.group_order.claimed_order, self.prime, budget)?;
        if expected != self.exponent {
            return Err(SylowCheckError::Invalid(SylowFailure::ExponentMismatch {
                expected,
                claimed: self.exponent,
            }));
        }
        if power != self.sylow_order.claimed_order {
            return Err(SylowCheckError::Invalid(
                SylowFailure::OrderIsNotFullPPart {
                    computed: power,
                    claimed: self.sylow_order.claimed_order,
                },
            ));
        }
        budget.tick(self.sylow_order.original_generators.len())?;
        for generator in &self.sylow_order.original_generators {
            if generator.len() != self.group_order.degree {
                return Err(SylowCheckError::Invalid(SylowFailure::GeneratorNotInGroup));
            }
            if let SiftOutcome::Failure { .. } = admitted::trace(
                generator,
                &self.group_order.base,
                &self.group_order.transversals,
                &self.group_order.strong_generators,
                self.group_order.degree,
                budget,
            )? {
                return Err(SylowCheckError::Invalid(SylowFailure::GeneratorNotInGroup));
            }
        }
        Ok(())
    }
}

/// A resource refusal or failure of admitted Sylow subgroup construction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SylowBuildError {
    /// The shared native allowance was exhausted.
    Limit(GroupLimit),
    /// A prime-domain or finite-order precondition failed.
    Check(SylowCheckError),
    /// Admitted subgroup construction failed.
    Source(super::GroupBuildError),
    /// Exact enumeration or element order disagrees with the ambient order.
    EnumerationMismatch,
    /// No candidate grows the subgroup toward the full prime part.
    ConstructionFailed,
}
impl From<GroupLimit> for SylowBuildError {
    fn from(value: GroupLimit) -> Self {
        Self::Limit(value)
    }
}
impl From<SylowCheckError> for SylowBuildError {
    fn from(value: SylowCheckError) -> Self {
        match value {
            SylowCheckError::Limit(limit) => Self::Limit(limit),
            other => Self::Check(other),
        }
    }
}
impl From<super::GroupBuildError> for SylowBuildError {
    fn from(value: super::GroupBuildError) -> Self {
        match value {
            super::GroupBuildError::Limit(limit) => Self::Limit(limit),
            other => Self::Source(other),
        }
    }
}
fn prime_power(mut order: u128, prime: u128, budget: &mut GroupBudget) -> Result<bool, GroupLimit> {
    loop {
        budget.tick(1)?;
        if order == 1 {
            return Ok(true);
        }
        if order == 0 || !order.is_multiple_of(prime) {
            return Ok(false);
        }
        order /= prime;
    }
}
fn clone_generators(
    generators: &[super::Permutation],
    budget: &mut GroupBudget,
) -> Result<Vec<super::Permutation>, GroupLimit> {
    budget.nodes(generators.len())?;
    generators
        .iter()
        .map(|generator| budget.clone_perm(generator))
        .collect()
}
// Cycle traversal and checked LCM share the caller's cumulative allowance.
fn element_order(
    element: &super::Permutation,
    ambient_order: u128,
    budget: &mut GroupBudget,
) -> Result<u128, SylowBuildError> {
    super::element_order::order(element, budget)?
        .filter(|&order| order <= ambient_order)
        .ok_or(SylowBuildError::EnumerationMismatch)
}
impl super::PermutationGroup {
    /// Construct a Sylow subgroup with one cumulative native allowance.
    /// Canonical enumeration, element orders, candidate copies, membership and
    /// repeated admitted subgroup construction all consume the same budget.
    ///
    /// # Errors
    /// Returns a prime-domain/resource refusal or failed exact construction.
    pub fn sylow_subgroup_admitted(
        &self,
        prime: u128,
        max_elements: usize,
        budget: &mut GroupBudget,
    ) -> Result<(Self, SylowCertificate), SylowBuildError> {
        if self.order() > max_elements as u128 {
            return Err(SylowCheckError::ElementLimit.into());
        }
        let (exponent, target) = prime_part(self.order(), prime, budget)?;
        let elements =
            super::enumerate_group_admitted(self.generators(), self.degree(), max_elements, budget)
                .map_err(|error| match error {
                    super::GroupEnumerationError::Limit(limit) => SylowBuildError::Limit(limit),
                    super::GroupEnumerationError::ElementLimit => {
                        SylowBuildError::Check(SylowCheckError::ElementLimit)
                    }
                    super::GroupEnumerationError::DegreeMismatch => SylowBuildError::Check(
                        SylowCheckError::Invalid(SylowFailure::DegreeMismatch),
                    ),
                })?;
        if elements.len() as u128 != self.order() {
            return Err(SylowBuildError::EnumerationMismatch);
        }
        let mut candidates = Vec::new();
        for element in &elements {
            let order = element_order(element, self.order(), budget)?;
            if order > 1 && prime_power(order, prime, budget)? {
                budget.nodes(1)?;
                candidates.push(budget.clone_perm(element)?);
            }
        }
        let mut subgroup = Self::from_generators_admitted(Vec::new(), self.degree(), budget)?;
        while subgroup.order() < target {
            let mut progressed = false;
            for candidate in &candidates {
                budget.tick(1)?;
                let chain = subgroup.order_certificate();
                if matches!(
                    admitted::trace(
                        candidate,
                        &chain.base,
                        &chain.transversals,
                        &chain.strong_generators,
                        self.degree(),
                        budget
                    )?,
                    SiftOutcome::Success { .. }
                ) {
                    continue;
                }
                let mut generators = clone_generators(subgroup.generators(), budget)?;
                budget.nodes(1)?;
                generators.push(budget.clone_perm(candidate)?);
                let grown = Self::from_generators_admitted(generators, self.degree(), budget)?;
                if grown.order() > subgroup.order() && prime_power(grown.order(), prime, budget)? {
                    subgroup = grown;
                    progressed = true;
                    break;
                }
            }
            if !progressed {
                return Err(SylowBuildError::ConstructionFailed);
            }
        }
        if subgroup.order() != target {
            return Err(SylowBuildError::ConstructionFailed);
        }
        let receipt = SylowCertificate {
            group_order: budget.clone_order(self.order_certificate())?,
            prime,
            exponent,
            sylow_order: budget.clone_order(subgroup.order_certificate())?,
        };
        Ok((subgroup, receipt))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::permgroup::{GroupLimits, Permutation, PermutationGroup};
    fn budget() -> GroupBudget {
        GroupBudget::new(GroupLimits::default())
    }
    #[test]
    fn genuine_sylow_receipts_replay_with_complete_orders() {
        for degree in [3, 4] {
            let generators = (1..degree)
                .map(|point| Permutation::from_cycles(&[vec![point - 1, point]], degree).unwrap())
                .collect();
            let group =
                PermutationGroup::from_generators_admitted(generators, degree, &mut budget())
                    .unwrap();
            for (prime, expected) in [(2, if degree == 3 { 2 } else { 8 }), (3, 3)] {
                let (subgroup, receipt) = group
                    .sylow_subgroup_admitted(prime, 24, &mut budget())
                    .unwrap();
                assert_eq!(subgroup.order(), expected);
                receipt.verify().unwrap();
                receipt.verify_admitted(24, &mut budget()).unwrap();
                assert_eq!(
                    receipt.verify_admitted(1, &mut budget()),
                    Err(SylowCheckError::ElementLimit)
                );
                let mut measured = budget();
                receipt.verify_admitted(24, &mut measured).unwrap();
                let used = measured.usage();
                let exact = GroupLimits {
                    max_work: used.work,
                    max_images: used.images,
                    max_word_codes: used.word_codes,
                    max_nodes: used.nodes,
                    ..GroupLimits::default()
                };
                receipt
                    .verify_admitted(24, &mut GroupBudget::new(exact))
                    .unwrap();
                for dimension in 0..4 {
                    let mut lower = exact;
                    match dimension {
                        0 => lower.max_work -= 1,
                        1 => lower.max_images -= 1,
                        2 => lower.max_word_codes -= 1,
                        _ => lower.max_nodes -= 1,
                    }
                    assert!(matches!(
                        receipt.verify_admitted(24, &mut GroupBudget::new(lower)),
                        Err(SylowCheckError::Limit(_))
                    ));
                }
            }
        }
    }
    #[test]
    fn production_admits_all_candidate_work_and_receipt_copies() {
        let generators = [vec![0, 1], vec![1, 2]]
            .iter()
            .map(|cycle| Permutation::from_cycles(std::slice::from_ref(cycle), 3).unwrap())
            .collect();
        let group =
            PermutationGroup::from_generators_admitted(generators, 3, &mut budget()).unwrap();
        let mut measured = budget();
        let (_, receipt) = group.sylow_subgroup_admitted(2, 6, &mut measured).unwrap();
        receipt.verify_admitted(6, &mut budget()).unwrap();
        let used = measured.usage();
        let exact = GroupLimits {
            max_work: used.work,
            max_images: used.images,
            max_word_codes: used.word_codes,
            max_nodes: used.nodes,
            ..GroupLimits::default()
        };
        group
            .sylow_subgroup_admitted(2, 6, &mut GroupBudget::new(exact))
            .unwrap();
        for dimension in 0..4 {
            let mut lower = exact;
            match dimension {
                0 => lower.max_work -= 1,
                1 => lower.max_images -= 1,
                2 => lower.max_word_codes -= 1,
                _ => lower.max_nodes -= 1,
            }
            assert!(matches!(
                group.sylow_subgroup_admitted(2, 6, &mut GroupBudget::new(lower)),
                Err(SylowBuildError::Limit(_))
            ));
        }
        assert_eq!(
            group
                .sylow_subgroup_admitted(2, 1, &mut budget())
                .unwrap_err(),
            SylowBuildError::Check(SylowCheckError::ElementLimit)
        );
    }
    #[test]
    fn prime_domain_and_full_prime_part_are_independent_scalar_predicates() {
        assert_eq!(prime_part(24, 2, &mut budget()), Ok((3, 8)));
        assert_eq!(prime_part(24, 3, &mut budget()), Ok((1, 3)));
        for composite in [4, 6, 8] {
            assert_eq!(
                prime_part(24, composite, &mut budget()),
                Err(SylowCheckError::InvalidPrime)
            );
        }
        for small in [0, 1] {
            assert_eq!(
                prime_part(24, small, &mut budget()),
                Err(SylowCheckError::InvalidPrime)
            );
        }
        assert_eq!(
            prime_part(24, 5, &mut budget()),
            Err(SylowCheckError::Invalid(
                SylowFailure::PrimeDoesNotDivideOrder
            ))
        );
    }
}
