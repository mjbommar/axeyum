//! Bounded iterative isomorphism search and complete negative replay.
use super::{
    ISOMORPHISM_BOUND, IsoCertificate, IsoCheckError, IsomorphismDecision,
    IsomorphismUnknownReason, NonIsomorphismReason, SearchExhaustionCertificate,
    SearchExhaustionFailure, admitted_replay,
};
use crate::permgroup::{
    ConjugacyClassCertificate, ConjugacyError, DistinguishError, GroupBudget, GroupBuildError,
    GroupCheckError, GroupEnumerationError, GroupLimit, Permutation, PermutationGroup,
    distinguish_admitted, element_order, enumerate_group_admitted,
};

/// Isomorphism search/replay stopped without its requested complete result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IsomorphismError {
    /// The shared native allowance was exhausted.
    Limit(GroupLimit),
    /// A source exceeds the admitted finite enumeration ceiling.
    ElementLimit,
    /// Complete invariant computation or replay declined.
    Invariants(DistinguishError),
    /// Complete conjugacy computation or replay declined.
    Conjugacy(ConjugacyError),
    /// Group construction declined.
    Build(GroupBuildError),
    /// Enumeration declined.
    Enumeration(GroupEnumerationError),
    /// Positive replay/relation representation declined.
    Replay(IsoCheckError),
    /// A negative receipt obligation failed.
    Invalid(SearchExhaustionFailure),
    /// Exhaustive constrained search requires equal source orders.
    UnequalOrders,
    /// A validated partition did not supply an element's class.
    ClassDataMismatch,
}
impl From<GroupLimit> for IsomorphismError {
    fn from(value: GroupLimit) -> Self {
        Self::Limit(value)
    }
}
impl From<GroupBuildError> for IsomorphismError {
    fn from(value: GroupBuildError) -> Self {
        match value {
            GroupBuildError::Limit(limit) => Self::Limit(limit),
            other => Self::Build(other),
        }
    }
}
impl From<GroupEnumerationError> for IsomorphismError {
    fn from(value: GroupEnumerationError) -> Self {
        match value {
            GroupEnumerationError::Limit(limit) => Self::Limit(limit),
            GroupEnumerationError::ElementLimit => Self::ElementLimit,
            other @ GroupEnumerationError::DegreeMismatch => Self::Enumeration(other),
        }
    }
}
impl From<DistinguishError> for IsomorphismError {
    fn from(value: DistinguishError) -> Self {
        match value {
            DistinguishError::Limit(limit) => Self::Limit(limit),
            DistinguishError::ElementLimit => Self::ElementLimit,
            other => Self::Invariants(other),
        }
    }
}
impl From<ConjugacyError> for IsomorphismError {
    fn from(value: ConjugacyError) -> Self {
        match value {
            ConjugacyError::Limit(limit) => Self::Limit(limit),
            ConjugacyError::ElementLimit => Self::ElementLimit,
            other => Self::Conjugacy(other),
        }
    }
}
impl From<IsoCheckError> for IsomorphismError {
    fn from(value: IsoCheckError) -> Self {
        match value {
            IsoCheckError::Limit(limit) => Self::Limit(limit),
            other => Self::Replay(other),
        }
    }
}
enum SearchOutcome {
    Found(Box<IsoCertificate>),
    Exhausted,
}
fn ceiling(left: u128, right: u128, max_elements: usize) -> Result<(), IsomorphismError> {
    if left > max_elements as u128
        || right > max_elements as u128
        || left > ISOMORPHISM_BOUND
        || right > ISOMORPHISM_BOUND
    {
        return Err(IsomorphismError::ElementLimit);
    }
    Ok(())
}
fn images(
    values: &[Permutation],
    budget: &mut GroupBudget,
) -> Result<Vec<Permutation>, GroupLimit> {
    budget.nodes(values.len().checked_add(1).ok_or(GroupLimit::Nodes)?)?;
    values
        .iter()
        .map(|value| budget.clone_perm(value))
        .collect()
}
fn element_key(
    value: &Permutation,
    classes: &ConjugacyClassCertificate,
    budget: &mut GroupBudget,
) -> Result<(u128, u128), IsomorphismError> {
    let order = element_order::order(value, budget)?.ok_or(IsoCheckError::ElementOrderOverflow)?;
    for class in &classes.classes {
        budget.tick(1)?;
        for member in class {
            budget.tick(value.len().saturating_add(1))?;
            if member == value {
                return Ok((order, class.len() as u128));
            }
        }
    }
    Err(IsomorphismError::ClassDataMismatch)
}
fn candidates_for(
    key: (u128, u128),
    keys: &[(u128, u128)],
    budget: &mut GroupBudget,
) -> Result<Vec<usize>, GroupLimit> {
    budget.nodes(1)?;
    budget.slots(keys.len())?;
    let mut result = Vec::with_capacity(keys.len());
    for (index, &candidate) in keys.iter().enumerate() {
        budget.tick(2)?;
        if key == candidate {
            result.push(index);
        }
    }
    Ok(result)
}
fn advance(
    positions: &mut [usize],
    candidates: &[Vec<usize>],
    budget: &mut GroupBudget,
) -> Result<bool, GroupLimit> {
    for index in (0..positions.len()).rev() {
        budget.tick(1)?;
        positions[index] += 1;
        if positions[index] < candidates[index].len() {
            return Ok(true);
        }
        positions[index] = 0;
    }
    Ok(false)
}
fn relations_hold(
    assignment: &[Permutation],
    relations: &[super::Relator],
    degree: usize,
    budget: &mut GroupBudget,
) -> Result<bool, IsomorphismError> {
    for relation in relations {
        let product = budget
            .signed_product(assignment, relation, degree)?
            .ok_or(IsoCheckError::RelationConstructionFailed)?;
        if !budget.identity_test(&product, degree)? {
            return Ok(false);
        }
    }
    Ok(true)
}
// Both class receipts and source chains are checked by callers before pruning.
fn search(
    left: &PermutationGroup,
    right: &PermutationGroup,
    left_classes: &ConjugacyClassCertificate,
    right_classes: &ConjugacyClassCertificate,
    max_elements: usize,
    budget: &mut GroupBudget,
) -> Result<SearchOutcome, IsomorphismError> {
    ceiling(left.order(), right.order(), max_elements)?;
    budget.tick(1)?;
    if left.order() != right.order() {
        return Err(IsomorphismError::UnequalOrders);
    }
    let targets =
        enumerate_group_admitted(right.generators(), right.degree(), max_elements, budget)?;
    // Two conservative collection units cover each pair of u128s on WASM32.
    budget.nodes(
        targets
            .len()
            .checked_add(1)
            .and_then(|n| n.checked_mul(2))
            .ok_or(GroupLimit::Nodes)?,
    )?;
    let mut keys = Vec::with_capacity(targets.len());
    for target in &targets {
        keys.push(element_key(target, right_classes, budget)?);
    }
    let generators = &left.order_certificate().strong_generators;
    budget.nodes(generators.len().checked_add(1).ok_or(GroupLimit::Nodes)?)?;
    let mut candidates = Vec::with_capacity(generators.len());
    for generator in generators {
        let values = candidates_for(element_key(generator, left_classes, budget)?, &keys, budget)?;
        if values.is_empty() {
            return Ok(SearchOutcome::Exhausted);
        }
        candidates.push(values);
    }
    let relations = admitted_replay::relators(left.order_certificate(), budget)?;
    budget.nodes(1)?;
    budget.slots(candidates.len())?;
    let mut positions = vec![0usize; candidates.len()];
    loop {
        budget.tick(1)?;
        budget.nodes(positions.len().checked_add(1).ok_or(GroupLimit::Nodes)?)?;
        let mut assignment = Vec::with_capacity(positions.len());
        for (index, &position) in positions.iter().enumerate() {
            budget.tick(1)?;
            assignment.push(budget.clone_perm(&targets[candidates[index][position]])?);
        }
        if relations_hold(&assignment, &relations, right.degree(), budget)? {
            let image_group = PermutationGroup::from_generators_admitted(
                images(&assignment, budget)?,
                right.degree(),
                budget,
            )?;
            budget.tick(1)?;
            if image_group.order() == right.order() {
                let left = budget.clone_order(left.order_certificate())?;
                let right = budget.clone_order(right.order_certificate())?;
                let image_order = budget.clone_order(image_group.order_certificate())?;
                budget.nodes(1)?;
                return Ok(SearchOutcome::Found(Box::new(IsoCertificate {
                    left,
                    right,
                    generator_images: assignment,
                    image_order,
                })));
            }
        }
        if !advance(&mut positions, &candidates, budget)? {
            return Ok(SearchOutcome::Exhausted);
        }
    }
}
fn require_exhausted(outcome: &SearchOutcome) -> Result<(), IsomorphismError> {
    if matches!(outcome, SearchOutcome::Found(_)) {
        return Err(IsomorphismError::Invalid(
            SearchExhaustionFailure::SearchActuallyFindsIsomorphism,
        ));
    }
    Ok(())
}
/// Decide bounded isomorphism with cumulative search and receipt admission.
/// Returned receipts still require independent replay before publication.
///
/// # Errors
/// Resource/representation refusal is distinct from complete search exhaustion.
pub fn isomorphism_admitted(
    left: &PermutationGroup,
    right: &PermutationGroup,
    max_elements: usize,
    budget: &mut GroupBudget,
) -> Result<IsomorphismDecision, IsomorphismError> {
    budget.degree(left.degree())?;
    budget.degree(right.degree())?;
    budget.tick(1)?;
    if left.order() > ISOMORPHISM_BOUND || right.order() > ISOMORPHISM_BOUND {
        return Ok(IsomorphismDecision::Unknown(
            IsomorphismUnknownReason::TooLarge {
                bound: ISOMORPHISM_BOUND,
                left_order: left.order(),
                right_order: right.order(),
            },
        ));
    }
    ceiling(left.order(), right.order(), max_elements)?;
    let comparison = distinguish_admitted(left, right, max_elements, budget)?;
    comparison.verify_admitted(max_elements, budget)?;
    if comparison.difference.is_some() {
        budget.nodes(2)?;
        return Ok(IsomorphismDecision::NotIsomorphic(Box::new(
            NonIsomorphismReason::Invariants(Box::new(comparison)),
        )));
    }
    match search(
        left,
        right,
        &comparison.left.conjugacy,
        &comparison.right.conjugacy,
        max_elements,
        budget,
    )? {
        SearchOutcome::Found(receipt) => Ok(IsomorphismDecision::Isomorphic(receipt)),
        SearchOutcome::Exhausted => {
            let left = budget.clone_order(left.order_certificate())?;
            let right = budget.clone_order(right.order_certificate())?;
            budget.nodes(2)?;
            Ok(IsomorphismDecision::NotIsomorphic(Box::new(
                NonIsomorphismReason::ExhaustedSearch(Box::new(SearchExhaustionCertificate {
                    left,
                    right,
                })),
            )))
        }
    }
}
impl SearchExhaustionCertificate {
    /// Rebuild both checked sources and rerun complete admitted constrained search.
    ///
    /// # Errors
    /// A limit, representation decline or successful map prevents acceptance.
    pub fn verify_admitted(
        &self,
        max_elements: usize,
        budget: &mut GroupBudget,
    ) -> Result<(), IsomorphismError> {
        for (order, failure) in [
            (&self.left, SearchExhaustionFailure::LeftCertificateInvalid),
            (
                &self.right,
                SearchExhaustionFailure::RightCertificateInvalid,
            ),
        ] {
            order.verify_admitted(budget).map_err(|error| match error {
                GroupCheckError::Limit(limit) => IsomorphismError::Limit(limit),
                GroupCheckError::Invalid(_) => IsomorphismError::Invalid(failure),
            })?;
        }
        ceiling(
            self.left.claimed_order,
            self.right.claimed_order,
            max_elements,
        )?;
        let left = PermutationGroup::from_generators_admitted(
            images(&self.left.original_generators, budget)?,
            self.left.degree,
            budget,
        )?;
        let right = PermutationGroup::from_generators_admitted(
            images(&self.right.original_generators, budget)?,
            self.right.degree,
            budget,
        )?;
        let left_classes = left.conjugacy_classes_admitted(max_elements, budget)?;
        left_classes.verify_admitted(max_elements, budget)?;
        let right_classes = right.conjugacy_classes_admitted(max_elements, budget)?;
        right_classes.verify_admitted(max_elements, budget)?;
        require_exhausted(&search(
            &left,
            &right,
            &left_classes,
            &right_classes,
            max_elements,
            budget,
        )?)
    }
}

#[cfg(test)]
#[path = "permgroup_iso_search_admitted_tests.rs"]
mod tests;
