//! Admitted center construction and independent exact-set replay.
use super::{
    CenterCertificate, CenterFailure, GroupBudget, GroupBuildError, GroupCheckError,
    GroupEnumerationError, GroupLimit, OrderCertificate, PermutationGroup, abelian,
    enumerate_group_admitted,
};
use crate::Permutation;

/// Center production stopped without a result.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CenterBuildError {
    /// Cumulative native admission declined.
    Limit(GroupLimit),
    /// The caller's element ceiling was insufficient.
    ElementLimit,
    /// Native subgroup construction declined or rejected its source.
    Source(GroupBuildError),
    /// Independent enumeration disagreed with native bookkeeping.
    EnumerationMismatch,
}
impl From<GroupLimit> for CenterBuildError {
    fn from(value: GroupLimit) -> Self {
        Self::Limit(value)
    }
}
impl From<GroupBuildError> for CenterBuildError {
    fn from(value: GroupBuildError) -> Self {
        match value {
            GroupBuildError::Limit(limit) => Self::Limit(limit),
            other => Self::Source(other),
        }
    }
}
impl From<GroupEnumerationError> for CenterBuildError {
    fn from(value: GroupEnumerationError) -> Self {
        match value {
            GroupEnumerationError::Limit(limit) => Self::Limit(limit),
            GroupEnumerationError::ElementLimit => Self::ElementLimit,
            GroupEnumerationError::DegreeMismatch => Self::Source(GroupBuildError::DegreeMismatch),
        }
    }
}
/// Center replay separates admission from action and mathematical failures.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CenterCheckError {
    /// Cumulative native admission declined.
    Limit(GroupLimit),
    /// The caller's element ceiling was insufficient.
    ElementLimit,
    /// The source and claimed center use different action dimensions.
    DegreeMismatch,
    /// A mathematical receipt obligation failed.
    Invalid(CenterFailure),
}
impl From<GroupLimit> for CenterCheckError {
    fn from(value: GroupLimit) -> Self {
        Self::Limit(value)
    }
}
impl From<GroupEnumerationError> for CenterCheckError {
    fn from(value: GroupEnumerationError) -> Self {
        match value {
            GroupEnumerationError::Limit(limit) => Self::Limit(limit),
            GroupEnumerationError::ElementLimit => Self::ElementLimit,
            GroupEnumerationError::DegreeMismatch => Self::DegreeMismatch,
        }
    }
}
fn same_degree(ambient: usize, center: usize) -> Result<(), CenterCheckError> {
    if ambient != center {
        return Err(CenterCheckError::DegreeMismatch);
    }
    Ok(())
}
fn cardinality(actual: usize, certified: u128) -> bool {
    actual as u128 == certified
}
fn exact_center(expected: &[Permutation], claimed: &[Permutation]) -> Result<(), CenterCheckError> {
    if expected != claimed {
        return Err(CenterCheckError::Invalid(CenterFailure::SetMismatch));
    }
    Ok(())
}
fn central_elements(
    elements: Vec<Permutation>,
    generators: &[Permutation],
    degree: usize,
    budget: &mut GroupBudget,
) -> Result<Vec<Permutation>, CenterCheckError> {
    budget.degree(degree)?;
    budget.tick(elements.len())?;
    budget.tick(generators.len())?;
    for permutation in elements.iter().chain(generators) {
        same_degree(degree, permutation.len())?;
    }
    budget.nodes(elements.len().checked_add(1).ok_or(GroupLimit::Nodes)?)?;
    let mut central = Vec::with_capacity(elements.len());
    for element in elements {
        let mut commutes = true;
        for generator in generators {
            budget.tick(1)?;
            if !abelian::commute(&element, generator, degree, budget)? {
                commutes = false;
                break;
            }
        }
        if commutes {
            central.push(element);
        }
    }
    Ok(central)
}
fn order_check(
    receipt: &OrderCertificate,
    failure: CenterFailure,
    budget: &mut GroupBudget,
) -> Result<(), CenterCheckError> {
    receipt
        .verify_admitted(budget)
        .map_err(|error| match error {
            GroupCheckError::Limit(limit) => CenterCheckError::Limit(limit),
            GroupCheckError::Invalid(_) => CenterCheckError::Invalid(failure),
        })
}
impl PermutationGroup {
    /// Compute the exact center using admitted canonical enumeration.
    /// Construction and both retained receipt copies share `budget`.
    ///
    /// # Errors
    /// Returns resource/element refusal, subgroup-construction refusal, or
    /// inconsistent native cardinality. No partial result is returned.
    pub fn center_admitted(
        &self,
        max_elements: usize,
        budget: &mut GroupBudget,
    ) -> Result<(Self, CenterCertificate), CenterBuildError> {
        if self.order() > max_elements as u128 {
            return Err(CenterBuildError::ElementLimit);
        }
        let elements =
            enumerate_group_admitted(self.generators(), self.degree(), max_elements, budget)?;
        if !cardinality(elements.len(), self.order()) {
            return Err(CenterBuildError::EnumerationMismatch);
        }
        let central = central_elements(elements, self.generators(), self.degree(), budget)
            .map_err(|error| match error {
                CenterCheckError::Limit(limit) => CenterBuildError::Limit(limit),
                _ => CenterBuildError::EnumerationMismatch,
            })?;
        let center = Self::from_generators_admitted(central, self.degree(), budget)?;
        let receipt = CenterCertificate {
            group_order: budget.clone_order(self.order_certificate())?,
            center_order: budget.clone_order(center.order_certificate())?,
        };
        Ok((center, receipt))
    }
}
impl CenterCertificate {
    /// Independently verify both source orders and the complete center set.
    /// Enumeration and image comparisons spend the same cumulative budget.
    ///
    /// # Errors
    /// Returns resource/element refusal, action mismatch or failed evidence.
    pub fn verify_admitted(
        &self,
        max_elements: usize,
        budget: &mut GroupBudget,
    ) -> Result<(), CenterCheckError> {
        same_degree(self.group_order.degree, self.center_order.degree)?;
        order_check(
            &self.group_order,
            CenterFailure::GroupCertificateInvalid,
            budget,
        )?;
        order_check(
            &self.center_order,
            CenterFailure::CenterCertificateInvalid,
            budget,
        )?;
        if self.group_order.claimed_order > max_elements as u128
            || self.center_order.claimed_order > max_elements as u128
        {
            return Err(CenterCheckError::ElementLimit);
        }
        let degree = self.group_order.degree;
        let ambient = enumerate_group_admitted(
            &self.group_order.original_generators,
            degree,
            max_elements,
            budget,
        )?;
        let claimed = enumerate_group_admitted(
            &self.center_order.original_generators,
            degree,
            max_elements,
            budget,
        )?;
        if !cardinality(ambient.len(), self.group_order.claimed_order)
            || !cardinality(claimed.len(), self.center_order.claimed_order)
        {
            return Err(CenterCheckError::Invalid(CenterFailure::SetMismatch));
        }
        let expected = central_elements(
            ambient,
            &self.group_order.original_generators,
            degree,
            budget,
        )?;
        budget.tick(expected.len())?;
        budget.tick(claimed.len())?;
        for permutation in expected.iter().chain(&claimed) {
            budget.tick(permutation.len())?;
        }
        exact_center(&expected, &claimed)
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
        let generators = if n < 2 {
            vec![]
        } else {
            vec![
                Permutation::from_cycles(&[(0..n).collect()], n).unwrap(),
                Permutation::from_cycles(&[vec![0, 1]], n).unwrap(),
            ]
        };
        PermutationGroup::from_generators(generators, n).unwrap()
    }
    #[test]
    fn valid_centers_match_legacy_and_replay() {
        for n in 0..=5 {
            let group = symmetric(n);
            let (center, receipt) = group.center_admitted(120, &mut budget()).unwrap();
            assert_eq!(center.order(), if n == 2 { 2 } else { 1 });
            assert_eq!(center.order(), group.center().unwrap().0.order());
            receipt.verify_admitted(120, &mut budget()).unwrap();
            receipt.verify().unwrap();
        }
    }
    #[test]
    fn cyclic_center_element_ceiling_is_configurable() {
        let n = 7;
        let generator = Permutation::from_cycles(&[(0..n).collect()], n).unwrap();
        let group = PermutationGroup::from_generators(vec![generator], n).unwrap();
        let (center, receipt) = group.center_admitted(n, &mut budget()).unwrap();
        assert_eq!(center.order(), 7);
        receipt.verify_admitted(n, &mut budget()).unwrap();
        assert_eq!(
            group.center_admitted(n - 1, &mut budget()).unwrap_err(),
            CenterBuildError::ElementLimit
        );
        assert_eq!(
            receipt.verify_admitted(n - 1, &mut budget()),
            Err(CenterCheckError::ElementLimit)
        );
    }
    #[test]
    fn ordinary_action_dimensions_and_cardinalities_are_explicit() {
        same_degree(0, 0).unwrap();
        assert_eq!(same_degree(3, 4), Err(CenterCheckError::DegreeMismatch));
        assert!(cardinality(3, 3));
        assert!(!cardinality(3, 4));
        let identity = vec![Permutation::identity(3)];
        let cycle = vec![Permutation::from_cycles(&[vec![0, 1, 2]], 3).unwrap()];
        exact_center(&identity, &identity).unwrap();
        assert_eq!(
            exact_center(&identity, &cycle),
            Err(CenterCheckError::Invalid(CenterFailure::SetMismatch))
        );
        assert_eq!(
            central_elements(vec![Permutation::identity(2)], &[], 3, &mut budget()),
            Err(CenterCheckError::DegreeMismatch)
        );
    }
    #[test]
    fn center_replay_spends_ambient_order_budget() {
        let (_, receipt) = symmetric(3).center_admitted(6, &mut budget()).unwrap();
        let profile = GroupLimits {
            max_word_codes: 0,
            ..GroupLimits::default()
        };
        let mut direct = GroupBudget::new(profile);
        let expected = receipt
            .group_order
            .verify_admitted(&mut direct)
            .unwrap_err();
        assert_eq!(expected, GroupCheckError::Limit(GroupLimit::WordCodes));
        let mut actual = GroupBudget::new(profile);
        assert_eq!(
            receipt.verify_admitted(6, &mut actual),
            Err(CenterCheckError::Limit(GroupLimit::WordCodes))
        );
        assert_eq!(actual.usage(), direct.usage());
    }
    #[test]
    fn center_replay_spends_both_order_budgets() {
        let generator = Permutation::from_cycles(&[vec![0, 1, 2]], 3).unwrap();
        let group = PermutationGroup::from_generators(vec![generator], 3).unwrap();
        let (_, receipt) = group.center_admitted(3, &mut budget()).unwrap();
        let mut measured = budget();
        receipt.group_order.verify_admitted(&mut measured).unwrap();
        let profile = GroupLimits {
            max_word_codes: measured.usage().word_codes,
            ..GroupLimits::default()
        };
        let mut direct = GroupBudget::new(profile);
        receipt.group_order.verify_admitted(&mut direct).unwrap();
        assert_eq!(
            receipt.center_order.verify_admitted(&mut direct),
            Err(GroupCheckError::Limit(GroupLimit::WordCodes))
        );
        let mut actual = GroupBudget::new(profile);
        assert_eq!(
            receipt.verify_admitted(3, &mut actual),
            Err(CenterCheckError::Limit(GroupLimit::WordCodes))
        );
        assert_eq!(actual.usage(), direct.usage());
    }
    #[test]
    fn center_selection_admits_retained_vector_nodes() {
        let profile = GroupLimits {
            max_nodes: 0,
            ..GroupLimits::default()
        };
        assert_eq!(
            central_elements(
                vec![Permutation::identity(3)],
                &[],
                3,
                &mut GroupBudget::new(profile)
            ),
            Err(CenterCheckError::Limit(GroupLimit::Nodes))
        );
    }
    #[test]
    fn pointwise_selection_allocates_no_product_images() {
        let group = symmetric(3);
        let elements = enumerate_group_admitted(group.generators(), 3, 6, &mut budget()).unwrap();
        let mut b = budget();
        let central = central_elements(elements, group.generators(), 3, &mut b).unwrap();
        assert_eq!(central, vec![Permutation::identity(3)]);
        assert_eq!(b.usage().images, 0);
    }
    #[test]
    fn valid_center_receipts_spend_native_and_element_admission() {
        let group = symmetric(3);
        let (_, receipt) = group.center_admitted(6, &mut budget()).unwrap();
        let zero = GroupLimits {
            max_work: 0,
            ..GroupLimits::default()
        };
        assert_eq!(
            receipt.verify_admitted(6, &mut GroupBudget::new(zero)),
            Err(CenterCheckError::Limit(GroupLimit::Work))
        );
        assert_eq!(
            group.center_admitted(0, &mut budget()).unwrap_err(),
            CenterBuildError::ElementLimit
        );
    }
}
