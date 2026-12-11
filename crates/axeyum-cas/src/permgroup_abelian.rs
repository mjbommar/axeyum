//! Direct, admitted commutativity checks; no group enumeration or order chain.
use super::{AbelianCertificate, AbelianFailure, GroupBudget, GroupBuildError, GroupLimit};
use crate::Permutation;

/// A bounded abelianness check either declines or identifies a failed obligation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AbelianCheckError {
    /// Shared native request budget exhausted before further work.
    Limit(GroupLimit),
    /// Source permutations do not share the explicitly declared action degree.
    DegreeMismatch,
    /// The mathematical receipt does not establish its conclusion.
    Invalid(AbelianFailure),
}
impl From<GroupLimit> for AbelianCheckError {
    fn from(limit: GroupLimit) -> Self {
        Self::Limit(limit)
    }
}
fn action(
    generators: &[Permutation],
    degree: usize,
    budget: &mut GroupBudget,
) -> Result<(), GroupBuildError> {
    budget.degree(degree)?;
    budget.tick(generators.len())?;
    for generator in generators {
        if generator.len() != degree {
            return Err(GroupBuildError::DegreeMismatch);
        }
    }
    Ok(())
}
// Comparing images avoids allocating two temporary products for each pair.
pub(super) fn commute(
    a: &Permutation,
    b: &Permutation,
    degree: usize,
    budget: &mut GroupBudget,
) -> Result<bool, GroupLimit> {
    budget.tick(degree)?;
    Ok((0..degree).all(|point| {
        b.apply(point).and_then(|image| a.apply(image))
            == a.apply(point).and_then(|image| b.apply(image))
    }))
}
/// Decide commutativity of the generated group directly from generator pairs.
/// All permutations must act on `degree` points. No group order is constructed.
///
/// # Errors
/// Returns a degree mismatch or resource refusal before unadmitted work.
pub fn abelian_admitted(
    generators: &[Permutation],
    degree: usize,
    budget: &mut GroupBudget,
) -> Result<AbelianCertificate, GroupBuildError> {
    action(generators, degree, budget)?;
    for i in 0..generators.len() {
        for j in i + 1..generators.len() {
            if !commute(&generators[i], &generators[j], degree, budget)? {
                return Ok(AbelianCertificate::NonAbelian { i, j });
            }
        }
    }
    Ok(AbelianCertificate::Abelian)
}
impl AbelianCertificate {
    /// Independently replay a receipt against an explicit, degree-consistent action.
    /// An abelian claim checks every pair; a nonabelian claim checks its witness.
    ///
    /// # Errors
    /// Returns resource refusal, incompatible source dimensions, or a failed claim.
    pub fn verify_admitted(
        &self,
        generators: &[Permutation],
        degree: usize,
        budget: &mut GroupBudget,
    ) -> Result<(), AbelianCheckError> {
        action(generators, degree, budget).map_err(|error| match error {
            GroupBuildError::Limit(limit) => AbelianCheckError::Limit(limit),
            _ => AbelianCheckError::DegreeMismatch,
        })?;
        match *self {
            Self::Abelian => {
                for i in 0..generators.len() {
                    for j in i + 1..generators.len() {
                        if !commute(&generators[i], &generators[j], degree, budget)? {
                            return Err(AbelianCheckError::Invalid(
                                AbelianFailure::NotActuallyAbelian { i, j },
                            ));
                        }
                    }
                }
            }
            Self::NonAbelian { i, j } => {
                let (Some(a), Some(b)) = (generators.get(i), generators.get(j)) else {
                    return Err(AbelianCheckError::Invalid(AbelianFailure::IndexOutOfRange));
                };
                if commute(a, b, degree, budget)? {
                    return Err(AbelianCheckError::Invalid(
                        AbelianFailure::WitnessActuallyCommutes,
                    ));
                }
            }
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
    fn permutations(n: usize) -> Vec<Permutation> {
        fn extend(prefix: &mut Vec<usize>, n: usize, out: &mut Vec<Permutation>) {
            if prefix.len() == n {
                out.push(Permutation::from_images(prefix.clone()).unwrap());
                return;
            }
            for i in 0..n {
                if !prefix.contains(&i) {
                    prefix.push(i);
                    extend(prefix, n, out);
                    prefix.pop();
                }
            }
        }
        let mut result = Vec::new();
        extend(&mut Vec::new(), n, &mut result);
        result
    }
    #[test]
    fn valid_receipts_agree_with_exhaustive_small_action_products() {
        for n in 0..=4 {
            let perms = permutations(n);
            for a in &perms {
                for b in &perms {
                    let source = [a.clone(), b.clone()];
                    let receipt = abelian_admitted(&source, n, &mut budget()).unwrap();
                    assert_eq!(
                        receipt == AbelianCertificate::Abelian,
                        a.compose(b) == b.compose(a)
                    );
                    receipt.verify_admitted(&source, n, &mut budget()).unwrap();
                }
            }
        }
    }
    #[test]
    fn large_actions_do_not_construct_products_or_orders() {
        let n = 129;
        let source = [
            Permutation::identity(n),
            Permutation::from_cycles(&[(0..n).collect()], n).unwrap(),
        ];
        let mut budget = budget();
        let receipt = abelian_admitted(&source, n, &mut budget).unwrap();
        receipt.verify_admitted(&source, n, &mut budget).unwrap();
        assert_eq!(receipt, AbelianCertificate::Abelian);
        assert_eq!(budget.usage().images, 0);
        assert_eq!(budget.usage().nodes, 0);
        assert_eq!(budget.usage().word_codes, 0);
    }
    #[test]
    fn action_dimensions_are_checked_before_pair_operations() {
        for n in 0..=3 {
            let source = [Permutation::identity(n), Permutation::identity(n + 1)];
            assert_eq!(
                action(&source, n, &mut budget()),
                Err(GroupBuildError::DegreeMismatch)
            );
            action(&[Permutation::identity(n)], n, &mut budget()).unwrap();
        }
    }
    #[test]
    fn production_and_replay_share_one_lifetime_budget() {
        let source = [Permutation::identity(3), Permutation::identity(3)];
        let mut measured = budget();
        let receipt = abelian_admitted(&source, 3, &mut measured).unwrap();
        let limits = GroupLimits {
            max_work: measured.usage().work,
            ..GroupLimits::default()
        };
        let mut shared = GroupBudget::new(limits);
        abelian_admitted(&source, 3, &mut shared).unwrap();
        assert_eq!(
            receipt.verify_admitted(&source, 3, &mut shared),
            Err(AbelianCheckError::Limit(GroupLimit::Work))
        );
        assert_eq!(shared.usage(), measured.usage());
    }
    #[test]
    fn degree_and_work_profiles_cover_empty_actions() {
        let limits = GroupLimits {
            max_degree: 0,
            ..GroupLimits::default()
        };
        assert_eq!(
            abelian_admitted(&[], 1, &mut GroupBudget::new(limits)),
            Err(GroupBuildError::Limit(GroupLimit::Degree))
        );
        let limits = GroupLimits {
            max_work: 0,
            ..GroupLimits::default()
        };
        assert_eq!(
            abelian_admitted(&[], 0, &mut GroupBudget::new(limits)),
            Err(GroupBuildError::Limit(GroupLimit::Work))
        );
        assert_eq!(
            abelian_admitted(&[], 0, &mut budget()).unwrap(),
            AbelianCertificate::Abelian
        );
    }
    #[test]
    fn independent_replay_admits_even_the_empty_action() {
        let receipt = abelian_admitted(&[], 0, &mut budget()).unwrap();
        let mut limited = GroupBudget::new(GroupLimits {
            max_work: 0,
            ..GroupLimits::default()
        });
        assert_eq!(
            receipt.verify_admitted(&[], 0, &mut limited),
            Err(AbelianCheckError::Limit(GroupLimit::Work))
        );
        receipt.verify_admitted(&[], 0, &mut budget()).unwrap();
    }
    #[test]
    fn commuting_predicate_distinguishes_ordinary_group_elements() {
        let a = Permutation::from_cycles(&[vec![0, 1]], 3).unwrap();
        let b = Permutation::from_cycles(&[vec![1, 2]], 3).unwrap();
        assert!(!commute(&a, &b, 3, &mut budget()).unwrap());
        assert!(commute(&a, &a, 3, &mut budget()).unwrap());
    }
}
