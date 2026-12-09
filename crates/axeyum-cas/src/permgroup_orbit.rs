//! Orbit closure independent of a BSGS or a representable group order.
use super::{
    BTreeSet, GroupBudget, GroupBuildError, OrbitCheckError, OrbitStabilizerFailure, Permutation,
};

/// Compute exactly the orbit of a point under explicit permutation generators.
/// No group order or stabilizer chain is constructed. Source inputs remain
/// caller-owned; all traversal growth uses the shared request budget.
///
/// # Errors
/// Invalid action/point or exhausted resource admission.
pub fn orbit_closure_admitted(
    generators: &[Permutation],
    degree: usize,
    point: usize,
    budget: &mut GroupBudget,
) -> Result<BTreeSet<usize>, GroupBuildError> {
    budget.action_point(degree, point)?;
    budget.nodes(generators.len())?;
    for generator in generators {
        budget.tick(1)?;
        if generator.len() != degree {
            return Err(GroupBuildError::DegreeMismatch);
        }
    }
    budget.nodes(2)?;
    let mut orbit = BTreeSet::from([point]);
    let mut frontier = BTreeSet::from([point]);
    while !frontier.is_empty() {
        let mut next = BTreeSet::new();
        for &current in &frontier {
            budget.tick(1)?;
            for generator in generators {
                budget.tick(1)?;
                let image = generator
                    .apply(current)
                    .ok_or(GroupBuildError::PointOutOfRange)?;
                if !orbit.contains(&image) {
                    budget.nodes(2)?;
                    orbit.insert(image);
                    next.insert(image);
                }
            }
        }
        frontier = next;
    }
    Ok(orbit)
}

/// A replayable finite orbit claim against explicit original generators.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OrbitCertificate {
    /// The number of action points.
    pub degree: usize,
    /// Ordered original generators defining the group action.
    pub original_generators: Vec<Permutation>,
    /// The source point.
    pub point: usize,
    /// The claimed complete orbit, as a set.
    pub orbit: BTreeSet<usize>,
}
impl OrbitCertificate {
    /// Produce a full orbit receipt without computing the group's order.
    ///
    /// # Errors
    /// Invalid action/point or resource refusal; no partial receipt is returned.
    pub fn produce_admitted(
        generators: Vec<Permutation>,
        degree: usize,
        point: usize,
        budget: &mut GroupBudget,
    ) -> Result<Self, GroupBuildError> {
        let orbit = orbit_closure_admitted(&generators, degree, point, budget)?;
        Ok(Self {
            degree,
            original_generators: generators,
            point,
            orbit,
        })
    }
    /// Recompute the full orbit from the original generators under a budget.
    ///
    /// # Errors
    /// Resource refusal is distinct from an invalid action or orbit claim.
    pub fn verify_admitted(&self, budget: &mut GroupBudget) -> Result<(), OrbitCheckError> {
        let computed =
            orbit_closure_admitted(&self.original_generators, self.degree, self.point, budget)
                .map_err(|e| match e {
                    GroupBuildError::Limit(limit) => OrbitCheckError::Limit(limit),
                    GroupBuildError::DegreeMismatch => {
                        OrbitCheckError::Invalid(OrbitStabilizerFailure::DegreeMismatch)
                    }
                    GroupBuildError::PointOutOfRange => {
                        OrbitCheckError::Invalid(OrbitStabilizerFailure::PointOutOfRange)
                    }
                    GroupBuildError::OrderOverflow => {
                        OrbitCheckError::Invalid(OrbitStabilizerFailure::Overflow)
                    }
                })?;
        budget.tick(computed.len().saturating_add(self.orbit.len()))?;
        require_equal_orbits(&computed, &self.orbit)
    }
    /// Check with an unconfigured native budget and target addressing checks.
    ///
    /// # Errors
    /// Returns the first failed obligation, including target/counter exhaustion.
    pub fn verify(&self) -> Result<(), OrbitStabilizerFailure> {
        self.verify_admitted(&mut GroupBudget::unbounded())
            .map_err(|e| match e {
                OrbitCheckError::Invalid(f) => f,
                OrbitCheckError::Limit(_) => OrbitStabilizerFailure::ResourceExhausted,
            })
    }
}
fn require_equal_orbits(
    left: &BTreeSet<usize>,
    right: &BTreeSet<usize>,
) -> Result<(), OrbitCheckError> {
    if left != right {
        return Err(OrbitCheckError::Invalid(
            OrbitStabilizerFailure::OrbitDoesNotMatchClosure,
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::permgroup::{GroupLimit, GroupLimits};
    #[test]
    fn orbit_receipts_do_not_require_group_order_or_words() {
        for degree in [1, 2, 7, 35, 129] {
            let cycle = Permutation::from_cycles(&[(0..degree).collect()], degree).unwrap();
            let mut budget = GroupBudget::new(GroupLimits::default());
            let receipt =
                OrbitCertificate::produce_admitted(vec![cycle], degree, 0, &mut budget).unwrap();
            assert_eq!(receipt.orbit, (0..degree).collect());
            receipt.verify_admitted(&mut budget).unwrap();
            receipt.verify().unwrap();
            assert_eq!(budget.usage().images, 0);
            assert_eq!(budget.usage().word_codes, 0);
        }
        let mut budget = GroupBudget::new(GroupLimits::default());
        let receipt = OrbitCertificate::produce_admitted(vec![], 4096, 4095, &mut budget).unwrap();
        assert_eq!(receipt.orbit, BTreeSet::from([4095]));
        receipt.verify_admitted(&mut budget).unwrap();
    }
    #[test]
    fn orbit_admission_is_shared_and_has_raised_controls() {
        let generators = vec![Permutation::from_cycles(&[vec![0, 1, 2]], 4).unwrap()];
        let mut budget = GroupBudget::new(GroupLimits {
            max_work: 0,
            ..GroupLimits::default()
        });
        assert_eq!(
            OrbitCertificate::produce_admitted(generators.clone(), 4, 0, &mut budget),
            Err(GroupBuildError::Limit(GroupLimit::Work))
        );
        let mut measured = GroupBudget::new(GroupLimits::default());
        let sample =
            OrbitCertificate::produce_admitted(generators.clone(), 4, 0, &mut measured).unwrap();
        // Enough for production plus set comparison, but not a fresh traversal.
        let limit = measured.usage().work + 2 * sample.orbit.len() as u64;
        let mut exact = GroupBudget::new(GroupLimits {
            max_work: limit,
            ..GroupLimits::default()
        });
        let receipt = OrbitCertificate::produce_admitted(generators, 4, 0, &mut exact).unwrap();
        assert_eq!(
            receipt.verify_admitted(&mut exact),
            Err(OrbitCheckError::Limit(GroupLimit::Work))
        );
        receipt
            .verify_admitted(&mut GroupBudget::new(GroupLimits::default()))
            .unwrap();
    }
    #[test]
    fn source_point_seed_class_includes_degenerate_actions() {
        for degree in [0, 1, 3, 17] {
            let generators = vec![Permutation::identity(degree)];
            for point in [0, degree] {
                let result = OrbitCertificate::produce_admitted(
                    generators.clone(),
                    degree,
                    point,
                    &mut GroupBudget::new(GroupLimits::default()),
                );
                if point < degree {
                    let receipt = result.unwrap();
                    assert_eq!(receipt.orbit, BTreeSet::from([point]));
                    receipt.verify().unwrap();
                } else {
                    assert_eq!(result, Err(GroupBuildError::PointOutOfRange));
                }
            }
        }
        assert_eq!(
            orbit_closure_admitted(&[], 3, 3, &mut GroupBudget::new(GroupLimits::default())),
            Err(GroupBuildError::PointOutOfRange)
        );
        assert_eq!(
            orbit_closure_admitted(
                &[Permutation::identity(2)],
                3,
                0,
                &mut GroupBudget::new(GroupLimits::default())
            ),
            Err(GroupBuildError::DegreeMismatch)
        );
    }
    #[test]
    fn different_actual_orbits_compare_unequal() {
        // Both inputs are genuine closures; no altered certificate is constructed.
        let generators = vec![Permutation::from_cycles(&[vec![0, 1, 2]], 4).unwrap()];
        let mut budget = GroupBudget::new(GroupLimits::default());
        let first = orbit_closure_admitted(&generators, 4, 0, &mut budget).unwrap();
        let second = orbit_closure_admitted(&generators, 4, 3, &mut budget).unwrap();
        assert_eq!(
            require_equal_orbits(&first, &second),
            Err(OrbitCheckError::Invalid(
                OrbitStabilizerFailure::OrbitDoesNotMatchClosure
            ))
        );
        require_equal_orbits(&first, &first).unwrap();
    }
}
