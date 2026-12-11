//! Exact conjugation-orbit obligations for legacy class checking.
//! Admitted production and portable exposure are separate follow-up work.
use super::{BTreeSet, Permutation, image_key};

/// Check connectedness under generator conjugation, rather than only closure.
/// Every queued point must belong to the finite expected set, bounding growth
/// by its cardinality. This legacy helper is not a cumulative resource budget.
pub(super) fn one_orbit(
    seed: &Permutation,
    generators: &[Permutation],
    degree: usize,
    expected: &BTreeSet<Vec<usize>>,
) -> bool {
    if seed.len() != degree || generators.iter().any(|g| g.len() != degree) {
        return false;
    }
    let key = image_key(seed, degree);
    if !expected.contains(&key) {
        return false;
    }
    let mut visited = BTreeSet::from([key]);
    let mut frontier = vec![seed.clone()];
    let mut cursor = 0;
    while cursor < frontier.len() {
        for generator in generators {
            let conjugate = generator
                .compose(&frontier[cursor])
                .expect("validated action degree")
                .compose(&generator.inverse())
                .expect("validated action degree");
            let key = image_key(&conjugate, degree);
            if !expected.contains(&key) {
                return false;
            }
            if visited.insert(key) {
                frontier.push(conjugate);
            }
        }
        cursor += 1;
    }
    &visited == expected
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::permgroup::PermutationGroup;

    #[test]
    fn a_partition_block_is_not_necessarily_one_orbit() {
        let identity = Permutation::identity(2);
        let swap = Permutation::from_cycles(&[vec![0, 1]], 2).unwrap();
        let singleton = BTreeSet::from([image_key(&identity, 2)]);
        assert!(one_orbit(
            &identity,
            std::slice::from_ref(&swap),
            2,
            &singleton
        ));
        let two_points = BTreeSet::from([image_key(&identity, 2), image_key(&swap, 2)]);
        assert!(!one_orbit(&identity, &[swap], 2, &two_points));
    }

    #[test]
    fn native_class_receipts_have_exact_orbits() {
        for degree in 0..=5 {
            let generators = (1..degree)
                .map(|point| Permutation::from_cycles(&[vec![point - 1, point]], degree).unwrap())
                .collect();
            let group = PermutationGroup::from_generators(generators, degree).unwrap();
            let receipt = group.conjugacy_classes().unwrap();
            receipt.verify().unwrap();
            for class in receipt.classes {
                let keys = class.iter().map(|p| image_key(p, degree)).collect();
                assert!(one_orbit(&class[0], group.generators(), degree, &keys));
            }
        }
    }

    #[test]
    fn ordinary_orbit_queries_bind_action_dimensions() {
        let identity = Permutation::identity(2);
        let keys = BTreeSet::from([image_key(&identity, 2)]);
        assert!(!one_orbit(&identity, &[], 3, &keys));
        assert!(!one_orbit(&identity, &[Permutation::identity(3)], 2, &keys));
        assert!(one_orbit(&identity, &[], 2, &keys));
    }
}
