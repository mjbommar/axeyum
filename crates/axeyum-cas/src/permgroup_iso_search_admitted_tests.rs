use super::*;
use crate::permgroup::{GroupLimits, MembershipCertificate, isomorphism};
use std::collections::BTreeMap;
fn budget() -> GroupBudget {
    GroupBudget::new(GroupLimits::default())
}
fn symmetric(points: usize, degree: usize) -> PermutationGroup {
    let generators = if points < 2 {
        vec![]
    } else {
        vec![
            Permutation::from_cycles(&[(0..points).collect()], degree).unwrap(),
            Permutation::from_cycles(&[vec![0, 1]], degree).unwrap(),
        ]
    };
    PermutationGroup::from_generators(generators, degree).unwrap()
}
// Ordinary regular permutation actions from a finite extension family. Native
// construction and all receipts are genuine; no certificate fields are altered.
fn extension(parameters: [usize; 6]) -> PermutationGroup {
    let action = [
        [parameters[0], parameters[1]],
        [parameters[2], parameters[3]],
    ];
    let translation = [parameters[4], parameters[5]];
    let first = (0..32)
        .map(|encoded| ((encoded % 4 + 1) % 4) + 4 * ((encoded % 16) / 4) + 16 * (encoded / 16))
        .collect();
    let second = (0..32)
        .map(|encoded| encoded % 4 + 4 * (((encoded % 16) / 4 + 1) % 4) + 16 * (encoded / 16))
        .collect();
    let third = (0..32)
        .map(|encoded| {
            let (first_coordinate, second_coordinate, parity) =
                (encoded % 4, (encoded % 16) / 4, encoded / 16);
            (action[0][0] * first_coordinate
                + action[0][1] * second_coordinate
                + if parity == 1 { translation[0] } else { 0 })
                % 4
                + 4 * ((action[1][0] * first_coordinate
                    + action[1][1] * second_coordinate
                    + if parity == 1 { translation[1] } else { 0 })
                    % 4)
                + 16 * (1 - parity)
        })
        .collect();
    PermutationGroup::from_generators(
        vec![
            Permutation::from_images(first).unwrap(),
            Permutation::from_images(second).unwrap(),
            Permutation::from_images(third).unwrap(),
        ],
        32,
    )
    .unwrap()
}
fn quotient_orders(source: &PermutationGroup) -> BTreeMap<usize, usize> {
    let (subgroup, receipt) = source.derived_subgroup().unwrap();
    receipt.verify().unwrap();
    let elements =
        enumerate_group_admitted(source.generators(), source.degree(), 32, &mut budget()).unwrap();
    assert_eq!(elements.len() as u128, source.order());
    let mut counts = BTreeMap::new();
    for element in elements {
        let mut power = Permutation::identity(source.degree());
        let order = (1..=32)
            .find(|_| {
                power = power.compose(&element).unwrap();
                let receipt = subgroup.contains(&power);
                receipt.verify(subgroup.order_certificate()).unwrap();
                matches!(receipt, MembershipCertificate::Member { .. })
            })
            .unwrap();
        *counts.entry(order).or_insert(0) += 1;
    }
    counts
}
#[test]
fn genuine_positive_invariant_and_unknown_outcomes_preserve_native_scope() {
    for points in [0, 1, 3] {
        let left = symmetric(points, points);
        let right = symmetric(points, points + 1);
        let IsomorphismDecision::Isomorphic(receipt) =
            isomorphism_admitted(&left, &right, 64, &mut budget()).unwrap()
        else {
            panic!("genuine padded action must be isomorphic")
        };
        receipt.verify().unwrap();
        receipt.verify_admitted(&mut budget()).unwrap();
        let IsomorphismDecision::Isomorphic(legacy) = isomorphism(&left, &right) else {
            panic!("native reference must find map")
        };
        assert_eq!(*receipt, *legacy);
    }
    let cyclic = PermutationGroup::from_generators(
        vec![Permutation::from_cycles(&[(0..6).collect()], 6).unwrap()],
        6,
    )
    .unwrap();
    let IsomorphismDecision::NotIsomorphic(reason) =
        isomorphism_admitted(&cyclic, &symmetric(3, 3), 64, &mut budget()).unwrap()
    else {
        panic!("C6 and S3 differ")
    };
    let NonIsomorphismReason::Invariants(receipt) = *reason else {
        panic!("preserve invariant negative reason")
    };
    assert!(receipt.difference.is_some());
    receipt.verify_admitted(64, &mut budget()).unwrap();
    let large = symmetric(8, 8);
    assert!(matches!(
        isomorphism_admitted(&large, &large, 64, &mut budget()).unwrap(),
        IsomorphismDecision::Unknown(IsomorphismUnknownReason::TooLarge {
            bound: ISOMORPHISM_BOUND,
            ..
        })
    ));
}
#[test]
fn genuine_agreeing_tuple_pair_requires_complete_search_and_replays() {
    let left = extension([1, 0, 0, 3, 1, 0]);
    let right = extension([1, 0, 2, 1, 0, 1]);
    let agreement = distinguish_admitted(&left, &right, 64, &mut budget()).unwrap();
    agreement.verify_admitted(64, &mut budget()).unwrap();
    assert!(agreement.difference.is_none());
    assert_eq!(
        quotient_orders(&left),
        BTreeMap::from([(1, 2), (2, 6), (4, 8), (8, 16)])
    );
    assert_eq!(
        quotient_orders(&right),
        BTreeMap::from([(1, 2), (2, 6), (4, 24)])
    );
    let IsomorphismDecision::NotIsomorphic(reason) =
        isomorphism_admitted(&left, &right, 64, &mut budget()).unwrap()
    else {
        panic!("finite reference pair is not isomorphic")
    };
    let NonIsomorphismReason::ExhaustedSearch(receipt) = *reason else {
        panic!("tuple agreement alone is insufficient")
    };
    receipt.verify().unwrap();
    receipt.verify_admitted(64, &mut budget()).unwrap();
    assert_eq!(
        receipt.verify_admitted(0, &mut budget()),
        Err(IsomorphismError::ElementLimit)
    );
    let mut no_work = GroupBudget::new(GroupLimits {
        max_work: 0,
        ..GroupLimits::default()
    });
    assert_eq!(
        receipt.verify_admitted(64, &mut no_work),
        Err(IsomorphismError::Limit(GroupLimit::Work))
    );
}
#[test]
fn exact_lower_and_shared_search_allowances_remain_refusals() {
    let source = symmetric(3, 3);
    let mut measured = budget();
    isomorphism_admitted(&source, &source, 64, &mut measured).unwrap();
    let work = measured.usage().work;
    let limits = GroupLimits {
        max_work: work,
        ..GroupLimits::default()
    };
    let mut exact = GroupBudget::new(limits);
    isomorphism_admitted(&source, &source, 64, &mut exact).unwrap();
    assert_eq!(
        isomorphism_admitted(&source, &source, 64, &mut exact),
        Err(IsomorphismError::Limit(GroupLimit::Work))
    );
    let mut lower = GroupBudget::new(GroupLimits {
        max_work: work - 1,
        ..limits
    });
    assert_eq!(
        isomorphism_admitted(&source, &source, 64, &mut lower),
        Err(IsomorphismError::Limit(GroupLimit::Work))
    );
    assert_eq!(
        isomorphism_admitted(&source, &source, 0, &mut budget()),
        Err(IsomorphismError::ElementLimit)
    );
    for (limits, dimension) in [
        (
            GroupLimits {
                max_images: 0,
                ..GroupLimits::default()
            },
            GroupLimit::Images,
        ),
        (
            GroupLimits {
                max_word_codes: 0,
                ..GroupLimits::default()
            },
            GroupLimit::WordCodes,
        ),
        (
            GroupLimits {
                max_nodes: 0,
                ..GroupLimits::default()
            },
            GroupLimit::Nodes,
        ),
    ] {
        assert_eq!(
            isomorphism_admitted(&source, &source, 64, &mut GroupBudget::new(limits)),
            Err(IsomorphismError::Limit(dimension))
        );
    }
}
#[test]
fn candidate_indices_are_admitted_before_growth() {
    let source = symmetric(3, 3);
    let classes = source
        .conjugacy_classes_admitted(64, &mut budget())
        .unwrap();
    classes.verify_admitted(64, &mut budget()).unwrap();
    let elements = enumerate_group_admitted(source.generators(), 3, 64, &mut budget()).unwrap();
    let keys: Vec<_> = elements
        .iter()
        .map(|e| element_key(e, &classes, &mut budget()).unwrap())
        .collect();
    let mut measured = budget();
    let candidates = candidates_for((2, 3), &keys, &mut measured).unwrap();
    assert_eq!(candidates.len(), 3);
    assert!(candidates.iter().all(|&i| keys[i] == (2, 3)));
    assert_eq!(measured.usage().word_codes, keys.len() as u64);
    assert_eq!(measured.usage().images, 0);
    let mut lower = GroupBudget::new(GroupLimits {
        max_word_codes: keys.len() as u64 - 1,
        ..GroupLimits::default()
    });
    assert_eq!(
        candidates_for((2, 3), &keys, &mut lower),
        Err(GroupLimit::WordCodes)
    );
}
#[test]
fn genuine_found_search_cannot_satisfy_exhaustion_policy() {
    let source = symmetric(3, 3);
    let classes = source
        .conjugacy_classes_admitted(64, &mut budget())
        .unwrap();
    classes.verify_admitted(64, &mut budget()).unwrap();
    let outcome = search(&source, &source, &classes, &classes, 64, &mut budget()).unwrap();
    assert!(matches!(&outcome, SearchOutcome::Found(_)));
    assert_eq!(
        require_exhausted(&outcome),
        Err(IsomorphismError::Invalid(
            SearchExhaustionFailure::SearchActuallyFindsIsomorphism
        ))
    );
}
