use super::*;
use crate::permgroup::GroupLimits;
use crate::permutation::Permutation;
fn budget() -> GroupBudget {
    GroupBudget::new(GroupLimits::default())
}
fn symmetric(points: usize) -> PermutationGroup {
    let generators = if points < 2 {
        vec![]
    } else {
        vec![
            Permutation::from_cycles(&[(0..points).collect()], points).unwrap(),
            Permutation::from_cycles(&[vec![0, 1]], points).unwrap(),
        ]
    };
    PermutationGroup::from_generators(generators, points).unwrap()
}
fn completed(source: &PermutationGroup) -> CosetTableCertificate {
    let receipt = source
        .presentation_admitted(COSET_ENUMERATION_BOUND, &mut budget())
        .unwrap();
    let CosetEnumerationOutcome::Completed(table) = receipt.coset_enumeration else {
        panic!("small genuine presentation completes")
    };
    table
}
#[test]
fn genuine_presentations_match_legacy_tables_and_replay() {
    for points in [0, 1, 3, 4] {
        let source = symmetric(points);
        let receipt = source
            .presentation_admitted(COSET_ENUMERATION_BOUND, &mut budget())
            .unwrap();
        assert_eq!(receipt, source.presentation());
        receipt.verify().unwrap();
        receipt
            .verify_admitted(COSET_ENUMERATION_BOUND, &mut budget())
            .unwrap();
        let CosetEnumerationOutcome::Completed(table) = receipt.coset_enumeration else {
            panic!("native finite reference completes")
        };
        table.verify().unwrap();
        table
            .verify_admitted(COSET_ENUMERATION_BOUND, &mut budget())
            .unwrap();
        assert_eq!(table.order, source.order());
    }
}
#[test]
fn genuine_bound_decline_preserves_relations_and_replays_its_metadata() {
    let source = symmetric(3);
    let receipt = source.presentation_admitted(1, &mut budget()).unwrap();
    assert!(matches!(
        receipt.coset_enumeration,
        CosetEnumerationOutcome::Declined { bound: 1 }
    ));
    assert!(!receipt.relators.is_empty());
    receipt.verify().unwrap();
    receipt.verify_admitted(1, &mut budget()).unwrap();
    assert_eq!(
        receipt.verify_admitted(0, &mut budget()),
        Err(Error::CosetLimit)
    );
    let mut no_work = GroupBudget::new(GroupLimits {
        max_work: 0,
        ..GroupLimits::default()
    });
    assert_eq!(
        receipt.verify_admitted(1, &mut no_work),
        Err(Error::Limit(GroupLimit::Work))
    );
    let trivial = symmetric(0)
        .presentation_admitted(0, &mut budget())
        .unwrap();
    assert!(matches!(
        trivial.coset_enumeration,
        CosetEnumerationOutcome::Declined { bound: 0 }
    ));
    trivial.verify_admitted(0, &mut budget()).unwrap();
}
#[test]
fn retained_row_storage_has_an_independent_fixed_charge() {
    let mut measured = budget();
    engine::first_row_usage(&mut measured).unwrap();
    assert_eq!(measured.usage().word_codes, 5);
    assert_eq!(measured.usage().nodes, 5);
    assert_eq!(measured.usage().images, 0);
    let mut lower = GroupBudget::new(GroupLimits {
        max_word_codes: 4,
        ..GroupLimits::default()
    });
    assert_eq!(
        engine::first_row_usage(&mut lower),
        Err(Error::Limit(GroupLimit::WordCodes))
    );
    assert_eq!(lower.usage().word_codes, 0);
    let mut exact = GroupBudget::new(GroupLimits {
        max_word_codes: 5,
        ..GroupLimits::default()
    });
    engine::first_row_usage(&mut exact).unwrap();
    assert_eq!(
        engine::first_row_usage(&mut exact),
        Err(Error::Limit(GroupLimit::WordCodes))
    );
}
#[test]
fn genuine_completed_enumeration_cannot_satisfy_decline_policy() {
    let source = symmetric(3);
    let receipt = source.presentation();
    let outcome = engine::enumerate(
        receipt.group_order.strong_generators.len(),
        &receipt.relators,
        1,
        &mut budget(),
    )
    .unwrap();
    assert!(outcome.is_none());
    require_declined(outcome.as_deref()).unwrap();
    let trivial = symmetric(0).presentation();
    let outcome = engine::enumerate(0, &trivial.relators, 1, &mut budget()).unwrap();
    assert!(outcome.is_some());
    assert_eq!(
        require_declined(outcome.as_deref()),
        Err(Error::DeclineReplaysCompleted)
    );
}
#[test]
fn genuine_tables_require_exact_replay_equality() {
    let trivial = completed(&symmetric(0));
    let nontrivial = completed(&symmetric(3));
    same_table(&trivial.table, &trivial.table, &mut budget()).unwrap();
    assert_eq!(
        same_table(&trivial.table, &nontrivial.table, &mut budget()),
        Err(Error::Table(CosetTableFailure::DoesNotReplay))
    );
}
#[test]
fn exact_lower_and_shared_presentation_work_limits() {
    let source = symmetric(3);
    let mut measured = budget();
    source.presentation_admitted(100, &mut measured).unwrap();
    let work = measured.usage().work;
    let limits = GroupLimits {
        max_work: work,
        ..GroupLimits::default()
    };
    let mut exact = GroupBudget::new(limits);
    source.presentation_admitted(100, &mut exact).unwrap();
    assert_eq!(
        source.presentation_admitted(100, &mut exact),
        Err(Error::Limit(GroupLimit::Work))
    );
    let mut lower = GroupBudget::new(GroupLimits {
        max_work: work - 1,
        ..limits
    });
    assert_eq!(
        source.presentation_admitted(100, &mut lower),
        Err(Error::Limit(GroupLimit::Work))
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
            source.presentation_admitted(100, &mut GroupBudget::new(limits)),
            Err(Error::Limit(dimension))
        );
    }
}
