//! Cycle-based element orders under the shared group allowance.
use super::{GroupBudget, GroupLimit, Permutation};

/// Compute the exact order of a validated permutation, declining on overflow.
/// Temporary visited entries, point visits and Euclidean arithmetic consume
/// the same allowance. No temporary permutations or cycle lists are retained.
pub(super) fn order(
    element: &Permutation,
    budget: &mut GroupBudget,
) -> Result<Option<u128>, GroupLimit> {
    let degree = element.len();
    budget.degree(degree)?;
    // The degree check makes this addition addressable. Include the header.
    budget.nodes(degree + 1)?;
    let mut visited = vec![false; degree];
    let mut result = 1u128;
    for start in 0..degree {
        budget.tick(1)?;
        if visited[start] {
            continue;
        }
        let mut point = start;
        let mut length = 0u128;
        loop {
            budget.tick(1)?;
            if visited[point] {
                break;
            }
            visited[point] = true;
            length += 1;
            point = element.apply(point).expect("validated permutation images");
        }
        let (mut a, mut b) = (result, length);
        while b != 0 {
            budget.tick(1)?;
            (a, b) = (b, a % b);
        }
        budget.tick(1)?;
        let Some(next) = (result / a).checked_mul(length) else {
            return Ok(None);
        };
        result = next;
    }
    Ok(Some(result))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::permgroup::GroupLimits;

    fn budget() -> GroupBudget {
        GroupBudget::new(GroupLimits::default())
    }
    fn mixed_cycles() -> Permutation {
        Permutation::from_cycles(&[vec![0, 1, 2, 3], vec![4, 5, 6]], 7).unwrap()
    }
    #[test]
    fn all_small_actions_match_repeated_multiplication() {
        fn visit(images: &mut [usize], position: usize, checked: &mut usize) {
            if position == images.len() {
                let element = Permutation::from_images(images.to_vec()).unwrap();
                let identity = Permutation::identity(images.len());
                let mut power = identity.clone();
                let expected = (1..=720).find(|_| {
                    power = power.compose(&element).unwrap();
                    power == identity
                });
                assert!(expected.is_some());
                assert_eq!(order(&element, &mut budget()).unwrap(), expected);
                *checked += 1;
                return;
            }
            for next in position..images.len() {
                images.swap(position, next);
                visit(images, position + 1, checked);
                images.swap(position, next);
            }
        }
        let mut checked = 0;
        for degree in 0..=6 {
            visit(&mut (0..degree).collect::<Vec<_>>(), 0, &mut checked);
        }
        assert_eq!(checked, 874);
        assert_eq!(order(&mixed_cycles(), &mut budget()).unwrap(), Some(12));
    }
    #[test]
    fn checked_lcm_overflow_declines_without_a_partial_order() {
        let lengths = [
            2usize, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
            79, 83, 89, 97, 101, 103,
        ];
        assert!(
            lengths
                .iter()
                .try_fold(1u128, |a, &b| a.checked_mul(b as u128))
                .is_none()
        );
        let mut offset = 0;
        let cycles = lengths
            .iter()
            .map(|&length| {
                let cycle = (offset..offset + length).collect::<Vec<_>>();
                offset += length;
                cycle
            })
            .collect::<Vec<_>>();
        let element = Permutation::from_cycles(&cycles, offset).unwrap();
        assert_eq!(element.order(), None);
        assert_eq!(order(&element, &mut budget()), Ok(None));
    }
    #[test]
    fn exact_limits_and_shared_lifetime_are_enforced() {
        let element = mixed_cycles();
        let mut measured = budget();
        assert_eq!(order(&element, &mut measured), Ok(Some(12)));
        let used = measured.usage();
        assert!(used.work > 0 && used.nodes > 0);
        assert_eq!((used.images, used.word_codes), (0, 0));
        let exact = GroupLimits {
            max_degree: 7,
            max_work: used.work,
            max_nodes: used.nodes,
            max_images: 0,
            max_word_codes: 0,
        };
        let mut shared = GroupBudget::new(exact);
        assert_eq!(order(&element, &mut shared), Ok(Some(12)));
        assert!(order(&element, &mut shared).is_err());
        let mut lower = exact;
        lower.max_work -= 1;
        assert_eq!(
            order(&element, &mut GroupBudget::new(lower)),
            Err(GroupLimit::Work)
        );
        let mut lower = exact;
        lower.max_nodes -= 1;
        assert_eq!(
            order(&element, &mut GroupBudget::new(lower)),
            Err(GroupLimit::Nodes)
        );
        let mut lower = exact;
        lower.max_degree -= 1;
        assert_eq!(
            order(&element, &mut GroupBudget::new(lower)),
            Err(GroupLimit::Degree)
        );
    }
    #[test]
    fn visited_storage_is_admitted_before_allocation() {
        let element = mixed_cycles();
        let mut limits = GroupLimits {
            max_nodes: 0,
            ..GroupLimits::default()
        };
        assert_eq!(
            order(&element, &mut GroupBudget::new(limits)),
            Err(GroupLimit::Nodes)
        );
        limits.max_nodes = 8;
        assert_eq!(order(&element, &mut GroupBudget::new(limits)), Ok(Some(12)));
    }
}
