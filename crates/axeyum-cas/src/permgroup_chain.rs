//! Independent chain obligations. All orbits passed here were recomputed by
//! checking; producer sifting and producer completion flags are not reused.
use super::{
    BTreeMap, GroupBudget, GroupCheckError, GroupLimit, MembershipFailure, OrderCertificate,
    OrderCertificateFailure as F, Permutation, Word,
};

fn reduces(
    mut p: Permutation,
    base: &[usize],
    canonical: &[BTreeMap<usize, Word>],
    gens: &[Permutation],
    from: usize,
    n: usize,
    budget: &mut GroupBudget,
) -> Result<bool, GroupLimit> {
    for level in from..base.len() {
        budget.tick(1)?;
        let image = p.apply(base[level]).expect("checked base and action");
        let Some(word) = canonical[level].get(&image) else {
            return Ok(false);
        };
        let rep = budget
            .product(gens, word, n)?
            .expect("recomputed canonical word");
        let inv = budget.inverse(&rep)?;
        p = budget.compose(&inv, &p)?;
    }
    budget.identity_test(&p, n)
}
fn require_terminal(
    gens: &[Permutation],
    base: &[usize],
    n: usize,
    budget: &mut GroupBudget,
) -> Result<(), GroupCheckError> {
    for g in gens {
        if budget.fixes(g, base)? && !budget.identity_test(g, n)? {
            return Err(F::TerminalStabilizerNontrivial.into());
        }
    }
    Ok(())
}
fn require_spanned(
    p: &Permutation,
    base: &[usize],
    canonical: &[BTreeMap<usize, Word>],
    gens: &[Permutation],
    n: usize,
    index: usize,
    budget: &mut GroupBudget,
) -> Result<(), GroupCheckError> {
    let copy = budget.clone_perm(p)?;
    if !reduces(copy, base, canonical, gens, 0, n, budget)? {
        return Err(F::OriginalGeneratorNotSpanned { index }.into());
    }
    Ok(())
}
fn require_schreier(
    g: Permutation,
    base: &[usize],
    canonical: &[BTreeMap<usize, Word>],
    gens: &[Permutation],
    level: usize,
    n: usize,
    budget: &mut GroupBudget,
) -> Result<(), GroupCheckError> {
    if !reduces(g, base, canonical, gens, level + 1, n, budget)? {
        return Err(F::SchreierGeneratorNotSpanned { level }.into());
    }
    Ok(())
}

pub(super) fn complete(
    c: &OrderCertificate,
    canonical: &[BTreeMap<usize, Word>],
    budget: &mut GroupBudget,
) -> Result<(), GroupCheckError> {
    let gens = &c.strong_generators;
    let n = c.degree;
    require_terminal(gens, &c.base, n, budget)?;
    for (index, g) in c.original_generators.iter().enumerate() {
        require_spanned(g, &c.base, canonical, gens, n, index, budget)?;
    }
    for level in (0..c.base.len()).rev() {
        for (&x, wx) in &canonical[level] {
            let tx = budget
                .product(gens, wx, n)?
                .expect("checked canonical word");
            for g in gens {
                if !budget.fixes(g, &c.base[..level])? {
                    continue;
                }
                budget.tick(1)?;
                let p = g.apply(x).expect("checked orbit point");
                let wp = &canonical[level][&p];
                let tp = budget
                    .product(gens, wp, n)?
                    .expect("checked canonical word");
                let sx = budget.compose(g, &tx)?;
                let inv = budget.inverse(&tp)?;
                let schreier = budget.compose(&inv, &sx)?;
                require_schreier(schreier, &c.base, canonical, gens, level, n, budget)?;
            }
        }
    }
    Ok(())
}

/// Membership relative to an order certificate already verified in full.
pub(super) fn member_of_verified(
    c: &OrderCertificate,
    p: &Permutation,
    budget: &mut GroupBudget,
) -> Result<bool, GroupLimit> {
    if p.len() != c.degree {
        return Ok(false);
    }
    let copy = budget.clone_perm(p)?;
    reduces(
        copy,
        &c.base,
        &c.transversals,
        &c.strong_generators,
        0,
        c.degree,
        budget,
    )
}
pub(super) fn require_prefix(
    p: &Permutation,
    prefix: &[usize],
    budget: &mut GroupBudget,
) -> Result<(), super::MembershipCheckError> {
    if !budget.fixes(p, prefix)? {
        return Err(MembershipFailure::ResidualDoesNotFixPrefix.into());
    }
    Ok(())
}
pub(super) fn require_same_action(a: usize, b: usize) -> Result<(), super::OrbitStabilizerFailure> {
    if a != b {
        return Err(super::OrbitStabilizerFailure::DegreeMismatch);
    }
    Ok(())
}
pub(super) fn require_subgroup(
    c: &OrderCertificate,
    p: &Permutation,
    budget: &mut GroupBudget,
) -> Result<(), super::OrbitCheckError> {
    if !member_of_verified(c, p, budget)? {
        return Err(super::OrbitStabilizerFailure::StabilizerGeneratorNotInGroup.into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    // These are ordinary permutation/subgroup questions. No incomplete data is
    // assembled into, serialized as, or submitted as a certificate.
    fn group() -> super::super::PermutationGroup {
        let p = Permutation::from_cycles(&[vec![0, 1, 2]], 3).unwrap();
        super::super::PermutationGroup::from_generators(vec![p], 3).unwrap()
    }
    #[test]
    fn terminal_stabilizer_question_requires_identity() {
        let g = group();
        assert_eq!(
            require_terminal(
                g.generators(),
                &[],
                3,
                &mut GroupBudget::new(super::super::GroupLimits::default())
            ),
            Err(GroupCheckError::Invalid(F::TerminalStabilizerNontrivial))
        );
        let c = g.order_certificate();
        require_terminal(
            &c.strong_generators,
            &c.base,
            3,
            &mut GroupBudget::new(super::super::GroupLimits::default()),
        )
        .unwrap();
    }
    #[test]
    fn generated_subgroup_question_requires_actual_membership() {
        let g = group();
        let c = g.order_certificate();
        let p = Permutation::from_cycles(&[vec![0, 1]], 3).unwrap();
        assert!(matches!(
            require_spanned(
                &p,
                &c.base,
                &c.transversals,
                &c.strong_generators,
                3,
                0,
                &mut GroupBudget::new(super::super::GroupLimits::default())
            ),
            Err(GroupCheckError::Invalid(
                F::OriginalGeneratorNotSpanned { .. }
            ))
        ));
    }
    #[test]
    fn later_stabilizer_question_requires_sifting_to_identity() {
        let g = group();
        let c = g.order_certificate();
        let p = g.generators()[0].clone();
        assert!(matches!(
            require_schreier(
                p,
                &c.base,
                &c.transversals,
                &c.strong_generators,
                0,
                3,
                &mut GroupBudget::new(super::super::GroupLimits::default())
            ),
            Err(GroupCheckError::Invalid(
                F::SchreierGeneratorNotSpanned { .. }
            ))
        ));
    }
    #[test]
    fn residual_prefix_question_checks_fixed_points() {
        let g = group();
        assert!(matches!(
            require_prefix(
                &g.generators()[0],
                &[0],
                &mut GroupBudget::new(super::super::GroupLimits::default())
            ),
            Err(super::super::MembershipCheckError::Invalid(
                MembershipFailure::ResidualDoesNotFixPrefix
            ))
        ));
    }
    #[test]
    fn action_degree_question_compares_both_actions() {
        assert_eq!(
            require_same_action(3, 4),
            Err(super::super::OrbitStabilizerFailure::DegreeMismatch)
        );
        require_same_action(3, 3).unwrap();
    }
    #[test]
    fn stabilizer_inclusion_question_requires_ambient_membership() {
        let g = group();
        let p = Permutation::from_cycles(&[vec![0, 1]], 3).unwrap();
        assert!(matches!(
            require_subgroup(
                g.order_certificate(),
                &p,
                &mut GroupBudget::new(super::super::GroupLimits::default())
            ),
            Err(super::super::OrbitCheckError::Invalid(
                super::super::OrbitStabilizerFailure::StabilizerGeneratorNotInGroup
            ))
        ));
    }
}
