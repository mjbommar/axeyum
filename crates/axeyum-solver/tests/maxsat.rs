//! `MaxSAT` and weighted-`MaxSAT` over Boolean soft constraints.
#![cfg(feature = "full")]

use axeyum_ir::{Sort, TermArena, TermId};
use axeyum_solver::{OptOutcome, max_satisfiable, max_satisfiable_weighted};

fn bool_var(arena: &mut TermArena, name: &str) -> TermId {
    let sym = arena.declare(name, Sort::Bool).unwrap();
    arena.var(sym)
}

#[test]
fn unweighted_maxsat_finds_the_best_count() {
    // hard: a OR b OR c (at least one true). soft: ¬a, ¬b, ¬c (prefer false).
    // At least one must be true, so at most two negations hold -> max 2.
    let mut arena = TermArena::new();
    let a = bool_var(&mut arena, "a");
    let b = bool_var(&mut arena, "b");
    let c = bool_var(&mut arena, "c");
    let bc = arena.or(b, c).unwrap();
    let hard = arena.or(a, bc).unwrap();
    let na = arena.not(a).unwrap();
    let nb = arena.not(b).unwrap();
    let nc = arena.not(c).unwrap();

    assert_eq!(
        max_satisfiable(&mut arena, &[hard], &[na, nb, nc]).unwrap(),
        OptOutcome::Optimal(2)
    );
}

#[test]
fn weighted_maxsat_prefers_heavy_soft_constraints() {
    // Same shape, but ¬a is worth 5 and ¬b, ¬c worth 1 each. Best: keep a false
    // (weight 5) and one of b/c false -> 5 + 1 = 6.
    let mut arena = TermArena::new();
    let a = bool_var(&mut arena, "a");
    let b = bool_var(&mut arena, "b");
    let c = bool_var(&mut arena, "c");
    let bc = arena.or(b, c).unwrap();
    let hard = arena.or(a, bc).unwrap();
    let na = arena.not(a).unwrap();
    let nb = arena.not(b).unwrap();
    let nc = arena.not(c).unwrap();

    assert_eq!(
        max_satisfiable_weighted(&mut arena, &[hard], &[(na, 5), (nb, 1), (nc, 1)]).unwrap(),
        OptOutcome::Optimal(6)
    );
}

#[test]
fn all_soft_satisfiable_gives_full_count() {
    // No hard constraint conflicts with the soft ones -> all 3 hold.
    let mut arena = TermArena::new();
    let a = bool_var(&mut arena, "a");
    let b = bool_var(&mut arena, "b");
    let c = bool_var(&mut arena, "c");
    let na = arena.not(a).unwrap();
    let nb = arena.not(b).unwrap();
    let nc = arena.not(c).unwrap();
    assert_eq!(
        max_satisfiable(&mut arena, &[], &[na, nb, nc]).unwrap(),
        OptOutcome::Optimal(3)
    );
}

#[test]
fn infeasible_hard_constraints_have_no_maxsat() {
    let mut arena = TermArena::new();
    let a = bool_var(&mut arena, "a");
    let b = bool_var(&mut arena, "b");
    let na = arena.not(a).unwrap();
    let nb = arena.not(b).unwrap();
    // hard: a AND ¬a -> unsat.
    assert_eq!(
        max_satisfiable(&mut arena, &[a, na], &[nb]).unwrap(),
        OptOutcome::Infeasible
    );
}

use axeyum_ir::{Value, eval};
use axeyum_solver::{MaxSatOutcome, max_satisfiable_model};

/// The model-returning `MaxSAT` gives a witnessing assignment, and the reported
/// `satisfied` flags match re-evaluating the soft constraints in that model.
#[test]
fn maxsat_model_witnesses_the_optimum() {
    // hard: a OR b OR c. soft: ¬a, ¬b, ¬c. Optimum = 2 (exactly one of a,b,c true).
    let mut arena = TermArena::new();
    let a = bool_var(&mut arena, "a");
    let b = bool_var(&mut arena, "b");
    let c = bool_var(&mut arena, "c");
    let bc = arena.or(b, c).unwrap();
    let hard = arena.or(a, bc).unwrap();
    let na = arena.not(a).unwrap();
    let nb = arena.not(b).unwrap();
    let nc = arena.not(c).unwrap();
    let soft = [na, nb, nc];

    let MaxSatOutcome::Optimal {
        weight,
        model,
        satisfied,
    } = max_satisfiable_model(&mut arena, &[hard], &soft).unwrap()
    else {
        panic!("expected an optimal MaxSAT model");
    };
    assert_eq!(weight, 2, "exactly two negations can hold");
    assert_eq!(satisfied.iter().filter(|&&s| s).count(), 2);
    // The `satisfied` flags agree with re-evaluating each soft constraint in the
    // returned model (the model is a genuine witness, not just a count).
    let assignment = model.to_assignment();
    for (i, &s) in soft.iter().enumerate() {
        let holds = matches!(eval(&arena, s, &assignment), Ok(Value::Bool(true)));
        assert_eq!(holds, satisfied[i], "satisfied[{i}] must match the model");
    }
    // And the model satisfies the hard constraint.
    assert_eq!(eval(&arena, hard, &assignment).unwrap(), Value::Bool(true));
}

#[test]
fn weighted_witness_matches_all_two_variable_assignments() {
    use axeyum_solver::max_satisfiable_weighted_model;
    let mut arena = TermArena::new();
    let a = bool_var(&mut arena, "a");
    let b = bool_var(&mut arena, "b");
    let na = arena.not(a).unwrap();
    let both = arena.and(a, b).unwrap();
    let hard = arena.or(a, b).unwrap();
    for w in [0, 1, 3, u64::MAX] {
        for v in [0, 1, 3, u64::MAX] {
            let soft = [(a, w), (a, w), (na, v), (both, v), (b, 0)];
            let scores = [
                i128::from(v),
                2 * i128::from(w),
                2 * i128::from(w) + i128::from(v),
            ];
            let expected = *scores.iter().max().unwrap();
            assert_eq!(
                max_satisfiable_weighted(&mut arena, &[hard], &soft).unwrap(),
                OptOutcome::Optimal(expected)
            );
            let MaxSatOutcome::Optimal {
                weight,
                model,
                satisfied,
            } = max_satisfiable_weighted_model(&mut arena, &[hard], &soft).unwrap()
            else {
                panic!("expected a witness")
            };
            assert_eq!(weight, expected);
            let assignment = model.to_assignment();
            assert_eq!(eval(&arena, hard, &assignment).unwrap(), Value::Bool(true));
            for ((term, _), holds) in soft.iter().zip(&satisfied) {
                assert_eq!(
                    eval(&arena, *term, &assignment).unwrap(),
                    Value::Bool(*holds)
                );
            }
            assert_eq!(satisfied.len(), soft.len());
        }
    }
    assert!(
        matches!(max_satisfiable_weighted_model(&mut arena,&[hard],&[]).unwrap(),
        MaxSatOutcome::Optimal {weight:0,satisfied,..} if satisfied.is_empty())
    );
    assert!(matches!(
        max_satisfiable_weighted_model(&mut arena, &[a, na], &[]).unwrap(),
        MaxSatOutcome::Infeasible
    ));
}
