//! A lazy-SMT refutation is evidence of `unsat` for the assertions it was built
//! from, and for nothing else.
//!
//! `Evidence::check(arena, assertions)` names the problem being certified. For
//! `UnsatArithDpll` and `UnsatLraDpll` it used to re-run the certificate's
//! internal `verify`, which never looks at `assertions`: a valid refutation of
//! one problem was accepted as evidence for any other problem in the same arena,
//! including a satisfiable one.
//!
//! Two attacks, in increasing strength:
//!
//! - **Structural mismatch.** The certificate's skeleton is not the abstraction
//!   of the checked assertions. Rebuilding the abstraction catches it.
//! - **Same skeleton, different atoms.** Atom propositions are named by
//!   first-seen order, so `[x >= 1, x <= 0]` and `[x >= 1, y <= 0]` abstract to
//!   the *same* skeleton `[p0, p1]`. The refutation of the first carries the
//!   lemma `{p0 ↦ 1 <= x, p1 ↦ x <= 0}`, which is theory-unsat; re-checked
//!   against the second it is still theory-unsat and still closes the skeleton.
//!   Only checking that each lemma literal is the literal of *its own
//!   proposition's atom in the checked problem* rejects it — comparing the
//!   skeleton alone does not.
#![cfg(feature = "full")]

use axeyum_ir::{Rational, Sort, TermArena, TermId};
use axeyum_solver::{
    ArithDpllOutcome, CheckResult, Evidence, LraDpllOutcome, SolverConfig,
    certify_arith_dpll_unsat, certify_lra_dpll_unsat, solve,
};

fn int_var(arena: &mut TermArena, name: &str) -> TermId {
    let symbol = arena.declare(name, Sort::Int).unwrap();
    arena.var(symbol)
}

fn real_var(arena: &mut TermArena, name: &str) -> TermId {
    let symbol = arena.declare(name, Sort::Real).unwrap();
    arena.var(symbol)
}

fn assert_satisfiable(arena: &mut TermArena, assertions: &[TermId]) {
    assert!(
        matches!(
            solve(arena, assertions, &SolverConfig::default()).unwrap(),
            CheckResult::Sat(_)
        ),
        "the problem the certificate is replayed against must be satisfiable"
    );
}

/// The checked outcome, with a checker error counted as "not accepted" — the
/// property under test is that the certificate is never `Verified` for `Q`.
fn accepted(evidence: &Evidence, arena: &TermArena, assertions: &[TermId]) -> bool {
    evidence.check(arena, assertions).unwrap_or(false)
}

struct IntProblems {
    arena: TermArena,
    p: Vec<TermId>,
    q_same_skeleton: Vec<TermId>,
    q_other_shape: Vec<TermId>,
}

fn int_problems() -> IntProblems {
    let mut arena = TermArena::new();
    let x = int_var(&mut arena, "x");
    let y = int_var(&mut arena, "y");
    let zero = arena.int_const(0);
    let one = arena.int_const(1);
    let five = arena.int_const(5);
    let at_least_one = arena.int_ge(x, one).unwrap();
    let at_most_zero = arena.int_le(x, zero).unwrap();
    let y_le_0 = arena.int_le(y, zero).unwrap();
    let x_ge_5 = arena.int_ge(x, five).unwrap();
    let x_le_0_or_y_le_0 = arena.or(at_most_zero, y_le_0).unwrap();
    IntProblems {
        p: vec![at_least_one, at_most_zero],
        q_same_skeleton: vec![at_least_one, y_le_0],
        q_other_shape: vec![x_ge_5, x_le_0_or_y_le_0],
        arena,
    }
}

fn arith_dpll_refutation_of_p(problems: &mut IntProblems) -> Evidence {
    let ArithDpllOutcome::Unsat(refutation) =
        certify_arith_dpll_unsat(&mut problems.arena, &problems.p, &SolverConfig::default())
            .unwrap()
    else {
        panic!("x >= 1 /\\ x <= 0 must refute");
    };
    assert!(
        !refutation.lemmas.is_empty(),
        "the attack needs a theory lemma to transplant"
    );
    Evidence::UnsatArithDpll(refutation)
}

#[test]
fn arith_dpll_refutation_checks_for_its_own_problem() {
    let mut problems = int_problems();
    let evidence = arith_dpll_refutation_of_p(&mut problems);
    assert!(evidence.check(&problems.arena, &problems.p).unwrap());
}

#[test]
fn arith_dpll_refutation_is_rejected_for_a_differently_shaped_satisfiable_problem() {
    let mut problems = int_problems();
    let evidence = arith_dpll_refutation_of_p(&mut problems);
    let q = problems.q_other_shape.clone();
    assert_satisfiable(&mut problems.arena, &q);
    assert!(
        !accepted(&evidence, &problems.arena, &q),
        "a refutation of P must not be evidence of unsat for an unrelated satisfiable Q"
    );
}

#[test]
fn arith_dpll_refutation_is_rejected_for_a_same_skeleton_satisfiable_problem() {
    let mut problems = int_problems();
    let evidence = arith_dpll_refutation_of_p(&mut problems);
    let q = problems.q_same_skeleton.clone();
    assert_satisfiable(&mut problems.arena, &q);
    assert!(
        !accepted(&evidence, &problems.arena, &q),
        "a lemma about P's atoms must not close Q's skeleton"
    );
}

struct RealProblems {
    arena: TermArena,
    p: Vec<TermId>,
    q_same_skeleton: Vec<TermId>,
    q_other_shape: Vec<TermId>,
}

fn real_problems() -> RealProblems {
    let mut arena = TermArena::new();
    let x = real_var(&mut arena, "x");
    let y = real_var(&mut arena, "y");
    let zero = arena.real_const(Rational::integer(0));
    let one = arena.real_const(Rational::integer(1));
    let five = arena.real_const(Rational::integer(5));
    let at_least_one = arena.real_ge(x, one).unwrap();
    let at_most_zero = arena.real_le(x, zero).unwrap();
    let y_le_0 = arena.real_le(y, zero).unwrap();
    let x_ge_5 = arena.real_ge(x, five).unwrap();
    let x_le_0_or_y_le_0 = arena.or(at_most_zero, y_le_0).unwrap();
    RealProblems {
        p: vec![at_least_one, at_most_zero],
        q_same_skeleton: vec![at_least_one, y_le_0],
        q_other_shape: vec![x_ge_5, x_le_0_or_y_le_0],
        arena,
    }
}

fn lra_dpll_refutation_of_p(problems: &mut RealProblems) -> Evidence {
    let LraDpllOutcome::Unsat(refutation) =
        certify_lra_dpll_unsat(&mut problems.arena, &problems.p, &SolverConfig::default()).unwrap()
    else {
        panic!("x >= 1 /\\ x <= 0 must refute over the reals");
    };
    assert!(
        !refutation.lemmas.is_empty(),
        "the attack needs a theory lemma to transplant"
    );
    Evidence::UnsatLraDpll(refutation)
}

#[test]
fn lra_dpll_refutation_checks_for_its_own_problem() {
    let mut problems = real_problems();
    let evidence = lra_dpll_refutation_of_p(&mut problems);
    assert!(evidence.check(&problems.arena, &problems.p).unwrap());
}

#[test]
fn lra_dpll_refutation_is_rejected_for_a_differently_shaped_satisfiable_problem() {
    let mut problems = real_problems();
    let evidence = lra_dpll_refutation_of_p(&mut problems);
    let q = problems.q_other_shape.clone();
    assert_satisfiable(&mut problems.arena, &q);
    assert!(
        !accepted(&evidence, &problems.arena, &q),
        "a refutation of P must not be evidence of unsat for an unrelated satisfiable Q"
    );
}

#[test]
fn lra_dpll_refutation_is_rejected_for_a_same_skeleton_satisfiable_problem() {
    let mut problems = real_problems();
    let evidence = lra_dpll_refutation_of_p(&mut problems);
    let q = problems.q_same_skeleton.clone();
    assert_satisfiable(&mut problems.arena, &q);
    assert!(
        !accepted(&evidence, &problems.arena, &q),
        "a lemma about P's atoms must not close Q's skeleton"
    );
}

/// `verify_for` is the public bound check; it must itself bind the lemmas, not
/// only the skeleton.
#[test]
fn arith_dpll_verify_for_binds_lemma_literals_to_their_atoms() {
    let mut problems = int_problems();
    let ArithDpllOutcome::Unsat(refutation) =
        certify_arith_dpll_unsat(&mut problems.arena, &problems.p, &SolverConfig::default())
            .unwrap()
    else {
        panic!("x >= 1 /\\ x <= 0 must refute");
    };
    assert!(refutation.verify_for(&problems.arena, &problems.p).unwrap());
    assert!(
        !refutation
            .verify_for(&problems.arena, &problems.q_same_skeleton)
            .unwrap()
    );
}
