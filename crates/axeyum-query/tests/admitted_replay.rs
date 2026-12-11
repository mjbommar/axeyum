//! Original-query admission remains cumulative and includes omitted conjuncts.
use axeyum_ir::poly_big::admitted::{Budget, Error, Limits};
use axeyum_ir::{Assignment, IrError, Sort, TermArena, Value, eval_scalar_admitted};
use axeyum_query::{Query, QueryReplayFailure, QueryTermRole};
#[test]
fn replay_allowance_is_shared_across_assertions_and_assumptions() {
    let mut arena = TermArena::new();
    let truth = arena.bool_const(true);
    let mut measured = Budget::new(Limits::default());
    eval_scalar_admitted(&arena, truth, &Assignment::new(), &mut measured).unwrap();
    let mut builder = Query::builder(&arena);
    builder.assert(truth).unwrap();
    builder.assume(truth).unwrap();
    let plan = builder.build().plan_full(&arena);
    let mut allowance = Budget::new(Limits {
        work: measured.usage().work,
        ..Limits::default()
    });
    assert!(matches!(
        plan.replay_original_admitted(&arena, &Assignment::new(), &mut allowance),
        Err(QueryReplayFailure::Evaluation {
            role: QueryTermRole::Assumption(_),
            error: IrError::AdmissionLimited(Error::Work),
            ..
        })
    ));
    assert!(
        plan.replay_original_admitted(
            &arena,
            &Assignment::new(),
            &mut Budget::new(Limits::default())
        )
        .is_ok()
    );
}
#[test]
fn omitted_false_conjunct_is_still_rejected() {
    let mut arena = TermArena::new();
    let left = arena.declare("left", Sort::Bool).unwrap();
    let right = arena.declare("right", Sort::Bool).unwrap();
    let left_term = arena.var(left);
    let right_term = arena.var(right);
    let mut builder = Query::builder(&arena);
    builder.assert(left_term).unwrap();
    builder.assert(right_term).unwrap();
    let query = builder.build();
    let plan = query.slice_exact_targets(&arena, &[left_term]);
    assert_eq!(plan.solver_terms().collect::<Vec<_>>(), vec![left_term]);
    let mut assignment = Assignment::new();
    assignment.set(left, Value::Bool(true));
    assignment.set(right, Value::Bool(false));
    assert!(
        matches!(plan.replay_original_admitted(&arena,&assignment,&mut Budget::new(Limits::default())),Err(QueryReplayFailure::Unsatisfied{term,..}) if term==right_term)
    );
}
