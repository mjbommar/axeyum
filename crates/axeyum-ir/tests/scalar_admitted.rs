//! Shared evaluator admission: genuine values and ordinary resource refusals.
use axeyum_ir::poly_big::admitted::{Budget, Error, Limits};
use axeyum_ir::{
    Assignment, IrError, Rational, RealAlgebraic, Sort, TermArena, Value, eval,
    eval_scalar_admitted,
};
fn budget() -> Budget {
    Budget::new(Limits::default())
}
#[test]
fn algebraic_product_replays_to_exact_rational() {
    let mut arena = TermArena::new();
    let symbol = arena.declare("root", Sort::Real).unwrap();
    let root = arena.var(symbol);
    let product = arena.real_mul(root, root).unwrap();
    let mut assignment = Assignment::new();
    assignment.set(
        symbol,
        Value::RealAlgebraic(
            RealAlgebraic::new(vec![-2, 0, 1], Rational::integer(1), Rational::integer(2)).unwrap(),
        ),
    );
    let two = arena.real_const(Rational::integer(2));
    let equality = arena.eq(product, two).unwrap();
    assert_eq!(
        eval_scalar_admitted(&arena, equality, &assignment, &mut budget()).unwrap(),
        Value::Bool(true)
    );
}
#[test]
fn division_zero_preserves_model_interpretation() {
    let mut arena = TermArena::new();
    let numerator = arena.real_const(Rational::integer(7));
    let zero = arena.real_const(Rational::zero());
    let term = arena.real_div(numerator, zero).unwrap();
    let mut assignment = Assignment::new();
    assignment.set_real_div_zero(Rational::integer(7), Rational::integer(11));
    assert_eq!(
        eval_scalar_admitted(&arena, term, &assignment, &mut budget()).unwrap(),
        Value::Real(Rational::integer(11))
    );
}
#[test]
fn scalar_results_agree_with_native_evaluator() {
    let mut arena = TermArena::new();
    let left = arena.int_const(17);
    let right = arena.int_const(-9);
    let sum = arena.int_add(left, right).unwrap();
    let boolean = arena.bool_const(true);
    let bits = arena.bv_const(129, 37).unwrap();
    for term in [sum, boolean, bits] {
        assert_eq!(
            eval_scalar_admitted(&arena, term, &Assignment::new(), &mut budget()).unwrap(),
            eval(&arena, term, &Assignment::new()).unwrap()
        );
    }
}
#[test]
fn resource_refusals_do_not_return_values() {
    let mut arena = TermArena::new();
    let term = arena.int_const(17);
    for (limits, expected) in [
        (
            Limits {
                work: 0,
                ..Limits::default()
            },
            Error::Work,
        ),
        (
            Limits {
                bytes: 0,
                ..Limits::default()
            },
            Error::Storage,
        ),
        (
            Limits {
                component_bits: 1,
                ..Limits::default()
            },
            Error::Precision,
        ),
    ] {
        assert!(
            matches!(eval_scalar_admitted(&arena,term,&Assignment::new(),&mut Budget::new(limits)),Err(IrError::AdmissionLimited(error)) if error==expected)
        );
    }
}
#[test]
fn assignment_sort_is_checked_before_use() {
    let mut arena = TermArena::new();
    let symbol = arena.declare("integer", Sort::Int).unwrap();
    let term = arena.var(symbol);
    let mut assignment = Assignment::new();
    assignment.set(symbol, Value::Bool(true));
    assert!(matches!(
        eval_scalar_admitted(&arena, term, &assignment, &mut budget()),
        Err(IrError::SortsDiffer(Sort::Int, Sort::Bool))
    ));
}
