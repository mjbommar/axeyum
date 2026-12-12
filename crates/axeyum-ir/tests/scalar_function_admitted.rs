//! Genuine scalar interpretations checked with exact numeric equality and limits.
use axeyum_ir::poly_big::admitted::{Budget, Error, Limits};
use axeyum_ir::{
    Assignment, FuncValue, IrError, Rational, RealAlgebraic, Sort, TermArena, Value,
    eval_scalar_admitted,
};
fn allowance() -> Budget {
    Budget::new(Limits::default())
}
fn genuine_two() -> Value {
    let root =
        RealAlgebraic::new(vec![-2, 0, 1], Rational::integer(1), Rational::integer(2)).unwrap();
    Value::RealAlgebraic(root.mul(&root).unwrap())
}
fn interpretation() -> FuncValue {
    FuncValue::constant_value(vec![Sort::Real], Sort::Bool, Value::Bool(false))
        .define_value(&[Value::Real(Rational::integer(0))], Value::Bool(true))
        .define_value(&[Value::Real(Rational::integer(2))], Value::Bool(true))
}
#[test]
fn scalar_storage_keeps_encoded_overrides_and_default() {
    let function = FuncValue::constant(vec![Sort::Bool], Sort::BitVec(8), 0).define(&[1], 7);
    let mut budget = allowance();
    assert_eq!(
        function
            .apply_scalar_admitted(&[Value::Bool(true)], &mut budget)
            .unwrap(),
        Value::Bv { width: 8, value: 7 }
    );
    let first = budget.usage();
    assert_eq!(
        function
            .apply_scalar_admitted(&[Value::Bool(false)], &mut budget)
            .unwrap(),
        Value::Bv { width: 8, value: 0 }
    );
    assert!(budget.usage().work > first.work);
}
#[test]
fn numeric_real_keys_match_genuine_computed_values() {
    let function = interpretation();
    assert_eq!(
        function
            .apply_scalar_admitted(&[genuine_two()], &mut allowance())
            .unwrap(),
        Value::Bool(true)
    );
    assert_eq!(
        function
            .apply_scalar_admitted(&[Value::Real(Rational::integer(3))], &mut allowance())
            .unwrap(),
        Value::Bool(false)
    );
}
#[test]
fn admission_exhaustion_never_selects_default_and_sort_errors_are_typed() {
    let function = interpretation();
    let argument = genuine_two();
    let mut measured = allowance();
    function
        .apply_scalar_admitted(std::slice::from_ref(&argument), &mut measured)
        .unwrap();
    let Value::RealAlgebraic(root) = &argument else {
        unreachable!("genuine algebraic value");
    };
    let (lower, upper) = root.interval_ref();
    let mut preparation = allowance();
    RealAlgebraic::new_big_admitted(root.defining_poly(), lower, upper, &mut preparation)
        .unwrap()
        .unwrap();
    // Admit the argument's isolation, but no subsequent owning key-comparison
    // copy. Other allowances remain sufficient to return the Boolean default.
    let mut key_limited = Budget::new(Limits {
        coefficients: preparation.usage().coefficients,
        ..Limits::default()
    });
    assert!(matches!(
        function.apply_scalar_admitted(std::slice::from_ref(&argument), &mut key_limited),
        Err(IrError::AdmissionLimited(Error::Coefficients))
    ));
    let mut denied = Budget::new(Limits {
        work: measured.usage().work - 1,
        ..Limits::default()
    });
    assert!(matches!(
        function.apply_scalar_admitted(&[argument], &mut denied),
        Err(IrError::AdmissionLimited(Error::Work))
    ));
    assert!(matches!(
        function.apply_scalar_admitted(&[Value::Bool(true)], &mut allowance()),
        Err(IrError::SortsDiffer(Sort::Real, Sort::Bool))
    ));
    assert!(matches!(
        function.apply_scalar_admitted(&[], &mut allowance()),
        Err(IrError::ArityMismatch {
            expected: 1,
            found: 0
        })
    ));
}
#[test]
fn admitted_ground_evaluator_replays_scalar_function_interpretations() {
    let mut arena = TermArena::new();
    let symbol = arena.declare("x", Sort::Real).unwrap();
    let variable = arena.var(symbol);
    let function = arena.declare_fun("f", &[Sort::Real], Sort::Bool).unwrap();
    let goal = arena.apply(function, &[variable]).unwrap();
    let mut assignment = Assignment::new();
    assignment.set(symbol, genuine_two());
    assignment.set_function(function, interpretation());
    assert_eq!(
        eval_scalar_admitted(&arena, goal, &assignment, &mut allowance()).unwrap(),
        Value::Bool(true)
    );
}

#[test]
fn wide_integer_and_bitvector_keys_keep_exact_values() {
    let large =
        (axeyum_arith::big::BigInt::from(1) << 200_usize) + axeyum_arith::big::BigInt::from(17);
    let key = Value::from_wide_int(axeyum_ir::WideInt::from_big(large.clone()));
    let next = Value::from_wide_int(axeyum_ir::WideInt::from_big(
        large + axeyum_arith::big::BigInt::from(1),
    ));
    let integers = FuncValue::constant_value(vec![Sort::Int], Sort::Bool, Value::Bool(false))
        .define_value(std::slice::from_ref(&key), Value::Bool(true));
    assert_eq!(
        integers
            .apply_scalar_admitted(&[key], &mut allowance())
            .unwrap(),
        Value::Bool(true)
    );
    assert_eq!(
        integers
            .apply_scalar_admitted(&[next], &mut allowance())
            .unwrap(),
        Value::Bool(false)
    );
    let bits = Value::WideBv(axeyum_ir::WideUint::from_u128(37, 129));
    let vectors =
        FuncValue::constant_value(vec![Sort::BitVec(129)], Sort::Bool, Value::Bool(false))
            .define_value(std::slice::from_ref(&bits), Value::Bool(true));
    assert_eq!(
        vectors
            .apply_scalar_admitted(&[bits], &mut allowance())
            .unwrap(),
        Value::Bool(true)
    );
    assert_eq!(
        vectors
            .apply_scalar_admitted(
                &[Value::WideBv(axeyum_ir::WideUint::from_u128(38, 129))],
                &mut allowance()
            )
            .unwrap(),
        Value::Bool(false)
    );
}

#[test]
fn admitted_construction_normalizes_numeric_aliases_and_default_results() {
    let two = Value::Real(Rational::integer(2));
    let rows = vec![
        (vec![genuine_two()], Value::Bool(true)),
        (vec![two.clone()], Value::Bool(false)),
        (vec![two.clone()], Value::Bool(true)),
    ];
    let function = FuncValue::from_scalar_entries_admitted(
        &[Sort::Real],
        Sort::Bool,
        &Value::Bool(false),
        &rows,
        &mut allowance(),
    )
    .unwrap();
    assert_eq!(
        function
            .apply_scalar_admitted(&[genuine_two()], &mut allowance())
            .unwrap(),
        Value::Bool(true)
    );
    let removed = FuncValue::from_scalar_entries_admitted(
        &[Sort::Real],
        Sort::Bool,
        &Value::Bool(false),
        &rows[..2],
        &mut allowance(),
    )
    .unwrap();
    assert_eq!(
        removed
            .apply_scalar_admitted(&[two], &mut allowance())
            .unwrap(),
        Value::Bool(false)
    );
}

#[test]
fn admitted_construction_checks_even_rows_later_overridden() {
    let rows = vec![
        (vec![Value::Bool(true)], Value::Int(1)),
        (vec![Value::Bool(true)], Value::Bool(false)),
    ];
    assert!(matches!(
        FuncValue::from_scalar_entries_admitted(
            &[Sort::Bool],
            Sort::Bool,
            &Value::Bool(false),
            &rows,
            &mut allowance(),
        ),
        Err(IrError::SortsDiffer(..))
    ));
    let limits = Limits {
        work: 0,
        ..Limits::default()
    };
    assert!(matches!(
        FuncValue::from_scalar_entries_admitted(
            &[Sort::Bool],
            Sort::Bool,
            &Value::Bool(false),
            &[],
            &mut Budget::new(limits),
        ),
        Err(IrError::AdmissionLimited(Error::Work))
    ));
}

#[test]
fn boundary_admission_and_numeric_parsing_share_one_allowance() {
    let mut budget = Budget::new(Limits {
        work: 2,
        ..Limits::default()
    });
    budget.admit_boundary(2, 32, 0).unwrap();
    assert_eq!(budget.usage().work, 2);
    assert_eq!(budget.parse_integer_decimal("1"), Err(Error::Work));
    let mut budget = allowance();
    assert_eq!(budget.admit_boundary(0, 0, u64::MAX), Err(Error::Precision));
    assert_eq!(budget.usage().work, 0);
}

#[test]
fn scalar_defaults_are_copied_under_admission_without_application() {
    let function = FuncValue::constant_value(vec![Sort::Int], Sort::Real, genuine_two());
    let value = function.default_scalar_admitted(&mut allowance()).unwrap();
    let comparison = FuncValue::from_scalar_entries_admitted(
        &[Sort::Real],
        Sort::Bool,
        &Value::Bool(false),
        &[(vec![Value::Real(Rational::integer(2))], Value::Bool(true))],
        &mut allowance(),
    )
    .unwrap();
    assert_eq!(
        comparison
            .apply_scalar_admitted(&[value], &mut allowance())
            .unwrap(),
        Value::Bool(true)
    );
    let mut denied = Budget::new(Limits {
        work: 0,
        ..Limits::default()
    });
    assert!(matches!(
        function.default_scalar_admitted(&mut denied),
        Err(IrError::AdmissionLimited(Error::Work))
    ));
}
