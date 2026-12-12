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

fn fp32(bits: u128) -> Value {
    Value::Bv {
        width: 32,
        value: bits,
    }
}
#[test]
fn floating_function_keys_use_native_nan_classes_and_preserve_signed_zero() {
    let sort = Sort::Float { exp: 8, sig: 24 };
    let a = fp32(0x7f80_0001);
    assert_eq!(
        a.scalar_at_sort_admitted(sort, &mut allowance()).unwrap(),
        fp32(0x7fc0_0000)
    );
    let b = fp32(0xffc0_0017);
    let rows = vec![
        (vec![a.clone()], Value::Bool(true)),
        (vec![b.clone()], Value::Bool(false)),
    ];
    let removed = FuncValue::from_scalar_entries_admitted(
        &[sort],
        Sort::Bool,
        &Value::Bool(false),
        &rows,
        &mut allowance(),
    )
    .unwrap();
    assert_eq!(removed.value_entries().count(), 0);
    let function = FuncValue::from_scalar_entries_admitted(
        &[sort],
        Sort::Bool,
        &Value::Bool(false),
        &rows[..1],
        &mut allowance(),
    )
    .unwrap();
    assert_eq!(
        function
            .apply_scalar_admitted(&[b], &mut allowance())
            .unwrap(),
        Value::Bool(true)
    );
    let zeros = FuncValue::from_scalar_entries_admitted(
        &[sort],
        Sort::Bool,
        &Value::Bool(false),
        &[(vec![fp32(0)], Value::Bool(true))],
        &mut allowance(),
    )
    .unwrap();
    assert_eq!(
        zeros
            .apply_scalar_admitted(&[fp32(0x8000_0000)], &mut allowance())
            .unwrap(),
        Value::Bool(false)
    );
    assert_eq!(
        zeros
            .apply_scalar_admitted(&[fp32(0)], &mut allowance())
            .unwrap(),
        Value::Bool(true)
    );
    let default =
        FuncValue::from_scalar_entries_admitted(&[], sort, &a, &[], &mut allowance()).unwrap();
    assert_eq!(
        default.default_scalar_admitted(&mut allowance()).unwrap(),
        fp32(0x7fc0_0000)
    );
    let mut denied = Budget::new(Limits {
        component_bits: 31,
        ..Limits::default()
    });
    assert!(matches!(
        function.apply_scalar_admitted(&[a], &mut denied),
        Err(IrError::AdmissionLimited(Error::Precision))
    ));
}
#[test]
fn wide_floating_keys_canonicalize_under_the_shared_allowance() {
    let sort = Sort::Float { exp: 15, sig: 116 };
    let nan = |fraction: usize, sign: bool| {
        let mut bits = vec![false; 131];
        bits[115..130].fill(true);
        bits[fraction] = true;
        bits[130] = sign;
        Value::WideBv(axeyum_ir::WideUint::from_lsb_bits(&bits))
    };
    let function = FuncValue::from_scalar_entries_admitted(
        &[sort],
        Sort::Bool,
        &Value::Bool(false),
        &[(vec![nan(0, false)], Value::Bool(true))],
        &mut allowance(),
    )
    .unwrap();
    let mut budget = allowance();
    assert_eq!(
        function
            .apply_scalar_admitted(&[nan(19, true)], &mut budget)
            .unwrap(),
        Value::Bool(true)
    );
    assert!(budget.usage().bytes > 0);
}
#[test]
fn rounding_function_keys_follow_native_bit_completion_in_both_stores() {
    let value = |code| Value::Bv {
        width: 3,
        value: code,
    };
    let function = FuncValue::from_scalar_entries_admitted(
        &[Sort::RoundingMode],
        Sort::Bool,
        &Value::Bool(false),
        &[(vec![value(4)], Value::Bool(true))],
        &mut allowance(),
    )
    .unwrap();
    let encoded = FuncValue::constant(vec![Sort::RoundingMode], Sort::Bool, 0).define(&[4], 1);
    for function in [function, encoded] {
        assert_eq!(
            function
                .apply_scalar_admitted(&[value(7)], &mut allowance())
                .unwrap(),
            Value::Bool(true)
        );
        assert_eq!(
            function
                .apply_scalar_admitted(&[value(0)], &mut allowance())
                .unwrap(),
            Value::Bool(false)
        );
    }
}
#[test]
fn invalid_floating_formats_decline_before_bit_canonicalization() {
    for (exp, sig) in [(1, 24), (8, 1), (u32::MAX, u32::MAX), (65536, 2)] {
        assert!(matches!(
            FuncValue::from_scalar_entries_admitted(
                &[Sort::Float { exp, sig }],
                Sort::Bool,
                &Value::Bool(false),
                &[],
                &mut allowance()
            ),
            Err(IrError::Unsupported(_))
        ));
    }
}

#[test]
fn admitted_fp_terms_and_symbols_use_their_owning_sort() {
    let mut arena = TermArena::new();
    let bits_a = arena.bv_const(32, 0x7f80_0001).unwrap();
    let a = arena.fp_from_bits(bits_a, 8, 24).unwrap();
    let bits_b = arena.bv_const(32, 0xffc0_0017).unwrap();
    let b = arena.fp_from_bits(bits_b, 8, 24).unwrap();
    let equal = arena.eq(a, b).unwrap();
    assert_eq!(
        eval_scalar_admitted(&arena, equal, &Assignment::new(), &mut allowance()).unwrap(),
        Value::Bool(true)
    );
    let zero = arena.bv_const(32, 0).unwrap();
    let positive = arena.fp_from_bits(zero, 8, 24).unwrap();
    let neg_zero = arena.bv_const(32, 0x8000_0000).unwrap();
    let negative = arena.fp_from_bits(neg_zero, 8, 24).unwrap();
    let zeros_equal = arena.eq(positive, negative).unwrap();
    assert_eq!(
        eval_scalar_admitted(&arena, zeros_equal, &Assignment::new(), &mut allowance()).unwrap(),
        Value::Bool(false)
    );
    let symbol = arena
        .declare("fp", Sort::Float { exp: 8, sig: 24 })
        .unwrap();
    let variable = arena.var(symbol);
    let observed = arena.eq(variable, a).unwrap();
    let mut assignment = Assignment::new();
    assignment.set(symbol, fp32(0xffc0_0001));
    assert_eq!(
        eval_scalar_admitted(&arena, observed, &assignment, &mut allowance()).unwrap(),
        Value::Bool(true)
    );
}
#[test]
fn admitted_wide_fp_function_terms_validate_native_signatures() {
    let sort = Sort::Float { exp: 15, sig: 116 };
    let mut a = vec![false; 131];
    a[115..130].fill(true);
    a[0] = true;
    let mut b = a.clone();
    b[19] = true;
    b[130] = true;
    let key = Value::WideBv(axeyum_ir::WideUint::from_lsb_bits(&a));
    let interpretation = FuncValue::from_scalar_entries_admitted(
        &[sort],
        Sort::Bool,
        &Value::Bool(false),
        &[(vec![key], Value::Bool(true))],
        &mut allowance(),
    )
    .unwrap();
    let mut arena = TermArena::new();
    let function = arena.declare_fun("wide_fp", &[sort], Sort::Bool).unwrap();
    let bits = arena.wide_bv_const(axeyum_ir::WideUint::from_lsb_bits(&b));
    let value = arena.fp_from_bits(bits, 15, 116).unwrap();
    let call = arena.apply(function, &[value]).unwrap();
    let mut assignment = Assignment::new();
    assignment.set_function(function, interpretation);
    assert_eq!(
        eval_scalar_admitted(&arena, call, &assignment, &mut allowance()).unwrap(),
        Value::Bool(true)
    );
    let wrong = FuncValue::from_scalar_entries_admitted(
        &[Sort::BitVec(131)],
        Sort::Bool,
        &Value::Bool(true),
        &[],
        &mut allowance(),
    )
    .unwrap();
    assignment.set_function(function, wrong);
    assert!(matches!(
        eval_scalar_admitted(&arena, call, &assignment, &mut allowance()),
        Err(IrError::Unsupported(_))
    ));
}
#[test]
fn admitted_rounding_terms_and_symbols_follow_native_completion() {
    let mut arena = TermArena::new();
    let bits = arena.bv_const(3, 7).unwrap();
    let mode = arena.rounding_mode_from_bits(bits).unwrap();
    assert_eq!(
        eval_scalar_admitted(&arena, mode, &Assignment::new(), &mut allowance()).unwrap(),
        Value::Bv { width: 3, value: 4 }
    );
    let symbol = arena.declare("mode", Sort::RoundingMode).unwrap();
    let variable = arena.var(symbol);
    let equal = arena.eq(variable, mode).unwrap();
    let mut assignment = Assignment::new();
    assignment.set(symbol, Value::Bv { width: 3, value: 6 });
    assert_eq!(
        eval_scalar_admitted(&arena, equal, &assignment, &mut allowance()).unwrap(),
        Value::Bool(true)
    );
}
