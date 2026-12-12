//! All six scalar component sorts, native references and genuine resource declines.
use axeyum_ir::poly_big::admitted::{Budget, Error, Limits};
use axeyum_ir::{
    ArraySortKey, Assignment, GenericArrayValue, IrError, Rational, RealAlgebraic, Sort, TermArena,
    Value, WideUint, eval, eval_scalar_admitted,
};
fn allowance() -> Budget {
    Budget::new(Limits::default())
}
fn fixtures() -> Vec<(Sort, Value, Value)> {
    vec![
        (Sort::Bool, Value::Bool(false), Value::Bool(true)),
        (Sort::Int, Value::Int(-17), Value::Int(23)),
        (
            Sort::Real,
            Value::Real(Rational::new(1, 3)),
            Value::Real(Rational::new(2, 3)),
        ),
        (
            Sort::BitVec(257),
            Value::WideBv(WideUint::zero(257)),
            Value::WideBv(WideUint::ones(257)),
        ),
        (
            Sort::Float { exp: 8, sig: 24 },
            Value::Bv {
                width: 32,
                value: 0,
            },
            Value::Bv {
                width: 32,
                value: 0x8000_0000,
            },
        ),
        (
            Sort::RoundingMode,
            Value::Bv { width: 3, value: 0 },
            Value::Bv { width: 3, value: 1 },
        ),
    ]
}
fn term(arena: &mut TermArena, sort: Sort, value: &Value) -> axeyum_ir::TermId {
    let raw = match value {
        Value::Bool(value) => arena.bool_const(*value),
        Value::Bv { width, value } => arena.bv_const(*width, *value).unwrap(),
        Value::WideBv(value) => arena.wide_bv_const(value.clone()),
        Value::Int(value) => arena.int_const(*value),
        Value::Real(value) => arena.real_const(*value),
        _ => panic!("fixture scalar"),
    };
    match sort {
        Sort::Float { exp, sig } => arena.fp_from_bits(raw, exp, sig).unwrap(),
        Sort::RoundingMode => arena.rounding_mode_from_bits(raw).unwrap(),
        _ => raw,
    }
}
#[test]
fn public_operations_cover_all_36_component_pairs_against_native_maps() {
    for (i, k0, k1) in fixtures() {
        for (e, v0, v1) in fixtures() {
            let mut budget = allowance();
            let base = Value::array_constant_admitted(i, e, &v0, &mut budget).unwrap();
            let stored = base.array_store_admitted(&k0, &v1, &mut budget).unwrap();
            assert_eq!(stored.array_select_admitted(&k0, &mut budget).unwrap(), v1);
            assert_eq!(stored.array_select_admitted(&k1, &mut budget).unwrap(), v0);
            assert!(
                !stored.array_equal_admitted(&base, &mut budget).unwrap(),
                "{i:?}/{e:?}"
            );
            let native = GenericArrayValue::constant(
                ArraySortKey::from_sort(i).unwrap(),
                ArraySortKey::from_sort(e).unwrap(),
                v0.clone(),
            )
            .store(k0.clone(), v1.clone());
            assert!(
                stored
                    .array_equal_admitted(&Value::GenericArray(native), &mut budget)
                    .unwrap()
            );
            let restored = stored.array_store_admitted(&k0, &v0, &mut budget).unwrap();
            assert!(restored.array_equal_admitted(&base, &mut budget).unwrap());
            assert!(budget.usage().work > 0 && budget.usage().bytes > 0);
        }
    }
}
#[test]
fn admitted_evaluator_covers_all_36_pairs_and_source_assignment_copies() {
    for (i, k0, k1) in fixtures() {
        for (e, v0, v1) in fixtures() {
            let mut arena = TermArena::new();
            let default = term(&mut arena, e, &v0);
            let value = term(&mut arena, e, &v1);
            let key = term(&mut arena, i, &k0);
            let miss = term(&mut arena, i, &k1);
            let base = arena.const_array_with_index_sort(i, default).unwrap();
            let stored = arena.store(base, key, value).unwrap();
            let hit = arena.select(stored, key).unwrap();
            let absent = arena.select(stored, miss).unwrap();
            let equal = arena.eq(stored, base).unwrap();
            let mut budget = allowance();
            for root in [base, stored, hit, absent, equal] {
                let expected = eval(&arena, root, &Assignment::new()).unwrap();
                let actual =
                    eval_scalar_admitted(&arena, root, &Assignment::new(), &mut budget).unwrap();
                assert_eq!(actual, expected, "{i:?}/{e:?}");
            }
            let symbol = arena.declare("a", arena.sort_of(base)).unwrap();
            let variable = arena.var(symbol);
            let native = eval(&arena, stored, &Assignment::new()).unwrap();
            let mut assignment = Assignment::new();
            assignment.set(symbol, native.clone());
            assert_eq!(
                eval_scalar_admitted(&arena, variable, &assignment, &mut budget).unwrap(),
                native
            );
            assert_eq!(
                eval_scalar_admitted(&arena, hit, &assignment, &mut budget).unwrap(),
                v1
            );
        }
    }
}
#[test]
fn finite_coverage_and_fp_rounding_aliases_use_the_shared_rule() {
    for (sort, keys) in [
        (Sort::Bool, vec![Value::Bool(false), Value::Bool(true)]),
        (
            Sort::BitVec(1),
            vec![
                Value::Bv { width: 1, value: 0 },
                Value::Bv { width: 1, value: 1 },
            ],
        ),
        (
            Sort::RoundingMode,
            (0..5).map(|value| Value::Bv { width: 3, value }).collect(),
        ),
    ] {
        let mut budget = allowance();
        let mut left =
            Value::array_constant_admitted(sort, Sort::Int, &Value::Int(0), &mut budget).unwrap();
        let right =
            Value::array_constant_admitted(sort, Sort::Int, &Value::Int(1), &mut budget).unwrap();
        for key in keys {
            assert!(!left.array_equal_admitted(&right, &mut budget).unwrap());
            left = left
                .array_store_admitted(&key, &Value::Int(1), &mut budget)
                .unwrap();
        }
        assert!(left.array_equal_admitted(&right, &mut budget).unwrap());
    }
    let sort = Sort::Float { exp: 2, sig: 2 };
    let mut budget = allowance();
    let mut array =
        Value::array_constant_admitted(sort, Sort::Bool, &Value::Bool(false), &mut budget).unwrap();
    array = array
        .array_store_admitted(
            &Value::Bv { width: 4, value: 7 },
            &Value::Bool(true),
            &mut budget,
        )
        .unwrap();
    assert_eq!(
        array
            .array_select_admitted(
                &Value::Bv {
                    width: 4,
                    value: 15
                },
                &mut budget
            )
            .unwrap(),
        Value::Bool(true)
    );
    assert_eq!(
        array
            .array_select_admitted(&Value::Bv { width: 4, value: 0 }, &mut budget)
            .unwrap(),
        Value::Bool(false)
    );
    array = array
        .array_store_admitted(
            &Value::Bv { width: 4, value: 8 },
            &Value::Bool(true),
            &mut budget,
        )
        .unwrap();
    assert_eq!(
        array
            .array_select_admitted(&Value::Bv { width: 4, value: 0 }, &mut budget)
            .unwrap(),
        Value::Bool(false)
    );
}
#[test]
fn algebraic_key_aliases_overwrite_and_ambiguous_legacy_maps_decline() {
    let a = Value::RealAlgebraic(
        RealAlgebraic::new(vec![-2, 0, 1], Rational::integer(1), Rational::integer(2)).unwrap(),
    );
    let b = Value::RealAlgebraic(
        RealAlgebraic::new(
            vec![-4, 0, 0, 0, 1],
            Rational::integer(1),
            Rational::integer(2),
        )
        .unwrap(),
    );
    let mut budget = allowance();
    let base =
        Value::array_constant_admitted(Sort::Real, Sort::Int, &Value::Int(0), &mut budget).unwrap();
    let first = base
        .array_store_admitted(&a, &Value::Int(1), &mut budget)
        .unwrap();
    let second = first
        .array_store_admitted(&b, &Value::Int(2), &mut budget)
        .unwrap();
    assert_eq!(
        second.array_select_admitted(&a, &mut budget).unwrap(),
        Value::Int(2)
    );
    assert_eq!(
        first.array_select_admitted(&b, &mut budget).unwrap(),
        Value::Int(1)
    );
    let ambiguous = Value::GenericArray(
        GenericArrayValue::constant(ArraySortKey::Real, ArraySortKey::Int, Value::Int(0))
            .store(a, Value::Int(1))
            .store(b, Value::Int(2)),
    );
    assert!(matches!(
        ambiguous.array_at_sort_admitted(ambiguous.sort(), &mut allowance()),
        Err(IrError::Unsupported(_))
    ));
}
#[test]
fn storage_is_reserved_before_examining_retained_key_precision() {
    let value = Value::GenericArray(
        GenericArrayValue::constant(
            ArraySortKey::BitVec(257),
            ArraySortKey::Bool,
            Value::Bool(false),
        )
        .store(Value::WideBv(WideUint::ones(257)), Value::Bool(true)),
    );
    let low_storage = Limits {
        bytes: 336,
        component_bits: 1,
        ..Limits::default()
    };
    assert!(matches!(
        value.array_at_sort_admitted(value.sort(), &mut Budget::new(low_storage)),
        Err(IrError::AdmissionLimited(Error::Storage))
    ));
    let low_precision = Limits {
        component_bits: 1,
        ..Limits::default()
    };
    assert!(matches!(
        value.array_at_sort_admitted(value.sort(), &mut Budget::new(low_precision)),
        Err(IrError::AdmissionLimited(Error::Precision))
    ));
    assert!(
        value
            .array_at_sort_admitted(value.sort(), &mut allowance())
            .is_ok()
    );
}
#[test]
fn cumulative_limits_and_invalid_types_never_return_partial_values() {
    let mut measured = allowance();
    let value =
        Value::array_constant_admitted(Sort::Int, Sort::Bool, &Value::Bool(false), &mut measured)
            .unwrap();
    let usage = measured.usage();
    let mut capped = Budget::new(Limits {
        work: usage.work,
        bytes: usage.bytes,
        ..Limits::default()
    });
    let first =
        Value::array_constant_admitted(Sort::Int, Sort::Bool, &Value::Bool(false), &mut capped)
            .unwrap();
    assert!(matches!(
        first.array_store_admitted(&Value::Int(1), &Value::Bool(true), &mut capped),
        Err(IrError::AdmissionLimited(_))
    ));
    for limits in [
        Limits {
            work: 0,
            ..Limits::default()
        },
        Limits {
            bytes: 0,
            ..Limits::default()
        },
    ] {
        assert!(
            Value::array_constant_admitted(
                Sort::Int,
                Sort::Bool,
                &Value::Bool(false),
                &mut Budget::new(limits)
            )
            .is_err()
        );
    }
    assert!(
        value
            .array_select_admitted(&Value::Bool(true), &mut allowance())
            .is_err()
    );
    assert!(
        value
            .array_store_admitted(&Value::Int(1), &Value::Int(2), &mut allowance())
            .is_err()
    );
    assert!(
        Value::Bool(true)
            .array_select_admitted(&Value::Int(1), &mut allowance())
            .is_err()
    );
    assert!(
        Value::array_constant_admitted(
            Sort::string(),
            Sort::Bool,
            &Value::Bool(false),
            &mut allowance()
        )
        .is_err()
    );
}

#[test]
fn multiple_numeric_keys_keep_native_order_including_wide_rationals() {
    use axeyum_arith::big::{BigInt, BigRational};
    let numerator: BigInt = (BigInt::from(1_u8) << 129_usize) + 1;
    let wide = |n| {
        Value::Real(Rational::from_big_rational(&BigRational::new(n, BigInt::from(3))).unwrap())
    };
    let roots = vec![
        Value::RealAlgebraic(
            RealAlgebraic::new(vec![-2, 0, 1], Rational::integer(1), Rational::integer(2)).unwrap(),
        ),
        Value::RealAlgebraic(
            RealAlgebraic::new(vec![-3, 0, 1], Rational::integer(1), Rational::integer(2)).unwrap(),
        ),
    ];
    for keys in [vec![wide(numerator.clone()), wide(numerator + 1)], roots] {
        let mut budget = allowance();
        let mut admitted =
            Value::array_constant_admitted(Sort::Real, Sort::Int, &Value::Int(0), &mut budget)
                .unwrap();
        let mut legacy =
            GenericArrayValue::constant(ArraySortKey::Real, ArraySortKey::Int, Value::Int(0));
        for (key, value) in keys.iter().rev().zip([Value::Int(2), Value::Int(1)]) {
            admitted = admitted
                .array_store_admitted(key, &value, &mut budget)
                .unwrap();
            legacy = legacy.store(key.clone(), value);
        }
        assert_eq!(admitted, Value::GenericArray(legacy));
        assert_eq!(
            admitted
                .array_select_admitted(&keys[0], &mut budget)
                .unwrap(),
            Value::Int(1)
        );
        assert_eq!(
            admitted
                .array_select_admitted(&keys[1], &mut budget)
                .unwrap(),
            Value::Int(2)
        );
    }
}

#[test]
fn numeric_comparisons_keep_charging_after_array_preparation() {
    let root = Value::RealAlgebraic(
        RealAlgebraic::new(vec![-2, 0, 1], Rational::integer(1), Rational::integer(2)).unwrap(),
    );
    let value =
        Value::array_constant_admitted(Sort::Bool, Sort::Real, &root, &mut allowance()).unwrap();
    let mut preparation = allowance();
    value
        .array_at_sort_admitted(value.sort(), &mut preparation)
        .unwrap();
    value
        .array_at_sort_admitted(value.sort(), &mut preparation)
        .unwrap();
    let used = preparation.usage();
    let mut work_limited = Budget::new(Limits {
        work: used.work + 1,
        ..Limits::default()
    });
    assert!(matches!(
        value.array_equal_admitted(&value, &mut work_limited),
        Err(IrError::AdmissionLimited(Error::Work))
    ));
    let mut coefficient_limited = Budget::new(Limits {
        coefficients: used.coefficients,
        ..Limits::default()
    });
    assert!(matches!(
        value.array_equal_admitted(&value, &mut coefficient_limited),
        Err(IrError::AdmissionLimited(Error::Coefficients))
    ));
    assert!(
        value
            .array_equal_admitted(&value, &mut allowance())
            .unwrap()
    );
}

#[test]
fn promoted_integer_and_rational_payloads_preserve_their_full_values() {
    use axeyum_arith::big::{BigInt, BigRational};
    use axeyum_ir::WideInt;
    let n: BigInt = (BigInt::from(1_u8) << 130_usize) + 1;
    let integers = [
        Value::from_wide_int(WideInt::from_big(n.clone())),
        Value::from_wide_int(WideInt::from_big(&n + 3)),
    ];
    let rationals = [
        Value::Real(
            Rational::from_big_rational(&BigRational::new(n.clone(), BigInt::from(3))).unwrap(),
        ),
        Value::Real(
            Rational::from_big_rational(&BigRational::new(&n + 3, BigInt::from(3))).unwrap(),
        ),
    ];
    for (sort, values) in [(Sort::Int, integers), (Sort::Real, rationals)] {
        let mut budget = allowance();
        let array =
            Value::array_constant_admitted(Sort::Bool, sort, &values[0], &mut budget).unwrap();
        let stored = array
            .array_store_admitted(&Value::Bool(false), &values[1], &mut budget)
            .unwrap();
        assert_eq!(
            stored
                .array_select_admitted(&Value::Bool(false), &mut budget)
                .unwrap(),
            values[1]
        );
        assert_eq!(
            stored
                .array_select_admitted(&Value::Bool(true), &mut budget)
                .unwrap(),
            values[0]
        );
        assert!(!stored.array_equal_admitted(&array, &mut budget).unwrap());
        let indexed =
            Value::array_constant_admitted(sort, Sort::Bool, &Value::Bool(false), &mut budget)
                .unwrap()
                .array_store_admitted(&values[0], &Value::Bool(true), &mut budget)
                .unwrap();
        assert_eq!(
            indexed
                .array_select_admitted(&values[0], &mut budget)
                .unwrap(),
            Value::Bool(true)
        );
        assert_eq!(
            indexed
                .array_select_admitted(&values[1], &mut budget)
                .unwrap(),
            Value::Bool(false)
        );
    }
}

#[test]
fn owning_array_sorts_are_checked_even_when_payload_bits_match() {
    let bits = Value::Bv {
        width: 32,
        value: 0x3f80_0000,
    };
    let bit_sort = Sort::Array {
        index: ArraySortKey::Bool,
        element: ArraySortKey::BitVec(32),
    };
    let fp_sort = Sort::Array {
        index: ArraySortKey::Bool,
        element: ArraySortKey::Float { exp: 8, sig: 24 },
    };
    let raw = Value::array_constant_admitted(Sort::Bool, Sort::BitVec(32), &bits, &mut allowance())
        .unwrap();
    let fp = Value::array_constant_admitted(
        Sort::Bool,
        Sort::Float { exp: 8, sig: 24 },
        &bits,
        &mut allowance(),
    )
    .unwrap();
    assert!(
        raw.array_at_sort_admitted(bit_sort, &mut allowance())
            .is_ok()
    );
    assert!(fp.array_at_sort_admitted(fp_sort, &mut allowance()).is_ok());
    assert!(matches!(
        raw.array_at_sort_admitted(fp_sort, &mut allowance()),
        Err(IrError::SortsDiffer(..))
    ));
    assert!(matches!(
        fp.array_at_sort_admitted(bit_sort, &mut allowance()),
        Err(IrError::SortsDiffer(..))
    ));
    for invalid in [
        Sort::BitVec(0),
        Sort::BitVec(65_537),
        Sort::Float { exp: 1, sig: 24 },
        Sort::Float {
            exp: u32::MAX,
            sig: u32::MAX,
        },
    ] {
        assert!(
            Value::array_constant_admitted(
                invalid,
                Sort::Bool,
                &Value::Bool(false),
                &mut allowance()
            )
            .is_err()
        );
    }
}
