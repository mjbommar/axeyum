//! Compare finite-domain array equality against complete pointwise evaluation.
use axeyum_ir::{Assignment, Sort, TermArena, Value, eval};

#[test]
fn bool_index_arrays_compare_extensionally_after_complete_override() {
    let mut arena = TermArena::new();
    let zero = arena.int_const(0);
    let one = arena.int_const(1);
    let base = arena.const_array_with_index_sort(Sort::Bool, zero).unwrap();
    let target = arena.const_array_with_index_sort(Sort::Bool, one).unwrap();
    let no = arena.bool_const(false);
    let yes = arena.bool_const(true);
    let partial = arena.store(base, no, one).unwrap();
    let complete = arena.store(partial, yes, one).unwrap();
    let assignment = Assignment::new();
    for key in [no, yes] {
        let actual = arena.select(complete, key).unwrap();
        let expected = arena.select(target, key).unwrap();
        assert_eq!(eval(&arena, actual, &assignment).unwrap(), Value::Int(1));
        assert_eq!(
            eval(&arena, actual, &assignment).unwrap(),
            eval(&arena, expected, &assignment).unwrap()
        );
    }
    let missing = arena.eq(partial, target).unwrap();
    assert_eq!(
        eval(&arena, missing, &assignment).unwrap(),
        Value::Bool(false)
    );
    let equal = arena.eq(complete, target).unwrap();
    assert_eq!(eval(&arena, equal, &assignment).unwrap(), Value::Bool(true));
}

#[test]
fn bv_index_arrays_compare_extensionally_after_complete_override() {
    for width in 1..=3 {
        let mut arena = TermArena::new();
        let zero = arena.bv_const(8, 0).unwrap();
        let one = arena.bv_const(8, 1).unwrap();
        let base = arena.const_array(width, zero).unwrap();
        let target = arena.const_array(width, one).unwrap();
        let mut complete = base;
        let assignment = Assignment::new();
        for index in 0..(1_u128 << width) {
            let key = arena.bv_const(width, index).unwrap();
            let incomplete = arena.eq(complete, target).unwrap();
            assert_eq!(
                eval(&arena, incomplete, &assignment).unwrap(),
                Value::Bool(false)
            );
            complete = arena.store(complete, key, one).unwrap();
        }
        for index in 0..(1_u128 << width) {
            let key = arena.bv_const(width, index).unwrap();
            let actual = arena.select(complete, key).unwrap();
            let expected = arena.select(target, key).unwrap();
            assert_eq!(
                eval(&arena, actual, &assignment).unwrap(),
                eval(&arena, expected, &assignment).unwrap()
            );
        }
        let equal = arena.eq(complete, target).unwrap();
        assert_eq!(
            eval(&arena, equal, &assignment).unwrap(),
            Value::Bool(true),
            "width{width}"
        );
    }
}

#[test]
fn const_array_keeps_the_owning_float_element_sort() {
    let mut arena = TermArena::new();
    let bits = arena.bv_const(32, 0x3f80_0000).unwrap();
    let value = arena.fp_from_bits(bits, 8, 24).unwrap();
    let array = arena
        .const_array_with_index_sort(Sort::Bool, value)
        .unwrap();
    let actual = eval(&arena, array, &Assignment::new()).unwrap();
    assert_eq!(actual.sort(), arena.sort_of(array));
}

#[test]
fn const_array_keeps_the_owning_rounding_element_sort() {
    let mut arena = TermArena::new();
    let bits = arena.bv_const(3, 0).unwrap();
    let value = arena.rounding_mode_from_bits(bits).unwrap();
    let array = arena
        .const_array_with_index_sort(Sort::Bool, value)
        .unwrap();
    let actual = eval(&arena, array, &Assignment::new()).unwrap();
    assert_eq!(actual.sort(), arena.sort_of(array));
}

#[test]
fn const_array_wide_indices_keep_all_bits_through_store_and_select() {
    let mut arena = TermArena::new();
    let zero = arena.bv_const(8, 0).unwrap();
    let one = arena.bv_const(8, 1).unwrap();
    let array = arena.const_array(257, zero).unwrap();
    let high = arena.wide_bv_const(axeyum_ir::WideUint::ones(257));
    let low = arena.bv_const(257, 0).unwrap();
    let stored = arena.store(array, high, one).unwrap();
    let high_value = arena.select(stored, high).unwrap();
    let low_value = arena.select(stored, low).unwrap();
    assert_eq!(
        eval(&arena, high_value, &Assignment::new()).unwrap(),
        Value::Bv { width: 8, value: 1 }
    );
    assert_eq!(
        eval(&arena, low_value, &Assignment::new()).unwrap(),
        Value::Bv { width: 8, value: 0 }
    );
}

#[test]
fn rounding_domain_coverage_uses_five_values_and_completion_aliases() {
    let mut arena = TermArena::new();
    let zero = arena.int_const(0);
    let one = arena.int_const(1);
    let mut array = arena
        .const_array_with_index_sort(Sort::RoundingMode, zero)
        .unwrap();
    let target = arena
        .const_array_with_index_sort(Sort::RoundingMode, one)
        .unwrap();
    for raw in 0..8 {
        let bits = arena.bv_const(3, raw).unwrap();
        let key = arena.rounding_mode_from_bits(bits).unwrap();
        array = arena.store(array, key, one).unwrap();
        let equal = arena.eq(array, target).unwrap();
        assert_eq!(
            eval(&arena, equal, &Assignment::new()).unwrap(),
            Value::Bool(raw >= 4)
        );
    }
}

#[test]
fn small_fp_domain_coverage_matches_an_independent_bit_pattern_reference() {
    let mut arena = TermArena::new();
    let zero = arena.int_const(0);
    let one = arena.int_const(1);
    let sort = Sort::Float { exp: 2, sig: 2 };
    let mut array = arena.const_array_with_index_sort(sort, zero).unwrap();
    let target = arena.const_array_with_index_sort(sort, one).unwrap();
    let mut covered = std::collections::BTreeSet::new();
    // Both NaN interchange patterns denote one carrier value; signed zeros stay distinct.
    let canonical = |raw: u128| if raw & 7 == 7 { 7 } else { raw };
    let carrier = (0..16)
        .map(canonical)
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(carrier.len(), 15);
    for raw in 0..16 {
        let bits = arena.bv_const(4, raw).unwrap();
        let key = arena.fp_from_bits(bits, 2, 2).unwrap();
        array = arena.store(array, key, one).unwrap();
        covered.insert(canonical(raw));
        for probe in 0..16 {
            let bits = arena.bv_const(4, probe).unwrap();
            let key = arena.fp_from_bits(bits, 2, 2).unwrap();
            let read = arena.select(array, key).unwrap();
            assert_eq!(
                eval(&arena, read, &Assignment::new()).unwrap(),
                Value::Int(i128::from(covered.contains(&canonical(probe))))
            );
        }
        let equal = arena.eq(array, target).unwrap();
        assert_eq!(
            eval(&arena, equal, &Assignment::new()).unwrap(),
            Value::Bool(covered == carrier)
        );
    }
}

#[test]
fn compact_and_generic_array_values_compare_as_the_same_total_map() {
    use axeyum_ir::{ArraySortKey, ArrayValue, GenericArrayValue};
    let mut arena = TermArena::new();
    let sort = Sort::Array {
        index: ArraySortKey::BitVec(1),
        element: ArraySortKey::BitVec(8),
    };
    let left = arena.declare("left", sort).unwrap();
    let right = arena.declare("right", sort).unwrap();
    let lhs = arena.var(left);
    let rhs = arena.var(right);
    let equal = arena.eq(lhs, rhs).unwrap();
    let compact = Value::Array(ArrayValue::constant(1, 8, 0).store(0, 1).store(1, 1));
    let generic = Value::GenericArray(GenericArrayValue::constant(
        ArraySortKey::BitVec(1),
        ArraySortKey::BitVec(8),
        Value::Bv { width: 8, value: 1 },
    ));
    for (a, b) in [(compact.clone(), generic.clone()), (generic, compact)] {
        let mut assignment = Assignment::new();
        assignment.set(left, a);
        assignment.set(right, b);
        assert_eq!(eval(&arena, equal, &assignment).unwrap(), Value::Bool(true));
    }
    let mut assignment = Assignment::new();
    assignment.set(left, Value::Array(ArrayValue::constant(1, 8, 0)));
    assignment.set(
        right,
        Value::GenericArray(GenericArrayValue::constant(
            ArraySortKey::BitVec(1),
            ArraySortKey::BitVec(8),
            Value::Bv { width: 8, value: 1 },
        )),
    );
    assert_eq!(
        eval(&arena, equal, &assignment).unwrap(),
        Value::Bool(false)
    );
}

#[test]
fn finite_overrides_do_not_cover_integer_or_real_index_domains() {
    use axeyum_ir::Rational;
    for index_sort in [Sort::Int, Sort::Real] {
        let mut arena = TermArena::new();
        let zero = arena.int_const(0);
        let one = arena.int_const(1);
        let mut array = arena.const_array_with_index_sort(index_sort, zero).unwrap();
        let target = arena.const_array_with_index_sort(index_sort, one).unwrap();
        for index in -2..=2 {
            let key = if index_sort == Sort::Int {
                arena.int_const(index)
            } else {
                arena.real_const(Rational::integer(index))
            };
            array = arena.store(array, key, one).unwrap();
        }
        let equal = arena.eq(array, target).unwrap();
        assert_eq!(
            eval(&arena, equal, &Assignment::new()).unwrap(),
            Value::Bool(false)
        );
        let outside = if index_sort == Sort::Int {
            arena.int_const(3)
        } else {
            arena.real_const(Rational::integer(3))
        };
        let missing = arena.select(array, outside).unwrap();
        assert_eq!(
            eval(&arena, missing, &Assignment::new()).unwrap(),
            Value::Int(0)
        );
    }
}

#[test]
fn opaque_index_domains_need_cardinality_context_after_pointwise_agreement() {
    use axeyum_ir::{ArraySortKey, GenericArrayValue, IrError};
    let mut arena = TermArena::new();
    let carrier = arena.declare_uninterpreted_sort("Carrier");
    let sort = Sort::Array {
        index: ArraySortKey::Uninterpreted(carrier),
        element: ArraySortKey::Int,
    };
    let left = arena.declare("a", sort).unwrap();
    let right = arena.declare("b", sort).unwrap();
    let lhs = arena.var(left);
    let rhs = arena.var(right);
    let equal = arena.eq(lhs, rhs).unwrap();
    let key = Value::Uninterpreted {
        sort: carrier,
        value: 0,
    };
    let left_value = GenericArrayValue::constant(
        ArraySortKey::Uninterpreted(carrier),
        ArraySortKey::Int,
        Value::Int(0),
    )
    .store(key.clone(), Value::Int(1));
    let right_value = GenericArrayValue::constant(
        ArraySortKey::Uninterpreted(carrier),
        ArraySortKey::Int,
        Value::Int(1),
    );
    let mut assignment = Assignment::new();
    assignment.set(left, Value::GenericArray(left_value));
    assignment.set(right, Value::GenericArray(right_value));
    assert!(matches!(
        eval(&arena, equal, &assignment),
        Err(IrError::Unsupported(_))
    ));
    assignment.set(
        left,
        Value::GenericArray(GenericArrayValue::constant(
            ArraySortKey::Uninterpreted(carrier),
            ArraySortKey::Int,
            Value::Int(0),
        )),
    );
    assert_eq!(
        eval(&arena, equal, &assignment).unwrap(),
        Value::Bool(false)
    );
    assignment.set(
        left,
        Value::GenericArray(
            GenericArrayValue::constant(
                ArraySortKey::Uninterpreted(carrier),
                ArraySortKey::Int,
                Value::Int(0),
            )
            .store(key, Value::Int(2)),
        ),
    );
    assert_eq!(
        eval(&arena, equal, &assignment).unwrap(),
        Value::Bool(false)
    );
}
