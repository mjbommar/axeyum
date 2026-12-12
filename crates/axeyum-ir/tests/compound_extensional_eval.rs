//! Equal scalar values must remain equal under sequence/datatype constructors.
use axeyum_ir::{ArraySortKey, Assignment, Rational, RealAlgebraic, Sort, TermArena, Value, eval};

fn roots() -> (Value, Value) {
    let root = |polynomial| {
        Value::RealAlgebraic(
            RealAlgebraic::new(polynomial, Rational::integer(1), Rational::integer(2)).unwrap(),
        )
    };
    (root(vec![-2, 0, 1]), root(vec![-4, 0, 0, 0, 1]))
}
fn scalar_terms(arena: &mut TermArena) -> (axeyum_ir::TermId, axeyum_ir::TermId, Assignment) {
    let left = arena.declare("left", Sort::Real).unwrap();
    let right = arena.declare("right", Sort::Real).unwrap();
    let (a, b) = roots();
    let mut assignment = Assignment::new();
    assignment.set(left, a);
    assignment.set(right, b);
    (arena.var(left), arena.var(right), assignment)
}
#[test]
fn direct_scalar_algebraic_aliases_supply_a_positive_control() {
    let mut arena = TermArena::new();
    let (a, b, assignment) = scalar_terms(&mut arena);
    let equality = arena.eq(a, b).unwrap();
    assert_eq!(
        eval(&arena, equality, &assignment).unwrap(),
        Value::Bool(true)
    );
}
#[test]
fn datatype_construction_preserves_exact_real_field_equality() {
    let mut arena = TermArena::new();
    let (a, b, assignment) = scalar_terms(&mut arena);
    let datatype = arena.declare_datatype("BoxReal");
    let constructor = arena.add_constructor(datatype, "box", &[("value".into(), Sort::Real)]);
    let left = arena.construct(constructor, &[a]).unwrap();
    let right = arena.construct(constructor, &[b]).unwrap();
    let equality = arena.eq(left, right).unwrap();
    assert_eq!(
        eval(&arena, equality, &assignment).unwrap(),
        Value::Bool(true)
    );
}
#[test]
fn sequence_construction_preserves_exact_real_element_equality() {
    let mut arena = TermArena::new();
    let (a, b, assignment) = scalar_terms(&mut arena);
    let left = arena.seq_unit(a).unwrap();
    let right = arena.seq_unit(b).unwrap();
    let equality = arena.eq(left, right).unwrap();
    assert_eq!(
        eval(&arena, equality, &assignment).unwrap(),
        Value::Bool(true)
    );
}
#[test]
fn datatype_construction_preserves_extensional_array_field_equality() {
    let mut arena = TermArena::new();
    let datatype = arena.declare_datatype("BoxMap");
    let sort = Sort::Array {
        index: ArraySortKey::Bool,
        element: ArraySortKey::Int,
    };
    let constructor = arena.add_constructor(datatype, "box", &[("value".into(), sort)]);
    let zero = arena.int_const(0);
    let one = arena.int_const(1);
    let base = arena.const_array_with_index_sort(Sort::Bool, zero).unwrap();
    let target = arena.const_array_with_index_sort(Sort::Bool, one).unwrap();
    let no = arena.bool_const(false);
    let yes = arena.bool_const(true);
    let partial = arena.store(base, no, one).unwrap();
    let complete = arena.store(partial, yes, one).unwrap();
    let direct = arena.eq(complete, target).unwrap();
    let assignment = Assignment::new();
    assert_eq!(
        eval(&arena, direct, &assignment).unwrap(),
        Value::Bool(true)
    );
    let left = arena.construct(constructor, &[complete]).unwrap();
    let right = arena.construct(constructor, &[target]).unwrap();
    let equality = arena.eq(left, right).unwrap();
    assert_eq!(
        eval(&arena, equality, &assignment).unwrap(),
        Value::Bool(true)
    );
}

#[test]
fn owning_field_sorts_control_nan_signed_zero_and_rounding_equality() {
    for (sort, left, right, expected) in [
        (
            Sort::Float { exp: 8, sig: 24 },
            0x7fc0_0001,
            0xff80_0001,
            true,
        ),
        (Sort::BitVec(32), 0x7fc0_0001, 0xff80_0001, false),
        (Sort::Float { exp: 8, sig: 24 }, 0, 0x8000_0000, false),
        (Sort::RoundingMode, 7, 4, true),
        (Sort::BitVec(3), 7, 4, false),
    ] {
        for sequence in [false, true] {
            let mut arena = TermArena::new();
            let datatype = arena.declare_datatype("Box");
            let constructor = arena.add_constructor(datatype, "box", &[("value".into(), sort)]);
            let width = match sort {
                Sort::Float { exp, sig } => exp + sig,
                Sort::BitVec(w) => w,
                Sort::RoundingMode => 3,
                _ => unreachable!(),
            };
            let outer = if sequence {
                Sort::Seq(ArraySortKey::from_sort(sort).unwrap())
            } else {
                Sort::Datatype(datatype)
            };
            let x = arena.declare("x", outer).unwrap();
            let y = arena.declare("y", outer).unwrap();
            let a = arena.var(x);
            let b = arena.var(y);
            let equality = arena.eq(a, b).unwrap();
            let wrap = |bits| {
                let field = Value::Bv { width, value: bits };
                if sequence {
                    Value::Seq(vec![field])
                } else {
                    Value::Datatype {
                        datatype,
                        constructor,
                        fields: vec![field],
                    }
                }
            };
            let mut assignment = Assignment::new();
            assignment.set(x, wrap(left));
            assignment.set(y, wrap(right));
            assert_eq!(
                eval(&arena, equality, &assignment).unwrap(),
                Value::Bool(expected),
                "{sort:?}, sequence={sequence}"
            );
        }
    }
}
#[test]
fn recursive_datatype_fields_preserve_equal_values_and_distinct_constructors() {
    let mut arena = TermArena::new();
    let (a, b, assignment) = scalar_terms(&mut arena);
    let datatype = arena.declare_datatype("RealList");
    let nil = arena.add_constructor(datatype, "nil", &[]);
    let cons = arena.add_constructor(
        datatype,
        "cons",
        &[
            ("head".into(), Sort::Real),
            ("tail".into(), Sort::Datatype(datatype)),
        ],
    );
    let empty = arena.construct(nil, &[]).unwrap();
    let left = arena.construct(cons, &[a, empty]).unwrap();
    let right = arena.construct(cons, &[b, empty]).unwrap();
    let equal = arena.eq(left, right).unwrap();
    let unequal = arena.eq(left, empty).unwrap();
    assert_eq!(eval(&arena, equal, &assignment).unwrap(), Value::Bool(true));
    assert_eq!(
        eval(&arena, unequal, &assignment).unwrap(),
        Value::Bool(false)
    );
}
#[test]
fn malformed_datatype_field_counts_and_foreign_constructors_decline() {
    let mut arena = TermArena::new();
    let datatype = arena.declare_datatype("Box");
    let constructor = arena.add_constructor(datatype, "box", &[("value".into(), Sort::Int)]);
    let other = arena.declare_datatype("Other");
    let foreign = arena.add_constructor(other, "other", &[]);
    let x = arena.declare("x", Sort::Datatype(datatype)).unwrap();
    let y = arena.declare("y", Sort::Datatype(datatype)).unwrap();
    let a = arena.var(x);
    let b = arena.var(y);
    let equal = arena.eq(a, b).unwrap();
    for invalid in [
        Value::Datatype {
            datatype,
            constructor,
            fields: vec![],
        },
        Value::Datatype {
            datatype,
            constructor: foreign,
            fields: vec![],
        },
    ] {
        let mut assignment = Assignment::new();
        assignment.set(x, invalid);
        assignment.set(
            y,
            Value::Datatype {
                datatype,
                constructor,
                fields: vec![Value::Int(1)],
            },
        );
        assert!(eval(&arena, equal, &assignment).is_err());
    }
}
#[test]
fn admitted_sequence_assignments_compare_algebraic_elements_under_one_budget() {
    let mut arena = TermArena::new();
    let sort = Sort::Seq(ArraySortKey::Real);
    let x = arena.declare("x", sort).unwrap();
    let y = arena.declare("y", sort).unwrap();
    let a = arena.var(x);
    let b = arena.var(y);
    let equal = arena.eq(a, b).unwrap();
    let (left, right) = roots();
    let mut assignment = Assignment::new();
    assignment.set(x, Value::Seq(vec![left]));
    assignment.set(y, Value::Seq(vec![right]));
    let mut budget = axeyum_ir::poly_big::admitted::Budget::new(
        axeyum_ir::poly_big::admitted::Limits::default(),
    );
    assert_eq!(
        axeyum_ir::eval_scalar_admitted(&arena, equal, &assignment, &mut budget).unwrap(),
        Value::Bool(true)
    );
    assert!(budget.usage().work > 0);
}
