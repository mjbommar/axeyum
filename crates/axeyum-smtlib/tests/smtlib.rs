//! Reader/writer tests: feature coverage, round trips, and corpus smoke.

use std::fmt::Write as _;

use axeyum_ir::{
    ArraySortKey, Assignment, GenericArrayValue, Op, Sort, SymbolId, TermNode, TermStats, Value,
    eval,
};
use axeyum_smtlib::{ScriptCommand, SmtError, parse_script, write_script};

#[test]
fn parses_core_benchmark_shape() {
    let text = r"
        (set-info :status sat)
        (set-logic QF_BV)
        (declare-fun x () (_ BitVec 8))
        (declare-const y (_ BitVec 8))
        (assert (= (bvadd x y #x01) (_ bv16 8)))
        (assert (bvult x #b00001111))
        (check-sat)
        (exit)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.logic.as_deref(), Some("QF_BV"));
    assert_eq!(script.status.as_deref(), Some("sat"));
    assert_eq!(script.assertions.len(), 2);
    assert_eq!(script.check_sats, 1);
}

#[test]
fn bvite_lowers_to_standard_ite_and_replays_both_guards() {
    let input = "(declare-const g (_ BitVec 1))(assert (= (bvite g #x3 #xc) #x3))";
    let script = parse_script(input).unwrap();
    let canonical = write_script(&script.arena, &script.assertions);
    assert!(canonical.contains("(ite "));
    assert!(!canonical.contains("bvite"));
    let roundtrip = parse_script(&canonical).unwrap();
    for script in [script, roundtrip] {
        let guard = script.arena.find_symbol("g").unwrap();
        for value in [0, 1] {
            let mut assignment = Assignment::new();
            assignment.set(guard, Value::Bv { width: 1, value });
            assert_eq!(
                eval(&script.arena, script.assertions[0], &assignment).unwrap(),
                Value::Bool(value == 1)
            );
        }
    }
}

#[test]
fn bvite_rejects_wrong_arity_and_non_bit_vector_sorts() {
    for expression in [
        "(bvite #b1 #x0)",
        "(bvite true #x0 #x1)",
        "(bvite #b01 #x0 #x1)",
        "(bvite #b1 true false)",
        "(bvite #b1 #x0 #b1)",
        "(bvite #b1 #x0 0)",
    ] {
        assert!(
            parse_script(&format!("(assert (= {expression} {expression}))")).is_err(),
            "{expression}"
        );
    }
}

#[test]
fn bvite_preserves_a_script_declared_function() {
    let text = "(declare-fun bvite (Bool Int Int) Int)
                (assert (= (bvite true 7 9) 8))";
    let script = parse_script(text).unwrap();
    assert!(write_script(&script.arena, &script.assertions).contains("(bvite true 7 9)"));
    let wrong_signature = "(declare-fun bvite (Bool Int Int) Int)
                           (assert (= (bvite #b1 #x0 #x1) #x0))";
    assert!(parse_script(wrong_signature).is_err());
}

#[test]
fn explicit_sequence_containment_replays_contiguous_windows_without_narrowing() {
    for spelling in ["seq.contains", "str.contains"] {
        let source = format!(
            "(declare-const a Int)(declare-const b Int)(declare-const c Int)
             (declare-const d Int)(declare-const e Int)
             (assert ({spelling} (seq.++ (seq.unit a) (seq.unit b) (seq.unit c))
                                (seq.++ (seq.unit d) (seq.unit e))))"
        );
        let script = parse_script(&source).unwrap();
        let symbols = ["a", "b", "c", "d", "e"].map(|name| script.arena.find_symbol(name).unwrap());
        for mask in 0..32 {
            let values = [0, 1, 2, 3, 4].map(|bit| if mask & (1 << bit) == 0 { 0 } else { 65_536 });
            let mut assignment = Assignment::new();
            for (symbol, value) in symbols.into_iter().zip(values) {
                assignment.set(symbol, Value::Int(value));
            }
            let expected = values[..3].windows(2).any(|window| window == &values[3..]);
            assert_eq!(
                eval(&script.arena, script.assertions[0], &assignment).unwrap(),
                Value::Bool(expected),
                "{spelling} {values:?}",
            );
        }
        let canonical = write_script(&script.arena, &script.assertions);
        assert!(!canonical.contains("seq."));
        assert!(parse_script(&canonical).is_ok());
    }
}

#[test]
fn explicit_literal_sequence_containment_returns_a_boolean_constant() {
    for (elements, needle, expected) in [
        ("(seq.unit true) (seq.unit false)", "false", true),
        ("(seq.unit 1) (seq.unit 2)", "0", false),
        ("(seq.unit 0.5) (seq.unit 0.25)", "0.50", true),
        ("(seq.unit 0.5) (seq.unit 0.25)", "0.2501", false),
        (
            "(seq.unit 0) (seq.unit 170141183460469231731687303715884105728)",
            "170141183460469231731687303715884105728",
            true,
        ),
        (
            "(seq.unit 0) (seq.unit 170141183460469231731687303715884105728)",
            "170141183460469231731687303715884105729",
            false,
        ),
    ] {
        let source = format!("(assert (seq.contains (seq.++ {elements}) (seq.unit {needle})))");
        let script = parse_script(&source).unwrap();
        assert_eq!(
            script.arena.node(script.assertions[0]),
            &TermNode::BoolConst(expected),
            "{source}"
        );
    }
}

#[test]
fn explicit_sequence_containment_validates_elements_before_using_lengths() {
    for input in [
        "(seq.contains (seq.unit 0) (seq.++ (seq.unit 0) (seq.unit false)))",
        "(str.contains (seq.unit true) (seq.unit 1))",
        "(seq.contains (seq.unit 1) (seq.unit #b1))",
    ] {
        assert!(
            parse_script(&format!("(assert {input})")).is_err(),
            "{input}"
        );
    }
}

#[test]
fn explicit_sequence_containment_bounds_comparison_work() {
    let haystack = "(seq.unit 0) ".repeat(128);
    let needle = "(seq.unit 0) ".repeat(64);
    let script = format!("(assert (seq.contains (seq.++ {haystack}) (seq.++ {needle})))");
    assert!(matches!(
        parse_script(&script),
        Err(SmtError::ResourceLimit(message)) if message.contains("comparison limit"),
    ));
}

#[test]
fn packed_sequence_unit_rejects_a_different_element_sort_of_the_same_width() {
    for (declared, allowed, rejected) in [("Bool", "false", "0"), ("Int", "0", "#x0000")] {
        let text = format!("(declare-const s (Seq {declared}))(assert (= s (seq.unit {allowed})))");
        assert!(parse_script(&text).is_ok());
        let text =
            format!("(declare-const s (Seq {declared}))(assert (= s (seq.unit {rejected})))");
        assert!(parse_script(&text).is_err());
    }
}

#[test]
fn let_bindings_shadow_and_share() {
    let text = r"
        (set-logic QF_BV)
        (declare-const x (_ BitVec 8))
        (assert (let ((t (bvadd x x))) (= (bvmul t t) (_ bv0 8))))
    ";
    let script = parse_script(text).unwrap();
    // t is shared: mul's two children are the same TermId.
    let stats = TermStats::compute(&script.arena, &script.assertions);
    assert!(stats.tree_nodes > stats.dag_nodes);
    // Evaluator agrees with hand computation under x = 4: t = 8, t*t = 64 != 0.
    let sym = script.arena.find_symbol("x").unwrap();
    let mut asg = Assignment::new();
    asg.set(sym, Value::Bv { width: 8, value: 4 });
    assert_eq!(
        eval(&script.arena, script.assertions[0], &asg).unwrap(),
        Value::Bool(false)
    );
}

#[test]
fn nary_and_parameterized_operators() {
    let text = r"
        (set-logic QF_BV)
        (declare-const a (_ BitVec 4))
        (declare-const p Bool)
        (declare-const q Bool)
        (assert (and p q (=> p q)))
        (assert (= ((_ extract 3 2) a) ((_ rotate_left 1) ((_ extract 1 0) a))))
        (assert (= ((_ zero_extend 4) a) (_ bv7 8)))
        (assert (= ((_ repeat 2) a) (concat a a)))
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 4);
}

#[test]
fn parses_and_round_trips_qf_abv_select_store() {
    let text = r"
        (set-logic QF_ABV)
        (declare-fun mem () (Array (_ BitVec 4) (_ BitVec 8)))
        (declare-const i (_ BitVec 4))
        (declare-const v (_ BitVec 8))
        (assert (= (select (store mem i v) i) v))
        (assert (= (select mem (_ bv3 4)) (_ bv171 8)))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.logic.as_deref(), Some("QF_ABV"));
    assert_eq!(script.assertions.len(), 2);

    let rendered = write_script(&script.arena, &script.assertions);
    assert!(rendered.contains("(Array (_ BitVec 4) (_ BitVec 8))"));
    assert!(rendered.contains("select"));
    assert!(rendered.contains("store"));

    // The written script re-parses to the same number of assertions.
    let reparsed = parse_script(&rendered).unwrap();
    assert_eq!(reparsed.assertions.len(), 2);
}

#[test]
fn parses_and_round_trips_qf_ufbv_applications() {
    let text = r"
        (set-logic QF_UFBV)
        (declare-fun f ((_ BitVec 8)) (_ BitVec 8))
        (declare-fun g ((_ BitVec 8) (_ BitVec 8)) (_ BitVec 8))
        (declare-const x (_ BitVec 8))
        (declare-const y (_ BitVec 8))
        (assert (= (f x) (f y)))
        (assert (= (g x y) (f x)))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.logic.as_deref(), Some("QF_UFBV"));
    assert_eq!(script.assertions.len(), 2);

    let rendered = write_script(&script.arena, &script.assertions);
    // The writer re-declares the functions and selects the UF logic.
    assert!(rendered.contains("(set-logic QF_UFBV)"));
    assert!(rendered.contains("(declare-fun f ((_ BitVec 8)) (_ BitVec 8))"));
    assert!(rendered.contains("(declare-fun g ((_ BitVec 8) (_ BitVec 8)) (_ BitVec 8))"));

    // The written script re-parses to the same number of assertions.
    let reparsed = parse_script(&rendered).unwrap();
    assert_eq!(reparsed.assertions.len(), 2);
}

#[test]
fn parses_and_round_trips_array_valued_function_results() {
    let text = r"
        (set-logic QF_AUFBV)
        (declare-fun f ((_ BitVec 3)) (Array (_ BitVec 4) (_ BitVec 8)))
        (declare-const x (_ BitVec 3))
        (assert (= (select (f x) (_ bv2 4)) (_ bv170 8)))
        (check-sat)
    ";
    let script = parse_script(text).expect("array-valued UF result parses");
    assert_eq!(script.assertions.len(), 1);

    let rendered = write_script(&script.arena, &script.assertions);
    assert!(rendered.contains("(declare-fun f ((_ BitVec 3)) (Array (_ BitVec 4) (_ BitVec 8)))"));
    assert!(rendered.contains("(select (f x) (_ bv2 4))"));
    let reparsed = parse_script(&rendered).expect("rendered array-valued UF reparses");
    assert_eq!(reparsed.assertions.len(), 1);
}

#[test]
fn parses_and_round_trips_qf_lia() {
    let text = r"
        (set-logic QF_LIA)
        (declare-const x Int)
        (declare-const y Int)
        (assert (= (+ (* 2 x) y) 7))
        (assert (< x y))
        (assert (>= x (- 0 3)))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.logic.as_deref(), Some("QF_LIA"));
    assert_eq!(script.assertions.len(), 3);

    let rendered = write_script(&script.arena, &script.assertions);
    assert!(rendered.contains("(set-logic QF_LIA)"));
    assert!(rendered.contains("(declare-const x Int)"));

    // The written script re-parses to the same number of assertions.
    let reparsed = parse_script(&rendered).unwrap();
    assert_eq!(reparsed.assertions.len(), 3);
}

#[test]
fn integer_literals_and_negation_parse() {
    let text = r"
        (set-logic QF_LIA)
        (declare-const x Int)
        (assert (= x (- 5)))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    // `(- 5)` is unary negation; the assertion is `x = -5`.
    let rendered = write_script(&script.arena, &script.assertions);
    let reparsed = parse_script(&rendered).unwrap();
    assert_eq!(reparsed.assertions.len(), 1);
}

#[test]
fn parses_and_round_trips_qf_lra() {
    let text = r"
        (set-logic QF_LRA)
        (declare-const x Real)
        (declare-const y Real)
        (assert (< (+ x y) 1.5))
        (assert (>= x (/ 1.0 3.0)))
        (assert (= y (- 2.0)))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.logic.as_deref(), Some("QF_LRA"));
    assert_eq!(script.assertions.len(), 3);

    let rendered = write_script(&script.arena, &script.assertions);
    assert!(rendered.contains("(set-logic QF_LRA)"));
    assert!(rendered.contains("(declare-const x Real)"));

    // The written script re-parses to the same number of assertions.
    let reparsed = parse_script(&rendered).unwrap();
    assert_eq!(reparsed.assertions.len(), 3);
}

#[test]
fn integer_numerals_coerce_to_real_in_real_context() {
    // The bare numeral `1` is coerced to `Real` because `x` is real.
    let text = r"
        (set-logic QF_LRA)
        (declare-const x Real)
        (assert (< x 1))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 1);
    // Re-render and re-parse to confirm the coerced literal survives.
    let rendered = write_script(&script.arena, &script.assertions);
    let reparsed = parse_script(&rendered).unwrap();
    assert_eq!(reparsed.assertions.len(), 1);
}

#[test]
fn nullary_define_fun_real_const_coerces_int_body() {
    // `(define-fun x () Real 0)` binds a Real constant to the integer literal `0`
    // (SMT-LIB: a numeral denotes a Real in a Reals context). The chained
    // `(<= -1 x 3)` desugars to `(and (<= -1 x) (<= x 3))`. Before slice 4 this
    // raised a `Real vs Int` sort error at the define-fun; now it parses to a
    // trivially-sat script. (The QF_NRA `parser__real-numerals` regress row.)
    let text = r"
        (set-logic QF_NRA)
        (define-fun x () Real 0)
        (assert (<= (- 1) x 3))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 1);
}

#[test]
fn parses_and_round_trips_quantifiers() {
    let text = r"
        (set-logic BV)
        (assert (forall ((x (_ BitVec 4))) (= (bvor x x) x)))
        (assert (exists ((y (_ BitVec 4))) (= y (_ bv3 4))))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 2);

    let rendered = write_script(&script.arena, &script.assertions);
    assert!(rendered.contains("(forall ("));
    assert!(rendered.contains("(exists ("));

    // The written script re-parses to the same number of assertions.
    let reparsed = parse_script(&rendered).unwrap();
    assert_eq!(reparsed.assertions.len(), 2);
}

#[test]
fn nested_quantifier_binding_does_not_capture() {
    // Two separately-scoped `x` binders must not collide.
    let text = r"
        (set-logic BV)
        (assert (and
            (forall ((x (_ BitVec 2))) (bvule x x))
            (exists ((x (_ BitVec 2))) (= x (_ bv1 2)))))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 1);
    let rendered = write_script(&script.arena, &script.assertions);
    assert_eq!(parse_script(&rendered).unwrap().assertions.len(), 1);
}

/// SOUNDNESS (front door): a user `declare-fun` whose name collides with an
/// internally minted `fp.min`/`fp.max` opposite-sign-zero sign bit must resolve
/// to a **distinct** symbol from the internal helper. The parser routes user
/// declares into the arena's user namespace and the fp reduction mints into the
/// disjoint internal namespace, so the crafted alias cannot pin the SMT-LIB-
/// unspecified ±0 result (the `af6c8bf` wrong-`unsat` class).
#[test]
fn user_declare_fun_cannot_alias_internal_fp_signzero_helper() {
    // `fp.max` over +0 / -0 mints the two format/flavor ordered-pair selectors.
    let body = r"(assert (fp.eq (fp.max (_ +zero 8 24) (_ -zero 8 24)) (_ +zero 8 24)))";
    let benign = format!("(set-logic QF_FP)\n{body}\n(check-sat)\n");
    let script = parse_script(&benign).expect("benign fp.max(+0,-0) script parses");

    // Discover the exact internal helper name the reduction minted.
    let signzero: Vec<String> = script
        .arena
        .symbols()
        .filter(|(_, name, _)| name.starts_with("axeyum_fp.max.signzero."))
        .map(|(_, name, _)| name.to_owned())
        .collect();
    assert_eq!(
        signzero.len(),
        2,
        "expected the two ordered-pair fp.max sign selectors, found {signzero:?}",
    );
    let name = &signzero[0];
    // It lives in the internal namespace, and NO user symbol of that name exists.
    assert!(script.arena.find_internal_symbol(name).is_some());
    assert!(
        script.arena.find_symbol(name).is_none(),
        "internal helper leaked into the user namespace",
    );

    // Now the attack: declare a USER symbol of that exact name. Since the added
    // declare interns no expression term, the +0/-0 operand ids — and thus the
    // helper name — are identical to the benign parse.
    let attack =
        format!("(set-logic QF_FP)\n(declare-fun {name} () (_ BitVec 1))\n{body}\n(check-sat)\n");
    let attacked = parse_script(&attack).expect("attack script parses");
    let user = attacked
        .arena
        .find_symbol(name)
        .expect("the user declare-fun created a user symbol");
    let internal = attacked
        .arena
        .find_internal_symbol(name)
        .expect("the fp reduction still minted its internal helper");
    assert_ne!(
        user, internal,
        "user declare-fun aliased the internal fp sign bit — firewall breached",
    );
    // The two same-named symbols are distinct terms (no structural-hash merge).
    let mut arena = attacked.arena;
    assert_ne!(arena.var(user), arena.var(internal));
}

#[test]
fn builtin_operators_take_priority_over_function_names() {
    // A declared function may not shadow a builtin: `bvadd` stays the builtin.
    let text = r"
        (set-logic QF_UFBV)
        (declare-fun f ((_ BitVec 4)) (_ BitVec 4))
        (declare-const x (_ BitVec 4))
        (assert (= (f (bvadd x x)) x))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 1);
    // Re-parse the rendered form to confirm the application survives.
    let rendered = write_script(&script.arena, &script.assertions);
    assert!(rendered.contains("bvadd"));
    let reparsed = parse_script(&rendered).unwrap();
    assert_eq!(reparsed.assertions.len(), 1);
}

#[test]
fn nary_distinct_is_pairwise() {
    let text = r"
        (set-logic QF_BV)
        (assert (distinct (_ bv0 4) (_ bv1 4) (_ bv2 4)))
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(
        eval(&script.arena, script.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(true)
    );

    let text = r"
        (set-logic QF_BV)
        (assert (distinct (_ bv0 4) (_ bv1 4) (_ bv0 4)))
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(
        eval(&script.arena, script.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(false)
    );
}

fn integer_distinct_script(arity: usize) -> String {
    let mut text = String::from("(set-logic QF_NIA)\n");
    for index in 0..arity {
        writeln!(text, "(declare-const x{index} Int)").expect("writing to a String cannot fail");
    }
    text.push_str("(assert (distinct");
    for index in 0..arity {
        write!(text, " x{index}").expect("writing to a String cannot fail");
    }
    text.push_str("))\n(check-sat)\n");
    text
}

#[test]
fn distinct_pair_expansion_has_an_exact_resource_boundary() {
    // 362 choose 2 = 65,341: the largest arity below the 65,536-pair
    // ceiling. The resulting conjunction is balanced, so its depth remains
    // logarithmic instead of becoming a 65k-node spine.
    let near_miss = parse_script(&integer_distinct_script(362));
    assert!(
        near_miss.is_ok(),
        "near-limit distinct must remain supported"
    );

    // 363 choose 2 = 65,703: decline before building the first pair rather
    // than allocating a quadratic term graph.
    let over = parse_script(&integer_distinct_script(363));
    let Err(SmtError::ResourceLimit(detail)) = over else {
        panic!("over-limit distinct must report ResourceLimit, got {over:?}");
    };
    assert!(
        detail.contains("65703"),
        "exact work must be observable: {detail}"
    );
    assert!(
        detail.contains("65536"),
        "limit must be observable: {detail}"
    );
}

#[test]
fn large_distinct_duplicate_short_circuits_after_full_type_check() {
    let mut duplicate =
        String::from("(set-logic QF_NIA)\n(declare-const x Int)\n(assert (distinct");
    for _ in 0..16_525 {
        duplicate.push_str(" x");
    }
    duplicate.push_str("))\n");
    let script = parse_script(&duplicate).expect("a repeated argument is exactly false");
    assert_eq!(
        eval(&script.arena, script.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(false)
    );

    let ill_sorted = r"
        (set-logic ALL)
        (declare-const x Int)
        (declare-const b Bool)
        (assert (distinct x x b))
    ";
    assert!(matches!(parse_script(ill_sorted), Err(SmtError::Ir(_))));
}

#[test]
fn define_fun_aliases_expand() {
    let text = r"
        (set-logic QF_BV)
        (declare-const x (_ BitVec 8))
        (define-fun twice () (_ BitVec 8) (bvadd x x))
        (assert (bvult twice (_ bv100 8)))
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 1);
}

#[test]
fn parameterized_define_fun_macros_expand_hygienically() {
    let text = r"
        (set-logic QF_BV)
        (define-fun add1 ((x (_ BitVec 8))) (_ BitVec 8)
            (bvadd x (_ bv1 8)))
        (assert (= (add1 (_ bv3 8)) (_ bv4 8)))
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 1);
    assert!(
        script.arena.find_symbol("x").is_none(),
        "macro parameters must not leak into global symbols"
    );
    assert_eq!(
        eval(&script.arena, script.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(true)
    );
}

#[test]
fn parameterized_define_fun_checks_arity_and_sorts_at_call_sites() {
    assert!(matches!(
        parse_script(
            r"
            (set-logic QF_BV)
            (define-fun is-zero ((x (_ BitVec 8))) Bool (= x (_ bv0 8)))
            (assert (is-zero (_ bv0 8) (_ bv1 8)))
            "
        ),
        Err(SmtError::Syntax(_))
    ));
    assert!(matches!(
        parse_script(
            r"
            (set-logic QF_BV)
            (define-fun is-zero ((x (_ BitVec 8))) Bool (= x (_ bv0 8)))
            (assert (is-zero true))
            "
        ),
        Err(SmtError::Ir(_))
    ));
}

#[test]
fn unsupported_constructs_are_clear_errors() {
    // `push`/`pop` are now accepted (incremental scoping); they record commands.
    let inc = parse_script("(push 1)").expect("push is accepted");
    assert_eq!(inc.commands.len(), 1);
    // An unknown command is still a clear unsupported error.
    assert!(matches!(
        parse_script("(some-unknown-command 0)"),
        Err(SmtError::Unsupported(_))
    ));
    // Arity-0 `declare-sort` is accepted as a first-class uninterpreted sort; an arity-N
    // (parametric) declared sort is still a graceful unsupported error.
    assert!(parse_script("(declare-sort S 0)").is_ok());
    assert!(matches!(
        parse_script("(declare-sort List 1)"),
        Err(SmtError::Unsupported(_))
    ));
    // n-ary functions over scalar sorts are supported (ADR-0013), mixed AUFLIA
    // signatures may use array parameters, and ADR-0084 admits array results.
    assert!(parse_script("(declare-fun f ((_ BitVec 8)) (_ BitVec 8))").is_ok());
    assert!(parse_script("(declare-fun f ((Array (_ BitVec 4) (_ BitVec 8))) Bool)").is_ok());
    assert!(parse_script("(declare-fun f (Bool) (Array (_ BitVec 4) (_ BitVec 8)))").is_ok());
    assert!(matches!(
        parse_script("(assert (bvadd"),
        Err(SmtError::Syntax(_))
    ));
}

#[test]
fn uninterpreted_sort_is_first_class() {
    // `(declare-sort U 0)` constants resolve to the same declared carrier sort;
    // they are not collapsed to a fixed-width bit-vector.
    let text = r"
        (set-logic QF_UF)
        (declare-sort U 0)
        (declare-fun a () U)
        (declare-fun b () U)
        (assert (= a b))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 1);
    let a = script.arena.find_symbol("a").unwrap();
    let b = script.arena.find_symbol("b").unwrap();
    let (_, sort_a) = script.arena.symbol(a);
    let (_, sort_b) = script.arena.symbol(b);
    let Sort::Uninterpreted(u) = sort_a else {
        panic!("U constant should resolve to an uninterpreted sort, got {sort_a:?}");
    };
    assert_eq!(script.arena.uninterpreted_sort_name(u), "U");
    assert_eq!(
        sort_a, sort_b,
        "both U constants must share one declared sort"
    );

    let rendered = write_script(&script.arena, &script.assertions);
    assert!(rendered.contains("(set-logic QF_UF)"));
    assert!(rendered.contains("(declare-sort U 0)"));
    assert!(rendered.contains("(declare-const a U)"));
    assert_eq!(parse_script(&rendered).unwrap().assertions.len(), 1);
}

#[test]
fn uninterpreted_sort_distinct_stays_many_sorted() {
    // Three pairwise-distinct `U`-typed constants remain in the declared carrier
    // sort. The EUF model builder, not a parser-chosen BV width, supplies distinct
    // replay tokens when the solver returns `sat`.
    let text = r"
        (set-logic QF_UF)
        (declare-sort U 0)
        (declare-fun a () U)
        (declare-fun b () U)
        (declare-fun c () U)
        (assert (distinct a b c))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 1);
    let a = script.arena.find_symbol("a").unwrap();
    let Sort::Uninterpreted(u) = script.arena.symbol(a).1 else {
        panic!("U constant should resolve to an uninterpreted sort");
    };
    assert_eq!(script.arena.uninterpreted_sort_name(u), "U");
}

#[test]
fn uninterpreted_function_over_sort_parses() {
    // A function over the uninterpreted sort `(declare-fun f (U) U)` remains a
    // many-sorted EUF function; a congruence formula (a = b ∧ f(a) ≠ f(b))
    // parses cleanly into two assertions.
    let text = r"
        (set-logic QF_UF)
        (declare-sort U 0)
        (declare-fun a () U)
        (declare-fun b () U)
        (declare-fun f (U) U)
        (assert (= a b))
        (assert (not (= (f a) (f b))))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 2);
    let f = script.arena.find_function("f").unwrap();
    let (_, params, result) = script.arena.function(f);
    assert_eq!(params.len(), 1);
    assert!(matches!(params[0], Sort::Uninterpreted(_)));
    assert_eq!(params[0], result);
    assert_eq!(script.arena.sort_of(script.assertions[1]), Sort::Bool);
}

#[test]
fn uninterpreted_sort_collisions_and_arity_are_errors() {
    // Duplicate declared sort name.
    assert!(matches!(
        parse_script("(declare-sort U 0) (declare-sort U 0)"),
        Err(SmtError::Syntax(_))
    ));
    // A builtin sort name cannot be redeclared.
    assert!(matches!(
        parse_script("(declare-sort Int 0)"),
        Err(SmtError::Syntax(_))
    ));
    // Non-numeric arity is a syntax error.
    assert!(matches!(
        parse_script("(declare-sort U x)"),
        Err(SmtError::Syntax(_))
    ));
    // Parametric (arity ≥ 1) is gracefully unsupported.
    assert!(matches!(
        parse_script("(declare-sort Pair 2)"),
        Err(SmtError::Unsupported(_))
    ));
}

#[test]
fn malformed_commands_are_rejected_instead_of_truncated() {
    assert!(matches!(
        parse_script("(check-sat true)"),
        Err(SmtError::Syntax(_))
    ));
    assert!(matches!(
        parse_script("(assert true false)"),
        Err(SmtError::Syntax(_))
    ));
    assert!(matches!(
        parse_script("(set-logic QF_BV QF_ABV)"),
        Err(SmtError::Syntax(_))
    ));
    assert!(matches!(
        parse_script("(declare-const x (_ BitVec 8) extra)"),
        Err(SmtError::Syntax(_))
    ));
}

#[test]
fn define_fun_declared_sort_must_match_body() {
    let text = r"
        (set-logic QF_BV)
        (define-fun bad () Bool (_ bv0 1))
    ";
    assert!(matches!(parse_script(text), Err(SmtError::Ir(_))));
}

#[test]
fn write_parse_round_trip_preserves_structure() {
    let text = r"
        (set-logic QF_BV)
        (declare-const x (_ BitVec 8))
        (declare-const p Bool)
        (assert (let ((t (bvadd x (_ bv1 8))))
            (ite p (bvule (bvmul t t) (_ bv64 8)) (= t (_ bv5 8)))))
        (assert ((_ sign_extend 0) x (_ bv0 8)))
    ";
    // The second assert is bogus on purpose? No — keep it valid:
    let text = text.replace("(assert ((_ sign_extend 0) x (_ bv0 8)))", "");
    let first = parse_script(&text).unwrap();
    let exported = write_script(&first.arena, &first.assertions);
    let second = parse_script(&exported).unwrap();
    // Semantically identical: evaluate both under the same assignments.
    let sym_of =
        |s: &axeyum_smtlib::Script, n: &str| -> SymbolId { s.arena.find_symbol(n).unwrap() };
    for xv in [0u128, 4, 5, 200, 255] {
        for pv in [false, true] {
            let mut a1 = Assignment::new();
            a1.set(
                sym_of(&first, "x"),
                Value::Bv {
                    width: 8,
                    value: xv,
                },
            );
            a1.set(sym_of(&first, "p"), Value::Bool(pv));
            let mut a2 = Assignment::new();
            a2.set(
                sym_of(&second, "x"),
                Value::Bv {
                    width: 8,
                    value: xv,
                },
            );
            a2.set(sym_of(&second, "p"), Value::Bool(pv));
            assert_eq!(
                eval(&first.arena, first.assertions[0], &a1).unwrap(),
                eval(&second.arena, second.assertions[0], &a2).unwrap(),
                "x={xv} p={pv}"
            );
        }
    }
}

#[test]
fn writer_escapes_symbols_and_avoids_generated_name_collisions() {
    use axeyum_ir::TermArena;

    let mut a = TermArena::new();
    let x = a.bv_var("x y", 8).unwrap();
    let one = a.bv_const(8, 1).unwrap();
    let sum = a.bv_add(x, one).unwrap();
    let collision = a.bv_var("axy.t2", 8).unwrap();
    let shared = a.eq(sum, sum).unwrap();
    let mentions_collision = a.eq(collision, collision).unwrap();

    let exported = write_script(&a, &[shared, mentions_collision]);
    assert!(exported.contains("(declare-const |x y| (_ BitVec 8))"));
    assert!(exported.contains("(declare-const axy.t2 (_ BitVec 8))"));
    assert!(exported.contains("(define-fun axy.t2.1"));

    let reparsed = parse_script(&exported).unwrap();
    assert!(reparsed.arena.find_symbol("x y").is_some());
    assert!(reparsed.arena.find_symbol("axy.t2").is_some());
    assert_eq!(reparsed.assertions.len(), 2);
}

#[test]
fn writer_reserves_declared_function_names_for_shared_definitions() {
    let mut arena = axeyum_ir::TermArena::new();
    let x = arena.bv_var("x", 8).unwrap();
    let one = arena.bv_const(8, 1).unwrap();
    let sum = arena.bv_add(x, one).unwrap();
    let name = format!("axy.t{}", sum.index());
    let function = arena
        .declare_fun(&name, &[Sort::BitVec(8)], Sort::BitVec(8))
        .unwrap();
    let call = arena.apply(function, &[x]).unwrap();
    let shared = arena.eq(sum, sum).unwrap();
    let assertion = arena.eq(call, one).unwrap();
    let exported = write_script(&arena, &[shared, assertion]);
    assert!(exported.contains(&format!("(define-fun {name}.1 ()")));
    let parsed = parse_script(&exported).unwrap();
    assert!(parsed.arena.find_function(&name).is_some());
    assert_eq!(parsed.assertions.len(), 2);
}

#[test]
fn export_is_linear_in_dag_not_tree() {
    use axeyum_ir::TermArena;
    // The 2^k bomb must export in linear size via define-fun sharing.
    let mut a = TermArena::new();
    let mut t = a.bv_var("x", 64).unwrap();
    for _ in 0..100 {
        t = a.bv_add(t, t).unwrap();
    }
    let zero = a.bv_const(64, 0).unwrap();
    let f = a.eq(t, zero).unwrap();
    let exported = write_script(&a, &[f]);
    assert!(
        exported.len() < 20_000,
        "export must stay linear, got {} bytes",
        exported.len()
    );
    // And it must parse back.
    let back = parse_script(&exported).unwrap();
    assert_eq!(back.assertions.len(), 1);
}

#[test]
fn corpus_smoke_ingests_local_benchmarks_when_present() {
    // Runtime-skipped where the (gitignored) public corpus is absent (CI).
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../corpus/public/non-incremental/QF_ABV");
    if !dir.exists() {
        eprintln!("corpus absent; skipping");
        return;
    }
    let mut tried = 0;
    let mut parsed = 0;
    let mut unsupported = 0;
    let mut resource_limited = 0;
    for entry in walk(&dir) {
        if tried >= 25 {
            break;
        }
        let Ok(text) = std::fs::read_to_string(&entry) else {
            continue;
        };
        tried += 1;
        match parse_script(&text) {
            Ok(_) => parsed += 1,
            // QF_ABV files contain arrays — Unsupported is the correct,
            // classified outcome until arrays land (Phase 7).
            Err(SmtError::Unsupported(_) | SmtError::Ir(_)) => unsupported += 1,
            Err(SmtError::ResourceLimit(_)) => resource_limited += 1,
            Err(SmtError::Syntax(e)) => panic!("syntax error on {entry:?}: {e}"),
            // `parse_script` passes no deadline, so this is unreachable here. It
            // is spelled out rather than wildcarded so that a future variant
            // still breaks this match instead of being silently absorbed.
            Err(SmtError::DeadlineExceeded(phase)) => {
                panic!("deadline-free parse_script reported a deadline in {phase}")
            }
        }
    }
    eprintln!(
        "corpus smoke: {parsed} parsed, {unsupported} unsupported, \
         {resource_limited} resource-limited of {tried}"
    );
    assert!(tried > 0);
}

fn walk(dir: &std::path::Path) -> Vec<std::path::PathBuf> {
    let mut files = Vec::new();
    let mut dirs = vec![dir.to_path_buf()];
    while let Some(d) = dirs.pop() {
        let Ok(entries) = std::fs::read_dir(&d) else {
            continue;
        };
        for e in entries.flatten() {
            let p = e.path();
            if p.is_dir() {
                dirs.push(p);
            } else if p.extension().is_some_and(|x| x == "smt2") {
                files.push(p);
            }
        }
        if files.len() > 200 {
            break;
        }
    }
    files.sort();
    files
}

#[test]
fn parses_and_round_trips_lia_div_mod_abs() {
    let text = r"
        (set-logic QF_LIA)
        (declare-const x Int)
        (assert (= (mod x 3) 2))
        (assert (= (div x 4) 1))
        (assert (= (abs x) 5))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 3);

    let rendered = write_script(&script.arena, &script.assertions);
    assert!(rendered.contains("(mod "), "renders mod: {rendered}");
    assert!(rendered.contains("(div "), "renders div: {rendered}");
    assert!(rendered.contains("(abs "), "renders abs: {rendered}");

    let reparsed = parse_script(&rendered).unwrap();
    assert_eq!(reparsed.assertions.len(), 3);
}

#[test]
fn parses_lia_divisible() {
    let text = r"
        (set-logic QF_LIA)
        (declare-const x Int)
        (assert ((_ divisible 3) x))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 1);
    // desugars to (= (mod x 3) 0), which re-parses fine.
    let rendered = write_script(&script.arena, &script.assertions);
    let reparsed = parse_script(&rendered).unwrap();
    assert_eq!(reparsed.assertions.len(), 1);
}

#[test]
fn parses_and_round_trips_const_array() {
    let text = r"
        (set-logic QF_ABV)
        (declare-const i (_ BitVec 4))
        (assert (= (select ((as const (Array (_ BitVec 4) (_ BitVec 8))) (_ bv0 8)) i) (_ bv0 8)))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 1);
    let rendered = write_script(&script.arena, &script.assertions);
    assert!(
        rendered.contains("(as const (Array (_ BitVec 4) (_ BitVec 8)))"),
        "renders as const: {rendered}"
    );
    let reparsed = parse_script(&rendered).unwrap();
    assert_eq!(reparsed.assertions.len(), 1);
}

#[test]
fn parses_and_round_trips_bv_int_coercions() {
    let text = r"
        (set-logic QF_UFBV)
        (declare-const x (_ BitVec 8))
        (declare-const y Int)
        (assert (= (bv2nat x) 200))
        (assert (= ((_ int2bv 8) y) x))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 2);
    let rendered = write_script(&script.arena, &script.assertions);
    assert!(rendered.contains("(bv2nat "), "renders bv2nat: {rendered}");
    assert!(
        rendered.contains("((_ int2bv 8) "),
        "renders int2bv: {rendered}"
    );
    let reparsed = parse_script(&rendered).unwrap();
    assert_eq!(reparsed.assertions.len(), 2);
}

#[test]
fn parses_bv_overflow_predicates() {
    // bvuaddo(0xff, 0x01) on 8-bit is true (255 + 1 overflows); the formula
    // asserting it must parse and be satisfiable (it is a true ground fact).
    let text = r"
        (set-logic QF_BV)
        (assert (bvuaddo (_ bv255 8) (_ bv1 8)))
        (assert (not (bvuaddo (_ bv1 8) (_ bv1 8))))
        (assert (bvnego (_ bv128 8)))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 3);
    // round-trips structurally (desugared to bvadd/extract/eq); re-parses.
    let rendered = write_script(&script.arena, &script.assertions);
    let reparsed = parse_script(&rendered).unwrap();
    assert_eq!(reparsed.assertions.len(), 3);
}

#[test]
fn parses_symbolic_real_division() {
    let text = r"
        (set-logic QF_NRA)
        (declare-const x Real)
        (declare-const y Real)
        (assert (= (/ x y) 2.0))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 1);
    let rendered = write_script(&script.arena, &script.assertions);
    assert!(rendered.contains("(/ "), "renders /: {rendered}");
    let reparsed = parse_script(&rendered).unwrap();
    assert_eq!(reparsed.assertions.len(), 1);
}

#[test]
fn folds_constant_int_real_coercions() {
    // (to_real 3) = 3.0, (to_int 7/2) = 3, (is_int 4.0) = true, (is_int 3.5) = false.
    let text = r"
        (set-logic QF_LIRA)
        (declare-const x Real)
        (assert (= x (to_real 3)))
        (assert (> (to_int 3.5) 2))
        (assert (is_int 4.0))
        (assert (not (is_int 3.5)))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 4);
}

#[test]
fn coerces_non_constant_int_to_real_in_mixed_arithmetic() {
    // An Int *variable* `n` appearing in a Real `+` / `=` context is embedded via
    // the exact `to_real` operator. Bind n := 2, y := 5.0 and evaluate:
    //   (= y (+ (to_real n) 3.0))  ->  5.0 == 2 + 3.0  ->  true.
    let text = r"
        (set-logic QF_LIRA)
        (declare-fun n () Int)
        (declare-fun y () Real)
        (assert (= y (+ n 3.0)))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 1);

    let n = script.arena.find_symbol("n").unwrap();
    let y = script.arena.find_symbol("y").unwrap();

    // n = 2, y = 5.0 -> assertion true (5.0 == to_real(2) + 3.0).
    let mut asg_true = Assignment::new();
    asg_true.set(n, Value::Int(2));
    asg_true.set(y, Value::Real(axeyum_ir::Rational::integer(5)));
    assert_eq!(
        eval(&script.arena, script.assertions[0], &asg_true).unwrap(),
        Value::Bool(true),
    );

    // n = 2, y = 4.0 -> assertion false (4.0 != 5.0).
    let mut asg_false = Assignment::new();
    asg_false.set(n, Value::Int(2));
    asg_false.set(y, Value::Real(axeyum_ir::Rational::integer(4)));
    assert_eq!(
        eval(&script.arena, script.assertions[0], &asg_false).unwrap(),
        Value::Bool(false),
    );

    // Round-trips through the writer (the coercion survives re-parse).
    let rendered = write_script(&script.arena, &script.assertions);
    let reparsed = parse_script(&rendered).unwrap();
    assert_eq!(reparsed.assertions.len(), 1);
}

#[test]
fn coerces_integer_branches_in_real_ite_context() {
    // SAL's gasburner QF_LRA family uses this exact shape: the then branch is
    // Real through mixed addition while the else branch is the bare numeral 0.
    // SMT-LIB gives both branches one common Real sort.
    let text = r"
        (set-logic QF_LRA)
        (declare-fun p () Bool)
        (declare-fun x () Real)
        (assert (= x (ite p (+ 0 x) 0)))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 1);

    let p = script.arena.find_symbol("p").unwrap();
    let x = script.arena.find_symbol("x").unwrap();
    let mut assignment = Assignment::new();
    assignment.set(p, Value::Bool(false));
    assignment.set(x, Value::Real(axeyum_ir::Rational::integer(0)));
    assert_eq!(
        eval(&script.arena, script.assertions[0], &assignment).unwrap(),
        Value::Bool(true),
    );

    let rendered = write_script(&script.arena, &script.assertions);
    assert!(rendered.contains("(ite p (+ 0.0 x) 0.0)"), "{rendered}");
    assert_eq!(parse_script(&rendered).unwrap().assertions.len(), 1);
}

#[test]
fn coerces_symbolic_int_branch_in_real_ite_context() {
    let text = r"
        (set-logic QF_LIRA)
        (declare-fun p () Bool)
        (declare-fun n () Int)
        (declare-fun x () Real)
        (assert (= x (ite p n 0.5)))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    let rendered = write_script(&script.arena, &script.assertions);
    assert!(rendered.contains("(ite p (to_real n)"), "{rendered}");
    assert_eq!(parse_script(&rendered).unwrap().assertions.len(), 1);
}

#[test]
fn coerces_non_constant_int_in_mixed_comparison() {
    // Int variable `n` on the Real side of `<`: (< n y) with n := 3, y := 4.5
    // is true (to_real(3) = 3 < 4.5); with y := 2.5 it is false.
    let text = r"
        (set-logic QF_LIRA)
        (declare-fun n () Int)
        (declare-fun y () Real)
        (assert (< n y))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 1);

    let n = script.arena.find_symbol("n").unwrap();
    let y = script.arena.find_symbol("y").unwrap();

    let mut asg_true = Assignment::new();
    asg_true.set(n, Value::Int(3));
    asg_true.set(y, Value::Real(axeyum_ir::Rational::new(9, 2)));
    assert_eq!(
        eval(&script.arena, script.assertions[0], &asg_true).unwrap(),
        Value::Bool(true),
    );

    let mut asg_false = Assignment::new();
    asg_false.set(n, Value::Int(3));
    asg_false.set(y, Value::Real(axeyum_ir::Rational::new(5, 2)));
    assert_eq!(
        eval(&script.arena, script.assertions[0], &asg_false).unwrap(),
        Value::Bool(false),
    );
}

#[test]
fn real_division_over_integer_constants_folds_to_rational() {
    // `/` is always Real-typed: `(/ 1 4)` over two integer constants denotes the
    // rational 1/4, even though neither operand is syntactically Real. Bind
    // y := 1/4 and check (= y (/ 1 4)) -> true; y := 1/2 -> false.
    let text = r"
        (set-logic QF_NRA)
        (declare-fun y () Real)
        (assert (= y (/ 1 4)))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 1);

    let y = script.arena.find_symbol("y").unwrap();
    let mut asg_true = Assignment::new();
    asg_true.set(y, Value::Real(axeyum_ir::Rational::new(1, 4)));
    assert_eq!(
        eval(&script.arena, script.assertions[0], &asg_true).unwrap(),
        Value::Bool(true),
    );
    let mut asg_false = Assignment::new();
    asg_false.set(y, Value::Real(axeyum_ir::Rational::new(1, 2)));
    assert_eq!(
        eval(&script.arena, script.assertions[0], &asg_false).unwrap(),
        Value::Bool(false),
    );
}

#[test]
fn pure_int_context_is_not_coerced() {
    // No Real operand anywhere: `div`/`mod`/`<` stay integer-typed. Evaluating
    // (= (div n 2) 3) with n := 7 gives 7 div 2 = 3 -> true, exercising integer
    // (not real) division — the coercion must NOT fire here.
    let text = r"
        (set-logic QF_LIA)
        (declare-fun n () Int)
        (assert (= (div n 2) 3))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 1);

    let n = script.arena.find_symbol("n").unwrap();
    // The asserted equality's left operand is Int-sorted (integer div), so the
    // result stays an integer comparison.
    assert_eq!(script.arena.sort_of(script.assertions[0]), Sort::Bool);

    let mut asg = Assignment::new();
    asg.set(n, Value::Int(7));
    assert_eq!(
        eval(&script.arena, script.assertions[0], &asg).unwrap(),
        Value::Bool(true),
    );
    // 6 div 2 = 3 too; 8 div 2 = 4 -> false. Confirms truncating int division.
    let mut asg2 = Assignment::new();
    asg2.set(n, Value::Int(8));
    assert_eq!(
        eval(&script.arena, script.assertions[0], &asg2).unwrap(),
        Value::Bool(false),
    );
}

#[test]
fn parses_attributed_terms_with_patterns() {
    // (! body :pattern (...)) and (! ... :named n) denote the inner term; the
    // annotations are dropped. Common in quantified benchmarks.
    let text = r"
        (set-logic QF_LIA)
        (declare-const x Int)
        (assert (! (> x 0) :named c1))
        (assert (! (< x 10) :pattern ((+ x 1))))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 2);
}

#[test]
fn parses_floating_point_predicates_and_literals() {
    // Float32 declarations, fp literals, special constants, comparisons, and
    // classification all parse (lowered to bit-vectors; ADR-0023).
    let text = r"
        (set-logic QF_FP)
        (declare-const x Float32)
        (assert (fp.isNaN (_ NaN 8 24)))
        (assert (not (fp.isNaN x)))
        (assert (fp.lt x (fp #b0 #b10000000 #b00000000000000000000000)))
        (assert (fp.isInfinite (_ +oo 8 24)))
        (assert (= (fp.abs x) (fp.abs (fp.neg x))))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 5);
}

#[test]
fn parses_and_evaluates_rounding_mode_fp_arithmetic() {
    // `fp.add RNE 1.0 1.0 == 2.0` over Float32: the rounding-mode FP front-end
    // lowers to the validated axeyum-fp builders, so the ground assertion
    // evaluates to true. (1.0 = 0x3F800000, 2.0 = 0x40000000.)
    let text = r"
        (set-logic QF_FP)
        (assert (fp.eq
                  (fp.add RNE
                    (fp #b0 #b01111111 #b00000000000000000000000)
                    (fp #b0 #b01111111 #b00000000000000000000000))
                  (fp #b0 #b10000000 #b00000000000000000000000)))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 1);
    let v = eval(&script.arena, script.assertions[0], &Assignment::default()).unwrap();
    assert_eq!(v, Value::Bool(true));
}

#[test]
fn rounding_mode_sort_symbol_and_alias() {
    // `RoundingMode` is a first-class five-element sort; a `define-fun` alias
    // binding a literal mode resolves to a value of that same sort.
    let mut script = parse_script(
        r"
        (set-logic QF_FP)
        (declare-const rm RoundingMode)
        (define-fun rne () RoundingMode roundNearestTiesToEven)
        (declare-const x Float32)
        (assert (fp.eq (fp.add rm x x) (fp.add rne x x)))
        (check-sat)
    ",
    )
    .unwrap();
    // No declaration-local guard is needed: every origin canonicalizes the
    // three-bit implementation code into the five-value carrier.
    let rm = script.arena.find_symbol("rm").unwrap();
    let rm_var = script.arena.var(rm);
    assert_eq!(script.arena.sort_of(rm_var), Sort::RoundingMode);
    assert_eq!(script.assertions.len(), 1);
    // Under rm = 0 (RNE) the symbolic `fp.add rm x x` agrees with the alias
    // `fp.add rne x x` for any x: the `fp.eq` body evaluates to true.
    let x = script.arena.find_symbol("x").unwrap();
    let mut asg = Assignment::new();
    asg.set(rm, Value::Bv { width: 3, value: 0 });
    // x = 1.0f32 = 0x3F800000.
    asg.set(
        x,
        Value::Bv {
            width: 32,
            value: 0x3F80_0000,
        },
    );
    let body = script.assertions[0];
    assert_eq!(eval(&script.arena, body, &asg).unwrap(), Value::Bool(true));
}

#[test]
fn rounding_mode_literal_byte_identical_and_symbolic_modes_differ() {
    // 1) Literal-mode op is byte-identical to the pre-symbolic-rm behavior:
    //    fp.add RNE 1.0 1.0 == 2.0 over Float32 evaluates to true (ground).
    let lit = parse_script(
        r"
        (set-logic QF_FP)
        (assert (fp.eq
                  (fp.add RNE
                    (fp #b0 #b01111111 #b00000000000000000000000)
                    (fp #b0 #b01111111 #b00000000000000000000000))
                  (fp #b0 #b10000000 #b00000000000000000000000)))
        (check-sat)
    ",
    )
    .unwrap();
    assert_eq!(
        eval(&lit.arena, lit.assertions[0], &Assignment::default()).unwrap(),
        Value::Bool(true)
    );

    // 2) Symbolic rm: 1/3 over Float32 rounds *up* under RTP and *down* under RTN,
    //    so `(fp.div rm 1.0 3.0)` yields different values under the two modes — a
    //    `distinct`/disequality over modes is satisfiable. The user assertion
    //    compares the symbolic quotient against the *literal-RTP* quotient: it
    //    holds under rm = RTP (2) but not under rm = RTN (3), proving the 5-way
    //    select picks the right mode.
    let sym = parse_script(
        r"
        (set-logic QF_FP)
        (declare-const rm RoundingMode)
        (assert (fp.eq
                  (fp.div rm
                    (fp #b0 #b01111111 #b00000000000000000000000)
                    (fp #b0 #b10000000 #b10000000000000000000000))
                  (fp.div roundTowardPositive
                    (fp #b0 #b01111111 #b00000000000000000000000)
                    (fp #b0 #b10000000 #b10000000000000000000000))))
        (check-sat)
    ",
    )
    .unwrap();
    let rm = sym.arena.find_symbol("rm").unwrap();
    // The assertion's truth depends on the rm value (true under RTP, false under RTN).
    let user = sym
        .assertions
        .iter()
        .copied()
        .find(|&a| {
            let mut asg_up = Assignment::new();
            asg_up.set(rm, Value::Bv { width: 3, value: 2 });
            let mut asg_down = Assignment::new();
            asg_down.set(rm, Value::Bv { width: 3, value: 3 });
            eval(&sym.arena, a, &asg_up) != eval(&sym.arena, a, &asg_down)
        })
        .expect("the fp.div assertion's truth depends on the rounding mode");
    let mut asg_up = Assignment::new();
    asg_up.set(rm, Value::Bv { width: 3, value: 2 });
    let mut asg_down = Assignment::new();
    asg_down.set(rm, Value::Bv { width: 3, value: 3 });
    // rm = RTP token (2) selects the RTP result → equal to the literal-RTP side.
    assert_eq!(eval(&sym.arena, user, &asg_up).unwrap(), Value::Bool(true));
    // rm = RTN token (3) selects the RTN result → differs from RTP → not equal.
    assert_eq!(
        eval(&sym.arena, user, &asg_down).unwrap(),
        Value::Bool(false)
    );
}

#[test]
fn parses_symbolic_round_to_integral_and_fp_conversions() {
    use axeyum_ir::Sort;

    // fp.roundToIntegral now uses the symbolic builder, so it parses over a
    // declared (non-constant) Float32 operand.
    let sym = parse_script(
        r"
        (set-logic QF_FP)
        (declare-const x Float32)
        (assert (fp.eq (fp.roundToIntegral RTZ x) x))
        (check-sat)
    ",
    )
    .unwrap();
    assert_eq!(sym.assertions.len(), 1);

    // fp.roundToIntegral RTZ 2.5 == 2.0 evaluates to true (constant operand).
    // 2.5 = (fp 0 10000000 0100…0), 2.0 = (fp 0 10000000 0…0) over Float32.
    let rti = parse_script(
        r"
        (set-logic QF_FP)
        (assert (fp.eq
                  (fp.roundToIntegral RTZ
                    (fp #b0 #b10000000 #b01000000000000000000000))
                  (fp #b0 #b10000000 #b00000000000000000000000)))
        (check-sat)
    ",
    )
    .unwrap();
    let v = eval(&rti.arena, rti.assertions[0], &Assignment::default()).unwrap();
    assert_eq!(v, Value::Bool(true));

    // fp.to_real on a constant 2.0 folds to the rational 2.
    let to_real = parse_script(
        r"
        (set-logic QF_FP)
        (assert (= (fp.to_real (fp #b0 #b10000000 #b00000000000000000000000)) 2.0))
        (check-sat)
    ",
    )
    .unwrap();
    let v = eval(
        &to_real.arena,
        to_real.assertions[0],
        &Assignment::default(),
    )
    .unwrap();
    assert_eq!(v, Value::Bool(true));

    // ((_ to_fp 8 24) bv) bit-reinterprets a BitVec(32) as Float32 (identity);
    // classifying the reinterpreted 2.0 pattern as not-NaN is true.
    let reinterpret = parse_script(
        r"
        (set-logic QF_FP)
        (assert (not (fp.isNaN ((_ to_fp 8 24) #x40000000))))
        (check-sat)
    ",
    )
    .unwrap();
    let v = eval(
        &reinterpret.arena,
        reinterpret.assertions[0],
        &Assignment::default(),
    )
    .unwrap();
    assert_eq!(v, Value::Bool(true));
    assert_eq!(
        reinterpret.arena.sort_of(reinterpret.assertions[0]),
        Sort::Bool
    );
}

#[test]
#[allow(clippy::similar_names)]
fn parses_and_folds_unambiguous_fp_conversions() {
    // real → fp: (_ to_fp 8 24) RNE 2.0 == the Float32 bit pattern for 2.0.
    let r2fp = parse_script(
        r"
        (set-logic QF_FP)
        (assert (fp.eq ((_ to_fp 8 24) RNE 2.0)
                       (fp #b0 #b10000000 #b00000000000000000000000)))
        (check-sat)
    ",
    )
    .unwrap();
    let v = eval(&r2fp.arena, r2fp.assertions[0], &Assignment::default()).unwrap();
    assert_eq!(v, Value::Bool(true));

    // unsigned bv → fp: (_ to_fp_unsigned 8 24) RNE #x00000002 == 2.0.
    let u2fp = parse_script(
        r"
        (set-logic QF_BVFP)
        (assert (fp.eq ((_ to_fp_unsigned 8 24) RNE #x00000002)
                       (fp #b0 #b10000000 #b00000000000000000000000)))
        (check-sat)
    ",
    )
    .unwrap();
    let v = eval(&u2fp.arena, u2fp.assertions[0], &Assignment::default()).unwrap();
    assert_eq!(v, Value::Bool(true));

    // fp → unsigned bv: (_ fp.to_ubv 32) RNE 2.0 == #x00000002.
    let to_ubv_script = parse_script(
        r"
        (set-logic QF_BVFP)
        (assert (= ((_ fp.to_ubv 32) RNE (fp #b0 #b10000000 #b00000000000000000000000))
                   #x00000002))
        (check-sat)
    ",
    )
    .unwrap();
    let v = eval(
        &to_ubv_script.arena,
        to_ubv_script.assertions[0],
        &Assignment::default(),
    )
    .unwrap();
    assert_eq!(v, Value::Bool(true));

    // fp → signed bv: (_ fp.to_sbv 32) RNE -2.0 == the two's-complement of 2.
    let to_sbv_script = parse_script(
        r"
        (set-logic QF_BVFP)
        (assert (= ((_ fp.to_sbv 32) RNE (fp #b1 #b10000000 #b00000000000000000000000))
                   (bvneg #x00000002)))
        (check-sat)
    ",
    )
    .unwrap();
    let v = eval(
        &to_sbv_script.arena,
        to_sbv_script.assertions[0],
        &Assignment::default(),
    )
    .unwrap();
    assert_eq!(v, Value::Bool(true));

    // Non-dyadic real → fp is rounded once by exact integer arithmetic.
    let nd = parse_script(
        r"
        (set-logic QF_FP)
        (assert (fp.isNaN ((_ to_fp 8 24) RNE (/ 1.0 3.0))))
        (check-sat)
    ",
    )
    .expect("non-dyadic Real-to-FP is exact and supported");
    assert_eq!(
        eval(&nd.arena, nd.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(false),
        "rounded 1/3 is finite, not NaN"
    );

    // A symbolic bit-vector-source to_fp is now signed-BV->FP (no longer
    // ambiguous, since FP operands carry Sort::Float): it parses into a circuit.
    let sbv_sym = parse_script(
        r"
        (set-logic QF_BVFP)
        (declare-const b (_ BitVec 32))
        (assert (fp.isNaN ((_ to_fp 8 24) RNE b)))
        (check-sat)
    ",
    );
    assert!(
        sbv_sym.is_ok(),
        "symbolic signed-BV->FP should parse: {sbv_sym:?}"
    );
}

#[test]
#[allow(clippy::similar_names)]
fn parses_sort_disambiguated_to_fp_conversions() {
    // ADR-0026 stage 2/3: with a first-class Float sort, (_ to_fp eb sb) is
    // disambiguated by operand sort, so FP->FP reformat and signed-BV->FP both
    // parse and fold (previously rejected as ambiguous).

    // Float64 2.0 -> Float32 2.0. F64 2.0 = (fp 0 10000000000 0…0[52]);
    // F32 2.0 = 0x40000000.
    let fp_to_fp = parse_script(
        r"
        (set-logic QF_FP)
        (assert (fp.eq
                  ((_ to_fp 8 24) RNE
                    (fp #b0 #b10000000000
                        #b0000000000000000000000000000000000000000000000000000))
                  (fp #b0 #b10000000 #b00000000000000000000000)))
        (check-sat)
    ",
    )
    .unwrap();
    let v = eval(
        &fp_to_fp.arena,
        fp_to_fp.assertions[0],
        &Assignment::default(),
    )
    .unwrap();
    assert_eq!(v, Value::Bool(true));

    // Signed bit-vector -2 (two's complement 0xFFFFFFFE) -> Float32 -2.0.
    let sbv_to_fp = parse_script(
        r"
        (set-logic QF_BVFP)
        (assert (fp.eq ((_ to_fp 8 24) RNE #xFFFFFFFE)
                       (fp #b1 #b10000000 #b00000000000000000000000)))
        (check-sat)
    ",
    )
    .unwrap();
    let v = eval(
        &sbv_to_fp.arena,
        sbv_to_fp.assertions[0],
        &Assignment::default(),
    )
    .unwrap();
    assert_eq!(v, Value::Bool(true));

    // A declared Float32 variable now carries the Float sort, and round-trips
    // through to_fp identity (Float32 -> Float32) symbolically (sat).
    let decl = parse_script(
        r"
        (set-logic QF_FP)
        (declare-const x Float32)
        (assert (fp.eq ((_ to_fp 8 24) RNE x) x))
        (check-sat)
    ",
    )
    .unwrap();
    let sym = decl.arena.find_symbol("x").unwrap();
    assert_eq!(
        decl.arena.symbol(sym).1,
        axeyum_ir::Sort::Float { exp: 8, sig: 24 }
    );
}

#[test]
fn folds_constant_float64_fma() {
    // Constant F64 fp.fma operands under RNE fold via native mul_add:
    // fma(2.0, 3.0, 1.0) == 7.0 (Float64). (The symbolic F64 circuit also runs,
    // through the wide bit-vector path — see the solver-level fma tests.)
    // Constants built by bit reinterpret of their IEEE hex patterns.
    let script = parse_script(
        r"
        (set-logic QF_FP)
        (assert (fp.eq
                  (fp.fma RNE
                    ((_ to_fp 11 53) #x4000000000000000)
                    ((_ to_fp 11 53) #x4008000000000000)
                    ((_ to_fp 11 53) #x3FF0000000000000))
                  ((_ to_fp 11 53) #x401C000000000000)))
        (check-sat)
    ",
    )
    .unwrap();
    let v = eval(&script.arena, script.assertions[0], &Assignment::default()).unwrap();
    assert_eq!(v, Value::Bool(true));
}

#[test]
fn float128_nonarithmetic_ops_decide() {
    // F128 (15,113) is exactly 128 bits, so the whole non-arithmetic surface —
    // classification, comparison, sign, min/max, eq — decides with no wider
    // intermediate. Each assertion below is a tautology over F128 constants.
    let tautologies = [
        "(fp.isInfinite (_ +oo 15 113))",
        "(not (fp.isNaN (_ +oo 15 113)))",
        "(fp.isNaN (_ NaN 15 113))",
        "(fp.isZero (_ +zero 15 113))",
        "(fp.isZero (_ -zero 15 113))",
        "(fp.eq (_ +zero 15 113) (_ -zero 15 113))", // +0 == -0
        "(not (fp.eq (_ NaN 15 113) (_ NaN 15 113)))", // NaN != NaN
        "(fp.lt (_ -oo 15 113) (_ +oo 15 113))",
        "(fp.leq (_ +zero 15 113) (_ +zero 15 113))",
        "(fp.isNegative (_ -oo 15 113))",
        "(fp.isPositive (_ +oo 15 113))",
        "(fp.eq (fp.abs (_ -oo 15 113)) (_ +oo 15 113))", // abs(-inf) = +inf
        "(fp.eq (fp.neg (_ +oo 15 113)) (_ -oo 15 113))", // neg(+inf) = -inf
        "(fp.eq (fp.min (_ -oo 15 113) (_ +oo 15 113)) (_ -oo 15 113))",
        "(fp.eq (fp.max (_ -oo 15 113) (_ +oo 15 113)) (_ +oo 15 113))",
    ];
    for t in tautologies {
        let text = format!("(set-logic QF_FP)\n(assert {t})\n(check-sat)\n");
        let script = parse_script(&text).unwrap_or_else(|e| panic!("parse {t}: {e:?}"));
        let v = eval(&script.arena, script.assertions[0], &Assignment::default())
            .unwrap_or_else(|e| panic!("eval {t}: {e:?}"));
        assert_eq!(v, Value::Bool(true), "F128 tautology failed: {t}");
    }

    // F128 *arithmetic* now runs through the wide bit-vector path (ADR-0028,
    // validated against rustc_apfloat): `+0 + +0 == +0` builds and evaluates to
    // true rather than erroring.
    let script = parse_script(
        "(set-logic QF_FP)\n\
         (assert (fp.eq (fp.add RNE (_ +zero 15 113) (_ +zero 15 113)) (_ +zero 15 113)))\n\
         (check-sat)\n",
    )
    .expect("F128 arithmetic is supported");
    let v = eval(&script.arena, script.assertions[0], &Assignment::default()).unwrap();
    assert_eq!(v, Value::Bool(true), "F128 (+0 + +0 == +0) should hold");
}

#[test]
fn core_float_equality_quotients_nan_encodings() {
    let script = parse_script(
        "(set-logic QF_FP)\n\
         (assert (= (_ NaN 8 24) (fp #b1 #b11111111 #b00000000000000000000001)))\n\
         (check-sat)\n",
    )
    .expect("distinct NaN encodings parse");
    assert_eq!(
        eval(&script.arena, script.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(true),
        "SMT-LIB has one NaN value per Float sort"
    );
}

#[test]
fn wide_special_float_constants_are_valid_and_invalid_formats_reject() {
    let script = parse_script(
        "(set-logic QF_FP)\n\
         (assert (= (_ +zero 15 114) (_ +zero 15 114)))\n\
         (check-sat)\n",
    )
    .expect("129-bit special constant must not shift-panic");
    assert_eq!(
        eval(&script.arena, script.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(true)
    );
    assert!(
        parse_script("(declare-const x (_ FloatingPoint 1 24))\n(check-sat)\n").is_err(),
        "SMT-LIB requires both FloatingPoint parameters to exceed one"
    );
}

#[test]
fn rounding_mode_function_results_keep_the_five_value_sort() {
    let script = parse_script(
        "(set-logic UFFP)\n\
         (declare-fun choose (Bool) RoundingMode)\n\
         (assert (= (choose true) RNE))\n\
         (check-sat)\n",
    )
    .expect("UF-returned rounding modes parse");
    let application = match script.arena.node(script.assertions[0]) {
        axeyum_ir::TermNode::App { args, .. } => args[0],
        other => panic!("expected equality application, got {other:?}"),
    };
    assert_eq!(script.arena.sort_of(application), Sort::RoundingMode);
}

#[test]
fn string_const_and_literal_parse_into_packed_bitvectors() {
    // First slice of the string front end (ADR-0029): a String constant parses
    // (a packed bit-vector with a canonical well-formedness assertion) and a
    // string literal parses into a constant; `(= s "ab")` is a Bool assertion.
    let script = parse_script("(declare-const s String)\n(assert (= s \"ab\"))\n(check-sat)\n")
        .expect("String const + literal should parse");
    // The declare injects one well-formedness assertion; the assert adds another.
    assert_eq!(script.assertions.len(), 2, "wf constraint + the equality");
}

/// Packs a byte string into the parser's canonical bounded-string bit-vector
/// (length in the low 4 bits, byte `i` at bits `[4 + 8i, +8)`), mirroring
/// `pack_string_literal`. `STRING_MAX_LEN = 12`, `STRING_TOTAL = 4 + 8·12 = 100`.
fn pack_str(bytes: &[u8]) -> u128 {
    assert!(bytes.len() <= 12);
    let mut content: u128 = 0;
    for (i, &b) in bytes.iter().enumerate() {
        content |= u128::from(b) << (8 * i);
    }
    u128::try_from(bytes.len()).unwrap() | (content << 4)
}

/// Evaluates every assertion of a parsed script under one concrete assignment of
/// the (single) string symbol `s` to a packed value, AND-ing the Bool results.
fn eval_string_script(text: &str, s_packed: u128) -> bool {
    let script = parse_script(text).expect("script parses");
    let sym = script.arena.find_symbol("s").expect("s declared");
    let mut asg = Assignment::new();
    asg.set(
        sym,
        Value::Bv {
            width: 100,
            value: s_packed,
        },
    );
    script
        .assertions
        .iter()
        .all(|&a| eval(&script.arena, a, &asg).unwrap() == Value::Bool(true))
}

#[test]
fn string_len_and_contains_decide_via_bv_eval() {
    // (str.len s) == 3 ∧ (str.contains s "a") — oracle-checked by evaluating the
    // packed-BV encoding against concrete witnesses.
    let text = "(declare-fun s () String)\n\
                (assert (= (str.len s) 3))\n\
                (assert (str.contains s \"a\"))\n(check-sat)\n";
    assert!(eval_string_script(text, pack_str(b"bah")), "len 3, has 'a'");
    assert!(!eval_string_script(text, pack_str(b"ab")), "len 2 ⇒ false");
    assert!(
        !eval_string_script(text, pack_str(b"xyz")),
        "no 'a' ⇒ false"
    );
}

#[test]
fn string_equality_with_wrong_length_is_unsat_shaped() {
    // (= s "a") ∧ (= (str.len s) 2): no witness satisfies both (a small UNSAT).
    let text = "(declare-fun s () String)\n\
                (assert (= s \"a\"))\n\
                (assert (= (str.len s) 2))\n(check-sat)\n";
    // "a" forces len 1, so the len-2 assertion can never hold for the equal value.
    assert!(!eval_string_script(text, pack_str(b"a")), "len 1 ≠ 2");
    assert!(!eval_string_script(text, pack_str(b"ab")), "≠ \"a\"");
}

#[test]
fn string_at_and_const_concat_eval() {
    // (= (str.at s 0) "h") ∧ (= s (str.++ "h" "i")): str.at picks byte 0, and the
    // constant-folded concat equals "hi".
    let text = "(declare-fun s () String)\n\
                (assert (= (str.at s 0) \"h\"))\n\
                (assert (= s (str.++ \"h\" \"i\")))\n(check-sat)\n";
    assert!(eval_string_script(text, pack_str(b"hi")), "s = \"hi\"");
    assert!(!eval_string_script(text, pack_str(b"ho")), "s ≠ \"hi\"");
}

/// Evaluates every assertion of a parsed script under concrete assignments of the
/// named string symbols (each to its packed bit-vector value), AND-ing the Bool
/// results. The packed width is taken from each symbol's declared sort, so it
/// works for the `STRING_MAX_LEN` declared layout.
fn eval_string_script_vars(text: &str, vars: &[(&str, &[u8])]) -> bool {
    let mut script = parse_script(text).expect("script parses");
    let mut asg = Assignment::new();
    for &(name, bytes) in vars {
        let sym = script.arena.find_symbol(name).expect("symbol declared");
        let v = script.arena.var(sym);
        let Sort::BitVec(width) = script.arena.sort_of(v) else {
            panic!("string symbol should be a bit-vector");
        };
        asg.set(
            sym,
            Value::Bv {
                width,
                value: pack_str(bytes),
            },
        );
    }
    script
        .assertions
        .iter()
        .all(|&a| eval(&script.arena, a, &asg).unwrap() == Value::Bool(true))
}

#[test]
fn variable_concat_length_and_equality_eval() {
    // (= (str.++ a b) "xy") ∧ (= (str.len a) 1): the only witnesses pair a one-byte
    // `a` with the matching `b` so the concat spells "xy". Oracle-checked by
    // concrete evaluation of the packed-BV encoding (no solver dependency).
    let text = "(declare-fun a () String)\n\
                (declare-fun b () String)\n\
                (assert (= (str.++ a b) \"xy\"))\n\
                (assert (= (str.len a) 1))\n(check-sat)\n";
    assert!(
        eval_string_script_vars(text, &[("a", b"x"), ("b", b"y")]),
        "a=\"x\", b=\"y\" ⇒ a++b = \"xy\", len a = 1"
    );
    assert!(
        !eval_string_script_vars(text, &[("a", b"xy"), ("b", b"")]),
        "len a = 2 violates the len-1 assertion"
    );
    assert!(
        !eval_string_script_vars(text, &[("a", b"x"), ("b", b"z")]),
        "a++b = \"xz\" ≠ \"xy\""
    );
}

#[test]
fn variable_concat_length_conflict_is_unsat_shaped() {
    // (= (str.++ a b) "x") ∧ (= (str.len a) 1) ∧ (= (str.len b) 1): the concat would
    // have length 2, but "x" has length 1 — no witness, a small UNSAT.
    let text = "(declare-fun a () String)\n\
                (declare-fun b () String)\n\
                (assert (= (str.++ a b) \"x\"))\n\
                (assert (= (str.len a) 1))\n\
                (assert (= (str.len b) 1))\n(check-sat)\n";
    // Every concrete assignment with len a = len b = 1 makes a++b length 2 ≠ 1.
    for a in [&b"x"[..], b"y", b"z"] {
        for b in [&b"x"[..], b"y", b"a"] {
            assert!(
                !eval_string_script_vars(text, &[("a", a), ("b", b)]),
                "len(a)=len(b)=1 ⇒ |a++b| = 2 ≠ 1"
            );
        }
    }
}

#[test]
fn variable_concat_at_and_contains_decide() {
    // str.at and str.contains over a variable concat result decide via the wider
    // packed sort. (= (str.at (str.++ a b) 0) "h") picks the first byte of a++b.
    let text = "(declare-fun a () String)\n\
                (declare-fun b () String)\n\
                (assert (= (str.at (str.++ a b) 0) \"h\"))\n\
                (assert (str.contains (str.++ a b) \"i\"))\n(check-sat)\n";
    assert!(
        eval_string_script_vars(text, &[("a", b"hi"), ("b", b"")]),
        "a++b = \"hi\": byte0 = 'h', contains \"i\""
    );
    assert!(
        eval_string_script_vars(text, &[("a", b"h"), ("b", b"i")]),
        "a++b = \"hi\" across the boundary"
    );
    assert!(
        !eval_string_script_vars(text, &[("a", b"ab"), ("b", b"i")]),
        "a++b = \"abi\": byte0 = 'a' ≠ 'h'"
    );
}

#[test]
fn two_full_width_declared_strings_can_form_a_24_byte_concat() {
    let script = parse_script(
        "(declare-fun a () String)\n\
         (declare-fun b () String)\n\
         (assert (= (str.len (str.++ a b)) 24))\n\
         (check-sat)\n",
    )
    .expect("the 12+12-byte concat stays in the packed front door");
    assert!(
        script.word_only_fallback.is_none(),
        "a 24-byte result is within the packed concat cap"
    );
}

#[test]
fn variable_concat_over_bound_routes_to_word_first_fallback() {
    // Two declared strings are max_len 12 each, so a++b is max_len 24 (fits the cap).
    // Enough concatenated symbols push the summed max_len over `STRING_BOUND_CAP`
    // (512 bytes; 43 × 12 = 516), so the *bounded* ADR-0029 encoder declines it.
    // But this is a pure word equation, so the word-first parse fallback (T-B.4d)
    // catches the bounded decline and returns a word-only `Script`: the bounded
    // caps are an encoding artifact, not a theory limit. `word_only_fallback`
    // carries the original bounded error (for honest reproduction on a word-route
    // decline) and `word_problem` is populated; no packed-BV flat assertions are
    // built.
    use std::fmt::Write as _;
    let decls: String = (0..43).fold(String::new(), |mut acc, i| {
        let _ = writeln!(acc, "(declare-fun v{i} () String)");
        acc
    });
    let concat: String = (0..43).fold(String::new(), |mut acc, i| {
        let _ = write!(acc, " v{i}");
        acc
    });
    let script = parse_script(&format!(
        "{decls}(assert (= (str.++{concat}) \"z\"))\n(check-sat)\n"
    ))
    .expect("pure word equation reaches the word-first fallback, not a hard error");
    let fallback = script
        .word_only_fallback
        .as_deref()
        .expect("the bounded parse declined, so this is a word-first fallback script");
    assert!(
        fallback.contains("exceeds the cap"),
        "the fallback preserves the original bounded error for honest decline: {fallback}"
    );
    let wp = script
        .word_problem
        .expect("the word-equation side channel is populated");
    assert_eq!(wp.equalities.len(), 1, "one equation a++b++c = \"z\"");
    assert!(
        script.assertions.is_empty(),
        "no packed-BV flat assertions are built on the fallback path"
    );
}

#[test]
fn string_prefix_and_suffix_eval() {
    let text = "(declare-fun s () String)\n\
                (assert (str.prefixof \"ab\" s))\n\
                (assert (str.suffixof \"yz\" s))\n(check-sat)\n";
    assert!(eval_string_script(text, pack_str(b"abxyz")), "ab…yz");
    assert!(
        !eval_string_script(text, pack_str(b"abxxx")),
        "no yz suffix"
    );
    assert!(
        !eval_string_script(text, pack_str(b"xxxyz")),
        "no ab prefix"
    );
}

/// Evaluates every assertion of a parsed script under concrete assignments of
/// the named **string** symbols (each to its packed bit-vector) and the named
/// **Int** symbols (each to an integer), AND-ing the Bool results. Lets the
/// Int-indexed string ops (`str.at`/`str.substr` with a non-constant index) be
/// oracle-checked by concrete evaluation of the packed-BV encoding.
fn eval_string_int_script(
    text: &str,
    str_vars: &[(&str, &[u8])],
    int_vars: &[(&str, i128)],
) -> bool {
    let mut script = parse_script(text).expect("script parses");
    let mut asg = Assignment::new();
    for &(name, bytes) in str_vars {
        let sym = script
            .arena
            .find_symbol(name)
            .expect("string symbol declared");
        let v = script.arena.var(sym);
        let Sort::BitVec(width) = script.arena.sort_of(v) else {
            panic!("string symbol should be a bit-vector");
        };
        asg.set(
            sym,
            Value::Bv {
                width,
                value: pack_str(bytes),
            },
        );
    }
    for &(name, value) in int_vars {
        let sym = script.arena.find_symbol(name).expect("int symbol declared");
        asg.set(sym, Value::Int(value));
    }
    script
        .assertions
        .iter()
        .all(|&a| eval(&script.arena, a, &asg).unwrap() == Value::Bool(true))
}

/// Evaluates the single assertion of a fully-**constant** script (no free
/// symbols) and returns whether it is `true`. Used to oracle-check the string
/// ops over constant arguments (they fold to a concrete Bool).
fn eval_const_script(text: &str) -> bool {
    let script = parse_script(text).expect("script parses");
    let asg = Assignment::new();
    script
        .assertions
        .iter()
        .all(|&a| eval(&script.arena, a, &asg).unwrap() == Value::Bool(true))
}

#[test]
fn string_substr_constant_eval() {
    // (= (str.substr "hello" 1 3) "ell"): the middle 3 bytes. Out-of-range cases
    // (negative offset, offset ≥ len, non-positive length) all yield "".
    assert!(
        eval_const_script("(assert (= (str.substr \"hello\" 1 3) \"ell\"))\n"),
        "\"ell\" extracted"
    );
    assert!(
        eval_const_script("(assert (= (str.substr \"hello\" 9 3) \"\"))\n"),
        "offset ≥ len ⇒ \"\""
    );
    assert!(
        eval_const_script("(assert (= (str.substr \"hello\" (- 1) 3) \"\"))\n"),
        "negative off ⇒ \"\""
    );
    assert!(
        eval_const_script("(assert (= (str.substr \"hello\" 1 0) \"\"))\n"),
        "n = 0 ⇒ \"\""
    );
    // Clamped length: off+n past the end stops at |s|.
    assert!(
        eval_const_script("(assert (= (str.substr \"hello\" 3 9) \"lo\"))\n"),
        "clamped to |s|"
    );
}

#[test]
fn string_substr_variable_index_eval() {
    // (= (str.substr x i 3) "ell") with x = "hello": only i = 1 makes it true.
    let text = "(declare-fun x () String)\n\
                (declare-fun i () Int)\n\
                (assert (= (str.substr x i 3) \"ell\"))\n(check-sat)\n";
    assert!(
        eval_string_int_script(text, &[("x", b"hello")], &[("i", 1)]),
        "x=\"hello\", i=1 ⇒ substr = \"ell\""
    );
    assert!(
        !eval_string_int_script(text, &[("x", b"hello")], &[("i", 0)]),
        "i=0 ⇒ \"hel\" ≠ \"ell\""
    );
    assert!(
        !eval_string_int_script(text, &[("x", b"hello")], &[("i", 9)]),
        "i out of range ⇒ \"\" ≠ \"ell\""
    );
}

#[test]
fn string_replace_constant_eval() {
    // First leftmost occurrence only; not-found unchanged; empty `a` prepends `b`;
    // shrink and grow cases. All folded over fully-constant arguments.
    assert!(
        eval_const_script("(assert (= (str.replace \"abcabc\" \"bc\" \"X\") \"aXabc\"))\n"),
        "first occurrence only"
    );
    assert!(
        eval_const_script("(assert (= (str.replace \"abc\" \"z\" \"Y\") \"abc\"))\n"),
        "not found ⇒ unchanged"
    );
    assert!(
        eval_const_script("(assert (= (str.replace \"abc\" \"\" \"Z\") \"Zabc\"))\n"),
        "empty `a` ⇒ prepend `b`"
    );
    // Length shrink: replace a 2-byte match with a 1-byte string.
    assert!(
        eval_const_script("(assert (= (str.replace \"xxYYxx\" \"YY\" \"Q\") \"xxQxx\"))\n"),
        "shrink (|b| < |a|)"
    );
    // Length grow: replace a 1-byte match with a 3-byte string.
    assert!(
        eval_const_script("(assert (= (str.replace \"a-b\" \"-\" \"XYZ\") \"aXYZb\"))\n"),
        "grow (|b| > |a|)"
    );
    // Negative oracle: the wrong (all-occurrences) result must NOT hold.
    assert!(
        !eval_const_script("(assert (= (str.replace \"abcabc\" \"bc\" \"X\") \"aXaX\"))\n"),
        "replace is first-only, not all"
    );
}

#[test]
fn string_replace_symbolic_b_eval() {
    // (str.replace "aXb" "X" y) = "aZZb" — literal `a`, symbolic `b`. The replace
    // grows when y has length 2, so only y = "ZZ" satisfies it.
    let text = "(declare-fun y () String)\n\
                (assert (= (str.replace \"aXb\" \"X\" y) \"aZZb\"))\n(check-sat)\n";
    assert!(
        eval_string_script_vars(text, &[("y", b"ZZ")]),
        "y=ZZ ⇒ aXb[X→ZZ] = aZZb"
    );
    assert!(
        !eval_string_script_vars(text, &[("y", b"Z")]),
        "y=Z ⇒ aZb ≠ aZZb"
    );
    assert!(
        !eval_string_script_vars(text, &[("y", b"QQ")]),
        "y=QQ ⇒ aQQb ≠ aZZb"
    );
}

#[test]
fn string_replace_symbolic_s_eval() {
    // (str.replace s "A" "B") with symbolic `s`: literal `a`/`b`, length-preserving.
    let text = "(declare-fun s () String)\n\
                (assert (= (str.replace s \"A\" \"B\") \"xByz\"))\n(check-sat)\n";
    // s = "xAyz" is the witness: replacing the first A with B yields "xByz".
    assert!(
        eval_string_script_vars(text, &[("s", b"xAyz")]),
        "first A → B"
    );
    // s = "xqyz" (no A): unchanged "xqyz" ≠ "xByz".
    assert!(
        !eval_string_script_vars(text, &[("s", b"xqyz")]),
        "no A ⇒ unchanged ≠ target"
    );
    // s with a SECOND A: only the first is replaced, so "xAyA" → "xByA" ≠ "xByz".
    assert!(
        !eval_string_script_vars(text, &[("s", b"xAyA")]),
        "only first A replaced"
    );
}

#[test]
fn string_replace_over_cap_declines() {
    // A replace whose result max length (m_s + m_b) exceeds STRING_BOUND_CAP is
    // never truncated to a wrong string — the bounded ADR-0029 encoder refuses
    // it outright.
    //
    // That refusal used to surface as a hard `SmtError::Unsupported` from
    // `parse_script`. Since the bounded source-witness SAT route landed, it no
    // longer does: the word-first fallback returns a `Script` that carries the
    // original bounded error in `word_only_fallback`, and the SAT-only source
    // side channel may be populated alongside it. That widening is deliberate
    // and is gated at the solver, not here — if every source route declines,
    // `decide_word_only` reproduces the bounded error, so no previously
    // unsupported script silently becomes a bare `unknown` or `sat`.
    //
    // The soundness property is unchanged, and it is what this test pins: **no
    // packed-BV flat assertions are built from the over-cap term**, so nothing
    // can ever be decided from a truncated encoding. Checked end-to-end while
    // updating this test: the script answers `unknown`, while cvc5 1.3.4 and z3
    // both answer `sat` — an honest decline, not a wrong verdict.
    // 42 concatenated symbols make the replacement's max_len 504, so the replace
    // result bound is 12 + 504 = 516 > `STRING_BOUND_CAP` (512).
    use std::fmt::Write as _;
    let decls: String = (0..42).fold(String::new(), |mut acc, i| {
        let _ = writeln!(acc, "(declare-fun b{i} () String)");
        acc
    });
    let concat: String = (0..42).fold(String::new(), |mut acc, i| {
        let _ = write!(acc, " b{i}");
        acc
    });
    let script = parse_script(&format!(
        "(declare-fun s () String)\n\
         {decls}(assert (= (str.replace s \"a\" (str.++{concat})) s))\n(check-sat)\n"
    ))
    .expect("an over-cap replace reaches the word-first fallback, not a hard error");
    let fallback = script
        .word_only_fallback
        .as_deref()
        .expect("the bounded parse declined, so this is a word-first fallback script");
    assert!(
        fallback.contains("exceeds the cap"),
        "the fallback preserves the original bounded over-cap error: {fallback}"
    );
    assert!(
        script.assertions.is_empty(),
        "an over-cap replace must build no packed-BV assertions: {:?}",
        script.assertions
    );
}

#[test]
fn string_indexof_constant_eval() {
    // First occurrence at-or-after the offset; -1 when none; empty `t` corners.
    assert!(
        eval_const_script("(assert (= (str.indexof \"abcabc\" \"bc\" 0) 1))\n"),
        "first bc at 1"
    );
    assert!(
        eval_const_script("(assert (= (str.indexof \"abcabc\" \"bc\" 2) 4))\n"),
        "next bc at-or-after 2 is 4"
    );
    assert!(
        eval_const_script("(assert (= (str.indexof \"abc\" \"z\" 0) (- 1)))\n"),
        "not found ⇒ -1"
    );
    // 2-arg form is offset 0.
    assert!(
        eval_const_script("(assert (= (str.indexof \"abcabc\" \"bc\") 1))\n"),
        "2-arg defaults to offset 0"
    );
    // Empty pattern: returns the offset when 0 ≤ i ≤ len(s).
    assert!(
        eval_const_script("(assert (= (str.indexof \"abc\" \"\" 1) 1))\n"),
        "empty t ⇒ offset i"
    );
    assert!(
        eval_const_script("(assert (= (str.indexof \"abc\" \"\" 3) 3))\n"),
        "empty t at i = len(s) ⇒ len(s)"
    );
    assert!(
        eval_const_script("(assert (= (str.indexof \"abc\" \"\" 4) (- 1)))\n"),
        "empty t with i > len(s) ⇒ -1"
    );
    // i > len(s) with a non-empty pattern ⇒ -1.
    assert!(
        eval_const_script("(assert (= (str.indexof \"abc\" \"a\" 5) (- 1)))\n"),
        "i > len ⇒ -1"
    );
    // i < 0 ⇒ -1 (even though `a` occurs).
    assert!(
        eval_const_script("(assert (= (str.indexof \"abc\" \"a\" (- 1)) (- 1)))\n"),
        "i < 0 ⇒ -1"
    );
}

#[test]
fn string_indexof_symbolic_eval() {
    // (str.indexof s "b" 0) = 2 over a symbolic `s`: only a witness whose first `b`
    // is at position 2 satisfies it.
    let text = "(declare-fun s () String)\n\
                (assert (= (str.indexof s \"b\" 0) 2))\n(check-sat)\n";
    assert!(
        eval_string_script_vars(text, &[("s", b"aab")]),
        "first b at 2"
    );
    assert!(
        !eval_string_script_vars(text, &[("s", b"abc")]),
        "first b at 1 ≠ 2"
    );
    assert!(
        !eval_string_script_vars(text, &[("s", b"aaa")]),
        "no b ⇒ -1 ≠ 2"
    );
}

#[test]
fn string_replace_all_constant_eval() {
    // Replace ALL non-overlapping occurrences; empty `a` is the identity.
    assert!(
        eval_const_script("(assert (= (str.replace_all \"aaa\" \"a\" \"bb\") \"bbbbbb\"))\n"),
        "all a → bb"
    );
    assert!(
        eval_const_script("(assert (= (str.replace_all \"abc\" \"x\" \"y\") \"abc\"))\n"),
        "not found ⇒ unchanged"
    );
    // Empty pattern is the identity (NOT the single-replace prepend behaviour).
    assert!(
        eval_const_script("(assert (= (str.replace_all \"abc\" \"\" \"Z\") \"abc\"))\n"),
        "empty a ⇒ identity"
    );
    // Non-overlapping, scan resumes AFTER the inserted b (no rescan inside b):
    // "aa" with a → "aa" gives "aaaa", not a divergent rewrite.
    assert!(
        eval_const_script("(assert (= (str.replace_all \"aa\" \"a\" \"aa\") \"aaaa\"))\n"),
        "no rescan inside inserted b"
    );
    // Multi-byte pattern, non-overlapping left-to-right.
    assert!(
        eval_const_script("(assert (= (str.replace_all \"ababab\" \"ab\" \"X\") \"XXX\"))\n"),
        "each ab → X"
    );
    // Negative oracle: a wrong (first-only) result must NOT hold.
    assert!(
        !eval_const_script("(assert (= (str.replace_all \"aaa\" \"a\" \"bb\") \"bbaa\"))\n"),
        "replace_all is all, not first-only"
    );
}

#[test]
fn string_replace_all_symbolic_growth_declines() {
    let err = parse_script(
        r#"(declare-const s String)
           (assert (= (str.replace_all s "a" "bb") "b"))
           (check-sat)"#,
    )
    .expect_err("growing symbolic replace_all declines");
    assert!(matches!(err, SmtError::Unsupported(_)), "got {err:?}");
}

#[test]
fn symbolic_interval_replacement_respects_subject_length_and_match_policy() {
    let first = r#"
        (declare-const s String)
        (assert (= (str.replace_re s (re.+ (str.to_re "a")) "") "xba"))
        (check-sat)"#;
    assert!(eval_string_script(first, pack_str(b"xaba")));
    assert!(!eval_string_script(first, pack_str(b"xabba")));

    let all = r#"
        (declare-const s String)
        (assert (= (str.replace_re_all s (re.+ (str.to_re "a")) "x") "xxb"))
        (check-sat)"#;
    assert!(eval_string_script(all, pack_str(b"aab")));
    assert!(!eval_string_script(all, pack_str(b"aa")));

    let plain = r#"
        (declare-const s String)(declare-const t String)
        (assert (= (str.replace_all s t "") "b"))
        (check-sat)"#;
    assert!(eval_string_script_vars(
        plain,
        &[("s", b"aaaba"), ("t", b"a")]
    ));
    assert!(eval_string_script_vars(plain, &[("s", b"b"), ("t", b"")]));
    assert!(!eval_string_script_vars(plain, &[("s", b""), ("t", b"a")]));
}

#[test]
fn string_at_variable_index_eval() {
    // (= (str.at "ab" i) "b") → true only at i = 1. Models the regression shape
    // `(= (str.at x i) "b")` with a non-constant Int index.
    let text = "(declare-fun i () Int)\n\
                (assert (= (str.at \"ab\" i) \"b\"))\n(check-sat)\n";
    assert!(eval_string_int_script(text, &[], &[("i", 1)]), "ab[1] = b");
    assert!(!eval_string_int_script(text, &[], &[("i", 0)]), "ab[0] = a");
    assert!(
        !eval_string_int_script(text, &[], &[("i", 5)]),
        "out of range ⇒ \"\" ≠ \"b\""
    );
    assert!(
        !eval_string_int_script(text, &[], &[("i", -1)]),
        "negative ⇒ \"\" ≠ \"b\""
    );
}

#[test]
fn string_to_code_eval() {
    // (= (str.to_code "A") 65); a 2-char string ⇒ -1; "" ⇒ -1.
    assert!(
        eval_const_script("(assert (= (str.to_code \"A\") 65))\n"),
        "code of 'A' is 65"
    );
    assert!(
        eval_const_script("(assert (= (str.to_code \"AB\") (- 1)))\n"),
        "len 2 ⇒ -1"
    );
    assert!(
        eval_const_script("(assert (= (str.to_code \"\") (- 1)))\n"),
        "empty ⇒ -1"
    );
}

#[test]
fn string_from_code_roundtrip_eval() {
    // (= (str.from_code 65) "A") and the round-trip (= (str.to_code (str.from_code 66)) 66).
    assert!(
        eval_const_script("(assert (= (str.from_code 65) \"A\"))\n"),
        "from_code 65 = \"A\""
    );
    assert!(
        eval_const_script("(assert (= (str.to_code (str.from_code 66)) 66))\n"),
        "to_code ∘ from_code round-trips on ASCII"
    );
    // Out-of-range code → "" (conservative for non-ASCII).
    assert!(
        eval_const_script("(assert (= (str.from_code (- 1)) \"\"))\n"),
        "negative code ⇒ \"\""
    );
}

#[test]
fn string_lex_order_eval() {
    // str.< / str.<= over constants: "AC" < "AF", "ab" < "abc" (prefix), and the
    // reflexive/antisymmetric corners.
    assert!(
        eval_const_script("(assert (str.< \"AC\" \"AF\"))\n"),
        "AC < AF (byte order)"
    );
    assert!(
        eval_const_script("(assert (str.< \"ab\" \"abc\"))\n"),
        "proper prefix is less"
    );
    assert!(
        eval_const_script("(assert (not (str.< \"AF\" \"AC\")))\n"),
        "AF not < AC"
    );
    assert!(
        eval_const_script("(assert (not (str.< \"ab\" \"ab\")))\n"),
        "strict: ab not < ab"
    );
    assert!(
        eval_const_script("(assert (str.<= \"ab\" \"ab\"))\n"),
        "reflexive: ab <= ab"
    );
    assert!(
        eval_const_script("(assert (str.<= \"AC\" \"AF\"))\n"),
        "AC <= AF"
    );
}

#[test]
fn string_lex_order_variable_eval() {
    // (str.< "AC" y) ∧ (str.< y "AF") — the regression shape; y = "AD" witnesses.
    let text = "(declare-fun y () String)\n\
                (assert (str.< \"AC\" y))\n\
                (assert (str.< y \"AF\"))\n(check-sat)\n";
    assert!(
        eval_string_int_script(text, &[("y", b"AD")], &[]),
        "AC<AD<AF"
    );
    assert!(
        !eval_string_int_script(text, &[("y", b"AG")], &[]),
        "AG not < AF"
    );
    assert!(
        !eval_string_int_script(text, &[("y", b"AC")], &[]),
        "AC not < AC (strict)"
    );
}

#[test]
fn string_to_int_constant_corners_eval() {
    // SMT-LIB UnicodeStrings total-function corners, oracle-checked by evaluating
    // the packed-BV encoding of constant operands:
    //   - leading zeros are valid: "042" → 42, "007" → 7, "0001" → 1.
    //   - any non-digit char → -1; the empty string → -1.
    assert!(
        eval_const_script("(assert (= (str.to_int \"042\") 42))\n"),
        "042"
    );
    assert!(
        eval_const_script("(assert (= (str.to_int \"007\") 7))\n"),
        "007"
    );
    assert!(
        eval_const_script("(assert (= (str.to_int \"0001\") 1))\n"),
        "leading zeros valid"
    );
    assert!(
        eval_const_script("(assert (= (str.to_int \"1a\") (- 1)))\n"),
        "non-digit ⇒ -1"
    );
    assert!(
        eval_const_script("(assert (= (str.to_int \"\") (- 1)))\n"),
        "empty ⇒ -1"
    );
    assert!(
        eval_const_script("(assert (= (str.to_int \" 1\") (- 1)))\n"),
        "leading space (non-digit) ⇒ -1"
    );
    // A wrong-equality stays unsat-shaped (never spuriously true).
    assert!(
        !eval_const_script("(assert (= (str.to_int \"042\") 41))\n"),
        "042 ≠ 41"
    );
}

#[test]
fn string_to_int_symbolic_eval() {
    // (str.to_int s) over a declared string symbol, oracle-checked under concrete
    // packings: a digit string decodes; a non-digit string is -1.
    let text = "(declare-fun s () String)\n\
                (assert (= (str.to_int s) 25))\n(check-sat)\n";
    assert!(eval_string_script(text, pack_str(b"25")), "\"25\" → 25");
    assert!(
        !eval_string_script(text, pack_str(b"99")),
        "\"99\" → 99 ≠ 25"
    );
    let neg = "(declare-fun s () String)\n\
               (assert (= (str.to_int s) (- 1)))\n(check-sat)\n";
    assert!(eval_string_script(neg, pack_str(b"a")), "non-digit → -1");
    assert!(eval_string_script(neg, pack_str(b"")), "empty → -1");
    assert!(!eval_string_script(neg, pack_str(b"7")), "\"7\" → 7 ≠ -1");
}

#[test]
fn string_to_int_over_length_literal_requires_an_exact_source_refutation() {
    // A literal over `STRING_LITERAL_MAX_LEN` (256 bytes) cannot enter the packed
    // representation, but its exact source value still proves this equality false
    // without any bound assumption: a non-digit string has `str.to_int` exactly
    // `-1`, never `5`.
    let long = "a".repeat(300);
    let script = parse_script(&format!(
        "(assert (= (str.to_int \"{long}\") 5))\n(check-sat)\n"
    ))
    .expect("source-level contradiction bypasses packing");
    assert!(script.word_only_fallback.is_some());
    assert!(script.source_string_semantic_unsat);

    // No contradiction means no bypass: the identical over-bound literal still
    // declines instead of being truncated or otherwise forced into the encoding
    // (`to_int` of a non-digit string IS `-1`, so this is satisfiable).
    let err = parse_script(&format!(
        "(assert (= (str.to_int \"{long}\") (- 1)))\n(check-sat)\n"
    ))
    .expect_err("over-length source model remains outside the packed fragment");
    assert!(matches!(err, SmtError::Unsupported(_)), "got {err:?}");

    // The historic 24-digit shape (over the original 13-byte cap, within the
    // current 256-byte one) now parses through the packed front door instead.
    let script =
        parse_script("(assert (= (str.to_int \"783914785582390527685649\") 5))\n(check-sat)\n")
            .expect("a 24-byte literal is within the packed cap now");
    assert!(script.word_only_fallback.is_none());
}

/// An `Int` numeral beyond `i128` is **admitted**, as a wide constant.
///
/// This test's contract changed with ADR-1702 slice 2 and the history is the
/// point of keeping it here. SMT-LIB `Int` is unbounded; the modeled range was
/// `i128` because `Value::Int` was, so such a literal was first a `Syntax`
/// error (which claimed a valid benchmark was malformed, made it surface as an
/// operational `parse-error`, and tripped the measurement harness's integrity
/// alarm), then an `Unsupported` decline (honest, but the file still never
/// reached the solver). It is now a term: `TermArena::int_const_big` builds a
/// `WideIntConst`, and whether the query can be DECIDED is a per-route question
/// answered downstream with a first-class `unknown`.
///
/// The value below is `2^256 - 1`, max `uint256`. It is not synthetic — it comes
/// from `UFLIA/20230314-Jaroslav-Bendik-Certora`, which verifies Ethereum
/// contracts, so this governs whether the crypto and smart-contract corner of
/// the library is even attempted.
#[test]
fn oversized_int_literal_is_admitted_as_a_wide_constant() {
    const MAX_UINT256: &str =
        "115792089237316195423570985008687907853269984665640564039457584007913129639935";
    let script = parse_script(&format!(
        "(declare-fun n () Int)\n(assert (= n {MAX_UINT256}))\n(check-sat)\n"
    ))
    .expect("a well-formed numeral must be admitted, not refused at the front door");
    let arena = &script.arena;
    let TermNode::App { args, .. } = arena.node(script.assertions[0]) else {
        panic!("expected an equality");
    };
    match arena.node(args[1]) {
        TermNode::WideIntConst(value) => assert_eq!(value.to_string(), MAX_UINT256),
        other => panic!("expected a wide integer constant, got {other:?}"),
    }

    // The boundary itself is unchanged and still a NARROW node, so no benchmark
    // that parsed before changes representation.
    let ok = parse_script(&format!(
        "(declare-fun n () Int)\n(assert (= n {}))\n(check-sat)\n",
        i128::MAX
    ))
    .expect("i128::MAX must still parse");
    let TermNode::App { args, .. } = ok.arena.node(ok.assertions[0]) else {
        panic!("expected an equality");
    };
    assert!(matches!(
        ok.arena.node(args[1]),
        TermNode::IntConst(i128::MAX)
    ));
}

#[test]
fn string_from_int_constant_corners_eval() {
    // str.from_int: i ≥ 0 → canonical decimal (no leading zeros, 0 → "0"); i < 0 → "".
    assert!(
        eval_const_script("(assert (= (str.from_int 42) \"42\"))\n"),
        "42"
    );
    assert!(
        eval_const_script("(assert (= (str.from_int 0) \"0\"))\n"),
        "0"
    );
    assert!(
        eval_const_script("(assert (= (str.from_int 7) \"7\"))\n"),
        "single digit"
    );
    assert!(
        eval_const_script("(assert (= (str.from_int (- 5)) \"\"))\n"),
        "negative ⇒ \"\""
    );
    // No spurious leading zero / wrong string.
    assert!(
        !eval_const_script("(assert (= (str.from_int 42) \"042\"))\n"),
        "42 ≠ \"042\""
    );
}

#[test]
fn string_from_int_over_bound_constant_declines() {
    // A non-negative constant whose decimal needs more than FROM_INT_MAX_DIGITS
    // bytes cannot be represented in the bounded string sort. The parser retains
    // that clean decline on a word-only fallback script, so consumers can return
    // Unknown rather than use a truncated or otherwise wrong string value.
    let script = parse_script(
        "(declare-fun x () String)\n\
         (assert (= x (str.from_int 4785582390527685649)))\n(check-sat)\n",
    )
    .expect("19-digit from_int constant reaches the honest word-only fallback");
    let fallback = script
        .word_only_fallback
        .as_deref()
        .expect("bounded from_int decline is retained");
    assert!(fallback.contains("str.from_int"), "got {fallback:?}");
    assert!(fallback.contains("19 decimal digits"), "got {fallback:?}");
}

#[test]
fn string_from_int_symbolic_eval() {
    // Symbolic `str.from_int i` over an Int symbol, oracle-checked: the packed
    // result equals the decimal string of i (faithful for every in-range i).
    let text = "(declare-fun i () Int)\n\
                (declare-fun x () String)\n\
                (assert (= x (str.from_int i)))\n(check-sat)\n";
    assert!(
        eval_string_int_script(text, &[("x", b"42")], &[("i", 42)]),
        "from_int 42 = \"42\""
    );
    assert!(
        eval_string_int_script(text, &[("x", b"7")], &[("i", 7)]),
        "from_int 7 = \"7\""
    );
    assert!(
        eval_string_int_script(text, &[("x", b"0")], &[("i", 0)]),
        "from_int 0 = \"0\""
    );
    // i < 0 ⇒ "" (negative formats to the empty string).
    assert!(
        eval_string_int_script(text, &[("x", b"")], &[("i", -5)]),
        "from_int (-5) = \"\""
    );
    // A wrong string never spuriously holds.
    assert!(
        !eval_string_int_script(text, &[("x", b"43")], &[("i", 42)]),
        "from_int 42 ≠ \"43\""
    );
}

#[test]
fn string_from_int_round_trip_eval() {
    // to_int ∘ from_int over a constant in range round-trips: a small UNSAT shape
    // catches an encoding that disagrees with itself.
    assert!(
        eval_const_script("(assert (= (str.to_int (str.from_int 123)) 123))\n"),
        "to_int(from_int 123) = 123"
    );
    assert!(
        eval_const_script("(assert (= (str.to_int (str.from_int 0)) 0))\n"),
        "to_int(from_int 0) = 0"
    );
    // from_int of a negative is "", whose to_int is -1 (not the original).
    assert!(
        eval_const_script("(assert (= (str.to_int (str.from_int (- 4))) (- 1)))\n"),
        "to_int(from_int -4) = to_int(\"\") = -1"
    );
}

#[test]
fn declare_fun_string_constant_is_wired_like_declare_const() {
    // QF_S benchmarks overwhelmingly use `(declare-fun s () String)`, not
    // `declare-const`. The 0-ary `declare-fun ... String` form now opens the same
    // bounded packed-BV representation + canonical well-formedness assertion
    // (ADR-0029) as `declare-const ... String`.
    let script = parse_script("(declare-fun s () String)\n(assert (= s \"ab\"))\n(check-sat)\n")
        .expect("declare-fun () String should parse like declare-const");
    assert_eq!(
        script.assertions.len(),
        2,
        "wf constraint (from the declare) + the equality"
    );
    // The symbol is the packed bounded-string bit-vector.
    let mut arena = script.arena;
    let sym = arena.find_symbol("s").expect("s declared");
    let v = arena.var(sym);
    assert_eq!(arena.sort_of(v), Sort::BitVec(4 + 8 * 12));
}

#[test]
fn seq_sort_over_unsupported_element_is_a_clear_unsupported() {
    // A `(Seq E)` whose element sort `E` has no sound fixed-width packing
    // (here `Real`) stays a scoped, actionable Unsupported (Unknown to the
    // consumer) — never a wrong verdict (ADR-0029).
    let err = parse_script("(declare-fun f () (Seq Real))\n(check-sat)\n")
        .expect_err("(Seq Real) has no fixed-width element packing");
    assert!(matches!(err, SmtError::Unsupported(_)), "got {err:?}");
    // The reserved byte width `8` is for `String`, so `(Seq (_ BitVec 8))` declines.
    let err = parse_script("(declare-fun f () (Seq (_ BitVec 8)))\n(check-sat)\n")
        .expect_err("(Seq (_ BitVec 8)) is reserved for String");
    assert!(matches!(err, SmtError::Unsupported(_)), "got {err:?}");
}

// Packed `(Seq Int)` layout constants for the tests: SEQ_INT_WIDTH = 16, and the
// bounded max length is the largest m ≤ 8 with len_width(m) + 16m ≤ 128, i.e.
// m = 7 (len_width(7) = 3): total = 3 + 7*16 = 115.
const SEQ_INT_EW: u32 = 16;
const SEQ_INT_M: u32 = 7;
const SEQ_INT_LW: u32 = 3; // len_width(7)
const SEQ_INT_TOTAL: u32 = SEQ_INT_LW + SEQ_INT_M * SEQ_INT_EW; // 115

#[test]
fn seq_int_const_is_packed_and_wellformed() {
    // A `(Seq Int)` constant resolves to the packed sequence bit-vector (length
    // field over `SEQ_INT_WIDTH`-bit elements) plus its well-formedness assertion.
    let script =
        parse_script("(declare-fun s () (Seq Int))\n(assert (= (seq.len s) 0))\n(check-sat)\n")
            .expect("(Seq Int) constant parses");
    let mut arena = script.arena;
    let sym = arena.find_symbol("s").expect("s declared");
    let v = arena.var(sym);
    assert_eq!(arena.sort_of(v), Sort::BitVec(SEQ_INT_TOTAL));
    assert_eq!(
        script.assertions.len(),
        2,
        "well-formedness (from the declare) + the len assertion"
    );
}

/// Evaluates every assertion of a `(Seq Int)` script against a concrete packed
/// assignment for one sequence symbol `name` of total width `width`.
fn eval_seq_script(text: &str, name: &str, width: u32, packed: u128) -> bool {
    let script = parse_script(text).expect("script parses");
    let sym = script.arena.find_symbol(name).expect("symbol declared");
    let mut asg = Assignment::new();
    asg.set(
        sym,
        Value::Bv {
            width,
            value: packed,
        },
    );
    script
        .assertions
        .iter()
        .all(|&a| eval(&script.arena, a, &asg).unwrap() == Value::Bool(true))
}

/// Packs a `(Seq Int)` value (elements as 16-bit two's-complement) into the
/// canonical layout: length low, elements above, padding zero.
fn pack_seq_int(elems: &[i64]) -> u128 {
    let mut v: u128 = u128::try_from(elems.len()).unwrap();
    for (i, &e) in elems.iter().enumerate() {
        // Low 16 bits, two's-complement (mask the i64 to its low 16 bits).
        #[allow(clippy::cast_sign_loss)]
        let bits = (e & 0xffff) as u128;
        v |= bits << (SEQ_INT_LW + SEQ_INT_EW * u32::try_from(i).unwrap());
    }
    v
}

#[test]
fn seq_len_eval_via_packed_bv() {
    // (seq.len s) == 2 — a length predicate, oracle-checked over concrete witnesses.
    let text = "(declare-fun s () (Seq Int))\n\
                (assert (= (seq.len s) 2))\n(check-sat)\n";
    assert!(
        eval_seq_script(text, "s", SEQ_INT_TOTAL, pack_seq_int(&[7, 3])),
        "length 2 ⇒ true"
    );
    assert!(
        !eval_seq_script(text, "s", SEQ_INT_TOTAL, pack_seq_int(&[7])),
        "length 1 ⇒ false"
    );
}

#[test]
fn seq_unit_len_arithmetic_is_unsat_shaped() {
    // (= (seq.len (seq.unit x)) 2): a unit sequence always has length 1, so the
    // len-2 assertion can never hold — a small UNSAT (oracle: no witness). The
    // `(Seq Int)` declaration fixes the element width for `seq.unit`.
    let text = "(declare-fun s () (Seq Int))\n(declare-fun x () Int)\n\
                (assert (= (seq.len (seq.unit x)) 2))\n(check-sat)\n";
    let script = parse_script(text).expect("parses");
    // (seq.unit x) is a constant-length-1 sequence: the length field is the literal
    // 1, so (= 1 2) is structurally false for every x. Evaluate with any x.
    let sym = script.arena.find_symbol("x").expect("x");
    let mut asg = Assignment::new();
    asg.set(sym, Value::Int(5.into()));
    // Evaluate only the `(= (seq.len (seq.unit x)) 2)` assertion (the last one; the
    // first is `s`'s well-formedness, which references the unassigned `s`).
    let len_eq = *script.assertions.last().expect("the len assertion");
    assert_eq!(
        eval(&script.arena, len_eq, &asg).unwrap(),
        Value::Bool(false),
        "unit length is 1, never 2"
    );
}

#[test]
fn seq_unit_symbolic_int_adds_scoped_injective_range_guard() {
    // `(Seq Int)` stores each element in 16 bits. A symbolic Int must therefore
    // be restricted to the signed 16-bit window in the bounded query; otherwise
    // `0` and `65536` alias after `int2bv` and can fabricate a SAT model for an
    // UNSAT source formula. The guard is also exported as an encoding bound so
    // the solver cannot use it to certify a source-theory UNSAT.
    let text = "(declare-fun unused () (Seq Int))\n(declare-fun x () Int)\n\
                (assert (= (seq.unit x) (seq.unit x)))\n(check-sat)\n";
    let script = parse_script(text).expect("symbolic Seq Int unit parses with a guard");
    assert_eq!(
        script.len_abstraction_bounds.len(),
        1,
        "the signed element range is one encoding-bound fact"
    );
    assert!(
        script.len_abstraction_coarse,
        "an unconfirmed bounded UNSAT must not bypass the range-bound gate"
    );

    let x = script.arena.find_symbol("x").expect("x declared");
    let guarded = *script.assertions.last().expect("guarded user assertion");
    let mut in_range = Assignment::new();
    in_range.set(x, Value::Int(7.into()));
    assert_eq!(
        eval(&script.arena, guarded, &in_range).unwrap(),
        Value::Bool(true),
        "an in-range element remains admitted"
    );
    let mut aliased = Assignment::new();
    aliased.set(x, Value::Int(65_536.into()));
    assert_eq!(
        eval(&script.arena, guarded, &aliased).unwrap(),
        Value::Bool(false),
        "the modulo-2^16 alias must be excluded from the bounded SAT search"
    );

    // The guard belongs to the assertion that created it, not to the whole
    // script: a pop must remove both together.
    let scoped = parse_script(
        "(declare-fun unused () (Seq Int))\n(declare-fun x () Int)\n\
         (push 1)\n(assert (= (seq.unit x) (seq.unit x)))\n(check-sat)\n\
         (pop 1)\n(check-sat)\n",
    )
    .expect("scoped symbolic Seq Int unit parses");
    let guarded = *scoped.assertions.last().expect("guarded scoped assertion");
    let push = scoped
        .commands
        .iter()
        .position(|command| matches!(command, ScriptCommand::Push(1)))
        .expect("push");
    let guarded_assert = scoped
        .commands
        .iter()
        .position(|command| matches!(command, ScriptCommand::Assert(t) if *t == guarded))
        .expect("guarded assert");
    let pop = scoped
        .commands
        .iter()
        .position(|command| matches!(command, ScriptCommand::Pop(1)))
        .expect("pop");
    assert!(
        push < guarded_assert && guarded_assert < pop,
        "the range guard must share the assertion's incremental scope"
    );

    // A script-global `:named` alias must retain the guard if it is asserted
    // after the original scoped assertion has been popped.
    let named = parse_script(
        "(set-option :global-declarations true)(declare-fun unused () (Seq Int))\n(declare-fun x () Int)\n\
         (push 1)\n(assert (! (= (seq.unit x) (seq.unit x)) :named p))\n(pop 1)\n\
         (assert p)\n(check-sat)\n",
    )
    .expect("named symbolic Seq Int assertion parses");
    let p = *named.assertions.last().expect("re-asserted named term");
    let x = named.arena.find_symbol("x").expect("x declared");
    let mut aliased = Assignment::new();
    aliased.set(x, Value::Int(65_536.into()));
    assert_eq!(
        eval(&named.arena, p, &aliased).unwrap(),
        Value::Bool(false),
        "the named alias must not shed the injectivity guard after pop"
    );

    // Hoisting a guard for a quantified element would free its bound variable.
    // Decline that shape until the guard can be inserted inside the quantifier.
    let quantified = parse_script(
        "(declare-fun unused () (Seq Int))\n\
         (assert (forall ((x Int)) (= (seq.unit x) (seq.unit x))))\n(check-sat)\n",
    )
    .expect_err("a symbolic Seq Int guard may not escape its quantifier");
    assert!(matches!(quantified, SmtError::Unsupported(_)));
}

#[test]
fn seq_empty_is_length_zero() {
    // (as seq.empty (Seq Int)) is the length-0 sequence; (not (= s empty)) with a
    // length-0 witness for s is false (s equals empty), with a nonempty witness true.
    let text = "(declare-fun s () (Seq Int))\n\
                (assert (not (= s (as seq.empty (Seq Int)))))\n(check-sat)\n";
    assert!(
        !eval_seq_script(text, "s", SEQ_INT_TOTAL, pack_seq_int(&[])),
        "s = empty ⇒ (not (= s empty)) false"
    );
    assert!(
        eval_seq_script(text, "s", SEQ_INT_TOTAL, pack_seq_int(&[9])),
        "s nonempty ⇒ true"
    );
}

/// Evaluates every assertion of a `(Seq Int)` script under a concrete assignment
/// built from `(symbol-name, Value)` pairs — used for `seq.nth`/`seq.at` tests
/// that must assign both the sequence and a fresh out-of-bounds symbol.
fn eval_seq_script_multi(text: &str, binds: &[(&str, Value)]) -> bool {
    let script = parse_script(text).expect("script parses");
    let mut asg = Assignment::new();
    for (name, val) in binds {
        // The binds mix user symbols (the sequence variable) with the internal
        // `!seq.nth.oob.*` helper, which lives in the disjoint internal namespace.
        let sym = script
            .arena
            .find_symbol(name)
            .or_else(|| script.arena.find_internal_symbol(name))
            .expect("symbol declared");
        asg.set(sym, val.clone());
    }
    script
        .assertions
        .iter()
        .all(|&a| eval(&script.arena, a, &asg).unwrap() == Value::Bool(true))
}

/// The name of the fresh out-of-bounds symbol minted for the (single) `seq.nth`
/// application in a script, found by its `!seq.nth.oob.` prefix.
fn seq_nth_oob_name(text: &str) -> String {
    let script = parse_script(text).expect("parses");
    script
        .arena
        .symbols()
        .map(|(_, name, _)| name)
        .find(|n| n.starts_with("!seq.nth.oob."))
        .expect("a seq.nth application minted an oob symbol")
        .to_owned()
}

#[test]
fn seq_nth_in_bounds_is_the_element() {
    // (seq.nth s 0) == 7 with a witness s = [7, 3]: in-bounds nth returns the
    // 0-th element, so the equality holds. Oracle: concrete eval over a witness.
    let text = "(declare-fun s () (Seq Int))\n\
                (assert (= (seq.len s) 2))\n(assert (= (seq.nth s 0) 7))\n(check-sat)\n";
    // `eval` walks both `ite` branches, so the (unused, in-bounds) oob symbol must
    // be bound to *some* value; the result is independent of it.
    let oob = seq_nth_oob_name(text);
    assert!(
        eval_seq_script_multi(
            text,
            &[
                (
                    "s",
                    Value::Bv {
                        width: SEQ_INT_TOTAL,
                        value: pack_seq_int(&[7, 3])
                    }
                ),
                (
                    &oob,
                    Value::Bv {
                        width: SEQ_INT_EW,
                        value: 0
                    }
                ),
            ],
        ),
        "s=[7,3] ⇒ (seq.nth s 0)=7 holds"
    );
    assert!(
        !eval_seq_script_multi(
            text,
            &[
                (
                    "s",
                    Value::Bv {
                        width: SEQ_INT_TOTAL,
                        value: pack_seq_int(&[5, 3])
                    }
                ),
                (
                    &oob,
                    Value::Bv {
                        width: SEQ_INT_EW,
                        value: 0
                    }
                ),
            ],
        ),
        "s=[5,3] ⇒ (seq.nth s 0)=7 false"
    );
}

#[test]
fn seq_nth_out_of_bounds_is_unconstrained_not_zero() {
    // THE SOUNDNESS TEST. Under a zero-padded model, `(seq.nth s 0)` for an empty
    // `s` would be forced to 0, making `(= (seq.nth s 0) 7)` a WRONG `unsat`.
    // SMT-LIB leaves it unconstrained, so a model exists (oob value = 7): the
    // script is SAT. We exhibit a witness (s = empty, oob symbol = 7) under which
    // every assertion is true — proving the front end did NOT pin the oob value.
    let text = "(declare-fun s () (Seq Int))\n\
                (assert (= (seq.len s) 0))\n(assert (= (seq.nth s 0) 7))\n(check-sat)\n";
    let oob = seq_nth_oob_name(text);
    // The oob symbol is a BitVec(16); 7 packs as the literal 7.
    let witness_true = eval_seq_script_multi(
        text,
        &[
            (
                "s",
                Value::Bv {
                    width: SEQ_INT_TOTAL,
                    value: pack_seq_int(&[]),
                },
            ),
            (
                &oob,
                Value::Bv {
                    width: SEQ_INT_EW,
                    value: 7,
                },
            ),
        ],
    );
    assert!(
        witness_true,
        "an out-of-bounds witness with oob=7 satisfies the script — not a wrong unsat"
    );
}

#[test]
fn seq_nth_congruence_constraint_is_emitted() {
    // Two distinct `seq.nth` applications over equal operands must agree even
    // out-of-bounds (`seq.nth` is a function). The front end emits the eager
    // Ackermann implication `(s=t ∧ i=i') ⇒ oob(s,i)=oob(t,i')` as an extra
    // assertion; structurally, the script gains it beyond its own asserts.
    let text = "(declare-fun s () (Seq Int))\n(declare-fun t () (Seq Int))\n\
                (declare-fun i () Int)\n(assert (= s t))\n\
                (assert (not (= (seq.nth s i) (seq.nth t i))))\n(check-sat)\n";
    let script = parse_script(text).expect("parses");
    // Two well-formedness asserts (s, t) + (= s t) + (not (= nth nth)) + the
    // appended congruence = 5 assertions.
    assert_eq!(
        script.assertions.len(),
        5,
        "the congruence implication is appended as a 5th assertion"
    );
}

#[test]
fn seq_at_in_bounds_is_unit_of_element() {
    // (seq.at s 0) is the length-1 sequence [s[0]]; with s=[7,3] that is [7], so
    // (= (seq.at s 0) (seq.unit 7)) holds. Oracle: concrete eval over the witness.
    let text = "(declare-fun s () (Seq Int))\n\
                (assert (= (seq.len s) 2))\n\
                (assert (= (seq.at s 0) (seq.unit 7)))\n(check-sat)\n";
    assert!(
        eval_seq_script(text, "s", SEQ_INT_TOTAL, pack_seq_int(&[7, 3])),
        "s=[7,3] ⇒ (seq.at s 0)=[7]"
    );
    assert!(
        !eval_seq_script(text, "s", SEQ_INT_TOTAL, pack_seq_int(&[8, 3])),
        "s=[8,3] ⇒ (seq.at s 0)=[8] ≠ [7]"
    );
}

#[test]
fn seq_at_out_of_bounds_is_empty() {
    // (seq.at s 5) on a length-2 sequence is out of bounds → the empty sequence;
    // so (= (seq.at s 5) (as seq.empty (Seq Int))) holds. seq.at is total.
    let text = "(declare-fun s () (Seq Int))\n\
                (assert (= (seq.len s) 2))\n\
                (assert (= (seq.at s 5) (as seq.empty (Seq Int))))\n(check-sat)\n";
    assert!(
        eval_seq_script(text, "s", SEQ_INT_TOTAL, pack_seq_int(&[7, 3])),
        "out-of-bounds seq.at is the empty sequence"
    );
    // And in-bounds it is NOT empty (length 1), so the same shape at index 0 fails.
    let text0 = "(declare-fun s () (Seq Int))\n\
                 (assert (= (seq.len s) 2))\n\
                 (assert (= (seq.at s 0) (as seq.empty (Seq Int))))\n(check-sat)\n";
    assert!(
        !eval_seq_script(text0, "s", SEQ_INT_TOTAL, pack_seq_int(&[7, 3])),
        "in-bounds seq.at is length 1, not empty"
    );
}

#[test]
fn seq_relations_match_concrete_sequences() {
    for (operation, expression) in [
        ("suffix", "(seq.suffixof (seq.++ a b) c)"),
        ("equal", "(= (seq.++ a b) c)"),
        ("equal", "(= c (seq.concat a b))"),
        ("distinct", "(distinct c (seq.++ a b))"),
        ("replace-equal", "(= (seq.replace a b c) a)"),
        ("replace-distinct", "(distinct a (seq.replace a b c))"),
    ] {
        let parsed = parse_script(&format!(
            "(declare-const a (Seq Int))
             (declare-const b (Seq Int))
             (declare-const c (Seq Int))
             (assert {expression})
             (check-sat)"
        ))
        .unwrap();
        let symbols = ["a", "b", "c"].map(|name| parsed.arena.find_symbol(name).unwrap());
        let words: [&[i64]; 7] = [&[], &[0], &[-1], &[0, 0], &[0, -1], &[-1, 0], &[-1, -1]];
        for left in words {
            for right in words {
                let suffix = [left, right].concat();
                for haystack in words {
                    let mut assignment = Assignment::new();
                    for (symbol, word) in symbols.into_iter().zip([left, right, haystack]) {
                        assignment.set(
                            symbol,
                            Value::Bv {
                                width: SEQ_INT_TOTAL,
                                value: pack_seq_int(word),
                            },
                        );
                    }
                    let matches = parsed.assertions.iter().all(|&root| {
                        eval(&parsed.arena, root, &assignment).unwrap() == Value::Bool(true)
                    });
                    let expected = match operation {
                        "suffix" => haystack.ends_with(&suffix),
                        "distinct" => haystack != suffix,
                        "equal" => haystack == suffix,
                        "replace-equal" | "replace-distinct" => {
                            let mut replaced = left.to_vec();
                            if let Some(start) =
                                (0..=left.len()).find(|&i| left[i..].starts_with(right))
                            {
                                replaced
                                    .splice(start..start + right.len(), haystack.iter().copied());
                            }
                            (replaced == left) == (operation == "replace-equal")
                        }
                        _ => unreachable!(),
                    };
                    assert_eq!(matches, expected, "{operation}: {expression}");
                }
            }
        }
    }
}

#[test]
fn seq_concat_length_can_exceed_packed_content_capacity() {
    let text = "(declare-const s (Seq Int))
                (assert (= (seq.len (seq.++ s s)) 14))
                (check-sat)";
    assert!(eval_seq_script(
        text,
        "s",
        SEQ_INT_TOTAL,
        pack_seq_int(&[1, 2, 3, 4, 5, 6, 7])
    ));
    assert!(!eval_seq_script(
        text,
        "s",
        SEQ_INT_TOTAL,
        pack_seq_int(&[1, 2, 3, 4, 5, 6])
    ));

    let malformed = "(declare-const s (Seq Int))
                     (declare-const b (Seq Bool))
                     (assert (= (seq.len (seq.++ s b)) 0))
                     (check-sat)";
    assert!(parse_script(malformed).is_err());
}

#[test]
fn seq_at_composes_with_reverse_and_concat_within_the_packed_bound() {
    let text = "(declare-const s (Seq Int))
                 (assert (= (seq.++ (seq.at s 1) (seq.rev (seq.at s 0)))
                            (seq.++ (seq.unit 3) (seq.unit 7))))
                 (check-sat)";
    assert!(eval_seq_script(
        text,
        "s",
        SEQ_INT_TOTAL,
        pack_seq_int(&[7, 3])
    ));
    assert!(!eval_seq_script(
        text,
        "s",
        SEQ_INT_TOTAL,
        pack_seq_int(&[3, 7])
    ));
    assert!(!eval_seq_script(
        text,
        "s",
        SEQ_INT_TOTAL,
        pack_seq_int(&[7])
    ));
}

/// Evaluates a `(Seq Int)` script whose `seq.update`/`seq.rev` identity is fully
/// ground — the lone declared `unused` sequence symbol (present only to register
/// the `(Seq Int)` element width for `seq.unit`) is bound to a well-formed empty
/// witness so its `declare`-time well-formedness assertion holds vacuously.
fn eval_seq_ground(text: &str) -> bool {
    eval_seq_script(text, "unused", SEQ_INT_TOTAL, pack_seq_int(&[]))
}

#[test]
fn seq_rev_reverses_present_elements() {
    // (seq.rev [1,2]) = [2,1]; a ground identity, oracle-checked by concrete eval.
    let text = "(declare-fun unused () (Seq Int))\n\
                (assert (= (seq.rev (seq.++ (seq.unit 1) (seq.unit 2)))\n\
                           (seq.++ (seq.unit 2) (seq.unit 1))))\n(check-sat)\n";
    assert!(eval_seq_ground(text), "rev [1,2] = [2,1]");
    // The wrong reversal target [1,2] does NOT hold (rev is a real permutation).
    let bad = "(declare-fun unused () (Seq Int))\n\
               (assert (= (seq.rev (seq.++ (seq.unit 1) (seq.unit 2)))\n\
                          (seq.++ (seq.unit 1) (seq.unit 2))))\n(check-sat)\n";
    assert!(!eval_seq_ground(bad), "rev [1,2] ≠ [1,2]");
}

#[test]
fn seq_rev_of_rev_is_identity_shape() {
    // rev(rev [1,2,3]) = [1,2,3]: the involution holds (a permutation composed
    // with itself is the identity over the present elements).
    let three = "(seq.++ (seq.unit 1) (seq.++ (seq.unit 2) (seq.unit 3)))";
    let text = format!(
        "(declare-fun unused () (Seq Int))\n\
         (assert (= (seq.rev (seq.rev {three})) {three}))\n(check-sat)\n"
    );
    assert!(eval_seq_ground(&text), "rev(rev s) = s");
}

#[test]
fn seq_update_replaces_in_bounds_element() {
    // (seq.update [1,2] 0 [9]) = [9,2]: the span at index 0 (a length-1 `t`) is
    // overwritten, length unchanged. Ground identity, oracle by concrete eval.
    let text = "(declare-fun unused () (Seq Int))\n\
                (assert (= (seq.update (seq.++ (seq.unit 1) (seq.unit 2)) 0 (seq.unit 9))\n\
                           (seq.++ (seq.unit 9) (seq.unit 2))))\n(check-sat)\n";
    assert!(eval_seq_ground(text), "update [1,2]@0:=9 = [9,2]");
    // Replacing the second slot instead: (seq.update [1,2] 1 [9]) = [1,9].
    let text1 = "(declare-fun unused () (Seq Int))\n\
                 (assert (= (seq.update (seq.++ (seq.unit 1) (seq.unit 2)) 1 (seq.unit 9))\n\
                            (seq.++ (seq.unit 1) (seq.unit 9))))\n(check-sat)\n";
    assert!(eval_seq_ground(text1), "update [1,2]@1:=9 = [1,9]");
}

#[test]
fn seq_update_out_of_bounds_is_unchanged() {
    // OOB index (i ≥ len): (seq.update [1,2] 5 [9]) = [1,2] (a no-op, total).
    let text = "(declare-fun unused () (Seq Int))\n\
                (assert (= (seq.update (seq.++ (seq.unit 1) (seq.unit 2)) 5 (seq.unit 9))\n\
                           (seq.++ (seq.unit 1) (seq.unit 2))))\n(check-sat)\n";
    assert!(eval_seq_ground(text), "OOB update is unchanged");
    // Negative index is also out of bounds → unchanged.
    let neg = "(declare-fun unused () (Seq Int))\n\
               (assert (= (seq.update (seq.++ (seq.unit 1) (seq.unit 2)) (- 1) (seq.unit 9))\n\
                          (seq.++ (seq.unit 1) (seq.unit 2))))\n(check-sat)\n";
    assert!(eval_seq_ground(neg), "negative-index update is unchanged");
}

#[test]
fn seq_update_multi_element_span_truncates() {
    // A multi-element `t` overlays a span, truncated to fit `s`:
    // (seq.update [1,2,3] 1 [8,9]) = [1,8,9] (the span [8,9] lands at indices 1,2).
    let s = "(seq.++ (seq.unit 1) (seq.++ (seq.unit 2) (seq.unit 3)))";
    let t = "(seq.++ (seq.unit 8) (seq.unit 9))";
    let text = format!(
        "(declare-fun unused () (Seq Int))\n\
         (assert (= (seq.update {s} 1 {t})\n\
                    (seq.++ (seq.unit 1) (seq.++ (seq.unit 8) (seq.unit 9)))))\n(check-sat)\n"
    );
    assert!(
        eval_seq_ground(&text),
        "span update [1,2,3]@1:=[8,9] = [1,8,9]"
    );
    // Truncation: (seq.update [1,2,3] 2 [8,9]) = [1,2,8] (the 9 overhangs the end).
    let text2 = format!(
        "(declare-fun unused () (Seq Int))\n\
         (assert (= (seq.update {s} 2 {t})\n\
                    (seq.++ (seq.unit 1) (seq.++ (seq.unit 2) (seq.unit 8)))))\n(check-sat)\n"
    );
    assert!(eval_seq_ground(&text2), "span overhang is truncated");
}

#[test]
fn seq_update_eq_distinct_elements_is_unsat_shaped() {
    // Mirrors cvc5 `distinct-update`: y = update x 0 [a], z = update x 0 [b],
    // a ≠ b, |x| > 0 ⇒ y ≠ z, so (= y z) is unsatisfiable. Checked over a witness
    // x = [5] with a = 1, b = 2: the update equality is structurally false.
    let text = "(declare-fun x () (Seq Int))\n\
                (assert (= (seq.update x 0 (seq.unit 1)) (seq.update x 0 (seq.unit 2))))\n\
                (assert (= (seq.len x) 1))\n(check-sat)\n";
    // With x = [5], LHS = [1], RHS = [2], so the equality (the first assertion) is
    // false: no witness of this shape satisfies it (a wrong `unsat` would be a bug).
    assert!(
        !eval_seq_script(text, "x", SEQ_INT_TOTAL, pack_seq_int(&[5])),
        "update x@0:=1 ≠ update x@0:=2 for nonempty x"
    );
}

#[test]
fn seq_replace_first_occurrence_eval() {
    // (seq.replace s [3] [9]) over (Seq Int): replace the FIRST [3] with [9].
    // Witness s = [1,3,2,3] ⇒ [1,9,2,3] (only the first 3 changes).
    let text = "(declare-fun s () (Seq Int))\n\
                (assert (= (seq.replace s (seq.unit 3) (seq.unit 9))\n\
                           (seq.++ (seq.unit 1) (seq.unit 9) (seq.unit 2) (seq.unit 3))))\n\
                (check-sat)\n";
    assert!(
        eval_seq_script(text, "s", SEQ_INT_TOTAL, pack_seq_int(&[1, 3, 2, 3])),
        "first [3] → [9], second [3] kept"
    );
    // The wrong (both-occurrences) result must NOT hold for this witness.
    let wrong = "(declare-fun s () (Seq Int))\n\
                 (assert (= (seq.replace s (seq.unit 3) (seq.unit 9))\n\
                            (seq.++ (seq.unit 1) (seq.unit 9) (seq.unit 2) (seq.unit 9))))\n\
                 (check-sat)\n";
    assert!(
        !eval_seq_script(wrong, "s", SEQ_INT_TOTAL, pack_seq_int(&[1, 3, 2, 3])),
        "replace is first-only, not all"
    );
}

#[test]
fn seq_replace_not_found_unchanged_eval() {
    // `a` not present ⇒ `s` unchanged.
    let text = "(declare-fun s () (Seq Int))\n\
                (assert (= (seq.replace s (seq.unit 7) (seq.unit 9)) s))\n(check-sat)\n";
    assert!(
        eval_seq_script(text, "s", SEQ_INT_TOTAL, pack_seq_int(&[1, 2, 3])),
        "no 7 ⇒ unchanged"
    );
}

#[test]
fn seq_replace_shrink_eval() {
    // Shrink: replace [3,3] (len 2) with [8] (len 1) ⇒ [1,8,2] from [1,3,3,2].
    // rm = max(7, 7 − 2 + 1) = 7 (fits the 128-bit cap for 16-bit elements).
    let shrink = "(declare-fun s () (Seq Int))\n\
                  (assert (= (seq.replace s (seq.++ (seq.unit 3) (seq.unit 3)) (seq.unit 8))\n\
                             (seq.++ (seq.unit 1) (seq.unit 8) (seq.unit 2))))\n(check-sat)\n";
    assert!(
        eval_seq_script(shrink, "s", SEQ_INT_TOTAL, pack_seq_int(&[1, 3, 3, 2])),
        "shrink: [3,3] → [8]"
    );
}

#[test]
fn seq_replace_grow_over_cap_declines() {
    // A `(Seq Int)` symbol already uses the full max length 7 (the 128-bit packed
    // ceiling for 16-bit elements). A growing replace (here a symbolic `a`, so the
    // prepend case keeps all of `s`, plus a length-1 `b`) needs rm = 7 + 1 = 8 > 7
    // → a clean Unsupported, never a truncated (wrong) sequence.
    let err = parse_script(
        "(declare-fun s () (Seq Int))\n(declare-fun a () (Seq Int))\n\
         (assert (let ((r (seq.replace s a (seq.unit 9)))) (= r s)))\n(check-sat)\n",
    )
    .expect_err("over-cap seq.replace declines");
    assert!(matches!(err, SmtError::Unsupported(_)), "got {err:?}");
}

#[test]
fn seq_replace_all_symbolic_growth_declines() {
    let error = parse_script(
        "(declare-const s (Seq Int))
         (assert (= (seq.replace_all s (seq.unit 1) (seq.++ (seq.unit 2) (seq.unit 3))) s))
         (check-sat)",
    )
    .expect_err("a growing symbolic replacement still exceeds the packed cap");
    assert!(matches!(error, SmtError::Unsupported(_)));
}

#[test]
fn seq_replace_all_symbolic_singleton_replays_nonoverlapping_matches() {
    let parsed = parse_script(
        "(declare-const s (Seq Int))
         (declare-const pattern (Seq Int))
         (declare-const expected (Seq Int))
         (assert (= (seq.replace_all s pattern (seq.unit 9)) expected))
         (check-sat)",
    )
    .unwrap();
    let symbols = ["s", "pattern", "expected"].map(|name| parsed.arena.find_symbol(name).unwrap());
    for (input, pattern, expected) in [
        (&[1, 1, 1][..], &[1, 1][..], &[9, 1][..]),
        (&[1, 1, 1, 1][..], &[1, 1][..], &[9, 9][..]),
        (&[1, 2][..], &[][..], &[1, 2][..]),
        (&[1, 2][..], &[2, 2][..], &[1, 2][..]),
        (&[][..], &[1][..], &[][..]),
    ] {
        let mut assignment = Assignment::new();
        for (symbol, elements) in symbols.into_iter().zip([input, pattern, expected]) {
            assignment.set(
                symbol,
                Value::Bv {
                    width: SEQ_INT_TOTAL,
                    value: pack_seq_int(elements),
                },
            );
        }
        let accepts = |assignment: &Assignment| {
            parsed
                .assertions
                .iter()
                .all(|&root| eval(&parsed.arena, root, assignment).unwrap() == Value::Bool(true))
        };
        assert!(accepts(&assignment));
        assignment.set(
            symbols[2],
            Value::Bv {
                width: SEQ_INT_TOTAL,
                value: pack_seq_int(&[7]),
            },
        );
        assert!(!accepts(&assignment));
    }
}

#[test]
fn seq_nth_total_still_declined() {
    // The remaining `seq.nth_total` variant stays cleanly declined (Unsupported),
    // never a wrong verdict.
    let text = "(declare-fun s () (Seq Int))\n\
                (assert (= (seq.nth_total s 0) 0))\n(check-sat)\n";
    let err = parse_script(text).expect_err("declined op");
    assert!(matches!(err, SmtError::Unsupported(_)), "got {err:?}");
}

#[test]
fn seq_indexof_eval() {
    // (seq.indexof s [3] 0) over (Seq Int): position of the first [3].
    // Witness s = [1,3,2,3] ⇒ first [3] at index 1.
    let text = "(declare-fun s () (Seq Int))\n\
                (assert (= (seq.indexof s (seq.unit 3) 0) 1))\n(check-sat)\n";
    assert!(
        eval_seq_script(text, "s", SEQ_INT_TOTAL, pack_seq_int(&[1, 3, 2, 3])),
        "first [3] at 1"
    );
    // At-or-after offset 2: the next [3] is at index 3.
    let text2 = "(declare-fun s () (Seq Int))\n\
                 (assert (= (seq.indexof s (seq.unit 3) 2) 3))\n(check-sat)\n";
    assert!(
        eval_seq_script(text2, "s", SEQ_INT_TOTAL, pack_seq_int(&[1, 3, 2, 3])),
        "next [3] at-or-after 2 is 3"
    );
    // Not found ⇒ -1.
    let text3 = "(declare-fun s () (Seq Int))\n\
                 (assert (= (seq.indexof s (seq.unit 7) 0) (- 1)))\n(check-sat)\n";
    assert!(
        eval_seq_script(text3, "s", SEQ_INT_TOTAL, pack_seq_int(&[1, 3, 2, 3])),
        "no [7] ⇒ -1"
    );
}

#[test]
fn seq_replace_all_ground_eval() {
    // (seq.replace_all [1,1,1] [1] [2]) = [2,2,2] over (Seq Int), folded ground.
    let text = "(declare-fun unused () (Seq Int))\n\
                (assert (= (seq.replace_all (seq.++ (seq.unit 1) (seq.++ (seq.unit 1) (seq.unit 1)))\n\
                            (seq.unit 1) (seq.unit 2))\n\
                           (seq.++ (seq.unit 2) (seq.++ (seq.unit 2) (seq.unit 2)))))\n(check-sat)\n";
    assert!(eval_seq_ground(text), "all [1] → [2]");
    // Empty pattern is the identity: replace_all [1,2] [] [9] = [1,2].
    let id = "(declare-fun unused () (Seq Int))\n\
              (assert (= (seq.replace_all (seq.++ (seq.unit 1) (seq.unit 2)) (as seq.empty (Seq Int)) (seq.unit 9))\n\
                         (seq.++ (seq.unit 1) (seq.unit 2))))\n(check-sat)\n";
    assert!(eval_seq_ground(id), "empty a ⇒ identity");
    // Not found ⇒ unchanged.
    let nf = "(declare-fun unused () (Seq Int))\n\
              (assert (= (seq.replace_all (seq.++ (seq.unit 1) (seq.unit 2)) (seq.unit 7) (seq.unit 9))\n\
                         (seq.++ (seq.unit 1) (seq.unit 2))))\n(check-sat)\n";
    assert!(eval_seq_ground(nf), "no [7] ⇒ unchanged");
}

#[test]
fn unsupported_string_op_declines_gracefully() {
    let err = parse_script(
        "(declare-fun s () String)\n\
         (assert (= (str.to_title s) s))\n(check-sat)\n",
    )
    .expect_err("str.to_title is outside the wired subset");
    let SmtError::Unsupported(msg) = err else {
        panic!("expected Unsupported for str.to_title, got {err:?}");
    };
    assert!(msg.contains("str.to_title"), "actionable msg: {msg}");
}

/// The full set of standard output/query no-op commands is accepted, so a
/// conformant SMT-LIB script using them is not rejected at parse time.
#[test]
fn accepts_standard_output_commands() {
    let text = r#"
        (set-logic QF_BV)
        (echo "solving")
        (declare-const x (_ BitVec 8))
        (assert (= x #x05))
        (check-sat)
        (get-model)
        (get-option :produce-models)
        (get-assignment)
        (get-unsat-assumptions)
        (get-assertions)
        (echo "done")
        (exit)
    "#;
    let script = parse_script(text).expect("standard output commands parse");
    assert_eq!(script.logic.as_deref(), Some("QF_BV"));
    assert_eq!(script.assertions.len(), 1);
    assert!(script.get_model);
    assert_eq!(script.model_symbols.len(), 1);
    let (name, sort) = script.arena.symbol(script.model_symbols[0]);
    assert_eq!(name, "x");
    assert_eq!(sort, axeyum_ir::Sort::BitVec(8));
    assert!(
        script
            .commands
            .iter()
            .any(|command| matches!(command, ScriptCommand::GetAssertions))
    );
}

#[test]
fn records_info_options_and_get_info_queries() {
    let text = r#"
        (set-logic QF_BV)
        (set-info :status sat)
        (set-info :name "tiny")
        (set-option :produce-proofs true)
        (get-option :produce-proofs)
        (get-option :produce-models)
        (get-info :name)
        (get-info :status)
        (declare-const x (_ BitVec 8))
        (assert (= x #x05))
        (check-sat)
    "#;
    let script = parse_script(text).expect("metadata script parses");
    assert_eq!(script.status.as_deref(), Some("sat"));
    assert_eq!(script.infos.get(":status").map(String::as_str), Some("sat"));
    assert_eq!(
        script.infos.get(":name").map(String::as_str),
        Some("\"tiny\"")
    );
    assert_eq!(
        script.options.get(":produce-proofs").map(String::as_str),
        Some("true")
    );
    assert_eq!(
        script.get_option_keys,
        vec![":produce-proofs".to_owned(), ":produce-models".to_owned()]
    );
    assert_eq!(
        script.get_info_keys,
        vec![":name".to_owned(), ":status".to_owned()]
    );
}

#[test]
fn records_model_symbols_and_functions() {
    let text = r"
        (set-logic QF_UFBV)
        (declare-const x (_ BitVec 8))
        (declare-fun y () Bool)
        (declare-fun f ((_ BitVec 8)) (_ BitVec 8))
        (assert (= (f x) x))
        (check-sat)
        (get-model)
    ";
    let script = parse_script(text).expect("model script parses");
    assert!(script.get_model);
    let symbols: Vec<_> = script
        .model_symbols
        .iter()
        .map(|&symbol| {
            let (name, sort) = script.arena.symbol(symbol);
            (name.to_owned(), sort)
        })
        .collect();
    assert_eq!(
        symbols,
        vec![
            ("x".to_owned(), axeyum_ir::Sort::BitVec(8)),
            ("y".to_owned(), axeyum_ir::Sort::Bool),
        ]
    );
    let functions: Vec<_> = script
        .model_functions
        .iter()
        .map(|&func| {
            let (name, params, result) = script.arena.function(func);
            (name.to_owned(), params.to_vec(), result)
        })
        .collect();
    assert_eq!(
        functions,
        vec![(
            "f".to_owned(),
            vec![axeyum_ir::Sort::BitVec(8)],
            axeyum_ir::Sort::BitVec(8),
        )]
    );
}

/// A genuinely-unknown command is still a clean `Unsupported` error (not a panic).
#[test]
fn rejects_unknown_command() {
    let err =
        parse_script("(set-logic QF_BV)\n(frobnicate 3)\n").expect_err("unknown command errors");
    assert!(matches!(err, SmtError::Unsupported(_)));
}

/// `(define-sort Byte () (_ BitVec 8))` then `(declare-const x Byte)` declares
/// `x` with the aliased sort `BitVec(8)`.
#[test]
fn define_sort_alias_is_resolved() {
    let text = r"
        (set-logic QF_BV)
        (define-sort Byte () (_ BitVec 8))
        (declare-const x Byte)
        (assert (= x #x05))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    let sym = script.arena.find_symbol("x").unwrap();
    assert_eq!(script.arena.symbol(sym).1, axeyum_ir::Sort::BitVec(8));
}

/// A sort alias resolves inside a compound sort (here an `Array`), exercising
/// the recursive `parse_sort` alias lookup.
#[test]
fn define_sort_alias_inside_array() {
    let text = r"
        (set-logic QF_ABV)
        (define-sort Idx () (_ BitVec 4))
        (declare-const a (Array Idx Idx))
    ";
    let script = parse_script(text).unwrap();
    let sym = script.arena.find_symbol("a").unwrap();
    assert_eq!(
        script.arena.symbol(sym).1,
        axeyum_ir::Sort::Array {
            index: ArraySortKey::BitVec(4),
            element: ArraySortKey::BitVec(4)
        }
    );
}

#[test]
fn int_indexed_array_sort_is_first_class_and_writes() {
    let text = r"
        (set-logic QF_ALIA)
        (declare-const a (Array Int Int))
        (declare-const i Int)
        (assert (= (select a i) i))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    let a = script.arena.find_symbol("a").unwrap();
    assert_eq!(
        script.arena.symbol(a).1,
        Sort::Array {
            index: ArraySortKey::Int,
            element: ArraySortKey::Int,
        }
    );
    let rendered = write_script(&script.arena, &script.assertions);
    assert!(rendered.contains("(set-logic QF_ALIA)"));
    assert!(rendered.contains("(declare-const a (Array Int Int))"));
    assert!(rendered.contains("(select a i)"));
    let reparsed = parse_script(&rendered).unwrap();
    let a2 = reparsed.arena.find_symbol("a").unwrap();
    assert_eq!(reparsed.arena.symbol(a2).1, script.arena.symbol(a).1);
}

/// An alias may reference an earlier alias (the body is parsed through
/// `parse_sort`, which consults the alias map).
#[test]
fn define_sort_chains() {
    let text = r"
        (set-logic QF_BV)
        (define-sort Byte () (_ BitVec 8))
        (define-sort Word () Byte)
        (declare-const w Word)
    ";
    let script = parse_script(text).unwrap();
    let sym = script.arena.find_symbol("w").unwrap();
    assert_eq!(script.arena.symbol(sym).1, axeyum_ir::Sort::BitVec(8));
}

/// Redefining a builtin sort name as an alias is rejected.
#[test]
fn define_sort_rejects_builtin_redefinition() {
    let err = parse_script("(set-logic QF_BV)\n(define-sort Int () Real)\n")
        .expect_err("redefining a builtin sort errors");
    assert!(matches!(err, SmtError::Syntax(_)));
}

/// A duplicate sort alias is rejected.
#[test]
fn define_sort_rejects_duplicate_alias() {
    let text = r"
        (set-logic QF_BV)
        (define-sort Byte () (_ BitVec 8))
        (define-sort Byte () (_ BitVec 16))
    ";
    let err = parse_script(text).expect_err("duplicate sort alias errors");
    assert!(matches!(err, SmtError::Syntax(_)));
}

/// A parametric `define-sort` is cleanly rejected as unsupported.
#[test]
fn define_sort_rejects_parametric() {
    let err = parse_script("(set-logic QF_BV)\n(define-sort P (X) X)\n")
        .expect_err("parametric define-sort is unsupported");
    assert!(matches!(err, SmtError::Unsupported(_)));
}

// --- sort aliases in term-conversion sort positions --------------------------
//
// A binder sort (`(exists ((y MyInt)) …)`) and an `(as const S)` ascription are
// ordinary sort positions, but both used to be parsed against an EMPTY alias
// map because the script's `sort_aliases` were never threaded into term
// conversion. Any script that combined `define-sort` with a quantifier died at
// PARSE with `unsupported: sort ...` — which is what the whole SMT-LIB `FP`
// division does. These pin the alias lookup at each of those positions, and the
// negative controls pin that an UNDECLARED binder sort is still rejected (the
// fix threads a table, it does not make `parse_sort` permissive).

/// The sort of the single binder of the script's only assertion.
fn sole_binder_sort(script: &axeyum_smtlib::Script) -> Sort {
    let root = *script.assertions.first().expect("one assertion");
    let sym = match script.arena.node(root) {
        TermNode::App { op, .. } => match op {
            Op::Forall(s) | Op::Exists(s) => *s,
            other => panic!("assertion is not a quantifier: {other:?}"),
        },
        other => panic!("assertion is not an application: {other:?}"),
    };
    script.arena.symbol(sym).1
}

/// `(exists ((y MyInt)) …)` resolves `MyInt` through the script's alias table.
#[test]
fn define_sort_alias_is_resolved_in_quantifier_binder() {
    let text = r"
        (set-logic LIA)
        (define-sort MyInt () Int)
        (assert (exists ((y MyInt)) (= y 3)))
        (check-sat)
    ";
    let script = parse_script(text).expect("aliased binder sort parses");
    assert_eq!(sole_binder_sort(&script), Sort::Int);
}

/// The `FP`-division shape: an alias for a float sort, bound by a quantifier.
#[test]
fn define_sort_alias_is_resolved_in_float_quantifier_binder() {
    let text = r"
        (set-logic FP)
        (define-sort FPN () (_ FloatingPoint 11 53))
        (assert (forall ((y FPN)) (not (fp.isNaN y))))
        (check-sat)
    ";
    let script = parse_script(text).expect("aliased float binder sort parses");
    assert_eq!(sole_binder_sort(&script), Sort::Float { exp: 11, sig: 53 });
}

/// An alias chain (`Word -> Byte -> (_ BitVec 8)`) resolves in a binder too.
#[test]
fn define_sort_alias_chain_is_resolved_in_quantifier_binder() {
    let text = r"
        (set-logic QF_BV)
        (define-sort Byte () (_ BitVec 8))
        (define-sort Word () Byte)
        (assert (exists ((y Word)) (= y #x05)))
    ";
    let script = parse_script(text).expect("aliased binder sort chain parses");
    assert_eq!(sole_binder_sort(&script), Sort::BitVec(8));
}

/// `(as const S)` is the other term-conversion sort position that was parsed
/// against an empty alias map.
///
/// THE SHAPE MATTERS. The obvious script — `(select ((as const A) v) i)` — never
/// reaches term conversion: `reduce_const_array_sexpr` rewrites `select` and
/// const-array `=` at the S-EXPRESSION level, before any sort is parsed, so it
/// parses with or without the fix and pins nothing. (It is doubly insensitive
/// with an alias: `is_bv_array_sort` reads the sort s-expr structurally, so the
/// atom `A` is never recognised as a BV array and the non-BV reduction always
/// applies.) `distinct` is not one of the reduced heads, so this shape does
/// reach `apply_parameterized` — verified by running the pre-fix binary on it.
#[test]
fn define_sort_alias_is_resolved_in_as_const() {
    let text = r"
        (set-logic QF_ABV)
        (define-sort BA () (Array (_ BitVec 4) (_ BitVec 8)))
        (declare-const a BA)
        (assert (distinct a ((as const BA) #x00)))
    ";
    let script = parse_script(text).expect("aliased `as const` sort parses");
    let a = script.arena.find_symbol("a").expect("a is declared");
    assert_eq!(
        script.arena.symbol(a).1,
        Sort::Array {
            index: ArraySortKey::BitVec(4),
            element: ArraySortKey::BitVec(8),
        }
    );
    assert_eq!(script.assertions.len(), 1);
}

/// NEGATIVE CONTROL: threading the alias table must not make an *undeclared*
/// binder sort acceptable. Without this, the tests above would still pass if
/// `parse_sort` had been made to invent a sort for any unknown name.
#[test]
fn undeclared_binder_sort_is_still_rejected() {
    let text = r"
        (set-logic LIA)
        (assert (exists ((y NoSuchSort)) (= y 3)))
    ";
    let err = parse_script(text).expect_err("an undeclared binder sort must not parse");
    assert!(
        matches!(err, SmtError::Unsupported(_)),
        "expected Unsupported, got {err:?}"
    );
}

/// NEGATIVE CONTROL: an alias declared AFTER the quantifier that uses it is not
/// in scope there, so the script still fails. This pins that what is threaded in
/// is the table built SO FAR, not a whole-script pre-pass.
#[test]
fn binder_sort_alias_declared_later_is_not_in_scope() {
    let text = r"
        (set-logic LIA)
        (assert (exists ((y MyInt)) (= y 3)))
        (define-sort MyInt () Int)
    ";
    let err = parse_script(text).expect_err("a later alias is not in scope");
    assert!(
        matches!(err, SmtError::Unsupported(_)),
        "expected Unsupported, got {err:?}"
    );
}

// --- datatype `match` desugaring (SMT-LIB 2.6) -------------------------------

/// `match` over an enum (nullary constructors): each case selects a bit-vector
/// constant. Verified end-to-end by the ground evaluator on a concrete value.
#[test]
fn match_enum_nullary_cases() {
    let text = r"
        (set-logic QF_BV)
        (declare-datatype Color ((red) (green) (blue)))
        (declare-const c Color)
        (assert (= (match c ((red #x01) (green #x02) (blue #x03))) #x02))
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 1);
    // c = green ⇒ the match yields #x02, so the assertion is true.
    let mut asg = Assignment::new();
    asg.set(
        sym_of(&script, "c"),
        Value::Datatype {
            datatype: dt_of(&script, "Color"),
            constructor: ctor_of(&script, "green"),
            fields: vec![],
        },
    );
    assert_eq!(
        eval(&script.arena, script.assertions[0], &asg).unwrap(),
        Value::Bool(true)
    );
    // c = red ⇒ the match yields #x01, so the assertion is false.
    let mut asg_red = Assignment::new();
    asg_red.set(
        sym_of(&script, "c"),
        Value::Datatype {
            datatype: dt_of(&script, "Color"),
            constructor: ctor_of(&script, "red"),
            fields: vec![],
        },
    );
    assert_eq!(
        eval(&script.arena, script.assertions[0], &asg_red).unwrap(),
        Value::Bool(false)
    );
}

/// `match` over a recursive datatype binding a constructor field: the `cons`
/// case binds `h`/`t` to the head/tail selectors. Evaluated on a concrete list.
#[test]
fn match_constructor_pattern_binds_fields() {
    let text = r"
        (set-logic QF_UFDT)
        (declare-datatype IntList ((nil) (cons (head Int) (tail IntList))))
        (declare-const xs IntList)
        (assert (= (match xs ((nil 0) ((cons h t) h))) 7))
    ";
    let script = parse_script(text).unwrap();
    // xs = (cons 7 nil) ⇒ match yields head = 7, assertion holds.
    let mut asg = Assignment::new();
    let nil = Value::Datatype {
        datatype: dt_of(&script, "IntList"),
        constructor: ctor_of(&script, "nil"),
        fields: vec![],
    };
    asg.set(
        sym_of(&script, "xs"),
        Value::Datatype {
            datatype: dt_of(&script, "IntList"),
            constructor: ctor_of(&script, "cons"),
            fields: vec![Value::Int(7), nil.clone()],
        },
    );
    assert_eq!(
        eval(&script.arena, script.assertions[0], &asg).unwrap(),
        Value::Bool(true)
    );
    // xs = nil ⇒ match yields 0, so `(= 0 7)` is false.
    let mut asg_nil = Assignment::new();
    asg_nil.set(sym_of(&script, "xs"), nil);
    assert_eq!(
        eval(&script.arena, script.assertions[0], &asg_nil).unwrap(),
        Value::Bool(false)
    );
}

/// A trailing variable (default) case catches the constructors not listed and
/// binds the whole scrutinee.
#[test]
fn match_default_variable_case() {
    let text = r"
        (set-logic QF_UFDT)
        (declare-datatype IntList ((nil) (cons (head Int) (tail IntList))))
        (declare-const xs IntList)
        (assert (= (match xs ((nil 0) (other 1))) 1))
    ";
    let script = parse_script(text).unwrap();
    // xs = (cons 1 nil) ⇒ falls to the `other` default ⇒ 1, assertion holds.
    let nil = Value::Datatype {
        datatype: dt_of(&script, "IntList"),
        constructor: ctor_of(&script, "nil"),
        fields: vec![],
    };
    let mut asg = Assignment::new();
    asg.set(
        sym_of(&script, "xs"),
        Value::Datatype {
            datatype: dt_of(&script, "IntList"),
            constructor: ctor_of(&script, "cons"),
            fields: vec![Value::Int(1), nil.clone()],
        },
    );
    assert_eq!(
        eval(&script.arena, script.assertions[0], &asg).unwrap(),
        Value::Bool(true)
    );
    // xs = nil ⇒ the `nil` case yields 0, so `(= 0 1)` is false.
    let mut asg_nil = Assignment::new();
    asg_nil.set(sym_of(&script, "xs"), nil);
    assert_eq!(
        eval(&script.arena, script.assertions[0], &asg_nil).unwrap(),
        Value::Bool(false)
    );
}

/// A wildcard `_` default matches but binds nothing.
#[test]
fn match_wildcard_default() {
    let text = r"
        (set-logic QF_BV)
        (declare-datatype Color ((red) (green) (blue)))
        (declare-const c Color)
        (assert (= (match c ((red #x01) (_ #x00))) #x00))
    ";
    let script = parse_script(text).unwrap();
    let mut asg = Assignment::new();
    asg.set(
        sym_of(&script, "c"),
        Value::Datatype {
            datatype: dt_of(&script, "Color"),
            constructor: ctor_of(&script, "blue"),
            fields: vec![],
        },
    );
    // c = blue ⇒ wildcard branch ⇒ #x00, assertion holds.
    assert_eq!(
        eval(&script.arena, script.assertions[0], &asg).unwrap(),
        Value::Bool(true)
    );
}

/// Structural check: the parsed `match` term equals the hand-written desugaring
/// `(ite (is-red c) #x01 (ite (is-green c) #x02 #x03))`. Term interning means
/// identical structure shares the same `TermId`.
#[test]
fn match_desugars_to_nested_ite() {
    let text = r"
        (set-logic QF_BV)
        (declare-datatype Color ((red) (green) (blue)))
        (declare-const c Color)
        (assert (= (match c ((red #x01) (green #x02) (blue #x03))) #x00))
        (assert (= (ite ((_ is red) c) #x01 (ite ((_ is green) c) #x02 #x03)) #x00))
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 2);
    // The two assertions are `(= <match> #x00)` and `(= <ite> #x00)`; identical
    // desugaring ⇒ identical interned `TermId`.
    assert_eq!(script.assertions[0], script.assertions[1]);
}

/// `match` on a non-datatype scrutinee is a clean error, not a panic.
#[test]
fn match_on_non_datatype_errors() {
    let text = r"
        (set-logic QF_BV)
        (declare-const x (_ BitVec 8))
        (assert (= (match x ((y #x00))) #x00))
    ";
    let err = parse_script(text).expect_err("match on a bit-vector is rejected");
    assert!(matches!(err, SmtError::Syntax(_)));
}

/// An unknown constructor in a pattern is rejected.
#[test]
fn match_unknown_constructor_errors() {
    let text = r"
        (set-logic QF_BV)
        (declare-datatype Color ((red) (green) (blue)))
        (declare-const c Color)
        (assert (= (match c ((red #x01) ((cons h) #x02))) #x00))
    ";
    let err = parse_script(text).expect_err("unknown constructor pattern is rejected");
    assert!(matches!(
        err,
        SmtError::Unsupported(_) | SmtError::Syntax(_)
    ));
}

/// A constructor pattern with the wrong field arity is rejected.
#[test]
fn match_wrong_arity_errors() {
    let text = r"
        (set-logic QF_UFDT)
        (declare-datatype IntList ((nil) (cons (head Int) (tail IntList))))
        (declare-const xs IntList)
        (assert (= (match xs ((nil 0) ((cons h) 1))) 0))
    ";
    let err = parse_script(text).expect_err("wrong constructor field arity is rejected");
    assert!(matches!(err, SmtError::Syntax(_)));
}

/// A non-exhaustive match (a constructor missing, no default) is rejected.
#[test]
fn match_non_exhaustive_errors() {
    let text = r"
        (set-logic QF_BV)
        (declare-datatype Color ((red) (green) (blue)))
        (declare-const c Color)
        (assert (= (match c ((red #x01) (green #x02))) #x00))
    ";
    let err = parse_script(text).expect_err("non-exhaustive match is rejected");
    assert!(matches!(err, SmtError::Syntax(_)));
}

/// A default (variable) case that is not last is rejected.
#[test]
fn match_default_not_last_errors() {
    let text = r"
        (set-logic QF_BV)
        (declare-datatype Color ((red) (green) (blue)))
        (declare-const c Color)
        (assert (= (match c ((other #x00) (red #x01))) #x00))
    ";
    let err = parse_script(text).expect_err("a default before the last case is rejected");
    assert!(matches!(err, SmtError::Syntax(_)));
}

/// The bound field variable is visible to a nested `let` in the case body
/// (shadowing/scoping reuses the `let` machinery).
#[test]
fn match_body_sees_pattern_var_under_let() {
    let text = r"
        (set-logic QF_UFDT)
        (declare-datatype IntList ((nil) (cons (head Int) (tail IntList))))
        (declare-const xs IntList)
        (assert (= (match xs ((nil 0) ((cons h t) (let ((g h)) (+ g g))))) 14))
    ";
    let script = parse_script(text).unwrap();
    let nil = Value::Datatype {
        datatype: dt_of(&script, "IntList"),
        constructor: ctor_of(&script, "nil"),
        fields: vec![],
    };
    let mut asg = Assignment::new();
    asg.set(
        sym_of(&script, "xs"),
        Value::Datatype {
            datatype: dt_of(&script, "IntList"),
            constructor: ctor_of(&script, "cons"),
            fields: vec![Value::Int(7), nil],
        },
    );
    // h = 7 ⇒ (+ g g) with g = h = 7 ⇒ 14, assertion holds.
    assert_eq!(
        eval(&script.arena, script.assertions[0], &asg).unwrap(),
        Value::Bool(true)
    );
}

// --- helpers for the `match` tests ------------------------------------------

fn sym_of(script: &axeyum_smtlib::Script, name: &str) -> SymbolId {
    script
        .arena
        .find_symbol(name)
        .unwrap_or_else(|| panic!("symbol `{name}` not declared"))
}

// --- Front-end coverage gaps: bvred* / iand / :named -----------------------

/// `(bvredor x)` desugars to `(bvnot (bvcomp x 0))` — `#b1` iff `x != 0`. The
/// concrete-value checks via `eval` are oracle-checkable.
#[test]
fn bvredor_reduces_to_nonzero_bit() {
    // x = 0b0100 ≠ 0  ⇒  bvredor = #b1.
    let s = parse_script("(set-logic QF_BV)\n(assert (= (bvredor (_ bv4 4)) (_ bv1 1)))").unwrap();
    assert_eq!(
        eval(&s.arena, s.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(true)
    );
    // x = 0  ⇒  bvredor = #b0.
    let s = parse_script("(set-logic QF_BV)\n(assert (= (bvredor (_ bv0 4)) (_ bv0 1)))").unwrap();
    assert_eq!(
        eval(&s.arena, s.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(true)
    );
    // The result sort is one bit wide.
    assert_eq!(s.arena.sort_of(s.assertions[0]), Sort::Bool);
}

/// `(bvredand x)` desugars to `(bvcomp x ~0)` — `#b1` iff every bit is set.
#[test]
fn bvredand_reduces_to_all_ones_bit() {
    // x = 0b1111 = ~0  ⇒  bvredand = #b1.
    let s =
        parse_script("(set-logic QF_BV)\n(assert (= (bvredand (_ bv15 4)) (_ bv1 1)))").unwrap();
    assert_eq!(
        eval(&s.arena, s.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(true)
    );
    // x = 0b1110 ≠ ~0  ⇒  bvredand = #b0.
    let s =
        parse_script("(set-logic QF_BV)\n(assert (= (bvredand (_ bv14 4)) (_ bv0 1)))").unwrap();
    assert_eq!(
        eval(&s.arena, s.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(true)
    );
}

/// `(bvredxor x)` desugars to the XOR-fold of all bits — the parity of `x`.
#[test]
fn bvredxor_reduces_to_parity_bit() {
    // popcount(0b1011) = 3 (odd)  ⇒  bvredxor = #b1.
    let s =
        parse_script("(set-logic QF_BV)\n(assert (= (bvredxor (_ bv11 4)) (_ bv1 1)))").unwrap();
    assert_eq!(
        eval(&s.arena, s.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(true)
    );
    // popcount(0b0011) = 2 (even)  ⇒  bvredxor = #b0.
    let s = parse_script("(set-logic QF_BV)\n(assert (= (bvredxor (_ bv3 4)) (_ bv0 1)))").unwrap();
    assert_eq!(
        eval(&s.arena, s.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(true)
    );
}

/// A tiny SAT and tiny UNSAT formula over `bvredor`, each evaluated against the
/// satisfying / contradicting assignment to confirm the desugaring's verdict.
#[test]
fn bvred_sat_and_unsat_witnesses() {
    // SAT: there is an x with (bvredor x) = #b1, e.g. x = 1.
    let s = parse_script(
        "(set-logic QF_BV)\n(declare-const x (_ BitVec 4))\n\
         (assert (= (bvredor x) (_ bv1 1)))",
    )
    .unwrap();
    let mut asg = Assignment::new();
    asg.set(sym_of(&s, "x"), Value::Bv { width: 4, value: 1 });
    assert_eq!(
        eval(&s.arena, s.assertions[0], &asg).unwrap(),
        Value::Bool(true),
        "x=1 should satisfy (bvredor x) = 1"
    );

    // UNSAT shape: (bvredor 0) = #b1 is contradictory (ground, evaluates false).
    let s = parse_script("(set-logic QF_BV)\n(assert (= (bvredor (_ bv0 4)) (_ bv1 1)))").unwrap();
    assert_eq!(
        eval(&s.arena, s.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(false),
        "(bvredor 0) = 1 is unsatisfiable"
    );
}

/// `((_ iand N) a b)` desugars to `bv2nat(bvand(int2bv_N a, int2bv_N b))`.
/// `(_ iand 4) 6 3` = bitand(0b0110, 0b0011) = 0b0010 = 2.
#[test]
fn iand_computes_integer_bitwise_and() {
    let s = parse_script("(set-logic QF_NIA)\n(assert (= ((_ iand 4) 6 3) 2))").unwrap();
    assert_eq!(
        eval(&s.arena, s.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(true)
    );

    // Operands are reduced mod 2^N: (_ iand 4) 22 3 — 22 mod 16 = 6, so still 2.
    let s = parse_script("(set-logic QF_NIA)\n(assert (= ((_ iand 4) 22 3) 2))").unwrap();
    assert_eq!(
        eval(&s.arena, s.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(true),
        "iand reduces operands mod 2^N (22 ≡ 6 mod 16)"
    );

    // The result is an Int (it is fed to an integer equality above).
    assert_eq!(s.arena.sort_of(s.assertions[0]), Sort::Bool);
}

/// A `:named` annotation binds an alias; a later bare reference resolves to the
/// annotated term. Here `(! (+ x 1) :named s)` then `(= s 5)`.
#[test]
fn named_annotation_binds_reusable_alias() {
    let s = parse_script(
        "(set-logic QF_LIA)\n(declare-const x Int)\n\
         (assert (> (! (+ x 1) :named s) 3))\n\
         (assert (= s 5))",
    )
    .unwrap();
    assert_eq!(s.assertions.len(), 2);
    // The second assertion `(= s 5)` resolves `s` to `(+ x 1)`; with x = 4 it
    // evaluates true (5 = 5) and the first (5 > 3) also holds.
    let mut asg = Assignment::new();
    asg.set(sym_of(&s, "x"), Value::Int(4));
    assert_eq!(
        eval(&s.arena, s.assertions[0], &asg).unwrap(),
        Value::Bool(true)
    );
    assert_eq!(
        eval(&s.arena, s.assertions[1], &asg).unwrap(),
        Value::Bool(true)
    );
    // With x = 0, `s = 1`, so `(= s 5)` is false — confirms `s` really is `x+1`.
    let mut asg0 = Assignment::new();
    asg0.set(sym_of(&s, "x"), Value::Int(0));
    assert_eq!(
        eval(&s.arena, s.assertions[1], &asg0).unwrap(),
        Value::Bool(false)
    );
}

/// A real declared symbol is never shadowed by a `:named` of the same name: the
/// declaration wins (the `:named` map is consulted only after symbol lookup).
#[test]
fn declared_symbol_wins_over_named_alias() {
    // `(! (+ y 5) :named y)` would bind `y → (+ y 5)`, but a bare `y` must still
    // resolve to the declared variable. The assertion `(= (! (+ y 5) :named y) y)`
    // is therefore `(+ y 5) = y` (RHS = declared var), which is false for all y.
    // If the `:named` alias had won, the RHS `y` would be `(+ y 5)` and the
    // assertion would be the tautology `(+ y 5) = (+ y 5)` (true) — so a `false`
    // result confirms the declaration wins.
    let s = parse_script(
        "(set-logic QF_LIA)\n(declare-const y Int)\n\
         (assert (= (! (+ y 5) :named y) y))",
    )
    .unwrap();
    let mut asg = Assignment::new();
    asg.set(sym_of(&s, "y"), Value::Int(7));
    assert_eq!(
        eval(&s.arena, s.assertions[0], &asg).unwrap(),
        Value::Bool(false),
        "declared `y` must win over the `:named y` alias"
    );
}

#[test]
fn define_const_is_nullary_define_fun() {
    // `(define-const g Bool body)` must bind `g` exactly like
    // `(define-fun g () Bool body)`: a later bare `g` resolves to `body`.
    let s = parse_script(
        "(set-logic QF_UF)\n(declare-const y Bool)\n\
         (define-const g Bool (not y))\n(assert g)",
    )
    .unwrap();
    // Under y = false, `g = (not y) = true`, so the assertion is true.
    let mut asg = Assignment::new();
    asg.set(sym_of(&s, "y"), Value::Bool(false));
    assert_eq!(
        eval(&s.arena, s.assertions[0], &asg).unwrap(),
        Value::Bool(true),
        "`g` must alias `(not y)`"
    );
    // A wrong arity (the `define-fun` `()` slot accidentally present) is rejected.
    assert!(matches!(
        parse_script("(set-logic QF_UF)\n(define-const g () Bool true)"),
        Err(SmtError::Syntax(_))
    ));
}

#[test]
fn define_const_sort_mismatch_is_rejected() {
    // Body sort must match the declared sort, exactly as `define-fun` enforces.
    assert!(parse_script("(set-logic QF_BV)\n(define-const g Bool (_ bv1 8))").is_err());
}

#[test]
fn sort_ascription_is_identity() {
    // `(as e0 I)` denotes `e0`: the assertion `(= (as e0 I) (as e0 I))` is the
    // reflexive equality `e0 = e0`, true under every assignment. Critically the
    // sort `I` must NOT be parsed as a term (it is an uninterpreted sort here).
    let s = parse_script(
        "(set-logic QF_UF)\n(declare-sort I 0)\n(declare-fun e0 () I)\n\
         (assert (= (as e0 I) (as e0 I)))",
    )
    .unwrap();
    assert_eq!(s.assertions.len(), 1);
    // Concrete check over a Bool-sorted ascription (so `eval` needs no UF model):
    // `(as x Bool)` denotes `x`, so `(= (as x Bool) (not x))` is false under any x.
    let sb =
        parse_script("(set-logic QF_UF)\n(declare-const x Bool)\n(assert (= (as x Bool) (not x)))")
            .unwrap();
    let mut asg = Assignment::new();
    asg.set(sym_of(&sb, "x"), Value::Bool(true));
    assert_eq!(
        eval(&sb.arena, sb.assertions[0], &asg).unwrap(),
        Value::Bool(false),
        "`(as x Bool)` must denote `x`"
    );
    // The ascribed term shares structure with the bare term: `(as e0 I) = e0`.
    let bare = parse_script(
        "(set-logic QF_UF)\n(declare-sort I 0)\n(declare-fun e0 () I)\n(assert (= e0 e0))",
    )
    .unwrap();
    assert_eq!(
        TermStats::compute(&s.arena, &s.assertions).dag_nodes,
        TermStats::compute(&bare.arena, &bare.assertions).dag_nodes,
        "ascription adds no nodes"
    );
}

#[test]
fn unary_and_or_are_identity() {
    // `(and x)` / `(or x)` denote `x`. Under x = false both assertions reduce to
    // `x`, so both evaluate to false.
    let s = parse_script(
        "(set-logic QF_UF)\n(declare-const x Bool)\n(assert (and x))\n(assert (or x))",
    )
    .unwrap();
    let mut asg = Assignment::new();
    asg.set(sym_of(&s, "x"), Value::Bool(false));
    assert_eq!(
        eval(&s.arena, s.assertions[0], &asg).unwrap(),
        Value::Bool(false)
    );
    assert_eq!(
        eval(&s.arena, s.assertions[1], &asg).unwrap(),
        Value::Bool(false)
    );
    // `(and x)` is structurally just `x` (no extra connective node).
    assert_eq!(
        s.assertions[0], s.assertions[1],
        "both alias the same `x` node"
    );
}

#[test]
fn ubv_to_int_aliases_bv2nat() {
    // `ubv_to_int` (SMT-LIB 2.7) and `bv2nat` (2.6) are the same operator; the
    // two parses must produce structurally identical terms.
    let a = parse_script(
        "(set-logic QF_UFBVLIA)\n(declare-fun a () (_ BitVec 4))\n(assert (= (ubv_to_int a) 5))",
    )
    .unwrap();
    let b = parse_script(
        "(set-logic QF_UFBVLIA)\n(declare-fun a () (_ BitVec 4))\n(assert (= (bv2nat a) 5))",
    )
    .unwrap();
    // Concrete check: under a = #b0101 = 5, the assertion is true.
    let mut asg = Assignment::new();
    asg.set(sym_of(&a, "a"), Value::Bv { width: 4, value: 5 });
    assert_eq!(
        eval(&a.arena, a.assertions[0], &asg).unwrap(),
        Value::Bool(true)
    );
    assert_eq!(
        TermStats::compute(&a.arena, &a.assertions).dag_nodes,
        TermStats::compute(&b.arena, &b.assertions).dag_nodes,
        "ubv_to_int and bv2nat lower identically"
    );
}

#[test]
fn int_to_bv_aliases_int2bv() {
    // `(_ int_to_bv N)` (SMT-LIB 2.7) and `(_ int2bv N)` (2.6) are the same
    // indexed operator (integer reduced mod 2^N to an N-bit pattern).
    let a = parse_script("(set-logic QF_UFBVLIA)\n(declare-fun t () Int)\n(assert (= ((_ int_to_bv 3) t) (_ bv2 3)))").unwrap();
    // Under t = 10, 10 mod 8 = 2 = #b010, so the assertion is true.
    let mut asg = Assignment::new();
    asg.set(sym_of(&a, "t"), Value::Int(10));
    assert_eq!(
        eval(&a.arena, a.assertions[0], &asg).unwrap(),
        Value::Bool(true)
    );
    let b = parse_script(
        "(set-logic QF_UFBVLIA)\n(declare-fun t () Int)\n(assert (= ((_ int2bv 3) t) (_ bv2 3)))",
    )
    .unwrap();
    assert_eq!(
        TermStats::compute(&a.arena, &a.assertions).dag_nodes,
        TermStats::compute(&b.arena, &b.assertions).dag_nodes,
        "int_to_bv and int2bv lower identically"
    );
}

fn dt_of(script: &axeyum_smtlib::Script, name: &str) -> axeyum_ir::DatatypeId {
    script
        .arena
        .find_datatype(name)
        .unwrap_or_else(|| panic!("datatype `{name}` not declared"))
}

fn ctor_of(script: &axeyum_smtlib::Script, name: &str) -> axeyum_ir::ConstructorId {
    script
        .arena
        .find_constructor(name)
        .unwrap_or_else(|| panic!("constructor `{name}` not declared"))
}

// --- finite Sets via BitVec modeling ---------------------------------------
//
// `(Set E)` is modeled as a `BitVec(W)` over the finite element domain; the sound
// subset of set ops is desugared to BV ops at parse time. These tests are
// oracle-free: a satisfiable formula is checked by `eval`-ing the original
// assertions under a concrete BV model, and an unsatisfiable/declined shape is
// checked structurally.

/// A `(Set E)` constant resolves to a `BitVec(W)` sort (so set ops are BV ops).
#[test]
fn set_sort_is_modeled_as_bitvec() {
    let text = r"
        (set-logic QF_UFLIAFS)
        (declare-sort E 0)
        (declare-fun s () (Set E))
        (assert (set.member 0 s))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    let s = sym_of(&script, "s");
    assert!(
        matches!(script.arena.symbol(s).1, Sort::BitVec(_)),
        "a (Set E) constant must resolve to a BitVec sort"
    );
    // The assertion `(set.member 0 s)` is a Bool (a bit test).
    assert_eq!(script.arena.sort_of(script.assertions[0]), Sort::Bool);
}

/// `(set.member e (set.union (set.singleton a) (set.singleton b)))` is true exactly
/// when `e ∈ {a, b}`. Checked by `eval` over the empty assignment (no free vars).
#[test]
fn set_member_of_union_of_singletons() {
    // 1 ∈ {1, 2}  ⇒ true.
    let s = parse_script(
        "(set-logic QF_UFLIAFS)\n(declare-sort E 0)\n\
         (assert (set.member 1 (set.union (set.singleton 1) (set.singleton 2))))",
    )
    .unwrap();
    assert_eq!(
        eval(&s.arena, s.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(true)
    );
    // 3 ∈ {1, 2}  ⇒ false.
    let s = parse_script(
        "(set-logic QF_UFLIAFS)\n(declare-sort E 0)\n\
         (assert (set.member 3 (set.union (set.singleton 1) (set.singleton 2))))",
    )
    .unwrap();
    assert_eq!(
        eval(&s.arena, s.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(false)
    );
}

/// Intersection / difference are exact over the named-element domain. `{1,2} ∩
/// {2,3} = {2}` and `{1,2} \ {2,3} = {1}`, checked by membership via `eval`.
#[test]
fn set_inter_and_minus_are_exact() {
    let s = parse_script(
        "(set-logic QF_UFLIAFS)\n(declare-sort E 0)\n\
         (assert (and \
            (set.member 2 (set.inter (set.union (set.singleton 1) (set.singleton 2)) \
                                     (set.union (set.singleton 2) (set.singleton 3)))) \
            (not (set.member 1 (set.inter (set.union (set.singleton 1) (set.singleton 2)) \
                                          (set.union (set.singleton 2) (set.singleton 3))))) \
            (set.member 1 (set.minus (set.union (set.singleton 1) (set.singleton 2)) \
                                     (set.union (set.singleton 2) (set.singleton 3)))) \
            (not (set.member 2 (set.minus (set.union (set.singleton 1) (set.singleton 2)) \
                                          (set.union (set.singleton 2) (set.singleton 3)))))))",
    )
    .unwrap();
    assert_eq!(
        eval(&s.arena, s.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(true)
    );
}

/// `(as set.empty (Set E))` is the all-zeros bit-set: nothing is a member, and a
/// `subset` of empty forces a free set empty. A satisfiable membership formula is
/// witnessed by a concrete BV model and re-checked by `eval`.
#[test]
fn set_empty_and_subset_witness() {
    // `(not (set.member 0 (as set.empty (Set E))))` is valid (empty has no members).
    let s = parse_script(
        "(set-logic QF_UFLIAFS)\n(declare-sort E 0)\n\
         (assert (not (set.member 0 (as set.empty (Set E)))))",
    )
    .unwrap();
    assert_eq!(
        eval(&s.arena, s.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(true)
    );

    // A free set `s` with `(set.subset (set.singleton 0) s)` and `(set.member 0 s)`:
    // pick the BV model where bit-0 of `s` is set; `eval` the original assertions.
    let s = parse_script(
        "(set-logic QF_UFLIAFS)\n(declare-sort E 0)\n(declare-fun s () (Set E))\n\
         (assert (set.subset (set.singleton 0) s))\n(assert (set.member 0 s))",
    )
    .unwrap();
    let sv = sym_of(&s, "s");
    let Sort::BitVec(w) = s.arena.symbol(sv).1 else {
        panic!("set var must be a BitVec");
    };
    let mut asg = Assignment::new();
    // bit-0 of `s` set (0 is the only named element → bit 0).
    asg.set(sv, Value::Bv { width: w, value: 1 });
    for &a in &s.assertions {
        assert_eq!(eval(&s.arena, a, &asg).unwrap(), Value::Bool(true));
    }
}

/// A `subset` that forces a contradiction is unsatisfiable: `s ⊆ {1}` and `2 ∈ s`
/// and `1 ∉ s` over a *free* `s` cannot hold, because the only members `s` can
/// have are among the named domain and the constraints pin every named bit. The
/// encoding makes this a pure BV/Bool formula; checked by exhausting the (tiny)
/// modeled domain.
#[test]
fn set_subset_unsat_shape_is_pure_bv() {
    let s = parse_script(
        "(set-logic QF_UFLIAFS)\n(declare-sort E 0)\n(declare-fun s () (Set E))\n\
         (assert (set.subset s (set.singleton 1)))\n(assert (set.member 2 s))",
    )
    .unwrap();
    // Every assertion is a Bool over a BitVec set var; no unsupported sort leaks.
    for &a in &s.assertions {
        assert_eq!(s.arena.sort_of(a), Sort::Bool);
    }
    let sv = sym_of(&s, "s");
    let Sort::BitVec(w) = s.arena.symbol(sv).1 else {
        panic!("set var must be a BitVec");
    };
    // Exhaust all 2^w assignments of `s`: the conjunction is never true (unsat).
    let mut any_sat = false;
    for value in 0u128..(1u128 << w) {
        let mut asg = Assignment::new();
        asg.set(sv, Value::Bv { width: w, value });
        let all = s
            .assertions
            .iter()
            .all(|&a| eval(&s.arena, a, &asg).unwrap() == Value::Bool(true));
        any_sat |= all;
    }
    assert!(!any_sat, "s ⊆ {{1}} ∧ 2 ∈ s must be unsatisfiable");
}

/// Two free sets over an infinite element sort can differ: `(not (= x y))` is
/// satisfiable. The junk margin bits give room for the witness; checked by `eval`.
#[test]
fn distinct_free_sets_are_satisfiable() {
    let s = parse_script(
        "(set-logic QF_UFLIAFS)\n(declare-fun x () (Set Int))\n(declare-fun y () (Set Int))\n\
         (assert (not (= x y)))",
    )
    .unwrap();
    let xv = sym_of(&s, "x");
    let yv = sym_of(&s, "y");
    let Sort::BitVec(w) = s.arena.symbol(xv).1 else {
        panic!("set var must be a BitVec");
    };
    let mut asg = Assignment::new();
    asg.set(xv, Value::Bv { width: w, value: 0 });
    asg.set(yv, Value::Bv { width: w, value: 1 });
    assert_eq!(
        eval(&s.arena, s.assertions[0], &asg).unwrap(),
        Value::Bool(true)
    );
}

/// `set.card` over a free set is soundly modeled as a popcount over a *slack
/// universe* (see the `parse` module note). `(= (set.card (set.singleton 1)) 1)`
/// is valid, and `(= (set.card (as set.empty (Set E))) 0)` is valid — checked by
/// `eval` (ground, no free vars).
#[test]
fn set_card_singleton_and_empty() {
    // |{1}| = 1.
    let s = parse_script(
        "(set-logic QF_UFLIAFS)\n(declare-sort E 0)\n\
         (assert (= (set.card (set.singleton 1)) 1))",
    )
    .unwrap();
    assert_eq!(
        eval(&s.arena, s.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(true)
    );
    // |∅| = 0.
    let s = parse_script(
        "(set-logic QF_UFLIAFS)\n(declare-sort E 0)\n\
         (assert (= (set.card (as set.empty (Set E))) 0))",
    )
    .unwrap();
    assert_eq!(
        eval(&s.arena, s.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(true)
    );
}

#[test]
fn set_card_comparison_preserves_operand_order() {
    let card = "(set.card (set.singleton 1))";
    for (op, card_first, literal_first) in [
        ("<", true, false),
        ("<=", true, false),
        (">", false, true),
        (">=", false, true),
        ("=", false, false),
    ] {
        for (lhs, rhs, expected) in [(card, "2", card_first), ("2", card, literal_first)] {
            let input = format!("(set-logic QF_UFLIAFS) (assert ({op} {lhs} {rhs}))");
            let script = parse_script(&input).unwrap();
            assert_eq!(
                eval(&script.arena, script.assertions[0], &Assignment::new()).unwrap(),
                Value::Bool(expected),
                "{input}"
            );
        }
    }
}

#[test]
fn coupled_set_cardinalities_decline_without_a_small_model_bound() {
    let coupled = "
        (set-logic QF_UFLIAFS)
        (declare-const a (Set Int))
        (declare-const b (Set Int))
        (assert (= (set.card a) (* 5 (set.card b))))
        (assert (= (set.card b) 3))
        (check-sat)";
    let error = parse_script(coupled).unwrap_err();
    assert!(matches!(
        error,
        SmtError::Unsupported(detail) if detail.contains("direct comparison")
    ));
}

/// `|{1} ∪ {2}| = 2` (two distinct named elements) — a ground popcount, by `eval`.
#[test]
fn set_card_union_of_two_singletons() {
    let s = parse_script(
        "(set-logic QF_UFLIAFS)\n(declare-sort E 0)\n\
         (assert (= (set.card (set.union (set.singleton 1) (set.singleton 2))) 2))",
    )
    .unwrap();
    assert_eq!(
        eval(&s.arena, s.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(true)
    );
    // The over-count `… = 3` is false (only two distinct elements).
    let s = parse_script(
        "(set-logic QF_UFLIAFS)\n(declare-sort E 0)\n\
         (assert (= (set.card (set.union (set.singleton 1) (set.singleton 2))) 3))",
    )
    .unwrap();
    assert_eq!(
        eval(&s.arena, s.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(false)
    );
}

/// `set.card` over a free set resolves the whole formula to a pure BV/Int problem
/// (the set var is a `BitVec` and `set.card` an `Int`), so it is *not* declined.
#[test]
fn set_card_of_free_set_is_modeled() {
    let text = r"
        (set-logic QF_UFLIAFS)
        (declare-sort E 0)
        (declare-fun s () (Set E))
        (assert (>= (set.card s) 5))
        (check-sat)
    ";
    let script = parse_script(text).expect("set.card is modeled, not declined");
    let s = sym_of(&script, "s");
    assert!(
        matches!(script.arena.symbol(s).1, Sort::BitVec(_)),
        "a (Set E) constant must resolve to a BitVec sort"
    );
    // The cardinality assertion is an Int comparison (a Bool).
    assert_eq!(script.arena.sort_of(script.assertions[0]), Sort::Bool);
}

/// `set.card` combined with a *non-literal* element (`(set.member x s)` with `x`
/// of the element sort) would need an element-index model, so it is **declined** —
/// gracefully `Unsupported`, never a wrong verdict. (This is the `card-4`/`card-5`
/// regress shape.)
#[test]
fn set_card_with_element_variable_is_declined() {
    let text = r"
        (set-logic QF_UFLIAFS)
        (declare-sort E 0)
        (declare-fun s () (Set E))
        (declare-fun x () E)
        (assert (<= (set.card s) 5))
        (assert (set.member x s))
        (check-sat)
    ";
    assert!(
        matches!(parse_script(text), Err(SmtError::Unsupported(_))),
        "set.card with a non-literal element variable must be declined"
    );
}

/// A `card-6`-style over-count is **unsatisfiable**: `B ⊆ A`, `|B| ≥ 2`, `|A| ≤ 1`
/// forces `|B| ≤ |A| ≤ 1 < 2`. The `set.card` comparisons become pure-BV popcount
/// comparisons, so the whole formula is a finite BV/Bool problem; checked here by
/// exhausting the (small) modeled universe with `eval` — no satisfying assignment.
#[test]
fn set_card_over_count_is_unsat_pure_bv() {
    let s = parse_script(
        "(set-logic QF_UFLIAFS)\n(declare-sort E 0)\n\
         (declare-fun a () (Set E))\n(declare-fun b () (Set E))\n\
         (assert (set.subset b a))\n\
         (assert (>= (set.card b) 2))\n\
         (assert (<= (set.card a) 1))",
    )
    .unwrap();
    // Every assertion is a Bool over BitVec set vars (no Int/unsupported sort leaks).
    for &x in &s.assertions {
        assert_eq!(s.arena.sort_of(x), Sort::Bool);
    }
    let av = sym_of(&s, "a");
    let bv = sym_of(&s, "b");
    let Sort::BitVec(w) = s.arena.symbol(av).1 else {
        panic!("set var must be a BitVec");
    };
    // Exhaust all assignments of (a, b) over the modeled universe: never sat.
    let mut any_sat = false;
    for va in 0u128..(1u128 << w) {
        for vb in 0u128..(1u128 << w) {
            let mut asg = Assignment::new();
            asg.set(
                av,
                Value::Bv {
                    width: w,
                    value: va,
                },
            );
            asg.set(
                bv,
                Value::Bv {
                    width: w,
                    value: vb,
                },
            );
            any_sat |= s
                .assertions
                .iter()
                .all(|&x| eval(&s.arena, x, &asg).unwrap() == Value::Bool(true));
        }
    }
    assert!(!any_sat, "B ⊆ A ∧ |B| ≥ 2 ∧ |A| ≤ 1 must be unsatisfiable");
}

/// `set.complement`/`set.universe`/`set.comprehension` are likewise declined.
#[test]
fn set_complement_and_comprehension_are_declined() {
    for op in [
        "(set.complement s)",
        "(set.subset x (set.comprehension ((z U)) (not (= z a)) z))",
    ] {
        let text = format!(
            "(set-logic QF_UFLIAFS)\n(declare-sort U 0)\n(declare-fun a () U)\n\
             (declare-fun s () (Set U))\n(declare-fun x () (Set U))\n(assert {op})"
        );
        assert!(
            matches!(parse_script(&text), Err(SmtError::Unsupported(_))),
            "`{op}` must be declined"
        );
    }
}

/// A non-literal element term (`(set.member (* v 7) s)`) can alias another element
/// term, so it is **declined** rather than risk an unsound per-term bit.
#[test]
fn nonliteral_set_element_is_declined() {
    let text = r"
        (set-logic QF_UFLIAFS)
        (declare-fun v () Int)
        (declare-fun s () (Set Int))
        (assert (set.member (* v 7) s))
        (check-sat)
    ";
    assert!(
        matches!(parse_script(text), Err(SmtError::Unsupported(_))),
        "non-literal set elements must be declined"
    );
}

/// A script with no sets at all is completely unaffected by the set pre-pass.
#[test]
fn no_set_usage_is_untouched() {
    let text = r"
        (set-logic QF_BV)
        (declare-fun a () (_ BitVec 4))
        (assert (= a (_ bv5 4)))
        (check-sat)
    ";
    let s = parse_script(text).unwrap();
    assert_eq!(s.assertions.len(), 1);
    assert_eq!(s.arena.sort_of(s.assertions[0]), Sort::Bool);
}

// --- bounded regex matching (`str.in_re`, ADR-0029 slice 5) ------------------

/// `str.in_re s R` over a single declared string `s`. The encoding is over `s`'s
/// packed bytes, so evaluating the asserted Bool under a concrete packed `s`
/// directly reports whether that string is in the regex language — an exact
/// oracle by construction. (`eval_string_script` ANDs the wf constraint too, so
/// only ≤12-byte strings are valid witnesses, which is the bounded fragment.)
#[test]
fn regex_to_re_and_star_and_concat_match() {
    // (str.in_re s (re.++ (str.to_re "a") (re.* (re.range "a" "z")))):
    // "a" followed by zero-or-more lowercase letters.
    let text = "(declare-fun s () String)\n\
                (assert (str.in_re s (re.++ (str.to_re \"a\") (re.* (re.range \"a\" \"z\")))))\n\
                (check-sat)\n";
    assert!(
        eval_string_script(text, pack_str(b"a")),
        "\"a\" matches (star = 0)"
    );
    assert!(
        eval_string_script(text, pack_str(b"abc")),
        "\"abc\" matches"
    );
    assert!(eval_string_script(text, pack_str(b"az")), "\"az\" matches");
    assert!(
        !eval_string_script(text, pack_str(b"b")),
        "\"b\" ≠ leading 'a'"
    );
    assert!(!eval_string_script(text, pack_str(b"a1")), "'1' ∉ [a-z]");
    assert!(
        !eval_string_script(text, pack_str(b"")),
        "empty ≠ needs leading 'a'"
    );
}

#[test]
fn regex_to_re_literal_exact_match() {
    // (str.in_re s (str.to_re "abc")) matches exactly "abc".
    let text = "(declare-fun s () String)\n\
                (assert (str.in_re s (str.to_re \"abc\")))\n(check-sat)\n";
    assert!(eval_string_script(text, pack_str(b"abc")), "exact match");
    assert!(!eval_string_script(text, pack_str(b"ab")), "prefix only");
    assert!(!eval_string_script(text, pack_str(b"abcd")), "extra char");
    assert!(!eval_string_script(text, pack_str(b"abd")), "wrong char");
}

#[test]
fn regex_union_matches_either_alternative() {
    // (str.in_re s (re.union (str.to_re "cat") (str.to_re "dog"))).
    let text = "(declare-fun s () String)\n\
                (assert (str.in_re s (re.union (str.to_re \"cat\") (str.to_re \"dog\"))))\n\
                (check-sat)\n";
    assert!(eval_string_script(text, pack_str(b"cat")), "cat ∈ union");
    assert!(eval_string_script(text, pack_str(b"dog")), "dog ∈ union");
    assert!(!eval_string_script(text, pack_str(b"cow")), "cow ∉ union");
    assert!(
        !eval_string_script(text, pack_str(b"ca")),
        "partial ∉ union"
    );
}

#[test]
fn regex_opt_matches_zero_or_one() {
    // (str.in_re s (re.++ (str.to_re "a") (re.opt (str.to_re "b")) (str.to_re "c"))):
    // "ac" or "abc".
    let text = "(declare-fun s () String)\n\
                (assert (str.in_re s (re.++ (str.to_re \"a\") (re.opt (str.to_re \"b\")) (str.to_re \"c\"))))\n\
                (check-sat)\n";
    assert!(eval_string_script(text, pack_str(b"ac")), "opt absent");
    assert!(eval_string_script(text, pack_str(b"abc")), "opt present");
    assert!(!eval_string_script(text, pack_str(b"abbc")), "opt is ≤1");
    assert!(!eval_string_script(text, pack_str(b"a")), "missing 'c'");
}

#[test]
fn regex_plus_requires_one_or_more() {
    // (str.in_re s (re.+ (str.to_re "ab"))): "ab", "abab", … but not "".
    let text = "(declare-fun s () String)\n\
                (assert (str.in_re s (re.+ (str.to_re \"ab\"))))\n(check-sat)\n";
    assert!(eval_string_script(text, pack_str(b"ab")), "one rep");
    assert!(eval_string_script(text, pack_str(b"abab")), "two reps");
    assert!(!eval_string_script(text, pack_str(b"")), "+ needs ≥1");
    assert!(
        !eval_string_script(text, pack_str(b"aba")),
        "incomplete rep"
    );
}

#[test]
fn regex_star_matches_empty() {
    // (str.in_re s (re.* (str.to_re "x"))): "", "x", "xx", …
    let text = "(declare-fun s () String)\n\
                (assert (str.in_re s (re.* (str.to_re \"x\"))))\n(check-sat)\n";
    assert!(eval_string_script(text, pack_str(b"")), "* matches empty");
    assert!(eval_string_script(text, pack_str(b"x")), "one x");
    assert!(eval_string_script(text, pack_str(b"xxx")), "many x");
    assert!(!eval_string_script(text, pack_str(b"xy")), "stray y");
}

#[test]
fn regex_allchar_all_none() {
    // re.allchar = any single char; re.all = Σ*; re.none = ∅.
    let any1 = "(declare-fun s () String)\n\
                (assert (str.in_re s re.allchar))\n(check-sat)\n";
    assert!(
        eval_string_script(any1, pack_str(b"q")),
        "one char ∈ allchar"
    );
    assert!(!eval_string_script(any1, pack_str(b"")), "empty ∉ allchar");
    assert!(
        !eval_string_script(any1, pack_str(b"qq")),
        "two chars ∉ allchar"
    );

    let all = "(declare-fun s () String)\n\
               (assert (str.in_re s re.all))\n(check-sat)\n";
    assert!(eval_string_script(all, pack_str(b"")), "empty ∈ all");
    assert!(
        eval_string_script(all, pack_str(b"hello")),
        "anything ∈ all"
    );

    let none = "(declare-fun s () String)\n\
                (assert (str.in_re s re.none))\n(check-sat)\n";
    assert!(!eval_string_script(none, pack_str(b"")), "empty ∉ none");
    assert!(!eval_string_script(none, pack_str(b"a")), "nothing ∈ none");
}

#[test]
fn regex_negated_in_re_is_complement_of_match() {
    // (not (str.in_re s (str.to_re "hi"))): true for every string except "hi".
    let text = "(declare-fun s () String)\n\
                (assert (not (str.in_re s (str.to_re \"hi\"))))\n(check-sat)\n";
    assert!(
        !eval_string_script(text, pack_str(b"hi")),
        "\"hi\" fails the negation"
    );
    assert!(
        eval_string_script(text, pack_str(b"ho")),
        "non-match passes"
    );
    assert!(eval_string_script(text, pack_str(b"")), "empty passes");
}

#[test]
fn regex_range_endpoints_and_degenerate() {
    // (re.range "0" "9"): a single digit.
    let digit = "(declare-fun s () String)\n\
                 (assert (str.in_re s (re.range \"0\" \"9\")))\n(check-sat)\n";
    assert!(eval_string_script(digit, pack_str(b"0")), "'0' in [0-9]");
    assert!(eval_string_script(digit, pack_str(b"9")), "'9' in [0-9]");
    assert!(eval_string_script(digit, pack_str(b"5")), "'5' in [0-9]");
    assert!(!eval_string_script(digit, pack_str(b"a")), "'a' ∉ [0-9]");
    assert!(
        !eval_string_script(digit, pack_str(b"")),
        "empty ∉ single-char class"
    );

    // A reversed range "9".."0" denotes ∅ (matches nothing).
    let empty = "(declare-fun s () String)\n\
                 (assert (str.in_re s (re.range \"9\" \"0\")))\n(check-sat)\n";
    assert!(
        !eval_string_script(empty, pack_str(b"5")),
        "reversed range is ∅"
    );
}

#[test]
fn regex_declined_constructs_are_clean_unsupported() {
    // A re.comp nested *inside* another construct has no single-fragment form for
    // the *bounded* NFA route (only top-level comp/diff determinize), but the
    // unbounded symbolic-derivative membership route (T-C.5, ADR-0054) handles
    // Boolean nodes natively — so this now parses OK with a membership side channel.
    let nested_comp = parse_script(
        "(declare-fun s () String)\n\
         (assert (str.in_re s (re.++ (re.comp (str.to_re \"a\")) (str.to_re \"b\"))))\n\
         (check-sat)\n",
    )
    .expect("nested comp decided by the membership route");
    assert!(nested_comp.membership_problem.is_some());
    // (_ re.loop 0 2) (indexed head): the bounded route declined it, but the
    // membership route translates native loops — parses OK with a side channel.
    let re_loop = parse_script(
        "(declare-fun s () String)\n\
         (assert (str.in_re s ((_ re.loop 0 2) (str.to_re \"a\"))))\n(check-sat)\n",
    )
    .expect("re.loop decided by the membership route");
    assert!(re_loop.membership_problem.is_some());
    // Indexed repetition over symbolic regexes still declines.
    assert!(matches!(
        parse_script(
            "(declare-fun s () String)\n(declare-fun t () String)\n\
             (assert (str.in_re s ((_ re.loop 1 2) (str.to_re t))))\n(check-sat)\n"
        ),
        Err(SmtError::Unsupported(_))
    ));
}

#[test]
fn symbolic_regex_singleton_and_empty_word_membership_replay() {
    let singleton = "(declare-const s String)
                     (declare-const t String)
                     (assert (str.in_re s (str.to_re t)))
                     (check-sat)";
    assert!(eval_string_script_vars(
        singleton,
        &[("s", b"a"), ("t", b"a")]
    ));
    assert!(!eval_string_script_vars(
        singleton,
        &[("s", b"a"), ("t", b"b")]
    ));

    for (regex, empty, nonempty) in [
        ("(re.++ (str.to_re s) (re.comp re.allchar))", true, false),
        ("(re.diff re.all (str.to_re s))", false, true),
        ("(re.inter re.all (re.+ (str.to_re s)))", true, false),
        ("(re.union (re.* (str.to_re s)) re.none)", true, true),
    ] {
        let source =
            format!("(declare-const s String)(assert (str.in_re \"\" {regex}))(check-sat)");
        assert_eq!(eval_string_script(&source, pack_str(b"")), empty, "{regex}");
        assert_eq!(
            eval_string_script(&source, pack_str(b"a")),
            nonempty,
            "{regex}"
        );
    }

    let ill_typed = "(assert (str.in_re \"\" (re.* (str.to_re 1))))(check-sat)";
    assert!(parse_script(ill_typed).is_err());
}

#[test]
fn symbolic_regex_intervals_preserve_repetition_and_shortest_matches() {
    let membership = r#"
        (declare-const s String)(declare-const t String)
        (assert (str.in_re s (re.++ (re.* (str.to_re t)) (str.to_re "b"))))
        (check-sat)"#;
    assert!(eval_string_script_vars(
        membership,
        &[("s", b"aab"), ("t", b"a")]
    ));
    assert!(eval_string_script_vars(
        membership,
        &[("s", b"b"), ("t", b"")]
    ));
    assert!(!eval_string_script_vars(
        membership,
        &[("s", b"ab"), ("t", b"b")]
    ));

    let replacement = r#"
        (declare-const s String)
        (assert (= (str.replace_re_all "ab" (re.union (str.to_re s) re.allchar) "x") "xx"))
        (check-sat)"#;
    assert!(eval_string_script(replacement, pack_str(b"ab")));
    assert!(eval_string_script(replacement, pack_str(b"")));
    let dynamic_complement = r#"
        (declare-const s String)
        (assert (= (str.replace_re_all "b" (re.comp (str.to_re s)) "a") "a"))
        (check-sat)"#;
    assert!(eval_string_script(dynamic_complement, pack_str(b"")));
    assert!(!eval_string_script(dynamic_complement, pack_str(b"b")));
}

/// The `ReDoS` corpus defines regexes through 0-ary `RegLan` aliases and finishes
/// with an existential output concatenation. The membership side channel resolves
/// the aliases even when their definitions follow the membership assertion and
/// retains the safe concatenation as a model definition.
#[test]
fn regex_membership_completes_redos_alias_and_output_definition() {
    let text = r#"
        (set-logic QF_SLIA)
        (declare-const result String)
        (declare-const attack String)
        (declare-const postfixs String)
        (declare-const prefix RegLan)
        (declare-const infix RegLan)
        (declare-const postfix RegLan)
        (assert (str.in_re attack (re.++ prefix ((_ re.loop 2 2) infix) postfix)))
        (assert (= prefix (str.to_re "p")))
        (assert (= infix (str.to_re "i")))
        (assert (= postfix (str.to_re "")))
        (assert (str.in_re postfixs postfix))
        (assert (>= (str.len postfixs) 1))
        (assert (= result (str.++ attack postfixs)))
        (check-sat)
    "#;
    let script = parse_script(text).expect("ReDoS-shaped script must reach side channels");
    let problem = script
        .membership_problem
        .expect("supported membership conjuncts must be retained");
    assert!(problem.complete, "every ReDoS conjunct is represented");
    assert_eq!(
        problem.vars.len(),
        2,
        "attack and postfixs membership constraints are retained"
    );
    assert_eq!(
        problem.definitions.len(),
        1,
        "result is constructed from attack and postfixs witnesses"
    );
}

#[test]
fn regex_membership_retains_exact_length_equalities() {
    for length_assertion in ["(= (str.len x) 6)", "(= 6 (str.len x))"] {
        let text = format!(
            "(set-logic QF_SLIA)\n\
             (declare-const x String)\n\
             (assert (str.in_re x (re.* (str.to_re \"ab\"))))\n\
             (assert {length_assertion})\n\
             (check-sat)\n"
        );
        let script = parse_script(&text).expect("exact-length membership script parses");
        let problem = script
            .membership_problem
            .expect("membership side channel is retained");
        assert!(problem.complete, "exact length equality is represented");
        assert_eq!(problem.vars.len(), 1);
        assert_eq!(problem.vars[0].membership.len_lo, 6);
        assert_eq!(problem.vars[0].membership.len_hi, Some(6));
    }
}

#[test]
fn regex_membership_retains_literal_disequalities() {
    for disequality in ["(not (= x \"ab\"))", "(not (= \"ab\" x))"] {
        let text = format!(
            "(set-logic QF_SLIA)\n\
             (declare-const x String)\n\
             (assert (str.in_re x (re.* (str.to_re \"ab\"))))\n\
             (assert {disequality})\n\
             (check-sat)\n"
        );
        let script = parse_script(&text).expect("literal-disequality membership script parses");
        let problem = script
            .membership_problem
            .expect("membership side channel is retained");
        assert!(
            problem.complete,
            "literal disequality is represented exactly"
        );
        assert_eq!(problem.vars.len(), 1);
        assert_eq!(problem.vars[0].membership.negatives.len(), 1);
    }
}

#[test]
fn regex_membership_prunes_length_impossible_literal_disequality() {
    let text = r#"
        (set-logic QF_SLIA)
        (declare-const x String)
        (assert (str.in_re x (str.to_re "abc")))
        (assert (= (str.len x) 2))
        (assert (not (= x "this exclusion is much longer than two")))
        (check-sat)
    "#;
    let script = parse_script(text).expect("redundant disequality script parses");
    let class = &script
        .membership_problem
        .expect("membership side channel")
        .vars[0];
    assert!(
        class.membership.negatives.is_empty(),
        "length-impossible singleton must not inflate the derivative product"
    );
}

#[test]
fn regex_membership_merges_transitive_variable_equalities() {
    let text = r#"
        (set-logic QF_SLIA)
        (declare-const x String)
        (declare-const y String)
        (declare-const z String)
        (assert (str.in_re x (re.union (str.to_re "a") (str.to_re "b"))))
        (assert (= x y))
        (assert (= z y))
        (assert (= (str.len z) 1))
        (assert (not (= z "b")))
        (check-sat)
    "#;
    let script = parse_script(text).expect("transitive membership aliases parse");
    let problem = script
        .membership_problem
        .expect("membership side channel is retained");
    assert!(problem.complete, "every equality-class constraint is exact");
    assert_eq!(problem.vars.len(), 1, "x, y, and z form one class");
    assert_eq!(problem.vars[0].aliases.len(), 2);
    assert_eq!(problem.vars[0].membership.positives.len(), 1);
    assert_eq!(problem.vars[0].membership.negatives.len(), 1);
    assert_eq!(problem.vars[0].membership.len_lo, 1);
    assert_eq!(problem.vars[0].membership.len_hi, Some(1));
}

#[test]
fn regex_membership_retains_to_int_comparisons() {
    for comparison in [
        "(> (str.to_int x) 2)",
        "(< 2 (str.to_int x))",
        "(<= (str.to_int x) 11)",
        "(>= 11 (str.to_int x))",
    ] {
        let text = format!(
            "(set-logic QF_SLIA)\n\
             (declare-const x String)\n\
             (assert (str.in_re x re.all))\n\
             (assert {comparison})\n\
             (check-sat)\n"
        );
        let script = parse_script(&text).expect("to_int comparison membership script parses");
        let problem = script
            .membership_problem
            .expect("membership side channel is retained");
        assert!(problem.complete, "to_int comparison is represented exactly");
        assert_eq!(problem.vars.len(), 1);
        assert_eq!(problem.vars[0].membership.positives.len(), 2);
    }
}

#[test]
fn regex_membership_retains_ground_false_with_unsupported_regex() {
    let text = r"
        (set-logic QF_SLIA)
        (declare-const x String)
        (declare-const y String)
        (assert (str.in_re x (str.to_re (str.++ x y))))
        (assert (= 0 6))
        (check-sat)
    ";
    let script = parse_script(text).expect("ground contradiction script parses");
    let problem = script
        .membership_problem
        .expect("exact false subset is retained");
    assert!(!problem.complete, "dynamic str.to_re remains unsupported");
    assert_eq!(problem.vars.len(), 1, "ground contradiction is retained");
    assert!(problem.vars[0].sym.is_none());
    assert!(!problem.vars[0].membership.accepts(&[]));
}

#[test]
fn regex_membership_retains_literal_prefix_languages() {
    for assertion in [
        "(str.prefixof \"ab\" x)",
        "(str.prefixof x \"ab\")",
        "(not (str.prefixof \"ab\" x))",
        "(not (str.prefixof x \"ab\"))",
    ] {
        let text = format!(
            "(set-logic QF_SLIA)\n\
             (declare-const x String)\n\
             (assert (str.in_re x re.all))\n\
             (assert {assertion})\n\
             (check-sat)\n"
        );
        let script = parse_script(&text).expect("literal-prefix membership parses");
        let problem = script.membership_problem.expect("membership side channel");
        assert!(problem.complete);
        assert_eq!(problem.vars.len(), 1);
    }
}

#[test]
fn regex_membership_propagates_cross_variable_length_couplings() {
    let exact_lengths = r"
        (set-logic QF_SLIA)
        (declare-const x String)
        (declare-const y String)
        (assert (str.in_re x re.all))
        (assert (str.in_re y re.all))
        (assert (= (str.len x) 3))
        (assert (= (str.len x) (str.len y)))
        (check-sat)
    ";
    let script = parse_script(exact_lengths).expect("cross-length equality parses");
    let problem = script.membership_problem.expect("membership side channel");
    assert!(problem.complete);
    assert_eq!(problem.vars.len(), 2);
    assert!(
        problem
            .vars
            .iter()
            .all(|class| { class.membership.len_lo == 3 && class.membership.len_hi == Some(3) })
    );

    let unresolved_to_int = r"
        (set-logic QF_SLIA)
        (declare-const x String)
        (declare-const y String)
        (assert (str.in_re x re.all))
        (assert (= (str.to_int x) (str.len y)))
        (check-sat)
    ";
    let script = parse_script(unresolved_to_int).expect("to_int/length equality parses");
    let problem = script.membership_problem.expect("membership side channel");
    assert!(
        !problem.complete,
        "unfixed cross-value equality is UNSAT-only"
    );
    let decimal = problem
        .vars
        .iter()
        .find(|class| class.membership.positives.len() == 2)
        .expect("decimal class has re.all plus necessary decimal language");
    assert_eq!(decimal.membership.positives.len(), 2);
}

#[test]
fn regex_membership_propagates_empty_concat_lengths() {
    let text = r#"
        (set-logic QF_SLIA)
        (declare-const x String)
        (declare-const y String)
        (assert (str.in_re x re.all))
        (assert (= "" (str.++ x y)))
        (check-sat)
    "#;
    let script = parse_script(text).expect("empty concatenation equality parses");
    let problem = script.membership_problem.expect("membership side channel");
    assert!(problem.complete);
    assert_eq!(problem.vars.len(), 2);
    assert!(
        problem
            .vars
            .iter()
            .all(|class| { class.membership.len_lo == 0 && class.membership.len_hi == Some(0) })
    );
}

#[test]
fn regex_inter_matches_intersection() {
    // (re.inter (re.* (re.range "a" "z")) (str.to_re "ab")): lowercase-only ∩ {"ab"} = {"ab"}.
    let text = "(declare-fun s () String)\n\
                (assert (str.in_re s (re.inter (re.* (re.range \"a\" \"z\")) (str.to_re \"ab\"))))\n\
                (check-sat)\n";
    assert!(eval_string_script(text, pack_str(b"ab")), "ab in both");
    assert!(
        !eval_string_script(text, pack_str(b"a")),
        "a not in the singleton ab"
    );
    assert!(
        !eval_string_script(text, pack_str(b"AB")),
        "uppercase not lowercase-class"
    );
}

#[test]
fn regex_comp_is_dfa_complement() {
    // (str.in_re s (re.comp (str.to_re "a"))): every string EXCEPT "a".
    let text = "(declare-fun s () String)\n\
                (assert (str.in_re s (re.comp (str.to_re \"a\"))))\n(check-sat)\n";
    assert!(
        eval_string_script(text, pack_str(b"x")),
        "\"x\" not in {{a}} => in comp"
    );
    assert!(
        !eval_string_script(text, pack_str(b"a")),
        "\"a\" in {{a}} => NOT in comp"
    );
    assert!(
        eval_string_script(text, pack_str(b"")),
        "\"\" not in {{a}} => in comp"
    );
    assert!(
        eval_string_script(text, pack_str(b"aa")),
        "\"aa\" not in {{a}} => in comp"
    );
    assert!(
        eval_string_script(text, pack_str(b"ab")),
        "\"ab\" not in {{a}} => in comp"
    );
}

#[test]
fn regex_comp_unsat_is_sound() {
    // s = "a" yet asserted in comp(to_re "a") is unsatisfiable over the bounded
    // model: no representable witness equals "a" and lies in the complement. Eval
    // under the lone candidate "a" is false (the conjunction can never hold).
    let text = "(declare-fun s () String)\n\
                (assert (= s \"a\"))\n\
                (assert (str.in_re s (re.comp (str.to_re \"a\"))))\n(check-sat)\n";
    assert!(parse_script(text).is_ok(), "comp constraint parses");
    assert!(
        !eval_string_script(text, pack_str(b"a")),
        "s=\"a\" and s in comp({{a}}) is contradictory"
    );
    for w in [b"x".as_slice(), b"", b"aa"] {
        assert!(
            !eval_string_script(text, pack_str(w)),
            "only candidate forced by s=\"a\" is \"a\", which fails the comp"
        );
    }
}

#[test]
fn regex_comp_of_range_complements_the_class() {
    // comp(re.range "a" "z"): everything except a single lowercase letter.
    let text = "(declare-fun s () String)\n\
                (assert (str.in_re s (re.comp (re.range \"a\" \"z\"))))\n(check-sat)\n";
    assert!(
        !eval_string_script(text, pack_str(b"a")),
        "'a' is in the class"
    );
    assert!(
        !eval_string_script(text, pack_str(b"z")),
        "'z' is in the class"
    );
    assert!(
        eval_string_script(text, pack_str(b"A")),
        "'A' not lowercase"
    );
    assert!(
        eval_string_script(text, pack_str(b"")),
        "empty not a single letter"
    );
    assert!(
        eval_string_script(text, pack_str(b"ab")),
        "two chars not a single letter"
    );
}

#[test]
fn regex_diff_is_inter_with_complement() {
    // (re.diff (re.range "a" "z") (str.to_re "a")): a single lowercase letter that
    // is NOT "a".
    let text = "(declare-fun s () String)\n\
                (assert (str.in_re s (re.diff (re.range \"a\" \"z\") (str.to_re \"a\"))))\n\
                (check-sat)\n";
    assert!(
        eval_string_script(text, pack_str(b"b")),
        "b in [a-z] minus {{a}}"
    );
    assert!(
        eval_string_script(text, pack_str(b"z")),
        "z in [a-z] minus {{a}}"
    );
    assert!(
        !eval_string_script(text, pack_str(b"a")),
        "'a' removed by diff"
    );
    assert!(!eval_string_script(text, pack_str(b"A")), "'A' ∉ [a-z]");
    assert!(
        !eval_string_script(text, pack_str(b"bc")),
        "two chars ∉ single-letter"
    );
}

#[test]
fn string_replace_re_leftmost_shortest_constant() {
    // (str.replace_re "a1b" (re.range "0" "9") "X") = "aXb": first digit replaced.
    assert!(
        eval_const_script(
            "(assert (= (str.replace_re \"a1b\" (re.range \"0\" \"9\") \"X\") \"aXb\"))\n"
        ),
        "first digit replaced"
    );
    // No match → unchanged.
    assert!(
        eval_const_script(
            "(assert (= (str.replace_re \"abc\" (re.range \"0\" \"9\") \"X\") \"abc\"))\n"
        ),
        "no digit ⇒ unchanged"
    );
    // Leftmost-SHORTEST: (re.+ "a") over "aaa" matches the shortest "a" at pos 0 →
    // "Xaa" (not the greedy "X").
    assert!(
        eval_const_script(
            "(assert (= (str.replace_re \"aaa\" (re.+ (str.to_re \"a\")) \"X\") \"Xaa\"))\n"
        ),
        "leftmost-shortest: only one 'a' consumed"
    );
    // Empty-language match (ε ∈ L): re.opt prepends at pos 0.
    assert!(
        eval_const_script(
            "(assert (= (str.replace_re \"bc\" (re.opt (str.to_re \"a\")) \"X\") \"Xbc\"))\n"
        ),
        "ε ∈ L ⇒ prepend X"
    );
}

#[test]
fn string_replace_re_all_non_empty_left_to_right() {
    // (str.replace_re_all "a1b2c" (re.range "0" "9") "X") = "aXbXc": all digits.
    assert!(
        eval_const_script(
            "(assert (= (str.replace_re_all \"a1b2c\" (re.range \"0\" \"9\") \"X\") \"aXbXc\"))\n"
        ),
        "all digits replaced"
    );
    // re.+ "a" over "aaa": shortest non-empty match is "a", consumed one at a time →
    // "XXX".
    assert!(
        eval_const_script(
            "(assert (= (str.replace_re_all \"aaa\" (re.+ (str.to_re \"a\")) \"X\") \"XXX\"))\n"
        ),
        "shortest non-empty repeated ⇒ XXX"
    );
    // ε ∈ L is NOT replaced by replace_re_all (it skips empty matches) → unchanged.
    assert!(
        eval_const_script(
            "(assert (= (str.replace_re_all \"abc\" (re.opt (str.to_re \"z\")) \"X\") \"abc\"))\n"
        ),
        "empty matches not replaced ⇒ unchanged"
    );
}

#[test]
fn string_replace_re_symbolic_string_declines() {
    // A symbolic `s` operand to str.replace_re is outside the wired ground subset:
    // a clean Unsupported, never a truncated/wrong string.
    let err = parse_script(
        "(declare-fun s () String)\n\
         (assert (= (str.replace_re s (re.range \"0\" \"9\") \"X\") \"aXb\"))\n(check-sat)\n",
    )
    .expect_err("symbolic str.replace_re declines");
    assert!(matches!(err, SmtError::Unsupported(_)), "got {err:?}");
}

#[test]
fn regex_over_bound_string_is_not_a_wrong_verdict() {
    // A regex match constraint plus a length far over the bound: parsing succeeds
    // (the encoding is over the bounded bytes), and no ≤12-byte witness satisfies a
    // forced len=13, so eval is false for every representable string — i.e. the
    // bounded model is unsat-shaped here, which the solver surfaces as `unknown`
    // (tested end-to-end in the corpus run), never a wrong `sat`/`unsat`.
    let text = "(declare-fun s () String)\n\
                (assert (str.in_re s (re.* (str.to_re \"a\"))))\n\
                (assert (= (str.len s) 13))\n(check-sat)\n";
    let script = parse_script(text).expect("over-bound regex still parses");
    // No representable (≤12-byte, wf) witness can have len 13.
    for w in [b"".as_slice(), b"a", b"aaaaaaaaaaaa"] {
        assert!(
            !eval_string_script(text, pack_str(w)),
            "len ≠ 13 for any ≤12-byte string"
        );
    }
    assert!(
        script.assertions.len() >= 2,
        "wf + in_re + len constraints present"
    );
}

#[test]
fn regex_unicode_escape_range_is_sound() {
    // (re.range "\u{0}" "\u{ff}") is any byte (code points 0..=255 are
    // representable), so `str.in_re s (re.* …)` ∧ `str.in_re s …` is sat for any
    // single character — the exact `issue1684-regex` shape. The decode must NOT
    // collapse the escaped endpoints to the empty language (which was a latent
    // wrong-unsat).
    let any = "(declare-fun s () String)\n\
               (assert (str.in_re s (re.range \"\\u{0}\" \"\\u{ff}\")))\n(check-sat)\n";
    assert!(
        eval_string_script(any, pack_str(b"x")),
        "any single byte matches"
    );
    assert!(
        eval_string_script(any, pack_str(&[0u8])),
        "the NUL byte matches"
    );
    assert!(
        !eval_string_script(any, pack_str(b"")),
        "empty ∉ single-char class"
    );
    assert!(
        !eval_string_script(any, pack_str(b"xy")),
        "two chars ∉ single-char class"
    );

    // A \uXXXX escape for a digit: (re.range "0" "9") = [0-9].
    let digit = "(declare-fun s () String)\n\
                 (assert (str.in_re s (re.range \"\\u0030\" \"\\u0039\")))\n(check-sat)\n";
    assert!(
        eval_string_script(digit, pack_str(b"5")),
        "'5' in \\u0030-\\u0039"
    );
    assert!(!eval_string_script(digit, pack_str(b"a")), "'a' ∉ digits");
}

#[test]
fn regex_out_of_byte_codepoint_declines() {
    // A code point > 255 is outside the *bounded byte model*, so the bounded route
    // declines it — but the unbounded symbolic-derivative membership route (T-C.5,
    // ADR-0054) works over the full `BitVec(18)` Unicode alphabet, so a code point
    // ≤ ALPHABET_MAX (0x2FFFF) is now translated faithfully and decided, never
    // treated as the empty language.
    let emoji = parse_script(
        "(declare-fun s () String)\n\
         (assert (str.in_re s (str.to_re \"\\u{1f600}\")))\n(check-sat)\n",
    )
    .expect("astral-plane literal decided by the membership route");
    assert!(emoji.membership_problem.is_some());
    let range = parse_script(
        "(declare-fun s () String)\n\
         (assert (str.in_re s (re.range \"\\u{100}\" \"\\u{200}\")))\n(check-sat)\n",
    )
    .expect("BMP range decided by the membership route");
    assert!(range.membership_problem.is_some());
    // A code point *above* the alphabet ceiling (> 0x2FFFF) has no faithful
    // translation, so even the membership route declines the whole channel — the
    // script stays a clean `Unsupported` rather than a silent misencoding.
    assert!(matches!(
        parse_script(
            "(declare-fun s () String)\n\
             (assert (str.in_re s (str.to_re \"\\u{30000}\")))\n(check-sat)\n"
        ),
        Err(SmtError::Unsupported(_))
    ));
}

// --- Finite fields (QF_FF) -------------------------------------------------

/// `ff.add 5 4 = 2` over `GF(7)` (9 mod 7 = 2): the constant assertion evaluates
/// true; the encoding is the canonical modular-BV residue.
#[test]
fn ff_add_mod_p() {
    let text = r"
        (set-logic QF_FF)
        (define-sort F () (_ FiniteField 7))
        (assert (= (ff.add (as ff5 F) (as ff4 F)) (as ff2 F)))
    ";
    let script = parse_script(text).unwrap();
    // No declared symbols, so no well-formedness assertion precedes the body.
    assert_eq!(script.assertions.len(), 1);
    assert_eq!(
        eval(&script.arena, script.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(true)
    );
    // A wrong sum is false: 9 mod 7 = 2, not 3.
    let bad = parse_script(
        "(set-logic QF_FF)\n(define-sort F () (_ FiniteField 7))\n\
         (assert (= (ff.add (as ff5 F) (as ff4 F)) (as ff3 F)))\n",
    )
    .unwrap();
    assert_eq!(
        eval(&bad.arena, bad.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(false)
    );
}

/// `ff.mul 5 4 = 6` over `GF(7)` (20 mod 7 = 6), using the `#fKmM` literal form.
#[test]
fn ff_mul_mod_p_literal_form() {
    let text = r"
        (set-logic QF_FF)
        (assert (= (ff.mul #f5m7 #f4m7) #f6m7))
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(
        eval(&script.arena, script.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(true)
    );
}

/// `ff.neg 3 = 4` over `GF(7)` (7 − 3 = 4), and `ff.neg 0 = 0`.
#[test]
fn ff_neg_mod_p() {
    let script = parse_script(
        "(set-logic QF_FF)\n(define-sort F () (_ FiniteField 7))\n\
         (assert (= (ff.neg (as ff3 F)) (as ff4 F)))\n\
         (assert (= (ff.neg (as ff0 F)) (as ff0 F)))\n",
    )
    .unwrap();
    for a in &script.assertions {
        assert_eq!(
            eval(&script.arena, *a, &Assignment::new()).unwrap(),
            Value::Bool(true)
        );
    }
}

/// A negative literal `#f-1m17` is the residue `16` over `GF(17)`; double negation
/// is the identity (`negneg.smt2`'s shape, here as a concrete identity).
#[test]
fn ff_negative_literal_and_double_neg() {
    let script = parse_script(
        "(set-logic QF_FF)\n\
         (assert (= #f-1m17 #f16m17))\n\
         (assert (= (ff.neg (ff.neg #f5m17)) #f5m17))\n",
    )
    .unwrap();
    for a in &script.assertions {
        assert_eq!(
            eval(&script.arena, *a, &Assignment::new()).unwrap(),
            Value::Bool(true)
        );
    }
}

/// A declared field symbol carries a `bvult var p` well-formedness constraint, and
/// a witness satisfies a field equation (`x*x = x` over `GF(17)` holds at `x = 1`,
/// the sat case of `univar_conjunction_*`). The body and the well-formedness
/// constraint both evaluate true under the witness.
#[test]
fn ff_symbol_well_formedness_and_sat_witness() {
    let text = r"
        (set-logic QF_FF)
        (declare-fun x () (_ FiniteField 17))
        (assert (= (ff.mul x x) x))
    ";
    let script = parse_script(text).unwrap();
    // The declaration emits a well-formedness assertion, then the body assert.
    assert_eq!(script.assertions.len(), 2);
    let x = script.arena.find_symbol("x").unwrap();
    // x = 1 is a witness: 1*1 = 1, and 1 < 17 (well-formed).
    let mut asg = Assignment::new();
    asg.set(x, Value::Bv { width: 5, value: 1 });
    for a in &script.assertions {
        assert_eq!(
            eval(&script.arena, *a, &asg).unwrap(),
            Value::Bool(true),
            "witness x=1 must satisfy both the body and the well-formedness constraint"
        );
    }
    // An ill-formed value (17 = the prime itself) violates the `< p` constraint:
    // the well-formedness assertion (the first one) is false.
    let mut bad = Assignment::new();
    bad.set(
        x,
        Value::Bv {
            width: 5,
            value: 17,
        },
    );
    assert_eq!(
        eval(&script.arena, script.assertions[0], &bad).unwrap(),
        Value::Bool(false)
    );
}

/// `ff.bitsum` is the positional weighted sum `Σ 2^i x_i mod p`: over `GF(3)`,
/// `bitsum(1, 2, 0) = 1 + 2·2 + 0 = 5 mod 3 = 2`.
#[test]
fn ff_bitsum_weighted_sum() {
    let script = parse_script(
        "(set-logic QF_FF)\n\
         (assert (= (ff.bitsum #f1m3 #f2m3 #f0m3) #f2m3))\n",
    )
    .unwrap();
    assert_eq!(
        eval(&script.arena, script.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(true)
    );
}

/// A finite field sort resolves to the right `BitVec` modeling width
/// (`ff_width(p) = ceil(log2 p)`): `GF(17)` → `BitVec(5)`.
#[test]
fn ff_sort_resolves_to_modeling_width() {
    let text = r"
        (set-logic QF_FF)
        (declare-fun x () (_ FiniteField 17))
        (assert (= x x))
    ";
    let mut script = parse_script(text).unwrap();
    let x = script.arena.find_symbol("x").unwrap();
    let xv = script.arena.var(x);
    assert_eq!(script.arena.sort_of(xv), Sort::BitVec(5));
}

/// A non-prime "field" modulus is invalid SMT-LIB; it declines as `Unsupported`
/// (never a wrong verdict over a bogus structure).
#[test]
fn ff_non_prime_modulus_declines() {
    assert!(matches!(
        parse_script(
            "(set-logic QF_FF)\n(declare-fun x () (_ FiniteField 15))\n\
             (assert (= x x))\n(check-sat)\n"
        ),
        Err(SmtError::Unsupported(_))
    ));
}

/// A crypto-sized (over-cap) prime modulus is declined cleanly (no heavy
/// bit-blasting), as is a modulus that overflows `u128`.
#[test]
fn ff_over_width_prime_declines() {
    // 254-bit BN254 scalar field prime — well over the bit cap.
    assert!(matches!(
        parse_script(
            "(set-logic QF_FF)\n(define-sort F () (_ FiniteField \
             21888242871839275222246405745257275088548364400416034343698204186575808495617))\n\
             (declare-fun x () F)\n(assert (= x x))\n(check-sat)\n"
        ),
        Err(SmtError::Unsupported(_))
    ));
    // A modulus that overflows u128.
    assert!(matches!(
        parse_script(
            "(set-logic QF_FF)\n(declare-fun x () (_ FiniteField \
             4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787))\n\
             (assert (= x x))\n(check-sat)\n"
        ),
        Err(SmtError::Unsupported(_))
    ));
}

/// Two distinct primes of the same modeling bit-width in one script (11 and 13,
/// both 4 bits) collide on the width→prime recovery and decline (soundly).
#[test]
fn ff_width_collision_declines() {
    assert!(matches!(
        parse_script(
            "(set-logic QF_FF)\n(declare-fun a () (_ FiniteField 11))\n\
             (declare-fun b () (_ FiniteField 13))\n(assert (= (ff.add a a) a))\n(check-sat)\n"
        ),
        Err(SmtError::Unsupported(_))
    ));
}

/// Two different small primes of distinct bit-widths in one script (3 → 2 bits,
/// 5 → 3 bits) both parse — the `combination.smt2` shape.
#[test]
fn ff_two_distinct_width_primes_parse() {
    let text = r"
        (set-logic QF_FF)
        (define-sort F3 () (_ FiniteField 3))
        (define-sort F5 () (_ FiniteField 5))
        (declare-fun a () F3)
        (declare-fun b () F5)
        (assert (= (ff.add a a) (as ff0 F3)))
        (assert (= (ff.mul b b) (as ff1 F5)))
    ";
    let mut script = parse_script(text).unwrap();
    let a = script.arena.find_symbol("a").unwrap();
    let b = script.arena.find_symbol("b").unwrap();
    let (av, bv) = (script.arena.var(a), script.arena.var(b));
    assert_eq!(script.arena.sort_of(av), Sort::BitVec(2));
    assert_eq!(script.arena.sort_of(bv), Sort::BitVec(3));
}

#[test]
fn constant_array_reduction_validates_erased_source_operands() {
    for assertion in [
        "(assert (= (select ((as const (Array Int Int)) 1) false) 1))",
        "(assert (= (select ((as const (Array Int Int)) 1) missing) 1))",
        "(assert (= (select ((as const (Array Int Bool)) 1) 0) 1))",
        "(assert (= ((as const (Array Int Int)) 1) ((as const (Array Bool Int)) 1)))",
        "(declare-const a (Array Int Int))
         (assert (= a ((as const (Array Int Int)) missing)))",
    ] {
        let source = format!("{assertion}(check-sat)");
        assert!(parse_script(&source).is_err(), "accepted {source}");
        assert!(
            axeyum_smtlib::parse_session_with_string_bound_within(&source, 12, None).is_err(),
            "session accepted {source}"
        );
    }
}

#[test]
fn constant_array_preflight_does_not_count_a_second_script() {
    use axeyum_smtlib::{IngestStatsGuard, last_ingest_stats};

    let _stats = IngestStatsGuard::enable();
    let script = parse_script(
        "(declare-const a (Array Int Int))
         (declare-const x Int)
         (assert (= a ((as const (Array Int Int)) 1)))
         (assert (= x (select a 0)))
         (check-sat)",
    )
    .unwrap();
    assert_eq!(script.assertions.len(), 1);
    assert_eq!(script.arena.symbols().count(), 1);

    let stats = last_ingest_stats();
    assert_eq!(stats.top_level_forms, 5);
    assert_eq!(stats.assertions, 1);
    assert_eq!(stats.symbols_declared, 1);
}

/// Const-array `select` over an `Int`-indexed/valued array — which axeyum cannot
/// otherwise represent — is rewritten to the array's value, so the whole formula
/// reduces to pure `Int` constraints. `all1 = (as const) 1`, `a = select(all1, i)`,
/// `a != 1` is **unsat** (the const array is `1` at every index). We oracle-check
/// the *reduction* by evaluation: the residual assertions are `(= a 1)` and
/// `(not (= a 1))`, so under `a = 1` the first holds and the second fails, and
/// under `a = 2` the first fails — there is no `a` satisfying both (unsat), and the
/// rewrite eliminated the array entirely (no `select`/array sort remains).
#[test]
fn const_array_select_reduces_int_indexed() {
    let text = r"
        (set-logic QF_ALIA)
        (declare-const all1 (Array Int Int))
        (declare-const a Int)
        (declare-const i Int)
        (assert (= all1 ((as const (Array Int Int)) 1)))
        (assert (= a (select all1 i)))
        (assert (not (= a 1)))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 2);
    assert!(script.arena.find_symbol("all1").is_none());
    let a = script.arena.find_symbol("a").unwrap();
    let mut asg = Assignment::new();
    asg.set(a, Value::Int(1));
    assert_eq!(
        eval(&script.arena, script.assertions[0], &asg).unwrap(),
        Value::Bool(true)
    );
    assert_eq!(
        eval(&script.arena, script.assertions[1], &asg).unwrap(),
        Value::Bool(false)
    );
    asg.set(a, Value::Int(2));
    assert_eq!(
        eval(&script.arena, script.assertions[0], &asg).unwrap(),
        Value::Bool(false)
    );
}

/// A **sat** const-array case (cvc5 `issue4414-2`): `c = (as const) 0`,
/// `a = select(c, b)` reduces to `a = 0`. The witness `a = 0` satisfies it.
#[test]
fn const_array_select_sat_witness() {
    let text = r"
        (set-logic QF_ALIA)
        (declare-const a Int)
        (declare-const b Int)
        (declare-const c (Array Int Int))
        (assert (= c ((as const (Array Int Int)) 0)))
        (assert (= a (select c b)))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 1);
    assert!(script.arena.find_symbol("c").is_none());
    let a = script.arena.find_symbol("a").unwrap();
    let mut asg = Assignment::new();
    asg.set(a, Value::Int(0));
    assert_eq!(
        eval(&script.arena, script.assertions[0], &asg).unwrap(),
        Value::Bool(true)
    );
}

/// A `store` over a const array reduces by read-over-write: `select(store(c,3,9), i)`
/// is `9` when `i = 3` and the const value `7` otherwise.
#[test]
fn const_array_store_read_over_write() {
    let hit = r"
        (set-logic QF_ALIA)
        (declare-const c (Array Int Int))
        (declare-const r Int)
        (assert (= c ((as const (Array Int Int)) 7)))
        (assert (= r (select (store c 3 9) 3)))
        (check-sat)
    ";
    let miss = r"
        (set-logic QF_ALIA)
        (declare-const c (Array Int Int))
        (declare-const r Int)
        (assert (= c ((as const (Array Int Int)) 7)))
        (assert (= r (select (store c 3 9) 5)))
        (check-sat)
    ";
    let s = parse_script(hit).unwrap();
    assert!(s.arena.find_symbol("c").is_none());
    let r = s.arena.find_symbol("r").unwrap();
    let mut asg = Assignment::new();
    asg.set(r, Value::Int(9));
    assert_eq!(
        eval(&s.arena, s.assertions[0], &asg).unwrap(),
        Value::Bool(true)
    );
    asg.set(r, Value::Int(7));
    assert_eq!(
        eval(&s.arena, s.assertions[0], &asg).unwrap(),
        Value::Bool(false)
    );
    let s = parse_script(miss).unwrap();
    let r = s.arena.find_symbol("r").unwrap();
    let mut asg = Assignment::new();
    asg.set(r, Value::Int(7));
    assert_eq!(
        eval(&s.arena, s.assertions[0], &asg).unwrap(),
        Value::Bool(true)
    );
    asg.set(r, Value::Int(9));
    assert_eq!(
        eval(&s.arena, s.assertions[0], &asg).unwrap(),
        Value::Bool(false)
    );
}

/// Equality of two const arrays is value equality (cvc5 `constarr2`):
/// `(= (as const A 1) (as const A 2))` reduces to `(= 1 2)` — the constant `false`,
/// an **unsat** assertion with no free variables.
#[test]
fn const_array_equality_is_value_equality() {
    let text = r"
        (set-logic QF_ALIA)
        (declare-const all1 (Array Int Int))
        (declare-const all2 (Array Int Int))
        (assert (= all1 ((as const (Array Int Int)) 1)))
        (assert (= all2 ((as const (Array Int Int)) 2)))
        (assert (= all1 all2))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 1);
    assert!(script.arena.find_symbol("all1").is_none());
    assert!(script.arena.find_symbol("all2").is_none());
    assert_eq!(
        eval(&script.arena, script.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(false)
    );

    let same = r"
        (set-logic QF_ALIA)
        (declare-const p (Array Int Int))
        (declare-const q (Array Int Int))
        (assert (= p ((as const (Array Int Int)) 5)))
        (assert (= q ((as const (Array Int Int)) 5)))
        (assert (= p q))
        (check-sat)
    ";
    let s = parse_script(same).unwrap();
    assert_eq!(
        eval(&s.arena, s.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(true)
    );
}

/// `select`/`store` over a **free** (non-const-derived) `Int`-array variable is
/// now representable in the IR. Full model-producing solving is still outside
/// this parser rewrite's const-array subset, but the front-end no longer blocks
/// the downstream array route.
#[test]
fn free_int_array_var_is_representable() {
    let text = r"
        (set-logic QF_ALIA)
        (declare-const c (Array Int Int))
        (declare-const i Int)
        (declare-const r Int)
        (assert (= r (select c i)))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    let c = script.arena.find_symbol("c").unwrap();
    assert_eq!(
        script.arena.symbol(c).1,
        Sort::Array {
            index: ArraySortKey::Int,
            element: ArraySortKey::Int,
        }
    );

    // `constarr3`: a store-chain equality connecting two *different* const arrays.
    // Neither side of `(= aa bb)` is a bare const array (both are `store`-derived),
    // so it is not reduced by the const-array pre-pass; it now remains as a real
    // Int-array formula for the downstream array solver.
    let constarr3 = r"
        (set-logic QF_ALIA)
        (declare-const all1 (Array Int Int))
        (declare-const all2 (Array Int Int))
        (declare-const aa (Array Int Int))
        (declare-const bb (Array Int Int))
        (declare-const i Int)
        (assert (= all1 ((as const (Array Int Int)) 1)))
        (assert (= aa (store all1 i 0)))
        (assert (= all2 ((as const (Array Int Int)) 2)))
        (assert (= bb (store all2 i 0)))
        (assert (= aa bb))
        (check-sat)
    ";
    assert!(parse_script(constarr3).is_ok());
}

/// cvc5's `:arrays-exp` `eqrange` extension means pointwise equality on an
/// inclusive integer interval. The front end expands small constant ranges to a
/// finite conjunction of `select` equalities, so the rest of the stack only sees
/// ordinary arrays.
#[test]
fn eqrange_expands_constant_int_range() {
    let text = r"
        (set-logic QF_AUFLIA)
        (set-option :arrays-exp true)
        (assert (eqrange
            ((as const (Array Int Int)) 4)
            (store ((as const (Array Int Int)) 4) 3 9)
            0
            2))
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 1);
    assert_eq!(
        eval(&script.arena, script.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(true)
    );

    let miss = r"
        (set-logic QF_AUFLIA)
        (set-option :arrays-exp true)
        (assert (eqrange
            ((as const (Array Int Int)) 4)
            (store ((as const (Array Int Int)) 4) 3 9)
            0
            3))
    ";
    let script = parse_script(miss).unwrap();
    assert_eq!(
        eval(&script.arena, script.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(false)
    );
}

/// A recursive self-store equality `a = store(...store(a,k,v)...)` is exactly the
/// finite set of point constraints at the concrete written indices. This avoids
/// manufacturing an extensional array equality for cvc5 regression shapes such
/// as `eqrange3`.
#[test]
fn int_array_self_store_equality_reduces_to_point_constraints() {
    let text = r"
        (set-logic QF_AUFLIA)
        (declare-const a (Array Int Int))
        (assert (= a (store (store a 0 7) 1 8)))
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 1);
    let a = script.arena.find_symbol("a").unwrap();

    let good = GenericArrayValue::constant(ArraySortKey::Int, ArraySortKey::Int, Value::Int(0))
        .store(Value::Int(0), Value::Int(7))
        .store(Value::Int(1), Value::Int(8));
    let mut asg = Assignment::new();
    asg.set(a, Value::GenericArray(good));
    assert_eq!(
        eval(&script.arena, script.assertions[0], &asg).unwrap(),
        Value::Bool(true)
    );

    let bad = GenericArrayValue::constant(ArraySortKey::Int, ArraySortKey::Int, Value::Int(0))
        .store(Value::Int(0), Value::Int(7))
        .store(Value::Int(1), Value::Int(9));
    asg.set(a, Value::GenericArray(bad));
    assert_eq!(
        eval(&script.arena, script.assertions[0], &asg).unwrap(),
        Value::Bool(false)
    );
}

/// The rewrite is **sort-agnostic**: an `(Array Int Bool)` const array reduces
/// its `select` to the `Bool` value without requiring an array model.
#[test]
fn const_array_int_bool_sort_agnostic() {
    let text = r"
        (set-logic QF_ALIA)
        (declare-const c (Array Int Bool))
        (declare-const p Bool)
        (declare-const i Int)
        (assert (= c ((as const (Array Int Bool)) true)))
        (assert (= p (select c i)))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert!(script.arena.find_symbol("c").is_none());
    let p = script.arena.find_symbol("p").unwrap();
    let mut asg = Assignment::new();
    asg.set(p, Value::Bool(true));
    assert_eq!(
        eval(&script.arena, script.assertions[0], &asg).unwrap(),
        Value::Bool(true)
    );
    asg.set(p, Value::Bool(false));
    assert_eq!(
        eval(&script.arena, script.assertions[0], &asg).unwrap(),
        Value::Bool(false)
    );
}

/// A script with **no** `as const` form is untouched by the const-array pass (the
/// fast-path no-op): a plain `QF_BV` formula is parsed and evaluated as before.
#[test]
fn const_array_pass_is_noop_without_as_const() {
    let text = r"
        (set-logic QF_BV)
        (declare-const x (_ BitVec 8))
        (assert (= (bvadd x #x01) #x02))
        (check-sat)
    ";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 1);
    let x = script.arena.find_symbol("x").unwrap();
    let mut asg = Assignment::new();
    asg.set(x, Value::Bv { width: 8, value: 1 });
    assert_eq!(
        eval(&script.arena, script.assertions[0], &asg).unwrap(),
        Value::Bool(true)
    );
}

/// A.1c writer check: the first-class sequence ops built via the `axeyum-ir`
/// arena builders (`Op::SeqLen`/`SeqUnit`/`SeqConcat`) render with the general
/// `seq.*` SMT-LIB names — not the `str.*` aliases the A.1b sweep left behind.
///
/// These `Op::Seq*` nodes are produced only by the arena builders; the bounded
/// SMT-LIB string/sequence encoder (ADR-0029) lowers `str.*`/`seq.*` to BV ops
/// and never constructs them, so this writer-name choice touches only the
/// first-class path and cannot alter any bounded output.
#[test]
fn writer_renders_first_class_seq_ops_with_seq_names() {
    use axeyum_ir::TermArena;

    let mut a = TermArena::new();
    let x = a.bv_var("x", 8).unwrap();
    let y = a.bv_var("y", 8).unwrap();
    // (seq.++ (seq.unit x) (seq.unit y)) : (Seq (_ BitVec 8))
    let ux = a.seq_unit(x).unwrap();
    let uy = a.seq_unit(y).unwrap();
    let cat = a.seq_concat(ux, uy).unwrap();
    assert_eq!(a.sort_of(cat), Sort::Seq(ArraySortKey::BitVec(8)));
    // (= (seq.len (seq.++ (seq.unit x) (seq.unit y))) 2) : a Bool assertion.
    let len = a.seq_len(cat).unwrap();
    assert_eq!(a.sort_of(len), Sort::Int);
    let two = a.int_const(2);
    let f = a.eq(len, two).unwrap();

    let rendered = write_script(&a, &[f]);
    assert!(
        rendered.contains("seq.len"),
        "Op::SeqLen must render as seq.len; got:\n{rendered}"
    );
    assert!(
        rendered.contains("seq.++"),
        "Op::SeqConcat must render as seq.++; got:\n{rendered}"
    );
    assert!(
        rendered.contains("seq.unit"),
        "Op::SeqUnit must render as seq.unit; got:\n{rendered}"
    );
    // The `str.*` aliases must be gone (they collide with the bounded encoder's
    // owned names on re-parse).
    assert!(
        !rendered.contains("str.len") && !rendered.contains("str.++"),
        "first-class seq ops must not render with str.* aliases; got:\n{rendered}"
    );
}

/// No-regression guard for A.1c: the mature bounded encoders still own the
/// `String`/`(Seq E)` sorts and the `str.*`/`seq.*` names, resolving them to the
/// packed bit-vector representation (ADR-0029). A.1c must not re-route these to
/// the first-class `Sort::Seq` path (that is A.2's job, once `len`↔LIA can decide
/// it); this test fails loudly if that boundary is crossed.
#[test]
fn bounded_string_and_seq_sorts_stay_packed_bv() {
    // `String` remains the bounded packed bit-vector, not `Sort::Seq`.
    let s = parse_script("(declare-fun w () String)\n(assert (= (str.len w) 0))\n(check-sat)\n")
        .expect("bounded String/str.len still parses");
    let w = s.arena.find_symbol("w").expect("declared string symbol");
    let (_, sort) = s.arena.symbol(w);
    assert!(
        matches!(sort, Sort::BitVec(_)),
        "String must stay a bounded BitVec, got {sort:?}"
    );

    // `(Seq Int)` remains the bounded packed bit-vector encoder, not `Sort::Seq`.
    let s = parse_script("(declare-fun q () (Seq Int))\n(assert (= (seq.len q) 0))\n(check-sat)\n")
        .expect("bounded (Seq Int)/seq.len still parses");
    let q = s.arena.find_symbol("q").expect("declared seq symbol");
    let (_, sort) = s.arena.symbol(q);
    assert!(
        matches!(sort, Sort::BitVec(_)),
        "(Seq Int) must stay the bounded BitVec encoder, got {sort:?}"
    );
}

#[test]
fn solvable_flat_view_is_none_for_word_first_fallback() {
    // A construct the bounded encoder cannot take makes it decline the whole
    // script, so it parses through the word-first fallback: the flat view is
    // empty and MUST NOT be solved directly (that is a vacuous `sat`).
    //
    // This used to use `re.loop`, which the regex parser now supports natively —
    // so it no longer triggers the fallback and no longer exercises this
    // invariant. The vehicle must be something the bounded encoder declines on
    // *capacity* while the word-only reparse still succeeds; a string literal
    // past the bounded length cap is exactly that. (A hard-unsupported operator
    // like `str.replace_re` is not usable here: it fails the word-only reparse
    // too, so the whole parse errors instead of falling back.)
    let fallback = format!(
        "(set-logic QF_S)\n\
         (declare-const s0 String)\n\
         (assert (= s0 \"{}\"))\n\
         (check-sat)",
        "a".repeat(300) // over STRING_LITERAL_MAX_LEN (256 bytes)
    );
    let script = parse_script(&fallback).unwrap();
    assert!(
        script.word_only_fallback.is_some(),
        "a bounded-unsupported script should take the word-first fallback"
    );
    assert!(
        script.solvable_flat_view().is_none(),
        "a word-first-fallback script has no solvable flat view"
    );

    // An ordinary QF_BV script has a solvable flat view.
    let ordinary = "(set-logic QF_BV)\n\
                    (declare-const x (_ BitVec 8))\n\
                    (assert (= x #x00))\n\
                    (check-sat)";
    let script = parse_script(ordinary).unwrap();
    assert!(script.word_only_fallback.is_none());
    assert_eq!(
        script.solvable_flat_view(),
        Some(script.assertions.as_slice())
    );
}

/// INVARIANT B (structural guard): the "safe by construction" flat-view accessor for
/// fixed-text consumers returns the assertions for an ordinary script.
#[test]
fn checked_flat_view_returns_assertions_for_ordinary_script() {
    let ordinary = "(set-logic QF_BV)\n\
                    (declare-const x (_ BitVec 8))\n\
                    (assert (= x #x00))\n\
                    (check-sat)";
    let script = parse_script(ordinary).unwrap();
    assert!(script.word_only_fallback.is_none());
    assert_eq!(script.checked_flat_view(), script.assertions.as_slice());
}

/// INVARIANT B (structural guard, the trip test): `checked_flat_view()` on a
/// word-first-fallback script MUST fire the debug-time guard rather than hand back an
/// empty flat view that solves to a vacuous `sat` (the `f5b00c72` P0 class). Gated on
/// `debug_assertions` because the guard is a `debug_assert!` (a release build elides
/// it — the safe consumers are all fixed non-string text, so the guard is a
/// test/debug-build tripwire, not a runtime cost).
#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "word-first-fallback script")]
fn checked_flat_view_trips_the_guard_on_word_first_fallback() {
    let fallback = format!(
        "(set-logic QF_S)\n\
         (declare-const s0 String)\n\
         (assert (= s0 \"{}\"))\n\
         (check-sat)",
        "a".repeat(300) // over STRING_LITERAL_MAX_LEN (256 bytes)
    );
    let script = parse_script(&fallback).unwrap();
    assert!(script.word_only_fallback.is_some());
    // This access must panic: a fallback script has no solvable flat view.
    let _ = script.checked_flat_view();
}

/// `(_ bv<decimal> <width>)` with a decimal value WIDER than `u128`.
///
/// The parser used to do `num.parse::<u128>()` inside a let-chain: on overflow
/// the chain silently fell through to the `Unsupported` arm and the whole file
/// became a parse error. Three public `QF_BV` benchmarks (the `dualexecution*`
/// family, widths 156 and 272) are exactly this shape, so the wide path must
/// build the literal — not reject the file.
#[test]
fn wide_decimal_bv_literals_parse_and_evaluate() {
    // 0xfffffbffbffbffbffbffbffbffbffbffbfe3ffa, 156 bits — from
    // `dualexecution_affine.t1.i12.955644ef.smt2`.
    let text = "\
        (set-logic QF_BV)\n\
        (declare-const x (_ BitVec 156))\n\
        (assert (= x (_ bv91343830549791739073324302986679021916909355002 156)))\n\
        (check-sat)";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 1);
    // The literal must denote exactly the hex spelling of the same number.
    let hex = "\
        (set-logic QF_BV)\n\
        (declare-const x (_ BitVec 156))\n\
        (assert (= x #xfffffbffbffbffbffbffbffbffbffbffbfe3ffa))\n\
        (check-sat)";
    assert_eq!(
        write_script(&script.arena, &script.assertions),
        {
            let h = parse_script(hex).unwrap();
            write_script(&h.arena, &h.assertions)
        },
        "the decimal and hex spellings of the same 156-bit value must intern identically"
    );
}

/// A wide decimal literal at a width `≤ 128` still lands on the narrow
/// representation, and one that does not fit its declared width is rejected
/// exactly as the `u128` path rejects `(_ bv256 8)`.
#[test]
fn wide_decimal_bv_literals_respect_the_declared_width() {
    // 2^128 exactly: fits 129 bits, not 128.
    let fits = "\
        (set-logic QF_BV)\n\
        (declare-const x (_ BitVec 129))\n\
        (assert (= x (_ bv340282366920938463463374607431768211456 129)))\n\
        (check-sat)";
    assert!(parse_script(fits).is_ok());
    let overflows = "\
        (set-logic QF_BV)\n\
        (declare-const x (_ BitVec 128))\n\
        (assert (= x (_ bv340282366920938463463374607431768211456 128)))\n\
        (check-sat)";
    assert!(
        matches!(parse_script(overflows), Err(SmtError::Syntax(_))),
        "a literal wider than its declared width must be a syntax error, not a silent wrap"
    );
    // A wide decimal that happens to fit a narrow width parses on the u128 path
    // and denotes the same value as the equivalent hex literal.
    let narrow = "\
        (set-logic QF_BV)\n\
        (declare-const x (_ BitVec 130))\n\
        (assert (= x (_ bv00000000000000000000000000000000000000255 130)))\n\
        (check-sat)";
    let script = parse_script(narrow).unwrap();
    assert_eq!(script.assertions.len(), 1);
}

/// `#x` / `#b` literals WIDER than 128 bits.
///
/// Same class as the decimal hole: `u128::from_str_radix` caps at 32 hex / 128
/// binary digits, so a wider literal — whose width is its own length, and which
/// therefore always fits exactly — was reported as a bad literal.
#[test]
fn wide_hex_and_binary_literals_parse_at_their_own_width() {
    // 160 bits = 40 hex digits.
    let hex = "\
        (set-logic QF_BV)\n\
        (declare-const x (_ BitVec 160))\n\
        (assert (= x #x00000000000000000000000000000000ffffffff))\n\
        (assert (distinct x #x0000000000000000000000000000000100000000))\n\
        (check-sat)";
    let script = parse_script(hex).unwrap();
    assert_eq!(script.assertions.len(), 2);
    // 160 bits as binary must denote the SAME value as the hex spelling.
    let bin_digits = format!("{}{}", "0".repeat(128), "1".repeat(32));
    let bin = format!(
        "(set-logic QF_BV)\n\
         (declare-const x (_ BitVec 160))\n\
         (assert (= x #b{bin_digits}))\n\
         (check-sat)"
    );
    let from_bin = parse_script(&bin).unwrap();
    let hex_one = "\
        (set-logic QF_BV)\n\
        (declare-const x (_ BitVec 160))\n\
        (assert (= x #x00000000000000000000000000000000ffffffff))\n\
        (check-sat)";
    let from_hex = parse_script(hex_one).unwrap();
    assert_eq!(
        write_script(&from_bin.arena, &from_bin.assertions),
        write_script(&from_hex.arena, &from_hex.assertions),
        "the 160-bit binary and hex spellings of the same value must agree"
    );
    // A malformed wide literal is still a syntax error, not a silent value.
    let bad = "\
        (set-logic QF_BV)\n\
        (declare-const x (_ BitVec 160))\n\
        (assert (= x #x0000000000000000000000000000000gffffffff))\n\
        (check-sat)";
    assert!(matches!(parse_script(bad), Err(SmtError::Syntax(_))));
}

/// A packed bounded-string value round-trips back to its bytes.
///
/// Pins the conformance defect measured 2026-08-02: `(get-value (x))` on a
/// `(declare-fun x () String)` returned `Bv { width: 100, value: 271378 }`
/// instead of `"AB"`, because ADR-0029 packs a String into a bit-vector and
/// nothing decoded it on the way out.
#[test]
fn packed_string_values_round_trip_to_bytes() {
    // The default layout: max length 12, 4 length bits + 96 content bits.
    let width = 100;
    assert_eq!(axeyum_smtlib::packed_string_max_len(width), Some(12));
    // "AB" = len 2, then 'A' (65) then 'B' (66), LSB-first above the length.
    #[allow(clippy::decimal_bitwise_operands)] // ASCII code points, kept decimal for readability
    let packed = 2u128 | ((65u128 | (66u128 << 8)) << 4);
    assert_eq!(
        axeyum_smtlib::decode_packed_string(width, packed).as_deref(),
        Some(b"AB".as_slice())
    );
    // The empty string is a length of zero, whatever the content bits hold.
    assert_eq!(
        axeyum_smtlib::decode_packed_string(width, 0).as_deref(),
        Some(b"".as_slice())
    );
    // A width that is not a packed-string total is not a packed string.
    assert_eq!(axeyum_smtlib::decode_packed_string(99, 0), None);
    // A length field above the layout's maximum is malformed, not a short string.
    assert_eq!(axeyum_smtlib::decode_packed_string(width, 13), None);
}

/// A declared `String` is recorded in the registry, so the export path can tell
/// it apart from a genuine bit-vector of the same width.
///
/// Without this, `(get-value (x))` on a `String` returns the raw packing —
/// measured 2026-08-02 as `Bv { width: 100, value: 271378 }` for `"AB"` — and
/// the only alternative is decoding every 100-bit bit-vector, which would turn
/// a representation bug into a wrong model.
#[test]
fn declared_string_symbols_are_recorded_for_model_export() {
    let script = axeyum_smtlib::parse_script(
        "(set-logic QF_SLIA)\n(declare-fun x () String)\n(declare-fun b () (_ BitVec 100))\n(assert (= x \"AB\"))\n(check-sat)\n",
    )
    .expect("parses");
    let x = script.arena.find_symbol("x").expect("x is declared");
    let b = script.arena.find_symbol("b").expect("b is declared");
    let recorded: Vec<_> = script.declared_strings.iter().map(|&(s, _)| s).collect();
    assert!(
        recorded.contains(&x),
        "the declared String must be recorded"
    );
    assert!(
        !recorded.contains(&b),
        "a genuine bit-vector of the same width must NOT be recorded"
    );
    // The recorded max length must be the one its packing was sized for, so the
    // decoder reads the right number of content bytes.
    let (_, max_len) = script
        .declared_strings
        .iter()
        .find(|&&(s, _)| s == x)
        .expect("x recorded");
    assert_eq!(
        axeyum_smtlib::packed_string_max_len(100),
        Some(*max_len),
        "the registry's max length must match the packed width"
    );
}

/// An ingest deadline that has ALREADY passed must decline, not parse.
///
/// The regression this pins: the parser polled no clock at all, so a 24 s budget
/// produced measured 39.9 s / 49.4 s / 66 s runs and the harness killed the
/// process mid-parse. A kill is strictly worse than a decline — `unknown` is a
/// first-class result and an abort is not.
#[test]
fn an_expired_ingest_deadline_declines_instead_of_parsing() {
    let script =
        "(set-logic QF_BV)\n(declare-fun x () (_ BitVec 8))\n(assert (= x #x01))\n(check-sat)\n";
    let expired = std::time::Instant::now()
        .checked_sub(std::time::Duration::from_secs(1))
        .expect("monotonic clock is at least 1s past boot");
    match axeyum_smtlib::parse_script_within(script, Some(expired)) {
        Err(axeyum_smtlib::SmtError::DeadlineExceeded(phase)) => {
            assert!(!phase.is_empty(), "the declining phase must be named");
        }
        other => panic!("expected DeadlineExceeded, got {other:?}"),
    }
}

/// `deadline = None` must be byte-identical to the deadline-free entry, and a
/// deadline far in the future must not perturb an ordinary parse.
#[test]
fn an_unexpired_ingest_deadline_parses_identically() {
    let script =
        "(set-logic QF_BV)\n(declare-fun x () (_ BitVec 8))\n(assert (= x #x01))\n(check-sat)\n";
    let baseline = axeyum_smtlib::parse_script(script).expect("baseline parses");
    let none = axeyum_smtlib::parse_script_within(script, None).expect("None parses");
    let far = axeyum_smtlib::parse_script_within(
        script,
        Some(std::time::Instant::now() + std::time::Duration::from_secs(3600)),
    )
    .expect("a far deadline parses");
    assert_eq!(baseline.assertions.len(), none.assertions.len());
    assert_eq!(baseline.assertions.len(), far.assertions.len());
    assert_eq!(baseline.logic, far.logic);
}

// ---------------------------------------------------------------------------
// User-supplied quantifier triggers (SMT-LIB `:pattern`).
//
// Before this, `:pattern` was parsed and dropped. These tests pin the parse →
// IR half of threading it through: what is recorded, what is declined, and the
// one distinction the recording could plausibly fail to express (two
// syntactically identical quantifiers annotated differently).
// ---------------------------------------------------------------------------

/// Root function name of a recorded trigger term, or `None` when it is not an
/// uninterpreted application.
fn trigger_root(arena: &axeyum_ir::TermArena, term: axeyum_ir::TermId) -> Option<String> {
    match arena.node(term) {
        axeyum_ir::TermNode::App {
            op: axeyum_ir::Op::Apply(func),
            ..
        } => Some(arena.function(*func).0.to_owned()),
        _ => None,
    }
}

const TRIGGER_PRELUDE: &str = r"
    (set-logic UF)
    (declare-sort U 0)
    (declare-fun f (U) U)
    (declare-fun g (U) U)
    (declare-fun h (U U) U)
    (declare-const a U)
";

#[test]
fn single_pattern_is_recorded_against_the_quantifier_term() {
    let text = format!(
        "{TRIGGER_PRELUDE}
         (assert (forall ((x U)) (! (= (f x) a) :pattern ((g x)))))
         (check-sat)"
    );
    let script = parse_script(&text).unwrap();
    let groups = script
        .arena
        .quantifier_patterns(script.assertions[0])
        .expect("annotation recorded");
    assert_eq!(groups.len(), 1, "one alternative");
    assert_eq!(groups[0].len(), 1, "one term in the alternative");
    assert_eq!(
        trigger_root(&script.arena, groups[0][0]).as_deref(),
        Some("g"),
        "the USER's trigger, not the body's own `f x`"
    );
}

#[test]
fn a_multi_pattern_records_every_term_in_one_alternative() {
    let text = format!(
        "{TRIGGER_PRELUDE}
         (assert (forall ((x U) (y U)) (! (= (h x y) a) :pattern ((f x) (g y)))))
         (check-sat)"
    );
    let script = parse_script(&text).unwrap();
    let groups = script
        .arena
        .quantifier_patterns(script.assertions[0])
        .expect("annotation recorded");
    assert_eq!(groups.len(), 1);
    let roots: Vec<Option<String>> = groups[0]
        .iter()
        .map(|&t| trigger_root(&script.arena, t))
        .collect();
    assert_eq!(
        roots,
        vec![Some("f".to_owned()), Some("g".to_owned())],
        "both terms of the multi-pattern, in source order"
    );
}

#[test]
fn two_pattern_attributes_record_two_alternatives() {
    let text = format!(
        "{TRIGGER_PRELUDE}
         (assert (forall ((x U)) (! (= (f x) a) :pattern ((f x)) :pattern ((g x)))))
         (check-sat)"
    );
    let script = parse_script(&text).unwrap();
    let groups = script
        .arena
        .quantifier_patterns(script.assertions[0])
        .expect("annotation recorded");
    assert_eq!(
        groups.len(),
        2,
        "alternatives, not one merged multi-pattern"
    );
    assert_eq!(
        trigger_root(&script.arena, groups[0][0]).as_deref(),
        Some("f")
    );
    assert_eq!(
        trigger_root(&script.arena, groups[1][0]).as_deref(),
        Some("g")
    );
}

#[test]
fn an_unbuildable_pattern_is_declined_and_does_not_fail_the_parse() {
    // `(+ x 1)` is an interpreted application; the e-matcher indexes patterns
    // by an uninterpreted root, so this is declined. The parse must still
    // succeed — dropping the annotation is exactly the old behaviour, and an
    // annotation must never turn a parsable file into an error.
    let text = "
        (set-logic UFLIA)
        (declare-fun p (Int) Bool)
        (assert (forall ((x Int)) (! (p x) :pattern ((+ x 1)))))
        (check-sat)";
    let script = parse_script(text).unwrap();
    assert_eq!(script.assertions.len(), 1);
    assert!(
        script
            .arena
            .quantifier_patterns(script.assertions[0])
            .is_none(),
        "declined, not partially recorded"
    );
}

#[test]
fn one_unbuildable_term_declines_its_whole_multi_pattern() {
    let text = "
        (set-logic UFLIA)
        (declare-fun p (Int Int) Bool)
        (declare-fun q (Int) Int)
        (assert (forall ((x Int) (y Int)) (! (p x y) :pattern ((q x) (+ y 1)))))
        (check-sat)";
    let script = parse_script(text).unwrap();
    assert!(
        script
            .arena
            .quantifier_patterns(script.assertions[0])
            .is_none(),
        "a multi-pattern is all-or-nothing: keeping only `q x` would bind y to \
         nothing and starve the quantifier"
    );
}

#[test]
fn a_trigger_nested_past_the_depth_ceiling_is_declined() {
    // `build_trigger_term` is recursive — the frame machine is not usable for
    // triggers, because a queued evaluation propagates its error with `?` and an
    // annotation must never fail a parse that succeeds today. So the recursion
    // needs its own ceiling, and the ceiling needs a test: without one it is a
    // guard that has never been shown to fire.
    let build = |depth: usize| {
        let mut term = "x".to_owned();
        for _ in 0..depth {
            term = format!("(f {term})");
        }
        let text = format!(
            "{TRIGGER_PRELUDE}
             (assert (forall ((x U)) (! (= (f x) a) :pattern ({term}))))
             (check-sat)"
        );
        let script = parse_script(&text).unwrap();
        script
            .arena
            .quantifier_patterns(script.assertions[0])
            .is_some()
    };
    assert!(build(4), "an ordinary nested trigger builds");
    assert!(
        !build(64),
        "past the ceiling it is declined, like any other unbuildable pattern"
    );
}

#[test]
fn a_bare_variable_pattern_is_declined() {
    let text = format!(
        "{TRIGGER_PRELUDE}
         (assert (forall ((x U)) (! (= (f x) a) :pattern (x))))
         (check-sat)"
    );
    let script = parse_script(&text).unwrap();
    assert!(
        script
            .arena
            .quantifier_patterns(script.assertions[0])
            .is_none(),
        "a variable has no root symbol to index by and would match everything"
    );
}

#[test]
fn an_unannotated_quantifier_records_nothing() {
    let text = format!(
        "{TRIGGER_PRELUDE}
         (assert (forall ((x U)) (= (f x) a)))
         (check-sat)"
    );
    let script = parse_script(&text).unwrap();
    assert!(
        script
            .arena
            .quantifier_patterns(script.assertions[0])
            .is_none()
    );
}

#[test]
fn a_pattern_may_mention_an_outer_binders_variable() {
    let text = format!(
        "{TRIGGER_PRELUDE}
         (assert (forall ((x U)) (forall ((y U)) (! (= (h x y) a) :pattern ((h x y))))))
         (check-sat)"
    );
    let script = parse_script(&text).unwrap();
    // The annotation sits on the INNER binder, so it is recorded against the
    // inner quantifier term, not the asserted outer one.
    let inner = match script.arena.node(script.assertions[0]) {
        axeyum_ir::TermNode::App { args, .. } => args[0],
        node => panic!("outer forall expected, got {node:?}"),
    };
    let groups = script
        .arena
        .quantifier_patterns(inner)
        .expect("inner annotation recorded");
    assert_eq!(groups[0].len(), 1);
    assert_eq!(
        trigger_root(&script.arena, groups[0][0]).as_deref(),
        Some("h")
    );
}

#[test]
fn identical_quantifiers_with_different_triggers_stay_distinguishable() {
    // The hazard a side table keyed by `TermId` invites: the arena is
    // hash-consed, so if two syntactically identical `forall`s interned to ONE
    // term, one annotation would silently overwrite the other. They do not,
    // because every binder occurrence mints a fresh symbol — this test is what
    // makes that load-bearing property visible instead of assumed.
    let text = format!(
        "{TRIGGER_PRELUDE}
         (assert (forall ((x U)) (! (= (f x) a) :pattern ((f x)))))
         (assert (forall ((x U)) (! (= (f x) a) :pattern ((g x)))))
         (check-sat)"
    );
    let script = parse_script(&text).unwrap();
    assert_ne!(
        script.assertions[0], script.assertions[1],
        "identical source quantifiers must not intern to one term"
    );
    let first = script
        .arena
        .quantifier_patterns(script.assertions[0])
        .unwrap();
    let second = script
        .arena
        .quantifier_patterns(script.assertions[1])
        .unwrap();
    assert_eq!(
        trigger_root(&script.arena, first[0][0]).as_deref(),
        Some("f")
    );
    assert_eq!(
        trigger_root(&script.arena, second[0][0]).as_deref(),
        Some("g")
    );
}

#[test]
fn an_annotation_does_not_change_the_formula() {
    // A trigger is a hint. `(! B :pattern (p))` and `B` denote the same thing,
    // and the recording must not perturb the term that is built.
    let bare = format!(
        "{TRIGGER_PRELUDE}
         (assert (forall ((x U)) (= (f x) a)))
         (check-sat)"
    );
    let annotated = format!(
        "{TRIGGER_PRELUDE}
         (assert (forall ((x U)) (! (= (f x) a) :pattern ((g x)))))
         (check-sat)"
    );
    let bare = parse_script(&bare).unwrap();
    let annotated = parse_script(&annotated).unwrap();
    assert_eq!(
        axeyum_ir::render(&bare.arena, bare.assertions[0]),
        axeyum_ir::render(&annotated.arena, annotated.assertions[0]),
        "same formula with and without the annotation"
    );
    // Not the same *TermId*, and that is expected rather than a defect: the
    // trigger `g x` is interned before the body, so it takes an earlier dense
    // id. Ids are arena-local and never compared across arenas; the formula is
    // what must agree.
    assert!(
        annotated
            .arena
            .quantifier_patterns(annotated.assertions[0])
            .is_some()
            && bare.arena.quantifier_patterns(bare.assertions[0]).is_none(),
        "the only difference is the hint channel"
    );
}

// ----- integer literals wider than `i128` (ADR-1702 slice 2) --------------
//
// The front door used to decline these with `SmtError::Unsupported`, which kept
// 26 of the 200 QF_UFLIA competition files (EVM `uint256` bounds) from reaching
// the solver at all. These tests pin the admission AND its boundary: nothing
// that parsed before changes representation, so no existing verdict can move.

/// `2^256`, the magnitude the Certora `QF_UFLIA` family carries.
const EVM_WORD: &str =
    "115792089237316195423570985008687907853269984665640564039457584007913129639936";

#[test]
fn an_integer_literal_wider_than_i128_parses() {
    let script = parse_script(&format!(
        "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (> x {EVM_WORD}))\n(check-sat)\n"
    ))
    .expect("a 2^256 literal is a well-formed numeral, not a parse error");
    assert_eq!(script.assertions.len(), 1);
    let arena = &script.arena;
    let TermNode::App { args, .. } = arena.node(script.assertions[0]) else {
        panic!("expected a comparison application");
    };
    match arena.node(args[1]) {
        TermNode::WideIntConst(value) => {
            assert_eq!(value.to_string(), EVM_WORD);
            assert_eq!(value.bits(), 257);
        }
        other => panic!("expected a wide integer constant, got {other:?}"),
    }
    assert_eq!(arena.sort_of(args[1]), Sort::Int);
}

/// The boundary, in both directions. `i128::MAX` must stay a narrow node —
/// otherwise every previously-parsed benchmark silently changes representation
/// and the claim "no existing verdict can move" is false.
#[test]
fn the_i128_boundary_decides_which_node_a_numeral_becomes() {
    let script = parse_script(
        "(set-logic QF_LIA)\n(declare-const x Int)\n\
         (assert (> x 170141183460469231731687303715884105727))\n\
         (assert (> x 170141183460469231731687303715884105728))\n\
         (assert (> x 0))\n(check-sat)\n",
    )
    .expect("both sides of the boundary parse");
    let arena = &script.arena;
    let constant_of = |assertion| {
        let TermNode::App { args, .. } = arena.node(assertion) else {
            panic!("expected a comparison application");
        };
        arena.node(args[1])
    };
    assert!(matches!(
        constant_of(script.assertions[0]),
        TermNode::IntConst(i128::MAX)
    ));
    assert!(matches!(
        constant_of(script.assertions[1]),
        TermNode::WideIntConst(_)
    ));
    assert!(matches!(
        constant_of(script.assertions[2]),
        TermNode::IntConst(0)
    ));
}

/// Round-trip: the writer renders the full numeral and re-parsing it yields the
/// SAME interned node, which is what the canonicality invariant buys.
#[test]
fn a_wide_integer_literal_round_trips_through_the_writer() {
    let source = format!(
        "(set-logic QF_LIA)\n(declare-const x Int)\n\
         (assert (= x (- {EVM_WORD})))\n(check-sat)\n"
    );
    let first = parse_script(&source).expect("parses");
    let text = write_script(&first.arena, &first.assertions);
    assert!(
        text.contains(EVM_WORD),
        "the writer must emit the full numeral, not a narrowed one: {text}"
    );
    let second = parse_script(&text).expect("the written script re-parses");
    assert_eq!(
        write_script(&second.arena, &second.assertions),
        text,
        "writing is idempotent, so the second parse built the same term"
    );
}

/// Exactness end to end: the evaluator computes on the parsed wide constants
/// with no narrowing, and demotes a result that lands back inside `i128`. This
/// is the path every `sat` is replayed through.
#[test]
fn wide_integer_literals_evaluate_exactly_and_demote() {
    let script = parse_script(&format!(
        "(set-logic QF_LIA)\n\
         (assert (= (- {EVM_WORD} {EVM_WORD}) 0))\n\
         (assert (> (+ {EVM_WORD} 1) {EVM_WORD}))\n\
         (check-sat)\n"
    ))
    .expect("parses");
    for &assertion in &script.assertions {
        assert_eq!(
            eval(&script.arena, assertion, &Assignment::new()).expect("evaluates"),
            Value::Bool(true)
        );
    }
    // Demotion, asserted on a term the parser cannot pre-fold: `x` is a symbol,
    // so `(+ (- x 2^256) 2^256)` stays an application, and evaluating it at
    // `x = 7` must give the NARROW `Value::Int(7)` — the intermediate left the
    // `i128` range and came back, and the value has one representation.
    let demote = parse_script(&format!(
        "(set-logic QF_LIA)\n(declare-const x Int)\n\
         (assert (= (+ (- x {EVM_WORD}) {EVM_WORD}) x))\n(check-sat)\n"
    ))
    .expect("parses");
    let TermNode::App { args, .. } = demote.arena.node(demote.assertions[0]) else {
        panic!("expected an equality");
    };
    let symbol = demote.arena.find_symbol("x").expect("x is declared");
    let mut assignment = Assignment::new();
    assignment.set(symbol, Value::Int(7));
    assert_eq!(
        eval(&demote.arena, args[0], &assignment).expect("evaluates"),
        Value::Int(7)
    );
}

/// A malformed all-digit atom is still a syntax error, not an "out of range"
/// decline — the negative control for the admission above.
#[test]
fn a_numeral_that_is_not_a_numeral_is_still_rejected() {
    let error = parse_script("(set-logic QF_LIA)\n(assert (> 12x 1))\n(check-sat)\n")
        .expect_err("`12x` is not a numeral");
    assert!(
        matches!(error, SmtError::Syntax(_) | SmtError::Unsupported(_)),
        "expected a parse-level rejection, got {error:?}"
    );
}

#[test]
fn writer_round_trips_promoted_rational_components_without_small_accessors() {
    const HUGE: &str = "170141183460469231731687303715884105728";
    const LARGER: &str = "340282366920938463463374607431768211456";
    for (term, needle, promoted) in [
        (format!("{HUGE}.0"), HUGE, true),
        (format!("(/ 1.0 {HUGE}.0)"), HUGE, true),
        // The negative i128 boundary can demote even though +HUGE cannot.
        (format!("(- (/ {HUGE}.0 3.0))"), HUGE, false),
        (format!("{LARGER}.0"), LARGER, true),
        (format!("(/ 1.0 {LARGER}.0)"), LARGER, true),
        (format!("(- (/ {LARGER}.0 3.0))"), LARGER, true),
    ] {
        let text =
            format!("(set-logic QF_LRA) (declare-const r Real) (assert (= r {term})) (check-sat)");
        let first = parse_script(&text).unwrap();
        let TermNode::App { args, .. } = first.arena.node(first.assertions[0]) else {
            panic!("equality")
        };
        let expected = axeyum_ir::eval_scalar_admitted(
            &first.arena,
            args[1],
            &Assignment::new(),
            &mut axeyum_ir::poly_big::admitted::Budget::new(
                axeyum_ir::poly_big::admitted::Limits::default(),
            ),
        )
        .unwrap();
        let Value::Real(value) = &expected else {
            panic!("exact rational")
        };
        assert_eq!(value.is_big(), promoted, "{term}");
        let rendered = write_script(&first.arena, &first.assertions);
        assert!(rendered.contains(needle));
        let second = parse_script(&rendered).unwrap();
        for script in [&first, &second] {
            let mut assignment = Assignment::new();
            assignment.set(script.arena.find_symbol("r").unwrap(), expected.clone());
            assert_eq!(
                axeyum_ir::eval_scalar_admitted(
                    &script.arena,
                    script.assertions[0],
                    &assignment,
                    &mut axeyum_ir::poly_big::admitted::Budget::new(
                        axeyum_ir::poly_big::admitted::Limits::default()
                    )
                )
                .unwrap(),
                Value::Bool(true)
            );
        }
    }
}

#[test]
fn writer_qualifies_empty_sequences_with_their_owning_element_sort() {
    for (element, expected_sort) in [
        (ArraySortKey::Bool, "(Seq Bool)"),
        (ArraySortKey::BitVec(18), "(Seq (_ BitVec 18))"),
    ] {
        let mut arena = axeyum_ir::TermArena::new();
        let empty = arena.seq_empty(element);
        let assertion = arena.eq(empty, empty).unwrap();
        let rendered = write_script(&arena, &[assertion]);
        assert!(rendered.contains(&format!("(as seq.empty {expected_sort})")));
        assert!(!rendered.contains("(seq.empty)"));
        let parsed = parse_script(&rendered).unwrap();
        assert_eq!(
            eval(&parsed.arena, parsed.assertions[0], &Assignment::new()).unwrap(),
            Value::Bool(true)
        );
    }
}

#[test]
fn writer_emits_nullary_applications_as_identifiers() {
    let mut arena = axeyum_ir::TermArena::new();
    let function = arena
        .declare_fun("zero choice", &[], Sort::BitVec(1))
        .unwrap();
    let application = arena.apply(function, &[]).unwrap();
    let zero = arena.bv_const(1, 0).unwrap();
    let assertion = arena.eq(application, zero).unwrap();
    let rendered = write_script(&arena, &[assertion]);
    assert!(rendered.contains("(= |zero choice| (_ bv0 1))"));
    assert!(!rendered.contains("(|zero choice|)"));
    let parsed = parse_script(&rendered).unwrap();
    assert_eq!(parsed.assertions.len(), 1);
    for value in [0_u128, 1] {
        let mut original = Assignment::new();
        original.set_function(
            function,
            axeyum_ir::FuncValue::constant(vec![], Sort::BitVec(1), value),
        );
        let mut round_trip = Assignment::new();
        if let Some(function) = parsed.arena.find_function("zero choice") {
            round_trip.set_function(
                function,
                axeyum_ir::FuncValue::constant(vec![], Sort::BitVec(1), value),
            );
        } else {
            round_trip.set(
                parsed.arena.find_symbol("zero choice").unwrap(),
                Value::Bv { width: 1, value },
            );
        }
        let expected = Value::Bool(value == 0);
        assert_eq!(eval(&arena, assertion, &original).unwrap(), expected);
        assert_eq!(
            eval(&parsed.arena, parsed.assertions[0], &round_trip).unwrap(),
            expected
        );
    }
}

#[test]
fn promoted_decimal_observations_and_zero_divisor_terms_remain_exact() {
    const HUGE: &str = "170141183460469231731687303715884105728";
    for assertion in [
        format!("(is_int {HUGE}.0)"),
        format!("(= (to_int {HUGE}.0) {HUGE})"),
        format!("(= (to_int (- (/ 1.0 {HUGE}.0))) (- 1))"),
        format!("(not (is_int (/ 1.0 {HUGE}.0)))"),
        format!("(= (/ {HUGE}.0 0.0) (/ {HUGE}.0 0.0))"),
    ] {
        let script = parse_script(&format!("(assert {assertion})")).unwrap();
        let value = axeyum_ir::eval_scalar_admitted(
            &script.arena,
            script.assertions[0],
            &Assignment::new(),
            &mut axeyum_ir::poly_big::admitted::Budget::new(
                axeyum_ir::poly_big::admitted::Limits::default(),
            ),
        )
        .unwrap();
        assert_eq!(value, Value::Bool(true));
    }
    let decline = parse_script(&format!(
        "(assert (= ((_ to_fp 63 3) RNE {HUGE}.0) ((_ to_fp 63 3) RNE {HUGE}.0)))"
    ));
    assert!(matches!(decline, Err(SmtError::Unsupported(_))));
}

#[test]
fn promoted_decimal_admission_rejects_growth_and_normalizes_trailing_zeros() {
    for decimal in [
        format!("{}.0", "9".repeat(6000)),
        format!("0.{}1", "0".repeat(6000)),
    ] {
        let result = parse_script(&format!("(assert (= {decimal} 0.0))"));
        assert!(
            matches!(result, Err(SmtError::ResourceLimit(ref reason)) if reason.contains("decimal literal numeric admission"))
        );
    }
    let decimal = format!("0.{}", "0".repeat(6000));
    let script = parse_script(&format!("(assert (= {decimal} 0.0))")).unwrap();
    assert_eq!(
        eval(&script.arena, script.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(true)
    );
}

#[test]
fn define_fun_preserves_globals_across_callers_and_nested_expansion() {
    let script = parse_script(
        "(set-logic QF_UF)
         (declare-const a Bool)
         (define-fun f ((z Bool)) Bool (and z a))
         (define-fun g ((a Bool)) Bool (f a))
         (assert (let ((a false)) (f true)))
         (assert (let ((a true)) (f a)))
         (assert (g true))
         (assert (let ((a false)) (and (f (not a)) (not a))))
         (assert (let ((a true)) (let ((a false) (b a)) (and b (not a)))))
         (assert (f (f true)))",
    )
    .unwrap();
    assert_eq!(script.assertions.len(), 6);
    for value in [false, true] {
        let mut assignment = Assignment::new();
        assignment.set(script.arena.find_symbol("a").unwrap(), Value::Bool(value));
        for (i, &term) in script.assertions.iter().enumerate() {
            assert_eq!(
                eval(&script.arena, term, &assignment).unwrap(),
                Value::Bool(i == 4 || value),
                "assertion {i}, global a = {value}"
            );
        }
    }
}

#[test]
fn reject_cyclic_define_fun_expansion() {
    for definitions in [
        "(define-fun f ((a Bool)) Bool (f a))",
        "(define-fun f ((a Bool)) Bool (g a))(define-fun g ((a Bool)) Bool (f a))",
    ] {
        assert!(matches!(
            parse_script(&format!("(set-logic QF_UF){definitions}(assert (f true))")),
            Err(SmtError::Unsupported(message)) if message.contains("recursive define-fun")
        ));
    }
}

#[test]
fn repeated_macro_calls_share_work_but_distinguish_arguments_and_callees() {
    // Exponential without sharing. Keep the deadline in the converter so
    // a regression fails this test without hanging the whole test process.
    let mut text = String::from(
        "(set-logic QF_UF)(define-fun f0 ((x Bool)) Bool x)
         (define-fun flip ((x Bool)) Bool (not x))",
    );
    for i in 1..=32 {
        let j = i - 1;
        write!(
            text,
            "(define-fun f{i} ((x Bool)) Bool (and (f{j} x) (f{j} x)))"
        )
        .unwrap();
    }
    text.push_str("(assert (and (f4 true) (not (f4 false)) (not (flip true))))");
    text.push_str("(assert (and (f32 true) (not (f32 false)) (not (flip true))))");
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
    let script = axeyum_smtlib::parse_script_within(&text, Some(deadline)).unwrap();
    assert_eq!(
        eval(&script.arena, script.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(true)
    );
    // Inspect the DAG without asking a tree evaluator to visit 2^32 leaves.
    let stats = TermStats::compute(&script.arena, &script.assertions);
    assert!(stats.dag_nodes < 100);
}

#[test]
fn repeated_macro_calls_preserve_fresh_quantifiers() {
    let script = parse_script(
        "(set-logic UF)
         (define-fun f ((x Bool)) Bool (forall ((y Bool)) (= x y)))
         (define-fun g ((x Bool)) Bool (not (f x)))
         (assert (and (g true) (g true)))",
    )
    .unwrap();
    assert!(script.arena.find_symbol("!q.y.0").is_some());
    assert!(script.arena.find_symbol("!q.y.1").is_some());
}

#[test]
fn named_registration_invalidates_macro_values_within_a_term() {
    // Exercise the reader's current alias replacement behavior. This is a
    // cache consistency check, not a claim of standard duplicate-name support.
    let text = "(set-logic QF_UF)
        (assert (! true :named p))
        (define-fun f ((x Bool)) Bool (and x p))
        (assert (and (f true) (not (! false :named p)) (not (f true))))";
    let script = parse_script(text).unwrap();
    assert_eq!(
        eval(&script.arena, script.assertions[1], &Assignment::new()).unwrap(),
        Value::Bool(true)
    );
}

#[test]
fn definitions_follow_the_assertion_level_unless_global() {
    for (binding, use_site) in [
        ("(define-const p Bool false)", "(assert p)"),
        ("(define-fun p () Bool false)", "(check-sat-assuming (p))"),
        (
            "(define-fun p ((x Bool)) Bool (not x))",
            "(assert (p true))",
        ),
        ("(assert (! false :named p))", "(assert p)"),
        ("(assert (or true (! false :named p)))", "(get-value (p))"),
        ("(define-sort S () Bool)", "(declare-const p S)"),
        ("(declare-sort S 0)", "(declare-const p S)"),
    ] {
        for (open, close) in [
            ("(push 1)", "(pop 1)"),
            ("(push 4294967295)(push 1)", "(pop 1)"),
            ("", "(reset-assertions)"),
            ("(push 2)", "(reset-assertions)"),
        ] {
            for (option, global) in [
                ("", false),
                ("(set-option :global-declarations false)", false),
                ("(set-option :global-declarations true)", true),
            ] {
                let src = format!("{option}{open}{binding}{close}{use_site}");
                assert_eq!(parse_script(&src).is_ok(), global, "{src}");
            }
        }
    }
}

#[test]
fn local_definitions_survive_balanced_inner_scopes_and_can_be_replaced_after_pop() {
    let script = parse_script(
        "(push 1)(define-const p Bool false)
         (push 4294967295)(pop 4294967295)(pop 0)(assert p)
         (pop 1)(define-const p Bool true)(assert p)",
    )
    .unwrap();
    assert_eq!(script.assertions.len(), 2);
    for (&term, expected) in script.assertions.iter().zip([false, true]) {
        assert_eq!(
            eval(&script.arena, term, &Assignment::new()).unwrap(),
            Value::Bool(expected)
        );
    }
}

#[test]
fn global_declarations_is_a_boolean_start_option() {
    for src in [
        "(set-option :global-declarations 1)",
        "(set-logic QF_UF)(set-option :global-declarations true)",
        "(push 1)(set-option :global-declarations false)",
    ] {
        assert!(parse_script(src).is_err(), "{src}");
    }
}

#[test]
fn whole_level_clear_and_nested_undo_preserve_the_same_scope_rules() {
    for (src, visible) in [
        ("(pop 1)(assert outer)", true),
        ("(pop 1)(assert inner)", false),
        ("(pop 2)(assert outer)", false),
        ("(pop 2)(assert inner)", false),
        (
            "(pop 3)(push 1)(define-const fresh Bool true)(pop 1)(assert fresh)",
            false,
        ),
        (
            "(pop 3)(define-const fresh Bool true)(push 1)(pop 1)(assert fresh)",
            true,
        ),
        ("(reset-assertions)(assert outer)", false),
    ] {
        let input = format!(
            "(push 2)(define-const outer Bool true)(push 1)
                            (define-const inner Bool outer){src}"
        );
        assert_eq!(parse_script(&input).is_ok(), visible, "{input}");
    }
}

#[test]
fn named_subterms_cannot_export_enclosing_binders() {
    for src in [
        "(assert (forall ((x Bool)) (or (! x :named p) (not x))))",
        "(assert (let ((x false)) (or true (! x :named p))))",
        "(assert (let ((x true)) (! (let ((x x)) x) :named p)))",
        "(assert (! (let ((x true)) (! x :named inner)) :named outer))",
        "(define-fun f ((x Bool)) Bool (! x :named p))(assert (f true))",
        "(define-fun f ((y Bool)) Bool y)(assert (let ((x true)) (! (f x) :named p)))",
    ] {
        assert!(
            matches!(parse_script(src), Err(SmtError::Syntax(msg)) if msg.contains("captures local")),
            "{src}"
        );
    }
    for src in [
        "(assert (let ((x false)) (or true (! (let ((x true)) x) :named p))))",
        "(assert (let ((x false)) (or true (! true :named p))))",
        "(assert (! (forall ((x Bool)) (or x (not x))) :named p))",
        "(assert (! (let ((x true)) (and (! true :named inner) x)) :named p))",
        "(define-fun f ((x Bool)) Bool x)(assert (! (f true) :named p))",
        "(declare-const x Bool)(assert (! x :named p))",
        "(assert (and (! (let ((x true)) x) :named a) (! (let ((x true)) x) :named p)))",
        "(assert (! (let ((x true)) (and (! (let ((x true)) x) :named a) x)) :named p))",
    ] {
        parse_script(&format!("{src}(assert p)")).unwrap_or_else(|e| panic!("{src}: {e}"));
    }
}

#[test]
fn fallback_replay_names_require_a_complete_membership_query() {
    use axeyum_smtlib::parse_script_with_string_bound;
    let prefix = "(set-logic QF_S)(declare-const x String)";
    let membership = r#"(assert (not (str.in_re x (str.to_re "\u{100}"))))"#;
    for (extra, suffix, admit) in [
        ("", "(check-sat)", true),
        ("", "(check-sat)(declare-const later String)", true),
        ("", "", false),
        ("(declare-const p Bool)", "(check-sat)", false),
        ("", "(assert (= x x))(check-sat)", false),
    ] {
        let src = format!("{prefix}{extra}{membership}{suffix}");
        let script = parse_script_with_string_bound(&src, 12).unwrap();
        assert!(script.word_only_fallback.is_some(), "{src}");
        assert_eq!(
            script.fallback_membership_symbols().len(),
            usize::from(admit),
            "{src}"
        );
    }
}

#[test]
fn float_bit_reinterpret_rejects_overflow_and_invalid_components() {
    for (exp, sig) in [(u32::MAX, 4), (1, 2), (2, 1), (2, 2)] {
        let source = format!(
            "(assert (= ((_ to_fp {exp} {sig}) #b000) ((_ to_fp {exp} {sig}) #b000)) (check-sat)"
        );
        assert!(parse_script(&source).is_err(), "{source}");
    }
    let script =
        parse_script("(assert (= ((_ to_fp 2 2) #b0000) ((_ to_fp 2 2) #b0000))) (check-sat)")
            .unwrap();
    assert_eq!(
        eval(&script.arena, script.assertions[0], &Assignment::new()).unwrap(),
        Value::Bool(true)
    );
}

#[test]
fn scoped_sort_names_retire_with_their_datatype_operators() {
    for close in ["(pop 1)", "(reset-assertions)"] {
        for (declaration, invalid) in [
            ("(declare-sort U 0)", "(declare-const x U)"),
            (
                "(declare-datatype D ((c (field Int))))",
                "(declare-const x D)",
            ),
            (
                "(declare-datatype D ((c (field Int))))",
                "(assert (= (c 1) (c 1)))",
            ),
            (
                "(declare-datatype D ((c (field Int))))",
                "(assert (= (field true) 1))",
            ),
        ] {
            let source = format!("(push 1){declaration}{close}{invalid}(check-sat)");
            assert!(parse_script(&source).is_err(), "{source}");
        }

        let source = format!(
            "(push 1)(declare-sort U 0)(declare-const x U)(check-sat)
             {close}(declare-sort U 0)(declare-const x U)(check-sat)"
        );
        let script = parse_script(&source).unwrap();
        let first = script.arena.symbol(script.model_symbols[0]).1;
        let second = script.arena.symbol(script.model_symbols[1]).1;
        assert_ne!(first, second);
        assert!(matches!(first, Sort::Uninterpreted(_)));
        assert!(matches!(second, Sort::Uninterpreted(_)));

        let source = format!(
            "(push 1)(declare-datatype D ((c (field Int))))
             (assert (= (field (c 1)) 1))(check-sat)
             {close}(declare-datatype D ((c (field Bool))))
             (assert (field (c true)))(check-sat)"
        );
        let script = parse_script(&source).unwrap();
        assert_eq!(script.arena.num_datatypes(), 2);
        let active = script.arena.find_datatype("D").unwrap();
        let current = script.arena.find_constructor("c").unwrap();
        assert_eq!(script.arena.constructor_datatype(current), active);
        assert_eq!(script.arena.constructor_fields(current)[0].1, Sort::Bool);
        assert_eq!(script.arena.active_datatype_ids().count(), 1);
        for &term in &script.assertions {
            assert_eq!(
                eval(&script.arena, term, &Assignment::new()).unwrap(),
                Value::Bool(true)
            );
        }
    }
}

#[test]
fn packed_string_decoder_rejects_padding_in_both_representations() {
    use axeyum_smtlib::{decode_packed_string, decode_packed_string_value};
    // Maximum length 12 uses four length bits and 96 content bits.
    let value = (u128::from(b'a') << 4) | 1;
    assert_eq!(decode_packed_string(100, value), Some(vec![b'a']));
    assert_eq!(decode_packed_string(100, value | (1 << 12)), None);
    // Maximum length 32 uses six length bits and 256 content bits.
    let mut bits = vec![false; 262];
    bits[0] = true;
    for i in 0..8 {
        bits[6 + i] = ((b'a' >> i) & 1) != 0;
    }
    let wide = |bits: &[bool]| Value::WideBv(axeyum_ir::WideUint::from_lsb_bits(bits));
    assert_eq!(decode_packed_string_value(&wide(&bits)), Some(vec![b'a']));
    bits[14] = true;
    assert_eq!(decode_packed_string_value(&wide(&bits)), None);
}

#[test]
fn explicit_literal_sequence_replacement_replays_exactly() {
    let empty = "(as seq.empty (Seq Int))";
    for (source, pattern, replacement, expected, equal) in [
        (
            "(seq.++ (seq.unit 1) (seq.unit 2))",
            "(seq.unit 1)",
            empty,
            "(seq.unit 2)",
            true,
        ),
        (
            "(seq.++ (seq.unit 1) (seq.unit 1) (seq.unit 1))",
            "(seq.++ (seq.unit 1) (seq.unit 1))",
            "(seq.unit 2)",
            "(seq.++ (seq.unit 2) (seq.unit 1))",
            true,
        ),
        ("(seq.unit 1)", empty, "(seq.unit 2)", "(seq.unit 1)", true),
        ("(seq.unit 1)", "(seq.unit 1)", empty, empty, true),
        ("(seq.unit 65537)", "(seq.unit 1)", empty, empty, false),
        (
            "(seq.unit 0.50)",
            "(seq.unit 0.5)",
            "(seq.unit 0.7)",
            "(seq.unit 0.70)",
            true,
        ),
    ] {
        let expression = format!("(seq.replace_all {source} {pattern} {replacement})");
        for (text, expected) in [
            (format!("(assert (= {expression} {expected}))"), equal),
            (
                format!("(assert (distinct {expected} {expression}))"),
                !equal,
            ),
        ] {
            let script = parse_script(&text).unwrap();
            assert!(!script.uses_bounded_strings, "{text}");
            assert_eq!(
                script.arena.node(script.assertions[0]),
                &TermNode::BoolConst(expected),
                "{text}"
            );
        }
    }
    let mixed = "(assert (= (seq.replace_all (seq.unit 1) (seq.unit 1)
                              (as seq.empty (Seq Bool))) (seq.unit 1)))";
    assert!(parse_script(mixed).is_err());
}

#[test]
fn string_rewrite_witness_checks_scope_and_source_sorts() {
    use axeyum_smtlib::{read_all, string_rewrite_refutation};

    let valid = r#"(declare-const x String)
         (assert (not (= (str.replace "ABC" "B" x) (str.++ "A" x "C"))))
         (check-sat)"#;
    let certificate = string_rewrite_refutation(read_all(valid).unwrap()).unwrap();
    assert!(certificate.check());
    for source in [
        valid.replace("x String", "x Int"),
        valid.replace(
            "x String",
            "x String)(declare-fun str.replace (String String String) String",
        ),
        valid.replace("(check-sat)", "(push 1)(check-sat)(pop 1)"),
        valid
            .strip_suffix("(check-sat)")
            .unwrap()
            .replace("(assert", "(check-sat)(assert"),
        valid.replace("\"A\" x \"C\"", "\"A\" x \"D\""),
    ] {
        assert!(
            string_rewrite_refutation(read_all(&source).unwrap()).is_none(),
            "{source}"
        );
    }
}

#[test]
fn string_containment_witness_requires_guaranteed_premises_on_the_same_word() {
    use axeyum_smtlib::{read_all, string_rewrite_refutation};

    let source = r#"(declare-const x String)(declare-const y String)
        (assert (str.contains x "xy")) (assert (not (str.contains x "x"))) (check-sat)"#;
    assert!(
        string_rewrite_refutation(read_all(source).unwrap())
            .unwrap()
            .check()
    );
    for changed in [
        source.replace("(str.contains x \"x\")", "(str.contains y \"x\")"),
        source.replace("\"xy\"", "\"zy\""),
        source.replace(
            "(assert (str.contains x \"xy\"))",
            "(assert (or (str.contains x \"xy\") true))",
        ),
    ] {
        assert!(string_rewrite_refutation(read_all(&changed).unwrap()).is_none());
    }
}

#[test]
fn sequence_length_alias_requires_a_source_sequence_declaration() {
    let source = r"
        (set-logic ALL)
        (declare-fun x () (Seq Int))
        (declare-const y (Seq Int))
        (assert (= (str.len x) (seq.len y)))
        (check-sat)
    ";
    let alias = parse_script(source).unwrap();
    let canonical = parse_script(&source.replace("str.len", "seq.len")).unwrap();
    assert_eq!(alias.assertions, canonical.assertions);

    let (_, Sort::BitVec(width)) = alias.arena.symbol(alias.model_symbols[0]) else {
        panic!("expected a packed sequence symbol");
    };
    let ordinary_bv = source
        .replace(
            "(assert",
            &format!("(declare-const bits (_ BitVec {width})) (assert"),
        )
        .replace("str.len x", "str.len bits");
    assert!(parse_script(&ordinary_bv).is_err());
}

#[test]
fn sequence_update_certificate_requires_an_active_in_bounds_premise() {
    let input = "
        (declare-const x (Seq Int))
        (assert (= (seq.len x) 1))
        (assert (= (seq.update x 0 (seq.unit 1)) (seq.update x 0 (seq.unit 2))))
        (check-sat)";
    let certificate = |source: &str| {
        axeyum_smtlib::string_rewrite_refutation(axeyum_smtlib::read_all(source).unwrap())
    };
    assert!(certificate(input).unwrap().check());
    for changed in [
        input.replace("(seq.len x) 1", "(seq.len x) 0"),
        input.replace("(= (seq.len x) 1)", "(or (= (seq.len x) 1) true)"),
        input.replace("(check-sat)", "(check-sat) (check-sat)"),
        input.replace("(Seq Int)", "(_ BitVec 115)"),
    ] {
        assert!(certificate(&changed).is_none(), "{changed}");
    }
}

#[test]
fn unqualified_empty_sequence_uses_the_comparison_peer_sort() {
    let source = "
        (declare-const flags (Seq Bool))
        (declare-const values (Seq Int))
        (assert (= flags seq.empty))
        (assert (distinct seq.empty values))
        (assert (let ((seq.empty 7)) (= seq.empty 7)))
        (check-sat)";
    let qualified = source
        .replace("flags seq.empty", "flags (as seq.empty (Seq Bool))")
        .replace("seq.empty values", "values (as seq.empty (Seq Int))");
    let contextual = parse_script(source).unwrap();
    let explicit = parse_script(&qualified).unwrap();
    assert_eq!(contextual.assertions, explicit.assertions);

    let (_, Sort::BitVec(width)) = contextual.arena.symbol(contextual.model_symbols[0]) else {
        panic!("expected a packed sequence symbol");
    };
    let invalid = source.replace(
        "(assert (= flags seq.empty))",
        &format!("(declare-const bits (_ BitVec {width})) (assert (= bits seq.empty))"),
    );
    assert!(parse_script(&invalid).is_err());
}

#[test]
fn explicit_sequence_extract_preserves_index_bindings_and_checks_element_sorts() {
    let source = "
        (assert
          (not (= (seq.extract (seq.++ (seq.unit 1) (seq.unit 2)) 0 -1)
                  (as seq.empty (Seq Int)))))
        (check-sat)";
    assert!(parse_script(source).is_ok());
    let incompatible = source.replace("(Seq Int)", "(Seq Bool)");
    assert!(parse_script(&incompatible).is_err());

    let bound = source
        .replace("(not (=", "(let ((-1 1)) (not (=")
        .replace("(Seq Int)))))", "(Seq Int))))))");
    let parsed = parse_script(&bound).unwrap();
    assert!(parsed.uses_bounded_strings);
    assert!(!matches!(
        parsed.arena.node(parsed.assertions[0]),
        TermNode::BoolConst(false)
    ));
}

#[test]
fn regex_difference_subtracts_every_later_operand() {
    let packed = r#"
        (declare-const s String)
        (assert (str.in_re s (re.diff (re.range "a" "d") (str.to_re "b") (str.to_re "c"))))
        (check-sat)"#;
    let script = parse_script(packed).unwrap();
    let derivative = script.membership_problem.as_ref().unwrap();
    assert!(derivative.complete);
    let [only] = derivative.vars.as_slice() else {
        panic!("expected one membership subject");
    };
    for (word, expected) in [(b"a", true), (b"b", false), (b"c", false), (b"d", true)] {
        assert_eq!(eval_string_script(packed, pack_str(word)), expected);
        assert_eq!(only.membership.accepts(&[u32::from(word[0])]), expected);
    }
    let nullable = r#"
        (declare-const s String)
        (assert (str.in_re "" (re.diff re.all re.allchar (str.to_re s))))
        (check-sat)"#;
    assert!(eval_string_script(nullable, pack_str(b"a")));
    assert!(!eval_string_script(nullable, pack_str(b"")));
    let interval = r#"
        (declare-const s String)(declare-const t String)
        (assert (str.in_re s (re.diff (re.range "a" "d") (str.to_re "b") (str.to_re t))))
        (check-sat)"#;
    assert!(eval_string_script_vars(
        interval,
        &[("s", b"a"), ("t", b"c")]
    ));
    assert!(!eval_string_script_vars(
        interval,
        &[("s", b"c"), ("t", b"c")]
    ));
    assert!(parse_script(r#"(assert (str.in_re "" (re.diff re.all)))(check-sat)"#).is_err());
}

#[test]
fn packed_string_transforms_preserve_length_padding_and_non_ascii_bytes() {
    let case = r#"
        (declare-const s String)
        (assert (= (str.to_lower s) "azaz@[{É"))
        (assert (= (str.to_upper s) "AZAZ@[{É"))
        (check-sat)"#;
    assert!(eval_string_script(case, pack_str(b"AZaz@[{\xC9")));
    assert!(!eval_string_script(case, pack_str(b"AZaz@[{\xE9")));

    for (word, expected) in [
        (&b""[..], ""),
        (&b"a"[..], "a"),
        (&b"abc"[..], "cba"),
        (&b"abcdefghijkl"[..], "lkjihgfedcba"),
    ] {
        let source =
            format!(r#"(declare-const s String)(assert (= (str.rev s) "{expected}"))(check-sat)"#);
        assert!(eval_string_script(&source, pack_str(word)));
    }
    let unicode = "
        (declare-const s String)
        (assert (= (str.to_code (str.at (str.to_upper (str.rev s)) 1)) 256))
        (check-sat)";
    let script = parse_script(unicode).unwrap();
    let problem = script.source_string_sat_problem.unwrap();
    let (_, symbol) = problem.string_variables().next().unwrap();
    let mut witness = axeyum_smtlib::SourceStringWitness {
        strings: vec![(symbol, vec![97, 0x100, 122])],
        integers: Vec::new(),
    };
    assert!(problem.replays(&witness));
    witness.strings[0].1[1] = 0x101;
    assert!(!problem.replays(&witness));
}

#[test]
fn regex_index_uses_leftmost_eligible_match_and_actual_length() {
    for (word, regex, start, expected) in [
        (&b"abaca"[..], r#"(str.to_re "a")"#, "1", "2"),
        (
            &b"abaca"[..],
            r#"(re.union (str.to_re "a") (str.to_re "b"))"#,
            "1",
            "1",
        ),
        (&b"abc"[..], r#"(str.to_re "")"#, "3", "3"),
        (&b"abc"[..], r#"(str.to_re "")"#, "4", "(- 1)"),
        (&b"abc"[..], "re.allchar", "3", "(- 1)"),
        (&b"abc"[..], "re.allchar", "(- 1)", "(- 1)"),
        (&b"abc"[..], "re.none", "0", "(- 1)"),
    ] {
        let source = format!(
            "(declare-const s String)(assert (= (str.indexof_re s {regex} {start}) {expected}))(check-sat)"
        );
        assert!(eval_string_script(&source, pack_str(word)), "{source}");
    }
    let symbolic = "
      (declare-const s String) (declare-const t String)
      (assert (= (str.indexof_re s (str.to_re t) 1) 2)) (check-sat)";
    assert!(eval_string_script_vars(
        symbolic,
        &[("s", b"abaca"), ("t", b"a")]
    ));
    assert!(!eval_string_script_vars(
        symbolic,
        &[("s", b"abaca"), ("t", b"b")]
    ));
}

#[test]
fn known_pattern_replace_all_uses_the_original_nonoverlapping_positions() {
    let source = r#"
        (declare-const s String)
        (assert (= (str.replace_all "aaabaaa" "aa" s) "aabaa"))
        (check-sat)"#;
    assert!(eval_string_script(source, pack_str(b"a")));
    assert!(!eval_string_script(source, pack_str(b"aa")));
    let deletion = source.replace("\"aabaa\"", "\"aba\"");
    assert!(eval_string_script(&deletion, pack_str(b"")));
    let empty = source
        .replace("\"aa\" s", "\"\" s")
        .replace("\"aabaa\"", "\"aaabaaa\"");
    assert!(eval_string_script(&empty, pack_str(b"x")));
}

#[test]
fn string_digit_requires_one_ascii_code_point() {
    let source = "(declare-const s String) (assert (str.is_digit s)) (check-sat)";
    for (word, expected) in [
        (&b""[..], false),
        (&b"0"[..], true),
        (&b"9"[..], true),
        (&b"09"[..], false),
        (&b"/"[..], false),
        (&b":"[..], false),
    ] {
        assert_eq!(eval_string_script(source, pack_str(word)), expected);
    }
}

#[test]
fn source_nested_boolean_suffixes_need_matching_sorts_and_one_element() {
    let source = include_str!(
        "../../../corpus/regression/cvc5/seq/cvc5__cli__regress0__seq__nested-const-unsat.smt2"
    );
    let commands = axeyum_smtlib::read_all(source).unwrap();
    let evidence =
        axeyum_smtlib::string_rewrite_refutation(commands).expect("typed source witness");
    assert!(evidence.check());
    let script = parse_script(source).expect("source fallback for nested Boolean sequences");
    assert!(script.source_string_semantic_unsat);
    assert!(script.word_only_fallback.is_some());
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(1);
    assert!(
        axeyum_smtlib::parse_script_within(source, Some(deadline))
            .unwrap()
            .source_string_semantic_unsat
    );
    assert!(matches!(
        axeyum_smtlib::parse_script_within(source, Some(std::time::Instant::now())),
        Err(SmtError::DeadlineExceeded(_))
    ));
    let mismatched = source.replace("(Seq (Seq (Seq Bool)))", "(Seq (Seq Bool))");
    assert!(
        axeyum_smtlib::string_rewrite_refutation(axeyum_smtlib::read_all(&mismatched).unwrap())
            .is_none()
    );
}
