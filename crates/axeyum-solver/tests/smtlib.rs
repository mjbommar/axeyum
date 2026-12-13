//! The SMT-LIB text front door (ADR-0018): raw SMT-LIB 2 text in, a checked
//! `sat`/`unsat`/`unknown` out, cross-checked against the script's declared
//! `(set-info :status ...)`. This locks the real-world end-to-end use case —
//! "hand it an SMT-LIB file and get a checked answer."
#![cfg(feature = "full")]

use std::fmt::Write as _;
use std::time::Duration;

use axeyum_smtlib::parse_script;
use axeyum_solver::{
    CheckResult, SmtLibOutcome, SolverConfig, UnknownKind, membership_verdict, solve_smtlib,
    solve_smtlib_incremental,
};

fn config() -> SolverConfig {
    SolverConfig::new().with_timeout(Duration::from_secs(30))
}

fn run(text: &str) -> SmtLibOutcome {
    solve_smtlib(text, &config()).expect("supported script decides without error")
}

#[test]
fn literal_first_set_cardinality_comparisons_decide_from_the_source() {
    let false_comparison =
        "(set-logic QF_UFLIAFS) (assert (< 2 (set.card (set.singleton 1)))) (check-sat)";
    let true_comparison =
        "(set-logic QF_UFLIAFS) (assert (> 2 (set.card (set.singleton 1)))) (check-sat)";
    assert!(matches!(run(false_comparison).result, CheckResult::Unsat));
    assert!(matches!(run(true_comparison).result, CheckResult::Sat(_)));
}

#[test]
fn original_explicit_sequence_containment_refutations_replay() {
    use axeyum_ir::{Assignment, Value, eval};
    use axeyum_solver::{UnsatProofOutcome, export_qf_bv_unsat_proof_within};

    for text in [
        include_str!(
            "../../../corpus/regression/cvc5/seq/cvc5__cli__regress0__seq__seq-eval-bug.smt2"
        ),
        include_str!(
            "../../../corpus/regression/cvc5/seq/cvc5__cli__regress0__seq__seq-eval-contains.smt2"
        ),
    ] {
        let script = parse_script(text).unwrap();
        assert_eq!(script.assertions.len(), 1);
        assert_eq!(
            eval(&script.arena, script.assertions[0], &Assignment::new()).unwrap(),
            Value::Bool(false),
        );
        assert!(matches!(run(text).result, CheckResult::Unsat));
        let proof = export_qf_bv_unsat_proof_within(
            &script.arena,
            &script.assertions,
            Some(std::time::Instant::now() + Duration::from_secs(3)),
        )
        .expect("clausal export for the original source query");
        let UnsatProofOutcome::Proved(proof) = proof else {
            panic!("explicit sequence refutation must be proved");
        };
        assert!(
            proof
                .recheck_for_bool_terms(&script.arena, &script.assertions)
                .unwrap()
        );
        assert!(!proof.recheck_for_bool_terms(&script.arena, &[]).unwrap());
        assert_eq!(proof.recheck_lrat().unwrap(), Some(true));
    }
}

#[test]
fn original_sequence_suffix_fixture_replays_on_decoded_elements() {
    use axeyum_solver::{check_model, solve_smtlib_with_model};

    let source = include_str!(
        "../../../corpus/regression/cvc5/qf_slia/cvc5__cli__regress0__seq__issue5547-seq-len-unit.smt2"
    );
    let solved = solve_smtlib_with_model(source, &config()).unwrap();
    assert!(matches!(solved.outcome.result, CheckResult::Sat(_)));
    let model = solved.model.as_ref().expect("packed sequence model");
    assert!(check_model(&solved.script.arena, &solved.assertions, model).unwrap());
    let tail = decode_packed_int_sequence(&solved, "seq3");
    let other = decode_packed_int_sequence(&solved, "seq12");
    let haystack = decode_packed_int_sequence(&solved, "seq10");
    // Reversing seq3 leaves its length unchanged. Replay the source
    // constructor and suffix independently of the parser or solver circuit.
    let mut suffix = vec![i16::try_from(tail.len() + other.len()).unwrap()];
    suffix.extend(tail);
    assert!(haystack.ends_with(&suffix));
    suffix[0] += 1;
    assert!(!haystack.ends_with(&suffix));
}

fn decode_packed_int_sequence(solved: &axeyum_solver::SmtLibSolved, name: &str) -> Vec<i16> {
    let symbol = solved.script.arena.find_symbol(name).unwrap();
    let model = solved.model.as_ref().expect("packed sequence model");
    let axeyum_ir::Value::Bv { width: 115, value } = model.get(symbol).unwrap() else {
        panic!("expected a packed Seq Int");
    };
    (0..(value & 7))
        .map(|index| {
            let bits = u16::try_from((value >> (3 + index * 16)) & 0xffff).unwrap();
            i16::from_le_bytes(bits.to_le_bytes())
        })
        .collect()
}

#[test]
fn original_sequence_concat_equality_replays_on_decoded_elements() {
    use axeyum_solver::{check_model, solve_smtlib_with_model};

    let source = include_str!(
        "../../../corpus/regression/cvc5/seq/cvc5__cli__regress0__seq__issue5547-small-seq-len-unit.smt2"
    );
    let solved = solve_smtlib_with_model(source, &config()).unwrap();
    assert!(matches!(solved.outcome.result, CheckResult::Sat(_)));
    let model = solved.model.as_ref().expect("packed sequence model");
    assert!(check_model(&solved.script.arena, &solved.assertions, model).unwrap());
    let actual = decode_packed_int_sequence(&solved, "a");
    let mut expected = decode_packed_int_sequence(&solved, "b");
    let appended = i16::try_from(expected.len() + 1).unwrap();
    expected.push(appended);
    assert_eq!(actual, expected);
    *expected.last_mut().unwrap() += 1;
    assert_ne!(actual, expected);
}

#[test]
fn original_sequence_replacement_comparison_replays_on_decoded_elements() {
    use axeyum_ir::Value;
    use axeyum_solver::{check_model, solve_smtlib_with_model};

    let source = include_str!(
        "../../../corpus/regression/cvc5/qf_slia/cvc5__cli__regress0__seq__seq-ex5.smt2"
    );
    let solved = solve_smtlib_with_model(source, &config()).unwrap();
    assert!(matches!(solved.outcome.result, CheckResult::Sat(_)));
    let model = solved.model.as_ref().expect("packed sequence model");
    assert!(check_model(&solved.script.arena, &solved.assertions, model).unwrap());
    let symbol = solved.script.arena.find_symbol("i").unwrap();
    let Value::Int(value) = model.get(symbol).unwrap() else {
        panic!("expected an integer");
    };
    assert!(value > 777);
    let target = i16::try_from(value).unwrap();
    let original = decode_packed_int_sequence(&solved, "z");
    let replacement = decode_packed_int_sequence(&solved, "w");
    let position = original
        .iter()
        .position(|&element| element == target)
        .unwrap();
    let mut replaced = original.clone();
    replaced.splice(position..=position, replacement);
    assert_ne!(replaced, original);
    let mut unchanged = original.clone();
    unchanged.splice(position..=position, [target]);
    assert_eq!(unchanged, original);
}

#[test]
fn original_sequence_replace_all_replays_on_decoded_elements() {
    use axeyum_ir::Value;
    use axeyum_solver::{check_model, solve_smtlib_with_model};

    let source = include_str!(
        "../../../corpus/regression/cvc5/seq/cvc5__cli__regress0__seq__proj-issue747-cmi-len-split.smt2"
    );
    let solved = solve_smtlib_with_model(source, &config()).unwrap();
    assert!(matches!(solved.outcome.result, CheckResult::Sat(_)));
    let model = solved.model.as_ref().expect("packed sequence model");
    assert!(check_model(&solved.script.arena, &solved.assertions, model).unwrap());
    let decode = |name| {
        let symbol = solved.script.arena.find_symbol(name).unwrap();
        let Value::Bv { width: 12, value } = model.get(symbol).unwrap() else {
            panic!("expected a packed Seq Bool");
        };
        (0..(value & 15))
            .map(|index| value & (1 << (index + 4)) != 0)
            .collect::<Vec<_>>()
    };
    let pattern = decode("x");
    let input = decode("x1");
    let replacement = [input.as_slice(), input.as_slice()]
        .concat()
        .ends_with(&input);
    let mut replaced = Vec::new();
    let mut cursor = 0;
    while cursor < input.len() {
        if !pattern.is_empty() && input[cursor..].starts_with(&pattern) {
            replaced.push(replacement);
            cursor += pattern.len();
        } else {
            replaced.push(input[cursor]);
            cursor += 1;
        }
    }
    assert!(pattern.ends_with(&replaced));
    assert_ne!(pattern, [input.as_slice(), pattern.as_slice()].concat());
}

#[test]
fn original_symbolic_regex_nullability_replays_on_decoded_word() {
    use axeyum_smtlib::decode_packed_string_value;
    use axeyum_solver::{check_model, solve_smtlib_with_model};

    let source = include_str!(
        "../../../corpus/regression/cvc5/qf_s/cvc5__cli__regress0__strings__issue4674-recomp-nf.smt2"
    );
    let solved = solve_smtlib_with_model(source, &config()).unwrap();
    assert!(matches!(solved.outcome.result, CheckResult::Sat(_)));
    let model = solved.model.as_ref().expect("packed string model");
    assert!(check_model(&solved.script.arena, &solved.assertions, model).unwrap());
    let symbol = solved.script.arena.find_symbol("a").unwrap();
    let word = decode_packed_string_value(model.get_ref(symbol).unwrap()).unwrap();
    // The complement of the one-character language contains the empty
    // word, so the original concatenation contains it exactly if a is empty.
    assert!(word.is_empty());
}

#[test]
fn original_symbolic_splice_models_replay_on_source_words() {
    use axeyum_smtlib::decode_packed_string_value;
    use axeyum_solver::{SmtLibSolved, check_model, solve_smtlib_with_model};

    fn decode(solved: &SmtLibSolved, name: &str) -> Vec<u8> {
        let symbol = solved.script.arena.find_symbol(name).unwrap();
        let model = solved.model.as_ref().expect("packed string model");
        decode_packed_string_value(model.get_ref(symbol).unwrap()).unwrap()
    }
    let first = include_str!(
        "../../../corpus/regression/cvc5/qf_slia/cvc5__cli__regress1__strings__issue6057-replace-re.smt2"
    );
    let all = include_str!(
        "../../../corpus/regression/cvc5/qf_slia/cvc5__cli__regress1__strings__issue9269-rei-nconst.smt2"
    );
    let delete = include_str!(
        "../../../corpus/regression/cvc5/qf_slia/cvc5__cli__regress1__strings__issue6203-6-replace-re.smt2"
    );
    let solved_delete = solve_smtlib_with_model(delete, &config()).unwrap();
    let solved_first = solve_smtlib_with_model(first, &config()).unwrap();
    let solved_all = solve_smtlib_with_model(all, &config()).unwrap();
    for solved in [&solved_first, &solved_all, &solved_delete] {
        assert!(matches!(solved.outcome.result, CheckResult::Sat(_)));
        let model = solved.model.as_ref().expect("packed string model");
        assert!(check_model(&solved.script.arena, &solved.assertions, model).unwrap());
    }

    let word = decode(&solved_first, "a");
    assert!(word.ends_with(b"a"));
    let mut spliced = word.clone();
    if let Some(end) = word.windows(2).position(|pair| pair == b"ba") {
        let mut start = end;
        while start > 0 && word[start - 1] == b'a' {
            start -= 1;
        }
        spliced.drain(start..end + 2);
    }
    let mut reachable = vec![false; word.len() + 1];
    reachable[0] = true;
    for start in 0..word.len() {
        if reachable[start] {
            for piece in [spliced.as_slice(), b"b"] {
                if word[start..].starts_with(piece) {
                    reachable[start + piece.len()] = true;
                }
            }
        }
    }
    assert!(reachable[word.len()]);
    // The second regex admits a by taking zero optional prefix copies and
    // one copy of a itself.

    let left = decode(&solved_all, "v");
    let right = decode(&solved_all, "a");
    // Replacing all occurrences of v in v by the empty word gives the
    // empty word for either an empty or nonempty v. The first regex is
    // therefore the singleton "b", and the appended z rules it out.
    assert_ne!([left.as_slice(), b"z"].concat(), b"b");
    let joined = [left.as_slice(), b"z", right.as_slice()].concat();
    let suffix = joined.strip_prefix(b"b").expect("leading b");
    assert!(suffix.iter().all(|&byte| byte == b'z'));

    let word = decode(&solved_delete, "a");
    let mut spliced = word.clone();
    if let Some(end) = word.iter().position(|&byte| byte == b'b') {
        let mut start = end;
        while start > 0 && word[start - 1] == b'a' {
            start -= 1;
        }
        spliced.drain(start..=end);
    }
    assert!(!spliced.is_empty());
    // The second assertion accepts the difference language outright,
    // and otherwise checks the lexicographic upper bound.
    let in_difference = word.len() != 1 && word.iter().all(|&byte| matches!(byte, b'a' | b'b'));
    assert!(in_difference || word.as_slice() <= b"b");
}

#[test]
fn packed_concat_length_preserves_the_unbounded_verdict_gate() {
    let query = "(declare-const s (Seq Int))
                 (assert (= (seq.len (seq.++ s s)) 14))
                 (check-sat)";
    assert!(matches!(run(query).result, CheckResult::Sat(_)));
    // An eight-element s is a source witness outside the packed operand bound.
    let outside_operand_bound = query.replace("14", "16");
    assert!(matches!(
        run(&outside_operand_bound).result,
        CheckResult::Unknown(_)
    ));
}

#[test]
fn packed_sequence_at_concat_does_not_prove_unbounded_unsat() {
    let source = include_str!(
        "../../../corpus/regression/cvc5/seq/cvc5__cli__regress1__seq__proj-issue733-mbqi-w.smt2"
    );
    // At index 9,510,904 a witness requires at least 9,510,905 elements.
    // Refuting the packed query must leave the source result unknown.
    assert!(matches!(run(source).result, CheckResult::Unknown(_)));
    let small_index = source.replace("9510904", "0");
    assert!(matches!(run(&small_index).result, CheckResult::Sat(_)));
}

#[test]
fn explicit_sequence_comparison_budget_stays_a_resource_unknown() {
    let haystack = "(seq.unit 0) ".repeat(128);
    let needle = "(seq.unit 0) ".repeat(64);
    let source =
        format!("(assert (seq.contains (seq.++ {haystack}) (seq.++ {needle})))(check-sat)");
    let result = run(&source).result;
    let CheckResult::Unknown(reason) = result else {
        panic!("over-limit containment returned {result:?}");
    };
    assert_eq!(reason.kind, UnknownKind::ResourceLimit);
    assert!(
        reason.detail.contains("comparison limit"),
        "{}",
        reason.detail
    );
}

#[test]
fn distinct_ingest_ceiling_is_a_first_class_resource_unknown() {
    let mut text = String::from("(set-logic QF_NIA)\n");
    for index in 0..363 {
        writeln!(text, "(declare-const x{index} Int)").expect("writing to a String cannot fail");
    }
    text.push_str("(assert (distinct");
    for index in 0..363 {
        write!(text, " x{index}").expect("writing to a String cannot fail");
    }
    text.push_str("))\n(check-sat)\n");

    let outcome = run(&text);
    let CheckResult::Unknown(reason) = outcome.result else {
        panic!("over-limit ingest must decline, got {:?}", outcome.result);
    };
    assert_eq!(reason.kind, UnknownKind::ResourceLimit);
    assert!(reason.detail.contains("65703"), "got: {}", reason.detail);
    assert!(reason.detail.contains("65536"), "got: {}", reason.detail);
}

/// A `sat` decision must agree with a declared `:status sat`.
#[test]
fn decides_sat_bitvector_script() {
    let text = "\
(set-info :status sat)
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(assert (= (bvadd x (_ bv1 8)) (_ bv5 8)))
(check-sat)
";
    let outcome = run(text);
    assert_eq!(outcome.logic.as_deref(), Some("QF_BV"));
    assert_eq!(outcome.expected_status.as_deref(), Some("sat"));
    assert!(
        matches!(outcome.result, CheckResult::Sat(_)),
        "decision must match declared status"
    );
}

/// An `unsat` decision must agree with a declared `:status unsat`. (No BV value
/// is unsigned-less-than zero.)
#[test]
fn decides_unsat_bitvector_script() {
    let text = "\
(set-info :status unsat)
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(assert (bvult x (_ bv0 8)))
(check-sat)
";
    let outcome = run(text);
    assert_eq!(outcome.expected_status.as_deref(), Some("unsat"));
    assert_eq!(outcome.result, CheckResult::Unsat);
}

/// ADR-0373 retains the source FP prefix boundary before eager FP-to-BV
/// expansion. The semantic refuter runs before SAT search, so even a 1 ms search
/// budget decides this nonnegative RNE prefix counterexample.
#[test]
fn source_fp_prefix_monotonicity_refutes_before_bitblast_search() {
    let text = r"
(set-info :status unsat)
(set-logic QF_FP)
(declare-fun p () Float32)
(declare-fun d () Float32)
(assert (not (fp.isNaN p)))
(assert (not (fp.lt p (_ +zero 8 24))))
(assert (not (fp.isNaN d)))
(assert (not (fp.lt d (_ +zero 8 24))))
(assert (let ((s (fp.add RNE p d)))
  (not (and (not (fp.isNaN s))
            (not (fp.isNaN p))
            (not (fp.lt s p))))))
(check-sat)
";
    let parsed = parse_script(text).unwrap();
    assert!(parsed.source_fp_prefix_monotonic_unsat);

    let outcome = solve_smtlib(
        text,
        &SolverConfig::new().with_timeout(Duration::from_millis(1)),
    )
    .unwrap();
    assert_eq!(outcome.result, CheckResult::Unsat);
    assert_eq!(outcome.expected_status.as_deref(), Some("unsat"));
}

/// cvc5's `:arrays-exp` `eqrange` extension lowers to finite pointwise array
/// equalities when the bounds are constant. This is the shape of the AUFLIA
/// `eqrange3` regression row.
#[test]
fn decides_cvc5_eqrange_extension_script() {
    let text = "\
(set-info :status sat)
(set-logic QF_AUFLIA)
(set-option :arrays-exp true)
(declare-fun a1 () (Array Int Int))
(declare-fun a2 () (Array Int Int))
(declare-fun e1 () Int)
(declare-fun e2 () Int)
(assert (distinct e1 e2))
(assert (= a1 (store (store (store (store a1 0 e1) 1 e1) 2 e1) 3 e1)))
(assert (= a2 (store (store (store (store a2 1 e1) 0 e1) 2 e2) 3 e1)))
(assert (eqrange a1 a2 (- 1) 1))
(assert (eqrange a1 a2 3 3))
(check-sat)
";
    let outcome = run(text);
    assert_eq!(outcome.logic.as_deref(), Some("QF_AUFLIA"));
    assert_eq!(outcome.expected_status.as_deref(), Some("sat"));
    assert!(
        matches!(outcome.result, CheckResult::Sat(_)),
        "eqrange extension row must decide sat, got {:?}",
        outcome.result
    );
}

/// A quantified script flows through the same front door: `forall x:BV3. x|x = x`
/// is valid, so its assertion is `sat` (decided by finite-domain expansion).
#[test]
fn decides_quantified_script() {
    let text = "\
(set-info :status sat)
(set-logic BV)
(assert (forall ((x (_ BitVec 3))) (= (bvor x x) x)))
(check-sat)
";
    let outcome = run(text);
    assert_eq!(outcome.expected_status.as_deref(), Some("sat"));
    assert!(matches!(outcome.result, CheckResult::Sat(_)));
}

/// Malformed text is a [`axeyum_solver::SolverError::Parse`], never a panic.
#[test]
fn malformed_text_is_a_parse_error() {
    use axeyum_solver::SolverError;
    let err = solve_smtlib("(assert (bvadd", &config()).expect_err("malformed input must error");
    assert!(matches!(err, SolverError::Parse(_)));
}

/// A symbolic signed bit-vector -> Float32 conversion is now bit-blasted (not
/// just constant-folded): find a 32-bit x whose signed value converts to 2.0f.
/// x = 2 works, so this is sat and the model replays through the conversion
/// circuit (ADR-0026 / int->fp).
#[test]
fn decides_symbolic_sbv_to_fp_conversion() {
    let text = "\
(set-info :status sat)
(set-logic QF_BVFP)
(declare-const x (_ BitVec 32))
(assert (fp.eq ((_ to_fp 8 24) RNE x) (fp #b0 #b10000000 #b00000000000000000000000)))
(check-sat)
";
    let outcome = run(text);
    assert!(
        matches!(outcome.result, CheckResult::Sat(_)),
        "symbolic int->fp conversion must decide sat, got {:?}",
        outcome.result
    );
}

/// A symbolic FP->int conversion is now bit-blasted (not just constant-folded):
/// find a Float32 x with `fp.to_sbv(RNE, x)` == 5. x = 5.0 works -> sat, replayed
/// through the conversion circuit (ADR-0026 / fp->int).
#[test]
fn decides_symbolic_fp_to_sbv_conversion() {
    let text = "\
(set-info :status sat)
(set-logic QF_BVFP)
(declare-const x Float32)
(assert (= ((_ fp.to_sbv 32) RNE x) (_ bv5 32)))
(check-sat)
";
    let outcome = run(text);
    assert!(
        matches!(outcome.result, CheckResult::Sat(_)),
        "symbolic fp->int must decide sat, got {:?}",
        outcome.result
    );
}

/// A symbolic **Float64 `fp.fma`** is now bit-blasted through the wide
/// bit-vector path (the 164-bit intermediate exceeds `u128`): find a Float64 `x`
/// with `fma(x, 3.0, 1.0) == 7.0`. `x = 2.0` works, so this is sat and the model
/// replays through the 164-bit fma circuit. This is the symbolic-wide-FP gap that
/// the `sconst` sign-extension fix closed (the circuit is validated against
/// native `f64::mul_add`).
#[test]
fn decides_symbolic_float64_fma() {
    let text = "\
(set-info :status sat)
(set-logic QF_FP)
(declare-const x Float64)
(assert (fp.eq
          (fp.fma RNE
            x
            ((_ to_fp 11 53) #x4008000000000000)
            ((_ to_fp 11 53) #x3FF0000000000000))
          ((_ to_fp 11 53) #x401C000000000000)))
(check-sat)
";
    let outcome = run(text);
    assert!(
        matches!(outcome.result, CheckResult::Sat(_)),
        "symbolic Float64 fp.fma must decide sat (x = 2.0), got {:?}",
        outcome.result
    );
}

/// A symbolic Float64 `fp.fma` with an unsatisfiable target is `unsat`: no `x`
/// gives `fma(x, +0, +0) == 7.0` (the product is `±0` or NaN, never 7), and the
/// answer is sound through the wide circuit.
#[test]
fn decides_symbolic_float64_fma_unsat() {
    let text = "\
(set-info :status unsat)
(set-logic QF_FP)
(declare-const x Float64)
(assert (fp.eq
          (fp.fma RNE
            x
            ((_ to_fp 11 53) #x0000000000000000)
            ((_ to_fp 11 53) #x0000000000000000))
          ((_ to_fp 11 53) #x401C000000000000)))
(check-sat)
";
    let outcome = run(text);
    assert_eq!(
        outcome.result,
        CheckResult::Unsat,
        "fma(x, 0, 0) can never equal 7.0"
    );
}

/// A symbolic **Float128 `fp.fma`** is bit-blasted through the wide path (the
/// 344-bit intermediate far exceeds `u128`): find a Float128 `x` with
/// `fma(x, 2.0, 1.0) == 7.0`. `x = 3.0` works, so this is sat and the model
/// replays through the 344-bit fma circuit (validated against `rustc_apfloat`'s
/// quad, ADR-0028). Constants are `to_fp` bit-reinterprets of their IEEE quad
/// hex: 2.0 = `0x4000<<112`, 1.0 = `0x3FFF<<112`, 7.0 = `0x4001<<112 | 0xC<<108`.
#[test]
fn decides_symbolic_float128_fma() {
    let text = "\
(set-info :status sat)
(set-logic QF_FP)
(declare-const x (_ FloatingPoint 15 113))
(assert (fp.eq
          (fp.fma RNE
            x
            ((_ to_fp 15 113) #x40000000000000000000000000000000)
            ((_ to_fp 15 113) #x3FFF0000000000000000000000000000))
          ((_ to_fp 15 113) #x4001C000000000000000000000000000)))
(check-sat)
";
    // Wide FMA is a correctness control. Allow the full symbolic search
    // enough wall time when the integration gate runs other tests alongside it.
    let config = SolverConfig::new().with_timeout(Duration::from_secs(120));
    let outcome = solve_smtlib(text, &config).expect("supported symbolic Float128 FMA");
    assert!(
        matches!(outcome.result, CheckResult::Sat(_)),
        "symbolic Float128 fp.fma must decide sat (x = 3.0), got {:?}",
        outcome.result
    );
}

/// A **Float128 `fp.sqrt`** is bit-blasted through the wide path (234 bits) and
/// decided end-to-end: `sqrt(4.0) == 2.0` holds, so the assertion is sat. The
/// 234-bit isqrt makes a deep CNF, so the operand is the constant 4.0 (the
/// search for a *free* root is correct but slow); the wide circuit's correctness
/// over all inputs is covered exhaustively at the IR level by the exact
/// correct-rounding oracle (`symbolic_f128_sqrt_matches_oracle`, ADR-0028).
/// 4.0 = `0x4001<<112`, 2.0 = `0x4000<<112`.
#[test]
fn decides_float128_sqrt() {
    let text = "\
(set-info :status sat)
(set-logic QF_FP)
(assert (fp.eq
          (fp.sqrt RNE ((_ to_fp 15 113) #x40010000000000000000000000000000))
          ((_ to_fp 15 113) #x40000000000000000000000000000000)))
(check-sat)
";
    let outcome = run(text);
    assert!(
        matches!(outcome.result, CheckResult::Sat(_)),
        "Float128 sqrt(4.0) == 2.0 must decide sat, got {:?}",
        outcome.result
    );
}

/// FP->int is a function: two occurrences on the same operand denote one value,
/// so their inequality is unsat even when the operand is unconstrained (the
/// shared fresh value for the unspecified out-of-range case must be the SAME).
#[test]
fn fp_to_int_is_functional_even_when_unspecified() {
    let text = "\
(set-info :status unsat)
(set-logic QF_BVFP)
(declare-const x Float32)
(assert (not (= ((_ fp.to_ubv 8) RNE x) ((_ fp.to_ubv 8) RNE x))))
(check-sat)
";
    let outcome = run(text);
    assert!(
        matches!(outcome.result, CheckResult::Unsat),
        "fp.to_ubv(x) must equal itself (functional), got {:?}",
        outcome.result
    );
}

/// SMT-LIB floating-point sorts contain one NaN value per format even though
/// IEEE interchange encodings contain many sign/payload bit patterns. Core
/// equality therefore identifies distinct NaN encodings.
#[test]
fn core_float_equality_uses_the_single_nan_quotient() {
    let text = "\
(set-info :status unsat)
(set-logic QF_FP)
(assert (distinct
  ((_ to_fp 8 24) #x7f800001)
  ((_ to_fp 8 24) #xffc00000)))
(check-sat)
";
    assert_eq!(run(text).result, CheckResult::Unsat);
}

/// The NaN quotient must be visible to congruence, not only to direct core
/// equality: an uninterpreted predicate cannot distinguish two free NaNs.
#[test]
fn uninterpreted_functions_cannot_distinguish_nan_encodings() {
    let text = "\
(set-info :status unsat)
(set-logic QF_UFFP)
(declare-const x Float32)
(declare-const y Float32)
(declare-fun p (Float32) Bool)
(assert (fp.isNaN x))
(assert (fp.isNaN y))
(assert (distinct (p x) (p y)))
(check-sat)
";
    assert_eq!(run(text).result, CheckResult::Unsat);
}

/// `RoundingMode` is a five-element theory sort, not an unconstrained BV3.
#[test]
fn rounding_mode_quantifier_has_exactly_five_values() {
    let text = "\
(set-info :status unsat)
(set-logic FP)
(assert (exists ((rm RoundingMode))
  (and (distinct rm RNE)
       (distinct rm RNA)
       (distinct rm RTP)
       (distinct rm RTN)
       (distinct rm RTZ))))
(check-sat)
";
    assert_eq!(run(text).result, CheckResult::Unsat);
}

/// Unspecified FP-to-BV results are still functions of their semantic inputs.
/// Two distinct IEEE NaN encodings denote the same Float32 value and therefore
/// must receive the same unspecified result.
#[test]
fn unspecified_fp_to_bv_is_congruent_over_nan() {
    let text = "\
(set-info :status unsat)
(set-logic QF_BVFP)
(assert (distinct
  ((_ fp.to_ubv 8) RNE ((_ to_fp 8 24) #x7f800001))
  ((_ fp.to_ubv 8) RNE ((_ to_fp 8 24) #xffc00000))))
(check-sat)
";
    assert_eq!(run(text).result, CheckResult::Unsat);
}

/// The unspecified sign of `fp.min(+0,-0)` is chosen by a semantic selector.
/// Syntactically different but equal argument pairs must share that choice.
#[test]
fn opposite_zero_minimum_is_congruent() {
    let text = "\
(set-info :status unsat)
(set-logic QF_FP)
(assert (distinct
  (fp.min (fp.abs (_ -zero 8 24)) (_ -zero 8 24))
  (fp.min (_ +zero 8 24) (_ -zero 8 24))))
(check-sat)
";
    assert_eq!(run(text).result, CheckResult::Unsat);
}

/// Overflow selection is rounding-mode and sign sensitive for every arithmetic
/// path that shares the FP packer.
#[test]
fn directed_overflow_matrix_decides_end_to_end() {
    let text = "\
(set-info :status sat)
(set-logic QF_FP)
(assert (and
  (fp.eq (fp.add RTP ((_ to_fp 8 24) #x7f7fffff) ((_ to_fp 8 24) #x7f7fffff)) (_ +oo 8 24))
  (fp.eq (fp.add RTZ ((_ to_fp 8 24) #x7f7fffff) ((_ to_fp 8 24) #x7f7fffff)) ((_ to_fp 8 24) #x7f7fffff))
  (fp.eq (fp.mul RTN ((_ to_fp 8 24) #xff7fffff) ((_ to_fp 8 24) #x40000000)) (_ -oo 8 24))
  (fp.eq (fp.mul RTP ((_ to_fp 8 24) #xff7fffff) ((_ to_fp 8 24) #x40000000)) ((_ to_fp 8 24) #xff7fffff))
  (fp.eq (fp.div RTP ((_ to_fp 8 24) #x7f7fffff) ((_ to_fp 8 24) #x3f000000)) (_ +oo 8 24))
  (fp.eq (fp.fma RTZ ((_ to_fp 8 24) #x7f7fffff) ((_ to_fp 8 24) #x40000000) (_ +zero 8 24)) ((_ to_fp 8 24) #x7f7fffff))))
(check-sat)
";
    assert!(matches!(run(text).result, CheckResult::Sat(_)));
}

/// Binary128 conversion and remainder must retain low significand bits rather
/// than narrowing through `f64`.
#[test]
fn float128_conversion_and_remainder_are_exact_end_to_end() {
    let text = "\
(set-info :status sat)
(set-logic QF_BVFP)
(assert (= ((_ fp.to_ubv 8) RTP
              ((_ to_fp 15 113) #x3fff0000000000000000000000000001))
           (_ bv2 8)))
(assert (fp.eq
  (fp.rem
    ((_ to_fp 15 113) #x40008000000000000000000000000000)
    ((_ to_fp 15 113) #x40000000000000000000000000000000))
  ((_ to_fp 15 113) #xbfff0000000000000000000000000000)))
(check-sat)
";
    assert!(matches!(run(text).result, CheckResult::Sat(_)));
}

/// Quantifier over a small floating-point format decides by finite-domain
/// expansion (ADR-0016 + ADR-0026): an 8-value `(_ FloatingPoint 3 3)` domain.
/// `forall x. (x <= x or isNaN x)` is valid (leq is reflexive except on NaN,
/// which isNaN catches), so asserting it is sat.
#[test]
fn quantified_small_float_tautology_is_sat() {
    let text = "\
(set-logic FP)
(assert (forall ((x (_ FloatingPoint 3 3))) (or (fp.leq x x) (fp.isNaN x))))
(check-sat)
";
    let outcome = run(text);
    assert!(
        matches!(outcome.result, CheckResult::Sat(_)),
        "valid small-FP forall must be sat, got {:?}",
        outcome.result
    );
}

/// `forall x:(_ FloatingPoint 3 3). fp.eq(x, x)` is false (a NaN value makes
/// `fp.eq` false), so asserting it is unsat — found by exhaustive expansion.
#[test]
fn quantified_small_float_nan_makes_eq_unsat() {
    let text = "\
(set-logic FP)
(assert (forall ((x (_ FloatingPoint 3 3))) (fp.eq x x)))
(check-sat)
";
    let outcome = run(text);
    assert!(
        matches!(outcome.result, CheckResult::Unsat),
        "forall x. fp.eq(x,x) is false (NaN), so unsat, got {:?}",
        outcome.result
    );
}

/// `QF_UFFP`: an uninterpreted function over a floating-point sort. `f(x) == 2.0`
/// and `f(x) == 3.0` (same argument) is unsat by functional consistency; the FP
/// sort flows through Ackermann reduction and bit-blasting (ADR-0026).
#[test]
fn uninterpreted_function_over_float_is_unsat() {
    let text = "\
(set-info :status unsat)
(set-logic QF_UFFP)
(declare-fun f (Float32) Float32)
(declare-const x Float32)
(assert (fp.eq (f x) (fp #b0 #b10000000 #b00000000000000000000000)))
(assert (fp.eq (f x) (fp #b0 #b10000000 #b10000000000000000000000)))
(check-sat)
";
    let outcome = run(text);
    assert!(
        matches!(outcome.result, CheckResult::Unsat),
        "f(x)=2.0 and f(x)=3.0 must be unsat, got {:?}",
        outcome.result
    );
}

/// `QF_UFFP` sat: `f(x) == 2.0` with a distinct argument is consistent (sat); the
/// model is replayed through the original UF+FP query.
#[test]
fn uninterpreted_function_over_float_is_sat() {
    let text = "\
(set-info :status sat)
(set-logic QF_UFFP)
(declare-fun f (Float32) Float32)
(declare-const x Float32)
(declare-const y Float32)
(assert (fp.eq (f x) (fp #b0 #b10000000 #b00000000000000000000000)))
(assert (fp.eq (f y) (fp #b0 #b01111111 #b00000000000000000000000)))
(check-sat)
";
    let outcome = run(text);
    assert!(
        matches!(outcome.result, CheckResult::Sat(_)),
        "consistent UF+FP query must be sat, got {:?}",
        outcome.result
    );
}

/// Incremental script: `push`/`pop` scope the assertion stack and each
/// `check-sat` decides the currently-active assertions (ADR-0009 lifecycle).
/// x=5 (sat); push, x=6 too (unsat); pop, x<10 (sat again) -> [sat, unsat, sat].
#[test]
fn incremental_push_pop_multiple_check_sats() {
    use axeyum_solver::solve_smtlib_incremental;
    let text = "\
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(assert (= x #x05))
(check-sat)
(push 1)
(assert (= x #x06))
(check-sat)
(pop 1)
(assert (bvult x #x0a))
(check-sat)
";
    let results = solve_smtlib_incremental(text, &config()).expect("incremental script decides");
    assert_eq!(results.len(), 3, "one result per check-sat");
    assert!(matches!(results[0], CheckResult::Sat(_)), "x=5 is sat");
    assert_eq!(results[1], CheckResult::Unsat, "x=5 and x=6 is unsat");
    assert!(
        matches!(results[2], CheckResult::Sat(_)),
        "after pop, x=5 and x<10 is sat again"
    );
}

/// `push`/`pop` are no longer rejected by the front door, and a flat script
/// (no push/pop) still decides as before through `solve_smtlib`.
#[test]
fn incremental_nested_scopes_restore_on_pop() {
    use axeyum_solver::solve_smtlib_incremental;
    let text = "\
(set-logic QF_BV)
(declare-const x (_ BitVec 4))
(push 2)
(assert (= x #x1))
(assert (= x #x2))
(check-sat)
(pop 2)
(check-sat)
";
    let results = solve_smtlib_incremental(text, &config()).expect("decides");
    assert_eq!(results[0], CheckResult::Unsat, "x=1 and x=2 contradict");
    assert!(
        matches!(results[1], CheckResult::Sat(_)),
        "popping both scopes removes the contradiction"
    );
}

/// `check-sat-assuming` decides the active assertions plus the given assumption
/// literals, without retaining them. x<5: assuming x=3 is sat, assuming x=7 is
/// unsat, and a plain check-sat afterwards is sat (assumptions not kept).
#[test]
fn check_sat_assuming_does_not_retain_assumptions() {
    use axeyum_solver::solve_smtlib_incremental;
    let text = "\
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(assert (bvult x #x05))
(check-sat-assuming ((= x #x03)))
(check-sat-assuming ((= x #x07)))
(check-sat)
";
    let results = solve_smtlib_incremental(text, &config()).expect("decides");
    assert_eq!(results.len(), 3);
    assert!(matches!(results[0], CheckResult::Sat(_)), "x<5 & x=3 sat");
    assert_eq!(results[1], CheckResult::Unsat, "x<5 & x=7 unsat");
    assert!(
        matches!(results[2], CheckResult::Sat(_)),
        "assumptions were not retained, so x<5 is still sat"
    );
}

#[test]
fn flat_front_door_honors_single_push_pop_scope() {
    let text = "\
(set-logic QF_BV)
(declare-const x (_ BitVec 4))
(assert (= x #x1))
(push 1)
(assert (= x #x2))
(pop 1)
(check-sat)
";
    let outcome = run(text);
    assert!(
        matches!(outcome.result, CheckResult::Sat(_)),
        "single-result solve_smtlib must use the scoped stack at check-sat, not all flat assertions"
    );
}

#[test]
fn flat_front_door_honors_single_reset_assertions() {
    let text = "\
(set-option :global-declarations true)
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(assert (= x #x05))
(reset-assertions)
(assert (= x #x07))
(check-sat)
";
    let outcome = run(text);
    assert!(
        matches!(outcome.result, CheckResult::Sat(_)),
        "single-result solve_smtlib must clear stale assertions at reset-assertions"
    );
}

#[test]
fn flat_front_door_rejects_multiple_check_sats() {
    use axeyum_solver::SolverError;
    let text = "\
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(assert (= x #x05))
(check-sat)
(assert (= x #x06))
(check-sat)
";
    let err = solve_smtlib(text, &config()).expect_err("multi-query scripts use incremental API");
    let SolverError::Unsupported(message) = err else {
        panic!("expected Unsupported, got {err:?}");
    };
    assert!(message.contains("solve_smtlib_incremental"));
}

/// Named assertions + unsat core: `x>5 ∧ x<3` is unsat; the minimized core is
/// the two named conflicting assertions, excluding an irrelevant tautology.
#[test]
fn unsat_core_returns_named_minimal_subset() {
    use axeyum_solver::solve_smtlib_unsat_core;
    let text = "\
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(assert (! (bvugt x #x05) :named a))
(assert (! (bvult x #x03) :named b))
(assert (! (= x x) :named irrelevant))
(check-sat)
(get-unsat-core)
";
    let core = solve_smtlib_unsat_core(text, &config())
        .expect("decides")
        .expect("query is unsat, so a core exists");
    assert!(
        core.contains(&"a".to_owned()),
        "core must include a: {core:?}"
    );
    assert!(
        core.contains(&"b".to_owned()),
        "core must include b: {core:?}"
    );
    assert!(
        !core.contains(&"irrelevant".to_owned()),
        "minimized core excludes the tautology: {core:?}"
    );
}

#[test]
fn unsat_core_uses_scoped_active_assertion_names() {
    use axeyum_solver::solve_smtlib_unsat_core;
    let text = "\
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(push 1)
(assert (! (= x #x01) :named stale))
(pop 1)
(assert (! (= x #x02) :named active_eq))
(assert (! (not (= x #x02)) :named active_neq))
(check-sat)
(get-unsat-core)
";
    let core = solve_smtlib_unsat_core(text, &config())
        .expect("decides")
        .expect("active assertions are contradictory");
    assert!(
        core.contains(&"active_eq".to_owned()),
        "core must use active scoped names: {core:?}"
    );
    assert!(
        core.contains(&"active_neq".to_owned()),
        "core must use active scoped names: {core:?}"
    );
    assert!(
        !core.contains(&"stale".to_owned()),
        "popped assertion name must not leak into the core: {core:?}"
    );
}

/// A satisfiable script has no unsat core.
#[test]
fn unsat_core_is_none_when_sat() {
    use axeyum_solver::solve_smtlib_unsat_core;
    let text = "\
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(assert (! (bvugt x #x05) :named a))
(check-sat)
(get-unsat-core)
";
    assert_eq!(
        solve_smtlib_unsat_core(text, &config()).expect("decides"),
        None
    );
}

/// `(get-value (t …))` reads the sat model: with `x+1 == 5`, the model has x=4,
/// so `x` is 4 and `(bvadd x x)` is 8 (evaluated through the ground evaluator).
#[test]
fn get_value_reads_the_model() {
    use axeyum_ir::Value;
    use axeyum_solver::solve_smtlib_get_value;
    let text = "\
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(assert (= (bvadd x (_ bv1 8)) (_ bv5 8)))
(check-sat)
(get-value (x (bvadd x x)))
";
    let values = solve_smtlib_get_value(text, &config())
        .expect("decides")
        .expect("sat, so a model exists");
    assert_eq!(values.len(), 2);
    assert_eq!(values[0], Value::Bv { width: 8, value: 4 }, "x = 4");
    assert_eq!(values[1], Value::Bv { width: 8, value: 8 }, "x+x = 8");
}

/// `get-value` has nothing to read when the script is unsat.
#[test]
fn get_value_is_none_when_unsat() {
    use axeyum_solver::solve_smtlib_get_value;
    let text = "\
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(assert (bvult x (_ bv0 8)))
(check-sat)
(get-value (x))
";
    assert_eq!(
        solve_smtlib_get_value(text, &config()).expect("decides"),
        None
    );
}

#[test]
fn get_assignment_reads_named_active_assertions() {
    use axeyum_solver::solve_smtlib_get_assignment;
    let text = "\
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(assert (! (= x #x05) :named fixed))
(assert (! (bvult x #x0a) :named small))
(check-sat)
(get-assignment)
";
    let assignment = solve_smtlib_get_assignment(text, &config())
        .expect("decides")
        .expect("sat query has named assertions");
    assert_eq!(
        assignment,
        vec![("fixed".to_owned(), true), ("small".to_owned(), true)]
    );
}

#[test]
fn get_assignment_uses_scoped_active_names() {
    use axeyum_solver::solve_smtlib_get_assignment;
    let text = "\
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(push 1)
(assert (! (= x #x01) :named stale))
(pop 1)
(assert (! (= x #x02) :named active))
(check-sat)
(get-assignment)
";
    let assignment = solve_smtlib_get_assignment(text, &config())
        .expect("decides")
        .expect("sat query has one active named assertion");
    assert_eq!(assignment, vec![("active".to_owned(), true)]);
}

#[test]
fn get_assignment_is_none_without_sat_model() {
    use axeyum_solver::solve_smtlib_get_assignment;
    let text = "\
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(assert (! (= x #x01) :named one))
(assert (! (= x #x02) :named two))
(check-sat)
(get-assignment)
";
    assert_eq!(
        solve_smtlib_get_assignment(text, &config()).expect("decides"),
        None
    );
}

#[test]
fn get_info_returns_recorded_metadata() {
    use axeyum_solver::solve_smtlib_get_info;
    let text = "\
(set-logic QF_BV)
(set-info :status sat)
(set-info :name \"tiny\")
(declare-const x (_ BitVec 8))
(assert (= x #x05))
(check-sat)
(get-info :name)
(get-info :status)
";
    let info = solve_smtlib_get_info(text, &config())
        .expect("metadata helper succeeds")
        .expect("script requested info");
    assert_eq!(
        info,
        vec![
            (":name".to_owned(), "\"tiny\"".to_owned()),
            (":status".to_owned(), "sat".to_owned()),
        ]
    );
}

#[test]
fn get_info_has_defaults_and_unsupported_marker() {
    use axeyum_solver::solve_smtlib_get_info;
    let text = "\
(set-logic QF_BV)
(get-info :name)
(get-info :version)
(get-info :not-a-real-key)
";
    let info = solve_smtlib_get_info(text, &config())
        .expect("metadata helper succeeds")
        .expect("script requested info");
    assert_eq!(info[0], (":name".to_owned(), "\"axeyum\"".to_owned()));
    assert_eq!(info[1].0, ":version");
    assert!(
        info[1].1.contains(env!("CARGO_PKG_VERSION")),
        "version should include crate version: {info:?}"
    );
    assert_eq!(
        info[2],
        (":not-a-real-key".to_owned(), "unsupported".to_owned())
    );
}

#[test]
fn get_option_returns_recorded_values_and_defaults() {
    use axeyum_solver::solve_smtlib_get_option;
    let text = "\
(set-logic QF_BV)
(set-option :produce-models true)
(set-option :regular-output-channel \"stdout\")
(get-option :produce-models)
(get-option :produce-proofs)
(get-option :regular-output-channel)
(get-option :not-a-real-option)
";
    let options = solve_smtlib_get_option(text, &config())
        .expect("option helper succeeds")
        .expect("script requested options");
    assert_eq!(
        options,
        vec![
            (":produce-models".to_owned(), "true".to_owned()),
            (":produce-proofs".to_owned(), "false".to_owned()),
            (
                ":regular-output-channel".to_owned(),
                "\"stdout\"".to_owned()
            ),
            (":not-a-real-option".to_owned(), "unsupported".to_owned()),
        ]
    );
}

#[test]
fn get_option_is_none_without_requests() {
    use axeyum_solver::solve_smtlib_get_option;
    let text = "\
(set-logic QF_BV)
(set-option :produce-models true)
";
    assert_eq!(
        solve_smtlib_get_option(text, &config()).expect("option helper succeeds"),
        None
    );
}

#[test]
fn get_model_returns_declared_constant_values() {
    use axeyum_ir::Value;
    use axeyum_solver::solve_smtlib_get_model;
    let text = "\
(set-logic QF_BV)
(set-option :produce-models true)
(declare-const x (_ BitVec 8))
(declare-fun b () Bool)
(assert (= x #x05))
(assert b)
(check-sat)
(get-model)
";
    let model = solve_smtlib_get_model(text, &config())
        .expect("model helper succeeds")
        .expect("sat script requested a model");
    assert_eq!(
        model.constants,
        vec![
            ("x".to_owned(), Value::Bv { width: 8, value: 5 },),
            ("b".to_owned(), Value::Bool(true)),
        ]
    );
    assert!(model.functions.is_empty());
}

#[test]
fn get_model_is_none_without_request_or_without_sat_model() {
    use axeyum_solver::solve_smtlib_get_model;
    let no_request = "\
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(assert (= x #x05))
(check-sat)
";
    assert_eq!(
        solve_smtlib_get_model(no_request, &config()).expect("model helper succeeds"),
        None
    );

    let unsat = "\
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(assert (= x #x05))
(assert (= x #x06))
(check-sat)
(get-model)
";
    assert_eq!(
        solve_smtlib_get_model(unsat, &config()).expect("model helper succeeds"),
        None
    );
}

#[test]
fn model_accessor_does_not_require_get_model_and_coexists_with_get_value() {
    use axeyum_solver::{Value, solve_smtlib_get_model, solve_smtlib_model};
    let text = "\
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(assert (= x #x2a))
(check-sat)
(get-value (x))
";

    assert_eq!(
        solve_smtlib_get_model(text, &config()).expect("command helper succeeds"),
        None,
        "the command-faithful helper still requires (get-model)"
    );
    let model = solve_smtlib_model(text, &config())
        .expect("unified model accessor succeeds")
        .expect("the script is sat");
    assert_eq!(
        model.constants,
        vec![(
            "x".to_owned(),
            Value::Bv {
                width: 8,
                value: 0x2a,
            },
        )]
    );
}

#[test]
fn get_assertions_returns_scoped_snapshots() {
    use axeyum_solver::solve_smtlib_get_assertions;
    let text = "\
(set-option :global-declarations true)
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(assert (= x #x01))
(push 1)
(assert (= x #x02))
(get-assertions)
(pop 1)
(get-assertions)
(reset-assertions)
(assert (= x #x03))
(get-assertions)
";
    let snapshots = solve_smtlib_get_assertions(text, &config())
        .expect("assertion helper succeeds")
        .expect("script requested assertions");
    assert_eq!(
        snapshots,
        vec![
            vec!["(= x (_ bv1 8))".to_owned(), "(= x (_ bv2 8))".to_owned()],
            vec!["(= x (_ bv1 8))".to_owned()],
            vec!["(= x (_ bv3 8))".to_owned()],
        ]
    );
}

#[test]
fn get_assertions_ignores_check_sat_assuming_literals() {
    use axeyum_solver::solve_smtlib_get_assertions;
    let text = "\
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(assert (= x #x01))
(check-sat-assuming ((= x #x02)))
(get-assertions)
";
    let snapshots = solve_smtlib_get_assertions(text, &config())
        .expect("assertion helper succeeds")
        .expect("script requested assertions");
    assert_eq!(snapshots, vec![vec!["(= x (_ bv1 8))".to_owned()]]);
}

#[test]
fn get_assertions_is_none_without_requests() {
    use axeyum_solver::solve_smtlib_get_assertions;
    let text = "\
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(assert (= x #x01))
";
    assert_eq!(
        solve_smtlib_get_assertions(text, &config()).expect("assertion helper succeeds"),
        None
    );
}

/// Optimization (OMT): maximize/minimize an Int objective under linear bounds.
#[test]
fn optimize_integer_objective() {
    use axeyum_solver::{OptOutcome, optimize_smtlib};
    let text = "\
(set-logic QF_LIA)
(declare-const x Int)
(assert (<= x 10))
(assert (>= x 0))
(maximize x)
(minimize x)
(check-sat)
(get-objectives)
";
    let outcomes = optimize_smtlib(text, &config()).expect("optimizes");
    assert_eq!(outcomes.len(), 2);
    assert_eq!(outcomes[0], OptOutcome::Optimal(10), "max x in [0,10] = 10");
    assert_eq!(outcomes[1], OptOutcome::Optimal(0), "min x in [0,10] = 0");
}

/// OMT over a bit-vector objective (unsigned): maximize x with x <=u 100.
#[test]
fn optimize_bitvector_objective() {
    use axeyum_solver::{OptOutcome, optimize_smtlib};
    let text = "\
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(assert (bvule x #x64))
(maximize x)
(check-sat)
(get-objectives)
";
    let outcomes = optimize_smtlib(text, &config()).expect("optimizes");
    assert_eq!(
        outcomes[0],
        OptOutcome::Optimal(100),
        "max unsigned x <= 100 = 100"
    );
}

/// Enum datatype: `Color` with three nullary constructors. `c != red ∧ c != green`
/// forces `c = blue` (sat); the `(_ is C)` tester contradicting equality is unsat.
#[test]
fn enum_datatype_decides() {
    let sat = "\
(set-logic QF_DT)
(declare-datatypes ((Color 0)) (((red) (green) (blue))))
(declare-const c Color)
(assert (not (= c red)))
(assert (not (= c green)))
(check-sat)
";
    assert!(
        matches!(run(sat).result, CheckResult::Sat(_)),
        "c=blue is sat"
    );

    let unsat = "\
(set-logic QF_DT)
(declare-datatypes ((Color 0)) (((red) (green) (blue))))
(declare-const c Color)
(assert ((_ is red) c))
(assert (not (= c red)))
(check-sat)
";
    assert_eq!(
        run(unsat).result,
        CheckResult::Unsat,
        "is-red ∧ c≠red is unsat"
    );
}

/// Record datatype with selectors: `Pair` over bit-vectors. Constraining the
/// fields is satisfiable and `(get-value)` reads them back via the selectors.
#[test]
fn record_datatype_constructor_and_selectors() {
    use axeyum_ir::Value;
    use axeyum_solver::solve_smtlib_get_value;
    let text = "\
(set-logic QF_DT)
(declare-datatypes ((Pair 0)) (((mk (fst (_ BitVec 8)) (snd (_ BitVec 8))))))
(declare-const p Pair)
(assert (= (fst p) #x03))
(assert (= (snd p) #x05))
(check-sat)
(get-value ((fst p) (snd p)))
";
    let values = solve_smtlib_get_value(text, &config())
        .expect("decides")
        .expect("sat");
    assert_eq!(values[0], Value::Bv { width: 8, value: 3 });
    assert_eq!(values[1], Value::Bv { width: 8, value: 5 });
}

/// Recursive datatype (a list): `((_ is cons) l) ∧ hd(l) = 5` is satisfiable
/// (l = cons(5, _)); the native solver unfolds the recursive `tl` field into a
/// fresh child (relaxation), and the sat candidate replays (ADR-0022).
#[test]
fn recursive_datatype_list_decides() {
    let sat = "\
(set-logic QF_DT)
(declare-datatypes ((Lst 0)) (((cons (hd (_ BitVec 8)) (tl Lst)) (nil))))
(declare-const l Lst)
(assert ((_ is cons) l))
(assert (= (hd l) #x05))
(check-sat)
";
    assert!(
        matches!(run(sat).result, CheckResult::Sat(_)),
        "cons-headed list with hd=5 is sat"
    );

    // is-cons and is-nil are mutually exclusive: unsat.
    let unsat = "\
(set-logic QF_DT)
(declare-datatypes ((Lst 0)) (((cons (hd (_ BitVec 8)) (tl Lst)) (nil))))
(declare-const l Lst)
(assert ((_ is cons) l))
(assert ((_ is nil) l))
(check-sat)
";
    assert_eq!(
        run(unsat).result,
        CheckResult::Unsat,
        "cons and nil exclude"
    );
}

/// Lexicographic vs boxed optimization differ when objectives interact. With
/// x+y <= 10, x,y >= 0 and priorities (maximize y, maximize x):
/// - lexicographic: y=10 first, then x maximal subject to y=10 -> x=0  => [10, 0]
/// - boxed (independent): y=10 and x=10 independently               => [10, 10]
#[test]
fn lexicographic_optimization_differs_from_boxed() {
    use axeyum_solver::{OptOutcome, optimize_smtlib, optimize_smtlib_lexicographic};
    let text = "\
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(assert (<= (+ x y) 10))
(assert (>= x 0))
(assert (>= y 0))
(maximize y)
(maximize x)
(check-sat)
(get-objectives)
";
    let lex = optimize_smtlib_lexicographic(text, &config()).expect("lex optimizes");
    assert_eq!(
        lex,
        vec![OptOutcome::Optimal(10), OptOutcome::Optimal(0)],
        "lex"
    );

    let boxed = optimize_smtlib(text, &config()).expect("box optimizes");
    assert_eq!(
        boxed,
        vec![OptOutcome::Optimal(10), OptOutcome::Optimal(10)],
        "box"
    );
}

/// First slice of the SMT-LIB string front end (ADR-0029): a bounded `String`
/// is a packed bit-vector with a canonical well-formedness constraint, so string
/// equality decides through the bit-vector path. Find s with s == "ab" -> sat.
#[test]
fn decides_string_equality_sat() {
    let text = "\
(set-info :status sat)
(declare-const s String)
(assert (= s \"ab\"))
(check-sat)
";
    let outcome = run(text);
    assert!(
        matches!(outcome.result, CheckResult::Sat(_)),
        "s == \"ab\" must be sat, got {:?}",
        outcome.result
    );
}

/// Conflicting string equalities are unsat (s cannot be both "ab" and "ac").
#[test]
fn decides_string_equality_unsat() {
    let text = "\
(set-info :status unsat)
(declare-const s String)
(assert (= s \"ab\"))
(assert (= s \"ac\"))
(check-sat)
";
    let outcome = run(text);
    assert_eq!(
        outcome.result,
        CheckResult::Unsat,
        "s == \"ab\" ∧ s == \"ac\" must be unsat"
    );
}

/// String disequality is sound through the canonical packing: with s == "ab" and
/// s != t, a distinct t exists -> sat (the canonical-padding wf makes BV
/// disequality coincide with string disequality).
#[test]
fn decides_string_disequality_sat() {
    let text = "\
(set-info :status sat)
(declare-const s String)
(declare-const t String)
(assert (= s \"ab\"))
(assert (not (= s t)))
(check-sat)
";
    let outcome = run(text);
    assert!(
        matches!(outcome.result, CheckResult::Sat(_)),
        "s==\"ab\" ∧ s!=t must be sat, got {:?}",
        outcome.result
    );
}

/// `str.len` returns an Int (via `bv2nat`) composing with integer arithmetic
/// (ADR-0029). The SAT direction decides — useful for generating strings with
/// length properties. The conflicting direction **decides `unsat`** since the
/// `bv2nat`-linear blast (P2.7 A.2): every integer atom here is linear over
/// `bv2nat(len_field)` terms, so the query rewrites to an equivalent pure-BV
/// query the SAT path refutes — closing the former BV+LIA combination gap
/// (the gap-analysis "Gap 10" marker).
#[test]
fn str_len_sat_direction_decides() {
    let sat = run("\
(declare-const s String)
(assert (= (str.len s) 2))
(check-sat)
");
    assert!(
        matches!(sat.result, CheckResult::Sat(_)),
        "a length-2 string exists, got {:?}",
        sat.result
    );

    let sat2 = run("\
(declare-const s String)
(assert (= s \"ab\"))
(assert (= (str.len s) 2))
(check-sat)
");
    assert!(
        matches!(sat2.result, CheckResult::Sat(_)),
        "s==\"ab\" with len 2 must be sat, got {:?}",
        sat2.result
    );

    // Conflicting length: decided `unsat` via the bv2nat-linear blast.
    let conflict = run("\
(declare-const s String)
(assert (= s \"ab\"))
(assert (= (str.len s) 3))
(check-sat)
");
    assert!(
        matches!(conflict.result, CheckResult::Unsat),
        "len(\"ab\")==3 must decide unsat (P2.7 A.2), got {:?}",
        conflict.result
    );
}

/// `str.prefixof` is a pure bit-vector/Boolean formula over packed strings, so
/// it decides both sat and unsat (no Int/theory-combination gap). ADR-0029.
#[test]
fn decides_str_prefixof_both_directions() {
    // Ground truths.
    assert!(matches!(
        run("(assert (str.prefixof \"ab\" \"abc\"))\n(check-sat)\n").result,
        CheckResult::Sat(_)
    ));
    assert_eq!(
        run("(assert (str.prefixof \"ac\" \"abc\"))\n(check-sat)\n").result,
        CheckResult::Unsat,
        "\"ac\" is not a prefix of \"abc\""
    );
    // With a variable: s is a prefix of "abcd" and s == "ab" -> sat.
    assert!(matches!(
        run("\
(declare-const s String)
(assert (str.prefixof s \"abcd\"))
(assert (= s \"ab\"))
(check-sat)
")
        .result,
        CheckResult::Sat(_)
    ));
    // s == "xy" cannot be a prefix of "abc" -> unsat (decides, no gap).
    assert_eq!(
        run("\
(declare-const s String)
(assert (= s \"xy\"))
(assert (str.prefixof s \"abc\"))
(check-sat)
")
        .result,
        CheckResult::Unsat,
        "\"xy\" is not a prefix of \"abc\""
    );
}

/// `str.contains` (substring search) is pure BV/Bool over packed strings —
/// decides both directions (ADR-0029).
#[test]
fn decides_str_contains_both_directions() {
    // Ground truths.
    assert!(matches!(
        run("(assert (str.contains \"abcd\" \"bc\"))\n(check-sat)\n").result,
        CheckResult::Sat(_)
    ));
    assert_eq!(
        run("(assert (str.contains \"abcd\" \"bd\"))\n(check-sat)\n").result,
        CheckResult::Unsat,
        "\"bd\" is not a contiguous substring of \"abcd\""
    );
    // Empty string is contained in everything.
    assert!(matches!(
        run("(assert (str.contains \"ab\" \"\"))\n(check-sat)\n").result,
        CheckResult::Sat(_)
    ));
    // Variable haystack containing "xy" with s == "axyz" -> sat.
    assert!(matches!(
        run("\
(declare-const s String)
(assert (= s \"axyz\"))
(assert (str.contains s \"xy\"))
(check-sat)
")
        .result,
        CheckResult::Sat(_)
    ));
    // s == "ab" cannot contain "abc" (needle longer) -> unsat.
    assert_eq!(
        run("\
(declare-const s String)
(assert (= s \"ab\"))
(assert (str.contains s \"abc\"))
(check-sat)
")
        .result,
        CheckResult::Unsat,
        "a 2-byte string cannot contain a 3-byte substring"
    );
}

/// `str.suffixof` over packed strings — pure BV/Bool, decides both directions.
#[test]
fn decides_str_suffixof_both_directions() {
    assert!(matches!(
        run("(assert (str.suffixof \"cd\" \"abcd\"))\n(check-sat)\n").result,
        CheckResult::Sat(_)
    ));
    assert_eq!(
        run("(assert (str.suffixof \"ab\" \"abcd\"))\n(check-sat)\n").result,
        CheckResult::Unsat,
        "\"ab\" is a prefix, not a suffix, of \"abcd\""
    );
    // Variable: s == "world" and "rld" is a suffix -> sat.
    assert!(matches!(
        run("\
(declare-const s String)
(assert (= s \"world\"))
(assert (str.suffixof \"rld\" s))
(check-sat)
")
        .result,
        CheckResult::Sat(_)
    ));
}

/// `str.at` with a constant index returns the indexed character as a length-1
/// string (empty when out of range) — packed, canonical, decides both
/// directions (ADR-0029).
#[test]
fn decides_str_at_constant_index() {
    // s == "abc": s[1] == "b" sat, s[1] == "c" unsat.
    assert!(matches!(
        run("\
(declare-const s String)
(assert (= s \"abc\"))
(assert (= (str.at s 1) \"b\"))
(check-sat)
")
        .result,
        CheckResult::Sat(_)
    ));
    assert_eq!(
        run("\
(declare-const s String)
(assert (= s \"abc\"))
(assert (= (str.at s 1) \"c\"))
(check-sat)
")
        .result,
        CheckResult::Unsat,
        "s[1] is 'b', not 'c'"
    );
    // Out-of-range index yields the empty string.
    assert!(matches!(
        run("\
(declare-const s String)
(assert (= s \"abc\"))
(assert (= (str.at s 5) \"\"))
(check-sat)
")
        .result,
        CheckResult::Sat(_)
    ));
}

/// `str.++` over constant strings folds to a literal (ADR-0029): s == "foo"++"bar"
/// is sat with s=="foobar"; an over-bound concat is a clean error.
#[test]
fn decides_str_concat_of_constants() {
    assert!(matches!(
        run("\
(declare-const s String)
(assert (= s (str.++ \"foo\" \"bar\")))
(check-sat)
")
        .result,
        CheckResult::Sat(_)
    ));
    // The folded "foobar" really equals the literal: contains "oob".
    assert!(matches!(
        run("\
(declare-const s String)
(assert (= s (str.++ \"foo\" \"bar\")))
(assert (str.contains s \"oob\"))
(check-sat)
")
        .result,
        CheckResult::Sat(_)
    ));
    // Wrong concat result is unsat.
    assert_eq!(
        run("\
(declare-const s String)
(assert (= s (str.++ \"foo\" \"bar\")))
(assert (= s \"foobaz\"))
(check-sat)
")
        .result,
        CheckResult::Unsat
    );
}

/// `(get-proof)` on an in-fragment `QF_BV` `unsat` returns a checkable Alethe proof
/// that closes to the empty clause via `bitblast_*` + resolution.
#[test]
fn get_proof_returns_a_checkable_alethe_proof() {
    use axeyum_cnf::{check_alethe, parse_alethe};
    use axeyum_solver::solve_smtlib_get_proof;
    let text = "\
(set-logic QF_BV)
(declare-const a (_ BitVec 4))
(declare-const b (_ BitVec 4))
(assert (bvult a b))
(assert (bvult b a))
(check-sat)
(get-proof)
";
    assert!(
        solve_smtlib_get_proof(text, &config().with_timeout(std::time::Duration::ZERO))
            .expect("an expired proof request is a normal decline")
            .is_none()
    );
    let proof = solve_smtlib_get_proof(text, &config())
        .expect("decides")
        .expect("an Alethe proof for the unsat QF_BV script");
    assert!(
        proof.contains("bitblast_ult"),
        "uses the bitblast layer:\n{proof}"
    );
    assert!(
        proof.contains(":rule resolution"),
        "closes by resolution:\n{proof}"
    );
    // The textual proof round-trips and re-validates with the in-tree checker.
    let parsed = parse_alethe(&proof).expect("emitted Alethe parses");
    assert_eq!(check_alethe(&parsed), Ok(true), "proof re-checks to (cl)");
}

/// `(get-proof)` is `None` when the script is satisfiable.
#[test]
fn get_proof_is_none_when_sat() {
    use axeyum_solver::solve_smtlib_get_proof;
    let text = "\
(set-logic QF_BV)
(declare-const a (_ BitVec 4))
(assert (bvult a #xf))
(check-sat)
(get-proof)
";
    assert_eq!(
        solve_smtlib_get_proof(text, &config()).expect("decides"),
        None
    );
}

/// `(get-proof)` is `None` for an `unsat` whose refutation needs **shift
/// semantics** — outside every supported Alethe fragment. `a = 1 ∧ a≪1 = 0` is
/// unsat (1≪1 = 2 ≠ 0), but the `QF_BV` driver has no `bvshl` bitblast rule and the
/// EUF path (which treats `bvshl` as an opaque function) sees no contradiction, so
/// no fragment can prove it even though it is genuinely unsatisfiable.
#[test]
fn get_proof_is_none_outside_the_fragment() {
    use axeyum_solver::solve_smtlib_get_proof;
    let text = "\
(set-logic QF_BV)
(declare-const a (_ BitVec 4))
(assert (= a (_ bv1 4)))
(assert (= (bvshl a (_ bv1 4)) (_ bv0 4)))
(check-sat)
(get-proof)
";
    assert_eq!(
        solve_smtlib_get_proof(text, &config()).expect("decides"),
        None
    );
}

/// `(get-proof)` serves the **EUF** fragment: `a=b ∧ f(a)≠f(b)` is unsat by
/// congruence, and the returned proof closes by `eq_congruent`/resolution.
#[test]
fn get_proof_serves_the_euf_fragment() {
    use axeyum_cnf::{check_alethe, parse_alethe};
    use axeyum_solver::solve_smtlib_get_proof;
    let text = "\
(set-logic QF_UFBV)
(declare-const a (_ BitVec 8))
(declare-const b (_ BitVec 8))
(declare-fun f ((_ BitVec 8)) (_ BitVec 8))
(assert (= a b))
(assert (not (= (f a) (f b))))
(check-sat)
(get-proof)
";
    let proof = solve_smtlib_get_proof(text, &config())
        .expect("decides")
        .expect("an Alethe proof for the EUF congruence conflict");
    let parsed = parse_alethe(&proof).expect("emitted Alethe parses");
    assert_eq!(
        check_alethe(&parsed),
        Ok(true),
        "EUF proof re-checks to (cl)"
    );
}

/// `(get-proof)` serves the **`QF_LRA`** fragment: `x ≤ 0 ∧ x ≥ 1` is unsat, and the
/// returned proof is a Farkas `la_generic` refutation (re-checked by `check_alethe_lra`).
#[test]
fn get_proof_serves_the_lra_fragment() {
    use axeyum_cnf::parse_alethe;
    use axeyum_solver::{check_alethe_lra, solve_smtlib_get_proof};
    let text = "\
(set-logic QF_LRA)
(declare-const x Real)
(assert (<= x 0.0))
(assert (>= x 1.0))
(check-sat)
(get-proof)
";
    let proof = solve_smtlib_get_proof(text, &config())
        .expect("decides")
        .expect("an Alethe proof for the LRA conflict");
    assert!(
        proof.contains("la_generic"),
        "uses the Farkas layer:\n{proof}"
    );
    let parsed = parse_alethe(&proof).expect("emitted Alethe parses");
    assert_eq!(
        check_alethe_lra(&parsed),
        Ok(true),
        "LRA proof re-checks to (cl)"
    );
}

/// `(get-proof)` serves the **`QF_LIA`** fragment: `x ≤ 0 ∧ x ≥ 1` over the integers
/// is unsat, and the returned proof is a `lia_generic` refutation (re-checked by
/// `check_alethe_lra`; internally checkable only — Carcara holes `lia_generic`).
#[test]
fn get_proof_serves_the_lia_fragment() {
    use axeyum_cnf::parse_alethe;
    use axeyum_solver::{check_alethe_lra, solve_smtlib_get_proof};
    let text = "\
(set-logic QF_LIA)
(declare-const x Int)
(assert (<= x 0))
(assert (>= x 1))
(check-sat)
(get-proof)
";
    let proof = solve_smtlib_get_proof(text, &config())
        .expect("decides")
        .expect("an Alethe proof for the integer conflict");
    assert!(
        proof.contains("lia_generic"),
        "uses the integer Farkas layer:\n{proof}"
    );
    let parsed = parse_alethe(&proof).expect("emitted Alethe parses");
    assert_eq!(
        check_alethe_lra(&parsed),
        Ok(true),
        "LIA proof re-checks to (cl)"
    );
}

/// `(get-proof)` serves the **`QF_ABV`** read-over-write-same fragment: the
/// disequality `(select (store a i v) i) != v` is unsat by the ROW-same axiom, and
/// the returned proof re-checks in-tree AND names only rules the external Carcara
/// checker checks — the array step is `arrays_idx`, Carcara's own rule.
#[test]
fn get_proof_serves_the_array_row_same_fragment() {
    use axeyum_cnf::{check_alethe, parse_alethe};
    use axeyum_solver::solve_smtlib_get_proof;
    let text = "\
(set-logic QF_ABV)
(declare-const a (Array (_ BitVec 4) (_ BitVec 8)))
(declare-const i (_ BitVec 4))
(declare-const v (_ BitVec 8))
(assert (not (= (select (store a i v) i) v)))
(check-sat)
(get-proof)
";
    let proof = solve_smtlib_get_proof(text, &config())
        .expect("decides")
        .expect("an Alethe proof for the read-over-write-same conflict");
    assert!(
        proof.contains("arrays_idx"),
        "uses Carcara's own array axiom rule:\n{proof}"
    );
    let parsed = parse_alethe(&proof).expect("emitted Alethe parses");
    assert!(
        axeyum_cnf::non_carcara_checked_rules(&parsed).is_empty(),
        "every rule must be one Carcara checks, else the artifact is not portable \
         no matter what `portable_artifact` says:\n{proof}"
    );
    assert_eq!(
        check_alethe(&parsed),
        Ok(true),
        "array proof re-checks to (cl)"
    );
}

#[test]
fn reset_assertions_clears_assertions_not_a_no_op() {
    use axeyum_solver::solve_smtlib_incremental;
    // Without honoring reset-assertions, the third check-sat would see
    // x=5 ∧ x=6 ∧ x=7 and report UNSAT — solving a DIFFERENT problem than the
    // script asked. With it cleared, only `x=7` is active → sat.
    let text = "\
(set-option :global-declarations true)
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(assert (= x #x05))
(check-sat)
(assert (= x #x06))
(check-sat)
(reset-assertions)
(assert (= x #x07))
(check-sat)
";
    let results = solve_smtlib_incremental(text, &config()).expect("script decides");
    assert_eq!(results.len(), 3, "one result per check-sat");
    assert!(matches!(results[0], CheckResult::Sat(_)), "x=5 is sat");
    assert_eq!(results[1], CheckResult::Unsat, "x=5 ∧ x=6 is unsat");
    assert!(
        matches!(results[2], CheckResult::Sat(_)),
        "after reset-assertions, only x=7 is active → sat (not the stale contradiction)"
    );
}

#[test]
fn full_reset_is_rejected_not_silently_ignored() {
    use axeyum_solver::solve_smtlib_incremental;
    // `(reset)` (full reset incl. declarations) is not soundly supported in the
    // shared-arena model, so it must be REJECTED rather than treated as a no-op
    // (which would silently keep stale state).
    let text = "\
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(assert (= x #x05))
(reset)
(check-sat)
";
    let result = solve_smtlib_incremental(text, &config());
    assert!(
        result.is_err(),
        "full (reset) must be rejected, not silently ignored; got {result:?}"
    );
}

// --- str.update semantics (task #74) -----------------------------------------
//
// `(str.update s i t)` replaces the chars of `s` starting at position `i` with
// `t`, but only when `0 ≤ i < len(s)` (out of range → `s` unchanged), and the
// substituted region is clipped to `len(s)`. Semantics match cvc5/SMT-LIB
// exactly (the corpus is cvc5-regress; DISAGREE=0 is absolute).
//
// The bounded string path decides the SAT (positive-equality) direction: a
// negated-equality UNSAT over Int-arithmetic-bearing string ops routes through
// the int-blast ladder, which cannot prove unsat from "no bounded-width model"
// (true for `str.substr` too — a separate deep arc, not specific to update). So
// each ground check asserts the CORRECT bytes are producible (`(= update expr)`
// is sat iff the bytes match — replay-checked), paired with a guard that the
// WRONG bytes are NOT sat (the encoding does not vacuously match everything).

/// In-range update: position 1 of "AAAAAA" becomes 'B' → "ABAAAA".
#[test]
fn str_update_in_range_ground() {
    let ok =
        "(set-logic QF_S)\n(assert (= (str.update \"AAAAAA\" 1 \"B\") \"ABAAAA\"))\n(check-sat)\n";
    assert!(
        matches!(run(ok).result, CheckResult::Sat(_)),
        "update at 1 → ABAAAA"
    );
    // The wrong bytes (unchanged / off-by-one position) must NOT be satisfiable.
    let wrong =
        "(set-logic QF_S)\n(assert (= (str.update \"AAAAAA\" 1 \"B\") \"AAAAAA\"))\n(check-sat)\n";
    assert!(
        !matches!(run(wrong).result, CheckResult::Sat(_)),
        "must not equal unchanged"
    );
}

/// Negative index is out of range → `s` returned unchanged (no-op). Degenerate
/// `i` axis (Hard Rule): `i < 0` must NOT write.
#[test]
fn str_update_negative_index_is_noop() {
    let ok = "(set-logic QF_S)\n(assert (= (str.update \"AAAAAA\" (- 1) \"B\") \"AAAAAA\"))\n(check-sat)\n";
    assert!(
        matches!(run(ok).result, CheckResult::Sat(_)),
        "i<0 → unchanged"
    );
    let wrong = "(set-logic QF_S)\n(assert (= (str.update \"AAAAAA\" (- 1) \"B\") \"BAAAAA\"))\n(check-sat)\n";
    assert!(
        !matches!(run(wrong).result, CheckResult::Sat(_)),
        "i<0 must not write"
    );
}

/// Index == len(s) is out of range (positions are `0..len`) → unchanged.
#[test]
fn str_update_index_at_len_is_noop() {
    let ok =
        "(set-logic QF_S)\n(assert (= (str.update \"AAAAAA\" 6 \"B\") \"AAAAAA\"))\n(check-sat)\n";
    assert!(
        matches!(run(ok).result, CheckResult::Sat(_)),
        "i==len → unchanged"
    );
}

/// Index past len(s) → unchanged.
#[test]
fn str_update_index_past_len_is_noop() {
    let ok =
        "(set-logic QF_S)\n(assert (= (str.update \"AAAAAA\" 9 \"B\") \"AAAAAA\"))\n(check-sat)\n";
    assert!(
        matches!(run(ok).result, CheckResult::Sat(_)),
        "i>len → unchanged"
    );
}

/// The replacement is clipped to `len(s)`: updating position 5 of a length-6
/// string with "XY" writes only 'X' (position 5); the trailing 'Y' would land at
/// position 6 (past the end) and is dropped → "AAAAAX".
#[test]
fn str_update_tail_is_clipped() {
    let ok =
        "(set-logic QF_S)\n(assert (= (str.update \"AAAAAA\" 5 \"XY\") \"AAAAAX\"))\n(check-sat)\n";
    assert!(
        matches!(run(ok).result, CheckResult::Sat(_)),
        "tail clipped → AAAAAX"
    );
    // "AAAAAXY" (length 7, i.e. the un-clipped tail) must NOT be producible.
    let wrong = "(set-logic QF_S)\n(assert (= (str.update \"AAAAAA\" 5 \"XY\") \"AAAAAXY\"))\n(check-sat)\n";
    assert!(
        !matches!(run(wrong).result, CheckResult::Sat(_)),
        "update never grows the string"
    );
}

/// The corpus SAT shape (cvc5 `r1_QF_SLIA_update-ex1`): find `s` with
/// `(str.substr (str.update "AAAAAA" 1 s) 5 1) ≠ "A"`. Witness: any `s` pushing a
/// non-'A' to position 5 (e.g. `s = "BBBBB"`). The sat model is Seq-level
/// replay-checked, so a wrong-sat cannot slip through.
#[test]
fn str_update_symbolic_substr_is_sat() {
    let text = "\
(set-info :status sat)
(set-logic QF_SLIA)
(declare-fun s () String)
(assert (not (= (str.substr (str.update \"AAAAAA\" 1 s) 5 1) \"A\")))
(check-sat)
";
    assert!(
        matches!(run(text).result, CheckResult::Sat(_)),
        "symbolic str.update substr is sat (replay-checked)"
    );
}

// --- @int_div_by_zero / @mod_by_zero parse-skolem (cvc5 :parse-skolem-definitions) ---
//
// cvc5's skolem for the underspecified value of `(div x 0)`/`(mod x 0)`:
// `@int_div_by_zero(x) ≡ (div x 0)`. axeyum maps it back to its total, congruent
// div/mod-by-zero (task #40), so naming the skolem decides identically to writing
// `(div x 0)` directly.

/// The cvc5 `parse-skolem-test-int-div-by-zero` shape decides sat (matching cvc5
/// and `:status sat`): with `a > b`, `a ≠ b`, `b = div(a,0)`, the disjunction over
/// `@int_div_by_zero a` holds because `a > div(a,0)` forces `a ≠ div(a,0)`.
#[test]
fn int_div_by_zero_skolem_decides_sat() {
    let text = "(set-logic QF_NIA)\n(declare-fun b () Int)\n(declare-fun a () Int)\n\
                (assert (not (= a b)))\n(assert (not (<= a b)))\n(assert (= b (div a 0)))\n\
                (assert (or (not (= a (@int_div_by_zero a)))\
                            (not (>= (+ a (* (- 1) (@int_div_by_zero a))) 1))))\n(check-sat)\n";
    assert!(matches!(run(text).result, CheckResult::Sat(_)));
}

/// SOUNDNESS: `@int_div_by_zero` maps to the SAME congruent function as `(div _ 0)`,
/// so `@int_div_by_zero(a) = (div a 0)` must hold — asserting they differ is unsat.
#[test]
fn int_div_by_zero_skolem_equals_div_by_zero() {
    let text = "(set-logic QF_NIA)\n(declare-fun a () Int)\n\
                (assert (not (= (@int_div_by_zero a) (div a 0))))\n(check-sat)\n";
    assert_eq!(run(text).result, CheckResult::Unsat);
}

/// A `QF_SLIA` `ReDoS`-corpus shape: `postfixs` must be both a member of the empty
/// regex and nonempty. The result concatenation is a safe existential output
/// definition, but the membership contradiction fires before model construction.
#[test]
fn redos_empty_postfix_positive_length_decides_unsat() {
    let text = r#"
(set-info :status unsat)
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
    assert_eq!(run(text).result, CheckResult::Unsat);

    let mut script = parse_script(text).expect("parse ReDoS-shaped membership script");
    assert!(
        script
            .membership_problem
            .as_ref()
            .expect("membership subset")
            .complete
    );
    assert_eq!(
        membership_verdict(&mut script, &config()),
        Some(CheckResult::Unsat),
        "checked subset UNSAT must prove the full conjunction UNSAT"
    );
}

/// The satisfiable half of the same `ReDoS` shape needs a witness far beyond the
/// historical 4,096-character cap. The native-loop constructor checks one unit,
/// repeats it exactly 5,000 times, then lifts the two membership witnesses through
/// `result = attack ++ postfixs`.
#[test]
fn redos_large_loop_and_output_definition_decide_sat() {
    let text = r#"
(set-info :status sat)
(set-logic QF_SLIA)
(declare-const result String)
(declare-const attack String)
(declare-const postfixs String)
(declare-const prefix RegLan)
(declare-const infix RegLan)
(declare-const postfix RegLan)
(assert (str.in_re attack (re.++ prefix ((_ re.loop 5000 5000) infix) postfix)))
(assert (= prefix (str.to_re "p")))
(assert (= infix (str.to_re "i")))
(assert (= postfix (str.to_re "!")))
(assert (str.in_re postfixs postfix))
(assert (>= (str.len postfixs) 1))
(assert (= result (str.++ attack postfixs)))
(check-sat)
"#;
    assert!(matches!(run(text).result, CheckResult::Sat(_)));

    let mut script = parse_script(text).expect("parse satisfiable ReDoS-shaped script");
    assert!(
        script
            .membership_problem
            .as_ref()
            .expect("membership problem")
            .complete
    );
    assert!(matches!(
        membership_verdict(&mut script, &config()),
        Some(CheckResult::Sat(_))
    ));
}

/// `StringFuzz` combines regex languages with a ground `str.to_int` result. The
/// decimal preimage is an exact regex, so a non-decimal language is certified
/// empty rather than left as `unknown`.
#[test]
fn regex_membership_refutes_incompatible_to_int_value() {
    let text = r#"
(set-logic QF_SLIA)
(declare-const x String)
(assert (str.in_re x (re.+ (str.to_re "not-a-number"))))
(assert (= (str.to_int x) 14))
(check-sat)
"#;
    assert_eq!(run(text).result, CheckResult::Unsat);

    let mut script = parse_script(text).expect("parse to_int membership script");
    assert!(
        script
            .membership_problem
            .as_ref()
            .expect("membership problem")
            .complete
    );
    assert_eq!(
        membership_verdict(&mut script, &config()),
        Some(CheckResult::Unsat)
    );
}

/// Leading zeroes are valid decimal representations, so `0014` must remain a
/// satisfiable witness for `str.to_int x = 14`.
#[test]
fn regex_membership_to_int_keeps_leading_zero_witness() {
    let text = r#"
(set-logic QF_SLIA)
(declare-const x String)
(assert (str.in_re x (str.to_re "0014")))
(assert (= 14 (str.to_int x)))
(check-sat)
"#;
    let mut script = parse_script(text).expect("parse leading-zero membership script");
    assert!(
        script
            .membership_problem
            .as_ref()
            .expect("membership problem")
            .complete
    );
    assert!(matches!(
        membership_verdict(&mut script, &config()),
        Some(CheckResult::Sat(_))
    ));
}

/// Fixed string lengths are exact membership constraints in either equality
/// orientation.  The derivative route may therefore refute a length that the
/// regex cannot generate, while retaining a replay-checked satisfiable control.
#[test]
fn regex_membership_decides_exact_length_equalities() {
    for length_assertion in ["(= (str.len x) 3)", "(= 3 (str.len x))"] {
        let text = format!(
            "(set-logic QF_SLIA)\n\
             (declare-const x String)\n\
             (assert (str.in_re x (re.* (str.to_re \"ab\"))))\n\
             (assert {length_assertion})\n\
             (check-sat)\n"
        );
        assert_eq!(run(&text).result, CheckResult::Unsat);

        let mut script = parse_script(&text).expect("exact-length membership script parses");
        assert_eq!(
            membership_verdict(&mut script, &config()),
            Some(CheckResult::Unsat),
            "the certified membership route must own the refutation"
        );
    }

    let sat = r#"
(set-logic QF_SLIA)
(declare-const x String)
(assert (str.in_re x (re.* (str.to_re "ab"))))
(assert (= (str.len x) 4))
(check-sat)
"#;
    let mut script = parse_script(sat).expect("satisfiable exact-length script parses");
    assert!(matches!(
        membership_verdict(&mut script, &config()),
        Some(CheckResult::Sat(_))
    ));
}

/// Literal disequality is exactly a negative singleton-language constraint.
/// Exercise both equality orientations, an empty intersection, and a surviving
/// witness so the route is guarded in both verdict directions.
#[test]
fn regex_membership_decides_literal_disequalities() {
    for disequality in ["(not (= x \"ab\"))", "(not (= \"ab\" x))"] {
        let unsat = format!(
            "(set-logic QF_SLIA)\n\
             (declare-const x String)\n\
             (assert (str.in_re x (str.to_re \"ab\")))\n\
             (assert {disequality})\n\
             (check-sat)\n"
        );
        let mut script = parse_script(&unsat).expect("disequality contradiction parses");
        assert_eq!(
            membership_verdict(&mut script, &config()),
            Some(CheckResult::Unsat)
        );
        assert_eq!(run(&unsat).result, CheckResult::Unsat);
    }

    let sat = r#"
(set-logic QF_SLIA)
(declare-const x String)
(assert (str.in_re x (re.union (str.to_re "ab") (str.to_re "cd"))))
(assert (not (= x "ab")))
(check-sat)
"#;
    let mut script = parse_script(sat).expect("satisfiable literal disequality parses");
    assert!(matches!(
        membership_verdict(&mut script, &config()),
        Some(CheckResult::Sat(_))
    ));
    assert!(matches!(run(sat).result, CheckResult::Sat(_)));
}

#[test]
fn regex_membership_keeps_cheap_length_refutation_with_huge_exclusion() {
    let text = r#"
(set-logic QF_SLIA)
(declare-const x String)
(assert (str.in_re x (str.to_re "abc")))
(assert (= (str.len x) 2))
(assert (not (= x "this exclusion is intentionally much longer than two")))
(check-sat)
"#;
    let mut script = parse_script(text).expect("length contradiction parses");
    assert_eq!(
        membership_verdict(&mut script, &config()),
        Some(CheckResult::Unsat)
    );
}

/// Exact variable equalities form one membership class. Contradictory languages
/// are refuted, while SAT binds every alias to the same replay-checked witness.
#[test]
fn regex_membership_decides_variable_equality_classes() {
    let unsat = r#"
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(declare-const z String)
(assert (str.in_re x (str.to_re "a")))
(assert (= x y))
(assert (= z y))
(assert (str.in_re z (str.to_re "b")))
(check-sat)
"#;
    let mut script = parse_script(unsat).expect("incompatible equality class parses");
    assert_eq!(
        membership_verdict(&mut script, &config()),
        Some(CheckResult::Unsat)
    );
    assert_eq!(run(unsat).result, CheckResult::Unsat);

    let conflicting_pins = r#"
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(assert (str.in_re x re.all))
(assert (= x "a"))
(assert (= x y))
(assert (= y "b"))
(check-sat)
"#;
    let mut script = parse_script(conflicting_pins).expect("conflicting alias pins parse");
    assert_eq!(
        membership_verdict(&mut script, &config()),
        Some(CheckResult::Unsat)
    );

    let sat = r#"
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(assert (str.in_re x (re.union (str.to_re "a") (str.to_re "b"))))
(assert (str.in_re y (str.to_re "b")))
(assert (= x y))
(check-sat)
"#;
    let mut script = parse_script(sat).expect("satisfiable equality class parses");
    let class = &script
        .membership_problem
        .as_ref()
        .expect("membership problem")
        .vars[0];
    let primary = class.sym.expect("declared primary symbol");
    let alias = class.aliases[0];
    let Some(CheckResult::Sat(model)) = membership_verdict(&mut script, &config()) else {
        panic!("equality class must have a checked witness");
    };
    assert_eq!(model.get(primary), model.get(alias));
    assert!(model.get(primary).is_some(), "both aliases must be bound");
    assert!(matches!(run(sat).result, CheckResult::Sat(_)));
}

/// Ordered `str.to_int` constraints are exact regular-language preimages. The
/// SAT control over a non-decimal language pins the SMT-LIB `-1` convention.
#[test]
fn regex_membership_decides_to_int_comparisons() {
    let nondigit_gt = r#"
(set-logic QF_SLIA)
(declare-const x String)
(assert (str.in_re x (re.+ (str.to_re "word"))))
(assert (> (str.to_int x) 2))
(check-sat)
"#;
    let mut script = parse_script(nondigit_gt).expect("non-decimal greater-than parses");
    assert_eq!(
        membership_verdict(&mut script, &config()),
        Some(CheckResult::Unsat)
    );
    assert_eq!(run(nondigit_gt).result, CheckResult::Unsat);

    let decimal_gt = r#"
(set-logic QF_SLIA)
(declare-const x String)
(assert (str.in_re x (re.+ (re.range "0" "9"))))
(assert (< 2 (str.to_int x)))
(check-sat)
"#;
    let mut script = parse_script(decimal_gt).expect("decimal greater-than parses");
    assert!(matches!(
        membership_verdict(&mut script, &config()),
        Some(CheckResult::Sat(_))
    ));

    let nondigit_le = r#"
(set-logic QF_SLIA)
(declare-const x String)
(assert (str.in_re x (str.to_re "not-a-number")))
(assert (<= (str.to_int x) 2))
(check-sat)
"#;
    let mut script = parse_script(nondigit_le).expect("non-decimal less-than parses");
    assert!(matches!(
        membership_verdict(&mut script, &config()),
        Some(CheckResult::Sat(_))
    ));

    let too_large = r#"
(set-logic QF_SLIA)
(declare-const x String)
(assert (str.in_re x (str.to_re "12")))
(assert (> 2 (str.to_int x)))
(check-sat)
"#;
    let mut script = parse_script(too_large).expect("reversed less-than parses");
    assert_eq!(
        membership_verdict(&mut script, &config()),
        Some(CheckResult::Unsat)
    );
}

#[test]
fn regex_membership_ground_false_refutes_unsupported_dynamic_regex() {
    let unsat = r"
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(assert (str.in_re x ((_ re.loop 1 2) (str.to_re (str.++ x y)))))
(assert (= 0 6))
(check-sat)
";
    let mut script = parse_script(unsat).expect("ground contradiction parses");
    assert_eq!(
        membership_verdict(&mut script, &config()),
        Some(CheckResult::Unsat)
    );
    assert_eq!(run(unsat).result, CheckResult::Unsat);

    let incomplete_sat_control = r"
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(assert (str.in_re x ((_ re.loop 1 2) (str.to_re (str.++ x y)))))
(assert (= 6 6))
(check-sat)
";
    assert!(
        parse_script(incomplete_sat_control).is_err(),
        "a true ground fact must not make an unsupported membership claimable"
    );
}

#[test]
fn regex_membership_decides_literal_prefix_languages() {
    let incompatible = r#"
(set-logic QF_SLIA)
(declare-const x String)
(assert (str.in_re x (re.* (re.range "a" "b"))))
(assert (str.prefixof "1" x))
(check-sat)
"#;
    let mut script = parse_script(incompatible).expect("prefix contradiction parses");
    assert_eq!(
        membership_verdict(&mut script, &config()),
        Some(CheckResult::Unsat)
    );

    let variable_prefix_sat = r#"
(set-logic QF_SLIA)
(declare-const x String)
(assert (str.in_re x re.all))
(assert (str.prefixof x "ab"))
(assert (not (= x "a")))
(check-sat)
"#;
    let mut script = parse_script(variable_prefix_sat).expect("finite prefix language parses");
    assert!(matches!(
        membership_verdict(&mut script, &config()),
        Some(CheckResult::Sat(_))
    ));

    let negated = r#"
(set-logic QF_SLIA)
(declare-const x String)
(assert (str.in_re x (str.to_re "abc")))
(assert (not (str.prefixof "ab" x)))
(check-sat)
"#;
    let mut script = parse_script(negated).expect("negated prefix language parses");
    assert_eq!(
        membership_verdict(&mut script, &config()),
        Some(CheckResult::Unsat)
    );
}

#[test]
fn regex_membership_decides_cross_variable_length_couplings() {
    let length_unsat = r#"
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(assert (str.in_re x (re.* (str.to_re "a"))))
(assert (str.in_re y (re.* (str.to_re "bb"))))
(assert (= (str.len x) 3))
(assert (= (str.len x) (str.len y)))
(check-sat)
"#;
    let mut script = parse_script(length_unsat).expect("cross-length contradiction parses");
    assert_eq!(
        membership_verdict(&mut script, &config()),
        Some(CheckResult::Unsat)
    );

    let nondecimal_unsat = r#"
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(assert (str.in_re x (re.+ (str.to_re "letters"))))
(assert (str.in_re y re.all))
(assert (= (str.to_int x) (str.len y)))
(check-sat)
"#;
    let mut script = parse_script(nondecimal_unsat).expect("non-decimal coupling parses");
    assert_eq!(
        membership_verdict(&mut script, &config()),
        Some(CheckResult::Unsat)
    );

    let unresolved_sat = r#"
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(assert (str.in_re x (re.+ (re.range "0" "9"))))
(assert (str.in_re y re.all))
(assert (= (str.to_int x) (str.len y)))
(check-sat)
"#;
    let mut script = parse_script(unresolved_sat).expect("satisfiable coupling parses");
    assert_eq!(
        membership_verdict(&mut script, &config()),
        None,
        "necessary decimal subset must not claim SAT for an unresolved value equality"
    );
}

#[test]
fn regex_membership_refutes_nonempty_part_of_empty_concat() {
    let text = r#"
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(assert (str.in_re x re.all))
(assert (= (str.++ x y) ""))
(assert (= (str.len y) 1))
(check-sat)
"#;
    let mut script = parse_script(text).expect("empty concatenation contradiction parses");
    assert_eq!(
        membership_verdict(&mut script, &config()),
        Some(CheckResult::Unsat)
    );

    let sat = r#"
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(assert (str.in_re x re.all))
(assert (= "" (str.++ x y)))
(check-sat)
"#;
    let mut script = parse_script(sat).expect("satisfiable empty concatenation parses");
    assert!(matches!(
        membership_verdict(&mut script, &config()),
        Some(CheckResult::Sat(_))
    ));
}

/// The Noetzli small-rewrite corpus asserts the negation of exact SMT-LIB string
/// identities. Normalize these before the bounded encoder expands them: each row
/// is a genuine, bound-independent contradiction.
#[test]
fn string_rewrite_identities_close_noetzli_regressions() {
    let regressions = [
        r#"
(set-logic QF_SLIA)
(declare-const x String)
(declare-const z Int)
(assert (not (= (str.suffixof x (str.substr "A" z z)) (= x ""))))
(check-sat)
"#,
        r"
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(assert (not (= (str.contains x (str.replace x x y)) (str.contains x y))))
(check-sat)
",
        r#"
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(assert (not (= (str.prefixof x (str.replace x "" y))
                (str.prefixof x (str.++ y x)))))
(check-sat)
"#,
        r#"
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(assert (not (= (str.++ x (str.++ "" y)) (str.++ x y))))
(check-sat)
"#,
        r"
(set-logic QF_SLIA)
(declare-const x String)
(declare-const z Int)
(assert (not (= (str.at x (- z 0)) (str.at x z))))
(check-sat)
",
        r#"
(set-logic QF_SLIA)
(declare-const z Int)
(assert (not (= (str.at "B" (- z z)) "B")))
(check-sat)
"#,
        r"
(set-logic QF_SLIA)
(declare-const x String)
(declare-const z Int)
(assert (not (= (str.substr x (str.indexof x x 0) z)
                (str.substr x 0 z))))
(check-sat)
",
        r#"
(set-logic QF_SLIA)
(declare-const x String)
(assert (not (= (str.replace "A" "B" x) "A")))
(check-sat)
"#,
        r#"
(set-logic QF_SLIA)
(declare-const x String)
(declare-const z Int)
(assert (not (= (str.at x (str.indexof "" "B" z)) "")))
(check-sat)
"#,
        r#"
(set-logic QF_SLIA)
(assert (not (= (str.at "B" (+ 1 1)) "")))
(check-sat)
"#,
    ];
    for text in regressions {
        assert_eq!(run(text).result, CheckResult::Unsat, "{text}");
    }
}

/// PyEx-style symbolic execution encodes a Boolean string predicate as the
/// integer indicator `(ite predicate 1 0)`. Comparing that indicator with `0`
/// or `1` must expose the original predicate before the bounded-string gate, so
/// contradictory indicator tests close instead of declining.
#[test]
fn integer_ite_indicators_expose_string_predicates() {
    let unsat = r"
(set-logic QF_SLIA)
(declare-const s String)
(assert (not (= (ite (= (str.len s) 8) 1 0) 0)))
(assert (= 0 (ite (= (str.len s) 8) 1 0)))
(check-sat)
";
    assert_eq!(run(unsat).result, CheckResult::Unsat);

    let sat = r"
(set-logic QF_SLIA)
(declare-const s String)
(assert (= (ite (= (str.len s) 8) 7 9) 9))
(check-sat)
";
    assert!(matches!(run(sat).result, CheckResult::Sat(_)));
}

/// A satisfiable retained subset cannot justify `sat` when a dropped conjunct
/// exists. Here the dropped self-disequality makes the full script unsatisfiable;
/// the membership-only route must decline rather than expose its local witness.
#[test]
fn incomplete_membership_subset_never_claims_sat() {
    let text = r#"
(set-logic QF_SLIA)
(declare-const s String)
(declare-const result String)
(declare-const r RegLan)
(assert (= r (str.to_re "a")))
(assert (str.in_re s r))
(assert (not (= result result)))
(check-sat)
"#;
    let mut script = parse_script(text).expect("parse incomplete membership script");
    assert!(
        !script
            .membership_problem
            .as_ref()
            .expect("membership subset")
            .complete
    );
    assert_eq!(
        membership_verdict(&mut script, &config()),
        None,
        "subset SAT must decline when any asserted conjunct was dropped"
    );
}

/// A would-be output definition is not existential when its output is constrained
/// elsewhere. The parser marks the membership subset incomplete, so its local
/// witnesses can never escape as a `sat` verdict.
#[test]
fn constrained_concat_output_keeps_membership_sat_incomplete() {
    let text = r#"
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(declare-const result String)
(assert (str.in_re x (str.to_re "a")))
(assert (str.in_re y (str.to_re "b")))
(assert (= result (str.++ x y)))
(assert (= result "wrong"))
(check-sat)
"#;
    let mut script = parse_script(text).expect("parse constrained output script");
    assert!(
        !script
            .membership_problem
            .as_ref()
            .expect("membership subset")
            .complete
    );
    assert_eq!(
        membership_verdict(&mut script, &config()),
        None,
        "a constrained output is not a safe existential model definition"
    );
}

/// The multi-query shapes a general-purpose CLI must answer, pinned against z3.
///
/// Gap #3 of `docs/plan/gap-analysis-smt-solvers-2026-08-21.md`: measured
/// 2026-08-21, the shipped CLI answered a single **`unknown`** to a script that
/// `z3` answered with three verdicts. Nothing was missing from the solver —
/// `solve_smtlib_incremental` decided it correctly all along, and no
/// user-facing entry point reached it. `examples/axeyum_cli.rs` now does.
///
/// Both scripts below were run against `z3` 4.13.3 on 2026-08-21 and the
/// expected verdicts are its output, not this solver's. That is the point of
/// pinning them: a differential result recorded once is worth more than an
/// assertion that we agree with ourselves.
#[test]
fn incremental_scripts_answer_one_verdict_per_check_sat() {
    let config = SolverConfig::new().with_timeout(Duration::from_secs(10));

    // push/pop scoping: the inner scope contradicts, and popping it recovers.
    let scoped = r"(set-logic QF_LIA)
        (declare-fun x () Int)
        (assert (> x 5))
        (check-sat)
        (push 1)
        (assert (< x 3))
        (check-sat)
        (pop 1)
        (check-sat)";
    let results = solve_smtlib_incremental(scoped, &config).expect("the script decides");
    let verdicts: Vec<_> = results.iter().map(verdict_label).collect();
    assert_eq!(
        verdicts,
        ["sat", "unsat", "sat"],
        "push/pop scoping (z3 4.13.3 agrees)"
    );

    // `check-sat-assuming`: assumptions bind for one query and are not retained.
    // The third query must be `sat` even though the second was `unsat` WITH the
    // same `q` present — that is exactly the non-retention property.
    let assuming = r"(set-logic QF_LIA)
        (declare-fun x () Int)
        (declare-fun p () Bool)
        (declare-fun q () Bool)
        (assert (=> p (> x 10)))
        (assert (=> q (< x 0)))
        (check-sat-assuming (p))
        (check-sat-assuming (p q))
        (check-sat-assuming (q))
        (check-sat)";
    let results = solve_smtlib_incremental(assuming, &config).expect("the script decides");
    let verdicts: Vec<_> = results.iter().map(verdict_label).collect();
    assert_eq!(
        verdicts,
        ["sat", "unsat", "sat", "sat"],
        "check-sat-assuming (z3 4.13.3 agrees)"
    );
}

fn verdict_label(result: &CheckResult) -> &'static str {
    match result {
        CheckResult::Sat(_) => "sat",
        CheckResult::Unsat => "unsat",
        CheckResult::Unknown(_) => "unknown",
    }
}

/// The text optimizer must not silently replace its caller's resource limits.
#[test]
fn optimize_front_doors_honor_zero_budget() {
    use axeyum_solver::{OptOutcome, optimize_smtlib, optimize_smtlib_lexicographic};
    let script = "(declare-const x (_ BitVec 8)) (assert (bvule x #x64))
                  (maximize x) (minimize x) (check-sat)";
    let zero = config().with_timeout(std::time::Duration::ZERO);
    let boxed = optimize_smtlib(script, &zero).expect("bounded optimization");
    assert_eq!(boxed.len(), 2);
    assert!(
        boxed
            .iter()
            .all(|outcome| matches!(outcome, OptOutcome::Unknown(_))),
        "{boxed:?}"
    );
    let lex = optimize_smtlib_lexicographic(script, &zero).expect("bounded lex optimization");
    assert_eq!(
        lex.len(),
        1,
        "a stopped predecessor cannot constrain its successors"
    );
    assert!(matches!(lex[0], OptOutcome::Unknown(_)), "{lex:?}");
    assert_eq!(
        optimize_smtlib(script, &config()).unwrap(),
        vec![OptOutcome::Optimal(100), OptOutcome::Optimal(0)]
    );
}

#[test]
fn lex_optimization_stops_at_an_unbounded_predecessor() {
    use axeyum_solver::{OptOutcome, optimize_smtlib, optimize_smtlib_lexicographic};
    let script = "(declare-const x Int) (declare-const y Int)
                  (assert (<= y 3)) (maximize x) (maximize y) (check-sat)";
    assert_eq!(
        optimize_smtlib_lexicographic(script, &config()).unwrap(),
        vec![OptOutcome::Unbounded]
    );
    assert_eq!(
        optimize_smtlib(script, &config()).unwrap(),
        vec![OptOutcome::Unbounded, OptOutcome::Optimal(3)]
    );
}

/// The optional preprocessor cost comparison must not construct an oversized
/// original circuit when the reduced query has an inexpensive replayed witness.
#[test]
fn oversized_cost_comparison_does_not_starve_a_reduced_witness() {
    let text = "(set-logic QF_BV) (declare-const p (_ BitVec 8192))
                (declare-const q (_ BitVec 8192))
                (assert (= (bvmul p q) (_ bv1 8192))) (check-sat)";
    let result = solve_smtlib(text, &config().with_timeout(Duration::from_secs(1)))
        .expect("oversized encoding is a classified result");
    assert!(matches!(result.result, CheckResult::Sat(_)), "{result:?}");
}

#[test]
fn bounded_string_optimization_cannot_certify_infeasibility_or_optimality() {
    use axeyum_solver::{OptOutcome, UnknownKind, optimize_smtlib, optimize_smtlib_lexicographic};
    // Thirty leading zeroes followed by 1000000001 satisfy the first query.
    for script in [
        "(declare-const s String)(declare-const n Int)(assert (= n (str.to_int s)))
         (assert (> n 1000000000))(assert (= (str.len s) 40))(maximize n)(minimize n)(check-sat)",
        "(declare-const s String)(declare-const x (_ BitVec 8))
         (maximize (str.len s))(minimize x)(check-sat)",
    ] {
        let boxed = optimize_smtlib(script, &config()).unwrap();
        let lex = optimize_smtlib_lexicographic(script, &config()).unwrap();
        assert_eq!(boxed.len(), 2);
        assert_eq!(lex.len(), 1);
        for result in boxed.iter().chain(&lex) {
            assert!(
                matches!(result, OptOutcome::Unknown(r) if r.kind == UnknownKind::Incomplete),
                "{result:?}"
            );
        }
    }
}

#[test]
fn string_escapes_require_unsigned_hex_digits() {
    for (literal, expected) in [
        (r"\u+041", false),
        (r"\u{+41}", false),
        (r"\u0041", true),
        (r"\u{41}", true),
    ] {
        let input = format!(r#"(set-logic QF_S)(assert (= "{literal}" "A"))(check-sat)"#);
        let outcome = run(&input).result;
        assert!(matches!(
            (expected, outcome),
            (true, CheckResult::Sat(_)) | (false, CheckResult::Unsat)
        ));
    }
}

#[test]
fn source_word_witnesses_are_checked_against_the_original_query() {
    use axeyum_ir::{Sort, Value};
    use axeyum_solver::solve_smtlib_with_model;
    let cases = [
        (
            include_str!(
                "../../../corpus/regression/cvc5/qf_s/cvc5__cli__regress0__strings__bug001.smt2"
            ),
            "x",
            false,
        ),
        (
            include_str!(
                "../../../corpus/regression/cvc5/qf_s/cvc5__cli__regress0__strings__issue9784.smt2"
            ),
            "c",
            true,
        ),
        (
            include_str!(
                "../../../corpus/regression/cvc5/qf_s/cvc5__cli__regress1__strings__bug615.smt2"
            ),
            "s",
            false,
        ),
        (
            include_str!(
                "../../../corpus/regression/cvc5/qf_s/cvc5__cli__regress1__strings__bug768.smt2"
            ),
            "f0",
            false,
        ),
        (
            include_str!(
                "../../../corpus/regression/cvc5/qf_slia/cvc5__cli__regress0__strings__issue6681-split-eq-strip-l.smt2"
            ),
            "a",
            false,
        ),
        (
            include_str!(
                "../../../corpus/regression/cvc5/qf_slia/cvc5__cli__regress1__strings__simple-re-consume.smt2"
            ),
            "x",
            false,
        ),
        (
            include_str!(
                "../../../corpus/regression/cvc5/qf_slia/cvc5__cli__regress2__strings__range-perf.smt2"
            ),
            "x",
            false,
        ),
    ];
    for (text, variable, invalidate_with_empty) in cases {
        let mut solved = solve_smtlib_with_model(text, &config()).unwrap();
        assert!(solved.model.is_none(), "expected a source-only case");
        assert_eq!(solved.replay_source_words(), Some(true), "{text}");
        let word = solved
            .script
            .arena
            .find_internal_symbol(&format!("!weq!{variable}"))
            .unwrap();
        let CheckResult::Sat(model) = &mut solved.outcome.result else {
            panic!("{text}")
        };
        let invalid = if invalidate_with_empty {
            Vec::new()
        } else {
            vec![Value::from_scalar_code(
                Sort::BitVec(Sort::STRING_ELEM_WIDTH),
                0x2ffff,
            )]
        };
        model.set(word, Value::Seq(invalid));
        assert_eq!(solved.replay_source_words(), Some(false), "{text}");
        let CheckResult::Sat(model) = &mut solved.outcome.result else {
            unreachable!()
        };
        model.set(
            word,
            Value::Seq(vec![Value::from_scalar_code(Sort::BitVec(8), 65)]),
        );
        assert_eq!(solved.replay_source_words(), None, "{text}");
    }
}

#[test]
fn word_replay_recomputes_membership_even_when_the_proxy_satisfies_the_formula() {
    use axeyum_ir::{Sort, Value};
    use axeyum_solver::{check_model, solve_smtlib_with_model};
    let input = include_str!(
        "../../../corpus/regression/cvc5/qf_s/cvc5__cli__regress0__strings__issue9784.smt2"
    );
    let mut solved = solve_smtlib_with_model(input, &SolverConfig::default()).unwrap();
    assert_eq!(solved.replay_word_skeleton(), Some(true));
    let operand = solved.script.word_skeleton_memberships[0].1;
    let CheckResult::Sat(model) = &mut solved.outcome.result else {
        panic!("expected SAT")
    };
    model.set(operand, Value::Seq(Vec::new()));
    assert!(check_model(&solved.script.arena, &solved.script.word_skeleton, model).unwrap());
    assert_eq!(solved.replay_word_skeleton(), Some(false));
    let CheckResult::Sat(model) = &mut solved.outcome.result else {
        unreachable!()
    };
    model.set(
        operand,
        Value::Seq(vec![Value::from_scalar_code(Sort::BitVec(8), 65)]),
    );
    assert_eq!(solved.replay_word_skeleton(), None);
    let mut solved = solve_smtlib_with_model(input, &SolverConfig::default()).unwrap();
    solved.script.word_skeleton_opaque_terms = 1;
    assert_eq!(solved.replay_word_skeleton(), None);
    solved.script.word_skeleton_opaque_terms = 0;
    solved.script.word_skeleton.clear();
    assert_eq!(solved.replay_word_skeleton(), None);
}

#[test]
fn fallback_membership_replay_requires_the_actual_word_and_proxy() {
    use axeyum_ir::{Sort, TermNode, Value};
    use axeyum_solver::solve_smtlib_with_model;
    let src = r#"(set-logic QF_S)(declare-const x String)
        (assert (not (str.in_re x (str.to_re "\u{100}"))))
        (check-sat)(declare-const later String)"#;
    let mut solved = solve_smtlib_with_model(src, &SolverConfig::default()).unwrap();
    assert!(solved.script.word_only_fallback.is_some());
    assert!(solved.assertions.is_empty());
    assert_eq!(solved.replay_word_skeleton(), Some(true));
    let [(name, id)] = solved.script.fallback_membership_symbols() else {
        panic!("expected only the declaration before the check")
    };
    assert_eq!(name, "x");
    let id = *id;
    let (atom, operand, _) = &solved.script.word_skeleton_memberships[0];
    assert_eq!(id, *operand);
    let TermNode::Symbol(proxy) = *solved.script.arena.node(*atom) else {
        panic!()
    };
    let replace = |s: &mut axeyum_solver::SmtLibSolved, sym, value| {
        let CheckResult::Sat(model) = &mut s.outcome.result else {
            panic!()
        };
        model.set(sym, value);
    };
    replace(&mut solved, proxy, Value::Bool(true));
    assert_eq!(solved.replay_word_skeleton(), Some(false));
    replace(&mut solved, proxy, Value::Bool(false));
    let char_value = |width| Value::Seq(vec![Value::from_scalar_code(Sort::BitVec(width), 256)]);
    replace(&mut solved, id, char_value(Sort::STRING_ELEM_WIDTH));
    assert_eq!(solved.replay_word_skeleton(), Some(false));
    replace(&mut solved, id, char_value(16));
    assert_eq!(solved.replay_word_skeleton(), None);
    replace(&mut solved, id, Value::Seq(Vec::new()));
    assert_eq!(solved.replay_word_skeleton(), Some(true));
    solved.script.word_skeleton_memberships.clear();
    assert_eq!(solved.replay_word_skeleton(), None);
}

#[test]
fn original_string_case_and_reversal_witnesses_replay() {
    use axeyum_smtlib::{SourceStringWitness, decode_packed_string_value};
    use axeyum_solver::{check_model, solve_smtlib_with_model};

    for (source, name) in [
        (
            include_str!(
                "../../../corpus/regression/cvc5/qf_slia/cvc5__cli__regress1__strings__to_upper_12.smt2"
            ),
            "X",
        ),
        (
            include_str!(
                "../../../corpus/regression/cvc5/qf_slia/cvc5__cli__regress3__strings__issue8926-sygus-inst.smt2"
            ),
            "tstr",
        ),
    ] {
        let solved = solve_smtlib_with_model(source, &config()).unwrap();
        let CheckResult::Sat(source_model) = &solved.outcome.result else {
            panic!("expected SAT, got {:?}", solved.outcome.result);
        };
        let problem = solved.script.source_string_sat_problem.as_ref().unwrap();
        let (_, source_symbol) = problem.string_variables().next().unwrap();
        let word = if let Some(model) = &solved.model {
            let packed_symbol = solved.script.arena.find_symbol(name).unwrap();
            let value = model.get_ref(packed_symbol).unwrap();
            assert!(check_model(&solved.script.arena, &solved.assertions, model).unwrap());
            decode_packed_string_value(value)
                .unwrap()
                .into_iter()
                .map(u32::from)
                .collect()
        } else {
            let axeyum_ir::Value::Seq(elements) = source_model.get(source_symbol).unwrap() else {
                panic!("expected a source string value");
            };
            elements
                .into_iter()
                .map(|element| {
                    let axeyum_ir::Value::Bv { value, .. } = element else {
                        panic!("expected a code point");
                    };
                    u32::try_from(value).unwrap()
                })
                .collect()
        };
        assert!(problem.replays(&SourceStringWitness {
            strings: vec![(source_symbol, word)],
            integers: Vec::new(),
        }));
    }
}

#[test]
fn original_regex_index_cases_decide() {
    let impossible = include_str!(
        "../../../corpus/regression/cvc5/qf_slia/cvc5__cli__regress0__strings__indexof_re-start-index.smt2"
    );
    let satisfiable = include_str!(
        "../../../corpus/regression/cvc5/qf_slia/cvc5__cli__regress1__strings__issue10195.smt2"
    );
    assert!(matches!(run(impossible).result, CheckResult::Unsat));
    assert!(matches!(
        run(&impossible.replace("(< i 3)", "(< i 4)")).result,
        CheckResult::Sat(_)
    ));
    let solved = axeyum_solver::solve_smtlib_with_model(satisfiable, &config()).unwrap();
    assert!(matches!(solved.outcome.result, CheckResult::Sat(_)));
    let model = solved.model.expect("packed witness");
    assert!(axeyum_solver::check_model(&solved.script.arena, &solved.assertions, &model).unwrap());
    let symbol = solved.script.arena.find_symbol("r").unwrap();
    let word = axeyum_smtlib::decode_packed_string_value(model.get_ref(symbol).unwrap()).unwrap();
    // Both searches fail, so the replacement starts at 1 and the needle is
    // "1". The inner self-update keeps r. The outer update can introduce
    // "1" only at the second byte, copied from the first byte of r.
    assert_eq!(word == b"T", word.first() == Some(&b'1'));
}

#[test]
fn literal_match_schedule_with_symbolic_replacement_replays() {
    let source = include_str!(
        "../../../corpus/regression/cvc5/qf_slia/cvc5__cli__regress0__strings__repl-all-non-const-range.smt2"
    );
    let solved = axeyum_solver::solve_smtlib_with_model(source, &config()).unwrap();
    assert!(matches!(solved.outcome.result, CheckResult::Sat(_)));
    let id = solved.script.arena.find_symbol("r").unwrap();
    let model = solved.model.as_ref().unwrap();
    let word = axeyum_smtlib::decode_packed_string_value(model.get_ref(id).unwrap()).unwrap();
    assert_eq!(word, b"r");
    assert!(axeyum_solver::check_model(&solved.script.arena, &solved.assertions, model).unwrap());
    let problem = solved.script.source_string_sat_problem.as_ref().unwrap();
    let (_, source_symbol) = problem.string_variables().next().unwrap();
    assert!(problem.replays(&axeyum_smtlib::SourceStringWitness {
        strings: vec![(source_symbol, vec![u32::from(b'r')])],
        integers: vec![],
    }));
}

#[test]
fn original_symbolic_code_point_cases_replay() {
    use axeyum_smtlib::{SourceStringWitness, decode_packed_string_value};
    use axeyum_solver::{check_model, solve_smtlib_with_model};

    let numeric = include_str!(
        "../../../corpus/regression/cvc5/qf_slia/cvc5__cli__regress0__strings__simple-nth-fail.smt2"
    );
    let solved = solve_smtlib_with_model(numeric, &config()).unwrap();
    assert!(matches!(solved.outcome.result, CheckResult::Sat(_)));
    let model = solved.model.as_ref().unwrap();
    let n = solved.script.arena.find_symbol("n").unwrap();
    let i = solved.script.arena.find_symbol("i").unwrap();
    let Some(axeyum_ir::Value::Int(n)) = model.get(n) else {
        panic!("expected a code point");
    };
    assert!((48..=57).contains(&n));
    assert_eq!(model.get(i), Some(axeyum_ir::Value::Int(n - 48)));

    let word = include_str!(
        "../../../corpus/regression/cvc5/qf_slia/cvc5__cli__regress1__strings__issue8944-sygus-inst.smt2"
    );
    let solved = solve_smtlib_with_model(word, &config()).unwrap();
    assert!(matches!(solved.outcome.result, CheckResult::Sat(_)));
    let model = solved.model.as_ref().unwrap();
    assert!(check_model(&solved.script.arena, &solved.assertions, model).unwrap());
    let packed = solved.script.arena.find_symbol("s").unwrap();
    let bytes = decode_packed_string_value(model.get_ref(packed).unwrap()).unwrap();
    let y = solved.script.arena.find_symbol("y").unwrap();
    let Some(axeyum_ir::Value::Int(code)) = model.get(y) else {
        panic!("expected a code point");
    };
    let source = solved.script.source_string_sat_problem.as_ref().unwrap();
    let (_, symbol) = source.string_variables().next().unwrap();
    assert!(source.replays(&SourceStringWitness {
        strings: vec![(symbol, bytes.into_iter().map(u32::from).collect())],
        integers: vec![(y, code)],
    }));
}
