//! The SMT-LIB **session** front door (ADR-0541): one response per output
//! command, in script order.
//!
//! Every expectation here was measured against `/usr/bin/z3` 4.13.3 and
//! `/nas3/data/axeyum/harness/bin/cvc5` 1.3.4 on 2026-08-21 before it was
//! written down; where the two references disagree the choice is stated in the
//! test that makes it.
#![cfg(feature = "full")]

use axeyum_solver::{CheckResult, SmtLibResponse, SolverConfig, solve_smtlib_session};

/// Runs a session on a worker thread and fails if it has not finished inside
/// `bound`.
///
/// The two `:timeout` tests below assert that a budget *bit*, and without this
/// their failure mode is a **hang**: delete the budget and the instance they use
/// runs unbounded, so the assertion that would have caught it never executes. A
/// mutation run sat on exactly that for twenty minutes before this was added. A
/// test whose failure is indistinguishable from "still working" is the same
/// defect as a gate whose exit status cannot fail.
///
/// This bounds *time*, not memory -- `recv_timeout` on a detached thread never
/// has -- and the leaked worker dies with the test process.
fn session_within(
    text: &str,
    config: &SolverConfig,
    bound: std::time::Duration,
) -> Vec<SmtLibResponse> {
    let (tx, rx) = std::sync::mpsc::channel();
    let (text, config) = (text.to_owned(), config.clone());
    std::thread::spawn(move || {
        let _ = tx.send(solve_smtlib_session(&text, &config).expect("session"));
    });
    rx.recv_timeout(bound).unwrap_or_else(|_| {
        panic!("the session did not finish within {bound:?}: the budget under test did not bite")
    })
}

fn session(text: &str) -> Vec<SmtLibResponse> {
    solve_smtlib_session(text, &SolverConfig::new()).expect("session")
}

/// The stdout line each response prints, so a test can assert on what a consumer
/// actually sees rather than on the shape of an enum.
fn line(response: &SmtLibResponse) -> String {
    match response {
        SmtLibResponse::OptionValue { value, .. } => value.clone(),
        SmtLibResponse::CheckSat(CheckResult::Sat(_)) => "sat".to_owned(),
        SmtLibResponse::CheckSat(CheckResult::Unsat) => "unsat".to_owned(),
        SmtLibResponse::CheckSat(CheckResult::Unknown(_)) => "unknown".to_owned(),
        SmtLibResponse::Model(text) | SmtLibResponse::Proof(text) | SmtLibResponse::Echo(text) => {
            text.clone()
        }
        SmtLibResponse::Values(pairs) => format!(
            "({})",
            pairs
                .iter()
                .map(|(t, v)| format!("({t} {v})"))
                .collect::<Vec<_>>()
                .join(" ")
        ),
        SmtLibResponse::UnsatCore(items) | SmtLibResponse::Assertions(items) => {
            format!("({})", items.join(" "))
        }
        SmtLibResponse::Success => "success".to_owned(),
        SmtLibResponse::Unsupported { .. } => "unsupported".to_owned(),
        SmtLibResponse::Error { message, .. } => format!("(error {message})"),
    }
}

fn lines(text: &str) -> Vec<String> {
    session(text).iter().map(line).collect()
}

// ---------------------------------------------------------------------------
// Verdicts: the session must not be a second opinion.
// ---------------------------------------------------------------------------

/// `solve_smtlib_incremental` is this walk with the output commands switched
/// off, so the verdict streams are the same object, not two agreeing ones.
#[test]
fn verdict_stream_matches_the_incremental_front_door() {
    let text = "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (> x 5))\n(check-sat)\n\
                (push 1)\n(assert (< x 3))\n(check-sat)\n(pop 1)\n(check-sat)\n";
    let config = SolverConfig::new();
    let incremental: Vec<String> = axeyum_solver::solve_smtlib_incremental(text, &config)
        .expect("incremental")
        .iter()
        .map(|r| line(&SmtLibResponse::CheckSat(r.clone())))
        .collect();
    // z3 4.13.3 on this script: sat / unsat / sat [measured 2026-08-21].
    assert_eq!(incremental, ["sat", "unsat", "sat"]);
    assert_eq!(lines(text), incremental);
}

/// Output commands are dropped by the verdict-only front door, so adding them to
/// a script must not add anything to its result vector.
#[test]
fn incremental_front_door_still_answers_only_check_sat() {
    let text = "(set-option :produce-models true)\n(declare-const x Int)\n(assert (> x 5))\n\
                (check-sat)\n(get-model)\n(get-value (x))\n(echo \"hi\")\n";
    let results =
        axeyum_solver::solve_smtlib_incremental(text, &SolverConfig::new()).expect("incremental");
    assert_eq!(results.len(), 1, "one check-sat, one result");
}

// ---------------------------------------------------------------------------
// get-value / get-model
// ---------------------------------------------------------------------------

#[test]
fn bvite_uses_the_active_guard_in_session_and_values() {
    let source = "(set-logic QF_BV)
                  (set-option :produce-models true)
                  (declare-const g (_ BitVec 1))
                  (push 1)(assert (= g #b1))(check-sat)
                  (get-value ((bvite g #x3 #xc)))
                  (assert (= (bvite g #x3 #xc) #xc))(check-sat)
                  (pop 1)(assert (= g #b0))(check-sat)
                  (get-value ((bvite g #x3 #xc)))";
    assert_eq!(
        lines(source),
        [
            "sat",
            "(((bvite g #x3 #xc) #b0011))",
            "unsat",
            "sat",
            "(((bvite g #x3 #xc) #b1100))",
        ]
    );
}

#[test]
fn explicit_sequence_containment_keeps_session_scopes_and_scalar_values() {
    let source = "(set-option :produce-models true)
                  (declare-const x Int)(assert (= x 65536))
                  (push 1)(assert (seq.contains (seq.unit x) (seq.unit 0)))(check-sat)
                  (pop 1)(check-sat)
                  (get-value ((seq.contains (seq.++ (seq.unit 0) (seq.unit x)) (seq.unit x))))";
    assert_eq!(
        lines(source),
        [
            "unsat",
            "sat",
            "(((seq.contains (seq.++ (seq.unit 0) (seq.unit x)) (seq.unit x)) true))"
        ]
    );
}

/// z3 4.13.3 prints `((x 6) ((+ x 1) 7))` for this script [measured].
#[test]
fn get_value_echoes_the_term_as_written() {
    let text = "(declare-const x Int)\n(assert (> x 5))\n(check-sat)\n(get-value (x (+ x 1)))\n";
    let out = lines(text);
    assert_eq!(out[0], "sat");
    assert_eq!(out[1], "((x 6) ((+ x 1) 7))");
}

/// z3 4.13.3 prints `(define-fun x () Int 6)` inside the model block [measured].
#[test]
fn get_model_renders_declared_constants() {
    let text = "(declare-const x Int)\n(assert (> x 5))\n(check-sat)\n(get-model)\n";
    let out = lines(text);
    assert_eq!(out[0], "sat");
    assert!(
        out[1].contains("(define-fun x () Int 6)"),
        "unexpected model: {}",
        out[1]
    );
}

/// A declared `String` is a packed bit-vector in the IR (ADR-0029). Both the
/// model and `get-value` must hand back the string, matching z3's `"AB"`
/// [measured].
#[test]
fn string_values_render_as_string_literals() {
    let text = "(set-logic QF_S)\n(declare-const s String)\n(assert (= s \"AB\"))\n(check-sat)\n\
         (get-value (s))\n(get-model)\n";
    let out = lines(text);
    assert_eq!(out[0], "sat");
    assert_eq!(out[1], "((s \"AB\"))");
    assert!(
        out[2].contains("(define-fun s () String \"AB\")"),
        "unexpected model: {}",
        out[2]
    );
}

/// A bit-vector-valued term in a script using the bounded string encoding cannot
/// be told apart from a *packed string*, so it is refused rather than printed as
/// `#b…`. A wrong-looking model is worse than a refused one.
#[test]
fn get_value_declines_a_bare_bit_vector_in_a_string_script() {
    let text = "(set-logic QF_SLIA)\n(declare-const s String)\n(declare-const b (_ BitVec 8))\n\
                (assert (= s \"A\"))\n(check-sat)\n(get-value (b))\n";
    let out = lines(text);
    assert_eq!(out[0], "sat");
    assert_eq!(out[1], "unsupported");
}

/// An array value renders as `(store … ((as const (Array I E)) default) …)` —
/// the spelling Z3 4.13.3 prints for the same query [measured].
///
/// This was a refusal first, and the refusal cost more than every other one
/// combined: 58 of 66 declined `(get-model)`s in a 400-file census. The check
/// is not string equality with z3's output, which would be wrong — z3 picks a
/// different (equally valid) model — but that the value satisfies the query,
/// re-derived here by evaluating both `select`s.
#[test]
fn array_values_render_as_const_plus_stores() {
    let text = "(set-logic QF_ABV)\n\
                (declare-const a (Array (_ BitVec 4) (_ BitVec 8)))\n\
                (assert (= (select a (_ bv1 4)) (_ bv9 8)))\n\
                (assert (= (select a (_ bv2 4)) (_ bv7 8)))\n\
                (check-sat)\n(get-value (a (select a (_ bv1 4))))\n";
    let out = lines(text);
    assert_eq!(out[0], "sat");
    assert!(
        out[1].contains("(as const (Array (_ BitVec 4) (_ BitVec 8)))"),
        "expected an `as const` array value, got {}",
        out[1]
    );
    assert!(
        out[1].contains("store"),
        "expected a `store` chain, got {}",
        out[1]
    );
    // The second requested term is the element the query pinned, so the model
    // is checked rather than merely printed.
    assert!(
        out[1].ends_with("((select a (_ bv1 4)) #b00001001))"),
        "the array model does not satisfy the query it came from: {}",
        out[1]
    );
}

/// An uninterpreted carrier token is a model artifact, not a term: z3 prints its
/// own `U!val!0` names plus a universe block, which is a z3 extension rather
/// than SMT-LIB. Inventing a spelling would hand a consumer something that looks
/// like a model and is not one, so the whole command is refused.
#[test]
fn get_model_declines_an_uninterpreted_sort() {
    let text = "(set-logic QF_UF)\n(declare-sort U 0)\n(declare-const a U)\n\
                (declare-const b U)\n(assert (not (= a b)))\n(check-sat)\n(get-model)\n";
    let out = lines(text);
    assert_eq!(out[0], "sat");
    assert_eq!(out[1], "unsupported");
}

/// z3 4.13.3: `(error "line 5 column 10: model is not available")` [measured].
/// Both references answer `(get-model)` in a script that never set the option,
/// so the default is `true` and only an explicit `false` refuses.
#[test]
fn produce_models_false_makes_get_model_an_error() {
    let text = "(set-option :produce-models false)\n(declare-const x Int)\n(assert (> x 5))\n\
                (check-sat)\n(get-model)\n";
    let out = lines(text);
    assert_eq!(out[0], "sat");
    assert!(out[1].starts_with("(error"), "got {}", out[1]);
    // ...and the same script without the option answers.
    let allowed = lines(&text.replace(":produce-models false", ":produce-models true"));
    assert!(allowed[1].contains("define-fun"), "got {}", allowed[1]);
}

/// `get-value` has its own `:produce-models` guard and its own "was the last
/// verdict `sat`" guard. Both were unkilled by any test until a mutation run
/// deleted them and nothing died — the `get-model` tests above cover a
/// different code path, and "close enough" is how a guard that cannot fail gets
/// shipped.
#[test]
fn produce_models_false_makes_get_value_an_error() {
    let text = "(set-option :produce-models false)\n(declare-const x Int)\n(assert (> x 5))\n\
                (check-sat)\n(get-value (x))\n";
    let out = lines(text);
    assert_eq!(out[0], "sat");
    assert!(out[1].starts_with("(error"), "got {}", out[1]);
    let allowed = lines(&text.replace(":produce-models false", ":produce-models true"));
    assert_eq!(allowed[1], "((x 6))");
}

#[test]
fn get_value_after_unsat_is_an_error() {
    let text = "(declare-const x Int)\n(assert (> x 5))\n(assert (< x 3))\n(check-sat)\n\
                (get-value (x))\n";
    let out = lines(text);
    assert_eq!(out[0], "unsat");
    assert!(out[1].contains("was not sat"), "got {}", out[1]);
}

#[test]
fn get_model_after_unsat_is_an_error() {
    let text = "(declare-const x Int)\n(assert (> x 5))\n(assert (< x 3))\n(check-sat)\n\
                (get-model)\n";
    let out = lines(text);
    assert_eq!(out[0], "unsat");
    assert!(out[1].starts_with("(error"), "got {}", out[1]);
}

#[test]
fn get_model_before_any_check_sat_is_an_error() {
    let out = lines("(declare-const x Int)\n(assert (> x 5))\n(get-model)\n");
    assert_eq!(out.len(), 1);
    assert!(out[0].contains("before any check-sat"), "got {}", out[0]);
}

/// A model command answers about the query that was *decided*. Asserting more
/// after the `check-sat` would make it answer about a query nobody decided, so
/// it errors instead — the state SMT-LIB calls illegal.
#[test]
fn get_model_after_a_new_assert_is_an_error() {
    let text = "(declare-const x Int)\n(assert (> x 5))\n(check-sat)\n(assert (< x 3))\n\
                (get-model)\n";
    let out = lines(text);
    assert_eq!(out[0], "sat");
    assert!(
        out[1].contains("changed since the last check-sat"),
        "got {}",
        out[1]
    );
}

// ---------------------------------------------------------------------------
// get-unsat-core / get-proof
// ---------------------------------------------------------------------------

/// z3 4.13.3 prints `(a1 a2)`; cvc5 1.3.4 the same names [measured].
#[test]
fn get_unsat_core_names_the_needed_assertions() {
    let text = "(set-option :produce-unsat-cores true)\n(declare-const x Int)\n\
                (assert (! (> x 5) :named a1))\n(assert (! (< x 3) :named a2))\n\
                (assert (! (> x 0) :named a3))\n(check-sat)\n(get-unsat-core)\n";
    let out = lines(text);
    assert_eq!(out[0], "unsat");
    assert_eq!(out[1], "(a1 a2)");
}

/// Both references error rather than answer when the option was not set
/// [measured], so the default is `false`.
#[test]
fn get_unsat_core_without_the_option_is_an_error() {
    let text = "(declare-const x Int)\n(assert (! (> x 5) :named a1))\n\
                (assert (! (< x 3) :named a2))\n(check-sat)\n(get-unsat-core)\n";
    let out = lines(text);
    assert_eq!(out[0], "unsat");
    assert!(out[1].contains(":produce-unsat-cores"), "got {}", out[1]);
}

#[test]
fn get_unsat_core_after_sat_is_an_error() {
    let text = "(set-option :produce-unsat-cores true)\n(declare-const x Int)\n\
                (assert (! (> x 5) :named a1))\n(check-sat)\n(get-unsat-core)\n";
    let out = lines(text);
    assert_eq!(out[0], "sat");
    assert!(out[1].contains("was not unsat"), "got {}", out[1]);
}

/// The proof is re-checked by the in-tree Alethe checker before it is returned,
/// so a returned proof is a checked one.
#[test]
fn get_proof_emits_a_rechecked_alethe_refutation() {
    let text = "(set-logic QF_LIA)\n(set-option :produce-proofs true)\n(declare-const x Int)\n\
                (assert (> x 5))\n(assert (< x 3))\n(check-sat)\n(get-proof)\n";
    let out = lines(text);
    assert_eq!(out[0], "unsat");
    assert!(
        out[1].contains("(step"),
        "expected an Alethe proof, got {}",
        out[1]
    );
    assert!(
        out[1].contains("(cl)"),
        "expected the empty clause, got {}",
        out[1]
    );
}

#[test]
fn proof_timeout_does_not_invalidate_the_last_unsat_check() {
    let text = "(set-logic QF_LIA) (set-option :produce-proofs true)
                (declare-const x Int) (assert (> x 5)) (assert (< x 3))
                (check-sat) (set-option :timeout 0) (get-proof)
                (set-option :timeout 2000) (get-proof)";
    let out = session(text);
    assert!(
        matches!(
            out.as_slice(),
            [
                SmtLibResponse::CheckSat(CheckResult::Unsat),
                SmtLibResponse::Unsupported { command, detail },
                SmtLibResponse::Proof(proof),
            ] if command == "get-proof"
                && detail == "proof export exhausted its timeout"
                && proof.contains("(cl)")
        ),
        "{out:?}"
    );
}

#[test]
fn get_proof_without_the_option_is_an_error() {
    let text = "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (> x 5))\n(assert (< x 3))\n\
                (check-sat)\n(get-proof)\n";
    let out = lines(text);
    assert_eq!(out[0], "unsat");
    assert!(out[1].contains(":produce-proofs"), "got {}", out[1]);
}

#[test]
fn get_proof_after_sat_is_an_error() {
    let text = "(set-logic QF_LIA)\n(set-option :produce-proofs true)\n(declare-const x Int)\n\
                (assert (> x 5))\n(check-sat)\n(get-proof)\n";
    let out = lines(text);
    assert_eq!(out[0], "sat");
    assert!(out[1].contains("was not unsat"), "got {}", out[1]);
}

/// A bounded-string `unsat` the string gate did NOT confirm — restored by the
/// source-level word route instead — must not draw an Alethe proof of the
/// *packed* assertions. ADR-0029's encoding carries a length bound, so such a
/// refutation can be true of the encoding and false of the string theory.
///
/// This pins the refusal's reason, not merely that something was refused: with
/// the `proof_eligible` check deleted the same file answers `unsupported` for a
/// different reason (the `QF_BV` emitter declines the packed shapes), and a test
/// asserting only "unsupported" would not notice.
#[test]
fn a_string_route_unsat_does_not_draw_a_proof_of_the_bounded_encoding() {
    use std::path::Path;
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
        .join(
            "corpus/public-curated/non-incremental/QF_SLIA/cvc5-regress-clean/\
             cli__regress0__strings__replace-find-base.smt2",
        );
    let body = std::fs::read_to_string(&file).expect("the corpus instance");
    let text = format!("(set-option :produce-proofs true)\n{body}\n(get-proof)\n");
    let responses = session(&text);
    assert_eq!(line(&responses[0]), "unsat");
    match &responses[1] {
        SmtLibResponse::Unsupported { command, detail } => {
            assert_eq!(command, "get-proof");
            assert!(
                detail.contains("source-level string route"),
                "refused for the wrong reason: {detail}"
            );
        }
        other => panic!("expected a refusal, got {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// set-option
// ---------------------------------------------------------------------------

/// The point of the whole change: an option this solver does not honor says so.
/// Before ADR-0541 it was accepted and ignored, which a consumer cannot see.
/// cvc5 1.3.4 answers `unsupported` here [measured]; z3 4.13.3 raises an error,
/// and SMT-LIB §4.1.7 prescribes `unsupported`.
#[test]
fn an_unhonored_option_says_unsupported() {
    let out = lines("(set-option :nonsense-option-xyz true)\n(check-sat)\n");
    assert_eq!(out, ["unsupported", "sat"]);
}

/// ...and an honored one is silent, which is what both references do at their
/// default `:print-success false`.
#[test]
fn an_honored_option_is_silent() {
    let out = lines("(set-option :produce-models true)\n(check-sat)\n");
    assert_eq!(out, ["sat"]);
}

#[test]
fn print_success_acknowledges_subsequent_commands() {
    let out = lines("(set-option :print-success true)\n(set-option :produce-models true)\n");
    assert_eq!(out, ["success", "success"]);
}

#[test]
fn get_option_observes_session_state_and_the_caller_ceiling() {
    use SmtLibResponse::{Error, OptionValue, Success, Unsupported};
    let config = SolverConfig::new().with_timeout(std::time::Duration::from_millis(80));
    let out = solve_smtlib_session(
        "(get-option :print-success) (set-option :print-success true)
         (get-option :print-success) (set-option :print-success bogus)
         (get-option :print-success) (set-option :print-success false)
         (get-option :print-success) (set-option :timeout 500)
         (get-option :timeout) (get-option :regular-output-channel)",
        &config,
    )
    .unwrap();
    assert!(
        matches!(
            out.as_slice(),
            [
                OptionValue { key, value: initial },
                Success,
                OptionValue { value: enabled, .. },
                Error { .. },
                OptionValue { value: still_enabled, .. },
                OptionValue { value: disabled, .. },
                OptionValue { key: timeout_key, value: timeout },
                Unsupported { command, .. },
            ] if key == ":print-success" && initial == "false" && enabled == "true"
                && still_enabled == "true" && disabled == "false" && timeout_key == ":timeout"
                && timeout == "80" && command == "get-option"
        ),
        "{out:?}"
    );
}

#[test]
fn print_success_acknowledges_only_successful_scope_changes() {
    use SmtLibResponse::{CheckSat, Error, Success};

    let out = session(
        "(set-option :print-success true) (push 1) (assert false) (pop 1)
         (pop 1) (check-sat) (assert false) (reset-assertions) (check-sat)
         (set-option :print-success false) (push 1) (pop 1) (reset-assertions)",
    );
    assert!(
        matches!(
            out.as_slice(),
            [
                Success,
                Success,
                Success,
                Success,
                Error { command, .. },
                CheckSat(CheckResult::Sat(_)),
                Success,
                Success,
                CheckSat(CheckResult::Sat(_)),
            ] if command == "pop"
        ),
        "{out:?}"
    );
}

#[test]
fn print_success_keeps_eliminated_array_commands_in_order() {
    let source = r#"(set-option :print-success true)
        (declare-const a (Array Int Int)) (echo "declared")
        (assert (= a ((as const (Array Int Int)) 1))) (echo "defined")
        (assert (not (= (select a 0) 1))) (check-sat)
        (set-option :print-success false) (assert false)"#;
    assert_eq!(
        lines(source),
        [
            "success",
            "success",
            r#""declared""#,
            "success",
            r#""defined""#,
            "success",
            "unsat"
        ]
    );
    let after_exit = "(set-option :print-success true)
        (declare-const a (Array Int Int))
        (exit)
        (assert (= a ((as const (Array Int Int)) 1)))";
    assert_eq!(lines(after_exit), ["success", "success"]);
}

#[test]
fn constant_array_aliases_keep_lexical_bindings() {
    let source = |binding, expected_value| {
        format!(
            "(set-logic QF_ALIA)
             (declare-const x Int) (declare-const a (Array Int Int))
             (assert (= x 0))
             (assert (= a ((as const (Array Int Int)) x)))
             (assert (let (({binding} 1)) (= (select a 0) {expected_value})))
             (check-sat)"
        )
    };

    for (binding, value, expected) in [("x", 0, "sat"), ("x", 1, "unsat"), ("y", 0, "sat")] {
        assert_eq!(
            lines(&source(binding, value)),
            [expected],
            "{binding} {value}"
        );
    }
}

/// A `b_value` is exactly `true` or `false` (SMT-LIB §3.9); anything else is a
/// malformed value, not a silent `false`.
#[test]
fn a_malformed_option_value_is_an_error() {
    let out = lines("(set-option :produce-models yes)\n(check-sat)\n");
    assert!(out[0].contains("expects true or false"), "got {}", out[0]);
}

// ---------------------------------------------------------------------------
// set-logic
// ---------------------------------------------------------------------------

/// z3 4.13.3 prints `unsupported` and then decides the script anyway
/// [measured]; cvc5 1.3.4 makes it a parse error. z3's is the SMT-LIB §4.1.7
/// response.
#[test]
fn a_name_that_is_not_a_logic_says_unsupported_and_still_decides() {
    let out = lines(
        "(set-logic NONSENSE_XYZ)\n(declare-const x Int)\n(assert (> x 5))\n\
                     (check-sat)\n",
    );
    assert_eq!(out, ["unsupported", "sat"]);
}

/// The positive control the first version of this failed: `BV` is declared by 59
/// tracked benchmark files and a hand-written list of logic names omitted it.
/// Every logic any tracked file declares must pass.
#[test]
fn every_logic_the_corpus_declares_is_recognized() {
    // The 40 distinct `set-logic` values across the 1,430 tracked `.smt2` files,
    // enumerated 2026-08-21.
    const CORPUS_LOGICS: &[&str] = &[
        "ALL",
        "BV",
        "LIA",
        "QF_ABV",
        "QF_ABVFP",
        "QF_ALIA",
        "QF_AUFBV",
        "QF_AUFLIA",
        "QF_AX",
        "QF_BV",
        "QF_BVFP",
        "QF_DT",
        "QF_FF",
        "QF_FP",
        "QF_LIA",
        "QF_LRA",
        "QF_NIA",
        "QF_NRA",
        "QF_S",
        "QF_SEQ",
        "QF_SLIA",
        "QF_UF",
        "QF_UFBV",
        "QF_UFBVFS",
        "QF_UFBVLIA",
        "QF_UFC",
        "QF_UFDTLIA",
        "QF_UFFF",
        "QF_UFLIA",
        "QF_UFLIAFS",
        "QF_UFLIRAFS",
        "QF_UFLRAFS",
        "QF_UFNIA",
        "QF_UFNIRA",
        "QF_UFNRA",
        "QF_UFNRAT",
        "QF_UFSLIA",
        "UF",
        "UFLIA",
        "UFNIA",
    ];
    for logic in CORPUS_LOGICS {
        let out = lines(&format!("(set-logic {logic})\n(check-sat)\n"));
        assert_eq!(
            out,
            ["sat"],
            "`{logic}` is declared by tracked benchmarks and must not draw `unsupported`"
        );
    }
}

/// The shape rule must accept the SMT-LIB standard names the corpus does *not*
/// happen to declare, and reject a name that is not a logic.
///
/// The corpus test above is the regression control; this is the specification
/// one. Together they are what a hand-written list could not be: the list that
/// preceded this rule omitted `BV` and would have passed a test written from
/// the same memory that wrote the list.
#[test]
fn the_logic_shape_rule_accepts_standard_names_and_rejects_non_logics() {
    const NOT_LOGICS: &[&str] = &[
        "NONSENSE_XYZ",
        "QF_NONSENSE",
        "FOO",
        "BAR_BAZ",
        "QF_",
        "MYLOGIC",
        "QF_XYZ",
        "LOGIC",
        "HELLO",
        "SMT",
        "QF_ABCDEF",
        "QF_UFEIA",
    ];
    const STANDARD: &[&str] = &[
        "ALL",
        "HORN",
        "AUFLIA",
        "AUFLIRA",
        "AUFNIRA",
        "LIA",
        "LRA",
        "NIA",
        "NRA",
        "QF_ABV",
        "QF_AUFBV",
        "QF_AUFLIA",
        "QF_AX",
        "QF_EIA",
        "QF_BV",
        "QF_IDL",
        "QF_LIA",
        "QF_LIRA",
        "QF_LRA",
        "QF_NIA",
        "QF_NIRA",
        "QF_NRA",
        "QF_RDL",
        "QF_UF",
        "QF_UFBV",
        "QF_UFIDL",
        "QF_UFLIA",
        "QF_UFLRA",
        "QF_UFNIA",
        "QF_UFNRA",
        "UF",
        "UFBV",
        "UFIDL",
        "UFLIA",
        "UFLRA",
        "UFNIA",
        "BV",
        "ABV",
        "AUFBV",
        "AUFNIA",
        "UFDT",
        "QF_DT",
        "QF_UFDT",
        "QF_UFDTLIA",
        "AUFDTLIA",
        "UFDTNIRA",
        "QF_S",
        "QF_SLIA",
        "QF_SNIA",
        "QF_FP",
        "QF_BVFP",
        "QF_ABVFP",
        "QF_FPLRA",
        "QF_ABVFPLRA",
        "QF_BVFPLRA",
        "QF_UFFP",
        "QF_ANIA",
        "QF_ALIA",
        "QF_AUFNIA",
        "QF_FF",
        "QF_UFFF",
    ];
    for logic in STANDARD {
        assert_eq!(
            lines(&format!("(set-logic {logic})\n(check-sat)\n")),
            ["sat"],
            "`{logic}` is an SMT-LIB logic and must not draw `unsupported`"
        );
    }
    // Negative control: an accept-everything rule would pass the block above.
    for name in NOT_LOGICS {
        assert_eq!(
            lines(&format!("(set-logic {name})\n(check-sat)\n")),
            ["unsupported", "sat"],
            "`{name}` is not a logic and must draw `unsupported`"
        );
    }
}

/// Pins the measurement behind the decision NOT to check logic conformance.
///
/// Five tracked files declare `QF_SLIA` and use `(_ BitVec n)` sequence
/// elements, which `QF_SLIA` does not have. Z3 4.13.3 rejects all five at the
/// parser (`unknown sort 'BitVec'`); axeyum decides one of them. Enforcement
/// would therefore cost one decided file — which is *not* the reason to decline.
/// The reason is in `is_smtlib_logic_name`'s docs: enforcement needs a complete
/// logic → theory table, and a table with a hole refuses a correct file.
///
/// This test keeps the claim honest by re-deriving the count from the tree.
#[test]
fn logic_conformance_would_reject_five_corpus_files() {
    use std::path::Path;
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
        .join("corpus");
    let mut flagged = Vec::new();
    let mut scanned = 0usize;
    let mut stack = vec![root.clone()];
    while let Some(dir) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().is_some_and(|e| e == "smt2") {
                let Ok(text) = std::fs::read_to_string(&path) else {
                    continue;
                };
                scanned += 1;
                let body: String = text
                    .lines()
                    .map(|l| l.split(';').next().unwrap_or(""))
                    .collect::<Vec<_>>()
                    .join("\n");
                let Some(logic) = body
                    .split("(set-logic")
                    .nth(1)
                    .and_then(|rest| rest.split(')').next())
                    .map(str::trim)
                else {
                    continue;
                };
                if !logic.contains("BV") && logic != "ALL" && body.contains("(_ BitVec") {
                    flagged.push(path);
                }
            }
        }
    }
    // Positive control: the scan must have looked at the corpus at all. An empty
    // answer from a scan that ran over nothing is the trap this guards.
    assert!(scanned > 1_000, "only scanned {scanned} .smt2 files");
    assert_eq!(
        flagged.len(),
        5,
        "the conformance-violation census moved: {flagged:?}"
    );
}

// ---------------------------------------------------------------------------
// echo, and the commands nobody here answers
// ---------------------------------------------------------------------------

#[test]
fn echo_prints_its_argument_verbatim() {
    assert_eq!(lines("(echo \"hello\")\n"), ["\"hello\""]);
}

/// Nothing is silent. A command this front door does not answer says
/// `unsupported`, because silence is indistinguishable from an answer of
/// "nothing" — the exact defect this whole change exists to remove.
#[test]
fn unanswered_output_commands_say_unsupported() {
    for command in [
        "(get-info :name)",
        "(get-option :review-unsupported-option)",
        "(get-assignment)",
        "(get-objectives)",
        "(get-unsat-assumptions)",
    ] {
        let out = lines(&format!(
            "(declare-const x Int)\n(assert (> x 5))\n(check-sat)\n{command}\n"
        ));
        assert_eq!(out, ["sat", "unsupported"], "for {command}");
    }
}

// ---------------------------------------------------------------------------
// :timeout
// ---------------------------------------------------------------------------

/// `:timeout` is honored, not decoration — and the caller's timeout is a
/// **ceiling** on it, so a script cannot award itself more budget than the
/// operator granted.
///
/// The instance matters. An earlier version of this test used an inline
/// bit-vector query and killed nothing under mutation, because the query was
/// decided in milliseconds either way: the assertion held whether or not the
/// ceiling existed, which is the definition of a guard that cannot fail. This
/// one uses a committed benchmark measured at **> 30 s** on this host with no
/// timeout at all, so removing the `min` makes the run take the script's full
/// 20 s and the assertion fails.
#[test]
fn a_script_timeout_cannot_exceed_the_callers_ceiling() {
    use std::path::Path;
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
        .join("corpus/qfbv-curated/brummayerbiere3__mulhs16.smt2");
    let body = std::fs::read_to_string(&file).expect("the corpus instance");
    let text = format!("(set-option :timeout 20000)\n{body}");
    let started = std::time::Instant::now();
    let config = SolverConfig::new().with_timeout(std::time::Duration::from_millis(200));
    let out = session_within(&text, &config, std::time::Duration::from_secs(60));
    let elapsed = started.elapsed();
    assert!(
        elapsed < std::time::Duration::from_secs(10),
        "the 200 ms ceiling did not bite: {elapsed:?}"
    );
    assert_eq!(out.len(), 1, "one check-sat");
    assert_eq!(
        line(&out[0]),
        "unknown",
        "the budget must be what stopped it"
    );
}

/// ...and the script's `:timeout` is what stops the run when it is *below* the
/// ceiling. Without this the pair above is satisfied by ignoring `:timeout`
/// entirely and always using the caller's value.
#[test]
fn a_script_timeout_below_the_ceiling_is_what_bites() {
    use std::path::Path;
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
        .join("corpus/qfbv-curated/brummayerbiere3__mulhs16.smt2");
    let body = std::fs::read_to_string(&file).expect("the corpus instance");
    let text = format!("(set-option :timeout 300)\n{body}");
    let started = std::time::Instant::now();
    // No caller ceiling at all: only the script's 300 ms can stop this. The
    // instance runs for minutes without it, so the outer bound is what turns a
    // regression here into a failure instead of a hang.
    let out = session_within(
        &text,
        &SolverConfig::new(),
        std::time::Duration::from_secs(60),
    );
    let elapsed = started.elapsed();
    assert!(
        elapsed < std::time::Duration::from_secs(10),
        "the script's :timeout did not bite: {elapsed:?}"
    );
    assert_eq!(line(&out[0]), "unknown");
}

// ---------------------------------------------------------------------------
// The structural guard: nothing the parser accepts may be silently dropped.
// ---------------------------------------------------------------------------

/// Reads the **parser's own** command vocabulary out of `parse_command` and
/// requires every output command in it to produce a response.
///
/// This is the guard against the defect coming back rather than against the
/// defect. `get-model` was a silent no-op for months while the parser accepted
/// it and a library entry point existed for it; a per-command test suite would
/// not have noticed, because the command nobody wired is exactly the command
/// nobody wrote a test for. Deriving the vocabulary from the source means a
/// **new** command that draws no response fails here on the day it is added.
///
/// The two allow-lists are the whole content of the test, so they are explicit:
/// `SILENT_BY_DESIGN` is the commands that legitimately print nothing, and
/// `NOT_A_COMMAND` is the match arms that are not command keywords.
#[test]
#[allow(clippy::too_many_lines)] // two explicit allow-lists, and inlining them is the point
fn every_command_the_parser_accepts_draws_a_response_or_is_listed() {
    use std::path::Path;

    /// Commands that change state and print nothing. SMT-LIB gives each of them
    /// only a `success`/`error` acknowledgement, which is suppressed at the
    /// default `:print-success false` — both references print nothing here.
    const SILENT_BY_DESIGN: &[&str] = &[
        "assert",
        "check-sat",          // answered, but as a verdict rather than a response body
        "check-sat-assuming", // ditto
        "declare-const",
        "declare-datatype",
        "declare-datatypes",
        "declare-fun",
        "declare-sort",
        "define-const",
        "define-fun",
        "define-sort",
        "exit", // a stated divergence: this front door does not stop at it
        "maximize",
        "minimize",
        "pop",
        "push",
        "reset", // rejected at parse time, never reaches a driver
        "reset-assertions",
        "set-info",
        "set-logic",  // silent for a real logic; `unsupported` otherwise
        "set-option", // silent for an honored option; `unsupported` otherwise
    ];

    let parse_rs = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
        .join("crates/axeyum-smtlib/src/parse.rs");
    let source = std::fs::read_to_string(&parse_rs).expect("the parser source");
    let start = source
        .find("fn parse_command<'a>(")
        .expect("parse_command must exist -- if it was renamed this guard is blind");
    let body = &source[start..];
    let end = body
        .find(r#"other => return Err(SmtError::Unsupported(format!("command `{other}`")))"#)
        .expect("the fallback arm of parse_command");
    let body = &body[..end];

    // Every `"keyword" =>` / `"keyword" | "keyword" =>` arm in the dispatch.
    let mut keywords: Vec<String> = Vec::new();
    for (i, _) in body.match_indices('"') {
        let rest = &body[i + 1..];
        let Some(close) = rest.find('"') else {
            continue;
        };
        let word = &rest[..close];
        if word.is_empty()
            || !word
                .chars()
                .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-')
        {
            continue;
        }
        // Keep only tokens that are followed by `=>` or `|`, i.e. match patterns.
        let after = rest[close + 1..].trim_start();
        if (after.starts_with("=>") || after.starts_with('|'))
            && !keywords.iter().any(|k| k == word)
        {
            keywords.push(word.to_owned());
        }
    }
    // Positive control: an empty or tiny vocabulary means the extraction broke,
    // and an extraction that finds nothing passes this test vacuously.
    assert!(
        keywords.len() >= 20,
        "only extracted {} command keywords from parse_command: {keywords:?}",
        keywords.len()
    );
    for required in [
        "get-model",
        "get-value",
        "get-unsat-core",
        "get-proof",
        "assert",
    ] {
        assert!(
            keywords.iter().any(|k| k == required),
            "`{required}` missing from the extracted vocabulary -- the extraction is wrong"
        );
    }

    let mut silent = Vec::new();
    for keyword in &keywords {
        if SILENT_BY_DESIGN.contains(&keyword.as_str()) {
            continue;
        }
        // A minimal script that reaches the command after a decided `sat` query.
        let argument = match keyword.as_str() {
            "get-value" => " (x)",
            "get-info" | "get-option" => " :produce-models",
            "echo" => " \"e\"",
            _ => "",
        };
        let text = format!(
            "(declare-const x Int)\n(assert (> x 5))\n(check-sat)\n({keyword}{argument})\n"
        );
        let Ok(responses) = solve_smtlib_session(&text, &SolverConfig::new()) else {
            // A parse error is a loud refusal, which is what this test is about.
            continue;
        };
        if responses.len() < 2 {
            silent.push(keyword.clone());
        }
    }
    assert!(
        silent.is_empty(),
        "these commands are accepted and produce NO response: {silent:?}. \
         Answer them, or add them to SILENT_BY_DESIGN with a reason."
    );
}

#[test]
fn rejected_pop_preserves_assertions_and_last_result() {
    let text = "(set-logic QF_UF)(declare-const a Bool)(push 1)(assert (not a))
        (check-sat)(pop 2)(get-value (a))(check-sat-assuming (a))(pop 1)(check-sat)";
    let answers = session(text);
    assert!(
        matches!(
            answers.as_slice(),
            [SmtLibResponse::CheckSat(CheckResult::Sat(_)),
             SmtLibResponse::Error { command, .. },
             SmtLibResponse::Values(values),
             SmtLibResponse::CheckSat(CheckResult::Unsat),
             SmtLibResponse::CheckSat(CheckResult::Sat(_))]
             if command == "pop" && values == &[("a".to_owned(), "false".to_owned())]
        ),
        "{:?}",
        answers.iter().map(line).collect::<Vec<_>>()
    );
}

#[test]
fn scope_underflow_is_an_error_without_a_response_channel() {
    let text = "(set-logic QF_UF)(push 1)(assert false)(pop 2)(get-assertions)(check-sat)";
    let config = SolverConfig::new();
    for error in [
        axeyum_solver::solve_smtlib_incremental(text, &config).unwrap_err(),
        axeyum_solver::solve_smtlib_get_assertions(text, &config).unwrap_err(),
        axeyum_solver::solve_smtlib(text, &config).unwrap_err(),
    ] {
        assert!(
            matches!(error, axeyum_solver::SolverError::Parse(message) if message.contains("cannot pop"))
        );
    }
}

#[test]
fn bulk_scopes_cross_runs_and_reset_together() {
    let text = "(set-logic QF_UF)(declare-const a Bool)
        (assert a)(push 40000)(assert (not a))(push 30000)(assert false)
        (pop 29999)(check-sat)(pop 2)(check-sat)
        (push 0)(assert false)(pop 0)(check-sat)
        (reset-assertions)(pop 1)(check-sat)";
    let answers = session(text);
    assert!(matches!(
        answers.as_slice(),
        [SmtLibResponse::CheckSat(CheckResult::Unsat),
         SmtLibResponse::CheckSat(CheckResult::Sat(_)),
         SmtLibResponse::CheckSat(CheckResult::Unsat),
         SmtLibResponse::Error { command, .. },
         SmtLibResponse::CheckSat(CheckResult::Sat(_))]
         if command == "pop"
    ));
}

#[test]
fn declarations_are_visible_only_to_subsequent_checks() {
    for check in ["(check-sat)", "(check-sat-assuming (p))"] {
        for preference in ["any", "zero", "least-unsigned"] {
            let text = format!(
                "(set-option :model-preference {preference})(declare-const p Bool)(assert p)
                {check}(get-model)(declare-const q Bool)(get-model)(get-value (q))
                (assert q)(check-sat)(get-model)(get-value (q))"
            );
            let replies = session(&text);
            let [
                SmtLibResponse::CheckSat(CheckResult::Sat(first)),
                SmtLibResponse::Model(early),
                SmtLibResponse::Error { command: model, .. },
                SmtLibResponse::Error { command: value, .. },
                SmtLibResponse::CheckSat(CheckResult::Sat(_)),
                SmtLibResponse::Model(late),
                SmtLibResponse::Values(values),
            ] = replies.as_slice()
            else {
                panic!("{text}: {replies:?}");
            };
            assert_eq!(first.len(), 1);
            assert!(early.contains("define-fun p"));
            assert!(!early.contains("define-fun q"));
            assert_eq!(model, "get-model");
            assert_eq!(value, "get-value");
            assert!(late.contains("define-fun q () Bool true"));
            assert_eq!(values, &[("q".to_owned(), "true".to_owned())]);
        }
    }
}

#[test]
fn single_query_models_exclude_the_suffix_and_refuse_stale_requests() {
    use axeyum_solver::{
        solve_smtlib_get_model, solve_smtlib_get_value, solve_smtlib_model, solve_smtlib_with_model,
    };
    let config = SolverConfig::new();
    let input = "(declare-const p Bool)(assert p)(check-sat)(get-model)(declare-fun q () Bool)";
    let solved = solve_smtlib_with_model(input, &config).unwrap();
    let late = solved.script.arena.find_symbol("q").unwrap();
    assert!(solved.model.unwrap().get(late).is_none());
    let CheckResult::Sat(model) = solved.outcome.result else {
        panic!()
    };
    assert!(model.get(late).is_none());
    for result in [
        solve_smtlib_get_model(input, &config),
        solve_smtlib_model(input, &config),
    ] {
        let m = result.unwrap().unwrap();
        assert_eq!(m.constants.len(), 1);
        assert_eq!(m.constants[0].0, "p");
    }
    let stale = format!("{input}(get-model)(get-value (q))");
    assert!(solve_smtlib_get_model(&stale, &config).is_err());
    assert!(solve_smtlib_get_value(&stale, &config).is_err());
}

#[test]
fn definitions_invalidate_results_even_without_new_model_constants() {
    for definition in [
        "(declare-fun f (Bool) Bool)",
        "(define-const q Bool true)",
        "(define-sort B () Bool)",
        "(declare-sort S 0)",
    ] {
        let responses = session(&format!(
            "(set-option :produce-unsat-cores true)(set-option :produce-proofs true)
             (assert false)(check-sat){definition}(get-unsat-core)(get-proof)(check-sat)"
        ));
        assert!(
            matches!(
                responses.as_slice(),
                [
                    SmtLibResponse::CheckSat(CheckResult::Unsat),
                    SmtLibResponse::Error { command: core, .. },
                    SmtLibResponse::Error { command: proof, .. },
                    SmtLibResponse::CheckSat(CheckResult::Unsat),
                ] if core == "get-unsat-core" && proof == "get-proof"
            ),
            "{definition}: {responses:?}"
        );
    }
}

#[test]
fn string_core_must_survive_without_the_packed_length_limit() {
    use axeyum_solver::{solve_smtlib_unsat_core, solve_smtlib_with_model};
    let config = SolverConfig::new();
    let header =
        "(set-option :produce-unsat-cores true)(set-logic QF_SLIA)(declare-const s String)";
    let big = "(assert (! (> (str.len s) 100) :named big))";
    let a = r#"(assert (! (= s "a") :named a))"#;
    let b = r#"(assert (! (= s "bb") :named b))"#;
    let witness = format!(
        r#"{header}{big}(assert (= s "{}"))(check-sat)"#,
        "x".repeat(101)
    );
    let solved = solve_smtlib_with_model(&witness, &config).unwrap();
    assert!(matches!(solved.outcome.result, CheckResult::Sat(_)));
    assert!(
        axeyum_solver::check_model(
            &solved.script.arena,
            &solved.assertions,
            solved.model.as_ref().unwrap()
        )
        .unwrap()
    );
    for body in [format!("{a}{b}{big}"), format!("{big}{a}{b}")] {
        let input = format!("{header}{body}(check-sat)(get-unsat-core)");
        let replies = session(&input);
        let [
            SmtLibResponse::CheckSat(CheckResult::Unsat),
            SmtLibResponse::UnsatCore(core),
        ] = replies.as_slice()
        else {
            panic!("{replies:?}");
        };
        let direct = solve_smtlib_unsat_core(&input, &config).unwrap().unwrap();
        for names in [core, &direct] {
            let selected = [("a", a), ("b", b), ("big", big)]
                .into_iter()
                .filter(|(name, _)| names.iter().any(|n| n == name))
                .map(|(_, formula)| formula)
                .collect::<String>();
            assert!(
                matches!(
                    session(&format!("{header}{selected}(check-sat)")).as_slice(),
                    [SmtLibResponse::CheckSat(CheckResult::Unsat)]
                ),
                "{names:?}"
            );
        }
    }
}

#[test]
fn assumption_proof_refusal_expires_at_the_next_plain_or_empty_check() {
    use axeyum_solver::solve_smtlib_get_proof;
    let header = "(set-option :produce-proofs true)(set-option :produce-unsat-cores true)
        (set-logic QF_LIA)(declare-const x Int)(assert (! (> x 5) :named lower))";
    let query = format!("{header}(check-sat-assuming ((< x 3)))(get-proof)");
    for check in ["(check-sat)", "(check-sat-assuming ())"] {
        let input = format!("{query}(get-unsat-core)(check-sat)(assert (< x 3)){check}(get-proof)");
        let replies = session(&input);
        assert!(
            matches!(replies.as_slice(), [
            SmtLibResponse::CheckSat(CheckResult::Unsat),
            SmtLibResponse::Error { command, .. },
            SmtLibResponse::UnsatCore(names),
            SmtLibResponse::CheckSat(CheckResult::Sat(_)),
            SmtLibResponse::CheckSat(CheckResult::Unsat),
            SmtLibResponse::Proof(_)
        ] if command == "get-proof" && names == &["lower"]),
            "{replies:?}"
        );
    }
    assert!(
        solve_smtlib_get_proof(&query, &SolverConfig::new())
            .unwrap()
            .is_none()
    );
}

#[test]
fn typed_evidence_requests_refuse_stale_checks_and_expired_string_budgets() {
    use axeyum_solver::{solve_smtlib_get_proof, solve_smtlib_unsat_core};
    let config = SolverConfig::new();
    for change in ["(push 1)", "(declare-const q Bool)", "(reset-assertions)"] {
        let text = format!("(assert false)(check-sat){change}(get-proof)(get-unsat-core)");
        assert!(solve_smtlib_get_proof(&text, &config).is_err());
        assert!(solve_smtlib_unsat_core(&text, &config).is_err());
    }
    let timed = config.with_timeout(std::time::Duration::ZERO);
    let input = "(set-logic QF_SLIA)(declare-const s String)
        (assert (! (= (str.len s) 1) :named a))
        (assert (! (= (str.len s) 2) :named b))(check-sat)(get-unsat-core)";
    assert!(solve_smtlib_unsat_core(input, &timed).unwrap().is_none());
    assert!(
        solve_smtlib_unsat_core(input, &SolverConfig::new())
            .unwrap()
            .is_some()
    );
}

#[test]
fn global_definitions_are_acknowledged_and_remain_active() {
    for close in ["(pop 1)", "(reset-assertions)"] {
        let src = format!(
            "(set-option :print-success true)(set-option :global-declarations true)
             (set-option :print-success false)(set-logic QF_UF)
             (push 1)(define-const p Bool false){close}(assert p)(check-sat)"
        );
        let replies = solve_smtlib_session(&src, &SolverConfig::default()).unwrap();
        assert!(
            matches!(
                replies.as_slice(),
                [
                    SmtLibResponse::Success,
                    SmtLibResponse::Success,
                    SmtLibResponse::CheckSat(CheckResult::Unsat),
                ]
            ),
            "{replies:?}"
        );
    }
}

#[test]
fn core_labels_identify_one_active_assertion() {
    use axeyum_solver::{SolverError, solve_smtlib_unsat_core};
    let config = SolverConfig::default();
    let source = |body: &str| {
        format!(
            "(set-option :produce-unsat-cores true)(set-logic QF_UF)(declare-const x Bool)
         {body}(check-sat)(get-unsat-core)"
        )
    };
    for annotation in [
        ":named p",
        ":named |p|",
        ":named q :named r",
        ":named",
        ":named (q)",
    ] {
        let src = source(&format!(
            "(assert (! x :named p))(assert (! (not x) {annotation}))"
        ));
        assert!(
            matches!(
                solve_smtlib_session(&src, &config),
                Err(SolverError::Parse(_))
            ),
            "{src}"
        );
        assert!(
            matches!(
                solve_smtlib_unsat_core(&src, &config),
                Err(SolverError::Parse(_))
            ),
            "{src}"
        );
    }
    let valid = source(
        "(push 1)(assert (! true :named p))(pop 1)
                        (assert (! x :flag :named p))(assert (! (not x) :named q))",
    );
    let labels = vec!["p".to_owned(), "q".to_owned()];
    assert_eq!(
        solve_smtlib_unsat_core(&valid, &config).unwrap(),
        Some(labels.clone())
    );
    assert!(
        matches!(solve_smtlib_session(&valid, &config).unwrap().last(),
                     Some(SmtLibResponse::UnsatCore(names)) if names == &labels)
    );
}

#[test]
fn generated_core_labels_cannot_alias_a_quoted_source_label() {
    use axeyum_solver::{SolverError, solve_smtlib_unsat_core};
    let config = SolverConfig::default();
    for body in [
        "(assert x)(assert (! (not x) :named |assertion #0|))",
        "(assert true)(assert (! false :named |assertion #0|))",
    ] {
        let src = format!(
            "(set-option :produce-unsat-cores true)(set-logic QF_UF)
                           (declare-const x Bool){body}(check-sat)(get-unsat-core)"
        );
        assert!(matches!(
            solve_smtlib_unsat_core(&src, &config),
            Err(SolverError::Unsupported(_))
        ));
        assert!(
            matches!(solve_smtlib_session(&src, &config).unwrap().last(),
                         Some(SmtLibResponse::UnsatCore(names)) if names == &["assertion #0"])
        );
    }
}

#[test]
fn scoped_redeclarations_keep_historical_models_and_hide_retired_names() {
    for close in ["(pop 1)", "(reset-assertions)"] {
        let out = lines(&format!(
            "(set-logic QF_UFLIA)
             (push 1)(declare-const retired Bool)(assert retired)
             (declare-const x Bool)(assert x)(check-sat)(get-model)
             {close}
             (declare-const x Int)(assert (= x 17))(check-sat)(get-model)"
        ));
        assert_eq!(out[0], "sat");
        assert!(out[1].contains("(define-fun x () Bool true)"));
        assert!(out[1].contains("retired"));
        assert_eq!(out[2], "sat");
        assert!(out[3].contains("(define-fun x () Int 17)"));
        assert!(!out[3].contains("retired"));

        let out = lines(&format!(
            "(set-logic QF_UFLIA)
             (push 1)(declare-fun f (Bool) Bool)
             (assert (f true))(check-sat)(get-model)
             {close}
             (declare-fun f (Int) Int)
             (assert (= (f 1) 17))(check-sat)(get-model)"
        ));
        assert_eq!(out[0], "sat");
        assert!(out[1].contains("Bool)) Bool"), "{}", out[1]);
        assert_eq!(out[2], "sat");
        assert!(out[3].contains("Int)) Int"), "{}", out[3]);
    }
}

#[test]
fn datatype_scopes_keep_historical_terms_and_rebind_constructor_names() {
    for close in ["(pop 1)", "(reset-assertions)"] {
        let out = lines(&format!(
            "(set-logic QF_DT)
             (push 1)(declare-datatype D ((c (field Int))))
             (assert (not (= (field (c 1)) 1)))(check-sat)
             {close}(declare-datatype D ((c (field Bool))))
             (assert (field (c true)))(check-sat)"
        ));
        assert_eq!(out, ["unsat", "sat"]);
    }
}

#[test]
fn explicit_local_declarations_are_acknowledged_and_retire() {
    let src = "(set-option :print-success true)(set-option :global-declarations false)
               (set-option :print-success false)(set-logic QF_UFLIA)
               (push 1)(declare-const x Bool)(pop 1)
               (declare-const x Int)(assert (= x 17))(check-sat)";
    let replies = solve_smtlib_session(src, &SolverConfig::default()).unwrap();
    assert!(
        matches!(
            replies.as_slice(),
            [
                SmtLibResponse::Success,
                SmtLibResponse::Success,
                SmtLibResponse::CheckSat(CheckResult::Sat(_)),
            ]
        ),
        "{replies:?}"
    );
}

#[test]
fn wide_packed_string_models_render_source_values_after_scope_exit() {
    let old = "a".repeat(32);
    let new = "b".repeat(32);
    let out = lines(&format!(
        "(set-logic QF_S)(push 1)(declare-const x String)
         (assert (= x \"{old}\"))(check-sat)(get-model)(get-value (x))(pop 1)
         (declare-const y String)(assert (= y \"{new}\"))(check-sat)(get-model)(get-value (y))"
    ));
    assert_eq!(out[0], "sat");
    assert!(out[1].contains(&format!("(define-fun x () String \"{old}\")")));
    assert_eq!(out[2], format!("((x \"{old}\"))"));
    assert_eq!(out[3], "sat");
    assert!(out[4].contains(&format!("(define-fun y () String \"{new}\")")));
    assert!(!out[4].contains("define-fun x"));
    assert_eq!(out[5], format!("((y \"{new}\"))"));
}

#[test]
fn get_model_completes_only_visible_unused_functions() {
    let script = "(set-logic QF_UFLIA)
        (declare-fun keep (Bool) Bool)
        (push 1)(declare-fun drop (Bool) Int)(check-sat)(get-model)
        (pop 1)(check-sat)(get-model)";
    let out = lines(script);
    assert_eq!(out[0], "sat");
    assert!(out[1].contains("(define-fun keep ((x!0 Bool)) Bool false)"));
    assert!(out[1].contains("(define-fun drop ((x!0 Bool)) Int 0)"));
    assert_eq!(out[2], "sat");
    assert!(out[3].contains("(define-fun keep ((x!0 Bool)) Bool false)"));
    assert!(!out[3].contains("define-fun drop"));

    let typed = axeyum_solver::solve_smtlib_get_model(
        "(set-logic QF_UF)(declare-fun f (Bool) Bool)(check-sat)(get-model)",
        &SolverConfig::new(),
    )
    .unwrap()
    .unwrap();
    assert_eq!(typed.functions.len(), 1);
    assert_eq!(typed.functions[0].0, "f");
    assert_eq!(
        typed.functions[0].1.default_value(),
        axeyum_ir::Value::Bool(false)
    );
}

#[test]
fn get_value_and_get_model_agree_on_new_function_applications() {
    let prefix = "(set-logic QF_UFLIA)
                  (declare-fun f (Bool) Bool)
                  (declare-fun g (Bool) Int)(check-sat)";
    let values = "(get-value ((f true) (g (f false))))";
    let out = lines(&format!("{prefix}(get-model){values}"));
    assert!(out[1].contains("(define-fun f ((x!0 Bool)) Bool false)"));
    assert!(out[1].contains("(define-fun g ((x!0 Bool)) Int 0)"));
    assert_eq!(out[2], "(((f true) false) ((g (f false)) 0))");

    let typed =
        axeyum_solver::solve_smtlib_get_value(&format!("{prefix}{values}"), &SolverConfig::new())
            .unwrap()
            .unwrap();
    assert_eq!(
        typed,
        [axeyum_ir::Value::Bool(false), axeyum_ir::Value::Int(0)]
    );
}

#[test]
fn source_sequence_conflict_drives_session_verdict_without_a_packed_proof() {
    let source = include_str!(
        "../../../corpus/regression/cvc5/seq/cvc5__cli__regress0__seq__update-eq-unsat.smt2"
    );
    let source = format!("(set-option :produce-proofs true)\n{source}\n(get-proof)");
    let responses = session(&source);
    assert!(matches!(
        responses.as_slice(),
        [
            SmtLibResponse::CheckSat(CheckResult::Unsat),
            SmtLibResponse::Unsupported { command, detail },
        ] if command == "get-proof" && detail.contains("source-level")
    ));
    let verdicts = axeyum_solver::solve_smtlib_incremental(&source, &SolverConfig::new()).unwrap();
    assert!(matches!(verdicts.as_slice(), [CheckResult::Unsat]));

    let before_conflict =
        source.replace("(assert (= (str.len x) 1))", "") + "\n(assert (= (str.len x) 1))";
    assert!(matches!(
        session(&before_conflict).first(),
        Some(SmtLibResponse::CheckSat(CheckResult::Sat(_)))
    ));
    let scoped = source.replace(
        "(assert (= (str.len x) 1))",
        "(push 1) (assert (= (str.len x) 1)) (pop 1)",
    );
    assert!(matches!(
        session(&scoped).first(),
        Some(SmtLibResponse::CheckSat(CheckResult::Sat(_)))
    ));
}

#[test]
fn contextual_empty_sequence_and_out_of_bounds_nth_replay() {
    let source = include_str!(
        "../../../corpus/regression/cvc5/seq/cvc5__cli__regress1__seq__issue8148-const-mv.smt2"
    );
    assert!(matches!(
        axeyum_solver::solve_smtlib_incremental(source, &SolverConfig::new())
            .unwrap()
            .as_slice(),
        [CheckResult::Sat(_)]
    ));
    for (source, expected) in [
        (source.to_owned(), 1),
        (
            source.replace("(assert (seq.nth e!0 0))", "(assert (not (seq.nth e!0 0)))"),
            0,
        ),
    ] {
        let solved = axeyum_solver::solve_smtlib_with_model(&source, &SolverConfig::new()).unwrap();
        let model = solved.model.as_ref().expect("expected the packed model");
        assert!(
            axeyum_solver::check_model(&solved.script.arena, &solved.assertions, model).unwrap()
        );
        let id = solved.script.arena.find_symbol("e!0").unwrap();
        assert!(matches!(
            model.get(id),
            Some(axeyum_ir::Value::Bv { value: 0, .. })
        ));
        let (out_of_bounds, _, _) = solved
            .script
            .arena
            .symbols()
            .find(|(_, name, _)| name.starts_with("!seq.nth.oob."))
            .unwrap();
        assert_eq!(
            model.get(out_of_bounds),
            Some(axeyum_ir::Value::Bv {
                width: 1,
                value: expected
            }),
        );
    }
}
