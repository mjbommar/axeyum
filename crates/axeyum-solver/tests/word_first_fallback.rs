//! Word-first parse fallback (T-B.4d) at the full front door (`solve_smtlib`).
//!
//! The bounded ADR-0029 string encoder rejects a whole class of scripts *at
//! parse*: a string literal over the adaptive length cap
//! (`STRING_LITERAL_MAX_LEN`, 256 bytes), a `str.++` whose bounded result width
//! exceeds the cap (`STRING_BOUND_CAP`, 512 bytes), or another bounded-encoder
//! capacity limit. (The caps were 13/26 when this fallback landed; the historic
//! issue shapes below now parse bounded and must still decide.) These caps are an artifact of the
//! *bounded* encoding — a pure word-equation problem is decidable unbounded no
//! matter how long its literals or how wide its concats. The word-first fallback
//! retries such a declined parse with a word-level-only build (unbounded
//! `Seq(BitVec(18))` IR) and lets the sat-only, replay-checked word route decide
//! it.
//!
//! These are the exact shapes measured as `unsupported`-at-parse in the public
//! `cvc5-regress-clean` `QF_S`/`QF_SLIA` corpora (e.g. `issue6520`, `issue6681`),
//! reproduced here as minimal inline scripts (no NAS corpus path referenced).
//!
//! Two invariants are pinned:
//!
//! - **Coverage.** Scripts the bounded parse rejects, but which *are* pure word
//!   equations, now decide `sat` through the fallback — never a bounded parse
//!   error, never a wrong `unsat` (the word route has no `unsat` capability).
//! - **Honesty on decline.** A rejected script that is *not* a pure word-equation
//!   problem (e.g. it mixes in `str.indexof`) reproduces the **original** bounded
//!   parse error, so a previously-`unsupported` script never silently becomes a
//!   bare `unknown`/`sat`.
#![cfg(feature = "full")]

use std::time::Duration;

use axeyum_solver::{
    CheckResult, SmtLibResponse, SolverConfig, SolverError, solve_smtlib, solve_smtlib_incremental,
    solve_smtlib_session,
};

fn config() -> SolverConfig {
    SolverConfig::new().with_timeout(Duration::from_secs(10))
}

fn solve_first_occurrence(assertions: &str) -> CheckResult {
    let text = format!(
        "(set-logic QF_SLIA)\
         (declare-const s String)(declare-const pad String)\
         (assert (= pad \"abcdefghijklmn\")){assertions}(check-sat)"
    );
    solve_smtlib(&text, &config())
        .expect("first-occurrence word fallback should parse")
        .result
}

#[test]
fn source_only_session_retains_output_order_and_declines_flat_model() {
    let input = format!(
        r#"(set-logic QF_S)(echo "start")(declare-const s String)
           (assert (= s "{}"))(check-sat)(get-model)(echo "done")"#,
        "a".repeat(257)
    );
    let responses = solve_smtlib_session(&input, &config()).unwrap();
    assert!(matches!(responses.as_slice(), [
        SmtLibResponse::Echo(start),
        SmtLibResponse::CheckSat(CheckResult::Sat(_)),
        SmtLibResponse::Unsupported { command, .. },
        SmtLibResponse::Echo(done)
    ] if start == r#""start""# && done == r#""done""# && command == "get-model"));
    assert!(matches!(
        solve_smtlib_incremental(&input, &config())
            .unwrap()
            .as_slice(),
        [CheckResult::Sat(_)]
    ));
}

#[test]
fn oversized_trailing_assertions_do_not_block_an_empty_query() {
    let input = format!(
        r#"(set-logic QF_S)(declare-const s String)(check-sat)
           (assert (= s "{}"))(assert (= s "b"))(exit)"#,
        "a".repeat(257)
    );
    // The all-assertions API must never silently drop the suffix.
    assert!(axeyum_smtlib::parse_script(&input).is_err());
    assert!(matches!(
        solve_smtlib(&input, &config()).unwrap().result,
        CheckResult::Sat(_)
    ));
    assert!(matches!(
        solve_smtlib_incremental(&input, &config())
            .unwrap()
            .as_slice(),
        [CheckResult::Sat(_)]
    ));
}

#[test]
fn source_string_verdict_uses_assertions_at_the_check() {
    for width in [1, 257] {
        let input = format!(
            "(set-logic QF_S)(declare-const s String)(assert (= s \"{}\"))\
             (check-sat)(assert (= s \"b\"))",
            "a".repeat(width)
        );
        assert!(matches!(
            solve_smtlib(&input, &config()).unwrap().result,
            CheckResult::Sat(_)
        ));
        let results = solve_smtlib_incremental(&input, &config()).unwrap();
        assert!(matches!(results.as_slice(), [CheckResult::Sat(_)]));

        let no_check = input.replace("(check-sat)", "");
        assert!(
            solve_smtlib_incremental(&no_check, &config())
                .unwrap()
                .is_empty()
        );
        let two_checks = format!("{input}(check-sat)");
        assert!(solve_smtlib(&two_checks, &config()).is_err());
        let session = solve_smtlib_incremental(&two_checks, &config());
        assert!(matches!(
            session.unwrap().as_slice(),
            [CheckResult::Sat(_), CheckResult::Unsat]
        ));
    }
}

/// `issue6520` verbatim — a single pure word equation `(= (str.++ "AB" b c)
/// (str.++ c "B" a))`, declared `sat`. Its bounded result width (`2 + 12 + 12 = 26`)
/// exceeds `STRING_BOUND_CAP = 24`, so the bounded parse rejects it; the fallback's
/// word route decides it. `b`/`c` recur on both sides (a quadratic system), so the
/// search *may* burn its Skolem cap to `unknown` — acceptable — but it must never
/// return a wrong `unsat` or a bounded parse error.
#[test]
fn issue6520_decides_via_fallback() {
    let text = "(set-logic QF_SLIA)\
                (declare-fun a () String)(declare-fun b () String)(declare-fun c () String)\
                (assert (= (str.++ \"AB\" b c) (str.++ c \"B\" a)))\
                (set-info :status sat)(check-sat)";
    let outcome = solve_smtlib(text, &config()).expect("fallback decides, never a parse error");
    assert!(
        matches!(outcome.result, CheckResult::Sat(_)),
        "issue6520 is sat; the word-first fallback should decide it, got {:?}",
        outcome.result
    );
    // The declared `:status` is still surfaced for cross-checking.
    assert_eq!(outcome.expected_status.as_deref(), Some("sat"));
    assert_eq!(outcome.logic.as_deref(), Some("QF_SLIA"));
}

/// `issue6681` verbatim — a wide word equation whose bounded result width blows the
/// cap. Declared `sat`; the fallback decides it.
#[test]
fn issue6681_decides_via_fallback() {
    let text = "(set-logic QF_SLIA)\
                (declare-fun a () String)(declare-fun b () String)\
                (declare-fun c () String)(declare-fun d () String)\
                (assert (= (str.++ \"A\" a \"CBA\" b \"BA\" d) (str.++ b \"BA\" d a \"CBA\" c)))\
                (set-info :status sat)(check-sat)";
    let outcome = solve_smtlib(text, &config()).expect("fallback decides, never a parse error");
    assert!(
        matches!(outcome.result, CheckResult::Sat(_)),
        "issue6681 is sat; got {:?}",
        outcome.result
    );
}

/// An **over-long literal** (14 bytes > the adaptive 13-byte cap): the bounded parse
/// rejects the literal wholesale, and only the word-first fallback can decide the
/// (linear, hence easy) equation. The witness is fully concrete, so it is `sat`.
#[test]
fn over_long_literal_linear_decides() {
    let text = "(set-logic QF_S)\
                (declare-const x String)(declare-const y String)\
                (assert (= x (str.++ \"abcdefghijklmn\" y)))(assert (= y \"nopq\"))(check-sat)";
    let outcome = solve_smtlib(text, &config()).expect("fallback decides the over-long literal");
    assert!(
        matches!(outcome.result, CheckResult::Sat(_)),
        "x = \"abcdefghijklmnopqr\" is sat; got {:?}",
        outcome.result
    );
}

/// A **wide variable concat** whose bounded result width (`8 + 12 + 12 = 32`) exceeds
/// `STRING_BOUND_CAP = 24`. The bounded parse
/// rejects it at the width cap; the fallback decides the linear system `sat`.
#[test]
fn wide_variable_concat_decides() {
    let text = "(set-logic QF_S)\
                (declare-const a String)(declare-const b String)(declare-const c String)\
                (assert (= c (str.++ \"AAAAAAAA\" a b)))(assert (= a \"xx\"))(assert (= b \"yy\"))\
                (check-sat)";
    let outcome = solve_smtlib(text, &config()).expect("fallback decides the wide concat");
    assert!(
        matches!(outcome.result, CheckResult::Sat(_)),
        "the wide concat is sat; got {:?}",
        outcome.result
    );
}

/// A rejected script that is **not** a pure word-equation problem — it mixes in
/// `str.indexof`, which none of the unbounded fallback routes represents — must
/// reproduce the **original** bounded parse error, not fabricate an
/// `unknown`/`sat`. This keeps
/// bench/consumer classification identical to the pre-fallback world for anything
/// the word route cannot legitimately upgrade.
#[test]
fn non_word_fragment_reproduces_original_error() {
    // The literal must exceed STRING_LITERAL_MAX_LEN (256 bytes) so the bounded
    // parse still declines; `str.indexof` keeps it outside the word fragment.
    let long = "ijruldtzypabcd".repeat(19); // 266 bytes > 256
    let text = format!(
        "(set-info :status sat)(set-logic QF_SLIA)\
         (declare-const i0 Int)(declare-const s1 String)(declare-const s2 String)\
         (assert (= (str.++ s1 \"{long}\") s2))\
         (assert (= (str.indexof s2 \"z\" 0) i0))(check-sat)"
    );
    match solve_smtlib(&text, &config()) {
        Err(SolverError::Parse(msg)) => {
            // The *bounded* encoder's original decline — surfaced unchanged.
            assert!(
                msg.contains("bounded length") || msg.contains("ADR-0029"),
                "expected the original bounded parse error, got: {msg}"
            );
        }
        other => panic!(
            "a non-word-fragment rejected script must reproduce the original parse \
             error, got {other:?}"
        ),
    }
}

/// The fallback also fronts the incremental entry point: a word-only script is
/// non-incremental by construction, so it yields exactly one decided result.
#[test]
fn incremental_entry_decides_word_only() {
    let text = "(set-logic QF_S)\
                (declare-const x String)(declare-const y String)\
                (assert (= x (str.++ \"abcdefghijkl\" y)))(assert (= y \"mnop\"))(check-sat)";
    let results = solve_smtlib_incremental(text, &config()).expect("incremental fallback decides");
    assert_eq!(results.len(), 1, "one implicit check-sat");
    assert!(
        matches!(results[0], CheckResult::Sat(_)),
        "got {:?}",
        results[0]
    );
}

/// A bounded-representable script is untouched by the fallback: it parses and
/// decides through the ordinary bounded path exactly as before.
#[test]
fn bounded_representable_is_untouched() {
    let text = "(set-logic QF_S)(declare-const x String)\
                (assert (= x (str.++ \"ab\" \"cd\")))(check-sat)";
    let outcome = solve_smtlib(text, &config()).expect("bounded path decides");
    assert!(matches!(outcome.result, CheckResult::Sat(_)));
}

#[test]
fn after_first_occurrence_preserves_smtlib_absence_totality() {
    let after = "(str.substr s (+ (str.indexof s \"=\" 0) 1) \
                 (- (str.len s) (+ (str.indexof s \"=\" 0) 1)))";
    let absent = solve_first_occurrence(&format!(
        "(assert (= s \"abc\"))(assert (str.contains {after} \"a\"))"
    ));
    assert!(matches!(absent, CheckResult::Sat(_)));

    let present = solve_first_occurrence(&format!(
        "(assert (= s \"a=bc\"))\
         (assert (str.contains {after} \"b\"))\
         (assert (= (str.at {after} 0) \"b\"))\
         (assert (= (str.at {after} (- (str.len {after}) 1)) \"c\"))"
    ));
    assert!(matches!(present, CheckResult::Sat(_)));

    let contradiction = solve_first_occurrence(&format!(
        "(assert (= s \"a=bc\"))(assert (not (str.contains {after} \"b\")))"
    ));
    assert_eq!(contradiction, CheckResult::Unsat);
}

#[test]
fn before_first_occurrence_is_empty_when_the_delimiter_is_absent() {
    let before = "(str.substr s 0 (- (str.indexof s \"=\" 0) 0))";
    let present = solve_first_occurrence(&format!(
        "(assert (= s \"ab=cd\"))\
         (assert (str.contains {before} \"a\"))\
         (assert (= (str.at {before} 0) \"a\"))\
         (assert (= (str.at {before} (- (str.len {before}) 1)) \"b\"))"
    ));
    assert!(matches!(present, CheckResult::Sat(_)));

    let absent = solve_first_occurrence(&format!(
        "(assert (= s \"abcd\"))(assert (str.contains {before} \"a\"))"
    ));
    assert_eq!(absent, CheckResult::Unsat);
}

#[test]
fn pyex_empty_view_cannot_contain_a_nonempty_literal() {
    let before = "(str.substr s 0 (- (str.indexof s \"=\" 0) 0))";
    let contradiction = solve_first_occurrence(&format!(
        "(assert (and\
           (not (not (not (= (ite (str.contains {before} \"L\") 1 0) 0))))\
           (not (= (ite (= (str.len {before}) 0) 1 0) 0))))"
    ));
    assert_eq!(contradiction, CheckResult::Unsat);

    let consistent = solve_first_occurrence(&format!(
        "(assert (= (str.len {before}) 0))\
         (assert (not (str.contains {before} \"L\")))"
    ));
    assert!(matches!(consistent, CheckResult::Sat(_)));
}

#[test]
fn first_occurrence_index_guard_is_exact_membership() {
    let present = solve_first_occurrence(
        "(assert (= s \"a=b\"))(assert (>= (- (str.indexof s \"=\" 0) 0) 0))",
    );
    assert!(matches!(present, CheckResult::Sat(_)));

    let absent = solve_first_occurrence(
        "(assert (= s \"ab\"))(assert (>= (- (str.indexof s \"=\" 0) 0) 0))",
    );
    assert_eq!(absent, CheckResult::Unsat);
}

#[test]
fn deeply_nested_optional_fallback_declines_instead_of_aborting() {
    // Over-cap literal (> 256 bytes) → the bounded parse declines and the
    // word-first fallback runs; its depth budget must decline the deep nesting
    // (reproducing the original bounded error) instead of exhausting the stack.
    let mut text = format!(
        "; CR terminates this comment before the nested formula\r(set-logic QF_SLIA)(declare-const s String)\
         (assert (= s \"{}\"))(assert ",
        "abcdefghijklmn".repeat(19) // 266 bytes > 256
    );
    text.push_str(&"(and true ".repeat(2_049));
    text.push_str("true");
    text.push_str(&")".repeat(2_049));
    text.push_str(")(check-sat)");
    assert!(matches!(
        solve_smtlib(&text, &config()),
        Err(SolverError::Parse(_))
    ));
}

/// The historic 14-byte-literal deep-nesting shape (over the ORIGINAL 13-byte
/// cap, under the current 256-byte one) now parses bounded; the parser-side
/// side-channel builders must decline the 2,049-deep conjunction within their
/// depth budgets — never abort — and the bounded route decides it.
#[test]
fn deeply_nested_within_cap_decides_without_aborting() {
    let mut text = "(set-logic QF_SLIA)(declare-const s String)\
                    (assert (= s \"abcdefghijklmn\"))(assert "
        .to_owned();
    text.push_str(&"(and true ".repeat(2_049));
    text.push_str("true");
    text.push_str(&")".repeat(2_049));
    text.push_str(")(check-sat)");
    let outcome = solve_smtlib(&text, &config()).expect("parses bounded and must not abort");
    assert!(
        matches!(outcome.result, CheckResult::Sat(_)),
        "s = the 14-byte literal satisfies the deep trivial conjunction; got {:?}",
        outcome.result
    );
}

#[test]
fn word_recovery_cannot_drop_commands_or_malformed_assertions() {
    let prefix = r#"(set-logic QF_S)(declare-const x String)(assert (= x "\u{100}"))"#;
    for cmd in [
        "(assert)",
        "(assert false true)",
        "(unknown-command)",
        "(set-logic ())",
        "(declare-const x Bool)",
        "(declare-fun x () String)",
        "(declare-const y)",
        "(get-value x)",
        "(get-info ())",
        "(get-option ())",
        "(exit 1)",
        "(minimize 0)",
        "(maximize 0)",
        "(define-fun p () Bool false)",
    ] {
        for body in ["", "(assert false)"] {
            let text = format!("{prefix}{body}{cmd}(check-sat)");
            assert!(axeyum_smtlib::parse_script(&text).is_err(), "{text}");
            assert!(solve_smtlib(&text, &config()).is_err(), "{text}");
            assert!(
                solve_smtlib_incremental(&text, &config()).is_err(),
                "{text}"
            );
            assert!(solve_smtlib_session(&text, &config()).is_err(), "{text}");
        }
    }
    for text in [
        "(set-logic ())(assert true)(check-sat)",
        r#"(declare-const x String)(assert (= x "a"))(bogus)(check-sat)"#,
        r#"(assert (= x "a"))(declare-const x String)(check-sat)"#,
        r#"(assert (= x "\u{100}"))(declare-fun x () String)(check-sat)"#,
        r#"(declare-const x String)(assert (= x "\u{100}"))(check-sat)(bogus)"#,
    ] {
        assert!(solve_smtlib(text, &config()).is_err(), "{text}");
    }
    let valid = format!("{prefix}(declare-const y String)(assert (= y x))(check-sat)(exit)");
    assert!(matches!(
        solve_smtlib(&valid, &config()).unwrap().result,
        CheckResult::Sat(_)
    ));
}
