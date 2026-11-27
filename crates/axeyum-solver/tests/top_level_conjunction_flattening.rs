//! Top-level `and` flattening in the front door's preprocessing.
//!
//! `check_auto` splits every top-level conjunction into separate assertions
//! before it pins `x = c` and substitutes `x = t` (`preprocess::reduce_to_fixpoint`).
//! The split is internal to the decision: every model, evidence object and
//! unsat core here is checked against the ORIGINAL, unflattened assertions.
//!
//! The SMT-LIB files under `tests/data/rules_as_code/` are copies of two
//! obligations `scripts/rules_ir.py` emitted for the `usc-t2-s6314-equals-limit`
//! typed-IR regression pack, kept here so the fixtures directory can be
//! regenerated without moving these tests.
#![cfg(feature = "full")]

use axeyum_ir::{Op, TermArena, TermId, TermNode};
use axeyum_smtlib::parse_script;
use axeyum_solver::{
    CheckResult, Evidence, SolverConfig, check_auto, check_model, produce_evidence,
    solve_smtlib_unsat_core, unsat_core,
};

const READINGS_DIFFER_SAT: &str = include_str!("data/rules_as_code/s6314-readings-differ-sat.smt2");
const LIMIT_AT_LEAST_SIXTY_UNSAT: &str =
    include_str!("data/rules_as_code/s6314-limit-at-least-sixty-percent-unsat.smt2");

fn is_and(arena: &TermArena, term: TermId) -> bool {
    matches!(
        arena.node(term),
        TermNode::App {
            op: Op::BoolAnd,
            ..
        }
    )
}

/// The conjuncts of every assertion, written out as separate assertions.
fn split(arena: &TermArena, assertions: &[TermId]) -> Vec<TermId> {
    let mut out = Vec::new();
    let mut work: Vec<TermId> = assertions.iter().rev().copied().collect();
    while let Some(term) = work.pop() {
        match arena.node(term) {
            TermNode::App {
                op: Op::BoolAnd,
                args,
            } => work.extend(args.iter().rev().copied()),
            _ => out.push(term),
        }
    }
    out
}

#[test]
fn readings_differ_goal_as_one_conjunction_is_sat_and_replays_against_the_script() {
    let mut script = parse_script(READINGS_DIFFER_SAT).unwrap();
    let assertions = script.assertions.clone();
    // The fixture must still state its goal as ONE `(assert (and …))`, or this
    // test no longer exercises the flattening.
    assert!(is_and(&script.arena, *assertions.last().unwrap()));

    let CheckResult::Sat(model) =
        check_auto(&mut script.arena, &assertions, &SolverConfig::default()).unwrap()
    else {
        panic!("the two readings differ for some State");
    };
    assert!(check_model(&script.arena, &assertions, &model).unwrap());

    let report = produce_evidence(&mut script.arena, &assertions, &SolverConfig::default())
        .expect("evidence");
    assert!(matches!(report.evidence, Evidence::Sat(_)));
    assert_eq!(report.provenance.assertion_count, assertions.len());
    assert!(report.evidence.check(&script.arena, &assertions).unwrap());

    // Same verdict when the conjuncts are written as separate assertions.
    let separate = split(&script.arena, &assertions);
    assert!(separate.len() > assertions.len());
    assert!(matches!(
        check_auto(&mut script.arena, &separate, &SolverConfig::default()).unwrap(),
        CheckResult::Sat(_)
    ));
}

#[test]
fn conjunctive_unsat_obligation_certifies_against_the_unflattened_script() {
    let mut script = parse_script(LIMIT_AT_LEAST_SIXTY_UNSAT).unwrap();
    let assertions = script.assertions.clone();
    assert!(assertions.iter().any(|&a| is_and(&script.arena, a)));

    assert_eq!(
        check_auto(&mut script.arena, &assertions, &SolverConfig::default()).unwrap(),
        CheckResult::Unsat
    );
    let report = produce_evidence(&mut script.arena, &assertions, &SolverConfig::default())
        .expect("evidence");
    assert!(report.evidence.is_certified(), "{:?}", report.evidence);
    assert!(report.evidence.check(&script.arena, &assertions).unwrap());

    // The core names ORIGINAL assertion indices, and that subset is unsat.
    let core = unsat_core(&mut script.arena, &assertions, &SolverConfig::default())
        .unwrap()
        .expect("unsat has a core");
    assert!(!core.is_empty() && core.iter().all(|&i| i < assertions.len()));
    let subset: Vec<TermId> = core.iter().map(|&i| assertions[i]).collect();
    assert_eq!(
        check_auto(&mut script.arena, &subset, &SolverConfig::default()).unwrap(),
        CheckResult::Unsat
    );
}

#[test]
fn named_unsat_core_reports_the_conjunction_by_its_own_name() {
    // `goal` is one `and` whose first conjunct the preprocessing pins; the core
    // must still name `goal` and `cap` (script assertions), never a conjunct.
    let script = "
        (set-logic QF_LIA)
        (declare-const r Int) (declare-const x Int) (declare-const y Int)
        (assert (! (and (= r 1) (> x (+ r 4))) :named goal))
        (assert (! (< x 3) :named cap))
        (assert (! (> y 0) :named other))
        (check-sat)";
    let mut names = solve_smtlib_unsat_core(script, &SolverConfig::default())
        .unwrap()
        .expect("unsat");
    names.sort();
    assert_eq!(names, vec!["cap".to_owned(), "goal".to_owned()]);
}
