//! Paired measurements of lazy and eager bit-blasting with equal per-call
//! deadlines. Recheck SAT on the original arena, reject disagreements, and
//! keep unknowns visible. Timings exclude parsing and external replay.
//! Run in release with `--ignored --nocapture --test-threads=1`.
#![cfg(feature = "full")]

use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use axeyum_ir::{Sort, TermArena, TermId};
use axeyum_solver::{CheckResult, SolverConfig, solve, solve_lazy_bv_abstraction};

fn curated_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("corpus")
        .join("qfbv-curated")
}

fn cfg() -> SolverConfig {
    SolverConfig::default().with_timeout(Duration::from_secs(4))
}

fn verdict(r: &CheckResult) -> &'static str {
    match r {
        CheckResult::Sat(_) => "sat",
        CheckResult::Unsat => "unsat",
        CheckResult::Unknown(_) => "unknown",
    }
}

fn compare(path: &Path) {
    let text = std::fs::read_to_string(path).unwrap();
    let script = axeyum_smtlib::parse_script(&text).unwrap();
    let roots = &script.assertions;
    let mut eager_arena = script.arena.clone();
    let mut lazy_arena = script.arena.clone();
    let start = Instant::now();
    let eager = solve(&mut eager_arena, roots, &cfg()).unwrap();
    let eager_ms = start.elapsed().as_secs_f64() * 1000.0;
    let start = Instant::now();
    let lazy = solve_lazy_bv_abstraction(&mut lazy_arena, roots, &cfg()).unwrap();
    let lazy_ms = start.elapsed().as_secs_f64() * 1000.0;
    let (ev, lv) = (verdict(&eager), verdict(&lazy.result));
    println!(
        "{} eager={ev} {eager_ms:.1}ms lazy={lv} {lazy_ms:.1}ms ops={} refined={} rounds={}",
        path.display(),
        lazy.ops_total,
        lazy.ops_refined,
        lazy.rounds
    );
    for result in [&eager, &lazy.result] {
        match result {
            CheckResult::Sat(model) => {
                assert!(axeyum_solver::check_model(&script.arena, roots, model).unwrap());
            }
            CheckResult::Unknown(reason) => println!("{reason:?}"),
            CheckResult::Unsat => {}
        }
    }
    assert!(ev == "unknown" || lv == "unknown" || ev == lv);
}

#[test]
#[ignore = "measurement; run with --ignored --nocapture"]
fn lazy_on_curated_multipliers() {
    for stem in [
        "brummayerbiere3__mulhs08",
        "calypto__problem_9",
        "stp_samples__22930-0601-11",
    ] {
        compare(&curated_dir().join(format!("{stem}.smt2")));
    }
}

#[test]
#[ignore = "measurement; requires public QF_BV files"]
fn lazy_vs_eager_on_small_public_files() {
    let base = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../corpus/public/non-incremental/QF_BV/20221214-p4dfa-XiaoqiChen");
    for rel in [
        "Composition/simple_bit8_na1_nr1_twocond.smt2",
        "MobileDevice/mobiledevice_bit8_na1_nr1_twocond.smt2",
    ] {
        compare(&base.join(rel));
    }
}

/// `x = 1 ∧ x = 2` (the real contradiction) ∧ `r = p*q` (incidental 64-bit mul).
#[allow(clippy::many_single_char_names)] // x, p, q, r are natural BV-variable names
fn build_incidental(a: &mut TermArena, width: u32) -> Vec<TermId> {
    let xs = a.declare("x", Sort::BitVec(width)).unwrap();
    let ps = a.declare("p", Sort::BitVec(width)).unwrap();
    let qs = a.declare("q", Sort::BitVec(width)).unwrap();
    let rs = a.declare("r", Sort::BitVec(width)).unwrap();
    let x = a.var(xs);
    let p = a.var(ps);
    let q = a.var(qs);
    let r = a.var(rs);
    let one = a.bv_const(width, 1).unwrap();
    let two = a.bv_const(width, 2).unwrap();
    let mul = a.bv_mul(p, q).unwrap();
    let c1 = a.eq(x, one).unwrap();
    let c2 = a.eq(x, two).unwrap();
    let c3 = a.eq(r, mul).unwrap();
    vec![c1, c2, c3]
}

#[test]
#[ignore = "measurement; run with --ignored --nocapture"]
fn lazy_decides_incidental_heavy_op_without_refinement() {
    let w = 64u32;

    // eager — bit-blasts the 64-bit multiplier (the mountain).
    let mut a1 = TermArena::new();
    let asserts1 = build_incidental(&mut a1, w);
    let t0 = Instant::now();
    let eager = solve(&mut a1, &asserts1, &cfg()).unwrap();
    let eager_ms = t0.elapsed().as_secs_f64() * 1000.0;

    // The contradiction is independent of the multiplier.
    let mut a2 = TermArena::new();
    let asserts2 = build_incidental(&mut a2, w);
    let t1 = Instant::now();
    let lazy = solve_lazy_bv_abstraction(&mut a2, &asserts2, &cfg()).unwrap();
    let lazy_ms = t1.elapsed().as_secs_f64() * 1000.0;

    println!();
    println!("INCIDENTAL 64-bit multiplier (real contradiction is x=1 ∧ x=2):");
    println!("  eager:  {} in {eager_ms:.0} ms", verdict(&eager));
    println!(
        "  lazy:   {} in {lazy_ms:.0} ms  (ops_total={}, ops_refined={}, rounds={})",
        verdict(&lazy.result),
        lazy.ops_total,
        lazy.ops_refined,
        lazy.rounds
    );

    assert!(matches!(eager, CheckResult::Unsat));
    assert!(
        matches!(lazy.result, CheckResult::Unsat),
        "lazy must decide UNSAT, got {:?}",
        lazy.result
    );
    assert_eq!(
        lazy.ops_refined, 0,
        "lazy must decide WITHOUT materializing the multiplier (0 refined)"
    );
    assert_eq!(lazy.ops_total, 1, "exactly one heavy op present");
}
