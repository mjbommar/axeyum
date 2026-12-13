//! Regression: the NIA/NRA relaxation honors config.timeout instead of running
//! many seconds past it (task #84 — a hang/OOM risk on large lazy-SMT cubes).
//! The deadline poll is soundness-neutral (only slow → Unknown), so this asserts
//! a timely result and rejects a false refutation.
#![cfg(feature = "full")]
use std::time::{Duration, Instant};

use axeyum_solver::{CheckResult, SolverConfig, solve_smtlib};

const MOD_03: &str = include_str!(
    "../../../corpus/public-curated/non-incremental/QF_NIA/cvc5-regress-clean/cli__regress1__arith__mod.03.smt2"
);

#[test]
fn nia_relaxation_honors_timeout() {
    // The two-second solve must return well below the historical overrun.
    // Keep the tracked input fixed so a missing corpus cannot pass the test.
    let cfg = SolverConfig::new().with_timeout(Duration::from_secs(2));
    let start = Instant::now();
    let result = solve_smtlib(MOD_03, &cfg)
        .expect("decides without error")
        .result;
    let elapsed = start.elapsed();
    assert!(
        matches!(result, CheckResult::Sat(_) | CheckResult::Unknown(_)),
        "a satisfiable mod.03 input cannot yield a refutation: {result:?}"
    );
    assert!(
        elapsed < Duration::from_secs(8),
        "the NIA relaxation must honor the 2s budget (returned in {elapsed:?}, not run many seconds past it)"
    );
}
