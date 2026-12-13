use axeyum_solver::{SolverConfig, CheckResult, solve_smtlib, produce_evidence_smtlib_with_script};
use std::{env, fs, time::{Duration, Instant}};
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let path = env::args_os().nth(1).expect("input path");
    let mode = env::args().nth(2).expect("mode");
    let source = fs::read_to_string(path)?;
    let config = SolverConfig::new().with_timeout(Duration::from_secs(3));
    let start = Instant::now();
    if mode == "solve" {
        let outcome = solve_smtlib(&source, &config)?;
        let verdict = match outcome.result { CheckResult::Sat(_) => "sat", CheckResult::Unsat => "unsat",
            CheckResult::Unknown(_) => "unknown" };
        println!("{verdict}\t{}\t{outcome:?}", start.elapsed().as_nanos());
    } else {
        let report = produce_evidence_smtlib_with_script(&source, &config)?;
        let ns = start.elapsed().as_nanos();
        let ev = &report.report.evidence;
        println!("{}\t{ns}\t{:?}\t{:?}\t{:?}",ev.kind_label(), report.check_outcome(),
            ev.check_smtlib_outcome(&source),ev.check_smtlib_outcome("(assert true)(check-sat)"));
    }
    Ok(())
}
