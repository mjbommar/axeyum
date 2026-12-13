use axeyum_solver::{CheckResult, SmtLibResponse, SolverConfig, produce_evidence_smtlib_with_script,
    solve_smtlib_incremental, solve_smtlib_session};
use std::{io::Read, time::Duration};

fn verdict(value: &CheckResult) -> &'static str {
    match value {
        CheckResult::Sat(_) => "sat",
        CheckResult::Unsat => "unsat",
        CheckResult::Unknown(_) => "unknown",
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut source = String::new();
    std::io::stdin().read_to_string(&mut source)?;
    let config = SolverConfig::new().with_timeout(Duration::from_secs(3));
    match std::env::args().nth(1).as_deref() {
        Some("session") => {
            let full = solve_smtlib_session(&source, &config)?;
            let incremental = solve_smtlib_incremental(&source, &config)?;
            let full: Vec<_> = full.iter().filter_map(|response| match response {
                SmtLibResponse::CheckSat(result) => Some(verdict(result)),
                _ => None,
            }).collect();
            let incremental: Vec<_> = incremental.iter().map(verdict).collect();
            assert_eq!(full, incremental);
            println!("{}", full.join(","));
        }
        Some("evidence") => {
            let report = produce_evidence_smtlib_with_script(&source, &config)?;
            let evidence = &report.report.evidence;
            println!("{}\t{:?}\t{:?}\t{:?}\t{:?}",
                evidence.kind_label(), report.check_outcome(),
                evidence.check_smtlib_outcome(&source),
                evidence.check_smtlib_outcome("(assert true)(check-sat)"),
                evidence.check_smtlib_outcome("(assert false)(check-sat)"));
        }
        _ => return Err("expected session or evidence".into()),
    }
    Ok(())
}
