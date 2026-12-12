use axeyum_solver::{SolverConfig, produce_evidence_smtlib_with_script, solve_smtlib};
use std::time::{Duration, Instant};

fn main() {
    let mut args = std::env::args().skip(1);
    let ms: u64 = args.next().unwrap().parse().unwrap();
    let mode = args.next().unwrap();
    let path = args.next().unwrap();
    let source = std::fs::read_to_string(&path).unwrap();
    let config = SolverConfig::new().with_timeout(Duration::from_millis(ms));
    let start = Instant::now();
    let status = match mode.as_str() {
        "solve" => solve_smtlib(&source, &config).map(|outcome| match outcome.result {
            axeyum_solver::CheckResult::Sat(_) => "sat",
            axeyum_solver::CheckResult::Unsat => "unsat",
            axeyum_solver::CheckResult::Unknown(_) => "unknown",
        }),
        "report" => produce_evidence_smtlib_with_script(&source, &config)
            .map(|outcome| outcome.report.evidence.kind_label()),
        _ => panic!("expected solve or report"),
    };
    let ns = start.elapsed().as_nanos();
    println!("{ms}\t{mode}\t{path}\t{ns}\t{}", status.unwrap());
}
