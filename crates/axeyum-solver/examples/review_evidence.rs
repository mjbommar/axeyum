//! Isolated probes for scripts/solver-review-evidence.py. Each call handles one subject.
use axeyum_cnf::{check_alethe, parse_alethe};
use axeyum_solver::{
    Evidence, SolverConfig, check_alethe_lra, produce_evidence_smtlib_with_script,
    scan_proof_fragment, smtlib::smtlib_query_assertions, solve_smtlib_get_proof,
};
use std::{
    io::Read,
    time::{Duration, Instant},
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut source = String::new();
    std::io::stdin().read_to_string(&mut source)?;
    let config = SolverConfig {
        timeout: Some(Duration::from_secs(3)),
        ..Default::default()
    };
    let start = Instant::now();
    let mode = std::env::args().nth(1);
    match mode.as_deref() {
        Some("proof") => {
            let Some(text) = solve_smtlib_get_proof(&source, &config)? else {
                println!("absent");
                return Ok(());
            };
            let produced = start.elapsed().as_nanos();
            let mut commands = parse_alethe(&text)?;
            let plain = matches!(check_alethe(&commands), Ok(true));
            let arithmetic = matches!(check_alethe_lra(&commands), Ok(true));
            // With every initial premise removed, the proof must fail.
            commands.retain(|c| !matches!(c, axeyum_cnf::AletheCommand::Assume { .. }));
            let damaged = matches!(check_alethe(&commands), Ok(true))
                || matches!(check_alethe_lra(&commands), Ok(true));
            println!(
                "present\t{produced}\t{}\t{plain}\t{arithmetic}\t{damaged}",
                text.len()
            );
        }
        Some("report" | "report-unscanned") => {
            let result = produce_evidence_smtlib_with_script(&source, &config)?;
            let produced = start.elapsed().as_nanos();
            let ev = &result.report.evidence;
            let (fragment, scan_ns) = if !result.arena_view_faithful {
                ("source".into(), 0)
            } else if mode.as_deref() == Some("report-unscanned") {
                ("unscanned".into(), 0)
            } else {
                let scan = Instant::now();
                let fragment = scan_proof_fragment(
                    &result.script.arena,
                    &smtlib_query_assertions(&result.script)?,
                );
                (format!("{fragment:?}"), scan.elapsed().as_nanos())
            };
            let check = Instant::now();
            let retained = result.check_outcome();
            let check_ns = check.elapsed().as_nanos();
            let check = Instant::now();
            let fresh = ev.check_smtlib_outcome(&source);
            let fresh_ns = check.elapsed().as_nanos();
            let check = Instant::now();
            let changed = ev.check_smtlib_outcome("(assert true)(check-sat)");
            let changed_ns = check.elapsed().as_nanos();
            let (unknown_kind, unknown_detail) = match ev {
                Evidence::Unknown(reason) => (
                    reason.kind.wire_name(),
                    reason.detail.replace(['\t', '\r', '\n'], " "),
                ),
                _ => ("", String::new()),
            };
            let backend_tag = &result.report.provenance.backend;
            println!(
                "{}\t{fragment}\t{produced}\t{scan_ns}\t{check_ns}\t{retained:?}\t{fresh:?}\t{changed:?}\t{:?}\t{fresh_ns}\t{changed_ns}\t{backend_tag}\t{unknown_kind}\t{unknown_detail}",
                ev.kind_label(),
                result.report.trusted_steps
            );
        }
        _ => return Err("expected report, report-unscanned or proof".into()),
    }
    Ok(())
}
