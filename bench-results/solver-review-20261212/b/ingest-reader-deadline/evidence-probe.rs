use axeyum_solver::{Evidence, SolverConfig, produce_evidence_smtlib_with_script};
use std::{env, fs, io::{self, Write}, time::{Duration, Instant}};
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let path = env::args_os().nth(1).expect("SMT-LIB source");
    let source = fs::read_to_string(path)?;
    println!("READ bytes={}", source.len());
    io::stdout().flush()?;
    let start = Instant::now();
    let config = SolverConfig::new().with_timeout(Duration::from_secs(3));
    let result = produce_evidence_smtlib_with_script(&source, &config)?;
    let Evidence::Unknown(reason) = &result.report.evidence else {
        return Err("expected structured ingest unknown".into());
    };
    println!("REPORT {:?} {:?} backend={} faithful={} elapsed_ns={}",reason.kind,
        reason.detail,result.report.provenance.backend,result.arena_view_faithful,start.elapsed().as_nanos());
    println!("RETAINED {:?}",result.check_outcome()?);
    Ok(())
}
