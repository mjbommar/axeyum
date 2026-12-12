use axeyum_solver::{SolverConfig, LraReconstructCtx, produce_evidence_smtlib_with_script,
                    reconstruct_lra_proof, scan_proof_fragment, smtlib::smtlib_query_assertions};
use std::time::{Duration, Instant};

fn main() {
    let config = SolverConfig::new().with_timeout(Duration::from_secs(3));
    for path in std::env::args().skip(1) {
        let source = std::fs::read_to_string(&path).unwrap();
        let report = produce_evidence_smtlib_with_script(&source, &config).unwrap();
        let arena = &report.script.arena;
        let start = Instant::now();
        let assertions = smtlib_query_assertions(&report.script).unwrap();
        let query = start.elapsed();
        let start = Instant::now();
        let certificate = axeyum_solver::lra_farkas_certificate(arena, &assertions).unwrap();
        let farkas = start.elapsed();
        assert!(certificate.is_some());
        let start = Instant::now();
        let mut ctx = LraReconstructCtx::try_new_over_constructed_reals().unwrap();
        let context = start.elapsed();
        let start = Instant::now();
        let term = reconstruct_lra_proof(&mut ctx, arena, &assertions).unwrap();
        let reconstruct = start.elapsed();
        let start = Instant::now();
        let inferred = ctx.kernel_mut().infer(term).unwrap();
        let false_name = ctx.arith().logic.false_;
        let false_term = ctx.kernel_mut().const_(false_name, vec![]);
        assert!(ctx.kernel_mut().def_eq(inferred, false_term));
        let kernel_check = start.elapsed();
        let start = Instant::now();
        let fragment = scan_proof_fragment(arena, &assertions);
        let scan = start.elapsed();
        println!("{path}\t{fragment:?}\t{}\t{}\t{}\t{}\t{}\t{}",
                 query.as_nanos(), farkas.as_nanos(), context.as_nanos(),
                 reconstruct.as_nanos(), kernel_check.as_nanos(), scan.as_nanos());
    }
}
