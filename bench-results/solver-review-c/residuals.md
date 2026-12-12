# Supplemental array and induction probes

Run in a clean build directory with the locked release `full` solver.
The recorded probe used libraries built at `a7082e65e` and the inputs pinned
by `unsat.jsonl` plus the two false induction controls in the same revision.
The shell compares output against the complete transcript, including order,
positive checks, refusals and the two negative controls. Any difference
requires review. The explicit 3 s solver budget is per discharge. Offline
array certification has only the process limits.

Save the Rust block as `/tmp/c-residual.rs` and run the following shell block.

```bash
set -eu
cargo build --locked --release -p axeyum-solver --features full --example review_evidence
deps=target/release/deps
rustc --edition 2024 -O -L dependency="$deps" --extern axeyum_ir=$(echo "$deps"/libaxeyum_ir-*.rlib) --extern axeyum_solver=$(echo "$deps"/libaxeyum_solver-*.rlib) --extern axeyum_smtlib=$(echo "$deps"/libaxeyum_smtlib-*.rlib) /tmp/c-residual.rs -o /tmp/c-residual
{ for path in $(python3 -c 'import json; print(" ".join(x["path"] for x in map(json.loads,open("bench-results/solver-review-c/unsat.jsonl")) if "UncertifiedUnsat" in x["report"]["fresh"]))' ) corpus/regression/uflia_induction/guarded_false_{base,step}.smt2;do timeout 120 prlimit --as=8589934592 -- /tmp/c-residual "$path"; done; } > /tmp/c-residuals.txt
diff -u bench-results/solver-review-c/residuals.txt /tmp/c-residuals.txt
```

```rust
use axeyum_ir::{TermArena, TermId};
use axeyum_solver::{
    CheckResult, SolverConfig, SolverError, certify_array_elim_unsat, check_auto, produce_evidence,
    prove_by_nat_induction, prove_unsat_to_lean, smtlib::smtlib_query_assertions,
};
use std::time::Duration;

fn discharge(
    arena: &mut TermArena,
    terms: &[TermId],
    config: &SolverConfig,
) -> Result<CheckResult, SolverError> {
    let verdict = check_auto(&mut arena.clone(), terms, config)?;
    if !matches!(verdict, CheckResult::Unsat) {
        println!("residual not refuted");
        return Ok(verdict);
    }
    let mut copy = arena.clone();
    let report = produce_evidence(&mut copy, terms, config)?;
    let ev = report.evidence;
    let good = ev.check_outcome(&copy, terms)?;
    let bad = ev.check_outcome(&copy, &[])?;
    assert!(!bad.is_verified());
    println!(
        "residual {} unsat {} {:?} {:?} {:?}",
        terms.len(),
        ev.kind_label(),
        good,
        bad,
        prove_unsat_to_lean(&mut arena.clone(), terms)
    );
    Ok(verdict)
}

fn main() {
    let config = SolverConfig::new().with_timeout(Duration::from_secs(3));
    let path = std::env::args().nth(1).unwrap();
    println!("{path}");
    let text = std::fs::read_to_string(&path).unwrap();
    let mut script = axeyum_smtlib::parse_script(&text).unwrap();
    let terms = smtlib_query_assertions(&script).unwrap();
    if path.contains("qf_abv") {
        let offline =
            axeyum_solver::produce_evidence_smtlib_with_script(&text, &SolverConfig::new())
                .unwrap();
        let ev = &offline.report.evidence;
        println!(
            "offline {} {:?} {:?}",
            ev.kind_label(),
            ev.check_smtlib_outcome(&text),
            ev.check_smtlib_outcome("(assert true)(check-sat)")
        );
        if let Some(cert) = certify_array_elim_unsat(&script.arena, &terms).unwrap() {
            assert!(cert.recheck(&script.arena, &terms).unwrap());
            assert!(!cert.recheck(&script.arena, &[]).unwrap());
            println!("array verified, empty subject rejected");
        } else {
            println!("array unavailable");
        }
    } else {
        let result = prove_by_nat_induction(&mut script.arena, &terms, &config, discharge).unwrap();
        println!("induction {result:?}");
    }
}
```

The two extra sources have these SHA-256 digests.

```text
e7ca31b062bda20b322c14f6be32f5f3a366ae4c153daa0269a992099662f134  corpus/regression/uflia_induction/guarded_false_base.smt2
a2f7bb3d192366258c794d2463c3e2cd1f76746c65c92a3869f74c6d0602f410  corpus/regression/uflia_induction/guarded_false_step.smt2
```
