//! Direct clausal proof controls for the review's `QF_BV` regression slice.
use axeyum_solver::{
    UnsatProofOutcome, export_qf_bv_unsat_proof_within, smtlib::smtlib_query_assertions,
};
use std::{
    io::Read,
    time::{Duration, Instant},
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut source = String::new();
    std::io::stdin().read_to_string(&mut source)?;
    let script = axeyum_smtlib::parse_script(&source)?;
    if script.uses_bounded_strings || script.word_only_fallback.is_some() {
        return Err("unfaithful clausal subject".into());
    }
    let active = smtlib_query_assertions(&script)?;
    let start = Instant::now();
    let mut proof = match export_qf_bv_unsat_proof_within(
        &script.arena,
        &active,
        Some(start + Duration::from_secs(3)),
    )? {
        UnsatProofOutcome::Proved(proof) => proof,
        UnsatProofOutcome::Satisfiable => return Err("unexpected SAT".into()),
        UnsatProofOutcome::Inconclusive => return Err("inconclusive".into()),
    };
    let produced = start.elapsed().as_nanos();
    let check = Instant::now();
    let verified = proof.recheck_for_bool_terms(&script.arena, &active)?;
    let checked = check.elapsed().as_nanos();
    let changed = proof.recheck_for_bool_terms(&script.arena, &[])?;
    let lrat = proof.recheck_lrat()?;
    let drat_bytes = proof.drat.len();
    let lrat_bytes = proof.lrat.as_ref().map_or(0, String::len);
    let drat = std::mem::take(&mut proof.drat);
    let gutted = proof.recheck();
    proof.drat = drat;
    let forged = proof.lrat.as_mut().map(|text| {
        text.clear();
    });
    let damaged = forged.map(|()| proof.recheck());
    println!(
        "{produced}\t{checked}\t{drat_bytes}\t{lrat_bytes}\t{verified}\t{changed}\t{lrat:?}\t{gutted:?}\t{damaged:?}"
    );
    Ok(())
}
