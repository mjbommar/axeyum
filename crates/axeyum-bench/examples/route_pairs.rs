//! Paired front-door attribution diagnostic. Run on a single-check script.
//! Emits JSONL in off/on/on/off order. Never treats agreement as proof.
use std::fmt::Write;
use std::process::ExitCode;
use std::time::{Duration, Instant};

use axeyum_solver::{
    CheckResult, Model, RouteAttributionGuard, RouteOutcome, SmtLibSolved, SolverConfig, Verdict,
    check_model, last_route_attribution, solve_smtlib_with_model,
};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

fn arguments() -> Result<(String, Vec<u64>, bool), Box<dyn std::error::Error>> {
    let mut args = std::env::args().skip(1).peekable();
    let source_packed = args.next_if(|arg| arg == "--source-packed").is_some();
    let path = args
        .next()
        .ok_or("usage: route_pairs [--source-packed] FILE TIMEOUT_MS ...")?;
    let budgets = args
        .map(|s| s.parse::<u64>())
        .collect::<Result<Vec<_>, _>>()?;
    if budgets.is_empty() || budgets.contains(&0) {
        return Err("supply at least one positive timeout in milliseconds".into());
    }
    Ok((path, budgets, source_packed))
}

fn source_digest(text: &str) -> Result<String, std::fmt::Error> {
    let mut digest = String::with_capacity(64);
    for byte in Sha256::digest(text.as_bytes()) {
        write!(digest, "{byte:02x}")?;
    }
    Ok(digest)
}

struct PackedReplay {
    flat: &'static str,
    flat_ns: u128,
    source: Option<&'static str>,
    source_ns: Option<u128>,
    reason: Value,
}

fn check_packed_replay(solved: &SmtLibSolved, model: &Model, enabled: bool) -> PackedReplay {
    let (source, source_ns) = if enabled {
        let start = Instant::now();
        let status = match solved.replay_source_packed() {
            Some(true) => "passed",
            Some(false) => "rejected",
            None => "unavailable",
        };
        (Some(status), Some(start.elapsed().as_nanos()))
    } else {
        (None, None)
    };
    let start = Instant::now();
    let checked = check_model(&solved.script.arena, &solved.assertions, model);
    let flat_ns = start.elapsed().as_nanos();
    let (flat, reason) = match checked {
        Ok(true) => ("passed", Value::Null),
        Ok(false) => ("rejected", Value::Null),
        Err(error) => ("error", json!(error.to_string())),
    };
    PackedReplay {
        flat,
        flat_ns,
        source,
        source_ns,
        reason,
    }
}

fn main() -> Result<ExitCode, Box<dyn std::error::Error>> {
    let (path, budgets, source_packed) = arguments()?;
    let text = std::fs::read_to_string(&path)?;
    let digest = source_digest(&text)?;
    let mut failed = false;
    for (block, ms) in budgets.into_iter().enumerate() {
        let config = SolverConfig::default().with_timeout(Duration::from_millis(ms));
        let mut baseline = None;
        for (index, enabled) in [false, true, true, false].into_iter().enumerate() {
            let start = Instant::now();
            let guard = enabled.then(RouteAttributionGuard::enable);
            let result = solve_smtlib_with_model(&text, &config);
            drop(guard);
            let elapsed = start.elapsed();
            let mut decider = None;
            let trace = if enabled {
                let trail = last_route_attribution();
                failed |= trail.is_empty() || trail.is_partial();
                decider = trail
                    .decided_by()
                    .map(|(_, attempt, _)| match attempt.outcome {
                        RouteOutcome::Decided(Verdict::Sat) => "sat",
                        RouteOutcome::Decided(Verdict::Unsat) => "unsat",
                        _ => unreachable!("decided_by only yields decisions"),
                    });
                serde_json::from_str(&trail.to_json_with_timing())?
            } else {
                Value::Null
            };
            let mut reason = Value::Null;
            let mut replay = "unavailable";
            let mut replay_ns = None;
            let mut word_replay = None;
            let mut word_replay_ns = None;
            let mut packed_replay = None;
            let mut packed_replay_ns = None;
            let tag = match result {
                Ok(solved) => match solved.outcome.result {
                    CheckResult::Sat(_) => {
                        if let Some(model) = solved.model.as_ref() {
                            let checked = check_packed_replay(&solved, model, source_packed);
                            replay = checked.flat;
                            replay_ns = Some(checked.flat_ns);
                            packed_replay = checked.source;
                            packed_replay_ns = checked.source_ns;
                            reason = checked.reason;
                            failed |= packed_replay == Some("rejected");
                        } else {
                            let start = Instant::now();
                            let checked = solved
                                .replay_source_words()
                                .or_else(|| solved.replay_source_length());
                            word_replay_ns = Some(start.elapsed().as_nanos());
                            word_replay = Some(match checked {
                                Some(true) => "passed",
                                Some(false) => "rejected",
                                None => "unavailable",
                            });
                        }
                        failed |= replay != "passed" && word_replay != Some("passed");
                        "sat"
                    }
                    CheckResult::Unsat => "unsat",
                    CheckResult::Unknown(r) => {
                        reason = json!({"kind":format!("{:?}", r.kind),"detail":r.detail});
                        "unknown"
                    }
                },
                Err(error) => {
                    failed = true;
                    reason = json!(error.to_string());
                    "error"
                }
            };
            if enabled {
                failed |= decider != matches!(tag, "sat" | "unsat").then_some(tag);
            }
            let observation = (tag, replay, word_replay, packed_replay);
            failed |= *baseline.get_or_insert(observation) != observation;
            let mut row = json!({
                "path":path, "sha256":digest, "timeout_ms":ms, "block":block, "index":index,
                "attribution":enabled, "decider_verdict":decider, "solve_ns":elapsed.as_nanos(), "verdict":tag,
                "reason":reason, "flat_model_replay":replay, "replay_ns":replay_ns,
                "source_word_replay":word_replay, "source_word_replay_ns":word_replay_ns,
                "trace":trace
            });
            if source_packed {
                row["source_packed_replay"] = json!(packed_replay);
                row["source_packed_replay_ns"] = json!(packed_replay_ns);
            }
            println!("{row}");
        }
    }
    Ok(if failed {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    })
}
