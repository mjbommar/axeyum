//! End-to-end process-isolation regression for `QF_BV` certificate work.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use serde_json::Value;

fn temp_dir() -> PathBuf {
    let unique = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let path = std::env::temp_dir().join(format!(
        "axeyum-certificate-process-{}-{unique}",
        std::process::id()
    ));
    fs::create_dir_all(&path).unwrap();
    path
}

fn run_benchmark(corpus: &Path, out: &Path, process_timeout_ms: u64) -> Value {
    let output = Command::new(env!("CARGO_BIN_EXE_axeyum-bench"))
        .arg(corpus)
        .args([
            "--backend",
            "sat-bv",
            "--rewrite",
            "off",
            "--prove-unsat",
            "--certify-end-to-end-unsat",
            "--end-to-end-deadline-ms",
            "1000",
            "--end-to-end-process-timeout-ms",
            &process_timeout_ms.to_string(),
            "--jobs",
            "1",
            "--out",
        ])
        .arg(out)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "benchmark failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&fs::read(out).unwrap()).unwrap()
}

#[test]
fn complete_worker_self_rechecks_and_hard_timeout_stays_in_denominator() {
    let root = temp_dir();
    fs::write(
        root.join("contradiction.smt2"),
        "(set-logic QF_BV)\n\
         (set-info :status unsat)\n\
         (declare-fun x () (_ BitVec 4))\n\
         (assert (= x #x0))\n\
         (assert (= x #x1))\n\
         (check-sat)\n",
    )
    .unwrap();

    let completed = run_benchmark(&root, &root.join("completed.json"), 5000);
    assert_eq!(completed["version"], 40);
    assert_eq!(completed["summary"]["end_to_end_unsat"]["attempted"], 1);
    assert_eq!(completed["summary"]["end_to_end_unsat"]["certified"], 1);
    assert_eq!(completed["summary"]["end_to_end_unsat"]["hard_timeouts"], 0);
    assert_eq!(
        completed["instances"][0]["end_to_end_unsat"]["isolation"],
        "subprocess-hard-timeout"
    );
    assert_eq!(
        completed["instances"][0]["end_to_end_unsat"]["hard_timeout"],
        false
    );

    let timed_out = run_benchmark(&root, &root.join("timed-out.json"), 1);
    assert_eq!(timed_out["summary"]["end_to_end_unsat"]["attempted"], 1);
    assert_eq!(timed_out["summary"]["end_to_end_unsat"]["not_certified"], 1);
    assert_eq!(timed_out["summary"]["end_to_end_unsat"]["hard_timeouts"], 1);
    assert_eq!(
        timed_out["instances"][0]["end_to_end_unsat"]["hard_timeout"],
        true
    );
    assert!(
        timed_out["instances"][0]["end_to_end_unsat"]["detail"]
            .as_str()
            .unwrap()
            .contains("killed and reaped")
    );

    fs::remove_dir_all(root).unwrap();
}

#[test]
fn policy_identity_tracks_normalized_settings_in_separate_processes() {
    use std::collections::BTreeSet;
    let root = temp_dir();
    fs::write(
        root.join("choice.smt2"),
        "(set-logic QF_BV)(declare-const x (_ BitVec 8))(assert (bvugt x #x00))(check-sat)",
    )
    .unwrap();
    let out = root.join("result.json");
    let run = |pref, phase, cache, trail| {
        let output = Command::new(env!("CARGO_BIN_EXE_axeyum-bench"))
            .arg(&root)
            .args(["--backend", "sat-bv", "--jobs", "1", "--out"])
            .arg(&out)
            .env("AXEYUM_MODEL_PREFERENCE", pref)
            .env("AXEYUM_MODEL_PREFERENCE_PHASE", phase)
            .env("AXEYUM_CANONICAL_CACHE", cache)
            .env("AXEYUM_WARM_KEEP_TRAIL", trail)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let result: Value = serde_json::from_slice(&fs::read(&out).unwrap()).unwrap();
        assert_eq!(result["summary"]["decided"], 1);
        let config = &result["config"];
        let policy = &config["solver_defaults"];
        assert_eq!(
            policy["model_preference"],
            if pref == "prefer-zero" { "zero" } else { pref }
        );
        assert_eq!(
            policy["forced_phase"],
            if phase == "on" && pref != "any" {
                Value::Bool(false)
            } else {
                Value::Null
            }
        );
        assert_eq!(policy["canonical_constraint_cache"], cache == "on");
        assert_eq!(policy["warm_keep_trail"], trail == "on");
        config["config_hash"].as_str().unwrap().to_owned()
    };
    let zero = run("zero", "off", "off", "on");
    assert_eq!(zero, run("prefer-zero", "off", "off", "on"));
    let identities = BTreeSet::from([
        zero,
        run("any", "off", "off", "on"),
        run("least-unsigned", "off", "off", "on"),
        run("zero", "on", "off", "on"),
        run("zero", "off", "on", "on"),
        run("zero", "off", "off", "off"),
    ]);
    assert_eq!(identities.len(), 6);
    fs::remove_dir_all(root).unwrap();
}
