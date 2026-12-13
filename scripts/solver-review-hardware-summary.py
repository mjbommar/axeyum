#!/usr/bin/env python3
"""Audit the frozen hardware routing trial records and summarize paired results."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import statistics


MEMBERSHIP = Path("bench-results/solver-review-c/joint/hardware-routing/membership.json")
EAGER, LAZY, PROOF = "sat-bv", "lazy-bv", "eager-proof"
BUDGET_MS = 3000
VERDICTS = {"sat", "unsat"}


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def process_failure(row, trial_directory):
    if row["watchdog"]:
        return "watchdog", None
    stderr = (trial_directory / "stderr.log").read_bytes()
    match = re.search(rb"(?m)^memory allocation of (\d+) bytes failed$", stderr)
    if match is not None:
        return "allocation-failure", f"allocator failed requesting {int(match[1])} bytes"
    if b"has overflowed its stack" in stderr:
        return "stack-overflow", None
    return "process-error", None


def observation(row, trial_directory):
    proof_status = None
    elapsed_ms = None
    expected = None
    unknown_kind = None
    if row["artifact"] is not None:
        require(Path(row["artifact"]).parent.name == trial_directory.name, "wrong trial artifact")
        raw = (trial_directory / "bench.json").read_bytes()
        require(hashlib.sha256(raw).hexdigest() == row["artifact_sha256"], "artifact digest mismatch")
        artifact = json.loads(raw)
        config = artifact["config"]
        proof = row["arm"] == PROOF
        expected_config = {
            "backend_kind": EAGER if proof else row["arm"],
            "logic": "QF_BV", "jobs": 1, "timeout_ms": BUDGET_MS,
            "node_budget": 200000, "cnf_variable_budget": 2000000, "cnf_clause_budget": 5000000,
            "prove_unsat": proof, "certify_end_to_end_unsat": proof,
            "end_to_end_deadline_ms": 10000 if proof else None,
            "end_to_end_process_timeout_ms": 15000 if proof else None,
        }
        require(all(config[k] == v for k, v in expected_config.items())
                and config["query_plan"]["mode"] == "full", "benchmark configuration mismatch")
        instance, = artifact["instances"]
        require(Path(instance["file"]).name == Path(row["path"]).name, "benchmark subject mismatch")
        outcome = instance["outcome"]
        elapsed_ms = instance.get("cold_total_ms")
        expected = instance.get("expected")
        proof_status = instance.get("end_to_end_unsat", {}).get("status")
        detail = instance.get("detail")
        unknown_kind = instance.get("unknown_kind")
    else:
        require(row["artifact_sha256"] is None, "missing artifact with recorded digest")
        outcome, detail = process_failure(row, trial_directory)
    decided = (row["exit_code"] == 0 and outcome in VERDICTS
               and elapsed_ms is not None and 0 <= elapsed_ms <= BUDGET_MS)
    record = dict(arm=row["arm"], outcome=outcome, detail=detail, expected=expected,
                on_budget=decided, late=outcome in VERDICTS and elapsed_ms is not None
                and elapsed_ms > BUDGET_MS, par2_ms=elapsed_ms if decided else 2 * BUDGET_MS,
                cold_ms=elapsed_ms, wall_ns=row["wall_ns"], peak_rss_kib=row["peak_rss_kib"],
                exit_code=row["exit_code"], proof_status=proof_status)
    if unknown_kind is not None:
        record["unknown_kind"] = unknown_kind
    return record


def summarize(directory, membership=MEMBERSHIP):
    frozen = membership.read_bytes()
    members = sorted(json.loads(frozen)["files"], key=lambda member: member["path"])
    rows = [json.loads(line) for line in (directory / "trials.jsonl").read_text().splitlines()]
    require(len(rows) == 5 * len(members), "incomplete or extra trials")
    require({r["membership_sha256"] for r in rows} == {hashlib.sha256(frozen).hexdigest()},
            "unexpected cohort digest")
    for key in ("revision", "binary_sha256", "host"):
        require(len({r[key] for r in rows}) == 1, f"mixed {key}")
    cases = []
    for index, member in enumerate(members):
        block = rows[5 * index:5 * (index + 1)]
        first, second = (EAGER, LAZY) if index % 2 == 0 else (LAZY, EAGER)
        require([r["arm"] for r in block] == [first, second, second, first, PROOF]
                and [r["trial"] for r in block] == list(range(5))
                and all(all(r[k] == v for k, v in member.items()) for r in block),
                f"bad trial block for {member['path']}")
        controls = [observation(r, directory / f"{index:02d}-{trial}")
                    for trial, r in enumerate(block)]
        timings, proof = controls[:4], controls[4]
        verdicts = {r["outcome"] for r in controls if r["outcome"] in VERDICTS}
        independent_unsat = proof["proof_status"] == "certified" and proof["exit_code"] == 0
        if independent_unsat:
            verdicts.add("unsat")
        expected = member.get("expected")
        alarm = ((expected is not None and bool(verdicts - {expected})) or len(verdicts) > 1
                 or any(r["outcome"] == "model-replay-error" for r in controls)
                 or proof["proof_status"] in {"satisfiable-contradiction", "recheck-failed"})
        decisions = {
            arm: all(r["on_budget"] and (r["outcome"] == "sat" or independent_unsat)
                     for r in timings if r["arm"] == arm)
            for arm in (EAGER, LAZY)
        }
        par2 = {arm: statistics.mean(r["par2_ms"] for r in timings if r["arm"] == arm)
                for arm in (EAGER, LAZY)}
        cases.append(dict(**member, trials=controls, alarm=alarm, verified=decisions, par2_ms=par2))
    groups = {}
    for family in sorted({case["family"] for case in cases}):
        group = [case for case in cases if case["family"] == family]
        groups[family] = {
            "inputs": len(group),
            "alarms": sum(case["alarm"] for case in group),
            "verified_losses": sum(case["verified"][EAGER] and not case["verified"][LAZY]
                                   for case in group),
            "arms": {
                arm: dict(mean_par2_ms=statistics.mean(case["par2_ms"][arm] for case in group),
                          outcomes=Counter(r["outcome"] for case in group for r in case["trials"]
                                           if r["arm"] == arm),
                          late=sum(r["late"] for case in group for r in case["trials"]
                                   if r["arm"] == arm))
                for arm in (EAGER, LAZY)
            },
        }
    alarms = sum(case["alarm"] for case in cases)
    passes_comparison = not alarms and all(
        not group["verified_losses"]
        and group["arms"][LAZY]["mean_par2_ms"] < group["arms"][EAGER]["mean_par2_ms"]
        for group in groups.values()
    )
    return dict(revision=rows[0]["revision"], binary_sha256=rows[0]["binary_sha256"],
                host=rows[0]["host"], alarms=alarms, passes_comparison=passes_comparison,
                human_preferences=0, training_approved=False, groups=groups, cases=cases)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--membership", type=Path, default=MEMBERSHIP)
    args = parser.parse_args()
    result = summarize(args.directory, args.membership)
    print(json.dumps(result, indent=2))
    raise SystemExit(int(bool(result["alarms"])))
