#!/usr/bin/env python3
"""Join validated solve and proof diagnostics at source and revision granularity."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
import subprocess


def registered_trust_ids(revision):
    registry = subprocess.check_output(
        ["git", "show", f"{revision}:crates/axeyum-solver/src/trust.rs"], text=True
    )
    _, start, tail = registry.partition("pub const ALL_TRUST_IDS: &[TrustId] = &[")
    body, end, _ = tail.partition("];")
    if not start or not end:
        raise ValueError("missing trust registry at evidence revision")
    lines = body.strip().splitlines()
    names = []
    for line in lines:
        match = re.fullmatch(r"TrustId::([A-Za-z][A-Za-z0-9_]*),", line.strip())
        if match is None:
            raise ValueError("unrecognized trust registry layout")
        names.append(match[1])
    if not names or len(names) != len(set(names)):
        raise ValueError("empty or repeated trust registry")
    return set(names)


def trust_steps(value, registered):
    # The archived reviewer emits the Rust Debug list. Reject unknown layouts
    # so a parse failure cannot silently turn a trust-bearing report into [].
    steps = re.findall(r"TrustStep \{ id: (\w+), certified: (true|false) \}", value)
    rendered = ", ".join(f"TrustStep {{ id: {name}, certified: {flag} }}" for name, flag in steps)
    if value != f"[{rendered}]":
        raise ValueError("unrecognized trust-step encoding")
    unknown = {name for name, _ in steps} - registered
    if unknown:
        raise ValueError(f"unregistered trust IDs: {', '.join(sorted(unknown))}")
    return [dict(id=name, certified=flag == "true") for name, flag in steps]


def summarize(solve_archive, evidence_population, reports):
    scripts = Path(__file__).parent
    load = runpy.run_path(str(scripts / "solver-review-route-coverage.py"))["validated_blocks"]
    read = runpy.run_path(str(scripts / "solver-review-evidence-summary.py"))["read"]
    solve = load(solve_archive)
    population = load(evidence_population)

    def unsat_subjects(blocks):
        return {b["path"]: b["sha256"] for b in blocks if b["category"] == "unsat-unchecked"}

    expected = unsat_subjects(population)
    if unsat_subjects(solve) != expected or len(set(expected.values())) != len(expected):
        raise ValueError("solve and certificate populations disagree")
    evidence = read(reports, expected, False, evidence_population)
    revision = solve[0]["revision"]
    if {row["revision"] for row in evidence.values()} != {revision}:
        raise ValueError("solve and certificate revisions disagree")
    registered = registered_trust_ids(revision)
    counts = Counter()
    alethe_counts = Counter()
    records = []
    alarms = 0
    replay_with_uncertified_trust = 0
    for block in solve:
        path = block["path"]
        category = block["category"]
        proof_kind = None
        alethe = None
        trust = None
        if category == "unsat-unchecked":
            row = evidence[path]
            report = row["report"]
            alethe = row["proof"]["status"]
            alethe_counts[alethe] += 1
            proof_kind = report["kind"]
            trust = trust_steps(report["trust"], registered)
            if (report["retained"], report["fresh"], report["changed"]) == (
                "Ok(Verified)", "Ok(Verified)", "Ok(Failed)"
            ):
                category = "unsat-source-replayed"
                replay_with_uncertified_trust += any(not step["certified"] for step in trust)
        flags = {trial["verdict"] for trial in block["rows"]}
        alarm = {"sat", "unsat"} <= flags or category in {
            "sat-flat-rejected", "sat-flat-error", "sat-source-word-rejected",
        }
        alarms += alarm
        counts[category] += 1
        records.append(dict(path=path, sha256=block["sha256"], classification=category,
                            certificate_kind=proof_kind, alethe_export_status=alethe,
                            trust_steps=trust, alarm=alarm))
    return dict(
        revision=revision, solve_binary_sha256=solve[0]["binary_sha256"],
        evidence_binary_sha256=next(iter(evidence.values()))["binary_sha256"],
        inputs={name: sha256(path.read_bytes()).hexdigest() for name, path in
                (("solve", solve_archive), ("evidence_population", evidence_population),
                 ("evidence_reports", reports))},
        counts=dict(counts), alethe_export_counts=dict(alethe_counts), alarms=alarms,
        source_granularity="whole-script",
        unsat_replays_with_uncertified_trust=replay_with_uncertified_trust,
        route_credit=False, human_preferences=0, training_approved=False, records=records,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for argument in ("solve_archive", "evidence_population", "reports"):
        parser.add_argument(argument, type=Path)
    args = parser.parse_args()
    result = summarize(args.solve_archive, args.evidence_population, args.reports)
    print(json.dumps(result, sort_keys=True, indent=2))
    raise SystemExit(int(bool(result["alarms"])))
