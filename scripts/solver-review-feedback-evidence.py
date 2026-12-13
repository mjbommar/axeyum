#!/usr/bin/env python3
"""Join validated solve and proof diagnostics at source and revision granularity."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import runpy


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
    counts = Counter()
    records = []
    alarms = 0
    for block in solve:
        path = block["path"]
        category = block["category"]
        proof_kind = None
        if category == "unsat-unchecked":
            report = evidence[path]["report"]
            proof_kind = report["kind"]
            if (report["retained"], report["fresh"], report["changed"]) == (
                "Ok(Verified)", "Ok(Verified)", "Ok(Failed)"
            ):
                category = "unsat-source-replayed"
        flags = {trial["verdict"] for trial in block["rows"]}
        alarm = {"sat", "unsat"} <= flags or category in {
            "sat-flat-rejected", "sat-flat-error", "sat-source-word-rejected",
        }
        alarms += alarm
        counts[category] += 1
        records.append(dict(path=path, sha256=block["sha256"], classification=category,
                            certificate_kind=proof_kind, alarm=alarm))
    return dict(
        revision=revision, solve_binary_sha256=solve[0]["binary_sha256"],
        evidence_binary_sha256=next(iter(evidence.values()))["binary_sha256"],
        inputs={name: sha256(path.read_bytes()).hexdigest() for name, path in
                (("solve", solve_archive), ("evidence_population", evidence_population),
                 ("evidence_reports", reports))},
        counts=dict(counts), alarms=alarms, source_granularity="whole-script",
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
