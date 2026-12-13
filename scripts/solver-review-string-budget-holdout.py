"""Verify a frozen source-probe budget comparison."""
from hashlib import sha256
import json
from pathlib import Path
import sys

ARMS = ("baseline", "diagnostic")
DEADLINE_NS = 24_000_000_000


def timely_decision(row):
    if row["exit"] == 0 and row["elapsed_ns"] <= DEADLINE_NS:
        if row["verdict"] in ("sat", "unsat"):
            return row["verdict"]
    return None


def main(registration_path, observation_path):
    registration = json.loads(registration_path.read_text())
    required_route = registration.get("required_trace")
    trace_prefixes = ("; route-trail ",)
    if registration.get("accept_partial_trace"):
        trace_prefixes += ("; partial route-trail ",)
    if required_route:
        inputs = [entry for entry in registration["all_screened"]
                  if entry["parser_class"] == "source-first"]
    else:
        inputs = registration["inputs"]
    expected_pairs = registration.get("expected_pairs", 24)
    rows = [json.loads(line) for line in observation_path.read_text().splitlines()]
    if len(inputs) != expected_pairs or len(rows) != 2 * len(inputs):
        raise SystemExit(f"expected {expected_pairs} frozen inputs and {2 * expected_pairs} observations")

    par2 = dict.fromkeys(ARMS, 0)
    binary_hashes = {arm: set() for arm in ARMS}
    losses = []
    changes = []
    disagreements = []
    status_conflicts = []
    missing_route_coverage = []
    for index, entry in enumerate(inputs):
        order = ARMS[::-1] if index % 2 else ARMS
        pair = rows[2 * index:2 * index + 2]
        digest = sha256(Path(entry["source"]).read_bytes()).hexdigest()
        if digest != entry["sha256"] or index != entry["index"]:
            raise SystemExit(f"frozen source identity differs at {index}")
        for arm, row in zip(order, pair, strict=True):
            if (row["arm"], row["index"], row["sha256"]) != (arm, index, digest):
                raise SystemExit(f"observation identity or order differs at {index}")
            if row["elapsed_ns"] <= 0:
                raise SystemExit(f"invalid wall time at {index}")
            binary_hashes[arm].add(row["binary_sha256"])
            result = timely_decision(row)
            par2[arm] += row["elapsed_ns"] if result else 2 * DEADLINE_NS
            if required_route:
                trail = next((json.loads(line.removeprefix(prefix))
                              for line in row["stdout"].splitlines()
                              for prefix in trace_prefixes if line.startswith(prefix)), None)
                if not trail or not any(attempt["route"] == required_route
                                        for attempt in trail["attempts"]):
                    missing_route_coverage.append((index, arm))
            expected = entry.get("source_status")
            if result and expected in ("sat", "unsat") and result != expected:
                status_conflicts.append((index, arm, expected, result))

        baseline, diagnostic = pair[::-1] if index % 2 else pair
        old, new = timely_decision(baseline), timely_decision(diagnostic)
        if old and not new:
            losses.append(index)
        if old and new and old != new:
            disagreements.append(index)
        if diagnostic["verdict"] != baseline["verdict"]:
            changes.append(index)

    if any(hashes != {registration["binary_sha256"][arm]}
           for arm, hashes in binary_hashes.items()):
        raise SystemExit("binary identity differs from the frozen registration")
    improved = par2["diagnostic"] < par2["baseline"]
    passed = improved and not (
        losses or changes or disagreements or status_conflicts or missing_route_coverage
    )
    summary = dict(
        passed=passed,
        pairs=len(inputs),
        mean_par2_seconds={arm: ns / len(inputs) / 1e9 for arm, ns in par2.items()},
        lost_in_budget_decisions=losses,
        changed_verdicts_requiring_source_check=changes,
        opposing_in_budget_decisions=disagreements,
        source_status_conflicts=status_conflicts,
    )
    if required_route:
        summary["required_route"] = required_route
        summary["missing_route_coverage"] = missing_route_coverage
    print(json.dumps(summary, indent=2))
    return int(not passed)


if __name__ == "__main__":
    raise SystemExit(main(Path(sys.argv[1]), Path(sys.argv[2])))
