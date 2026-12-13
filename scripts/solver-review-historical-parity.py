"""Verify a historical SMT-LIB comparison against its frozen corpus.

Usage: python3 scripts/solver-review-historical-parity.py LOGIC RUN_DIRECTORY
"""
from collections import Counter
import hashlib
import json
import sys
from pathlib import Path
from statistics import median

logic, run_directory = sys.argv[1:]
directory = Path(run_directory)
list_name = "list" if logic == "QF_BV" else f"{logic}.list"
outcome_name = "outcomes.jsonl" if logic == "QF_BV" else f"{logic}.outcomes.jsonl"
list_bytes = (directory / list_name).read_bytes()
sources = list_bytes.decode().splitlines()
manifest = next(entry for entry in json.loads((directory / "corpus-provenance.json").read_text())
                if entry["logic"] == logic)
if hashlib.sha256(list_bytes).hexdigest() != manifest["list_sha256"]:
    raise SystemExit("pinned list digest mismatch")
rows = [json.loads(line) for line in (directory / outcome_name).read_text().splitlines()]
arms = ("september", "december")
if len(sources) != 200 or len(set(sources)) != 200 or len(rows) != 400 or len(manifest["inputs"]) != 200:
    raise SystemExit("expected 200 unique sources and 400 observations")
revisions = {
    "september": "c1d6db6fe",
    "december": "78818f436",
}
counts = Counter()
par2_seconds = Counter()
wall_overruns = Counter()
late_decisions = Counter()
peak_rss = {arm: [] for arm in arms}
cpu_seconds = Counter()
changes = []
annotation_conflicts = []
build_hashes = {arm: set() for arm in arms}
ratios = []
for i, source in enumerate(sources):
    pair = rows[2 * i:2 * i + 2]
    expected_order = arms[::-1] if i % 2 else arms
    if tuple(row["arm"] for row in pair) != expected_order:
        raise SystemExit(f"unexpected arm order at {i}")
    with Path(source).open("rb") as handle:
        digest = hashlib.file_digest(handle, "sha256").hexdigest()
    preflight = manifest["inputs"][i]
    if (source, digest) != (preflight["source"], preflight["sha256"]):
        raise SystemExit(f"input changed since preflight at {i}")
    tags = set(preflight["status_tags"]) & {"sat", "unsat"}
    for row in pair:
        arm = row["arm"]
        if (row["index"], row["source"], row["sha256"]) != (i, source, digest):
            raise SystemExit(f"source identity mismatch at {i}")
        if not row["revision"].startswith(revisions[arm]):
            raise SystemExit(f"revision mismatch at {i}")
        counts[(arm, row["exit"], row["verdict"])] += 1
        build_hashes[arm].add(row["binary_sha256"])
        if "peak_rss_kib" in row:
            peak_rss[arm].append(row["peak_rss_kib"])
            cpu_seconds[arm] += row["user_cpu_seconds"] + row["system_cpu_seconds"]
        seconds = row["elapsed_ns"] / 1_000_000_000
        decision = row["exit"] == 0 and row["verdict"] in {"sat", "unsat"}
        if seconds > 24:
            wall_overruns[arm] += 1
            if decision:
                late_decisions[arm] += 1
        par2_seconds[arm] += seconds if decision and seconds <= 24 else 48
        if (row["exit"] == 0 and row["verdict"] in {"sat", "unsat"}
                and len(tags) == 1 and row["verdict"] not in tags):
            annotation_conflicts.append((i, arm, next(iter(tags)), row["verdict"]))
    before, after = pair[::(-1 if i % 2 else 1)]
    comparable = {"sat", "unsat"}
    previous, current = (row["verdict"] if row["exit"] == 0 else None
                         for row in (before, after))
    if previous != current:
        changes.append((i, previous, current, source))
    if previous == current and previous in comparable:
        ratios.append(after["elapsed_ns"] / before["elapsed_ns"])
if any(len(hashes) != 1 for hashes in build_hashes.values()):
    raise SystemExit("mixed build identities")
print(f"{logic} outcome counts")
for key, count in sorted(counts.items(), key=lambda item: repr(item[0])):
    print(key, count)
for arm in arms:
    print(f"{arm} strict 24-second PAR-2 (wall seconds): {par2_seconds[arm] / len(sources):.4f}")
    print(f"{arm} caller-wall overruns: {wall_overruns[arm]} "
          f"({late_decisions[arm]} late decisions)")
    if peak_rss[arm]:
        if len(peak_rss[arm]) != len(sources):
            raise SystemExit(f"incomplete resource accounting for {arm}")
        print(f"{arm} peak RSS median/max (KiB): {median(peak_rss[arm]):.1f}/{max(peak_rss[arm])}")
        print(f"{arm} total CPU seconds: {cpu_seconds[arm]:.2f}")
print(f"concordant clean decisions: {len(ratios)}")
if ratios:
    print(f"median wall ratio on concordant decisions: {median(ratios):.4f}")
print(f"changed verdict slots: {len(changes)}")
for change in changes:
    print(*change)
print(f"conflicts with source status tags: {len(annotation_conflicts)}")
for conflict in annotation_conflicts:
    print(*conflict)
if annotation_conflicts:
    raise SystemExit("source status conflict requires triage")
if any(before in {"sat", "unsat"} and after in {"sat", "unsat"}
       for _, before, after, _ in changes):
    raise SystemExit("SAT/UNSAT disagreement")
