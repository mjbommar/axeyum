"""Compare admission scans against the current tracked and pinned manifests.

Report all changes, fail on metadata drift, new failures or unfinished workers.
Treat a later admission after a timeout as an observation, never a verdict.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import runpy
import sys

inventory = runpy.run_path(str(Path(__file__).with_name("solver-review-inputs.py")))


def compare(files, streams):
    runs = []
    rows = []
    modes = set()
    for stream in streams:
        data = list(stream)
        summary = inventory["summarize"](files, data)
        modes.add(summary["coverage"])
        runs.append(summary["revision_binary_jobs_timeout"])
        rows.append({r["path"]: r for r in map(json.loads, data)})
    if len(modes) != 1:
        raise ValueError("Different coverage modes")
    if len({tuple(run[2:]) for run in runs}) != 1:
        raise ValueError("Worker counts or timeouts differ")
    transitions = Counter()
    changes = []
    unresolved = []
    for path in sorted(files):
        samples = [scan[path] for scan in rows]
        for key in ("sha256", "bytes", "commands", "logics"):
            if any(r.get(key) != samples[0].get(key) for r in samples[1:]):
                raise ValueError(f"Source {key} mismatch for {path}")
        admitted = [r for r in samples if r["parse"] in ("typed", "word_only")]
        for key in ("parser_checks", "parser_logic", "declared_status"):
            if any(r[key] != admitted[0][key] for r in admitted[1:]):
                raise ValueError(f"Parser {key} mismatch for {path}")
        outcomes = [r["parse"] for r in samples]
        transitions[" -> ".join(outcomes)] += 1
        # Preserve even unchanged worker failures in the compact output.
        if len(set(outcomes)) > 1 or outcomes[-1] in ("timeout", "process_error"):
            changes.append(dict(path=path, sha256=samples[0]["sha256"], outcomes=outcomes,
                                wall_ns=[r["wall_ns"] for r in samples]))
        if (outcomes[-1] in ("timeout", "process_error")
                or len(set(outcomes) - {"timeout"}) > 1 or "process_error" in outcomes
                or any(a != "timeout" and b == "timeout" for a, b in zip(outcomes, outcomes[1:]))):
            unresolved.append(path)
    return dict(runs=runs, paths=len(files), transitions=transitions,
                changes=changes, unresolved=unresolved)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scans", type=argparse.FileType("r"), nargs="+")
    args = parser.parse_args()
    if len(args.scans) < 2:
        parser.error("supply baseline and at least one later scan")
    report = compare(inventory["sources"]("all"), args.scans)
    print(json.dumps(report, sort_keys=True, indent=2))
    return int(bool(report["unresolved"]))


if __name__ == "__main__":
    sys.exit(main())
