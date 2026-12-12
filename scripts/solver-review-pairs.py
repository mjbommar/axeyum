"""Run a fixed ABBA diagnostic on all tracked regression scripts.

Build the release route_pairs example first. Raw JSONL goes to stdout even
for a failed diagnostic. Exit nonzero if any worker failed or any block is
invalid. No output of this script is an UNSAT certificate or human feedback.
"""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

BINARY = Path("target/release/examples/route_pairs")
JOBS = 4
BUDGET = 3000


def digest(path):
    return sha256(Path(path).read_bytes()).hexdigest()


def audit(path, source, rows):
    """Return an evidence category only after checking the individual trials."""
    if len(rows) != 4:
        raise ValueError("incomplete block")
    outcomes = set()
    for i, row in enumerate(rows):
        enabled = i in (1, 2)
        if (row["index"] != i or row["block"] != 0 or row["timeout_ms"] != BUDGET
                or row["path"] != path or row["sha256"] != source
                or row["attribution"] is not enabled):
            raise ValueError("trial identity mismatch")
        tag, replay = row["verdict"], row["flat_model_replay"]
        if tag not in {"sat", "unsat", "unknown", "error"}:
            raise ValueError("invalid verdict")
        if replay not in {"passed", "rejected", "error", "unavailable"}:
            raise ValueError("invalid replay status")
        if tag != "sat" and replay != "unavailable":
            raise ValueError("unexpected model replay")
        for key in ("solve_ns", "replay_ns"):
            if key == "replay_ns" and replay == "unavailable":
                if row[key] is not None:
                    raise ValueError("spurious replay timing")
            elif type(row[key]) is not int or row[key] < 0:
                raise ValueError("invalid timing")
        trace = row["trace"]
        expected = tag if enabled and tag in ("sat", "unsat") else None
        if row["decider_verdict"] != expected:
            raise ValueError("decider mismatch")
        if enabled:
            if trace["schema_version"] != 3 or trace["partial"] is not False or not trace["attempts"]:
                raise ValueError("missing or partial trace")
            last = None
            for step in trace["attempts"]:
                if (not step["route"] or type(step["elapsed_ns"]) is not int or step["elapsed_ns"] < 0
                        or step["outcome"] not in ("probe", "declined", "decided")):
                    raise ValueError("invalid attempt")
                if step["outcome"] == "decided":
                    last = step["verdict"]
                    if last not in ("sat", "unsat"):
                        raise ValueError("invalid decision")
            if last != expected:
                raise ValueError("wire decision mismatch")
        elif trace is not None:
            raise ValueError("trace while disabled")
        outcomes.add((tag, replay))
    if len(outcomes) != 1:
        raise ValueError("verdict or replay changed within block")
    tag, replay = outcomes.pop()
    if tag == "sat":
        return f"sat-flat-{replay}"
    return "unsat-unchecked" if tag == "unsat" else tag


def run(path):
    source = digest(path)
    record = dict(path=path, sha256=source, category="invalid", rows=[], exit=None)
    try:
        proc = subprocess.run([BINARY, path, str(BUDGET)], timeout=60, capture_output=True, text=True)
        record["exit"] = proc.returncode
        record["rows"] = [json.loads(line) for line in proc.stdout.splitlines()]
        category = audit(path, source, record["rows"])
        expected = int(category not in {"sat-flat-passed", "unsat-unchecked", "unknown"})
        if proc.returncode != expected:
            raise ValueError("unexpected worker exit")
        record["category"] = category
    except (subprocess.TimeoutExpired, KeyError, TypeError, ValueError) as exc:
        record["failure"] = str(exc)
    return record


def main():
    paths = subprocess.check_output(["git", "ls-files", "-z", "corpus/regression/*.smt2"]).decode().split("\0")[:-1]
    if len(paths) != 221 or len(set(paths)) != len(paths):
        sys.exit("regression population changed")
    provenance = dict(revision=subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
                      binary_sha256=digest(BINARY), jobs=JOBS, worker_timeout_s=60)
    counts = Counter()
    with ThreadPoolExecutor(JOBS) as pool:
        for record in pool.map(run, paths):
            counts[record["category"]] += 1
            print(json.dumps({**provenance, **record}, sort_keys=True), flush=True)
    if digest(BINARY) != provenance["binary_sha256"]:
        sys.exit("executable changed")
    print(dict(counts), file=sys.stderr)
    return int(bool(set(counts) - {"sat-flat-passed", "unsat-unchecked", "unknown"}))


if __name__ == "__main__":
    sys.exit(main())
