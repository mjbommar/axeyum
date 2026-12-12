"""Run input_inventory on tracked SMT-LIB scripts and/or pinned parity paths.

Run from the workspace root after building the release example. JSONL goes
to stdout. A parser refusal is an observation. Missing records, unreadable
files, worker crashes and deadlines make the scan exit nonzero.
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time


def sources(which):
    memberships = defaultdict(list)
    if which in ("all", "tracked"):
        paths = subprocess.check_output(["git", "ls-files", "-z", "corpus/*.smt2"])
        for raw in paths.split(b"\0"):
            if raw:
                path = raw.decode()
                memberships[path].append("corpus/" + Path(path).parts[1])
        if not memberships:
            sys.exit("Empty tracked corpus")
    if which in ("all", "pinned"):
        lists = sorted(Path("bench-results/parity-lists").glob("*.txt"))
        if not lists:
            sys.exit("Missing pinned lists")
        for manifest in lists:
            paths = manifest.read_text().splitlines()
            if not paths or "" in paths or len(paths) != len(set(paths)):
                sys.exit(f"Empty or duplicate entry in {manifest}")
            for path in paths:
                memberships[path].append(manifest.stem)
    return memberships


def attempt(binary, path, timeout, reader_only=False, coverage=False):
    args = ["prlimit", "--as=3221225472", "--stack=134217728", "--core=0", "--", binary]
    if reader_only:
        args.append("--reader-only")
    elif coverage:
        args.append("--coverage")
    start = time.monotonic_ns()
    try:
        child = subprocess.run(args, input=path + "\n", text=True, capture_output=True,
                               timeout=timeout, check=False)
    except subprocess.TimeoutExpired:
        row = {"parse": "timeout"}
    else:
        if child.returncode and not child.stdout:
            row = {"parse": "process_error", "exit": child.returncode,
                   "stderr": child.stderr[-300:]}
        else:
            row = json.loads(child.stdout)
            if row["path"] != path or (child.returncode and row["parse"] != "unreadable"):
                raise ValueError(f"Unexpected worker result for {path}")
    row.update(path=path, wall_ns=time.monotonic_ns() - start)
    return row


def summarize(files, stream):
    """Validate the population join before counting any path as observed."""
    rows = {}
    runs = set()
    groups = defaultdict(Counter)
    coverage_modes = set()
    by_hash = defaultdict(list)
    logic_commands = defaultdict(Counter)
    statuses = ("typed", "word_only", "unsupported", "term_error", "syntax",
                "resource_limit", "reader_error", "deadline", "timeout", "process_error")
    for line in stream:
        row = json.loads(line)
        path = row["path"]
        if path in rows or files.get(path) != row["populations"]:
            raise ValueError(f"Duplicate path or membership mismatch for {path}")
        runs.add(tuple(row[k] for k in ("revision", "binary_sha256", "jobs", "timeout_s")))
        status = row["parse"]
        coverage_modes.add(row.get("coverage", False))
        if ("typed_coverage" in row) != (row.get("coverage", False) and status == "typed"):
            raise ValueError(f"Missing or unexpected typed coverage for {path}")
        if status not in statuses:
            raise ValueError(f"Unhandled outcome {status} for {path}")
        if status in ("typed", "word_only"):
            checks = sum(row["commands"].get(c, 0) for c in ("check-sat", "check-sat-assuming"))
            if checks != row["parser_checks"]:
                raise ValueError(f"Check count mismatch for {path}")
        if status in ("timeout", "process_error"):
            retry = row["reader_retry"]
            if retry["path"] != path or retry.get("sha256") != row.get("sha256"):
                raise ValueError(f"Reader retry mismatch for {path}")
        if "commands" in row:
            # Keep absent and repeated declarations separate from real names.
            logic = json.dumps(row["logics"], ensure_ascii=False)
            logic_commands[logic].update(row["commands"])
        digest = row["sha256"]
        if len(digest) != 64 or len(bytes.fromhex(digest)) != 32:
            raise ValueError(f"Invalid digest for {path}")
        by_hash[digest].append(path)
        rows[path] = row
        for name in files[path]:
            groups[name][status] += 1
    if len(coverage_modes) != 1 or len(runs) != 1 or rows.keys() != files.keys():
        raise ValueError(f"Expected one run with {len(files)} paths, got {len(runs)} runs and {len(rows)} paths")
    return {
        "revision_binary_jobs_timeout": next(iter(runs)),
        "coverage": next(iter(coverage_modes)),
        "paths": len(rows),
        "unique_sha256": len(by_hash),
        "duplicates": {h: sorted(paths) for h, paths in by_hash.items() if len(paths) > 1},
        "commands_by_declarations": logic_commands,
        "counts": Counter(r["parse"] for r in rows.values()),
        "populations": groups,
        "worker_failures": sorted(p for p, r in rows.items()
                                  if r["parse"] in ("timeout", "process_error")),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("population", choices=["all", "tracked", "pinned"])
    parser.add_argument("--coverage", action="store_true")
    parser.add_argument("--jobs", type=int, default=5)
    parser.add_argument("--timeout", type=int, default=12)
    parser.add_argument("--summarize", type=argparse.FileType("r"),
                        help="validate and aggregate an existing scan instead of running workers")
    args = parser.parse_args()
    if args.jobs < 1 or args.timeout < 1:
        parser.error("jobs and timeout must be positive")
    files = sources(args.population)
    if args.summarize:
        summary = summarize(files, args.summarize)
        print(json.dumps(summary, sort_keys=True, indent=2))
        return int(bool(summary["worker_failures"]))
    binary = Path("target/release/examples/input_inventory")
    with binary.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()

    def scan(path):
        row = attempt(binary, path, args.timeout, coverage=args.coverage)
        if row["parse"] in {"timeout", "process_error"}:
            # Preserve the first failure even when lexical inspection succeeds.
            retry = attempt(binary, path, args.timeout, reader_only=True)
            row["reader_retry"] = retry
            for key in ("sha256", "bytes", "commands", "logics"):
                if key in retry:
                    row[key] = retry[key]
        row.update(populations=files[path], binary_sha256=digest, revision=revision,
                   jobs=args.jobs, timeout_s=args.timeout, coverage=args.coverage)
        return row

    counts = Counter()
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for row in pool.map(scan, sorted(files)):
            print(json.dumps(row, sort_keys=True), flush=True)
            counts[row["parse"]] += 1
    print(dict(counts), file=sys.stderr)
    return int(sum(counts.values()) != len(files)
               or any(counts[k] for k in ("unreadable", "timeout", "process_error")))


if __name__ == "__main__":
    sys.exit(main())
