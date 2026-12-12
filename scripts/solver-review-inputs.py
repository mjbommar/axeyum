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


def attempt(binary, path, timeout, reader_only=False):
    args = ["prlimit", "--as=3221225472", "--stack=134217728", "--core=0", "--", binary]
    if reader_only:
        args.append("--reader-only")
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("population", choices=["all", "tracked", "pinned"])
    parser.add_argument("--jobs", type=int, default=5)
    parser.add_argument("--timeout", type=int, default=12)
    args = parser.parse_args()
    if args.jobs < 1 or args.timeout < 1:
        parser.error("jobs and timeout must be positive")
    files = sources(args.population)
    binary = Path("target/release/examples/input_inventory")
    with binary.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()

    def scan(path):
        row = attempt(binary, path, args.timeout)
        if row["parse"] in {"timeout", "process_error"}:
            # Preserve the first failure even when lexical inspection succeeds.
            retry = attempt(binary, path, args.timeout, reader_only=True)
            row["reader_retry"] = retry
            for key in ("sha256", "bytes", "commands", "logics"):
                if key in retry:
                    row[key] = retry[key]
        row.update(populations=files[path], binary_sha256=digest, revision=revision,
                   jobs=args.jobs, timeout_s=args.timeout)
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
