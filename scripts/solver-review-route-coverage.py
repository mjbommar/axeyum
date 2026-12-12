"""Validate archived ABBA blocks against tracked sources, then emit dynamic route coverage.

Run at the listed revision or a descendant with an identical corpus and
route vocabulary. The first argument is the raw .jsonl.gz file and the
second is the output directory for the two TSVs.
"""
from collections import Counter, defaultdict
import csv
import gzip
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys


def validated_blocks(archive):
    """Load one complete run. Never emit partial coverage for a bad archive."""
    pairs = runpy.run_path(str(Path(__file__).with_name("solver-review-pairs.py")))
    paths = subprocess.check_output(["git", "ls-files", "-z", "corpus/regression/*.smt2"]).decode().split("\0")[:-1]
    if len(paths) != 221:
        sys.exit("missing coverage population")
    blocks = []
    provenance = set()
    with gzip.open(archive, "rt") as src:
        for path, line in zip(paths, src, strict=True):
            r = json.loads(line, object_pairs_hook=pairs["unique_fields"])
            run = {key: r[key] for key in ("revision", "binary_sha256", "jobs", "worker_timeout_s")}
            extra = {"platform", "rustc", "lock_sha256"}
            if extra.intersection(r):
                if not all(pairs["nonempty"](r.get(key)) for key in extra):
                    sys.exit(f"incomplete toolchain for {path}")
                run.update({key: r[key] for key in extra})
            if "source_words" in r:
                if r["source_words"] is not True:
                    sys.exit(f"invalid source replay format for {path}")
                run["source_words"] = True
            if "worker_policy" in r:
                if r["worker_policy"] != pairs["WORKER_POLICY"]:
                    sys.exit(f"unexpected worker policy for {path}")
                run["worker_policy"] = r["worker_policy"]
            if set(r) != set(run) | {"path", "sha256", "category", "exit", "rows"}:
                sys.exit(f"unexpected archived fields for {path}")
            provenance.add(json.dumps(run, sort_keys=True))
            if (not re.fullmatch("[0-9a-f]{40}", r["revision"])
                    or not re.fullmatch("[0-9a-f]{64}", r["binary_sha256"])
                    or type(r["jobs"]) is not int or type(r["worker_timeout_s"]) is not int
                    or r["jobs"] != pairs["JOBS"] or r["worker_timeout_s"] != 60
                    or type(r["exit"]) is not int):
                sys.exit(f"invalid provenance for {path}")
            if (r["path"] != path or r["sha256"] != pairs["digest"](path)
                    or pairs["audit"](path, r["sha256"], r["rows"], source_words="source_words" in r) != r["category"]
                    or r["exit"] != int(r["category"] not in pairs["WORKER_OK"])):
                sys.exit(f"invalid archived block for {path}")
            blocks.append(r)
    if len(provenance) != 1:
        sys.exit("mixed runs")
    commit = blocks[0]["revision"]
    subprocess.run(["git", "merge-base", "--is-ancestor", commit, "HEAD"], check=True)
    subprocess.run(["git", "diff", "--quiet", commit, "--", "corpus/regression"], check=True)
    # These three historical sweeps predate the toolchain fields.
    legacy = {
        "fe71e9f5d9f5d65b07ab253c3e624ddfda5e5b57",
        "36c60bbab946a0713a67a581f3c4698f7032c606",
        "fbf5689fecb07e64d81133b9b2288be11f430089",
    }
    if ("lock_sha256" in blocks[0]) != (commit not in legacy):
        sys.exit("toolchain metadata inconsistent with producer")
    if "lock_sha256" in blocks[0]:
        from hashlib import sha256
        lock = subprocess.check_output(["git", "show", commit + ":Cargo.lock"])
        if sha256(lock).hexdigest() != blocks[0]["lock_sha256"]:
            sys.exit("lockfile provenance mismatch")
    producer = subprocess.check_output(["git", "show", commit + ":scripts/solver-review-pairs.py"])
    if ("worker_policy" in blocks[0]) != (b"worker_policy=WORKER_POLICY" in producer):
        sys.exit("worker policy inconsistent with producer")
    if ("source_words" in blocks[0]) != (b"dict(source_words=True," in producer):
        sys.exit("source replay format inconsistent with producer")
    return blocks


def main(archive, dest):
    inventory = subprocess.check_output([sys.executable, "scripts/solver-review-inventory.py"], text=True)
    labels = {line.split("`")[1] for line in inventory.splitlines() if line.startswith("route\t")}
    if not labels:
        sys.exit("missing coverage population")
    counts, files = defaultdict(Counter), defaultdict(set)
    edges, via = Counter(), defaultdict(set)
    for r in validated_blocks(archive):
        path = r["path"]
        for trial in r["rows"][1:3]:
            prev = "<start>"
            decider = None
            for step in trial["trace"]["attempts"]:
                name = step["route"]
                edges[prev, name] += 1
                via[prev, name].add(path)
                prev = name
                files[name].add(path)
                c = counts[name]
                c[step["outcome"]] += 1
                c["ns"] += step["elapsed_ns"]
                if step["outcome"] == "decided":
                    decider = name
            if decider is not None:
                counts[decider][trial["verdict"]] += 1
                if trial["flat_model_replay"] == "passed":
                    counts[decider]["passed"] += 1
                if trial.get("source_word_replay") == "passed":
                    counts[decider]["source_word_passed"] += 1
            end = "<" + r["category"] + ">"
            edges[prev, end] += 1
            via[prev, end].add(path)
    with (dest / "routes.tsv").open("w") as output:
        write = csv.writer(output, delimiter="\t", lineterminator="\n").writerow
        keys = ("probe", "declined", "decided", "sat", "unsat", "passed", "source_word_passed", "ns")
        write(("route", "registered", "files", *keys))
        for name in sorted(labels | counts.keys()):
            write((name, int(name in labels), len(files[name]), *(counts[name][k] for k in keys)))
    with (dest / "transitions.tsv").open("w") as output:
        write = csv.writer(output, delimiter="\t", lineterminator="\n").writerow
        write(("from", "to", "files", "occurrences"))
        for edge in sorted(edges):
            write((*edge, len(via[edge]), edges[edge]))


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))
