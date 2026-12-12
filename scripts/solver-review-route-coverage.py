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
import runpy
import subprocess
import sys


def main(archive, dest):
    pairs = runpy.run_path(str(Path(__file__).with_name("solver-review-pairs.py")))
    paths = subprocess.check_output(["git", "ls-files", "-z", "corpus/regression/*.smt2"]).decode().split("\0")[:-1]
    inventory = subprocess.check_output([sys.executable, "scripts/solver-review-inventory.py"], text=True)
    labels = {line.split("`")[1] for line in inventory.splitlines() if line.startswith("route\t")}
    if len(paths) != 221 or not labels:
        sys.exit("missing coverage population")
    counts, files = defaultdict(Counter), defaultdict(set)
    edges, via = Counter(), defaultdict(set)
    provenance = set()
    with gzip.open(archive, "rt") as src:
        for path, line in zip(paths, src, strict=True):
            r = json.loads(line)
            provenance.add((r["revision"], r["binary_sha256"], r["jobs"], r["worker_timeout_s"]))
            if (r["path"] != path or r["sha256"] != pairs["digest"](path)
                    or pairs["audit"](path, r["sha256"], r["rows"]) != r["category"]
                    or r["exit"] != int(r["category"] not in {"sat-flat-passed", "unsat-unchecked", "unknown"})):
                sys.exit(f"invalid archived block for {path}")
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
                end = "<" + r["category"] + ">"
                edges[prev, end] += 1
                via[prev, end].add(path)
    if len(provenance) != 1:
        sys.exit("mixed runs")
    with (dest / "routes.tsv").open("w") as output:
        write = csv.writer(output, delimiter="\t", lineterminator="\n").writerow
        keys = ("probe", "declined", "decided", "sat", "unsat", "passed", "ns")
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
