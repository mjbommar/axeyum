"""Measure one Linux peak RSS per ABBA process and compare complete validated sweeps."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
from math import ceil
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

base = Path(__file__).parent
pairs = runpy.run_path(str(base / "solver-review-pairs.py"))
load = runpy.run_path(str(base / "solver-review-route-coverage.py"))["validated_blocks"]


def measure(archive):
    # Measure a separate repetition. Never attach RSS to the archived timings.
    runs = load(archive)
    revision = pairs["revision"]()
    binary = pairs["release_example"]()
    digest = pairs["digest"](binary)
    if (sys.platform != "linux" or revision != runs[0]["revision"]
            or digest != runs[0]["binary_sha256"]):
        raise ValueError("measure the same Linux revision and executable")

    def worker(row):
        with tempfile.TemporaryDirectory() as root:
            stats = Path(root) / "rss"
            proc = subprocess.run(["/usr/bin/time", "-q", "-f", "%M", "-o", stats, "timeout", "-k", "2", "60",
                                   binary, row["path"], str(pairs["BUDGET"])],
                                  capture_output=True, text=True, env=pairs["worker_environment"]())
            trials = [json.loads(line, object_pairs_hook=pairs["unique_fields"]) for line in proc.stdout.splitlines()]
            category = pairs["audit"](row["path"], row["sha256"], trials, source_words=True)
            if proc.returncode != row["exit"] or category != row["category"]:
                raise ValueError(f"changed memory run: {row['path']}")
            return dict(path=row["path"], sha256=row["sha256"], revision=revision, binary_sha256=digest,
                        peak_kib=int(stats.read_text()), rows=trials)

    with ThreadPoolExecutor(pairs["JOBS"]) as pool:
        for result in pool.map(worker, runs):
            print(json.dumps(result, sort_keys=True), flush=True)
    if pairs["revision"]() != revision or pairs["digest"](binary) != digest:
        raise ValueError("changed revision or binary")


def score(row):
    # Decisions include unchecked UNSAT. All other results incur twice the limit.
    return row["solve_ns"] if row["verdict"] in ("sat", "unsat") else 2_000_000 * row["timeout_ms"]


def summarize(previous, current, memory):
    groups = defaultdict(list)
    for a, b, m in zip(previous, current, memory, strict=True):
        if (any(a[k] != b[k] for k in ("path", "sha256"))
                or any(m[k] != b[k] for k in ("path", "sha256", "revision", "binary_sha256"))
                or type(m["peak_kib"]) is not int or m["peak_kib"] <= 0
                or pairs["audit"](b["path"], b["sha256"], m["rows"], source_words=True) != b["category"]):
            raise ValueError("unmatched subjects or results")
        for key in (Path(b["path"]).parent.name, "total"):
            groups[key].append((a, b, m))
    print("family paths gain loss conflict old_par2_ms new_par2_ms off_p50_ms off_p95_ms on_p50_ms on_p95_ms mean_pair_delta_ms repeat_peak_kib".replace(" ", "\t"))
    conflicts = 0
    for name in sorted(groups, key=lambda k: (k == "total", k)):
        data = groups[name]
        gain = loss = conflict = 0
        before, off, on, after = [], [], [], []
        for a, b, _ in data:
            x, y = a["rows"][0]["verdict"], b["rows"][0]["verdict"]
            gain += x not in ("sat", "unsat") and y in ("sat", "unsat")
            loss += y not in ("sat", "unsat") and x in ("sat", "unsat")
            conflict += {x, y} == {"sat", "unsat"}
            for i in (0, 3):
                before.append(score(a["rows"][i]))
                after.append(score(b["rows"][i]))
                off.append(b["rows"][i]["solve_ns"])
            on.extend(row["solve_ns"] for row in b["rows"][1:3])
        conflicts += conflict
        n = len(off)
        stats = [sum(before) / n, sum(after) / n]
        stats.extend(sorted(seq)[ceil(n * q) - 1] for seq in (off, on) for q in (.5, .95))
        stats.append((sum(on) - sum(off)) / n)
        print(name, len(data), gain, loss, conflict, *(f"{v/1e6:.6f}" for v in stats),
              max(m["peak_kib"] for _, _, m in data), sep="\t")
    if conflicts:
        raise ValueError("conflicting decisions")


if __name__ == "__main__":
    if len(sys.argv) == 2:
        measure(Path(sys.argv[1]))
    else:
        old, new, rss = map(Path, sys.argv[1:])
        with gzip.open(rss, "rt") as stream:
            summarize(load(old), load(new), (json.loads(line, object_pairs_hook=pairs["unique_fields"]) for line in stream))
