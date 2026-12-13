#!/usr/bin/env python3
"""Audit the per-check evidence for the three pinned multi-check fixtures."""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
from pathlib import Path
import runpy
import subprocess


BASE = Path("bench-results/solver-review-20261212/b/per-check-replay")
BENCHMARK = Path(
    "bench-results/solver-review-c/joint/small-array-source-replay/benchmark-unknown-wire.json.gz"
)
SUFFIXES = ("arrays__issue9043_3", "arrays__issue9043_4", "bv__issue10057")
FIXTURES = {
    f"corpus/regression/cvc5/qf_abv/cvc5__cli__regress0__{suffix}.smt2"
    for suffix in SUFFIXES
}


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def digest(data):
    return sha256(data).hexdigest()


def projections(source):
    prefix = []
    for line in source.splitlines(keepends=True):
        if line.strip() == b"(check-sat)":
            context = b"".join(line for line in prefix
                               if not line.lstrip().startswith(b"(set-info :status "))
            yield digest(b"".join(prefix) + line), digest(context + line)
        else:
            prefix.append(line)


def summarize(observations, benchmark):
    require(observations["probe_sha256"] == digest((BASE / "probe.rs").read_bytes()),
            "probe digest mismatch")
    require(observations["features"] == ["full"]
            and observations["solver_timeout_ms"] == 3000
            and observations["worker_timeout_s"] == 25, "per-check replay limits changed")
    for key in ("executable_sha256", "solver_library_sha256"):
        value = observations[key]
        require(len(value) == 64 and all(c in "0123456789abcdef" for c in value),
                f"invalid {key}")
    session_rev = observations["revision"]
    bench_rev = benchmark["config"]["experiment"]["source"]["revision"]
    for revision in (session_rev, bench_rev):
        require(len(revision) == 40 and all(c in "0123456789abcdef" for c in revision),
                "invalid revision")
        subprocess.run(["git", "merge-base", "--is-ancestor", revision, "HEAD"], check=True)
    selected_benchmarks = [row for row in benchmark["instances"] if row["file"] in FIXTURES]
    indexed = {row["file"]: row for row in selected_benchmarks}
    require(len(selected_benchmarks) == len(FIXTURES) and indexed.keys() == FIXTURES,
            "benchmark fixture coverage")
    for row in indexed.values():
        require((row["outcome"], row["detail"]) ==
                ("unsupported", "multiple checks require a session benchmark"),
                "single-result refusal changed")
    observed = observations["rows"]
    require(len(observed) == 6 and {row["path"] for row in observed} == FIXTURES,
            "session fixture coverage")
    rows = []
    for path in sorted(FIXTURES):
        selected = sorted((r for r in observed if r["path"] == path), key=lambda r: r["check_index"])
        source = Path(path).read_bytes()
        for revision in (session_rev, bench_rev):
            frozen = subprocess.check_output(["git", "show", f"{revision}:{path}"])
            require(frozen == source, f"source changed at {revision}: {path}")
        require([r["check_index"] for r in selected] == [0, 1], f"wrong check indices: {path}")
        for row, (query, context) in zip(selected, projections(source), strict=True):
            require((row["source_sha256"], row["query_sha256"]) == (digest(source), query),
                    f"query digest mismatch: {path} check {row['check_index']}")
            verdict = "unsat" if path.endswith("bv__issue10057.smt2") else "sat"
            proof = row["evidence"]
            require(row["session_verdict"] == verdict and proof["kind"].startswith(verdict),
                    f"verdict mismatch: {path}")
            on_true = "Ok(Verified)" if verdict == "sat" else "Ok(Failed)"
            require(proof["retained"] == proof["fresh"] == "Ok(Verified)"
                    and proof["on_true"] == on_true and proof["on_false"] == "Ok(Failed)",
                    f"failed replay or changed-query control: {path} check {row['check_index']}")
            rows.append(dict(**row, context_sha256=context,
                             single_result_outcome=indexed[path]["outcome"]))
    return dict(session_revision=session_rev, benchmark_revision=bench_rev,
                purpose="cross-revision diagnostics", script_count=len(FIXTURES),
                check_count=len(rows), distinct_contexts=len({r["context_sha256"] for r in rows}),
                session_outcomes=dict(Counter(r["session_verdict"] for r in rows)),
                route_credit=False, human_preferences=0, training_approved=False, records=rows)


if __name__ == "__main__":
    helpers = Path(__file__).with_name("solver-review-pairs.py")
    parse = runpy.run_path(str(helpers))["unique_fields"]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--observations", type=Path, default=BASE / "observations.json")
    observations = parser.parse_args().observations.read_bytes()
    bench = BENCHMARK.read_bytes()
    result = summarize(json.loads(observations, object_pairs_hook=parse),
                       json.loads(gzip.decompress(bench), object_pairs_hook=parse))
    print(json.dumps(dict(session_archive_sha256=digest(observations),
                          benchmark_archive_sha256=digest(bench), **result), indent=2))
