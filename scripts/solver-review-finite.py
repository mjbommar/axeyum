"""Run lane A's pinned BV comparison. Run from the review worktree root."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import resource
import statistics
import subprocess

ROOT = Path("bench-results/solver-review-20261212")
MODES = "direct dense range inprocess eager lazy auto trace".split()
ORDER = [mode for seq in (MODES, MODES[::-1], MODES[::-1], MODES)
         for mode in [*seq, "cold", "warm"]]


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def population():
    cases = {}
    with gzip.open(ROOT / "regression.jsonl.gz") as lines:
        for line in lines:
            record = json.loads(line)
            path = record["path"]
            if "/qf_bv/" in path:
                key = digest(path)
                require(path not in cases and {r["sha256"] for r in record["rows"]} == {key},
                        f"duplicate or changed input {path}")
                cases[path] = key
    require(len(cases) == 50, "unexpected regression population")
    return cases


def summarize(raw, cases):
    rows = {}
    timings = {name: [] for name in ORDER}
    current = None
    for line in raw.splitlines():
        fields = line.split("\t")
        kind = fields[0]
        if kind == "CASE":
            _, current, arena, dag, tree = fields
            require(current in cases and current not in rows, line)
            rows[current] = dict(sha256=cases[current], arena=int(arena), dag=int(dag),
                                 tree=int(tree), modes=[], reuse=[], maps=0)
            continue
        row = rows[current]
        if kind == "DERIVED":
            source = json.loads(fields[2])
            require(fields[1] == "bvite" and "bvite" not in source and "bvite" in Path(current).read_text(), line)
            row.update(source_error="unsupported bvite", derived_sha256=hashlib.sha256(source.encode()).hexdigest())
        elif kind == "RAW":
            require("verdict" not in row and fields[1] in ("true", "false"), line)
            row["verdict"] = "sat" if fields[1] == "true" else "unsat"
            keys = "vars clauses visits decisions propagations conflicts restarts reductions build_ns search_ns lift_ns check_ns"
            row.update(zip(keys.split(), map(int, fields[2:]), strict=True))
        elif kind == "REUSE":
            row["reuse"].append(fields[1:3])
        elif kind == "MAP":
            require(len(fields) == 7, line)
            row["maps"] += 1
        elif kind == "RUN":
            _, mode, verdict, elapsed, replay, growth, detail = fields
            require(verdict == row["verdict"], line)
            if mode == "trace":
                trace = json.loads(detail)
                require(trace["partial"] is False and trace["attempts"], line)
            row["modes"].append(mode)
            timings[mode].append(int(elapsed))
        else:
            raise ValueError(line)
    require(rows.keys() == cases.keys(), "incomplete case population")
    require(sum("derived_sha256" in r for r in rows.values()) == 10, "revisit parser coverage")
    for path, row in rows.items():
        require(row.pop("modes") == ORDER, path)
        require(row.pop("reuse") == [[k, p] for k in ("false", "true") for p in "01"], path)
        require(row["maps"] == int(path.startswith("corpus/regression/qf_bv/")), path)
    return dict(inputs=rows, elapsed_ns={
        mode: dict(n=len(values), median=statistics.median(values),
                   p95=sorted(values)[189], maximum=max(values))
        for mode, values in timings.items()})


def main():
    cases = population()
    build = ["scripts/cargo-serialized.sh", "test", "--release", "-p", "axeyum-solver",
             "--features", "full", "--test", "finite_review", "--no-run", "--message-format=json"]
    env = dict(os.environ, CARGO_TARGET_DIR=str(Path("target").resolve()))
    messages = subprocess.check_output(build, env=env, text=True)
    binary, = [r["executable"] for r in map(json.loads, messages.splitlines())
               if r.get("executable") and r["target"]["name"] == "finite_review"]
    args = ["--ignored", "--exact", "regression_matrix", "--test-threads=1", "--nocapture"]
    with subprocess.Popen([binary, *args], stdout=subprocess.PIPE, text=True) as proc:
        output = proc.stdout.read()
        _, status, usage = os.wait4(proc.pid, 0)
        proc.returncode = os.waitstatus_to_exitcode(status)
    require(proc.returncode == 0 and "test result: ok. 1 passed" in output, output[-2000:])
    raw = output[output.index("CASE\t"):].split("\nok\n", 1)[0] + "\n"
    report = summarize(raw, cases)
    report.update(revision=subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
                  binary_sha256=digest(binary), lock_sha256=digest("Cargo.lock"),
                  harness_sha256=digest("crates/axeyum-solver/tests/finite_review.rs"),
                  build=build, args=args, max_rss_kib=usage.ru_maxrss,
                  compiler=subprocess.check_output(["rustc", "-Vv"], text=True))
    out = ROOT / "a"
    out.mkdir(exist_ok=True)
    data = gzip.compress(raw.encode(), mtime=0)
    report["raw_sha256"] = hashlib.sha256(data).hexdigest()
    (out / "bv.tsv.gz").write_bytes(data)
    (out / "bv.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
