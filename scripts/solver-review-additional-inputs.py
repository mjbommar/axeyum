"""Census tracked SMT-LIB outside corpus/ without changing the 8,618-path baseline."""
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
from pathlib import Path
import runpy
import subprocess
import sys

base = Path(__file__).parent
inputs = runpy.run_path(str(base / "solver-review-inputs.py"))
pairs = runpy.run_path(str(base / "solver-review-pairs.py"))


def main():
    paths = subprocess.check_output(["git", "ls-files", "-z", "*.smt2"]).decode().split("\0")[:-1]
    tracked = inputs["sources"]("tracked")
    extra = {path: [Path(path).parts[0]] for path in paths if path not in tracked}
    if len(paths) != len(tracked) + len(extra) or not extra:
        raise ValueError("inconsistent tracked paths")
    if len(sys.argv) == 2:
        with gzip.open(sys.argv[1], "rt") as src:
            rows = list(src)
        result = inputs["summarize"](extra, rows)
        corpus = {pairs["digest"](path) for path in tracked}
        overlap = set()
        for line in rows:
            row = json.loads(line, object_pairs_hook=pairs["unique_fields"])
            if row["sha256"] != pairs["digest"](row["path"]):
                raise ValueError("changed source")
            if row["sha256"] in corpus:
                overlap.add(row["sha256"])
        result.update(extra_hashes_in_corpus=len(overlap), corpus_unique=len(corpus))
        print(json.dumps(result, indent=2, sort_keys=True))
        return int(bool(result["worker_failures"]))
    revision = pairs["revision"]()
    artifacts = subprocess.check_output(["cargo", "build", "--locked", "--release", "-p", "axeyum-bench",
                                         "--example", "input_inventory", "--message-format=json-render-diagnostics"], text=True)
    binary, = [item["executable"] for item in map(json.loads, artifacts.splitlines())
               if item.get("executable") and item["target"]["name"] == "input_inventory"]
    digest = pairs["digest"](binary)

    def scan(path):
        row = inputs["attempt"](binary, path, 12, coverage=True)
        if row["parse"] in ("timeout", "process_error"):
            retry = inputs["attempt"](binary, path, 12, reader_only=True)
            row.update(reader_retry=retry, sha256=retry["sha256"])
        return dict(row, populations=extra[path], binary_sha256=digest,
                    revision=revision, jobs=2, timeout_s=12, coverage=True)

    failed = False
    with ThreadPoolExecutor(2) as pool:
        for row in pool.map(scan, sorted(extra)):
            print(json.dumps(row, sort_keys=True), flush=True)
            failed |= row["parse"] in ("timeout", "unreadable", "process_error")
    return int(failed or pairs["revision"]() != revision or pairs["digest"](binary) != digest)


if __name__ == "__main__":
    sys.exit(main())
