"""Exercise the four quantified labels missing from the regression archive."""
import json
from pathlib import Path
import runpy
import sys

pairs = runpy.run_path(str(Path(__file__).with_name("solver-review-pairs.py")))
root = Path("bench-results/solver-review-c/quantified")
expected = {
    "fast": ("checked-fast-path", "unsat-unchecked"),
    "fm": ("fourier-motzkin", "unsat-unchecked"),
    "fm-residual": ("fourier-motzkin", "sat-flat-passed"),
    "vacuous-negative": ("vacuous-universal-qf", "unsat-unchecked"),
    "vacuous": ("vacuous-universal-qf", "sat-flat-passed"),
    "valid": ("valid-universal-qf", "sat-flat-passed"),
    "trichotomy": ("valid-universal-qf", "sat-flat-passed"),
    "square": ("valid-universal-qf", "sat-flat-passed"),
}


def audit(record):
    path = Path(record["path"])
    route, category = expected[path.stem]
    if path != root / (path.stem + ".smt2") or record["sha256"] != pairs["digest"](path):
        raise ValueError("control source changed")
    if (record["category"] != category or record["exit"] != 0
            or pairs["audit"](str(path), record["sha256"], record["rows"], source_words=True) != category):
        raise ValueError("unexpected control result")
    for trial in record["rows"][1:3]:
        decisions = [step["route"] for step in trial["trace"]["attempts"] if step["outcome"] == "decided"]
        if not decisions or decisions[-1] != "q:" + route:
            raise ValueError("unexpected quantified route")


def main():
    revision = pairs["revision"]()
    binary = pairs["release_example"]()
    digest = pairs["digest"](binary)
    failed = False
    for name in sorted(expected):
        record = pairs["run"](str(root / (name + ".smt2")), binary=binary)
        print(json.dumps(dict(**record, revision=revision, binary_sha256=digest)), flush=True)
        try:
            audit(record)
        except (ValueError, KeyError, TypeError) as error:
            print(name, error, file=sys.stderr)
            failed = True
    return int(failed or pairs["revision"]() != revision or pairs["digest"](binary) != digest)


if __name__ == "__main__":
    sys.exit(main())
