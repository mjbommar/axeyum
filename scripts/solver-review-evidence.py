"""Probe the tenth regression sweep. An absent proof is a gap, never a pass."""
from hashlib import sha256
import json
from pathlib import Path
import runpy
import subprocess
import sys
import time

ARCHIVE = Path("bench-results/solver-review-20261212/literals.jsonl.gz")
FIELDS = {
    "report": "kind fragment produce_ns retained_ns retained fresh changed trust",
    "proof": "availability produce_ns bytes plain arithmetic damaged",
}


def probe(binary, mode, source):
    start = time.monotonic_ns()
    try:
        run = subprocess.run([binary, mode], input=source, capture_output=True, timeout=10)
    except subprocess.TimeoutExpired:
        return {"status": "timeout"}
    elapsed = time.monotonic_ns() - start
    if run.returncode:
        return dict(status="error", code=run.returncode, message=run.stderr.decode()[:512],
                    elapsed_ns=elapsed)
    values = run.stdout.decode().strip().split("\t")
    if mode == "proof" and values == ["absent"]:
        return dict(status="absent", elapsed_ns=elapsed)
    data = dict(zip(FIELDS[mode].split(), values, strict=True))
    for key in ("produce_ns", "retained_ns", "bytes"):
        if key in data:
            data[key] = int(data[key])
    return dict(status="returned", elapsed_ns=elapsed, **data)


def acceptable(report, proof):
    if report["status"] != "returned" or proof["status"] not in ("returned", "absent"):
        return False
    if proof["status"] == "returned" and (
        proof["damaged"] != "false" or "true" not in (proof["plain"], proof["arithmetic"])
    ):
        return False
    if report["kind"] in ("unknown", "unsat-uncertified"):
        return (report["retained"] == report["fresh"]
                and report["fresh"].startswith("Ok(NothingToCheck("))
    return (report["kind"].startswith("unsat-")
            and report["retained"] == report["fresh"] == "Ok(Verified)"
            and report["changed"] == "Ok(Failed)")


def main(binary):
    load = runpy.run_path(str(Path(__file__).with_name("solver-review-route-coverage.py")))["validated_blocks"]
    blocks = [b for b in load(ARCHIVE) if b["category"] == "unsat-unchecked"]
    if len(blocks) != 88 or len({b["sha256"] for b in blocks}) != 88:
        raise ValueError("unexpected UNSAT population")
    digest = sha256(binary.read_bytes()).hexdigest()
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    failures = 0
    for block in blocks:
        path = block["path"]
        source = Path(path).read_bytes()
        if sha256(source).hexdigest() != block["sha256"]:
            raise ValueError(path)
        results = {mode: probe(binary, mode, source) for mode in FIELDS}
        ok = acceptable(**results)
        failures += not ok
        print(json.dumps(dict(path=path, sha256=block["sha256"], revision=revision,
                              binary_sha256=digest, controls_ok=ok, **results)), flush=True)
    return int(failures != 0)


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1])))
