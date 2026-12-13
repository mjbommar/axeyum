"""Probe a recorded regression sweep. An absent proof is a gap, never a pass."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import runpy
import subprocess
import sys
import time

ARCHIVE = Path("bench-results/solver-review-20261212/literals.jsonl.gz")
PAIRS = runpy.run_path(str(Path(__file__).with_name("solver-review-pairs.py")))
WATCHDOG = 90
ADDRESS_LIMIT = 8 * 1024**3
LEGACY_REPORT_FIELDS = "kind fragment produce_ns scan_ns retained_ns retained fresh changed trust"
REPORT_TELEMETRY_FIELDS = "fresh_ns changed_ns producer unknown_kind unknown_detail"
FIELDS = {
    "clausal": "produce_ns check_ns drat_bytes lrat_bytes verified changed lrat gutted damaged",
    "report": LEGACY_REPORT_FIELDS + " " + REPORT_TELEMETRY_FIELDS,
    "proof": "availability produce_ns bytes plain arithmetic damaged",
}


def probe(binary, mode, source, *, skip_fragment_scan=False):
    worker_mode = "report-unscanned" if mode == "report" and skip_fragment_scan else mode
    start = time.monotonic_ns()
    try:
        run = subprocess.run(["prlimit", f"--as={ADDRESS_LIMIT}", "--", binary, worker_mode], input=source, capture_output=True,
                             env=PAIRS["worker_environment"](), timeout=WATCHDOG)
    except subprocess.TimeoutExpired:
        return dict(status="timeout", elapsed_ns=time.monotonic_ns() - start)
    elapsed = time.monotonic_ns() - start
    if run.returncode:
        return dict(status="error", code=run.returncode, message=run.stderr.decode()[:512],
                    elapsed_ns=elapsed)
    values = run.stdout.decode().removesuffix("\n").split("\t")
    if mode == "proof" and values == ["absent"]:
        return dict(status="absent", elapsed_ns=elapsed)
    data = dict(zip(FIELDS[mode].split(), values, strict=True))
    if worker_mode == "report-unscanned" and (data["fragment"] not in ("source", "unscanned")
                                               or data["scan_ns"] != "0"):
        raise ValueError("unexpected fragment scan in unscanned report")
    for key in ("produce_ns", "scan_ns", "retained_ns", "fresh_ns", "changed_ns",
                "bytes", "check_ns", "drat_bytes", "lrat_bytes"):
        if key in data:
            data[key] = int(data[key])
            if data[key] < 0:
                raise ValueError(f"negative evidence measurement: {key}")
    if mode == "report":
        if data["kind"] != "unknown" and data["unknown_kind"] == data["unknown_detail"] == "":
            data["unknown_kind"] = data["unknown_detail"] = None
        validate_report_telemetry(data)
    return dict(status="returned", elapsed_ns=elapsed, **data)


def validate_report_telemetry(report):
    if not isinstance(report["producer"], str) or not report["producer"].strip():
        raise ValueError("missing evidence producer")
    if report["kind"] == "unknown":
        kind = report["unknown_kind"]
        if (not isinstance(kind, str) or kind not in PAIRS["WIRE_KINDS"]
                or not isinstance(report["unknown_detail"], str)):
            raise ValueError("invalid unknown reason")
    elif report["unknown_kind"] is not None or report["unknown_detail"] is not None:
        raise ValueError("unknown reason on a decided report")


def acceptable(report, proof):
    if report["status"] != "returned" or proof["status"] not in ("returned", "absent"):
        return False
    if proof["status"] == "returned" and (
        proof["availability"] != "present" or proof["damaged"] != "false" or "true" not in (proof["plain"], proof["arithmetic"])
    ):
        return False
    if report["changed"] == "Ok(Verified)":
        return False
    if report["kind"] in ("unknown", "unsat-uncertified"):
        reason = "Undecided" if report["kind"] == "unknown" else "UncertifiedUnsat"
        if report["changed"] != f"Ok(NothingToCheck({reason}))":
            return False
        if report.get("fragment") == "source":
            reason = "UnfaithfulSubject"
        return report["retained"] == report["fresh"] == f"Ok(NothingToCheck({reason}))"
    return (report["kind"].startswith("unsat-")
            and report["retained"] == report["fresh"] == "Ok(Verified)"
            and report["changed"] == "Ok(Failed)")


def clausal_ok(clausal):
    return (clausal["status"] == "returned" and clausal["verified"] == "true"
            and clausal["changed"] == "false" and clausal["lrat"] == "Some(true)"
            and clausal["drat_bytes"] > 0 and clausal["lrat_bytes"] > 0
            and clausal["gutted"] == "Ok(false)" and clausal["damaged"] == "Some(Ok(false))")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--clausal", action="store_true")
    modes.add_argument("--skip-fragment-scan", action="store_true")
    parser.add_argument("--archive", type=Path)
    parser.add_argument("--expected-unsat", type=int)
    args = parser.parse_args()
    if (args.archive is None) != (args.expected_unsat is None):
        parser.error("--archive and --expected-unsat must be supplied together")
    if args.expected_unsat is not None and args.expected_unsat <= 0:
        parser.error("--expected-unsat must be positive")
    archive = args.archive or ARCHIVE
    expected_unsat = args.expected_unsat or 88
    clausal = args.clausal
    example = "review_clausal" if clausal else "review_evidence"
    modes = ("clausal",) if clausal else ("report", "proof")
    revision = PAIRS["revision"]()
    if subprocess.check_output(["git", "status", "--porcelain", "--", __file__]):
        sys.exit("uncommitted evidence diagnostic")
    load = runpy.run_path(str(Path(__file__).with_name("solver-review-route-coverage.py")))["validated_blocks"]
    archive_digest = sha256(archive.read_bytes()).hexdigest()
    blocks = [b for b in load(archive) if b["category"] == "unsat-unchecked"]
    if len(blocks) != expected_unsat or len({b["sha256"] for b in blocks}) != expected_unsat:
        raise ValueError("unexpected UNSAT population")
    if clausal:
        blocks = [b for b in blocks if Path(b["path"]).parent.name == "qf_bv"]
        if not blocks or (args.archive is None and len(blocks) != 33):
            raise ValueError("unexpected QF_BV population")
    output = subprocess.check_output([
        "cargo", "build", "--locked", "--release", "-p", "axeyum-solver",
        "--features", "full", "--example", example,
        "--message-format=json-render-diagnostics",
    ], text=True)
    binary, = (Path(item["executable"]) for item in map(json.loads, output.splitlines())
               if item.get("executable") and item["target"]["name"] == example
               and item["target"]["kind"] == ["example"])
    if PAIRS["revision"]() != revision:
        sys.exit("build inputs changed")
    if sha256(archive.read_bytes()).hexdigest() != archive_digest:
        sys.exit("archive changed")
    digest = sha256(binary.read_bytes()).hexdigest()
    failures = 0
    for block in blocks:
        path = block["path"]
        source = Path(path).read_bytes()
        if sha256(source).hexdigest() != block["sha256"]:
            raise ValueError(path)
        results = {mode: probe(binary, mode, source, skip_fragment_scan=args.skip_fragment_scan)
                   for mode in modes}
        ok = clausal_ok(**results) if clausal else acceptable(**results)
        failures += not ok
        print(json.dumps(dict(path=path, sha256=block["sha256"], revision=revision,
                              binary_sha256=digest, archive_sha256=archive_digest,
                              worker_timeout_s=WATCHDOG, address_limit=ADDRESS_LIMIT, controls_ok=ok, **results)), flush=True)
    if (PAIRS["revision"]() != revision or sha256(binary.read_bytes()).hexdigest() != digest
            or sha256(archive.read_bytes()).hexdigest() != archive_digest
            or subprocess.check_output(["git", "status", "--porcelain", "--", __file__])):
        sys.exit("build, archive or diagnostic changed during evidence probe")
    return int(failures != 0)


if __name__ == "__main__":
    sys.exit(main())
