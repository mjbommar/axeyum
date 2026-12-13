"""Check coverage before summarizing C's source, export and direct replay results."""
import argparse
from collections import Counter, defaultdict
import gzip
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy

driver = runpy.run_path(str(Path(__file__).with_name("solver-review-evidence.py")))
archive = driver["ARCHIVE"]


def read(path, expected, clausal, source_archive=archive):
    rows = {}
    builds = set()
    report_formats = set()
    digest = sha256(source_archive.read_bytes()).hexdigest()
    content = gzip.decompress(path.read_bytes()).decode() if path.suffix == ".gz" else path.read_text()
    for line in content.splitlines():
        row = json.loads(line, object_pairs_hook=driver["PAIRS"]["unique_fields"])
        if (not re.fullmatch("[0-9a-f]{40}", row["revision"])
                or not re.fullmatch("[0-9a-f]{64}", row["binary_sha256"])
                or (row["worker_timeout_s"], row.get("address_limit")) not in (
                    [(60, None), (90, 8 * 1024**3)] if clausal else [(90, 8 * 1024**3)])):
            raise ValueError("invalid build or limits")
        subject = row["path"]
        if (subject in rows or subject not in expected or row["sha256"] != expected[subject]
                or row["archive_sha256"] != digest):
            raise ValueError(f"duplicate or foreign subject: {subject}")
        builds.add((row["revision"], row["binary_sha256"], row["worker_timeout_s"], row.get("address_limit")))
        for mode in (("clausal",) if clausal else ("report", "proof")):
            result = row[mode]
            keys = {"status", "elapsed_ns"}
            if result["status"] == "returned":
                if mode == "report":
                    keys.update(driver["LEGACY_REPORT_FIELDS"].split())
                    telemetry = set(driver["REPORT_TELEMETRY_FIELDS"].split())
                    if telemetry & result.keys():
                        if not telemetry <= result.keys():
                            raise ValueError(f"incomplete report telemetry for {subject}")
                        keys.update(telemetry)
                        driver["validate_report_telemetry"](result)
                        report_formats.add("instrumented")
                    else:
                        report_formats.add("legacy")
                else:
                    keys.update(driver["FIELDS"][mode].split())
            elif mode != "proof" or result["status"] != "absent":
                raise ValueError(f"incomplete {mode} for {subject}")
            if set(result) != keys or any(type(result[k]) is not int or result[k] < 0
                                          for k in keys if k.endswith(("_ns", "bytes"))):
                raise ValueError(f"invalid fields for {subject}")
        passed = (driver["clausal_ok"](row["clausal"]) if clausal
                  else driver["acceptable"](row["report"], row["proof"]))
        if not passed or row["controls_ok"] is not True:
            raise ValueError(f"failed control: {subject}")
        rows[subject] = row
    if len(builds) != 1 or len(report_formats) > 1 or rows.keys() != expected.keys():
        raise ValueError(f"incomplete or mixed sweep: {path}")
    return rows


def main(root, source_archive=archive, expected_unsat=88):
    load = runpy.run_path(str(Path(__file__).with_name("solver-review-route-coverage.py")))["validated_blocks"]
    expected = {b["path"]: b["sha256"] for b in load(source_archive) if b["category"] == "unsat-unchecked"}
    bv = {p: h for p, h in expected.items() if Path(p).parent.name == "qf_bv"}
    if len(expected) != expected_unsat or not bv or (source_archive == archive and len(bv) != 33):
        raise ValueError("changed baseline")
    rows = read(root / "unsat.jsonl", expected, False, source_archive)
    direct = read(root / "clausal.jsonl", bv, True, source_archive)
    counts = defaultdict(Counter)
    for path, row in rows.items():
        report = row["report"]
        for key in (Path(path).parent.name, "total"):
            group = counts[key]
            group["paths"] += 1
            group["verified"] += report["fresh"] == "Ok(Verified)"
            group["unfaithful"] += report["fresh"] == "Ok(NothingToCheck(UnfaithfulSubject))"
            group["bare"] += report["fresh"] == "Ok(NothingToCheck(UncertifiedUnsat))"
            group["unknown"] += report["kind"] == "unknown"
            group["export"] += row["proof"]["status"] == "returned"
            group["direct"] += path in direct
    fields = "paths verified unfaithful bare unknown export direct".split()
    print("family", *fields, sep="\t")
    for key in sorted(counts, key=lambda k: (k == "total", k)):
        print(key, *(counts[key][field] for field in fields), sep="\t")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("--archive", type=Path)
    parser.add_argument("--expected-unsat", type=int)
    args = parser.parse_args()
    if (args.archive is None) != (args.expected_unsat is None):
        parser.error("--archive and --expected-unsat must be supplied together")
    if args.expected_unsat is not None and args.expected_unsat <= 0:
        parser.error("--expected-unsat must be positive")
    main(args.root, args.archive or archive, args.expected_unsat or 88)
