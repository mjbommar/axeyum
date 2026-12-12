"""Join the 65 declared Lean content classes to source scans and emitted modules."""
from collections import Counter
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys

base = Path(__file__).parent
summary = runpy.run_path(str(base / "solver-review-evidence-summary.py"))
driver = summary["driver"]


def declared():
    inventory = subprocess.check_output([sys.executable, base / "solver-review-inventory.py"], text=True)
    names = {line.split("\t")[1] for line in inventory.splitlines() if line.startswith("ProofFragment\t")}
    src = Path("crates/axeyum-solver/src/reconstruct.rs").read_text()
    arms = src.split("pub fn lean_module_content(self)", 1)[1].split("})", 1)[0]
    classes = {}
    for arm in arms.split(",\n"):
        variants = re.findall(r"(?m)^\s*(?:\| )?ProofFragment::(\w+)", arm)
        if variants:
            content = arm.split("=> ")[1].strip()
            for variant in variants:
                if variant in classes:
                    raise ValueError(f"duplicate classification: {variant}")
                classes[variant] = content
    if (classes.keys() != names or Counter(classes.values()) !=
            {"TheoryReconstruction": 35, "StructuralAttestation": 29, "return None": 1}):
        raise ValueError("reconcile classification with the kernel route table")
    return classes


def check(row, report, classes):
    if (row["sha256"] != report["sha256"] or row["path"] != report["path"]
            or not re.fullmatch("[0-9a-f]{40}", row["revision"])
            or not re.fullmatch("[0-9a-f]{64}", row["binary_sha256"])):
        raise ValueError("foreign artifact")
    outcome = row["outcome"]
    if (report["report"]["fragment"] == "source") != (outcome == "unfaithful"):
        raise ValueError("wrong replay subject")
    if outcome in ("timeout", "error", "unfaithful"):
        if "module_sha256" in row or "fragment" in row:
            raise ValueError("stale success")
        return
    if row["changed"] != "rejected":
        raise ValueError("negative control failed")
    if outcome == "declined":
        if "module_sha256" in row or "fragment" in row or not row["detail"]:
            raise ValueError("invalid decline")
        return
    if (outcome not in ("TheoryReconstruction", "StructuralAttestation")
            or classes[row["fragment"]] != outcome or type(row["module_bytes"]) is not int
            or not 0 < row["module_bytes"] <= 64 * 1024**2
            or not re.fullmatch("[0-9a-f]{64}", row["module_sha256"])):
        raise ValueError("module metadata or class mismatch")


def main(root):
    classes = declared()
    load = runpy.run_path(str(base / "solver-review-route-coverage.py"))["validated_blocks"]
    expected = {r["path"]: r["sha256"] for r in load(summary["archive"]) if r["category"] == "unsat-unchecked"}
    reports = summary["read"](root / "unsat.jsonl", expected, False)
    scanned, emitted, outcomes = Counter(), Counter(), Counter()
    builds = set()
    for line, report in zip((root / "modules.jsonl").read_text().splitlines(), reports.values(), strict=True):
        row = json.loads(line, object_pairs_hook=driver["PAIRS"]["unique_fields"])
        check(row, report, classes)
        builds.add((row["revision"], row["binary_sha256"]))
        scanned[report["report"]["fragment"]] += 1
        outcomes[row["outcome"]] += 1
        if "fragment" in row:
            emitted[row["fragment"]] += 1
    if len(builds) != 1 or set(scanned) - classes.keys() - {"source"}:
        raise ValueError("mixed builds or unknown class")
    print("fragment", "declaration", "scanned", "emitted", sep="\t")
    for variant, content in sorted(classes.items()):
        print(variant, content, scanned[variant], emitted[variant], sep="\t")
    print(outcomes, file=sys.stderr)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
