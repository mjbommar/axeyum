"""Count source results and trace events separately in one validated ABBA sweep."""
from collections import Counter
from pathlib import Path
import re
import runpy
import subprocess
import sys

base = Path(__file__).parent
pairs = runpy.run_path(str(base / "solver-review-pairs.py"))
load = runpy.run_path(str(base / "solver-review-route-coverage.py"))["validated_blocks"]
payloads = {"budget": "Budget", "verifier-rejected": "VerifierRejected",
            "unsupported": "UnsupportedDetail"}


def wire(variant):
    return re.sub(r"(?<!^)([A-Z])", r"-\1", variant).lower()


def inventory():
    result = subprocess.run([sys.executable, base / "solver-review-inventory.py"],
                            check=True, text=True, stdout=subprocess.PIPE)
    names = {k: {} for k in ("CheckResult", "UnknownKind", "RouteOutcome",
                             "DeclineReason", *payloads.values())}
    for line in result.stdout.splitlines():
        group, variant = line.split("\t", 1)
        if group in names:
            names[group][wire(variant)] = variant
    if (set(names["UnknownKind"]) != pairs["WIRE_KINDS"]
            or set(names["UnknownKind"].values()) != pairs["KINDS"]
            or {k: set(names[v]) for k, v in payloads.items()} != pairs["DECLINES"]):
        raise ValueError("typed names and strict reader disagree")
    return names


def count(blocks):
    events, paths = Counter(), Counter()
    for block in blocks:
        seen = Counter()
        for row in block["rows"]:
            if not row["attribution"]:
                continue
            verdict = row["verdict"]
            if verdict != "error":
                seen["CheckResult", verdict] += 1
            if verdict == "unknown":
                seen["UnknownKind", wire(row["reason"]["kind"])] += 1
            for step in (row["trace"] or {}).get("attempts", []):
                seen["RouteOutcome", step["outcome"]] += 1
                if step["outcome"] == "declined":
                    reason = step["reason"]
                    if "name" in step:
                        seen[payloads[reason], step["name"]] += 1
                        if reason == "unsupported":
                            reason = "unsupported-detail"
                    seen["DeclineReason", reason] += 1
        events.update(seen)
        paths.update(seen.keys())
    return events, paths


def main(archive):
    names = inventory()
    events, paths = count(load(archive))
    expected = {(group, key) for group in names for key in names[group]}
    if set(events) - expected:
        raise ValueError(f"unclassified events: {set(events) - expected}")
    print("type", "variant", "events", "paths", sep="\t")
    for group, variants in names.items():
        for key, variant in variants.items():
            print(group, variant, events[group, key], paths[group, key], sep="\t")


if __name__ == "__main__":
    main(sys.argv[1])
