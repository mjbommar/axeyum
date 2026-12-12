"""Count quantified attempts, final decisions and costliest stages separately."""
from collections import Counter
import csv
import runpy
import subprocess
import sys
from pathlib import Path


def main(archive):
    load = runpy.run_path(str(Path(__file__).with_name("solver-review-route-coverage.py")))["validated_blocks"]
    inventory = subprocess.check_output([sys.executable, "scripts/solver-review-inventory.py"], text=True)
    labels = {line.split("`")[1] for line in inventory.splitlines() if line.startswith("route\t`q:")}
    if len(labels) != 18:
        raise ValueError("reconcile the quantified registry before comparing counts")
    counts = {label: Counter() for label in labels}
    for block in load(archive):
        seen = set()
        for row in block["rows"][1:3]:
            attempts = row["trace"]["attempts"]
            decisions = [a for a in attempts if a["outcome"] == "decided"]
            # RouteTrace::bound_by breaks ties in favor of the last maximum.
            bound = max(reversed(attempts), key=lambda a: a["elapsed_ns"])
            for attempt in attempts:
                route = attempt["route"]
                if not route.startswith("q:"):
                    continue
                seen.add(route)
                counter = counts[route]
                counter[attempt["outcome"]] += 1
                counter["final"] += bool(decisions) and decisions[-1] is attempt
                counter["costliest"] += bound is attempt
                counter["ns"] += attempt["elapsed_ns"]
        for route in seen:
            counts[route]["paths"] += 1
    keys = ("paths", "probe", "declined", "decided", "final", "costliest", "ns")
    writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    writer.writerow(("route", *keys))
    for label in sorted(counts):
        writer.writerow((label, *(counts[label][key] for key in keys)))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
