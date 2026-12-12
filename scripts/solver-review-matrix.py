"""Emit TSV of translated nodes from solver-review-inputs.py all --coverage.

Group each path once per cell. Per-path node counts include shared terms
only once per command kind. An empty population or missing worker is fatal.
"""
from collections import Counter, defaultdict
import csv
import json
import runpy
import subprocess
import sys


def matrix(lines, inventory):
    aggregate = defaultdict(Counter)
    digests = defaultdict(set)
    for line in lines:
        row = json.loads(line)
        if row["parse"] != "typed":
            continue
        logic, = row["logics"]
        if not logic or logic != row["parser_logic"]:
            raise ValueError(f"Missing or inconsistent logic for {row['path']}")
        seen = set()
        for command, sort, operator, n in row["typed_coverage"]:
            key = (logic, command, sort, operator)
            if (key in seen or command not in row["commands"] or command not in inventory["command"]
                    or sort not in inventory["Sort"] or operator not in inventory["Op"] | inventory["TermNode"]
                    or type(n) is not int or n <= 0):
                raise ValueError(f"Invalid coverage cell {key} for {row['path']}")
            seen.add(key)
            aggregate[key]["nodes"] += n
            aggregate[key]["paths"] += 1
            digests[key].add(row["sha256"])
    if not aggregate:
        raise ValueError("No typed nodes")
    for key, counts in sorted(aggregate.items()):
        yield (*key, counts["paths"], len(digests[key]), counts["nodes"])


def main():
    runner = runpy.run_path("scripts/solver-review-inputs.py")
    lines = sys.stdin.readlines()
    summary = runner["summarize"](runner["sources"]("all"), lines)
    if summary["worker_failures"]:
        sys.exit("Incomplete worker records")
    members = subprocess.check_output([sys.executable, "scripts/solver-review-inventory.py"],
                                      text=True).splitlines()
    inventory = defaultdict(set)
    for member in members:
        group, name, *_ = member.split("\t")
        inventory[group].add(name)
    cells = list(matrix(lines, inventory))
    writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    writer.writerow(("logic", "command", "result_sort", "operator_or_leaf",
                     "paths", "distinct_digests", "nodes"))
    writer.writerows(cells)
    print(summary["revision_binary_jobs_timeout"], summary["counts"], len(cells), file=sys.stderr)


if __name__ == "__main__":
    main()
