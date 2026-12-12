"""Compare the local Python extension with all single-command observations.

Run from the repository root with the checkout's built axeyum package on
PYTHONPATH. The fixture records current behavior including gaps in support.
"""
import csv
from pathlib import Path
import subprocess
import sys

import axeyum
from axeyum import smt


def responses(api, text):
    try:
        result = api(text)
    except axeyum.SmtLibParseError:
        return "parse-error"
    if api is smt.parse:
        tags = [c["kind"] for c in result.commands]
    elif api is smt.session:
        tags = [r.status if r.kind == "check-sat" else
                f"{r.kind}/{r.command}" if r.command else r.kind for r in result]
    else:
        tags = result
    return ",".join(tags) or "-"


def main():
    members = subprocess.check_output([sys.executable, "scripts/solver-review-inventory.py"],
                                      text=True).splitlines()
    expected = sorted(line.split("\t")[1] for line in members if line.startswith("command\t"))
    path = Path("bench-results/solver-review-20261212/commands.tsv")
    with path.open() as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    keywords = sorted(r["input"][1:].split()[0].rstrip(")") for r in rows)
    if not expected or keywords != expected:
        sys.exit("single-command matrix and inventory differ")
    failures = 0
    for row in rows:
        for key, api in (("commands", smt.parse), ("session", smt.session),
                         ("incremental", smt.incremental)):
            observed = responses(api, row["input"])
            if observed != row[key]:
                print(row["input"], key, "expected", row[key], "observed", observed)
                failures += 1
    print(f"{len(rows)} commands, {3 * len(rows)} observations, {failures} changes")
    return int(failures > 0)


if __name__ == "__main__":
    sys.exit(main())
