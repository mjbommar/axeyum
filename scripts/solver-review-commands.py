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
    # Keep the observed archive stable. Accept only the specific command and
    # session responses introduced by command-point option reads (ADR-8502).
    accepted_changes = {
        ("(get-option :timeout)", "commands"): ("unanswered-output", "get-option"),
        ("(get-option :timeout)", "session"): ("unsupported/get-option", "option/get-option"),
    }
    expected_changes = len(accepted_changes)
    failures = 0
    for row in rows:
        for key, api in (("commands", smt.parse), ("session", smt.session),
                         ("incremental", smt.incremental)):
            observed = responses(api, row["input"])
            target = row[key]
            change = accepted_changes.pop((row["input"], key), None)
            if change is not None:
                archived, target = change
                if row[key] != archived:
                    sys.exit(f"archived command response changed for {row['input']} {key}")
            if observed != target:
                print(row["input"], key, "expected", target, "observed", observed)
                failures += 1
    if accepted_changes:
        sys.exit(f"missing command controls: {sorted(accepted_changes)}")
    print(f"{len(rows)} commands, {3 * len(rows)} observations, "
          f"{expected_changes} accepted changes, {failures} unexpected changes")
    return int(failures > 0)


if __name__ == "__main__":
    sys.exit(main())
