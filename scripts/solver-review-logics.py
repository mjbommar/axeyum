"""Read the JSONL census on stdin and the saved SMT-LIB logics-all.shtml in argv[1].

Use the checkout's Python extension. A session interpreting (assert false)
only tests name admission. No claim of theory support follows from that.
"""
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import re
import sys

from axeyum import smt


def probe(name):
    prefix = f"(set-logic {name})" if name else ""
    return [(r.kind, r.status, r.command) for r in
            smt.session(prefix + "(assert false)(check-sat)")]


catalog = Path(sys.argv[1]).read_bytes()
if hashlib.sha256(catalog).hexdigest() != "0a998c015900ee8270354b4e1b2e2d8fc34f59cfb95fc1c67e94c045dce962d6":
    sys.exit("logic catalog changed, review the declarations before updating")
official = re.findall(r"^\(logic (\w+)", catalog.decode(), re.M)
if len(set(official)) != 25 or len(official) != 25:
    sys.exit("incomplete or duplicate declarations")
counts = defaultdict(Counter)
paths = set()
for line in sys.stdin:
    row = json.loads(line)
    if row["path"] in paths or len(row["logics"]) > 1:
        sys.exit(f"duplicate path or multiple declarations: {row['path']}")
    paths.add(row["path"])
    name = row["logics"][0] if row["logics"] else ""
    counts[name][row["parse"]] += 1
if len(paths) != 8618 or len(counts) != 56:
    sys.exit("unexpected census population")
ok = [("check-sat", "unsat", None)]
if probe("QF_UFEIA") != [("unsupported", None, "set-logic"), *ok]:
    sys.exit("unsupported-name control failed")
print("logic\tcatalog\tpaths\ttyped\tword_only\tother\tfalse_session")
for name in sorted(set(counts) | set(official) | {""}):
    if probe(name) != ok:
        sys.exit(f"unexpected session response for {name!r}")
    c = counts[name]
    print(name or "<absent>", int(name in official), c.total(), c["typed"], c["word_only"],
          c.total() - c["typed"] - c["word_only"], "unsat", sep="\t")
