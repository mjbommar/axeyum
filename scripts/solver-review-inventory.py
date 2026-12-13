"""Reconcile the checklist with this checkout. Emit one TSV row per inventory member.

This checks names and paths only. Run from the repository root with Python 3.11+.
"""
from pathlib import Path
import re
import subprocess
import sys
import tomllib

doc = Path("docs/plan/notes/solver-review-checklist.md").read_text()
named = doc.split("## 10. Named inventories\n")[1].split("## 11.")[0]
solver = Path("crates/axeyum-solver/src")
auto = (solver / "auto.rs").read_text()
trace = (solver / "route_trace.rs").read_text()
matched_counts = {}


def reconcile(group, expected, found):
    left, right = set(expected), set(found)
    if not left or left != right or len(left) != len(expected) or len(right) != len(found):
        sys.exit(f"{group}: listed {len(expected)}, actual {len(found)}, "
                 f"missing {sorted(right-left)}, stale {sorted(left-right)}. Check duplicates.")
    matched_counts[group] = len(right)
    print(group, len(right), file=sys.stderr)
    for value in sorted(right):
        print(group, value, sep="\t")


def variants(source, name):
    # Rustfmt puts each variant one level below its enum, including payloads.
    indent, body = re.search(
        rf"(?ms)^( *)[^\n]*?\benum {name}\b[^\n]*?\{{\n(.*?)^\1\}}", source
    ).groups()
    return re.findall(rf"(?m)^{indent}    ([A-Z]\w*)\b", body)


sections = re.split(r"(?m)^### (.+)$", named)[1:]
for title, body in zip(sections[::2], sections[1::2]):
    entries = re.findall(r"(?m)^- \[[ xX]\] (.+)$", body)
    names = re.findall(r"`([^`]+)`", " ".join(entries))
    if title.startswith("Coverage outside"):
        continue
    if title.startswith("Dispatch"):
        dispatch = auto.split("const fn label(self)", 1)[1].split("\n        }")[0]
        routes = trace.split("\ndeclare_routes! {")[1].split("\n}")[0]
        pairs = re.findall(r'Self::(\w+) => "([^"]+)"', dispatch)
        reconcile("DispatchRoute", variants(auto, "DispatchRoute"), [v for v, _ in pairs])
        pairs += re.findall(r'(?m)^    (\w+) => "([^"]+)"', routes)
        reconcile("route", entries, [f"`{w}` ({v})" for v, w in pairs])
        # Candidate sites only. Variable arguments, wrappers and macros need review.
        literals = {}
        for match in re.finditer(r'\.record_(?:result|declined|decided)\(\s*"([^"]+)"', auto):
            literals.setdefault(match[1], []).append(auto.count("\n", 0, match.start()) + 1)
        extra = sorted(set(literals) - set(names))
        print("auto.rs additional literal candidates", len(extra), file=sys.stderr)
        for label in extra:
            print("candidate", label, ",".join(map(str, literals[label])), sep="\t")
        if len(set(names)) != len(names):
            sys.exit("Duplicate wire label")
    elif title.startswith("Pinned"):
        root = Path("bench-results/parity-lists")
        reconcile("population", names, [p.stem for p in root.glob("*.txt")])
        paths = set()
        for name in sorted(names):
            rows = (root / f"{name}.txt").read_text().splitlines()
            if not rows or "" in rows or len(rows) != len(set(rows)):
                sys.exit(f"{name}: empty or duplicate paths")
            print(name, len(rows), "overlap with earlier lists", len(paths.intersection(rows)),
                  file=sys.stderr)
            paths.update(rows)
        print("distinct path strings", len(paths), file=sys.stderr)
    elif title.startswith("SMT-LIB command"):
        source = Path("crates/axeyum-smtlib/src/parse.rs").read_text()
        command = source.split("\nfn parse_command<")[1].split("\n}")[0]
        arms = re.findall(r'(?m)^        (".*?) =>', command)
        reconcile("command", names, re.findall(r'"([^"]+)"', " ".join(arms)))
    else:
        name, count, path = re.fullmatch(r"(\w+) \((\d+)\) in `([^`]+)`", title).groups()
        if len(names) != int(count):
            sys.exit(f"{name}: stale count")
        reconcile(name, names, variants((Path("crates") / path).read_text(), name))

members = tomllib.loads(Path("Cargo.toml").read_text())["workspace"]["members"]
sections = re.split(r"<summary>(crates/[^ <]+) ", doc)[1:]
reconcile("crate", sections[::2], members)
listed = [f"{crate}/{path}" for crate, body in zip(sections[::2], sections[1::2])
          for path in re.findall(r"(?m)^- \[[ xX]\] `([^`]+\.rs)`$", body)]
actual = subprocess.check_output(
    ["git", "ls-files", "--cached", "--others", "--exclude-standard", "crates/*.rs"],
    text=True).splitlines()
reconcile("file", listed, actual)

# A list can match every path while its visible subtotals silently drift.
overview = doc.split("## 11. Workspace file inventory\n", 1)[1]
tables = re.findall(r"(?m)^\| `(axeyum-[\w-]+)` \| (\d+) \| (\d+) \| (\d+) \| (\d+) \|$", overview)
summaries = re.findall(r"<summary>(crates/[^ <]+) \((\d+) files?\)</summary>", overview)
if (sorted("crates/" + row[0] for row in tables) != sorted(members)
        or sorted(name for name, _ in summaries) != sorted(members)):
    sys.exit("missing or duplicate file inventory subtotals")
for name, *values in tables:
    crate = f"crates/{name}"
    totals = [sum(path.startswith(f"{crate}/{folder}/") for path in actual)
              for folder in ("src", "tests", "examples", "benches")]
    if totals != list(map(int, values)):
        sys.exit(f"{name}: section 11 lists {values}, actual {totals}")
for crate, total in summaries:
    if int(total) != sum(path.startswith(crate + "/") for path in actual):
        sys.exit(f"{crate}: stale file subtotal")
if f"{len(members)} crates and {len(actual):,} Rust files" not in overview:
    sys.exit("stale workspace subtotal")


# The combined record has its own visible denominators. The review numerator
# remains a claim of the lane record, subject to its evidence requirements.
record = Path("docs/plan/notes/solver-review-record.md").read_text()
coverage = record.split("## Scope and coverage\n", 1)[1].split("## Dependency map", 1)[0]
rows = re.findall(
    r"(?m)^\| (\w+) \| (\d+)/(\d+) \| (\d+)/(\d+) \|$",
    coverage,
)
if len(rows) != len(matched_counts) or {row[0] for row in rows} != matched_counts.keys():
    sys.exit("missing or duplicate combined review inventory rows")
for name, matched, expected, reviewed, total in rows:
    count = matched_counts[name]
    if (int(matched), int(expected), int(total)) != (count, count, count):
        sys.exit(f"{name}: combined review denominators differ from the inventory ({count})")
    if int(reviewed) > count:
        sys.exit(f"{name}: combined review count exceeds the inventory ({count})")
