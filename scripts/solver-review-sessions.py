"""Compare the installed Axeyum extension to archived Rust session observations.

Exit nonzero on changed coverage, response drift, unstable results or invalid
cores. With --require-contract also fail on any category gap to ADR-0342.
Run after building and installing this checkout's locked release wheel.
"""

import argparse
import gzip
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / "bench-results/solver-review-20261212/b"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def load_snapshot(name):
    expected = {
        "session-contract": "40fc3475bfe2249a7143d664076ac194bf5baca024fc30c52d546dc105584b11",
        "string-core": "4f701267fbbed7167cf7453194148f303e0f54508aaa4d0a3c0ab8d5bbb55f59",
    }
    data = (BASE / f"{name}.json.gz").read_bytes()
    require(hashlib.sha256(data).hexdigest() == expected[name], f"changed archive {name}")
    return json.loads(gzip.decompress(data))


def category(response):
    if response.kind == "check-sat":
        return response.status
    if response.kind == "option":
        return f"option={response.text}"
    if response.kind == "echo":
        return f"echo={response.text}"
    if response.kind == "assertions":
        return f"assertions={len(response.values)}"
    return response.kind


def call(text, timeout):
    import axeyum

    try:
        return axeyum.smt.session(text, timeout_ms=timeout)
    except axeyum.SmtLibParseError:
        return None


def responses(text, timeout):
    replies = call(text, timeout)
    if replies is None:
        return None
    return [(category(r), r.status, r.command, r.text, r.values) for r in replies]


def contract_rows(manifest, archive):
    fixtures = manifest["fixtures"]
    rows = archive["observations"]
    require(len(rows) == len(fixtures) == 20, "fixture coverage")
    require(len({r["id"] for r in rows}) == 20, "duplicate fixture")
    for fixture, row in zip(fixtures, rows, strict=True):
        name = fixture["id"]
        require(name == row["id"], f"wrong fixture for {name}")
        require(
            len(row["texts"]) == len(row["events"]) == len(fixture["commands"]),
            f"prefix coverage for {name}",
        )
        expected = []
        for event in fixture["expected"]:
            tag = event.split(":", 2)[2].split("@")[0]
            if tag.startswith(
                ("model=", "values=", "unsat-core=", "unsat-assumptions=", "proof=", "error=")
            ):
                tag = tag.split("=", 1)[0]
            expected.append(tag)
        require(expected == row["expected"], f"abstract categories for {name}")
        yield row


def check_contract():
    path = ROOT / "docs/plan/smtlib-session-contract-v1.json"
    archive = load_snapshot("session-contract")
    require(digest(path) == archive["contract_sha256"], "contract changed since observation")
    # The scope checks reject the batch at the first reference to a
    # discarded name. A later valid command does not repair that source.
    changes = {
        "global-declaration-scope[1]": ("unsupported", "success"),
        "reset-assertions-global-scope[1]": ("unsupported", "success"),
        "default-declaration-scope[5]": ("none", "batch-error"),
        "default-declaration-scope[6]": ("none", "batch-error"),
        "reset-assertions-default-scope[4]": ("none", "batch-error"),
        "default-declaration-scope[2]": ("none", "success"),
        "default-declaration-scope[4]": ("none", "success"),
        "global-declaration-scope[3]": ("none", "success"),
        "global-declaration-scope[5]": ("none", "success"),
        "reset-assertions-default-scope[3]": ("none", "success"),
        "reset-assertions-global-scope[4]": ("none", "success"),
        "ordered-multi-query-snapshots[6]": ("none", "success"),
        "ordered-multi-query-snapshots[9]": ("none", "success"),
        "get-option-command-point[1]": ("unsupported", "option=true"),
        "get-option-command-point[3]": ("unsupported", "option=false"),
        "default-declaration-scope[3]": ("none", "success"),
        "global-declaration-scope[4]": ("none", "success"),
        "global-declaration-scope[6]": ("none", "success"),
        "reset-assertions-default-scope[2]": ("none", "success"),
        "reset-assertions-global-scope[3]": ("none", "success"),
        "reset-assertions-global-scope[5]": ("none", "success"),
        "pop-underflow-atomic[3]": ("none", "success"),
        "ordered-multi-query-snapshots[3]": ("none", "success"),
        "ordered-multi-query-snapshots[7]": ("none", "success"),
        "duplicate-declaration-atomic[2]": ("none", "success"),
        "duplicate-declaration-atomic[4]": ("none", "success"),
    }
    deltas = []
    gaps = []
    prefixes = compared = 0
    for row in contract_rows(json.loads(path.read_bytes()), archive):
        prior = []
        timeout = {"regular": 3000, "timeout": 0}[row["flag"]]
        for index, baseline in enumerate(row["events"]):
            prefixes += 1
            key = f"{row['id']}[{index}]"
            src = "".join(row["texts"][: index + 1])
            current = responses(src, timeout)
            require(current == responses(src, timeout), f"unstable responses at {key}")
            require(baseline["repeat_equal"] is True, f"unstable reference at {key}")
            if current is None:
                observed = "batch-error"
            else:
                require(current[: len(prior)] == prior, f"prefix changed at {key}")
                observed = ",".join(r[0] for r in current[len(prior) :]) or "none"
                prior = current
            target = baseline["response"]
            if key in changes:
                previous, accepted = changes.pop(key)
                require(target == previous, f"archived response changed at {key}")
                deltas.append({"fixture": row["id"], "index": index, "archived": previous, "current": observed})
                target = accepted
            require(observed == target, f"{key}: {observed} vs {target}")
            if index < len(row["expected"]):
                compared += 1
                expected = row["expected"][index]
                if observed != expected:
                    gaps.append({
                        "fixture": row["id"],
                        "index": index,
                        "command": row["texts"][index].strip(),
                        "expected": expected,
                        "observed": observed,
                    })
    require(not changes, "missing option controls")
    require((prefixes, compared) == (107, 106), "incomplete prefix comparison")
    return prefixes, compared, gaps, deltas


def check_cores():
    from itertools import permutations, product

    archive = load_snapshot("string-core")
    remaining = set(product((13, 100, 150, 254), (1, 2), permutations(("a", "b", "big"))))
    for row in archive["trials"]:
        high, length, order = row["high"], row["length"], tuple(row["order"])
        remaining.remove((high, length, order))
        constraints = {
            "a": '(assert (! (= s "a") :named a))',
            "b": f'(assert (! (= s "{"b" * length}") :named b))',
            "big": f"(assert (! (> (str.len s) {high}) :named big))",
        }
        src = (
            "(set-option :produce-unsat-cores true)(set-logic QF_SLIA)(declare-const s String)"
            + "".join(constraints[k] for k in order)
            + "(check-sat)(get-unsat-core)"
        )
        require(row["src"] == src, f"substituted input {order}")
        result = call(src, 3000)
        require(
            result is not None and [category(r) for r in result] == ["unsat", "unsat-core"], src
        )
        # Each singleton has a witness. Any two distinct labels contradict.
        labels = result[1].values
        require(len(labels) == len(set(labels)) >= 2 and set(labels) <= constraints.keys(), src)
    require(not remaining, "missing string core controls")
    return len(archive["trials"])


def main():
    import axeyum

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--require-contract", action="store_true")
    args = parser.parse_args()
    prefixes, compared, gaps, deltas = check_contract()
    print(
        json.dumps(
            {
                "extension_sha256": digest(Path(axeyum._native.__file__)),
                "checked_prefixes": prefixes,
                "changed_from_archive": len(deltas),
                "archive_deltas": deltas,
                "prototype_points": compared,
                "category_gaps": len(gaps),
                "remaining_contract_gaps": gaps,
                "checked_string_cores": check_cores(),
                "training_approved": False,
            },
            sort_keys=True,
        )
    )
    return int(args.require_contract and bool(gaps))


if __name__ == "__main__":
    raise SystemExit(main())
