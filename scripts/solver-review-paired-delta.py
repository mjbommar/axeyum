#!/usr/bin/env python3
"""Compare two validated solver sweeps on the same source and trial schedule."""
import argparse
from collections import Counter, defaultdict
from hashlib import file_digest
import json
from pathlib import Path
import runpy
from statistics import median


TRIAL_ID = ("index", "block", "attribution", "timeout_ms")
OUTCOME = ("verdict", "flat_model_replay", "source_word_replay", "decider_verdict")
REPLAY_FAILURES = {
    "sat-flat-rejected", "sat-flat-error", "sat-source-word-rejected",
}


def fields(row, names):
    return tuple(row[name] for name in names)


def decided(row):
    return row["verdict"] in ("sat", "unsat")


def budget_ns(row):
    return row["timeout_ms"] * 1_000_000


def par2_ns(row):
    budget = budget_ns(row)
    return row["solve_ns"] if decided(row) and row["solve_ns"] <= budget else 2 * budget


def summarize(before, after):
    left = {block["path"]: block for block in before}
    right = {block["path"]: block for block in after}
    if left.keys() != right.keys():
        raise ValueError("sweep subjects differ")

    groups = defaultdict(list)
    transitions = Counter()
    changes = []
    deadline_cases = []
    for path in sorted(left):
        old, new = left[path], right[path]
        if old["sha256"] != new["sha256"]:
            raise ValueError(f"source digest differs for {path}")
        for key in ("worker_policy", "source_words", "jobs", "worker_timeout_s", "platform", "rustc"):
            if old[key] != new[key]:
                raise ValueError(f"{key} differs for {path}")
        if [fields(row, TRIAL_ID) for row in old["rows"]] != [
            fields(row, TRIAL_ID) for row in new["rows"]
        ]:
            raise ValueError(f"trial schedule differs for {path}")
        pairs = list(zip(old["rows"], new["rows"], strict=True))
        groups[Path(path).parent.name].extend(pairs)
        if any(row["solve_ns"] > budget_ns(row) for pair in pairs for row in pair):
            deadline_cases.append(dict(
                path=path, sha256=old["sha256"],
                budget_ns=[budget_ns(a) for a, _ in pairs],
                before_solve_ns=[a["solve_ns"] for a, _ in pairs],
                after_solve_ns=[b["solve_ns"] for _, b in pairs],
            ))
        transition = (old["category"], new["category"])
        transitions[transition] += 1
        if old["category"] != new["category"] or any(
            fields(a, OUTCOME) != fields(b, OUTCOME) for a, b in pairs
        ):
            changes.append(dict(path=path, sha256=old["sha256"],
                                before=old["category"], after=new["category"],
                                before_trials=[dict(zip(OUTCOME, fields(a, OUTCOME))) for a, _ in pairs],
                                after_trials=[dict(zip(OUTCOME, fields(b, OUTCOME))) for _, b in pairs]))

    def metrics(pairs):
        joint = [(a, b) for a, b in pairs if decided(a) and decided(b)]
        matched = [b["solve_ns"] - a["solve_ns"] for a, b in joint
                   if a["verdict"] == b["verdict"] and not a["attribution"]]
        overrun = [
            [max(0, pair[arm]["solve_ns"] - budget_ns(pair[arm])) for pair in pairs]
            for arm in range(2)
        ]
        return dict(
            trials=len(pairs),
            verdict_counts=[dict(Counter(pair[arm]["verdict"] for pair in pairs)) for arm in range(2)],
            joint_decisions=len(joint),
            disagreements=sum(a["verdict"] != b["verdict"] for a, b in joint),
            over_budget=[sum(value > 0 for value in arm) for arm in overrun],
            max_overshoot_ns=[max(arm) for arm in overrun],
            late_decisions=[
                sum(decided(pair[arm]) and spill > 0 for pair, spill in zip(pairs, overrun[arm]))
                for arm in range(2)
            ],
            par2_mean_ns=[sum(par2_ns(pair[arm]) for pair in pairs) / len(pairs) for arm in range(2)],
            matching_untraced_decisions=len(matched),
            matching_untraced_delta_ns=dict(minimum=min(matched), median=median(matched),
                                             maximum=max(matched)) if matched else None,
        )

    return dict(
        revisions=[before[0]["revision"], after[0]["revision"]],
        binary_sha256=[before[0]["binary_sha256"], after[0]["binary_sha256"]],
        subjects=len(left),
        transitions=[dict(before=a, after=b, subjects=n) for (a, b), n in sorted(transitions.items())],
        changes=changes, deadline_cases=deadline_cases,
        replay_failures=[path for path in sorted(right) if right[path]["category"] in REPLAY_FAILURES],
        total=metrics([pair for pairs in groups.values() for pair in pairs]),
        families={name: metrics(groups[name]) for name in sorted(groups)},
        par2_policy="Two times the configured budget for an undecided or late trial.",
        measured_latency_is_causal=False,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    args = parser.parse_args()
    validator = Path(__file__).with_name("solver-review-route-coverage.py")
    load = runpy.run_path(str(validator))["validated_blocks"]
    result = summarize(load(args.before), load(args.after))
    result["archive_sha256"] = []
    for path in (args.before, args.after):
        with path.open("rb") as stream:
            result["archive_sha256"].append(file_digest(stream, "sha256").hexdigest())
    print(json.dumps(result, indent=2, sort_keys=True))
    return int(bool(result["total"]["disagreements"] or result["replay_failures"]))


if __name__ == "__main__":
    raise SystemExit(main())
