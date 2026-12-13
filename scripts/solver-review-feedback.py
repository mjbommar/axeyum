"""Audit repeated observations without emitting rewards or preference pairs.

Pass at least two complete ABBA archives in chronological order. Validation
and SAT/UNSAT conflicts fail the process. Coverage gaps remain visible in a
successful audit. The inspected regression corpus is for diagnostics only.
"""
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys


def trial_identity(block):
    return sha256(json.dumps(block["rows"], sort_keys=True).encode()).hexdigest()


def summarize(runs):
    if len(runs) < 2:
        raise ValueError("need at least two observations")
    groups = defaultdict(list)
    by_run = []
    for blocks in runs:
        verdicts = defaultdict(set)
        for block in blocks:
            digest = block["sha256"]
            groups[digest].append(block)
            verdicts[digest].update(trial["verdict"] for trial in block["rows"])
        by_run.append(verdicts)
    counts = Counter()
    exceptions = []
    for digest, group in sorted(groups.items()):
        paths = sorted({row["path"] for row in group})
        classes = sorted({row["category"] for row in group})
        decisions = {r["verdict"] for block in group for r in block["rows"]}
        causes = sorted({r["reason"]["kind"] for block in group for r in block["rows"]
                         if r["verdict"] == "unknown"})
        trails = [[s for s in r["trace"]["attempts"] if s["outcome"] == "decided"]
                  for block in group for r in block["rows"][1:3]]
        final_routes = sorted({trail[-1]["route"] for trail in trails if trail})
        rejected = any(s.get("reason") == "verifier-rejected" for block in group
                       for r in block["rows"][1:3] for s in r["trace"]["attempts"])
        # Two identical final decisions may have paid for different
        # earlier attempts. Exclude timing and free-form diagnostics.
        keys = ("route", "outcome", "reason", "name", "kind", "verdict")
        sequences = {tuple(tuple(step.get(k) for k in keys) for step in row["trace"]["attempts"])
                     for block in group for row in block["rows"][1:3]}
        flags = []
        if any(digest not in run for run in by_run):
            flags.append("missing_run_observation")
        if len({trial_identity(block) for block in group}) != len(group):
            flags.append("reused_trial_block")
        if len(sequences) > 1:
            flags.append("attempt_sequence_changed")
        if any(
            trial["verdict"] in {"sat", "unsat"}
            and trial["solve_ns"] > trial["timeout_ms"] * 1_000_000
            for block in group for trial in block["rows"]
        ):
            flags.append("late_decision")
        if {"sat", "unsat"} <= decisions:
            flags.append("contradiction")
        else:
            first = by_run[0].get(digest, set())
            last = by_run[-1].get(digest, set())
            decided = {"sat", "unsat"}
            unresolved = {"error", "unknown"}
            if first and first <= unresolved and len(last) == 1 and last <= decided:
                flags.append("decision_gained")
            if last and last <= unresolved and len(first) == 1 and first <= decided:
                flags.append("decision_lost")
        if {"sat-flat-rejected", "sat-flat-error", "sat-source-word-rejected"} & set(classes):
            flags.append("replay_failure")
        if rejected:
            flags.append("verifier_rejection")
        if len(classes) > 1:
            flags.append("evidence_changed")
        if len(causes) > 1:
            flags.append("reason_changed")
        if len(paths) > 1:
            flags.append("duplicate_input")
        if len(final_routes) > 1:
            flags.append("decider_changed")
        if any(len(trail) > 1 for trail in trails):
            flags.append("nested_decisions")
        counts.update(flags)
        if flags:
            exceptions.append(dict(sha256=digest, paths=paths, classes=classes,
                                   flags=flags, final_routes=final_routes, unknown_kinds=causes,
                                   verdicts_by_run=[sorted(run.get(digest, ())) for run in by_run]))
        if classes == ["sat-source-word-passed"]:
            counts["always_source_word_replayed_sat"] += 1
        if classes == ["sat-flat-passed"]:
            counts["always_replayed_sat"] += 1
            if not flags and len(final_routes) == 1:
                counts["stable_single_route_replay"] += 1
    return dict(distinct_inputs=len(groups), counts=dict(counts), exceptions=exceptions,
                purpose="inspected regression diagnostics", route_credit=False, human_preferences=0,
                training_approved=False)


def observation_id(blocks):
    # Archive names, build metadata and compression cannot turn a copied
    # sequence of timed trials into an independent repeat.
    trials = [block["rows"] for block in blocks]
    return sha256(json.dumps(trials, sort_keys=True).encode()).hexdigest()


def main(archives):
    load = runpy.run_path(str(Path(__file__).with_name("solver-review-route-coverage.py")))["validated_blocks"]
    inputs, runs, seen = [], [], set()
    for path in archives:
        blocks = load(path)
        identity = observation_id(blocks)
        if identity in seen:
            raise ValueError("same observations supplied twice")
        seen.add(identity)
        inputs.append(dict(archive=path.name, archive_sha256=sha256(path.read_bytes()).hexdigest(),
                           revision=blocks[0]["revision"], binary_sha256=blocks[0]["binary_sha256"],
                           paths=len(blocks), categories=dict(Counter(b["category"] for b in blocks))))
        if "worker_policy" in blocks[0]:
            inputs[-1]["worker_policy"] = blocks[0]["worker_policy"]
        if "source_words" in blocks[0]:
            inputs[-1]["source_words"] = True
        runs.append(blocks)
    result = summarize(runs)
    print(json.dumps(dict(inputs=inputs, **result), indent=2, sort_keys=True))
    return int(any(result["counts"].get(key) for key in ("contradiction", "replay_failure")))


if __name__ == "__main__":
    sys.exit(main([Path(arg) for arg in sys.argv[1:]]))
