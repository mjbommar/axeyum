#!/usr/bin/env python3
"""Compare recorder-on/off blocks and separate decision and cost attribution."""
from collections import Counter
import json
from pathlib import Path
import runpy
import statistics
import sys


def summarize(blocks):
    counts = Counter()
    decider_vs_costliest = Counter()
    costliest_time = Counter()
    pairs = []
    for block in blocks:
        off_a, on_b, on_c, off_d = block["rows"]
        pair = dict(path=block["path"], sha256=block["sha256"], category=block["category"],
                    off_ns=[off_a["solve_ns"], off_d["solve_ns"]],
                    on_ns=[on_b["solve_ns"], on_c["solve_ns"]], attribution=[])
        for trial in (on_b, on_c):
            steps = trial["trace"]["attempts"]
            decisions = [step for step in steps if step["outcome"] == "decided"]
            decider = decisions[-1]["route"] if decisions else None
            index, longest = max(enumerate(steps), key=lambda item: (item[1]["elapsed_ns"], item[0]))
            accounted = sum(step["elapsed_ns"] for step in steps)
            residual = trial["solve_ns"] - accounted
            counts["traced"] += 1
            counts["with_decider"] += decider is not None
            counts["recorded_sum_exceeds_solve"] += residual < 0
            counts["over_budget"] += trial["solve_ns"] > trial["timeout_ms"] * 1_000_000
            if decider is not None and decider != longest["route"]:
                counts["different_decider_and_costliest"] += 1
                decider_vs_costliest[decider, longest["route"]] += 1
            costliest_time[longest["route"]] += longest["elapsed_ns"]
            pair["attribution"].append(dict(decider=decider, costliest=longest["route"],
                                            costliest_outcome=longest["outcome"],
                                            costliest_index=index,
                                            costliest_ns=longest["elapsed_ns"],
                                            recorded_sum_ns=accounted, residual_ns=residual))
        pair["on_minus_off_ns"] = (sum(pair["on_ns"]) - sum(pair["off_ns"])) / 2
        pairs.append(pair)
    deltas = [p["on_minus_off_ns"] for p in pairs]
    return dict(
        revision=blocks[0]["revision"], binary_sha256=blocks[0]["binary_sha256"],
        counts=dict(counts), pairs=pairs,
        on_minus_off_ns=dict(minimum=min(deltas), median=statistics.median(deltas),
                             maximum=max(deltas)),
        differing_routes=[dict(decider=a, costliest=b, trials=n)
                           for (a, b), n in decider_vs_costliest.most_common()],
        costliest_time_ns=dict(costliest_time.most_common()),
        causal_overhead_established=False, route_credit=False, human_preferences=0,
    )


if __name__ == "__main__":
    validator = Path(__file__).with_name("solver-review-route-coverage.py")
    load = runpy.run_path(str(validator))["validated_blocks"]
    print(json.dumps(summarize(load(Path(sys.argv[1]))), indent=2))
