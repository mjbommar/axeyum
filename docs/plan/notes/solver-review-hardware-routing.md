# Hardware QF_BV routing comparison

Register the comparison before running any selected input. The cohort
contains every SMT-LIB 2024 non-incremental QF_BV input in the 2018 and
2019 Mann directories and in 2019 Wolf fmbench. Treat the two Mann
directories as one group. The [membership file](../../../bench-results/solver-review-c/joint/hardware-routing/membership.json)
pins all 24 files, totaling 2,234,897,267 bytes. None of their SHA-256
digests match the 1,117 distinct tracked SMT-LIB corpus digests. With
two groups, report results per group and
avoid a population-wide confidence interval.

The September QF_BV control already exercised members of FFT, Galois,
Rubik and ECC. The P4DFA slice also has published routing baselines.
Use those groups as development evidence. The selected hardware groups
lack direct QF_BV outcome references in the screened committed text
reports. Related Mann and Wolf cases appear in historical QF_ABV and
QF_UFBV reports. The prior QF_ABV board measured an arbiter counterexample from Mann,
and the QF_UFBV cap comparison included a compact PonyLink TX length
query from Wolf. The frozen QF_BV set includes an unrolled query for
that same PonyLink check. Use this cohort for diagnostic comparisons
and exclude it from held-out policy validation. Preserve all 24 rows.

Use the same locked release executable for both arms. Compare eager
`sat-bv` with `lazy-bv` on the original source, with a 3,000 ms solver
budget, 200,000 node budget, two million CNF variables and five million
clauses, with rewriting off and the full-query plan in both arms. Run one worker at a time, with a separate cold process for
each query and arm. Run eager, lazy, lazy, eager on alternating sorted
input positions and reverse the order on the other positions. Fix an
8 GiB process address-space limit and a 15-second end-to-end watchdog.
Capture command, input and executable digests, commit, order, timing,
process status and peak RSS per run.

Use original-model replay for SAT. Request separately timed
eager proof production and source-bound replay for UNSAT because the
benchmark CLI exposes proof production only on the eager backend. Use
`--prove-unsat --certify-end-to-end-unsat --end-to-end-deadline-ms 10000
--end-to-end-process-timeout-ms 15000` for the separate proof run.
Retain a verdict with missing evidence as an unchecked result. Count
any mismatch, replay failure or contradiction with a checked verdict
as a correctness stop, and retain the raw record. Score a decision at
the benchmark’s cold total only when it is within budget. This field
includes translation, solving, model lifting and replay. Process wall
time includes input reading and parsing and is reported separately. Use twice the
budget for on-budget nondecisions in PAR-2 and report watchdog kills,
allocation failures, evidence gaps and late results individually.
Keep the command-level wall and memory cost of the evidence run
outside the solve-only timing comparison.

Keep the default route unless the candidate improves paired PAR-2 in
both groups, loses no verified on-budget decision and adds no
correctness or replay failure. A passing comparison supports a
follow-up across more independent groups with trace and evidence
validation. Assign zero human preference labels to this experiment.

Run from the repository root with
`python3 scripts/solver-review-hardware-routing.py OUTPUT_DIRECTORY`.
The runner builds the locked release CLI, verifies source digests,
and preserves the raw benchmark artifact, logs, peak RSS and exit
status for each cold process.

Audit the complete trial matrix with
`python3 scripts/solver-review-hardware-summary.py OUTPUT_DIRECTORY`.
The summary recomputes PAR-2 and independently tracks proof coverage,
late results, replay failures and contradictions. It verifies each
artifact digest and checks the benchmark configuration against the
registered limits. The command emits the summary and exits nonzero
on a correctness alarm. A release control rejected a modified artifact,
a conflicting verdict, and a changed node budget.

The locked release CLI passed six preflight invocations on two new
4-bit controls outside the cohort. Both solve arms replayed the SAT
model and returned UNSAT on a contradiction. The separate proof arm
certified the contradiction and classified the SAT control as
inapplicable to UNSAT certification. Peak RSS was captured for all six
processes. A synthetic full-size trial log also verified the summary's
handling of a late verdict, contradictory decisions, missing proof and
truncated trial matrix. The controls do not enter the cohort totals.

### Ridecore allocation failure

The 2,044,326,719-byte Ridecore source aborted in both solve arms
and the separate proof arm. All five logs show a failed 128-byte
allocation. Peak RSS ranges from 7,849,156 to 7,849,960 KiB and wall
time from 9.39 to 9.53 s. No run emitted a benchmark artifact, so
the failing phase remains unassigned.

The benchmark CLI reads the entire source and calls the untimed
parser before it reaches either backend. The parser also exposes
a deadline-aware entry point, with documented gaps for an expensive
single lexer pass or phase. The standalone follow-up will hold the
8 GiB address-space limit fixed, mark completion of the file read,
and compare untimed ingestion with a three-second parser deadline.
It will run after the timing and correctness queues complete.

### Completed comparison

At `bd3a42c26` all 120 trials produced recorded outcomes for the
24 inputs. The [summary](../../../bench-results/solver-review-c/joint/hardware-routing/summary.json)
and [raw trial archive](../../../bench-results/solver-review-c/joint/hardware-routing/trials.tar.gz)
retain inputs, limits, original artifacts, logs and process metrics.

| Family | Inputs | Eager mean PAR-2, ms | Lazy mean PAR-2, ms |
|---|---:|---:|---:|
| Mann | 8 | 3,242.04 | 3,236.72 |
| Wolf fmbench | 16 | 5,147.79 | 5,480.27 |

Both eager trials returned UNSAT on Wolf's ZipCPU bus-delay case,
and both lazy trials returned unknown. The separate proof process
hit its watchdog, so that difference is an unchecked eager decision.
Three proof runs certified UNSAT. The audit recorded no conflicting
verdict or failed replay, five allocation failures, and three
watchdog kills. Lazy routing fails the registered acceptance
criterion because it increases mean PAR-2 for Wolf fmbench. Keep
the default routing and use the generated evaluation for the
separate synthetic comparison.

The [isolated ingest comparison](../../../bench-results/solver-review-c/joint/hardware-routing/ridecore-ingest/observations.json)
completed both source reads before aborting. Plain and three-second
deadline parsing both failed a 128-byte allocation near the 8 GiB
limit, with no solver invoked. In the current source,
`prepare_forms` checks the deadline after `read_all_with_depth`,
so the parser deadline cannot stop that first pass. This narrows
the failure to ingestion. A deadline check inside the reader still
needs validation, including its rate of deadline polling and the
remaining memory cost before a poll.
