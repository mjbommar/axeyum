# Solver review B — source, sessions and application semantics

[Lane scope](solver-review-lanes.md) · [Checklist](solver-review-checklist.md) ·
[Combined record](solver-review-record.md). Open review. No full section
or registered route has been closed by these checks.

## Source-only string SAT replay

At `20c0cbec1` the inspected regression population had seven SAT paths
with no flat model. All used `fd:source-string`. The solver returned
`!weq!` word bindings in the same call but never solved the packed view.
These bindings differ from the bounded probe's internal `!source_sat!`
symbols. A separate name-mapped trial with the probe evaluator accepted
three assignments. Its operator table omits `str.in_re`, present in the
other four inputs. Its boolean refusal cannot distinguish unsupported
from a false assertion. No false SAT was demonstrated here.

At `62a93a5cb`, full Rust solver, the post-solve diagnostic preserves
this distinction. See [ADR-8442](../../research/09-decisions/adr-8442-source-word-replay.md)
for precise exclusions, bounds and rationale. These checks do not change
which clauses, assertions, search budgets or retries are used to decide.

| Implementation or mode | Caller, representation and control | Evidence, cost and decision |
|---|---|---|
| `axeyum-smtlib/src/parse.rs`, ordinary source table | `parse_script_bounded_inner` uses `single_query_forms` before building the table. One plain check is required. It retains owned expressions from the prepared input and the declared names. Push, pop, reset, assumptions and multiple checks exclude the table. | The scan is linear in the command count, plus copying expressions. Source means the active prepared expressions. The reader and desugaring remain shared trust. Keep the active-prefix guard. |
| Same file, word-only recovery | `lower_query` uses the same query selection, source depth guard and `parse_word_only`. Construction of the SAT table additionally depends on the decline. Without the table, word replay is unavailable. | Never substitute an empty flat list for an unavailable table. Audit other fallback and session consumers separately. |
| `axeyum-solver/src/smtlib.rs`, `SmtLibSolved::replay_source_words` | Read the original SAT model. Borrow each named internal sequence by ID. Require 18-bit elements, no assigned defaults, lossless conversion. Collect by declared source name. | Per symbol, one arena lookup and binary search of the model, then linear code point copying and ordered map insertion. Keep the input size checks before cloning. Missing or malformed words cannot yield a pass. |
| `SourceStringSatProblem::check_word_bindings`, equality and containment | Check key coverage, alphabet and size. Flatten concatenations iteratively. Evaluate every top-level assertion, including after a false one. | Linear in expanded word length plus name lookups for equality. Worst-case containment compares the needle at every start. Keep the explicit empty-needle branch. Incomplete evaluation returns unavailable. |
| Same checker, regex | Translate each supported ground regex. Reference matching memoizes reachable end positions by subexpression and start. Count-bounded loops visit position/count pairs. | For m regex nodes and word length n, end sets can hold O(m n²) positions. Structural interning and copying also cost time. Keep small limits including on nullable repetition. Check solver and replay budgets separately. |
| `axeyum-bench/examples/route_pairs.rs`, flat path | `check_model` receives the arena and assertion IDs of the run. Source replay is never offered as a rescue after false or error. | Preserve failure. Reject simultaneous source and flat records. |
| Same worker, missing flat SAT | Check the original source assignment once. Account for its time outside the solve interval. Preserve unavailable, rejected and passed plus unchanged flat status. | Require all four trials to agree. A rejection fails the worker and feedback audit. Ordinary unknown and unchecked UNSAT remain separate. No label is inferred from timing. |

### Matched controls and release measurements

Run `python3 scripts/solver-review-pairs.py` twice at the stated commit
with `AXEYUM_MODEL_PREFERENCE=invalid` in the parent, redirect each stdout
and compress with `gzip -n`. Use four jobs, a 3 s solver limit, a 60 s
worker ceiling and the recorded defaults. Each worker clears inherited
AXEYUM settings. For each input, attribution is off, on, on, off.
Read [first run](../../../bench-results/solver-review-20261212/b/words1.jsonl.gz),
[second run](../../../bench-results/solver-review-20261212/b/words2.jsonl.gz)
and [prior run](../../../bench-results/solver-review-20261212/literals.jsonl.gz).

Each new run matched every verdict in the prior run. The only category
changes were seven unavailable flat pairs gaining a separate source pass.
Each run has 57 flat and seven word SAT passes, 88 unchecked UNSAT, 14
unknown and 55 errors over 221 paths. Both runs exited 1 for errors.
The following medians are microseconds across four replay calls per path
per run. The negative column changes one binding in the solver test.

| Input suffix | Run 1 | Run 2 | Changed binding |
|---|---:|---:|---|
| bug001 | 1.374 | 8.168 | x to U+2FFFF |
| issue9784 | 1.197 | 1.447 | c to empty |
| bug615 | 74.510 | 80.193 | s to U+2FFFF |
| bug768 | 7.559 | 7.004 | f0 to U+2FFFF |
| issue6681-split-eq-strip-l | 4.684 | 3.969 | a to U+2FFFF |
| simple-re-consume | 11.155 | 11.562 | x to U+2FFFF |
| range-perf | 11.814 | 12.964 | x to U+2FFFF |

All seven changed assignments replayed false. Seven substitutions of
8-bit elements reported unavailable. Among 28 source checks per sweep,
medians were 9.384 and 10.780 µs. Total replay was 0.479 and 0.570 ms
alongside 7.887 and 7.995 s spent solving these inputs. The fixed order,
small sample and shared host limit generalization. No speed gain claimed.

[Paired audit](../../../bench-results/solver-review-20261212/b/pair.json)
groups 220 digests. There are 56 flat and seven source-only repeated SAT
successes, with 54 unflagged single-route flat successes. The
[twelve-run audit](../../../bench-results/solver-review-20261212/b/combined.json)
retains evidence changes rather than upgrading older trials. Neither
audit approves training. Negative archive controls rejected format
downgrade, contradictory trials, relabeling, a boolean clock, simultaneous
flat and source credit and a missing result field.

At `62a93a5cb`, 404 locked debug SMT-LIB tests and 264 release tests
across six solver suites passed. The latter included `smtlib`,
`route_attribution`, `qf_slia_fixed_splice`, `string_route_parity`,
`online_string_front_door` and `word_first_fallback`. The paired reader
and input tests passed 22 checks.
