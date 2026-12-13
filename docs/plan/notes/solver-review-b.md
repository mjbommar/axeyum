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

## Python single-query replay

At `d66540f51`, Python could obtain a second model from a packed solve
when the original SAT result lacked a flat pair. At `6691ee697`,
[ADR-8443](../../research/09-decisions/adr-8443-python-word-replay.md)
ties the replay and rendered words to the original assignment.

| Implementation and mode | Caller, representation and control | Evidence, cost and decision |
|---|---|---|
| `axeyum-py/src/smt.rs`, flat | `finish` moves the arena, assertions and returned model. Missing binding checks borrow values. A failed check has no fallback. | Retain one arena. The evaluator still builds an assignment on each replay. Keep quantified unavailability separate. |
| Same adapter, small source | Retain the prepared expressions and the names and words used to render the model. Check eligibility during construction, evaluate again on replay. | Removes a second parse and solve. A rejected witness stays observable. Mutating the Python dictionary cannot change replay. |
| Same adapter, larger Boolean formulas | Only after unavailable source evaluation on a missing flat pair, retain the solved script. Use `SmtLibSolved::replay_word_skeleton` at construction and on demand. | Higher retained memory than the small path. Collect reachable symbols per assertion, check all words, walk every regex and match it again. Shared DAGs across assertions can cause repeated visits. Measure retained bytes before any memory claim. |
| `axeyum-solver/src/smtlib.rs`, membership | Check the Boolean assertions and each proxy definition. Require nonempty, nonopaque constraints. Exclude word-only recovery from this fallback. | On issue9784 the empty word passes the stale Boolean model but fails membership replay. Wrong element width, opaque and empty cases decline. The producer and checker share the matcher. |

### Matched Python runs

The [manifest](../../../bench-results/solver-review-20261212/b/py-manifest.json)
records wheel and archive hashes and exact probe sources. Build each
revision with `maturin build --release --locked -j5` and a Python 3.13
interpreter. Extract wheels to separate `before/installed` and
`final/installed` directories. Use the matching directory as
`PYTHONPATH` for the single-wheel probes. Run from the repository root.
No external solver or learned policy participated.

- [Before](../../../bench-results/solver-review-20261212/b/py-before.jsonl.gz)
  and [after](../../../bench-results/solver-review-20261212/b/py-final.jsonl.gz)
  use a 3000 ms timeout per call. Across 221 paths, SAT replay improved
  from 63/64 to 64/64 on bug615. Both runs also produced 88 UNSAT,
  14 unknown, 52 parse exceptions and three other Axeyum exceptions.
- The [seven-path control](../../../bench-results/solver-review-20261212/b/py-seven.jsonl.gz)
  ran in four fresh processes in baseline, candidate, candidate, baseline
  order. Pass the import directory followed by the seven paths to the
  probe. All 28 models satisfied direct Python predicates, including the
  three changed assignments on issue9784, issue6681 and range-perf.
  The respective solve totals were 2078, 1892, 1937 and 2024 ms.
  Two pairs on one host cannot establish a general speedup.
- The [pinned comparison](../../../bench-results/solver-review-20261212/b/py-pinned.jsonl.gz)
  covers 400 distinct digests. Run the manifest's `axe-bfinal.py` with
  the parent of the two wheel directories. Five concurrent workers
  alternate wheel order by path, with 1000 ms solver timeout, 8 s process
  timeout, 3 GiB virtual memory and 128 MiB stack. An initial development
  version limited to small source checks lost 62 baseline replays.
  All 62 passed with the Boolean fallback included. Report the final
  within-run comparison separately because timeouts varied between runs.

| Pinned list | Paths | SAT on both | Baseline passed | Final passed | Changed model hashes on joint SAT | Final SAT unavailable |
|---|---:|---:|---:|---:|---:|---:|
| QF_S | 200 | 108 | 54 | 76 | 18 | 33 |
| QF_SLIA | 200 | 113 | 97 | 99 | 34 | 14 |

All 151 baseline passes were retained. The 24 gains exclude
`instance06141.smt2`, which changed from parse error to SAT with no
replay. A separate serial retry on both wheels gave an unsupported nested
regex error at 1000 ms and SAT with an empty displayed model and no
replay at 3000 ms. Keep this open for timeout classification and witness
coverage. Both runs shared 146 UNSAT, 24 unknown, six parse exceptions
and two process timeouts. No SAT/UNSAT flip occurred. Model hashes cover
the displayed dictionary, including changes in omitted bindings. The
pinned study has no independent per-model validation. No training data,
held-out evaluation or human preferences follow from these results.

Validation included 71 Python tests with 200 replay properties and 200
Axeyum CLI comparisons, four native binding tests, the corrupted-proxy
Rust regression, binding and solver Clippy, Ruff, stub regeneration and
1551 mutation anchor checks. The CLI was built at `62a93a5cb`.

### Why the 47 SAT replays remain unavailable

A [separate diagnostic](../../../bench-results/solver-review-20261212/b/word-declines.json)
reran those 47 digests with the release solver linked into the wheel,
default Rust configuration and a 3000 ms timeout. Compile the embedded
probe against the same release rlib, pass each pinned path in its own
process and enforce a 12 s watchdog. The probe inspects a fresh assignment.
It cannot upgrade the evidence of the earlier Python call.

All 47 still lacked both checks. Of these, 45 took the word-only parse
path. In `parse_word_only`, the optional source table depends on the
bounded decline class. All 45 lacked that table and had zero entries in
`model_symbols`. Seven also lacked a Boolean skeleton. Of the remaining
38, a diagnostic that cleared the fallback marker **after** solving
could evaluate 31 skeletons successfully. Seven still declined. The other
two ordinary parses retained source tables but yielded no usable check.

The 31 are leads only. Keep the production guard and existing Unicode
negative control. A future change must bind the source declaration names
to exactly the displayed words, reject malformed and missing bindings,
and preserve active scope. An empty dictionary with a hidden successful
check would still leave the caller unable to inspect the witness.

The timeout-sensitive parse exception is consistent with
`source_string_route_verdict` converting an undecided ladder to `None`
and `decide_word_only` then restoring the original parse error. This
loses the distinction between budget exhaustion and unsupported syntax.
A stage-specific cause is needed before attributing any one timeout.

## A bounded parse failure could erase a command

At `9514f3ee4`, the single-query text API accepted the following input.

```smt2
(set-logic QF_S)
(declare-const x String)
(assert (= x "\u{100}"))
(assert false true)
(check-sat)
```

The bounded parser stopped at the non-byte literal. Word recovery
recognized the equality and ignored the malformed second assertion.
The answer was SAT. Inserting a well-formed false assertion before
the malformed one changed the answer to UNSAT. Both should be errors.
Even a byte-sized literal could reach recovery when the *command itself*
was unsupported. Such records must be excluded even if a witness checks
against the partial conjunction. This is an input acceptance defect.
These examples do not establish a wrong verdict on a well-formed query.

[ADR-8445](../../research/09-decisions/adr-8445-word-fallback-commands.md)
records the fix at `ebc27f46a`.

| Implementation and mode | Caller, contract and execution | Cost, evidence and decision |
|---|---|---|
| `axeyum-smtlib/src/parse.rs`, bounded | `lower_query` first uses `parse_script_bounded_inner`. Unsupported and IR errors at source depth up to 2048 can enter recovery. The ordinary command parser checks every form it reaches. | Retain the ordinary dispatcher. Both paths now reject a list in place of the logic name. The parser still treats a well-formed exit as a batch no-op. |
| Same file, source retry | `single_query_forms` selects at most one plain check. Builders consume the active prefix. `record_source_commands` must validate the entire script, including the suffix, before returning the recovered script. | One forward command scan. Check arities and request shapes. Reject unhandled commands, including objectives and definitions, instead of discarding them. Requests requiring packed terms remain explicitly unsupported. |
| Same file, declaration order | Builders collect names globally. `check_word_declarations` scans backwards with a borrowed ordered set. Only nullary String, Int, Bool and RegLan declarations have a source builder. Reuse the matcher in `regex_membership.rs`. | For d declarations and n atoms before a later declaration, O((d+n) log(d+1)) name comparisons plus the command scan. Iterative traversal uses nesting-depth storage. Duplicate declarations and potential forward references decline. This can conservatively reject local shadowing. |
| Solver, single and session | `word_recovery_cannot_drop_commands_or_malformed_assertions` exercises the parser and single, incremental and session entry points. The former baseline failed immediately on an empty assertion. | Keep the positive interleaved declaration and regex alias controls. The first attempted restriction rejected RegLan and failed four existing tests. All four pass with the shared alias parser. |

### Release command matrix

The [manifest](../../../bench-results/solver-review-20261212/b/command-manifest.json)
contains the exact probes. Build the two Python wheels as above and pass
each unpacked import root as both the Python probe argument and
`PYTHONPATH`. The baseline used the previous release wheel. Only docs
and archives changed between its code revision and `9514f3ee4`.

The [540 trials per wheel](../../../bench-results/solver-review-20261212/b/command-matrix.jsonl.gz)
crossed three literals (ASCII, U+0100, 257 bytes), SAT and contradictory
bodies, and three command positions (before the body, before the check,
after the check). Each position used 16 malformed or unsupported cases
and 14 controls. The 3000 ms solve timeout was unchanged. Each control
checks the single-result status only. It does not certify output text.

| Expected behavior | Before | After |
|---|---:|---:|
| Parse errors on 288 negative cases | 178 | 288 |
| Unexpected SAT on negative cases | 55 | 0 |
| Unexpected UNSAT on negative cases | 55 | 0 |
| Correct statuses on 252 controls | 252 | 252 |

The affected negative cases split 18 short, 46 Unicode and 46 over-cap.
Keep these synthetic cases in regression coverage only. No preference,
training or held-out claim follows. Term-level validation, declaration
scoping in ordinary sessions and full output semantics remain open.

### Parser coverage and cost

The [paired parser sweep](../../../bench-results/solver-review-20261212/b/parser-pair.jsonl.gz)
uses the two 200-path pinned string lists followed by the sorted 221
regression files. Compile the Rust probe with `rustc --edition 2024`,
the release dependencies and the corresponding wheel's SMT-LIB rlib.
Use one path per line, 128 MiB stack and no solver. Both runs produced
484 ordinary parses, 83 word recoveries and 54 errors, with zero category
changes per path. This checks classification only. Single-sweep median
word parse time rose from 393 to 718 µs while ordinary parse time also
rose from 380 to 692 µs. The concurrent workload confounds this comparison.

The [matched timing run](../../../bench-results/solver-review-20261212/b/parser-word-abba.jsonl.gz)
repeated the 83 recovered paths in the same order. Pin each process to
CPU 7. Run baseline, candidate, candidate, baseline in fresh processes,
discard one warm-up block and retain ten blocks. The probe times parsing
after file read and before script drop. All 3320 parses recovered. Across
1660 observations per build, medians were 332.925 and 333.694 µs. The
median candidate/baseline ratio of block totals was 0.994, ranging from
0.803 to 1.063. These observations do not establish a speedup or a
general overhead bound. Keep the command guard for correctness.

Validation included 404 SMT-LIB tests, 255 solver tests across
`word_first_fallback`, `smtlib`, `online_string_front_door`,
`string_route_parity` and `qf_slia_fixed_splice`, and 71 Python tests
including 200 properties and 200 comparisons to the existing Axeyum CLI.

## Declarations leaking into prior models

At `ebc27f46a`, this batch printed a value for q before its declaration.

```smt2
(declare-const p Bool)
(assert p)
(check-sat)
(get-model)
(declare-const q Bool)
(get-model)
(get-value (q))
```

The raw Boolean assignment already contained q. The model printer could
also default a missing entry. After introducing q the old result still
answered both requests. All three Python preferences exposed q even
when the check preceded its declaration. Filtering only Rust output
left all three Python failures intact because `complete_with_defaults`
restored every unassigned arena symbol.

[ADR-8446](../../research/09-decisions/adr-8446-model-declaration-order.md)
and `ab360f7e6` bind the model to its check. See the
[release probes, responses and trials](../../../bench-results/solver-review-20261212/b/session-models.json.gz).

| Implementation and mode | Caller, contract and control | Representation, cost and decision |
|---|---|---|
| `axeyum-smtlib/src/parse.rs`, ordinary parsing | `parse_command` saves old constant and function counts at declaration changes after a plain or assuming check. Consecutive declarations at one position share a record. The generated sequence constraint inserted before the first check shifts the positions. | Append-only boundaries and ordered map of late symbol IDs to ranks. O(d) space in late declarations d. No snapshot copies of all names per query. Whole-script parser registries remain available for inspection. |
| `axeyum-solver/src/smtlib.rs`, full and verdict-only sessions | `run_session` uses the check index for preference search, model filtering and rendering. A new declaration or definition invalidates the preceding query for values, model, proof and core. A fresh check restores access. | Binary search per command. If there are future constants, retain visible entries in place, O(m log(d+1)) comparisons for m bindings. Internal symbols and other model components survive. The session still clones the last result and assertion stack. |
| Same file, typed single query | Limit the raw SAT assignment, flat replay pair and named outputs to the first query. Retain no-check convenience semantics. `validate_model_requests` checks request positions in a command scan. | An earlier valid request followed by a stale one cannot be represented by one typed reply. Decline that batch. Prefer the session for individual errors. |
| `axeyum-py/src/smt.rs`, single query | Filter default completion and both name renderers. The declaration registry exposed by the parser still covers the whole input. | Completion still walks arena symbols. It skips future constants before allocating defaults. Verify replay for all three preferences. |

The two Rust probes link the solver rlib from the corresponding release
wheel build. Run `session-matrix` with one archived case per line. For
`latebench` use CPU 7, default configuration and fresh processes in old,
new, new, old order. Discard one warm-up block, keep five. Elapsed time
covers parsing, session execution and counting returned entries. The
control declares all n Booleans before n checks. The other mode alternates
one declaration and one check. Every result must be SAT. Median times in ms
use ten observations per build and cell.

| n | All first, old | All first, new | Alternating, old | Alternating, new |
|---:|---:|---:|---:|---:|
| 1 | 0.384 | 0.496 | 0.113 | 0.104 |
| 16 | 0.977 | 0.946 | 0.929 | 0.955 |
| 64 | 5.552 | 5.161 | 5.378 | 5.789 |
| 256 | 60.214 | 57.108 | 54.478 | 56.058 |

For 256 alternating checks, 65,536 reported bindings fell to 32,896,
exactly the triangular count. The early control kept 65,536. These are
entry counts, not retained bytes. Backends can still construct complete
assignments and vector capacity can survive filtering. The workload
remains quadratic in total returned entries. No speedup claim.

The fourth archived case exposes a separate issue. After a declaration
inside push, pop still permits an assertion using that name. The shared
arena outlives the assertion scope. Keep declaration lifetime open,
along with raw function interpretations, any search effect of future
symbols and full session response parity. Reject earlier traces containing
future names as training evidence.

Validation included 404 parser tests, 26 matching solver library tests,
180 tests across `smtlib`, `smtlib_session`, `word_first_fallback` and
`model_preference_2140`, four binding tests and 74 Python tests. The
new cases cover plain and assuming checks, both typed output helpers,
all preferences, definitions and fresh checks after stale requests.

## Invalid cores after bounded minimization

At `ab360f7e6` this query returned UNSAT and the singleton core `big`.

```smt2
(set-option :produce-unsat-cores true)
(set-logic QF_SLIA)
(declare-const s String)
(assert (! (= s "a") :named a))
(assert (! (= s "bb") :named b))
(assert (! (> (str.len s) 100) :named big))
(check-sat)
(get-unsat-core)
```

The conjunction is contradictory. The singleton has a model of length
101. The negative control constructs that witness with Axeyum and
checks the actual returned assignment against its assertions. The
original implementation checked the full conjunction at the string gate
and then deleted assertions using only the bounded encoding. Its final
self-check repeated the same bounded question. **Quarantine prior bounded
string core records until the selected subsets have been checked.** A
correct verdict cannot confer evidence status on its explanation.

[ADR-8447](../../research/09-decisions/adr-8447-source-core-confirmation.md)
records the change at `12dd15c07`. The
[release comparisons](../../../bench-results/solver-review-20261212/b/string-core.json.gz)
include both Rust probes, driver, input strings and raw outputs. Link the
probes with the corresponding release solver rlibs. Each query uses the
same 3000 ms timeout. Vary the strict lower bound over 13, 100, 150, 254
and the second string over b and bb. Use all six assertion orders. Every
singleton is satisfiable and any distinct pair is contradictory. Of
48 queries, 24 previously produced the invalid singleton and 24 produced
pairs. All 48 now produce pairs. These are variants of one family.

| Implementation and mode | Caller, control and representation | Cost, result and decision |
|---|---|---|
| `smtlib.rs`, `smtlib_core`, string gate active | Both the session and typed accessor confirm the whole set, each deletion and the final subset using the unbounded relaxation. An unknown seed activates only the relaxation. Unknown trials keep the candidate. | For n assertions, up to n+2 confirmations, each with up to three solves. One reusable term buffer, O(n²) copying in the worst case. Check cancellation and remaining wall time across trials. Decline on expiry. A single confirmation can still overrun the remaining time. |
| Same entry, ordinary | Delegate to `auto.rs::unsat_core` and preserve its defensive re-solve. Typed indices for unnamed entries remain supported. Session output projects onto named labels. | Unnamed assertions and assumptions stay in the background. Unknown trials can leave redundant labels. Check resource use and minimality separately. |
| `answer_get_proof` and `solve_smtlib_get_proof` | The last check index identifies its assumptions. Even a rechecked refutation using an assumption cannot answer a proof request for the permanent context. Reject before emission. | The session returns an error. The typed helper returns no proof. A later plain or empty-assumption check can authorize a proof. Typed proof and core requests now also reject stale checks. |

The assumption control uses x greater than 5 and a temporary x below 3.
Previously a proof was emitted and the session core included a synthetic
name for the temporary assumption. Now the proof request fails, the core
contains only the permanent assertion label, and the next plain check
is SAT. Making the second constraint permanent restores a proof on
both a plain check and an empty assumption check. The expired-budget
control declines core production and a fresh configuration succeeds.
All 183 tests across the four solver suites identified above passed.
The rules for proof and core output are in
[SMT-LIB 2.7 §4.2.7](https://smt-lib.org/papers/smt-lib-reference-v2.7-r2025-07-07.pdf#page=74).

## Production session versus the proposed transcript contract

The [prototype](../generated/smtlib-session-contract.md) had a stale
source marker asserting silent pop underflow and another finding that
overlooked the actual response enum. Updated the implementation findings
and regenerated the report. No invariant, fixture or expected event
changed. The reference state machine passes its 14 invariants and 20
fixtures. That run alone exercises no production solver.

The [production probe](../../../bench-results/solver-review-20261212/b/session-contract.json.gz)
contains its Rust and Python sources, contract digest, translations,
response categories and raw answers for `12dd15c07`. Compile the Rust
probe against the wheel's release solver rlib as `/tmp/axe-contract`.
The driver feeds every prefix to `solve_smtlib_session` twice. All 107
prefix responses repeated byte-for-byte on this build. A prefix includes
all previous commands, so a batch error is counted again on extensions.
The checker detects changed response prefixes. No earlier responses
changed on successful extensions.

Only 106 abstract response points exist because the prototype terminates
on exit before its final command. **62/106 matched in category and only
2/20 fixtures matched all categories** (print-success-immediate and
unsat-core-snapshot). The comparison ignores response channels, modes,
payload identity and error text. It cannot certify conformance. It
compares response counts, kind, echo text and assertion counts. Query
IDs are placeholders. Abstract checks were concretized with simple
formulas, including an extra false assertion for the changing verdict
on an otherwise identical query. Unknown uses a zero timeout. All
translations are archived.

| Fixture | Matching points | Remaining discrepancy |
|---|---:|---|
| print-success-immediate | 3/3 | Channel and mode comparison open |
| regular-channel-immediate | 2/3 | Channel option unsupported |
| get-option-command-point | 2/4 | Unsupported reads |
| default-declaration-scope | 2/7 | Missing acknowledgements and use after pop |
| global-declaration-scope | 2/7 | Unsupported option and missing acknowledgements |
| reset-assertions-default-scope | 2/5 | Name remains visible after reset |
| reset-assertions-global-scope | 2/6 | Unsupported option and missing acknowledgements |
| full-reset-epoch | 2/6 | Unsupported channel and batch rejection |
| pop-underflow-atomic | 3/4 | Error reported, later success missing |
| model-option-gate | 2/4 | Models enabled by default and info unsupported |
| ordered-multi-query-snapshots | 8/12 | Four missing acknowledgements |
| later-check-replaces-query | 6/7 | No proof for the concrete false assertion |
| proof-after-assumptions | 4/6 | Assumption option and retrieval unsupported |
| start-only-option-atomic | 2/4 | Option accepted after logic, model returned |
| unknown-enters-sat-mode | 3/4 | No inspection model on unknown |
| exit-terminates | 2/3 | Batch exit ignored |
| unsupported-is-atomic | 2/4 | Batch rejection prevents continued execution |
| assertion-snapshots | 6/7 | Assertion option unsupported |
| unsat-core-snapshot | 5/5 | Label and source identity require separate checks |
| duplicate-declaration-atomic | 2/5 | Duplicate accepted and acknowledgements missing |

Keep the typed session, verdict-only helper and direct option accessor
distinct in telemetry. In particular, an unsupported response, a batch
failure and a silent command have different effects. Do not treat a
missing model after unknown as a negative preference or fabricate an
assignment to improve transcript agreement.

### Recheck the archived sessions

Install this checkout's locked release wheel in an isolated environment.
Run from the repository root.

```sh
python3 -m unittest scripts.tests.test_solver_review_sessions
python3 scripts/solver-review-sessions.py
python3 scripts/solver-review-sessions.py --require-contract
```

The first command exercises four negative-control tests covering missing
data, drift, instability and invalid cores. The default replay exits 0 when
the pinned archives and contract match, the 107 prefixes reproduce the
required categories twice and all 48 string cores are valid. At `08d5576b6`
two global option acknowledgements changed from unsupported to success.
The checker requires both changes and preserves the other 105 categories.
The strict invocation exits 1 because 42 of 106 comparable categories
disagree with the prototype, down from 44 on the archived build. Neither mode authorizes training or
certifies arbitrary response payloads. The historical native extension SHA-256
was `1f4ffa172e10506c66b2067c4d951e56020fe420ab7009a94ced48710d68fcaa`.
Record the emitted digest when comparing another build.

### Compact scopes, retracted definitions and the array rewrite

[ADR-8449](../../research/09-decisions/adr-8449-scoped-parser-definitions.md)
covers parser state. The [scope observations](../../../bench-results/solver-review-20261212/b/scopes.json.gz)
retain the exact texts, two responses per text, expected categories and
extension hashes. Install each locked release wheel independently and run
`python3 scripts/solver-review-scopes.py`. The driver fails on incomplete
coverage, any wrong response sequence or disagreement on repeat. All
trials used the same 3,000 ms limit. No random policy was requested.

| Build | Failures / 42 | What changed |
|---|---:|---|
| `12dd15c07` | 32 | Two wrong array verdicts, 20 stale local definitions and ten extra unsupported responses for global definitions |
| `609146b52` | 10 | Array depth and parser lifetime fixed. Verdict-only tests missed the unsupported responses. |
| `08d5576b6` | 0 | Global true is now acknowledged. |
| `8549f9e4d` | 0 | Clear the first occupied level as a whole. |

The following input was UNSAT on the first build. The constant-one
array satisfies the only remaining assertion. Keeping the outer frame
by omitting the last pop makes that assertion inconsistent with the
constant-zero definition. Both controls now give the expected verdict.

```smt2
(set-logic QF_ALIA)
(declare-const a (Array Int Int))
(push 1)(push 4294967295)(pop 4294967295)
(assert (= a ((as const (Array Int Int)) 0)))
(pop 1)(assert (not (= (select a 5) 0)))(check-sat)
```

The const-array prepass saturated a u32 depth. A matching pop then
made a local equality eligible for permanent substitution. The solver
stack still had an outer level. The prepass now tracks the full sum of
command counts in u128. No frame per empty level is allocated.

The term, macro, named-term and sort tables keep the previous value for
each write above their first populated level. At that first level every
entry retires together, so writes need no key copies or undo entries.
Popping across the first level clears the table. For inner levels work
scales with reverted writes. Clearing a hash table may scan retained
capacity. A test compares 279,936 transitions across 46,656 traces
with full map snapshots. The parser matrix adds 84 scope combinations.
A malformed reference rejects the batch. Interactive recovery remains open.

### Scope cost

[Raw samples](../../../bench-results/solver-review-20261212/b/scope-cost.json.gz)
come from [the driver](../../../scripts/solver-review-scope-cost.py).
Use one fresh Python process per build in each of the six permutations
of baseline, per-write undo and whole-level clear. Sources contain 64,
256 or 1,024 Boolean definitions, an optional push/pop pair and a trivial
SAT query. Each of the 18 processes ran nine inputs, five warmups and
30 timed repetitions per input. Each observation checks the sole SAT
response. Source hashes match across builds. The table reports median
and nearest-rank p95 wall time in microseconds for 180 samples per cell.
Process CPU times are archived separately.

| Definitions | Push count | Baseline | Per-write undo | Whole-level clear |
|---:|---:|---:|---:|---:|
| 64 | 1 | 67.4 / 79.3 | 70.8 / 76.2 | 67.6 / 77.7 |
| 256 | 1 | 125.2 / 141.1 | 133.7 / 148.5 | 128.0 / 150.7 |
| 1,024 | none | 348.4 / 445.1 | 348.8 / 381.3 | 350.2 / 384.6 |
| 1,024 | 1 | 345.5 / 387.5 | 422.9 / 461.2 | 348.4 / 381.5 |
| 1,024 | 4,294,967,295 | 346.8 / 382.1 | 423.5 / 478.9 | 347.4 / 380.1 |

The corrected designs differ by the first-level optimization. The older
baseline also predates other lane changes. These are end-to-end Python
session timings on a shared host. They isolate neither allocation counts
nor pure parsing latency. The largest scoped median fell about 18% from
per-write undo. Smaller inputs have mixed tails. No general speed claim.

### Remaining scope failures and handoff

On `8549f9e4d`, prefix each of the following with `(set-logic QF_UF)` and
append `(check-sat)(get-model)`. The installed wheel returned SAT and
included the retired name in every model.

```smt2
(push 1)(declare-const q Bool)(pop 1)
(push 1)(declare-const q Bool)(pop 1)(assert q)
(declare-const q Bool)(reset-assertions)(assert q)
(push 1)(declare-fun f (Bool) Bool)(pop 1)(assert (f true))
```

Only the first input should produce a model, without q. Coordinate arena
name lookup with A and model filtering with C. Earlier queries must retain
their original IDs after a later pop and redeclaration. The current
prefix-only registry cannot represent a hole followed by another declaration.
The explicit false option is still reported unsupported. Keep all these
examples out of preference data. A batch rejection, an unsupported option,
a silent command and a checked verdict need distinct telemetry.

### Core label identity

[ADR-8450](../../research/09-decisions/adr-8450-core-label-identity.md)
and [matched observations with the Python driver](../../../bench-results/solver-review-20261212/b/core-labels.json.gz)
cover the direct helper and ordered session on the same ten QF_UF
inputs. The locked release wheels at `8549f9e4d` and `8229af1d8` used
a 3,000 ms budget and two repeats per entry point. All repeats agreed.
Mismatches fell from 14/20 to 0/20. The script checks the exception
class for rejected inputs and the ambiguity diagnostic for direct
helper collisions. Its session controls require UNSAT followed by the
expected labels.

- Duplicate labels, including equivalent quoted spelling, previously
  yielded two copies of p. Missing, repeated and list-valued attributes
  also allowed a verdict. All five cases now fail parsing at both doors.
- A valueless attribute before the label no longer hides the name. Reuse
  after pop and distinct labels remain accepted.
- A quoted `|assertion #0|` can collide with the direct helper's unnamed
  first assertion, even when deletion removes that first assertion.
  The helper declines both cases. The session only exposes actual labels
  and returns the single source name.

The attribute reader scans the annotation once per registration and
again for a top-level label. Active-name lookup uses the scoped table.
Direct core output checks the whole active name vector for collisions
with generated indices. Keep the query digest and occurrence index in
telemetry. A label alone is not a stable source ID across scopes.
Closedness remains open. On `8549f9e4d`, naming a bound occurrence of x
inside a quantifier or let allowed a later command to refer to it.

### Closed named subterms

[ADR-8451](../../research/09-decisions/adr-8451-closed-named-subterms.md)
addresses the lexical escape above. The [release matrix and driver](../../../bench-results/solver-review-20261212/b/named-closure.json.gz)
record 49 distinct scripts across the direct predecessor `8229af1d8`,
first fix `c563ed481` and compact fix `b080f93fb`. Each of six build
orders ran in fresh processes. Each script ran twice per process at
3,000 ms. Within each build every repeat agreed.

The predecessor accepted all 25 invalid captures and reported 19 SAT
and six UNSAT. Both fixes reject all 25 at parse time. All 24 legal
cases still report SAT, including a let shadowing an outer variable.
Keep these as syntax controls. They do not constitute checked SAT
training labels. The dedicated parser tests also cover nested names,
sibling scopes, a closed quantified body, macro actuals and a global
constant. Unexpanded definitions and source-only recovery remain open.

The term converter compares the annotation nesting depth of each local
reference with that of its binding. When a binding belongs to an older
annotation level it cannot escape into the script namespace. Shadowing
inside an annotation is legal. The compact version keeps a u32 beside
each term ID and checks for overflow at entry. It avoids an extra stack
per macro environment and preserves expected constant-time lookup.

The timing control has no named terms. It reads a global Boolean at each
nested let and checks the outermost and innermost bindings. Each cell is
median / nearest-rank p95 wall time in milliseconds over 90 accepted
queries, after two warmups per depth per process. Concurrent builds and
solver tests shared this host. Tail changes have mixed signs.

| Let depth | Predecessor | First fix | Compact |
|---:|---:|---:|---:|
| 1,000 | 0.424 / 0.496 | 0.425 / 0.508 | 0.422 / 0.519 |
| 2,000 | 0.879 / 0.957 | 0.926 / 1.038 | 0.881 / 0.949 |
| 4,000 | 1.810 / 2.168 | 1.881 / 2.141 | 1.843 / 2.257 |
| 8,000 | 3.811 / 4.880 | 3.950 / 4.502 | 3.821 / 4.413 |

### Checked fallback membership models

[ADR-8452](../../research/09-decisions/adr-8452-fallback-membership-witnesses.md)
and [the release runs, input hashes and drivers](../../../bench-results/solver-review-20261212/b/membership-replay.json.gz)
follow up the 47 unavailable SAT replays. The archive keys the two
extensions by SHA-256. Baseline `dd093474a` and candidate `6fccd241d`
used locked release builds. The candidate wheel predates comment and
formatting edits and the added tests.

**Three-second probe.** Repeat the 47 paths in forward and reverse order.
Each Rust worker uses the release rlibs of its wheel, a 3,000 ms solver
budget and a 12 s watchdog. Compile each embedded Rust probe with
`rustc --edition 2024 -O`, the release dependency directory and explicit
`--extern` arguments for axeyum_solver, axeyum_ir and axeyum_smtlib.
The baseline driver removes the fallback flag only after the solve as a
diagnostic. The candidate never removes it. Both probe results were
stable across order.

- 31/47 candidate results passed membership replay and 16 declined.
  All 31 had exactly one string declaration and a complete assigned
  sequence. Nine assigned the empty word. In each pass all 71 flipped
  proxy assignments failed and restoration recovered the original pass.
- For each of those 31 paths, the Python run at the same budget displayed
  exactly the Rust probe's word by source name and passed its own replay.
  Each worker checks its own solve. Cross-process agreement is additional
  evidence and cannot replace a check of the original assignment.
- The 16 remaining results include incomplete assignments and absent
  or declined skeletons. No missing word was synthesized. A fallback
  equality outside the membership fragment remains unavailable.

**One-second paired run.** Run the archived `bcompare.py` with the two
wheel trees under `before/installed` and `final/installed`, five workers,
8 s watchdogs, 3 GiB virtual memory and 128 MiB stack. Alternate build
order by input. All 400 digests matched the earlier pinned population.
No observed category changed. There were 224 SAT, 146 UNSAT, 22 unknown,
six parse exceptions and two worker timeouts per build. The timeouts
were `slog_stranger_3947_sink` and `slog_stranger_5060_sink`.

| Population | Both SAT | Prior passes retained | New passes | Still unavailable |
|---|---:|---:|---:|---:|
| QF_S | 109 | 76 | 27 | 6 |
| QF_SLIA | 115 | 99 | 3 | 13 |
| Total | 224 | 175 | 30 | 19 |

Exactly the 30 new passes changed displayed model hashes, from zero keys
to one each. All matched the three-second display hashes. Instance06141
was SAT without replay at one second on both builds. Its three-second
pass does not upgrade either earlier observation. The solve call median
on the 30 gains rose from 1.740 to 1.822 ms. Total solve-call time on
the 392 returned verdicts was 80.092 versus 80.232 seconds. These times
include construction of replay state and exclude the later explicit
check. The workers ran concurrently. No general speed claim follows.

**Implementation and trust.** The parser records the active ordered
projection only for signed membership conjuncts on declared variables.
The extra source scan is linear in commands and conjuncts with up to 32
declaration comparisons per conjunct. The solver checks each word with
a 128-element cap, then re-evaluates the regex atoms and Boolean terms
within the existing limits. Python copies the same assigned values only
after a definite check. The regression mutates a proxy, the underlying
word and its element width separately. Replay uses shared lowering and
matching semantics. Record it separately from independent proof checking.
These are development inputs with no human preference labels.

## Word search deadlines and leaf replay

**Scope and route.** Compare `f630357b7` with `d68ac35c8` on the pinned
200 QF_S and 200 QF_SLIA paths. The [raw observations and drivers](../../../bench-results/solver-review-20261212/b/word-leaf.json.gz)
include all 400 path and digest pairs, 48 Rust probes and eight repeats.
Both builds used locked release wheels, default solver settings and no
randomization. Use the embedded Python worker with the two unpacked
wheels in `before/installed` and `final/installed`. Save its JSONL as
`/tmp/b-lcmp.jsonl` and copy to `/tmp/b-mcmp.jsonl` for the probe selector.
Compile the Rust probe per revision and install it at `/tmp/b-deadline`
for each run. Keep the two probe outputs separate.

**Cost and stopping.** Sampling the online string route found repeated
normalization in word search. The arrangement leaf now expands each output
root once, retains its cells and replays each proposed assignment against
the original equalities and disequalities. Child expansions remain path
dependent. [ADR-8453](../../research/09-decisions/adr-8453-word-leaf-replay.md)
describes the temporary memory cost. Peak memory and the separate effect
of each change remain unmeasured.

At a one-second limit both `slog_stranger_3947_sink` and
`slog_stranger_5060_sink` exceeded the 16-second Rust watchdog with tracing
on and off. All four now return incomplete unknown in 1.07–1.19 seconds.
Across 1, 100, 1,000 and 3,000 ms the watchdog count fell from 10/24 to
0/24. Budget enforcement remains cooperative. The front door reports a
bounded encoding limitation on those unknowns. Keep wall overruns separate
from reported reasons. The third probe, `instance06141`, still returned
parse errors at low budgets and took over 1.7 seconds for SAT at one second.

**Paired outcomes.** Five workers alternated build order with a one-second
solver budget and eight-second watchdog. Both wheels returned 146 UNSAT
and six parse errors. SAT rose from 224 to 225, unknown from 22 to 23 and
worker timeouts fell from two to zero. The 392 common returned results took
81.08 vs 72.12 summed solve seconds with medians 15.04 vs 14.05 ms.
Shared host load and budget censoring limit interpretation. No common
model digest changed. Both wheels passed the same 206 explicit SAT replays.

**Controls and learning eligibility.** The sole unknown to SAT change,
`regex-lengths-00276-1`, returned the identical 281-character word on
all eight alternating repeats across both builds at one and three seconds.
The 275 initial ones satisfy the first star, optional groups take epsilon,
and `444`, `bb` and `g` satisfy the required groups. The length exceeds
276. A sufficient witness check rejects a bad suffix and a short word.
Python replay remains unavailable for that result. Count no robust solve
gain, checked UNSAT, preference or training approval. The strings crate
passed 175 tests, including an expired leaf and rejection of early candidates.
Python passed 76 tests, all 42 scope controls passed and all 96 command
observations were stable. The session prototype still has 42 category gaps.

### Declaration lifetime matrix

Reproduced at `cd809953a` with the locked release wheel used for the
word-leaf measurements. The [driver](../../../scripts/solver-review-declaration-scopes.py)
crosses constant and unary function declarations, pop and reset-assertions,
all three option settings, and queries with and without a reference to
the declaration. The [48 observations](../../../bench-results/solver-review-20261212/b/declaration-scopes.json)
include the native extension digest and the full responses. Both repetitions
agreed for every script.

| Option | Matched the expected session response and model |
|---|---:|
| Default | 2/8 |
| Explicit false | 0/8 |
| Explicit true | 6/8 |

Default mode accepts all four references to retired declarations. It also
prints both retired constants on queries without a reference. Its two
passes are the unreferenced function queries. In explicit true mode the
same unreferenced functions are absent from the model, even though their
referenced counterparts remain usable. Model absence alone therefore
cannot establish that a declaration was retired. Explicit false still
returns an unsupported command response. These observations identify
distinct failures in active name lookup, command handling and model
projection. They carry no training approval.

Six additional scripts request a model before and after either scope
transition. All six fail in both repeats. Changing a retired constant's
sort or a retired function's signature rejects the entire batch with
an arena declaration conflict. With a fresh second name, both queries
return SAT, but the second model prints the retired constant alongside
the live constant. The first model still contains the original binding.

The arena stores IDs in append-only tables and uses separate maps for
current name lookup. Scope exit needs to remove the active map entries
while preserving the stored IDs. The parser's prefix-count projection
also needs to accommodate a retired ID between two visible declarations.
A later declaration must receive a fresh ID even when it has the same
signature. Validate both query models after parsing the whole batch.

### Constant-array alias declaration guard

On the prior release, the constant-array rewrite returned UNSAT when
the alias was undeclared, a Boolean, an unapplied unary function, or
declared inside an already popped scope. The rewrite could erase the
original declaration and equality before type checking. It now requires
one preceding depth-zero constant declaration in the current reset
epoch, with the same textual sort as the constant-array base. This
conservative check can decline inlining for sort aliases and scoped
global declarations. Duplicate declarations also disable the rewrite.

Both front doors reject the four missing or mismatched declaration
controls. Parser tests show that pop and reset cases retain the
declaration and original equality for the forthcoming lifetime check.
Both valid declaration spellings still decide UNSAT. The 21-test
desugaring soundness suite passed. This change does not retire arena
names or repair historical model projection.

### Released-binding parity and wide string presentation

The declaration matrix went from 8/24 matches on the prior wheel to
22/24 on `e29b32f6f`. All six historical model cases now match. The two
remaining differences are omitted unused global function definitions.

The [specialized matrix](../../../bench-results/solver-review-20261212/b/specialized-scope-matrix.json.gz)
contains 27 scripts, two observations per script and three release
extensions. It retains the driver, source strings, extension digests and
full replies. Default local mode now rejects four references to retired
short or long strings. In four other cases the new model excludes the
retired declaration and the earlier model still contains it. All eight
scoped scripts with non-byte literals still decline. The unscoped
non-byte control returns SAT and declines model printing.

On `c61ed1245`, all seven long-literal cases that reach model rendering
print a string literal. Before the shared decoder, they printed a
bit-vector literal under a String sort. Narrow and wide corrupted
padding are both rejected in decoder tests. Python's release model and
source replay agree on the 32-byte control. The 77 Python tests, 271
parser integration tests, 50 Rust session tests and two corpus gates
passed locally. These are diagnostic inputs and carry no training labels.

### Unused function model completion

The final two global-mode failures came from model rendering. The
session and typed model accessors now supply typed defaults for visible
functions absent from the backend model when the active assertions
and assumptions do not reference them. The first missing function
triggers a single walk of distinct terms. A referenced function with
a missing interpretation still declines. The solver verdict and
its checked model remain unchanged.

The [release repeat](../../../bench-results/solver-review-20261212/b/declaration-scopes-complete.json.gz)
matched all 24 scope scripts and all six historical model scripts.
Every script was run twice. All 51 Rust session tests, the negative
control for a missing referenced function and all 77 Python tests
passed. See [ADR-8458](../../research/09-decisions/adr-8458-complete-unused-function-models.md).

On `055013ebe`, a fresh application of an unused function still gave
an unsupported value response after a successful model response.
Both value accessors now use the same default interpretation for
requested functions that are visible and unused by the solved query.
A nested Boolean-to-integer application agrees with the rendered
model. The evaluation uses a temporary assignment and does not add
to the solver's evidence model. Scripts without visible functions
skip the request-term traversal.

### WebAssembly scope and model parity

The shared Wasm runtime suite covers retirement, differently typed
historical models, a fresh application of an unused function and wide
packed string rendering. The original reset control now requests
global declarations explicitly.

Built `axeyum-wasm` from `83183c991` using
`cargo build --locked --release --target wasm32-unknown-unknown -p axeyum-wasm`.
Generated Node and browser bindings with the locked wasm-bindgen
version. Ran `scripts/check-wasm-runtime.cjs` against the Node module
and served `scripts/check-wasm-runtime-browser.html` against the
web module on loopback in headless Chromium. Each runtime passed
30,401 assertions, including the nine new scope and model assertions.
The [build digests and results](../../../bench-results/solver-review-20261212/b/wasm-scope.txt)
record the browser and Node versions. This covers the actual Wasm
binding and its JSON responses on those two runtimes.

### Structured unknown reasons across bindings

The [Wasm replay](../../../bench-results/solver-review-20261212/b/wasm-unknown-reasons.txt)
of `552b5b85c` passed 30,406 checks each in Node and Chromium.
Real Wasm executions exercised the timeout and incomplete reason fields.
The host binding tests serialized all seven kinds. The strict trace
reader tests verify their spelling against the Rust source.
A synthetic serialization check establishes vocabulary, while the
real runtime cases establish production behavior for two kinds.

Python SMT-LIB direct and session queries now retain the same wire
kind and raw diagnostic text. Decided results have no reason.
The existing Python detail strings and response kinds are preserved.
These fields expose observed solver classifications. They do not
convert a refusal or incomplete result into a training signal.

The release Python build passed 78 tests, including a real zero-budget
query through both interfaces and controls for SAT and command error.
The stub generator and imported-extension signature check also passed.

### Bit-vector conditional input and session parity

The earlier finite audit required a diagnostic rewrite for ten cvc5
corpus files. [ADR-8460](../../research/09-decisions/adr-8460-bvite-source-lowering.md)
admits `bvite` in the typed application parser. The one-bit condition
is compared with `#b1` and each branch must have the same bit-vector
sort. An active function declaration of that name uses its own
signature. The same parsing path feeds scoped session checks and
`get-value`. The standard writer emits `ite` for the lowered operation.

The parser and writer suite passed 275 tests. The full-feature session
suite passed 53. Controls covered both guard polarities, invalid
arity, wrong sorts, a conflicting function declaration, and a scoped
SAT/UNSAT/SAT sequence with value responses under both guards. The
parser and writer suite now runs in pre-push when the text front door
changes. See the [test and execution log](../../../bench-results/solver-review-c/joint/bvite-native/controls.log.gz).

The shipped session CLI also accepted all ten inputs and returned UNSAT
for each. Three other records in the single-result diagnostic correctly
refuse scripts with two checks. The CLI returned SAT/SAT on
`issue9043_3` and `issue9043_4`, and UNSAT/UNSAT on `issue10057`.
All 13 CLI runs exited zero. The multi-check scripts produced four
explicit `unsupported` notices for cvc5 options `:incremental` and
`:bv-solver`. Keep these session observations separate from the
single-result error count and from independent proof replay. The
[CLI archive](../../../bench-results/solver-review-c/joint/bvite-native/session-cli.json.gz)
retains every response and the matching source hashes.

### Explicit sequence containment

At `94ab608e3`, [ADR-8461](../../research/09-decisions/adr-8461-exact-explicit-sequence-containment.md)
admits containment over explicit constructors without a packed sequence
sort. The frontend flattens unit constructors and concatenations, parses
the scalar elements in the current scope, and compares consecutive
windows. A longer needle is impossible after element-sort validation.
Integer values remain exact outside the old signed packing range.
The comparison ceiling surfaces as a structured resource-limit unknown.

The packed path now checks the actual unit element sort before
encoding it. Width equality alone cannot make a Bool into a bit vector
or an Int into a Bool. The diagnostic changed for the still-unadmitted
`proj-issue708-explain` input. That source uses nested sequences,
so the reported mismatch comes from the packed representation.
The sequence-of-strings `seq.nth` input is also still outside the path.

The parser suite passed 279 tests, the solver text suite passed 109 and
the session suite passed 54. Controls checked matched and mismatched
contiguous windows over unbounded integer elements, source sorts, the
resource reason and scoped `get-value` responses. See the
[execution log](../../../bench-results/solver-review-c/joint/explicit-seq-native/controls.log.gz).

### Check-level replay for the three multi-check regressions

The [six observations](../../../bench-results/solver-review-20261212/b/per-check-replay/observations.json)
bind the original source digest, zero-based check index and standalone
query digest. The [release probe](../../../bench-results/solver-review-20261212/b/per-check-replay/probe.rs)
compares full session with verdict-only execution on the original text.
For these three assertion-only scripts, each separate evidence request
uses the original prefix through the selected check, with earlier
standalone check commands removed. The four array models and two
array refutations pass retained and fresh replay. SAT models reject
a false query and UNSAT certificates reject a true query.
The two UNSAT checks have identical assertion contexts and contribute
one additional source refutation case. The 221-input single-result
diagnostic still counts these three multi-check scripts as refusals.

A [scope and assumption control](../../../bench-results/solver-review-20261212/b/scoped-check-replay/observations.json)
holds the source script fixed across four checks. Negating the
permanent assertion via a check assumption returns UNSAT. The
following plain check returns SAT. Asserting the negation inside a
pushed scope returns UNSAT, and popping the scope restores SAT.
Full-session and verdict-only execution agree. Each isolated
active query verifies on retained and fresh replay, and all eight
cross-verdict swaps fail. This tests check identity in the diagnostic
and keeps proof API refusal rules and training eligibility separate.

### Deadline during the S-expression read

The reader polls a supplied deadline at 4,096-byte intervals, including
inside long atoms, quoted symbols, strings and comments. Untimed
callers use the same lexer with a no-op poll. All 432 SMT-LIB unit
and integration tests and one doctest passed. The [Ridecore repeat](../../../bench-results/solver-review-20261212/b/ingest-reader-deadline/observations.json)
read all 2,044,326,719 bytes, returned a structured S-expression
deadline error and exited normally under the same 8 GiB limit. The
three-second parser deadline returned after 4.43 s, including
unwinding, with 8,252,164 KiB peak RSS. Deadline spill and memory
remain open, as do entry points that pass no ingest deadline.

The benchmark CLI now accepts a separate `--parse-timeout-ms`.
The parser clock starts after the source read and generates a
`Timeout` unknown row with the existing PAR-2 penalty when the
deadline expires. The flag enters both artifact metadata and the
configuration fingerprint. A run without the flag follows the
same parser budget as the published comparisons. File I/O, corpus
hashing, proof work and solver search retain their separate budgets.

All 49 benchmark binary tests passed, including a zero parser
budget that emits an unknown row and the existing PAR-2 penalty.
On the [original Ridecore input](../../../bench-results/solver-review-20261212/b/ingest-reader-deadline/benchmark-cli.json),
with a three-second parser limit, three-second solve setting and
the original 8 GiB cap, the CLI emitted `unknown:Timeout` and exited
zero. The process took 8.32 s and peaked at 6,260,128 KiB. Wall time
includes corpus hashing, file reading and parser cleanup.

The [streamed fingerprint repeat](../../../bench-results/solver-review-20261212/b/ingest-reader-deadline/streamed-benchmark.json)
matched both hashes and the entire per-instance timeout record. The
corpus hashing buffer is now fixed-size. Overall wall time was 7.34 s
versus 8.32 s, while peak RSS was 6,329,024 KiB versus 6,260,128 KiB.
These single observations do not establish a latency or peak-memory
improvement for the full parser-dominated process. Fifty benchmark
tests passed, including a forced multi-chunk hash equivalence control.

The [cleanup comparison](../../../bench-results/solver-review-20261212/b/ingest-reader-deadline/drop-comparison.json)
retains list allocations through their owning iterators instead of
copying siblings into a widening worklist. It still dismantles
the tree iteratively. In one Ridecore ABBA block, the original
cleanup aborted once and returned a structured deadline once. Both
iterator runs returned the deadline under 8 GiB in 5.35–5.36 s wall
time. The successful original run took 5.51 s and had a lower peak
RSS than either iterator run. This reproduces a robustness difference
on the capped input but leaves general performance and memory costs open.

### Preserve unknown reasons in benchmark rows

The pinned 221-input solve archive contains 17 unknowns. Fourteen
carry `Incomplete` and three carry `Timeout`. That archive exercises
two of the seven reason variants. The Rust route serializer and the
Python and Wasm responses share `UnknownKind::wire_name`.

The benchmark now preserves the terminal reason enum through its
solve record and emits the same wire name in `unknown_kind`. Its
legacy blocker buckets use the enum instead of splitting diagnostic
prose. Parse deadlines, encoding budgets, and replay-refinement
exhaustion travel through their respective branches. The audit
carries this field when present and accepts older artifacts without
it. Process watchdogs, allocation failures, unsupported inputs and
solver errors retain separate outcomes.

The [release controls](../../../bench-results/solver-review-c/joint/small-array-source-replay/benchmark-unknown-wire-controls.json)
produced `timeout`, `node-budget` and `encoding-budget` with distinct
blocker buckets. All 50 benchmark tests and targeted Clippy passed.
The [221-input benchmark artifact](../../../bench-results/solver-review-c/joint/small-array-source-replay/benchmark-unknown-wire.json.gz)
matched the pinned text solver outcomes after grouping its 30
unsupported inputs and one operational parse error into the
text sweep's 31 error rows. All 17 unknown reasons also matched.
The parse error, on `proj-issue384-subtypes`, rejects a
`:global-declarations` option outside start mode and makes the
benchmark exit nonzero.

The [session feedback audit](../../../bench-results/solver-review-20261212/b/per-check-replay/feedback.json)
reconciles the same three benchmark refusals with all six session
checks. It verifies each source against both producing revisions
and checks its ordinal, isolated query digest and mutation result.
Grouping exact projected contexts after removing status annotations
leaves five. The two contexts published for the UNSAT fixture describe
the same assertions. The audit rejects duplicate indices, a changed
query digest, failed mutation controls and duplicate benchmark rows.
These cross-revision observations carry no route credit,
human preferences or training approval.

## Sequence length spelling in the cvc5 corpus

The packed parser accepts `str.len` on terms originating from declared sequences
in the vendored cvc5 dialect. It lowers them through the same path as `seq.len`.
It checks declaration provenance because ordinary bit-vectors can have the same
packed width. The parser regression compares both spellings and rejects a
same-width bit-vector in the same script.

With a 3-second limit, the session CLI now returns `unknown` for the original
`update-eq-unsat` input. The variants with identical replacement values and
with a zero-length base both return `sat`. The original has a length-one base,
so the two updates overwrite the sole element with distinct values. A checkable
source derivation of that contradiction remains open.

The follow-up source rule now decides the original as UNSAT and verifies the
certificate from retained and freshly parsed source. It checks the same rule
for length three and index two using the standard `seq.len` spelling. Equal
writes and out-of-bounds writes produce SAT and reject the old certificate.
The source checker also declines a disjunctive length premise, multiple checks,
and a bit-vector declaration in place of the sequence.

The full session and verdict-only APIs now use the sound source conflict at the
single active check and skip packed search. In the session, `get-proof` reports
the source route as unsupported by its Alethe output. The source certificate
remains available through the evidence API. Moving the length assertion after
the check or retracting it with `pop` yields SAT. All 55 session integration
tests passed.

The [221-input paired sweep](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-sequence-update-pairs.jsonl.gz)
at `dd2518012` changed exactly one category relative to the integrated
distributivity sweep. The update fixture moved from an error to
`unsat-unchecked`. Its four release solves took 45–171 µs under the 3-second
limit. All verdict and replay fields matched on the other 220 inputs. The run
retained 30 parser errors and 17 unknowns. The runner exits nonzero for
remaining error categories and retained all 221 blocks for audit.

The [102-source replay audit](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-sequence-update-unsat.jsonl.gz)
at the same revision verified every retained and fresh refutation and rejected
every changed-query control. All 101 prior evidence kinds, outcomes, and trust
fields matched. The new row carries an in-tree source rewrite certificate. All
76 tests in the full-feature evidence suite passed before the session change.

## Contextual empty-sequence literal

The original cvc5 `issue8148-const-mv` now returns SAT. Binary equality and
distinct comparisons resolve a bare `seq.empty` from the declaration of the
other operand. The parser compares it with the qualified lowering for
Boolean and integer sequences in one script. It also preserves a local
binding named `seq.empty` and rejects a same-width bit-vector peer.

For the original fixture and the opposite access polarity, the solver model
replays the active assertions. The packed word decodes as empty and the
out-of-bounds access supplies exactly the selected Boolean value. All 56
session integration tests passed.

The [221-input sweep at `f716629fd`](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-contextual-empty-pairs.jsonl.gz)
changed only `issue8148-const-mv`, from an error to a replayed flat SAT
model. Its four trials took 0.43–0.68 ms. The other 220 inputs matched the
sequence-update sweep in verdict and model-replay fields. This revision
records 66 flat SAT and seven source-word SAT inputs, 102 UNSAT outcomes,
29 errors, and 17 unknowns. The runner exited nonzero for the remaining
error categories and emitted all 221 blocks.

## Explicit sequence extraction compared with empty

The original `seq-eval-extract` fixture now refutes through exact lowering.
The rule checks the element sorts, then computes emptiness from the explicit
source length and the numeral start and length. The original signed token
and the standard unary-minus spelling both work. A local binding of the
signed identifier remains an ordinary index expression.

Retained and fresh evidence verify the original and the controls with a
negative start and a start beyond the end. A positive in-bounds extraction
returns SAT in the changed query and rejects the old certificate.

The [221-input extraction sweep at `ad99d4004`](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-extraction-pairs.jsonl.gz)
moved only `seq-eval-extract` from error to UNSAT. Its four solves took
56–227 µs under the 3-second limit. All 220 other verdict and model-replay
records matched. The sweep retained 28 errors and 17 unknowns.

The [103-source extraction audit](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-extraction-unsat.jsonl.gz)
verified all fresh and retained refutations and rejected every changed
query. The 102 prior evidence kinds, outcomes, and trust fields matched.

## Left-associative regular language difference

The packed compiler, empty-word check, symbolic interval matcher, and
source membership translator now accept two or more `re.diff` operands.
They subtract every later language from the first. The interval path
keeps the direct binary case and reuses its operand buffer for a wider
difference. The fixed tests exercise exclusion by each operand,
including a symbolic last operand on both empty and nonempty words.

The original difference fixture verifies against retained and freshly
parsed source. Its changed last exclusion leaves the empty word admitted,
returns SAT, and rejects the original evidence. An empty subject with a
left-associated difference uses the exact nullable comparison directly.
The SMT-LIB crate tests and targeted Clippy passed.

The [221-input regex difference sweep](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-regex-difference-pairs.jsonl.gz)
at `0c03f0d10` resolved only the original difference fixture. The four
trials took 70–270 µs under a 3-second limit. The other 220 inputs retained
their verdicts and model replay outcomes, with 27 errors and 17 unknowns.
The [104-source replay audit](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-regex-difference-unsat.jsonl.gz)
verified retained and fresh evidence, rejected all changed queries, and
matched the prior 103 evidence kinds and trust fields.

## ASCII case conversion and reversal

The original `to_upper_12` and `issue8926-sygus-inst` inputs return SAT.
Their solver witnesses satisfy the independently replayed original
source assertions. The packed tests cover empty and full words,
non-ASCII bytes, case boundaries, reversal order, and zero padding.
The source evaluator preserves a code point above the packed byte
alphabet when replaying a case conversion and reversal.

Packed conversion uses one pass over the bytes. Reversal reverses the
slot order and shifts by the padding length in bits. Both operators
record the operand's length in the unbounded length abstraction.

The [221-input case-and-reversal sweep](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-string-case-pairs.jsonl.gz)
at `512a649b4` moved only the two original fixtures from errors to SAT
with flat model replay. The four case-conversion trials took 1.36–3.79 ms
and the four reversal trials took 2.37–5.06 ms. The other 219 inputs
retained their verdict and replay results, with 25 errors and 17 unknowns.
The [104-source replay audit](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-string-case-unsat.jsonl.gz)
verified all prior refutations, rejected changed sources, and preserved
evidence kinds and trust fields.

## Regex search with a starting index

The two original regex-index fixtures now decide. The start-bound
contradiction passes retained and fresh source replay. Relaxing the
upper bound permits a match at the start, and allowing `-1` permits a
failed search. Both changed queries return SAT and reject the original
certificate.

The second fixture returns SAT and the packed witness replays. An
independent check on the decoded word reduces the original assertions
to equality between the tests `r = "T"` and `r` starts with `1`.
Both searches return `-1`: one has a negative start and the other has
an empty language. The latter validates the total replacement operands
without allocating its unused output. The parser suite and Clippy pass.

The [221-input regex-search sweep](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-regex-index-pairs.jsonl.gz)
at `b4416e77a` moved the two original errors to one UNSAT and one
SAT with flat model replay. The start-bound input took 16.9–18.3 ms and
the SAT input took 6.8–12.3 ms under a 3-second limit. The other 219
inputs kept their verdict and replay results. The sweep retained 23
errors and 17 unknowns.

The [105-source regex-search replay audit](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-regex-index-unsat.jsonl.gz)
verified all fresh and retained refutations and rejected every changed
query. The new report carries source rewrite evidence. All 104 prior
evidence kinds, outcomes, and trust fields matched.

## Fixed match schedules in replacement

Literal subjects and needles now admit variable replacements. The
parser finds each nonoverlapping match on the original word, then
concatenates untouched spans and the replacement. Tests check deletion,
an empty needle, nonoverlap and the distinction between replacing once
and repeatedly matching newly inserted text. The independent source
evaluator supports the same operation over code points.

For a regex that requires a whole-word match and replaces the subject
with itself, the parser uses the exact word identity. Both the packed
capacity check on growing replacements and the existing treatment of
empty regex matches continue to apply to other shapes.

The original literal-pattern fixture returns SAT with replacement
`"r"`, and its model passes packed and source replay. The original
regex self-replacement fixture returns UNSAT and passes retained and
fresh source replay. Replacing the whole word with a different
literal yields SAT and rejects the original certificate.

The [221-input replacement sweep](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-replacement-pairs.jsonl.gz)
at `d8c618f2a` moved only the two original replacement inputs from
errors to decided results. The SAT case took 11.0–12.2 ms across four
trials and the UNSAT case took 0.94–1.34 ms. The other 219 verdict and
replay records matched. The sweep retained 21 errors and 17 unknowns.

## Symbolic Unicode code-point conversion

The decimal observer of `str.from_code` now lowers directly to integer
arithmetic for any code point. The packed conversion admits symbolic
inputs under an assertion-local representability guard. Invalid code
points still produce empty strings. Valid code points from 256 through
`0x2FFFF` require a source route or an undecided result when they cannot
be represented. The guard-free abstraction continues to decide whether
a packed refutation transfers. A one-slot replacement with a literal
needle uses one equality and a selection between the two output words.

The [106-source replacement replay audit](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-replacement-unsat.jsonl.gz)
passed on every retained and fresh refutation and rejected every changed
query. All 105 earlier evidence kinds, outcomes and trust fields matched.

Both original code-point fixtures return SAT. The numeric witness
selects a code point from 48 through 57 and yields that digit's
integer value. The string witness passes packed replay and independent
source replay, including its digit-language membership. The guard
control remains undecided when the only model requires U+012C and
returns SAT after popping the guarded assertion. An empty result with
a source lower bound of 128 has a model only beyond `0x2FFFF`; the
recorded packed witness satisfies that condition.

The [221-input Unicode sweep](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-unicode-pairs.jsonl.gz)
at `5ed82b129` recovered only the two code-point cases. The numeric
fixture took 0.22–0.53 ms and the string fixture 10.2–13.7 ms across
their four trials. All 219 other verdict and replay records matched.
The sweep retained 19 errors and 17 unknowns.

The [Unicode replay audit](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-unicode-unsat.jsonl.gz)
verified all 106 prior refutations and rejected each changed-query
control. All evidence kinds and trust fields matched.

## Nested Boolean singleton suffixes

The typed source rule needs a length-one premise and two incompatible
singleton suffix claims for the same subject. It checks the nesting
depth and the opposite Boolean leaf values before binding the evidence.
A typed source contradiction can decide the original query after the
packed parser declines its declaration, without building nested packed
values. The source rule declines the empty, missing, disjunctive and
multi-check length controls.

The original nested suffix case now returns UNSAT in the session and
evidence APIs. Retained and fresh source replay verify the refutation.
The parser rejects the certificate when the element sorts differ. A
supported shallow sequence with a length-zero common suffix returns
SAT. The deadline-aware evidence parser now uses the same source
fallback as the normal parser, with deadline checks around recovery.

The [221-input nested suffix sweep](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-nested-suffix-pairs.jsonl.gz)
at `fb6a1109d` changed only the original nested suffix fixture from an
error to UNSAT. Its four trials took 14–101 µs and all 220 other
inputs matched their prior solve and replay outcomes. The run retained
18 errors and 17 unknowns.

The [107-source nested suffix replay audit](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-nested-suffix-unsat.jsonl.gz)
verified every retained and fresh refutation and rejected every changed
query. It exited nonzero because the Alethe emitter returned a packed-view
error for the source-only suffix case. The other 106 controls passed.
All 81 tests in the full-feature evidence suite passed at the suffix revision.

## Reading after a sequence self-update

The original `update-eq` case now returns UNSAT over its declared
opaque sort. A singleton update that writes the element already at
that index preserves the whole sequence, including when the update
index is out of bounds. Applying the same read to equal sequences
therefore cannot distinguish them. Session and evidence entry points
use the checked source fallback without a packed element encoding.

Retained and fresh replay check both source conjuncts. The checker
declines different read or write indices, mismatched sort declarations,
and multiple checks. A changed write on a supported Boolean sequence
returns SAT.

The Alethe API now returns an absent proof for both source-only cases.
The evidence API continues to verify the source certificates. This
corrects the proof-availability result surfaced by the preceding audit.

The [221-input self-update sweep](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-self-update-pairs.jsonl.gz)
at `9247606d4` changed only `update-eq` from error to UNSAT. All 220
other inputs matched their earlier verdict and replay fields. The
[Alethe and source replay audit](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-self-update-unsat.jsonl.gz)
verified all 108 retained and fresh refutations, rejected all 108
changed-query controls, and recorded Alethe as absent for both the
nested suffix and the opaque self-update. The 107 earlier evidence
kinds, replay outcomes, and trust fields match.

## Reading an explicit singleton at source

The original `seqa-model-unsound-dd` query equates an application of an
uninterpreted function to a singleton of an integer sequence. The source
certificate verifies a conflicting read at index zero, including the
original expression one minus the length of the same sequence. Retained,
fresh, and incremental checks pass. Changing the index, changing the
sequence referenced by the length, changing the function signature, or
removing the equality declines the certificate. A Boolean singleton
with an out-of-bounds read has a satisfiable control.

The [exact singleton-read sweep](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-singleton-read-pairs.jsonl.gz)
at `bdff00d8b` changed only the original singleton-read fixture, from
error to UNSAT. All 220 other verdict and replay fields match. The
[109-source replay audit](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-singleton-read-unsat.jsonl.gz)
verified retained and fresh source evidence and rejected changed queries
for all 109 cases. The 108 prior subjects kept their evidence kinds,
Alethe availability, replay outcomes and trust fields. The full-feature
evidence suite passed all 83 tests.

## Sequence prefixes through singleton elements

The original `proj-issue559-unit-inj` fixture uses a sequence of
strings and an outer sequence whose elements are themselves sequences.
An asserted prefix between two explicit singletons equates their
elements. Once the elements are equal, a prefix between them holds
in either direction. In the original input the positive prefix appears
as a Boolean inside a singleton suffix assertion. The checker requires
that the suffix of the singleton proposition be the singleton true
and that the contradictory prefix use those same two elements.

The typed source fallback handles this refutation without encoding
the strings or nested sequences. It validates the declared element
sorts and checks each premise in the active conjunction.

The [221-input singleton-prefix sweep](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-singleton-prefix-pairs.jsonl.gz)
at `99d97d762` changes only the original fixture from error to
UNSAT. The 220 other inputs match on all four verdict and replay
observations. The added refutation verifies on the retained
and fresh source, and the changed proposition is rejected.

## Replay a retained length-route assignment

The focused length route control `(= (str.len x) 20)` returns a
concrete sequence whose length exceeds the packed model's bound.
It now replays its original expression from the returned assignment.
The mixed control binds an integer to 19 and checks that the string
length equals the integer plus one. A changed integer or word length
fails replay, and an ill-typed value makes replay unavailable.

The source evaluator reads the retained String and Int values, checks
the active original assertions, and never invokes the solver for
replay. Python keeps the source expressions and witness, so it can
release the bounded arena. The benchmark measures this check in
the source replay interval.

The rebuilt Python module passed 47 SMT tests. The 28 CLI
differential cases were skipped because no matching CLI executable
was configured. The run used the test module without the shared
configuration, whose optional Hypothesis dependency was unavailable.
The over-cap parse control now exercises the current word-only
fallback and requires its flat view to be unavailable.

### Finite-set element sorts before packed lowering

At published revision `b9afe7998`, the pinned release front door
returned SAT with passing flat replay in all four trials for two
ill-sorted scripts. The first declares `ints : Set Int` and
`flags : Set Bool`, then asserts `(= ints flags)`. The second
declares `ints : Set Int` and asserts `(set.member true ints)`.
The valid control `(set.member 1 ints)` also returns SAT and
replays. All three use `QF_UFLIAFS` and a three-second budget.

`prepare_forms` calls `desugar_sets` before typed term construction.
That pass assigns one bit-vector width to the modeled set expressions
and rewrites membership using the literal's bit index. The later IR
checker and flat replay see bit-vectors, so they cannot reject either
source sort mismatch. This is an input-contract defect and a
source-replay coverage gap.

A source-sort check needs to validate set-valued operands and members
before the rewrite, with the same declaration and binding scope as
term conversion. Regression controls need both malformed assertions
and valid scripts using separate element sorts, including scoped
declarations. Treat these observations as diagnostics rather than
positive source-level solver feedback.

The same pinned binary returns SAT with passing flat replay for
`(assert (>= (set.card s) 3))` when `s` has sort `(Set Bool)`
or `(Set (_ BitVec 1))`. Both element domains contain exactly two
values, so these are well-sorted false SAT results. The `(Set Bool)`
control with lower bound two returns SAT. Each case agreed across all
four three-second trials.

The cardinality lowering's slack-universe argument assumes enough
distinct elements to realize the bit positions. Bool and one-bit BV
violate that assumption. A repair must account for the owning
element domain before encoding. Finite domains need a bit layout or
constraints that prevent phantom elements, and infinite domains need
the existing conservative witness bound. Keep the source sort
through aliases and scopes, and require source-level replay before
crediting the affected route.

The pinned release binary also returns UNSAT in all four trials for
two integer sets with `|a| = 5 * |b|` and `|b| = 3`. The source
is satisfiable, for example with `a = {0, ..., 14}` and
`b = {0, 1, 2}`. The multiplier-two control returns SAT and passes
flat replay in all four trials. In the first script the syntax sum is
eight, three cardinality occurrences add three, and the margin is
two, so the modeled universe has 13 slots. The source requires 15.

This is the converse failure of the same lowering. The sum of source
numerals does not bound cardinality when arithmetic relates several
counts. A replacement can allocate counts to membership patterns
over the set variables. Named values contribute their own
membership bits. Each unnamed pattern contributes a nonnegative
integer count, finite element domains constrain the total, and
`set.card` sums the patterns admitted by its operand. That leaves
the original cardinality arithmetic intact. Admission and model
lifting must bound the potentially exponential pattern count
and check each witness against the original sorts and formulas.
Use the two-point domains and both multiplier controls to distinguish
over-allocation, under-allocation and a confirmed source decision.

The interim admission guard declines cardinalities outside a direct binary
comparison with a nonnegative integer literal. Both multiplier scripts now
return an unsupported diagnostic before packing. Direct literal comparisons
continue through the parser. The full SMT-LIB suite passed 447 tests and one
doctest, and strict all-target Clippy passed. Typed domain realization and exact
coupled arithmetic remain open.

The finite-domain defect also affects scripts without `set.card`. At
`b9afe7998`, declare five constants of sort `(Set Bool)` and assert
`(distinct s1 s2 s3 s4 s5)` under `QF_UFLIAFS`. The source is UNSAT
because Bool has exactly four subsets. The pinned release binary
(`c35492969da7cac04af67cf19de5227f4806b1fe704b933974527f0275a46182`)
returned SAT with flat replay in all 16 three-second observations.
The four-constant control also returned SAT with flat replay in all
16 observations. Neither script had source replay.

The pointwise route also needs exact finite-domain realization. The
anonymous slots used to witness disequality or failed inclusion must
come from the remaining source elements after reserving named values.
A guard placed only on cardinality comparisons leaves false SAT
decisions available in this fragment. Retain the four- and five-set
controls alongside the cardinality bounds when validating the repair.

Witness sizing also misses scoped names over an infinite element sort.
On the same pinned release, declare five `(Set Int)` constants. The
direct five-way `distinct` assertion returns SAT with flat replay in
all four three-second trials. Binding the same constants to `a`, `b`,
`c`, `d`, and `e` in one simultaneous `let`, then asserting
`(distinct a b c d e)` inside its body, returns false UNSAT in all
four trials. Five distinct singleton integer sets give a source model.

The witness estimator recognizes the declaration names and set
operators but skips the local binding names. It budgets only the two
margin slots for the latter script, which can represent at most four
different sets. Correct admission needs to resolve operands in scope
before counting witnesses. Keep the direct and let-bound fixtures as
a paired regression, since inlining a well-typed let should preserve
the verdict.

The interim witness estimator now includes names introduced by
simultaneous lets and recognizes conditionals, annotations and array
selections as potentially set-valued. Both direct and let-bound
controls allocate ten witness slots plus two margin slots. The scan
keeps a conservative set of names, so unrelated comparisons can
increase the width or hit the existing 128-bit cap. Typed admission
must still distinguish element domains, aliases and shadowed names.

The full-feature parsing and solving suite passed all 22 verdict
tests, including the direct and let-bound SAT controls. The 449 SMT-LIB
tests, doctest and strict parser Clippy also passed.

The first exact finite-domain route assigns two slots to a homogeneous,
explicit Bool or one-bit BV set fragment. The slots represent the two
actual source values even when the formula names neither value. The
route skips witness widening, so five distinct sets and cardinality
three are UNSAT in both domains. Four distinct sets and cardinality
two remain satisfiable. The recognized syntax excludes operations
that could construct an ordinary source bit-vector with the same
width as the encoding. The route declines mismatched element literals
within that fragment. General source-sort validation, source-model
replay, mixed domains, aliases and wider finite domains remain open.

All 24 full-feature verdict tests, 449 SMT-LIB tests, one doctest and
strict parser Clippy passed with the exact route enabled.

The same exact encoding now covers homogeneous BV element widths
one through seven. Each canonical literal indexes the slot for its
unsigned value. The parser still declines this route if the script
can construct a non-set bit-vector of the packed set width.
The BV2 controls require cardinality four to be SAT and cardinality
five to be UNSAT. Binary and indexed spellings of a named element
share the same slot, while an element of the wrong width is refused.
The full-feature verdict suite passed all 25 tests. The SMT-LIB
suite passed 449 tests and the doctest, and strict parser Clippy passed.

Packed set operators now impose their encoding width before consuming
a set operand. An extract by itself could accept a word that was too
narrow or wide for the set representation. Membership, subset,
difference, union, intersection and both popcount forms now reject the
wrong-width controls. Same-width source terms still require a source
sort check. All 26 full-feature verdict tests, 449 SMT-LIB tests, one
doctest and strict parser Clippy passed.

The pre-lowering validator now preserves known source sorts for
direct declared constants, zero-argument functions, and qualified
empty sets in assertions. It follows simple sort aliases and the
parser's declaration scopes. Mixed declared set equalities, mixed
subset operands, scalar words used as sets, and mismatched member
literals are rejected before their source sorts disappear. A control
uses Bool and Int sets independently, and a scoped control redeclares
a name with a different element sort after pop. The validator skips
binder bodies and does not yet infer sorts for general compound
expressions. This closes the direct reproductions while leaving full
source elaboration and model validation open.
All 27 full-feature verdict tests, 449 SMT-LIB tests, the doctest and
strict parser Clippy passed.

The source-sort check now walks simultaneous let and explicitly
typed quantifier bodies. Each let RHS is visited and resolved in the
enclosing scope. The body sees all the new bindings, and validation
restores the enclosing sorts when it exits. Known mixed-sort let and
quantifier controls are rejected. A valid shadowing control uses
the original integer set in a sibling RHS and the Boolean set under
the shadowed name in the body. General compound result inference and
pattern bindings remain open.
All 28 full-feature verdict tests, 449 SMT-LIB tests, one doctest
and strict parser Clippy passed.

The source validator now summarizes compound terms after visiting
their operands. It carries known element sorts through union,
intersection, difference, singleton literals, conditionals,
annotations and let results. It records a let body's sort before
restoring the outer scope. Bare numeric singleton literals retain
contextual typing for Real sets. General function applications,
array selections and pattern matches still need source elaboration.
All 29 full-feature verdict tests, 449 SMT-LIB tests, one doctest
and strict parser Clippy passed.

The exact small-domain route also recognizes zero-argument
`declare-fun` and simultaneous `let`. The scanner inspects the
binding values and body and preserves its check for ordinary
bit-vectors that could overlap the packed width. Boolean-set
controls through both forms confirm the bounds of two members
and four distinct subsets.
All 30 full-feature verdict tests, 449 SMT-LIB tests, one doctest
and strict parser Clippy passed.

The [six per-check replay records at 951cd1917](../../../bench-results/solver-review-c/joint/small-array-source-replay/session-proof-per-check-observations.json)
reproduce four SAT and two UNSAT verdicts. Full session and
verdict-only output match. Retained and fresh replay verify all six
against their active assertion prefixes. The
[feedback join](../../../bench-results/solver-review-c/joint/small-array-source-replay/session-proof-per-check-feedback.json)
checks both changed-query outcomes for each record and identifies
five distinct contexts. Ten mutation controls reject forged query
digests or replay results. No record grants a training preference.

The [locked Python wheel audit](../../../bench-results/solver-review-c/joint/small-array-source-replay/python-current-session-audit.json.gz)
checks 107 stable prefixes and 48 string cores. Since the two
archive option acknowledgements changed, three prefixes now report
batch errors for discarded declarations after pop or reset assertions.
The expected archive delta records those three responses explicitly.
The strict prototype comparison still exits 1 with 42 category gaps.
The Python session also preserves UNSAT through a proof timeout and
returns a proof on a later request.

The [Wasm finite-set receipt](../../../bench-results/solver-review-c/joint/small-array-source-replay/wasm-finite-set-enumeration-runtime.json)
records 2,520 comparisons with an independent explicit set model for
Bool and two-bit BV elements. Membership, union, intersection,
difference, subset and cardinality comparisons in both operand orders
match every expected verdict. The shared suites pass 32,931 checks in
Node and Chromium. Chromium passes 430 local playground checks.

[ADR-8501](../../research/09-decisions/adr-8501-acknowledge-successful-session-scope-changes.md)
addresses eight silent scope transitions in the Python contract
cohort. The native session gate passes 58 tests. The new control
completes a push and pop, rejects a second pop, then confirms the
active assertions before and after reset. It also disables
print-success and exercises all three scope commands again.

The [scope acknowledgement receipt](../../../bench-results/solver-review-c/joint/small-array-source-replay/session-scope-acks-runtime.json)
binds the f99feadcb wheel and Wasm bundle. The 107-prefix Python
comparison and all 48 string-core controls pass. Strict comparison
still exits 1, with 34 prototype category gaps versus 42 before.
Node and Chromium each pass 32,933 runtime checks. The local
playground passes 430.

### Command-point option reads

[ADR-8502](../../research/09-decisions/adr-8502-read-session-options-at-the-command-point.md)
records get-option in the session command stream. It exposes the current
five Boolean flags, effective timeout, and effective model preference.
The CLI prints the value. Python returns an option response with the
requested key as its sole list item and the value as text. Wasm returns
an option response with separate key and value fields.

All 59 native session tests pass, including a timeout ceiling control and
an unknown key. The rebuilt Python audit checks 107 prefixes and 48
string cores. Two historical unsupported responses now return the active
produce-models values. Strict comparison exits 1 with 32 category gaps.

The [option replay receipt](../../../bench-results/solver-review-c/joint/small-array-source-replay/session-option-runtime.json)
records the wheel and Wasm digests plus the 32 remaining fixture gaps.
Node and Chromium each pass 32,934 runtime checks on the same Wasm
binary. The local playground passes 430 checks.

The Python audit now emits the fixture and command index for each
archive delta and each remaining prototype gap. Gap records include the
command text and both response categories. On the verified option wheel
it reproduces all 32 gap records from the receipt and enumerates all 15
accepted archive deltas. Strict mode returns the same report with exit
status 1. The report keeps training approval false.

### Source acknowledgements through array lowering

[ADR-8503](../../research/09-decisions/adr-8503-keep-source-acknowledgements-through-array-lowering.md)
covers acknowledgements for typed assertions and newly registered
constant and function declarations. It preserves response positions
when constant-array substitution eliminates a declaration and equality.
The native test places echoes between those commands and verifies the
unchanged refutation. All 60 native session tests pass.

The first Python audit after the parser change checked 107 prefixes and
48 string cores. Eleven acknowledgement gaps closed, leaving 21.
The Python response adapter subsequently reused one constructor for
text-only payloads to address the workspace Clippy length gate.
The [release receipt](../../../bench-results/solver-review-c/joint/small-array-source-replay/session-source-ack-runtime.json) records the final wheel and Wasm binary. Node and Chromium each pass 32,935 runtime checks. The local playground passes 430 checks. All 60 native session tests and targeted all-feature Clippy pass at the receipt revision.

### Constant-array substitution and lexical binders

The option and acknowledgement release wheel reproduced two wrong
verdicts when a let shadowed the free constant in an array definition.
Axeyum returned UNSAT for an array read that equals the outer constant,
and SAT when the read was required to equal the shadowing value.
Renaming the let variable gives SAT. Wrapping the definition in a
conjunction bypasses substitution and produces the expected verdicts
for both values. The outer equality and constant array semantics fix
the expected read to zero in both source forms.

[ADR-8504](../../research/09-decisions/adr-8504-retain-array-aliases-under-lexical-binders.md)
retains aliases mentioned inside a binder for the typed route. All
61 native session tests pass, including both previously reversed
verdicts and the fresh-name control. The guard is conservative and can
also send capture-free uses through the typed route.

The [paired runtime receipt](../../../bench-results/solver-review-c/joint/small-array-source-replay/constant-array-binder-runtime.json)
records both wrong verdicts and their corrections, the fresh-name
control and two controls that bypass substitution. The two wheels
return the same response categories on all eight tracked SMT-LIB
files containing literal constant-array syntax. The Python contract
still has 21 gaps across 107 prefixes, and 48 string-core controls
pass. Node and Chromium each pass 32,936 checks and the playground
passes 430.

### Array operand validation before reduction

The release binder-fix wheel returned SAT on four malformed source
queries whose constant-array reductions erased an index, a value sort,
or an array sort. [ADR-8505](../../research/09-decisions/adr-8505-check-array-operands-before-source-reduction.md)
requires the existing typed lowering to accept source operands before
the rewrite runs. A failed check leaves the forms intact for the
usual parse failure or fallback. All 303 parser integration tests and
61 native session tests pass. The parser and session-parser regression
also rejects an unused alias whose defining value is undeclared.

The [paired runtime receipt](../../../bench-results/solver-review-c/joint/small-array-source-replay/constant-array-source-types-runtime.json)
records four corrected parse errors and a well-typed SAT control. The
eight tracked constant-array inputs retain their response categories.
The Python audit still has 21 contract gaps, and all 48 string-core
controls pass. Node and Chromium each pass 32,937 runtime checks,
and the playground passes 430.

In an eight-batch paired Python parse repeat, median process CPU time
for the four non-BV array inputs rises from 13.09 to 23.41 microseconds
per call. The four native BV inputs move from 10.77 to 11.15
microseconds, and one non-array control moves from 3.41 to 3.57.
These are ingest measurements on the pinned inputs. The extra pass
has a measurable cost on the path it protects.

The array preflight now stops after typed command lowering. The
execution parse alone builds source route summaries and contributes
assertion, symbol and sort totals to ingest telemetry. A regression
checks that one parsed script contributes its final lowered counts
once even when array validation uses a second arena. All 304 parser
integration tests pass.

The [three-build comparison](../../../bench-results/solver-review-c/joint/small-array-source-replay/constant-array-validation-cost.json)
confirms the four parse errors, the well-typed SAT control, and the
unchanged response categories on eight tracked inputs. It also records
61 native session tests, targeted Clippy, 32,937 checks in each Wasm
runtime and 430 playground checks.

Across twelve interleaved batches, median parse CPU per call for four
non-BV inputs was 7.27 microseconds in the original rewrite, 12.52
with full typed preflight and 11.65 with command-only preflight.
The native BV group measured 6.07, 6.21 and 6.17 microseconds,
respectively. The non-array control measured 1.70, 1.79 and 1.75.
These are matched measurements of the Python parse entry point on
the fixed inputs. The command-only preflight recovers some of the
validation overhead in the affected group.
