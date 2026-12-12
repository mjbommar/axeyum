# Solver review C — evidence, quantified search and telemetry

**Open, 2026-12-12.** Scope follows [the lane guide](solver-review-lanes.md)
and the [seven required fields](solver-review-checklist.md). This is the
`review/solver-evidence` worktree. The starting point is the tenth
[ABBA archive](../../../bench-results/solver-review-20261212/literals.jsonl.gz)
at `20c0cbec1`. Its 88 unchecked UNSAT paths have 88 distinct source hashes.
These are inspected examples. No preference, reward, theorem or new status in
the fact ledger follows from a successful replay.

**Result through `592bc8ba5`.** [The final sweep](../../../bench-results/solver-review-c/joint/final/families.tsv)
preserved 73/88 timed source checks. Two additional offline checks, one
manual array truth table and eight induction subgoals are separate evidence
classes. No contradictory verdict was observed. The final joint decision
run failed its stability gate on `bug615`. One untimed Lean export still
exceeds 120 s. All 18 quantified names have now been exercised across the
regression archive and focused controls.

## Reproduction and subjects

Run from the repository root. Each evidence command builds the locked release
example with default features plus `full`, reads the validated 221-block
archive, checks source bytes, then starts a fresh process per path and mode.
Workers clear AXEYUM environment overrides, use default deterministic policies
without a seed override, and receive input on stdin. No external oracle runs.
The script selects the single active query with one-shot assumptions. Each row
records the input path and hash, archive hash, code revision, executable hash,
outcome and clocks in ns. Match rows by path and digest. A fresh run measures
availability on that source. It cannot validate a missing historical artifact.

```sh
python3 scripts/solver-review-evidence.py > /tmp/unsat.jsonl
python3 scripts/solver-review-evidence.py --clausal > /tmp/clausal.jsonl
python3 scripts/solver-review-quantified.py bench-results/solver-review-20261212/literals.jsonl.gz > /tmp/quantified.tsv
python3 -m unittest discover -s scripts/tests -p 'test_solver_review*.py'
python3 scripts/tests/test-route-trace-reader.py
python3 scripts/solver-review-inventory.py > /tmp/inventory.tsv
```

The solver parameter is 3 s. The first sweep and direct clausal sweep used
60 s watchdogs. The revised sweep used 90 s and an 8 GiB address-space limit
per process. These limits have different scopes.
Generation, serialization and checker work can exceed the solver parameter.
A watchdog expiry loses the whole worker result and fails the diagnostic.
An explicit absence passes the protocol check but contributes zero verified
answers. The scripts retain error and timeout rows. Runs shared the host with
other builds, so timings describe these calls only.

## Replay defects

* **Array replay panicked on five changed subjects.** In `5372dd6d2`'s probe
  against solver `d66540f51`, the certificate for
  [bug637](../../../corpus/regression/cvc5/qf_abv/cvc5__cli__regress0__arrays__bug637.delta.smt2)
  cited assertion 10. Parsing `(assert true)(check-sat)` produced one term.
  `check_array_axiom_evidence` called `assertion_states_disequality` before
  validating the index. The new `array_axiom_rejects_an_unrelated_smaller_script`
  test failed with an out-of-bounds panic. Commit `f5af35925` checks all three
  IDs before any lookup. In-range collisions still require the actual premise
  and schema, or the original recognizer on residual cases. The new test
  requires retained and fresh verification and an explicit rejection.
* **Two LRA certificates failed against their own input.** On
  [simple-lra](../../../corpus/regression/cvc5/qf_lra/cvc5__cli__regress0__simple-lra.smt2)
  and [ite-lift](../../../corpus/regression/cvc5/qf_lra/cvc5__cli__regress0__arith__ite-lift.smt2),
  the first proposition in the evidence route was 3 and 4 respectively.
  Direct LRA production allocated 2 and 3. The Boolean skeleton IDs agreed.
  The declined DL scan had already declared its zero vertex. Retained replay
  passed and fresh replay failed. `32bfcbae0` isolates speculative scans after
  numeric admission and adopts their arena on success, preserving the Farkas
  variable map. This costs an extra sort walk and one arena clone on admitted
  numeric queries. `declined_difference_logic_does_not_shift_lra_certificate_symbols`
  failed before and passed after. Keep the exact proposition and literal checks.

* **Search order leaked into arithmetic replay.** In
  [named-expr-use](../../../corpus/regression/cvc5/qf_lia/cvc5__cli__regress0__named-expr-use.smt2)
  the negative premise had ID 35 in production and 31 on replay. A second
  reproducer forced two real atoms true with bounds at −1 and contradicted
  their conjunction. Both passed on retained arenas and failed fresh.
  `207c4f73e` and `e1b02b30c` intern negative literals in abstraction order
  before optional lemmas in the certificate path and on replay. See
  `arithmetic_lemmas_replay_independently_of_search_allocation_order`.
  One extra term per atom bounds this overhead. Search-only calls are unchanged.

## Coverage and resource failures

The [first sweep](../../../bench-results/solver-review-c/before.jsonl)
at `5ec7417b0` includes the array bounds and DL fixes. Of 88 paths,
71 returned certificates, 70 passed fresh, 15 lacked certificates and
two report workers expired. One proof worker expired and one aborted.
Eight additional protocol failures came from requiring the wrong reason
when there was no faithful arena. The revised reader requires an explicit
`UnfaithfulSubject` on these sources and a separate no-certificate reason
on a faithful replacement. None of these outcomes counts as verified.

The [repeat](../../../bench-results/solver-review-c/unsat.jsonl) at
`a7082e65e` yielded **73/88 verified** on retained and reparsed inputs.
Replacing each subject with `(assert true)(check-sat)` failed all 73 checks.
There were zero worker failures, timeouts or Unknown results. Eight string
or sequence inputs lacked a faithful arena. Three arrays and four induction
inputs returned bare UNSAT. [Family counts](../../../bench-results/solver-review-c/families.tsv)
are reproducible with
`python3 scripts/solver-review-evidence-summary.py bench-results/solver-review-c`.
The validator checks exact subjects and hashes against the archive, requires
a single build per sweep and recomputes the controls before aggregating.

Nineteen of the 73 also exported Alethe. Fourteen passed both readers and
five only the arithmetic reader. Removing all assumptions left zero accepted
proofs. This checks internal derivation and premise dependence. The export
test alone does not bind the assumptions to the input. Of the 73, four
disclose uncertified BitBlast and three uncertified Fpa2Bv, with one overlap.
An empty step list gives no assurance about undisclosed dependencies.

* The 65-bit `extract-mult-leading-bit` report reached 75,211,184 KiB RSS
  around 54 s. I constrained the separate proof process manually to 8 GiB
  and it aborted. Avoid repeating the old run without a process limit.
  Expanded shift-add trees duplicate operands. Commit `64e5bb3ea` projects
  each fold before construction on both sides. At width eight, variable
  operands yield 77,256 nodes. At nine, 370,285 exceed the new 100,000 cap.
  The limit covers one fold. Other trees and command copies remain exposed.
* The 32-bit `bv-term-small-rw-228` worker was in LRAT `rup_hints` five
  seconds into an execution with a 3 s solver limit. Commit `0c092ef21`
  threads a cooperative deadline through search and elaboration. Timed
  evidence reserves half the remaining time for clausal fallback. Both
  cases now yield checked DRAT in 2.90 ms and 1.714 s respectively, with
  no Alethe export. These are single production observations with changed
  limits. [ADR-8444](../../research/09-decisions/adr-8444-evidence-replay-budgets.md)
  records the tradeoff.
* Scan time remains outside production. `unsat_empty_interval` and
  `unsat_sum_conflict` took 40.23 s and 38.09 s just to classify. Track
  this separately from checking and enforce an outer limit on callers.

## Direct bit-vector proofs

At `f24a22d11` all **33/33** QF_BV files in the 88 yielded direct clausal
proofs. [Per-file controls](../../../bench-results/solver-review-c/clausal.jsonl)
include regenerated DIMACS equality, valid LRAT, changed assertions, empty
DRAT beside intact LRAT and empty LRAT beside intact DRAT. All 99 negative
checks returned false. Median production was 47,837 ns and median source
recheck was 12,276 ns. Maxima were 6,390,723 and 2,970,818 ns. A two-byte
DRAT can suffice for unit propagation. It still needs the correct CNF.

## Quantified attribution

The [18-label census](../../../bench-results/solver-review-c/quantified.tsv)
uses both traced calls per block. Path counts deduplicate repeated attempts.
The final column sums recorded segments, including repeated attempts. The
costliest attempt is taken over the whole trail with the last maximum winning
ties. Of 17 search routes and the timeout marker, 14 labels occurred. Only
induction (eight trials) and Skolem handoff (two) were final quantified
deciders. Neither was the most expensive attempt on any trial. E-graph
instantiation was the most expensive on 12 trials, with 22 declines. The
four absent labels are checked fast paths, Fourier-Motzkin, valid universal
and vacuous universal. A zero counts recorded attempts only.

`auto.rs::settle_quant_rung` retains Unknown as terminal only for a decider
owning all constructs. One-directional searches and incomplete ownership
decline. `checked_uf_finder` checks candidate models on the original assertions.
`lift_quantified_handoff` invokes ground model lifting for uninterpreted sorts.
The cost of a residual dispatch remains observable when its decision is
demoted. `RouteTrace::decided_by` describes the last recorded decision even
on a partial snapshot (ADR-2101). The aggregate reader rejects partial inputs
by default. The ABBA validator requires complete schema 3 traces, matching
verdicts and aligned replay outcomes. A timeout, declined search or valid
subquery alone supplies no source label.

## Trust and reconstruction

The [ledger](../../research/08-planning/trust-ledger.md) maps all 15 IDs to
21 route declarations. Five IDs have only certified routes, six are partial,
and four have no certified route. The declaration and flag tests check
membership, producer names and grades. They cannot prove the independence
of a checker. For example, enumeration reuses the evaluator. The residual
array congruence and BTOR cases compare a rerun of the recognizer.

`ProofFragment::lean_module_content` and
`every_fragment_content_class_is_pinned_by_name` partition all 65 variants
into 29 structural attestations, 35 theory reconstructions and one unsupported
case. A structural module assumes a proposition and its negation. A theory
classification alone proves neither emission nor admission. The narrow/wide
BV control exercises the classifier boundary. No axiom footprint is inferred
from these totals. Kernel admission, transitive footprint and fact validation
remain distinct checks.

### Residual checks and ledger boundary

The [supplemental probe](../../../bench-results/solver-review-c/residuals.md)
and [transcript](../../../bench-results/solver-review-c/residuals.txt) cover
all seven faithful bare inputs. Removing the solver deadline enables offline
array elimination for `issue8274` and `issue9518_2`. Both verify on the
source, reject the changed script and reject the empty assertion slice in
direct elimination replay. `issue5925` still has no artifact. Thus **75/88**
have a positive source check in at least one mode. This total mixes budgets.

Each of four successful natural induction searches discharged a base with
three assertions and a step with six. All eight ArithDpll checks verified
and rejected empty premises. Lean export reported ArithDpll, a structural
attestation. There is no checked enclosing induction inference here. A false
base stops immediately. A false step stops after a successful base. Neither
negative control inherits UNSAT. Separately, the quantified instance set
checker reconstructs ground instances from the scoped bindings, remaps
witnesses and requires a new ground UNSAT. Tests cover altered bindings,
scope, insufficient instances and fresh arenas. That path trusts ground
dispatch and cannot certify an induction rule.

[Kernel output and command hashes](../../../bench-results/solver-review-c/kernel.txt)
at `040cf91ff` show 1,263 Nat theorems and 372 derived Int declarations.
All have empty footprints. The larger integer environment includes imports
and reports 1,650/1,650 axiom-free. AxReal has 30 trusted declarations and
38/68 axiom-free theorems. The ledger validator checked 2,971 facts with
zero errors and zero missing dependency edges, including 2,586 kernel-lean
facts of which 2,584 are axiom-free. One CAS obligation is non-discriminating.
Validation of metadata alone cannot turn a replay into a new kernel theorem.

## Implementation and mode record

Unless marked otherwise, these calls are in `crates/axeyum-solver/src`,
with the locked release build, inputs, controls and limits above. The rows
describe exercised branches. They leave unmeasured branches open.

| Identity and reachability | Contract | Algorithm and representation | Control flow | Results and evidence | Tests and measurements | Decision |
|---|---|---|---|---|---|---|
| `evidence.rs` via `review_evidence report`, retained | Active SMT-LIB query, faithful arena required | Keep parsed script and handles alive through replay | One solver call, check returned view, decline missing subject | Reuses producer allocation state | 73 verified, eight unfaithful, seven bare | Keep for low overhead, require fresh control to detect hidden state |
| Same producer, `check_smtlib_outcome` | Reparse active source with assumptions | New arena and source lookup per check | Reject invalid indices before dereference | Premise or recognizer check per variant | 73 fresh successes and 73 changed failures | Gate arena independence on both arithmetic regressions and bug637 |
| `certify.rs` enumeration via QF_BV evidence | Finite Bool/BV within 20 input bits | Evaluate up to 2^bits assignments, shared evaluator | First witness ends exhaustion, decline over bound | Replay enumerates again | 29 term-level reports across all families | Retain bounded route, count evaluator trust |
| `qfbv_alethe.rs` via timed evidence | Signed/unsigned less-than or equality over supported BV terms and negations | DAG traversal, expanded bit trees, Tseitin, LRAT resolution | Half remaining time, unsupported or interrupted attempts allow clausal fallback | Only completed proofs eligible | Two costly cases recovered, multiplier boundary tests | Keep cap and deadline, measure aggregate allocations next |
| `smtlib.rs` via `review_evidence proof` | Exportable conjunction, engine-specific fragment | Serialize then parse command list, check with plain and arithmetic rules | Full deadline for timed BV, no DRAT export fallback | Local derivation check | 19 present, 69 absent, 19 damaged rejected | Preserve absence, audit assumption binding separately |
| Direct `review_clausal` at `f24a22d11` | QF_BV conjunction | Regenerate CNF, retain both proof streams, proof size depends on search | Fresh process, 60 s watchdog | Check DRAT and LRAT independently of each other's presence | 33 positives, 99 negatives | Useful alternative when expansion dominates, retain bit-blast trust |
| Offline `certify_array_elim_unsat` | Reducible QF_ABV | Reduce reads, regenerate reduced problem on replay | Untimed solver, 120 s outer cap | Source and direct checks | Two of three additional arrays | Preserve separate budget class, investigate issue5925 |
| `prove_by_nat_induction` via callback | Recognized guarded Nat property | Clone arena per residual, two ground calls plus proof work | Stop on failed base or step, 3 s per solve | Source decision, residual evidence only | Four successes and two refusals | Need a checker for source-to-obligation mapping |
| `route_trace.rs` to quantified census at `20c0cbec1` | Complete matched schema 3 traces | Ordered attempts, linear scan and per-route path sets | Validate first, reject partial blocks | Final decision and maximum segment independent | 442 traced calls, 14/18 labels seen | Keep raw attempts and exclude partial or conflicting evidence |

## Remaining review and handoffs

The [combined record](solver-review-record.md) retains the seven-field
denominators. Inventory at `040cf91ff` matched 27 crates, 2,355 Rust files,
45 registered labels, at least 36 further literals and 37 pinned lists with
7,400 rows and 7,383 distinct paths. Matching every spelling gives no
additional fully reviewed files. The 15 trust IDs and 65 fragments have
classification coverage only. Four quantified labels were unseen in that archive. Full
producer and consumer audits for result, reason, rejection and budget
variants remain open, as do unpinned populations, import and machine evidence,
and exhaustive per-checker mutations beyond the exercised subjects.

B can reproduce the eight source gaps by filtering `fresh` for
`UnfaithfulSubject` in the repeat file. A can compare both expensive BV
paths against the clausal rows by digest. Keep these diagnostics separate
from paired decision runs. The integrated comparison below records
per-family gains, losses, disagreements, latency, PAR-2, memory and coverage
on common budgets. The 88 selected paths give no unbiased performance
estimate, held-out policy result or human preferences. Group related inputs
before splitting and require replay and rollback controls before policy use.

## Integrated controls

The reviewed boundary combines A at `c1c1deb4a`, B at `e4f5adbdf` and C
at `8ed39e5c8`. Other work on those branches continues independently.
The integrated revision `ee75bd092` includes 2,356 files in 27 crates.
The additional path is A's `tests/finite_review.rs`. The first integration
gate caught its missing registration. `dd7c98191` adds it to pre-push.
The 12 release suites ran 144 tests, with one ignored measurement. This
includes route agreement, evidence, finite review, Fpa2Bv, quantified ground
sessions, rung refusal, quantified and ordinary traces, both ledger suites,
word fallback and XOR fallback. The [integrated family counts](../../../bench-results/solver-review-c/joint/families.tsv)
match the original repeat. Direct DRAT/LRAT and replay checks still passed.
The full-feature solver unit gate previously missed the pathological refusal
counter once with a 5 s deadline. The case passed in isolation and the
full unit sweep passed at four threads. No threshold was lowered.

* **XOR handoff.** `pure_gauss_xor_unsat_certificate_for_query` starts
  from unprocessed Tseitin clauses. `UnsatProof::recheck_for_source`
  first tries exact DIMACS. A DRAT-only subset must be nonempty with the
  same variable count. The checker sorts the literals in each clause and
  removes matching cores from a set while scanning the original clauses.
  Duplicates do not affect entailment. Only full inclusion permits DRAT
  checking, without rerunning Gaussian elimination. Interleaved XOR search
  remains a trust hole. The five-symbol parity chain passed, removing the
  last equation failed, and the satisfiable control produced no certificate.
  The CNF library ran 150 filtered Alethe, DRAT and LRAT tests.
* **Last array.** The [issue5925 control](../../../bench-results/solver-review-c/bool-array.md)
  compares 128 evaluated assertion values with a direct truth table. Of
  32 assignments zero satisfy the source. Omitting assertions in order
  leaves 4, 1, 2 and 2 models. This manual enumeration leaves the public
  evidence count at 75. The other eight source gaps require word or
  sequence semantics. The missing rules involve containment of a substring
  of a required literal, replacement at a constant position, absent
  patterns, replacement by the original word, empty replacements,
  negative indexing, decimal range and ground sequence replacement.

### Reconstruction after integration

Using the locked release example's libraries, the
[emitter probe](../../../scripts/solver-review-reconstruct.py) checks a
true replacement in a cloned arena before requesting the original module.
It reads the artifact class, compares the declaration and retains byte
length and SHA-256. Two isolated workers use an 8 GiB address-space limit
and 120 s watchdog each. Run
`python3 scripts/solver-review-reconstruct.py bench-results/solver-review-c/joint`.
A timeout or crash deliberately gives a nonzero exit.

The [first run](../../../bench-results/solver-review-c/joint/modules-before.jsonl)
at `ee75bd092` exhausted memory on the 65-bit product. Lowering first
replaces the product with additions, bypassing the direct multiplier
guard. `c5b683572` charges 2w²(w−1) operand projections per distinct
multiplier before lowering. The producer and source-prefix checker both
decline over 100,000. Twenty QF_BV Alethe unit tests passed, including
the shared-versus-distinct controls and refusal before arena mutation.

The [repeat](../../../bench-results/solver-review-c/joint/modules.jsonl)
changed only that error into a decline. The 32-bit nested addition still
timed out in the untimed exporter. Of 88 sources, 15 had no faithful arena,
13 declined, one timed out, 45 emitted structural modules and 14 emitted
theory modules. All 59 output hashes matched across runs. The structural
outputs had only 12 distinct hashes, the theory outputs 14. The 15 skipped
include seven with source evidence outside this module interface.
`extract-concat` was rejected for a self-refuting hypothesis and
`extract-extract` failed a CNF introduction check. Do not treat these
refusals as successful reconstruction. No external Lean acceptance or
admission to the theorem library is claimed.

The LRA scan builds and discards a trial term in
`lra_farkas_reconstruction_certifies`, checking inferred type against
False. The module route then rebuilds it. On `unsat_empty_interval`
the integrated scan took 60.44 s against 0.285 ms production. A future
combined classification and emission API could preserve the checked
term without changing the pure scanner's return type.

### Paired decisions and memory

The [session and evidence comparison](../../../bench-results/solver-review-c/joint/sessions.tsv)
at `3993261be` retained all baseline decisions on 221 paths, with 57 flat
and seven source-word SAT replays, 88 unchecked UNSAT, 55 errors and 14
Unknown. The [first](../../../bench-results/solver-review-c/joint/stack-1.jsonl.gz)
and [second](../../../bench-results/solver-review-c/joint/stack-2.jsonl.gz)
integrated runs at `ee75bd092` both failed validation. On `bug615` the
off/on/on/off sequence was SAT/Unknown/Unknown/Unknown, then
Unknown/Unknown/SAT/SAT. Each SAT replay passed. Exclude both blocks from
positive labels. Keeping these failed archives prevents a stable repeat
from hiding the disagreement.

The [next complete comparison](../../../bench-results/solver-review-c/joint/stack-3.tsv)
at `c5b683572` had zero gains, one loss (`bug615` Unknown in every call)
and zero SAT versus UNSAT conflicts. There were 55 errors and 15 Unknown.
Mean trace-off PAR-2 moved from 1,911.48 to 1,955.21 ms. Off/on p95 was
993.24/993.59 ms. Mean paired on minus off was +1.45 ms. A separate repeat
peaked at 83,788 KiB per process. These observations include host contention
and repeated warm calls. They cannot identify a causal slowdown.
[Across the complete archives](../../../bench-results/solver-review-c/joint/joint-feedback.json)
221 paths represent 220 digests. Seven digests changed attempt sequence.

Reproduce from the repository root with the archived files below. Use
`sessions` in place of `stack-3` for the earlier comparison. Each locked
release `route_pairs` process takes one input, four calls, a 3 s solver
parameter and 60 s watchdog. Four workers use the default seed and policy
with AXEYUM overrides cleared. Compare path and digest on these single-query
files. Gains and losses count changes in decision availability. PAR-2
counts solve time for decisions including unchecked UNSAT and 6 s for
every error or Unknown. Percentiles use nearest ranks across both calls
in each arm. Peak RSS uses Linux GNU time on a separately validated repeat.

```sh
d=bench-results/solver-review-c/joint
a=bench-results/solver-review-20261212/literals.jsonl.gz
python3 scripts/solver-review-joint.py "$a" "$d/stack-3.jsonl.gz" "$d/stack-3-rss.jsonl.gz" | diff -u "$d/stack-3.tsv" -
python3 scripts/solver-review-feedback.py "$a" "$d/sessions.jsonl.gz" "$d/stack-3.jsonl.gz" | diff -u "$d/joint-feedback.json" -
```

To collect again, run `python3 scripts/solver-review-pairs.py` to JSONL
and retain the exit code. The 55 error rows cause a nonzero exit even in
complete comparisons. Compress with `gzip -n`. The memory command
`python3 scripts/solver-review-joint.py ARCHIVE.jsonl.gz` requires the same
revision and binary. It checks all four outcomes before accepting the peak.

### Latest joint revision and quantified controls

`592bc8ba5` includes the subsequent B declaration and core checks through
`971c13dcc` plus C's arithmetic replay change. Its
[fourth run](../../../bench-results/solver-review-c/joint/stack-4.jsonl.gz)
again failed the block validator on `bug615`, with Unknown/SAT/SAT/SAT.
In a separate [budget control](../../../bench-results/solver-review-c/joint/bug615.json)
at 300, 3,000 and 8,000 ms, all four shortest calls were Unknown and
all eight longer calls were SAT with source replay. Use the locked release
`route_pairs` example with that path and those three arguments, AXEYUM
variables cleared. Keep this input out of positive labels. The instability
occurs with tracing both enabled and disabled.

Eight small [additional scripts](../../../bench-results/solver-review-c/quantified/)
exercise all four previously absent quantified labels as final deciders.
This raises observed coverage across the two populations to 18/18 names.
The [before](../../../bench-results/solver-review-c/quantified/before.jsonl.gz)
at `c5b683572` and [after](../../../bench-results/solver-review-c/quantified/after.jsonl.gz)
at `592bc8ba5` use the same four-call order, 3 s solver limit and default
policy. Run `python3 scripts/solver-review-quant-controls.py` and
`python3 scripts/solver-review-quant-replay.py` separately. The first
requires an exact deciding route in both traced calls. The second requests
evidence, checks retained and fresh subjects, then tries true and false
replacements. The [reports](../../../bench-results/solver-review-c/quantified/replay.jsonl)
preserve both results. A SAT model legitimately satisfies true. All five
models reject false. All three UNSAT checks reject both replacements.

Before `bd221d038`, the five SAT models failed source replay. Ordinary
evaluation refuses Int and Real binder domains and the fallback required
an integer witness for a different quantifier polarity. Ground
satisfiability did not yield a checked source. The new fallback checks
the model without dispatch, specializing only free coefficients. Arithmetic
failure, a missing value or an unsupported shape gives no positive credit.
All 20 SAT calls now replay. The 400 ordered real ray pairs matched direct
evaluation at all induced cells. [ADR-8448](../../research/09-decisions/adr-8448-arithmetic-universal-model-replay.md)
specifies the limits and the stricter-than-necessary test over integers.

| Identity and reachability | Contract | Algorithm and representation | Control flow | Results and evidence | Tests and measurements | Decision |
|---|---|---|---|---|---|---|
| `auto.rs` checked fast path | Recognized quantified special cases | Several searches share one label, including canonicalization and Boolean and BV model finders | After Boolean skeleton, before Skolem rewrite, poll after declines | Closed universal counterexample | `fast` refutes equality with bitwise complement | Keep finer engine attribution open |
| `quant_valid_universal.rs` via auto | Top-level universal with QF body | Fresh constant, refute negation, one nested dispatch per candidate | Drop only on refutation, residual inherits remaining time | Model checked with original binder | `valid`, `trichotomy`, `square` | Preserve source check even for empty residuals |
| `quant_vacuous_universal.rs` via auto | Int or Real binder cancels in every relevant atom | Affine atom analysis and capture-free zero substitution | Skip nested or inconclusive cases, dispatch resulting QF problem | SAT replay or instance set refutation | `vacuous` and `vacuous-negative` | Never validate only the chosen zero instance |
| `quant_fourier_motzkin.rs` real elimination | One real binder and supported linear atoms | Negate, distribute to DNF, combine each lower and upper pair, worst exponential DNF | Direct contradiction or dispatch residual under remaining deadline | Closed counterexample or free-value model | `fm` and `fm-residual` | Keep integer relaxation separate |
| `quant_sat_cert.rs` via `check_model_with_assignment` | One arithmetic binder, comparison or two rays, nonnegative square | Bounded affine tree walk with checked rationals and ordered coefficient maps | After certificate and evaluator paths, at most 4,096 occurrences, depth below 128 | Truth for every binder value, no new search | Changed values, strict endpoints, nested scope and matched cells | Accept sufficient coverage only, decline on gaps |

### Import, machine evidence and additional inputs

The [fragment table](../../../bench-results/solver-review-c/joint/fragments.tsv)
joins every declared class to scans and emissions. Rebuild it with
`python3 scripts/solver-review-fragments.py bench-results/solver-review-c/joint`.
Only 17 of 65 names emitted anything in these trials. An emission need
not create a fact. The summary validates metadata and coverage, while
reconstructing the actual term requires running the emitter.

At `592bc8ba5` the following default-feature tests ran with Cargo's locked
debug profile. The seven import suites passed 46 tests. Both skipped
composition controls passed separately. Machine evidence passed 21 tests
in 12 integration targets. Its two empty unit targets contribute nothing.

```sh
cargo test --locked -p axeyum-lean-import --test wire_mutation_corpus --test imported_fact_evidence --test checked_theorem_receipt --test imported_composition_footprint --test declaration_identity --test lean4export_v31 --test checked_interchange_credited_roots -- --test-threads=2
cargo test --locked -p axeyum-lean-import --test imported_composition_footprint -- --ignored --test-threads=1
cargo test --locked -p axeyum-machine-evidence --tests -- --test-threads=2
```

| Identity and reachability | Contract | Algorithm and representation | Control flow | Results and evidence | Tests and measurements | Decision |
|---|---|---|---|---|---|---|
| `lean-import/src/lib.rs::import_ndjson` | Official 3.1.0 stream | Staged kernel and identity tables grow with admitted declarations | Default limits 16 MiB per line, two million records. Publish only after complete read | Kernel admission, stream length unauthenticated | 226 deterministic mutations. All 64 proper complete-record prefixes of the fixture can publish | Pin whole bytes for fact credit |
| `imported_fact_evidence` and composition tests | Pinned declaration and environment | Reimport, look up declaration, render type, traverse dependencies | Compare digest before admission and footprint after | All seven imported rows checked, exporter remains trusted | Includes Init-only and Mathlib composition | Separate authorship from checking |
| `machine-evidence/src/a0_minimality.rs` | Six instructions, width eight, cost through two | Enumerate 1 + 6 + 36 sequences, reduce by behavior | Check package and recompute all strata | Four minimum-cost candidates, all 256 witness results pinned | Omitted instruction and changed witness rejected | Claim only within enumerated language |
| `machine-evidence/src/symbolic_memory.rs` | Eight widths from 8 to 64 in steps of eight | Rebuild frame query and array elimination, compare DIMACS and congruence counts | Require schema, source hash, canonical order and all widths | DRAT and LRAT both required, partial store replay separate | Damaged proof and changed byte controls | Retain lowering trust and recomputation cost |

The [extra input census](../../../bench-results/solver-review-c/joint/extra.json)
at this revision found 443 tracked SMT-LIB paths outside `corpus/`. Of these,
437 parsed as typed, three had syntax errors in saved ground probes and
three were unsupported. The 431 distinct content hashes have no overlap
with the 1,117 hashes among 1,235 tracked corpus paths. This gives 1,678
tracked paths and 1,548 hashes. The earlier 8,618-input union uses the
tracked corpus plus external lists. Do not add the two totals. The new
scan did not read held-out external populations. The 76 tracked `.cnf`
paths are separate. The [raw census](../../../bench-results/solver-review-c/joint/extra.jsonl.gz)
uses the locked release input inventory with two workers, a 12 s watchdog,
3 GiB address-space and 128 MiB stack limits. Run
`python3 scripts/solver-review-additional-inputs.py` to collect or pass the
compressed file as the sole argument to check hashes and summarize.

### Direction of verdict changes in repeated diagnostics

The feedback audit now retains the verdict set for each observation of
an exceptional digest. A gain requires only unresolved outcomes in the
first archive and one consistent decision in the last. Loss reverses
that test. A mixed verdict across duplicate source paths suppresses
either directional claim. Any SAT/UNSAT conflict, including in an
intermediate archive, takes precedence. The synthetic controls cover
gain, loss, mixed duplicates and intermediate contradiction.
An unchecked UNSAT can be counted as a decision, so these counts do
not imply evidence coverage, robustness or eligibility for training.
