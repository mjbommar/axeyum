# ADR-2160: the rules IR types dates, durations, and money, lowers them exactly to QF_LIA, and answers `unknown` where the model is partial

Status: proposed
Date: 2026-11-26
Index-summary: Rules IR v2 (`scripts/rules_ir.py`, schema `axeyum.rules-ir/v2`): Date (day number from 1970-01-01), Duration with a unit, Money (cents), Year, and exact rationals; calendar operators lowered exactly to QF_LIA by piecewise tables over a declared bounded range (rejected, never approximated, when unbounded); no implicit unit conversion and a literal gate that requires the lifted unit; Kleene three-valued rules with declared `gaps`/`needs` and a known/value dual rail in SMT, so a partial model yields a definite/possible obligation pair and never a certified wrong answer; code gates for exception reachability, unused choices/parameters/gaps, and time-limit rules (`deadline_met` must read and compare time; `time_limited` names that rule); semantic gates (vacuity, `depends_on`, input sensitivity, exception effect) settled by an evaluate() witness or by the solver's checked `unsat`, never by sampling; one assert per top-level conjunct. v1 packs (CFAA) compile byte-identically.

## Context

A sibling project had an LLM pipeline encode 40 sections of 2 U.S.C. into a
Bool/Int IR. Blind auditors found 180 of 901 outcomes defective, 45 of them
high severity (`axeyum-legal-data`, `docs/logs/TITLE-2-LOG.md` entries 25-29,
`experiments/0003-title2/review/audit.json`). The dominant cause was arithmetic
the IR could not state, so encoders substituted a partial condition and still
returned true or false: 90 added to a YYYYMMDD integer as "90 days later"
(2 U.S.C. 1151: a 47-day notice passes), a period in seconds compared with a
limit in hours (288j: one hour "exceeds" ten hours), a deadline tested only as
"after the fiscal-year close" (357: a FY2024 report filed in 2029 is timely),
"equals the limit" true for any amount (6314), a 2.5 percent maximum that
accepts any amount (4579), a period in microseconds against limits in days
(4725). The structural defects were exceptions attached to one of the outcomes
they qualify, choices declared and never read (which silently settles the
question the choice exists to leave open), and deadline duties whose rule never
reads a date.

`scripts/rules_ir.py` (the provision-keyed compiler behind the CFAA pack) had
the same expressive limits. The rules-as-code roadmap already lists "model the
§ 1030(g) limitations period as date arithmetic". This ADR records how the
compiler now states time and money, what `unknown` means end to end, and which
defects are caught by code.

## Decision

**A rule file opts into schema `axeyum.rules-ir/v2`, which adds typed sorts
whose every operator lowers exactly to QF_LIA with the same semantics in
`evaluate()`, three-valued results with an explicit gap ledger, and structural
gates; a v1 file compiles exactly as before.** The surface is specified in
[`docs/rules-as-code/typed-ir.md`](../../rules-as-code/typed-ir.md).

### 1. Sorts and their lowering

| sort | value written as | lowered to an SMT Int |
|---|---|---|
| `Date` | `"2024-10-15"` | day number from 1970-01-01, proleptic Gregorian |
| `Duration` + unit (`seconds` `minutes` `hours` `days` `weeks` `months` `years`) | `"3600 seconds"` | count of that unit |
| `Money` | `"$1234.56"` | integer cents |
| `Year` | `2025` | the year number |
| `Exact:<base>` (internal) | n/a | numerator over a literal positive denominator |

- A YYYYMMDD integer for a Date, or a bare integer for Money or a Duration, is
  a parse error, not a value.
- **Month arithmetic** is calendar months with end-of-month clamping (Jan 31 +
  1 month = Feb 29 in 2024, Feb 28 in 2023; `add_years` is 12 months, so Feb 29
  + 1 year = Feb 28). `fiscal_year_of`, `year_of`, `fiscal_year_start/end`,
  `date_in_year`, and `next_date_after` are likewise functions of one bounded
  integer. All of them lower by one mechanism: enumerate the argument's range,
  cut it into maximal runs on which the function is constant or a constant
  shift, and emit one guarded equation per run on a fresh Int. The range comes
  from interval inference over declared `domain`s; an unbounded or over-wide
  (more than 400 years) argument is a compile error that names the operator and
  asks for a domain. Nothing is approximated.
- **Fiscal years** are named for the calendar year in which they end (FY2025 =
  2024-10-01..2025-09-30); the start month is a literal parameter, default 10.
- **Rationals and rounding.** `percent_of` and `scale` without a rounding mode
  produce an exact rational. It can be compared (by cross-multiplying literal
  denominators), added, scaled, and rounded, but it cannot be a rule's sort.
  Rounding is explicit: `floor`, `ceil`, `half_up` (floor(v + 1/2): ties toward
  +infinity), and `round_up_multiple` / `round_down_multiple` by a stated step.
  Each lowers to one fresh Int bounded by two linear inequalities.
- **No Int-valued `ite` in emitted terms.** Non-Bool case splits, `max`, and
  `min` become a fresh Int with guarded equations, the shape the checked
  lazy-arithmetic refutation covers (the reason v1's `lift_int` exists).
- A product of two non-literal terms is rejected ("nonlinear"); the encoder
  must use an `unknown` gap instead.

### 2. Units

There is no implicit conversion. Comparisons, `+`, `-`, `min`, `max`, `ite`
branches, and `sum` require one sort and one unit; `to_unit` converts a fixed
unit only to a finer one (exact multiplication), and months/years never convert
to days. A Date cannot be added to or compared with a number. The v2 literal
gate extends v1's: every literal must be a quantity the lift states in that
provision **with the same kind and unit** (a `(days 10)` where the text says
"ten hours", or a bare `5000` where it says "$5,000", is an error that names the
predicate and the form to write), and a literal compared with a variable must
use the comparator the text states. Literals indexing a choice's readings are
exempt and range-checked instead.

### 3. Unknown is a first-class result

- A pack declares `gaps` (capabilities the model lacks, with the reason).
  `(unknown GAP SORT)` is a leaf whose value is unknown. A Bool rule may be
  `partial` with mode `necessary` (expression false = definitely false, else
  unknown) or `sufficient` (true = definitely true, else unknown).
- **A rule's `needs` must equal the set of gaps it can reach** (its leaves,
  its own `partial` gap, and its dependencies' needs). A rule downstream of a
  partial rule is therefore visibly partial; a partial rule cannot be mistaken
  for a complete one, and `needs` cannot be declared for decoration.
- `evaluate()` uses Kleene's strong three-valued logic and returns the
  `UNKNOWN` sentinel, which raises if coerced to a Python bool, so a caller
  cannot read `unknown` as `false`. Arithmetic and comparisons over an unknown
  operand are unknown; an `ite` on an unknown condition is unknown.
- In SMT every rule that can be unknown is two definitions, `P__known` and
  `P`, built by the same Kleene rules (for `and`: known when all operands are
  known or some operand is known false). An obligation whose goal is complete
  is one file, as in v1. An obligation whose goal can be unknown is a pair:
  `<id>.definite.smt2` asserts `(and G__known G)` (emitted as one assert per
  top-level conjunct, §5) and `<id>.possible.smt2` asserts `(or (not G__known) G)`. definite `sat` is a definite yes; possible
  `unsat` is a definite no; definite `unsat` with possible `sat` is `unknown`,
  and an obligation may record `expected: "unknown"`.
- Soundness: Kleene's connectives are monotone in the information order, so a
  value they call known holds in every completion of the gaps. A certified
  answer from the pair therefore never depends on how a gap is resolved. Kleene
  is conservative (`P or not P` is unknown), never wrong.

### 4. Structural gates (each fails compilation and names the predicate)

- (a) An `exception` (a Bool helper rule, fact, or flag plus the outcomes it
  `qualifies`) must be **reached** by every predicate it lists, directly or
  through other rules, and §4.1 requires it to be able to change each one. A
  predicate that references the helper directly must be listed or lie on the
  route from a listed predicate to the helper; any other reader is an error
  ("references exception X but the exception does not list it").
- (b) Every `choice` must be read by some predicate or carry an `out_of_scope`
  reason (a used choice may not carry one); the same holds for every constant
  (parameter) and every declared gap.
- (c) Time limits. `"deadline_met": true` marks a Bool rule that decides
  whether a time limit is met; it must reach a Date or Duration input and order
  Date or Duration values (itself or in a rule it reads). `"time_limited": "R"`
  marks a duty owed under a time limit that rule `R` checks; `R` must be another
  predicate passing the `deadline_met` check. The single `"deadline": true` of
  the first version is retired (a compile error naming both): it required every
  time-quoting duty to read time, but "is this duty owed" needs none, and the
  bridge measurement (REPORT-v2) failed 32 of 38 marked duties with no audited
  defect behind them.

### 4.1 Semantic gates: whether a value can change

- **Vacuity.** A predicate must take two different three-valued results
  (unknown counts as a value) on some two inputs, unless it declares
  `"constant": "<reason>"`; a declared constant that varies also fails.
- **`depends_on`.** A predicate may list the inputs its question is about. Each
  must be reached, and with every other input held fixed, changing it must be
  able to change the value ("is blind to X" otherwise).
- **Input sensitivity.** The same question for every fact or choice the
  predicate reads, directly or through its rules (904's audited rule reads the
  Medicare comparison through a helper). A negative answer is an error for a
  choice (it is then unused in effect, which the choice gate exists to prevent)
  and for a fact carrying a `role` (`circumstance`, `existence`, `performance`,
  the pipeline vocabulary's roles); otherwise a warning in `compiled.json`.
- **Exception effect.** Holding every input fixed, toggling the helper (an
  input varied, or a helper rule defined `true` in one copy and `false` in the
  other) must change each outcome the exception qualifies, for some input.
- **Decision procedure.** "Can change" is settled by a witness: two input
  patterns evaluate() shows to differ (the recorded cases plus 64 seeded
  samples, and per input its domain ends, ±1, and sampled values). "Cannot
  change" is concluded only from Axeyum: the compiler emits the two-copy
  obligation ("exists a, b with P(a) ≠ P(b)") and runs `rules_check` on it;
  `unsat` with re-checked evidence fails the gate. Unknown, timeout, unchecked
  evidence, or no solver leave it undecided, which fails an error-level gate.
  Sampling never concludes vacuity. Each error-level obligation is emitted as
  `smt2/gate-*.smt2` (pinned to its witness, or unpinned with the solver's
  verdict), so `rules_as_code_examples` decides it again with checked evidence.

### 4.2 Exception coverage: reachability plus effect, not direct reference

The bridge measurement (REPORT-v2) found 225 exception-gate failures (encoder
A; 269 for B) where the pipeline lists in `qualifies` an outcome that reaches
the helper through an intermediate rule, while the first version required a
direct reference. Two fixes were open: (a) keep direct references and add a
`via` naming the intermediate rule, or (b) accept reachability and require that
the exception can change the outcome. **We take (b).** It accepts the
pipeline's form without new syntax, and it catches the defect class the direct
check could not: an exception attached to an outcome yet without effect (a
helper read as `(or h (not h))`, or behind a branch that ignores it), which a
direct reference satisfies trivially. It is sound because the effect question
is decided as above: a witness or the solver's checked `unsat`, never a sample.
The reverse direction stays an error, relaxed only for rules on a listed
outcome's route to the helper (those are the intermediate rules (b) accepts).

### 5. Compatibility and evidence

- v2 emits each top-level conjunct of a goal, a pinned given, a domain bound,
  a constraint, and a lowering clause as its own `(assert ...)`, flattening
  nested `and`. A set of asserts is their conjunction, so the formula is the
  same (checked by truth table over each fixture goal's atoms); Axeyum's
  preprocessing pins only top-level equalities, and the wrapped goal timed out
  on 6314 `readings-differ-sat` before the solver fix. v1 keeps the wrapped
  form so the CFAA pack stays byte-identical.
- v1 files keep their emitter and evaluator; they are type-checked by the new
  lowerer over Bool/Int only. The CFAA pack's `smt2/` and `compiled.json` are
  byte-identical, `--check` passes.
- Each v2 pack may carry recorded `cases` (fact pattern to required outputs;
  a mismatch fails compilation) and a seeded `differential` corpus: for each
  random fact pattern (biased to the boundaries the pack's literals state), a
  `consistent` file (inputs pinned; must be `sat`, so the next file is not
  vacuous) and an `agree` file asserting some rule differs from `evaluate()`,
  known flag included (must be `unsat`). Axeyum decides both with checked
  evidence in `rules_as_code_examples`. One sample per file: eight copies in one
  file took 110 s in the debug build where one took 0.06 s.

## Alternatives rejected

- **Vacuity by sampling** (the pipeline's 300-sample check). A rule that
  differs only on a narrow region (an exact amount) looks constant to a sample;
  the sample may only ever prove the opposite (a witness).
- **Exception `via` (option (a) of §4.2).** New syntax that the pipeline must
  fill in for every route, and a direct reference still admits an exception
  without effect.
- **Dates as YYYYMMDD integers.** That is the audited defect.
- **Months as 30 days, years as 365.** An approximation returns definite wrong
  answers at month ends; the piecewise table is exact and cheap for realistic
  ranges.
- **Money as Real (QF_LRA).** Rounding cannot be defined without integers, and
  statutes round to cents or to stated multiples.
- **Supervaluation (true in every completion) instead of Kleene.** More precise
  but needs quantification over the gap values (havoc variables and two-level
  queries); Kleene gives a sound, checkable first step. Revisit if a real
  statute needs `P or not P` reasoning across a gap.
- **Unknown as an exception or a `None`.** Hard rule: `unknown` is a result,
  never an error, and `None` is falsy.

## Consequences

- Six regression packs under `docs/rules-as-code/regressions/title2-typed/`
  replay the audit's high findings for 1151, 288j, 357, 4579, 4725, and 6314.
  Each audited fact pattern now gets the statutory answer; the old date and unit
  encodings no longer type-check, and the old type-correct partial conditions
  (357, 4579, 6314) still reproduce the audited wrong value, which is why
  `partial` and `needs` exist. Two obligations are `unknown` by design (4579's
  proportional share, 6314's proration).
- The lifts for those packs are hand-built excerpts. Their statutory
  quantities come from each pack's checked quantity sidecar (`quantities.json`,
  schema `axeyum.rules-quantities/v1`, `source.kind` `manual`; [typed
  IR](../../rules-as-code/typed-ir.md#quantity-sidecar-quantitiesjson-schema-axeyumrules-quantitiesv1)):
  `scripts/uscode_lift.py` extracts only `$1,000` (6314) of them, and the rest
  ("ten hours", "at least 90 days before", "2.5 percent", "one-half", "December
  15") are sidecar entries whose quotes the compiler finds verbatim in the
  provision; `compiled.json` marks each literal resting on the sidecar alone.
  Extending the lifter is follow-up work for its owner.
- Three audited encodings that passed every structural gate are now rejected
  (`docs/rules-as-code/regressions/title2-vacuous/`): 6314's
  `calendar_limit_equals_candidate` by `depends_on`, 4579's `is_maximum_amount`
  by vacuity (solver `unsat`), and 904's encoder-B rule that reads the Medicare
  comparison through an `ite` with equal branches, by input sensitivity. They
  stand for REPORT-v2's 23 high-severity misses, which were all vacuous or
  fact-blind. `depends_on` must come from the pipeline's vocabulary stage (what
  the outcome asks about), not from the encoder that writes the rule.
- Cost: the six packs emit 38 gate obligations. In the debug build most decide
  in under 0.5 s, but fully pinned obligations over 357's fiscal-year and
  December-15 tables take about 6 s each and 6314's with the reading toggled 9
  to 14 s (together about 58 s sequential): with every input fixed the solver
  still searches the piecewise tables. A solver-side observation; warning-level
  checks are therefore recorded but not emitted.
- Measured solver hot spots (debug build): the 357 universal deadline check
  (piecewise fiscal-year and next-December-15 tables over 46 years) takes ~34 s;
  4579's pinned `(= (* 40 c) s)` routes to the Diophantine path and takes ~30 s
  even with every input fixed; and pinning inputs with `define-fun` rather than
  an equality made the 6314 audit obligation take 96 s instead of 0.0 s. All
  verdicts are correct and certified; the times are solver-side observations.
