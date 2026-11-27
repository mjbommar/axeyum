# Typed rules IR (schema `axeyum.rules-ir/v2`)

`scripts/rules_ir.py` compiles a provision-keyed rule file. Schema
`axeyum.rules-ir/v1` is Bool/Int only (the CFAA pack). Schema
`axeyum.rules-ir/v2` adds the typed layer below. Decisions and the soundness
argument: [ADR-2160](../research/09-decisions/adr-2160-typed-rules-ir-dates-units-money-and-unknown.md).
JSON shape: [`rules-ir.schema.json`](../../artifacts/ontology/rules-ir.schema.json).
Every example on this page is asserted by `scripts/tests/test-rules-ir-typed.py`
(`Operators.EXAMPLES`), with `d1 = 2024-01-31`, `d2 = 2024-12-15`,
`m1 = $1000`, `m2 = $25.50`, `h1 = 10 hours`, `s1 = 3600 seconds`, `y1 = 2025`.

## Sorts and values

| sort (`"sort"`, `"unit"`) | fact value in JSON | lowered (SMT Int) |
|---|---|---|
| `Bool` | `true` | Bool |
| `Int` (a dimensionless count) | `7` | the integer |
| `Year` | `2025` | the year number |
| `Date` | `"2024-10-15"` (a YYYYMMDD integer is rejected) | days since 1970-01-01 |
| `Duration` + `unit` ∈ seconds, minutes, hours, days, weeks, months, years | `"3600 seconds"` (unit must match) | count of the unit |
| `Money` | `"$1234.56"`, `"$5000"`, `"-$3"` (a bare number is rejected) | cents |

`domain: {"min": ..., "max": ...}` uses the same value syntax. A Date that
feeds month or fiscal-year arithmetic needs a domain (the lowering enumerates it).

## Literals

| form | sort | note |
|---|---|---|
| `(date 2024-12-15)` | Date | |
| `(days 90)`, `(hours 10)`, `(seconds 36000)`, `(months 1)`, `(years 2)` | Duration | plural unit only; `(year 2)` is an error |
| `(usd 5000)`, `(usd 25.50)`, `(cents 250)` | Money | |
| `(year_number 1977)` | Year | |
| `7` | Int | a count; must match a lifted `count` quantity |

## Quantity sidecar (`quantities.json`, schema `axeyum.rules-quantities/v1`)

The literal gate matches each literal against the lifter's quantities for that
provision **and** a pack's sidecar, `"quantities": "quantities.json"` in
`rules.json` (path relative to the rules file; v2 only). The sidecar carries
quantities read from the text by a model (or by hand), each with the exact
words it was read from. JSON shape:
[`rules-quantities.schema.json`](../../artifacts/ontology/rules-quantities.schema.json).

```json
{"schema": "axeyum.rules-quantities/v1",
 "source": {"kind": "model", "model": "...", "run": "...", "extracted_at": "..."},
 "quantities": [{"provision": "/us/usc/t2/s288j/a/2/A", "quote": "not more than ten hours",
                 "kind": "duration", "value": "10 hours", "comparator": "le", "note": "optional"}]}
```

| `kind` | `value` | gate literal |
|---|---|---|
| `date` | `"2024-12-15"`, or `"12-15"` for a recurring month-day | `(date 2024-12-15)`, `next_date_after`/`date_in_year` month-day |
| `duration` | `"10 hours"` (plural unit) | `(hours 10)` |
| `money` | `"$5000"`, `"$25.50"` | `(usd 5000)` |
| `percent` | `"2.5"` | `percent_of X 2.5` |
| `count` | `"7"` | `7` |
| `year` | `"1977"` | `(year_number 1977)` |
| `fraction` | `"1/2"` | `scale X 1 2` |

`comparator` is `le` `lt` `ge` `gt` `eq` or JSON `null` (the text states none;
the literal may then not be compared with a variable). `source.kind` is
`model` (needs `source.model`) or `manual`. The compiler reads nothing in the
quote; it checks, and fails naming the entry: the provision exists, the quote
occurs verbatim in that provision's text, the value parses for its kind, the
comparator is in the set, the keys are exactly the ones above, and no
(provision, kind, value, comparator) repeats. Whether the quote says what the
value says is the extraction's claim, so `compiled.json` records it:
`literal_provenance` lists, per predicate and literal, the quantities it rests
on (`{"from": "lifter", "raw"}` or `{"from": "sidecar", "source", "index",
"quote", "comparator"}`, restricted to the comparator the rule uses) and
`sidecar_only`; `counts.sidecar_only_literals` counts the literals that rest on
the sidecar alone.

## Operators (one example each)

| operator | example | result |
|---|---|---|
| `add_days DATE N\|DURATION:days` | `(add_days d1 30)`, `(add_days d1 (days 30))` | 2024-03-01 |
| `add_months DATE N` (N literal; end-of-month clamp) | `(add_months d1 1)` | 2024-02-29 |
| `add_years DATE N` (= 12N months) | `(add_years d1 1)` | 2025-01-31 |
| `days_between EARLIER LATER` | `(days_between d1 d2)` | 319 days |
| `year_of DATE` | `(year_of d2)` | 2024 |
| `fiscal_year_of DATE [START_MONTH=10]` (named by end year) | `(fiscal_year_of d2)` / `(fiscal_year_of d2 1)` | 2025 / 2024 |
| `fiscal_year_start YEAR [SM]` | `(fiscal_year_start y1)` | 2024-10-01 |
| `fiscal_year_end YEAR [SM]` | `(fiscal_year_end y1)` | 2025-09-30 |
| `date_in_year YEAR MONTH DAY` (day clamped) | `(date_in_year y1 2 29)` | 2025-02-28 |
| `next_date_after DATE MONTH DAY` (strictly after: "next following") | `(next_date_after d2 12 15)` | 2025-12-15 |
| `<` `<=` `>` `>=` `=` `distinct` (same sort and unit) | `(< d1 d2)` | true |
| `to_unit DURATION UNIT` (fixed units, finer only) | `(to_unit h1 seconds)` | 36000 seconds |
| comparing across units | `(<= s1 (to_unit (hours 10) seconds))` | true |
| `+` `-` (same sort; Year ± Int; Year − Year = Int) | `(+ m1 m2)`, `(- y1 (year_number 2020))` | $1025.50, 5 |
| `* K X` (K an integer literal) | `(* 3 m2)` | $76.50 |
| `sum LIST` (a declared `lists` entry) | `(sum both)` | $1025.50 |
| `max` / `min` | `(max m1 m2)` / `(min m1 m2)` | $1000.00 / $25.50 |
| `percent_of X P MODE` | `(percent_of m2 2.5 floor)` / `ceil` / `half_up` | $0.63 / $0.64 / $0.64 |
| `percent_of X P` (exact; compare only) | `(= (usd 25) (percent_of m1 2.5))` | true |
| `scale X NUM DEN [MODE]` and `round EXACT MODE` | `(round (scale m2 1 3) floor)` | $8.50 |
| `round_up_multiple X STEP` / `round_down_multiple` | `(round_up_multiple m2 (usd 10))` | $30.00 |
| `ite` (branches of one sort) | `(ite flag (days 3) (days 7))` | 3 days |
| `(unknown GAP [SORT [UNIT]])` | `(unknown proration_rounding Money)` | unknown |

Rounding: `floor`, `ceil`, `half_up` = floor(v + 1/2). An exact rational
(`percent_of`/`scale` with no mode) may be compared, added, scaled, or rounded,
never be a rule's sort. `round_up_multiple` leaves an exact multiple unchanged.

Compile errors (each names the rule): mixing sorts or units (`(<= s1 (hours
10))`, `(= m1 5)`, `(< d1 20240101)`), `+`/`-` on a Date, `to_unit` that would
round or that converts months/years, a product of two variables, month/fiscal
arithmetic on an unbounded date, a literal the provision does not state in that
unit, a comparator the provision does not state.

## Unknown

- Declare each capability the model lacks in `gaps: [{"name", "why"}]`.
- Use `(unknown GAP SORT)` where the text needs it, or mark a Bool rule
  `"partial": {"mode": "necessary"|"sufficient", "gap": GAP}` when its
  expression is only a necessary (or sufficient) condition.
- Every rule that can reach a gap lists exactly those gaps in `"needs"`
  (including through dependencies). The compiler computes the set and fails on
  any difference.
- `evaluate()` returns `UNKNOWN` (Kleene logic: `(and false U)` is false,
  `(or true U)` is true, everything else touching `U` is unknown).
- An obligation over a rule that can be unknown emits `<id>.definite.smt2` and
  `<id>.possible.smt2`; `expected` may be `sat`, `unsat`, or `unknown`.
  `rules_check` prints the combined verdict when given both files.

## Structural fields and gates

- `choices: [{"name", "kind": "selector"|"flag", "readings", "provision", "anchor", "out_of_scope"?}]`
  are inputs. A selector is compared with a reading index: `(= reading 1)`.
  Gate: each is read by a predicate, or has an `out_of_scope` reason (not both).
  Constants and gaps have the same "used or scoped out" gate.
- `exceptions: [{"name", "helper", "qualifies": [...], "provision", "anchor"}]`.
  The helper is a Bool predicate, fact, or flag. Gates: every predicate in
  `qualifies` **reaches** the helper, directly or through other rules (the
  pipeline lists outcomes, which reach the helper through an intermediate
  rule); toggling the helper changes each of them for some input (the
  exception-effect gate below); and a predicate that references the helper
  directly is listed or lies on the route from a listed predicate to the helper
  (else: "references exception X but the exception does not list it").
- Time limits (the retired `"deadline": true` is a compile error that names
  both replacements):
  - `"deadline_met": true` on a Bool rule that decides whether a time limit is
    met ("timely", "within the period", "not more than ten hours"). Gate: it
    reaches a Date or Duration input **and** orders Date or Duration values
    (`<` `<=` `>` `>=`) in itself or a rule it reads.
  - `"time_limited": "R"` on a duty that is owed under a time limit checked
    elsewhere. "Is the duty owed" needs no time; the gate requires `R` to be
    another predicate that passes the `deadline_met` check.
- `cases: [{"id", "facts", "expect": {rule: value or "unknown"}}]` are checked
  at compile time.
- `obligations[].given` pins inputs; `copies` (prefixes) compares two copies.
- `differential: {"seed", "samples", "per_file": 1}` emits the seeded
  evaluate()-versus-SMT corpus.

## Semantic gates: can the value change?

Four gates ask whether a rule's value can change. They run in
`compile_rules` after the structural gates (`Rules.semantic_gates(solver)`;
`trace()` alone does not run them), and each fails compilation naming the rule.

| gate | question | fails when |
|---|---|---|
| vacuity | do some two inputs give the rule different values? (unknown counts as a value) | no, unless the rule declares `"constant": "<reason>"`; a declared constant that does vary also fails |
| `depends_on` | `"depends_on": [inputs]` names what the rule's question is about (the candidate amount, the dates): is each reached, and does changing it alone, every other input fixed, change the value? | not reached ("is blind to X"), or cannot change it |
| input sensitivity | the same question for every fact or choice the rule reads, directly or through its rules | cannot change it: an error for a choice (it is then unused) or a fact with a `"role"` (`circumstance` `existence` `performance`, the pipeline's roles); a warning otherwise (`compiled.json` `gate_warnings`, and on stderr) |
| exception effect | holding every input fixed, does toggling the helper change each outcome it qualifies? | no: the exception is attached but has no effect |

How they are decided:

- **A witness proves "can change".** evaluate() runs over the recorded
  `cases` and 64 seeded samples (`sample_facts`, biased to the stated
  literals' boundaries); for a single input, it also tries that input's domain
  ends, ±1, and the values other samples gave it. Two patterns with different
  values settle the gate.
- **Only the solver proves "cannot change".** Without a witness the compiler
  hands the obligation to Axeyum's `rules_check` (the `AXEYUM_RULES_CHECK`
  binary, else `$CARGO_TARGET_DIR` or `./target`, `release` then `debug`
  `examples/rules_check`; build it with `cargo build -p axeyum-solver
  --features full --example rules_check`). `unsat` with re-checked evidence
  means the value cannot change. Unknown, a timeout
  (`AXEYUM_RULES_CHECK_TIMEOUT`, default 600 s), unchecked evidence, or no
  solver leaves the gate undecided, which fails an error-level gate. Sampling
  never concludes vacuity.
- **The obligation.** Two copies `a_`, `b_` of the rule's closure, asserting
  `(not (= a_P b_P))` (for a rule that can be unknown, the known flags differ
  or both are known and the values differ). Vacuity: independent copies.
  Input `x`: every other input is one shared constant. Exception: every input
  shared, the helper rule defined `true` in `a_` and `false` in `b_` (an input
  helper is varied like `x`).
- **Emitted files.** `smt2/gate-<vacuity|input|exception>-<rule>[-<input>].smt2`
  (`gate-constant-<rule>` is `unsat`). An error-level gate settled by a witness
  is emitted pinned to it, so the cargo test checks that the SMT definitions
  agree with evaluate() there (`sat`); an obligation the solver decided is
  emitted unpinned with its verdict; a warning-level check settled by a witness
  is only recorded. `compiled.json` lists every check in `semantic_gates`
  (`gate`, `predicate`, `input`/`exception`, `by`: `witness` or `solver`,
  `verdict`) and counts `gate_obligations` and `gate_warnings`.

The six fixtures need no solver to compile (every gate has a witness), which
`test_fixtures_are_fresh` checks by compiling with `solver=None`.

## Emission: one assert per top-level conjunct

v2 writes each top-level conjunct of an obligation's goal, of each pinned
given, of each domain bound, constraint, and lowering clause as its own
`(assert ...)`, flattening nested `and` (so `(and G__known G)` with `G = (and
A B)` is three asserts). A set of asserts means their conjunction, so the
formula is unchanged (`GoalEmission` checks every fixture obligation's
trailing asserts against the goal by truth table over its atoms); Axeyum's
preprocessing pins only top-level equalities, and the wrapped form timed out on
6314 `readings-differ-sat` before the solver fix (TITLE-2-LOG entry 46). v1
(the CFAA pack) keeps its wrapped form: applying the split there would change
its byte-identical files.

## Regression fixtures (Title 2 audit)

`docs/rules-as-code/regressions/title2-typed/` holds six packs, one per
high-severity audit pattern. Provision text is verbatim from the OLRC release
point 118-41; the lifts are hand-built excerpts whose `quantities` are what
`scripts/uscode_lift.py` extracts from that text (one, `$1,000` in 6314). The
quantities it misses ("ten hours", "at least 90 days before", "December 15",
"2.5 percent", "one-half", "twenty percent", "calendar year 1977") are in each
pack's `quantities.json` with `source.kind` `manual`.

| fixture | audited defect | now |
|---|---|---|
| `usc-t2-s1151-notice` | 90 added to YYYYMMDD; a 47-day notice passed | `(>= (days_between notice effective) (days 90))`; the old rule no longer type-checks |
| `usc-t2-s288j-debate-cap` | 10 (hours) compared with seconds | `(<= plan (to_unit (hours 10) seconds))`; old rule rejected |
| `usc-t2-s357-report-deadline` | any later date accepted; spanning-FY selector unused | `next_date_after (fiscal_year_end FY) 12 15`; the selector is read |
| `usc-t2-s4579-percent-maximum` | any amount "is the maximum"; allocation ignored amounts | exact `percent_of ... 2.5`; `sum` over maxima; proportional share `unknown` |
| `usc-t2-s4725-travel-limits` | microseconds vs days; one-day stay excluded | `Duration:days` with 3/7-day limits; Ethics approval as an exception on both outcomes |
| `usc-t2-s6314-equals-limit` | any candidate "equals the limit" | half + 20%, `round_up_multiple (usd 1000)`, the "next higher" reading as a choice, proration `unknown` |

Each pack also declares `depends_on` on its audited outcome (the candidate
amount, the dates, the period) and `deadline_met`/`time_limited` where the text
sets a time limit (1151, 357: the duty's check; 288j: the ten-hour cap, with
the prohibition `time_limited` by it; 4725: the 3/7-day limit, with the
necessary-expense outcome `time_limited` by it). 4579 and 6314 set no time limit.

`docs/rules-as-code/regressions/title2-vacuous/` holds audited encodings that
type-check and pass every structural gate but give the audited wrong answer
(REPORT-v2's 23 high-severity misses are of this kind). Each is a
`rules.rejected.json` (not `rules.json`, so validators do not expect it to
compile) and must fail its semantic gate:

| fixture | audited rule | rejected by |
|---|---|---|
| `usc-t2-s6314-fact-blind` | `calendar_limit_equals_candidate` = `limit_applies` (any candidate in any year since 1977) | `depends_on` `candidate_limit`, `prior_state_authorizations`: never read |
| `usc-t2-s4579-any-amount-is-maximum` | `is_maximum_amount` = `true` | vacuity: the solver proves no input changes it |
| `usc-t2-s904-ignored-branch` | encoder B: `(ite medicare_multiple_percentages X X)` | input sensitivity: `medicare_percentage_comparison` (role `circumstance`) can never change the value |

## What an encoder (or LLM pipeline) must emit

1. `"schema": "axeyum.rules-ir/v2"`.
2. A sort for every fact: Dates as `Date` with a `domain`, periods as
   `Duration` with the unit the text uses, amounts as `Money`; never a YYYYMMDD
   integer or a number standing for a unit.
3. Literals in the text's unit (`(hours 10)`, `(days 90)`, `(usd 5000)`,
   `percent_of X 2.5`), converted with `to_unit` where sorts meet. A quantity
   the lifter does not extract goes in `quantities.json` with its exact quote.
4. Where the text needs arithmetic the IR lacks (a product of two amounts, an
   unstated rounding, an undefined term), an `(unknown GAP SORT)` or a
   `partial` rule with a declared gap, never a substitute condition, and
   `needs` on every rule that reaches it.
5. Every open question as a `choice` that some rule reads in a way that can
   change its value, or an `out_of_scope` reason; every exception with the
   outcomes it changes in `qualifies` (reaching the helper through another rule
   is fine; the exception must be able to change each one).
6. `"deadline_met": true` only on a rule that asks whether a time limit is met;
   a duty that is merely owed under a time limit gets `"time_limited": "<that
   rule>"`, never a time fact it does not need.
7. `"depends_on"` on each outcome: the inputs its question is about (the
   candidate amount and what the limit is computed from), from the vocabulary
   stage rather than the encoder; each fact's pipeline `role`; and
   `"constant": "<reason>"` on an outcome the text makes always true or false.
8. Boundary `cases` (just inside and just outside each period and amount) with
   expected values, so compilation fails if the encoding drifts.
