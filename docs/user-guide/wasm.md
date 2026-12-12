# WebAssembly and the Browser Playground

Axeyum's browser binding runs the pure-Rust multi-theory dispatcher client-side.
The browser downloads static JavaScript and WebAssembly files; solving does not
send the SMT-LIB query to a solver service.

The checked-in playground has two pages:

- [`index.html`](../playground/index.html) accepts SMT-LIB queries and sessions, displays models/proofs and
  optimization results, and supports cancellation;
- [`exercises.html`](../playground/exercises.html) substitutes learner answers
  or checks the negation of a claim, then gives solver-checked feedback.

The generated `pkg/` bundle is intentionally ignored by Git. A checkout without
that bundle shows a readable fallback instead of pretending that live solving
is active.

## Current boundary

The binding uses the same pure-Rust SMT-LIB front door as native consumers,
with the solver's `full` feature and no native oracle dependencies. This enables
existing routes for Bool/BV, arithmetic, UF, arrays, strings, floating point,
datatypes and quantifiers. Coverage is uneven: well-formed unsupported goals
may return `unknown`; malformed or unsupported syntax returns `error`.
Positive-universal Bool/BV routes can reconstruct checked residual proofs and
query-scoped instance sets in the browser. Local search uses the browser clock
for its cooperative solver timeout, as do the other search routes. String word
search, regex membership and online theory propagation retain both configured
deadlines and deterministic node limits.

`solve_smtlib_json` accepts one query and preserves the original status,
logic, expected and detail fields. `solve_smtlib_session_json` accepts multiple
queries and returns `{"status":"ok","responses":[...]}` in command order.
An `unknown` solve, session verdict or optimization objective also
includes a `reason` object with a stable kebab-case `kind` and diagnostic
`detail`. Existing top-level detail remains available.
Responses have a `kind` field:

| Kind | Payload |
|---|---|
| `check-sat` | `status` (`sat`, `unsat`, `unknown`), `detail` and `reason` for unknown |
| `model`, `proof`, `echo` | `text` |
| `values` | `values`: ordered `[term, value]` string pairs |
| `unsat-core` | `labels` |
| `assertions` | `assertions`: rendered terms |
| `unsupported`, `error` | `command` and `detail` |
| `success` | no additional payload |

Fatal parse/solver errors return top-level `status: error` and `detail`.
A top-level `ok` means the session completed; inspect each response for command
errors and undecided queries. Enable `:produce-proofs` and `:produce-unsat-cores`
when requesting these artifacts. Proof output is checked Alethe text when the
native exporter supports the route; a bare UNSAT is not itself a proof artifact.
SAT models retain native replay. Models with no supported SMT-LIB rendering
return an explicit unsupported response. Native session limitations apply:
declarations are global, and `(exit)` does not truncate the parsed script.

## Optimization

`optimize_smtlib_json(input, timeout_ms, lexicographic)` optimizes `(maximize t)`
and `(minimize t)` objectives using the existing Int/unsigned-BV optimizers
(BV widths up to 127 bits). `false` selects independent (`box`) objectives;
`true` selects priority (`lex`) order. Lexicographic results stop at the first
objective without a finite optimum; later objectives are omitted.

```json
{"status":"ok","mode":"box","objectives":[{"status":"optimal","value":"100"}]}
```

Objective statuses are `optimal`, `unbounded`, `infeasible`, and `unknown`.
Exact values are decimal strings, preserving integers beyond JavaScript's
safe integer range. Top-level `ok` reports successful execution, not that every
objective has an optimum. Parse, unsupported-objective and backend failures
return `error`. The timeout is cooperative and per objective; parsing is outside
that search budget. Feasibility probes retain native replay checks. This API
does not export an optimality certificate or an associated optimal model.

## Computer algebra

`cas_json(request)` exposes structured symbolic algebra and calculus, polynomial
operations, exact evaluation and rechecked CAS equality/integration witnesses.
The [WASM CAS guide](wasm-cas.md) defines requests, symbol handling and assurance.
Use the playground's Computer algebra mode for JSON requests; its worker can
be cancelled and the solver timeout input is disabled for these calls.

## Typed terms and queries

`ir_json` builds and inspects a request-owned typed term DAG. `query_json`
constructs native queries, plans them, checks proposed assignments and searches
for models. Both accept a JSON string and return a JSON string. Ask either
function for `{"op":"capabilities"}` to discover its current operators and
limits. These structured routes admit Bool, bit-vector, integer, rational Real, floating
point, rounding-mode, string and flat scalar-sequence terms. Supported SMT-LIB
routes also expose broader sorts while their structured adapters are added.

### Construct and inspect terms

```js
const terms = JSON.parse(ir_json(JSON.stringify({
  op: "build",
  nodes: [
    {op: "integer", value: "-7"},
    {op: "unary", kind: "int_abs", arg: 0}
  ]
})));
```

Direct `build` requests also accept the same typed `functions` declarations as
query sources. An `apply` node names a declaration index and earlier argument
indices. The response reports `function_declarations` and `native_functions`;
matching declarations/applications share native identities. Applications,
including nullary calls, stay unevaluated here. Use query replay with supplied
interpretations to evaluate them.

Node references are zero-based positions in this request's `nodes` array and
must name earlier nodes. The result preserves request positions while native
canonical indices are diagnostic. Independent requests create independent
arenas; a returned native index is never an input handle for another call.

| Value | Encoding |
|---|---|
| Bool | JSON Boolean |
| Bit-vector | Full-width, most-significant-bit-first binary string; leading zeros preserve width |
| Integer | Signed decimal string |
| Rational Real | Decimal `numerator` and nonzero `denominator` strings; results use normalized components and positive denominators |

Use strings for exact numeric values, including values inside JavaScript's
safe-integer range. Widths, request node positions and scope positions use
bounded JSON numbers. Native sort checking rejects mismatched operands. Closed
terms use the native evaluator; expressions with unassigned symbol dependencies
remain unevaluated. Native arithmetic declines and overflow remain explicit
nondecisions. Literal admission does not expand the arithmetic supported by a
native evaluator or solver route.

`float_from_bits` (`arg`, `exp`, `sig`) stamps an earlier bit-vector term
with a native FP sort; `rounding_mode_from_bits` (`arg`) requires three bits.
The FP operand width must equal `exp + sig`; both format components exceed one.
Native canonicalization merges NaN encodings and completes rounding codes five
through seven to four. The result row reports its owning sort while the evaluated
payload remains an exact full-width `bit_vector` value. Generic `eq` uses native
theory equality, including distinct signed zeros; it is not `fp.eq`. `float_variable` (`name`, `exp`, `sig`) and `rounding_mode_variable`
(`name`) declare source variables. Their supplied bindings and projected model
values use full-width `bit_vector` literals, validated and canonicalized at the
source variable sort before original-query replay. Conversion
nodes also participate in query construction and admitted original-query replay.
Width, depth, node and work admission applies before native construction.

### Preserve the original problem

Queries share the typed node language and add assertions, assumptions and scope
metadata:

```js
const source = {
  nodes: [
    {op: "bool_variable", name: "p"},
    {op: "bool_variable", name: "q"}
  ],
  scopes: [{parent: 0, label: "origin"}],
  assertions: [{node: 0, scope: 1, label: "required"}],
  assumptions: [{node: 1, label: "assumed"}]
};
const planned = JSON.parse(query_json(JSON.stringify({
  op: "plan", source,
  plan: {kind: "support", targets: [0]}
})));
```

Scope zero is the implicit root. Each scope's parent must already exist; omitted
entry scopes default to zero. Scopes record provenance: **every assertion and
assumption is active**, regardless of its scope. This is not a push/pop session.

Plans support `full` (the default), `support` and `exact`. Support plans retain
terms connected to the targets' symbols and ground terms; exact plans retain
terms with the targets' native canonical identities. Targets are source node
positions. Empty target lists select a full plan; support plans also select
full when their targets contain no symbols. Results distinguish original,
planned and dropped terms and retain
assertion/assumption role, entry position, source node, scope and label. A plan
is a submission choice and does not establish satisfiability.

`source_sha256` associates the result with the canonical serialized source
object, including labels and literal spellings. It is not a mathematical normal
form: equivalent literal spellings can have different source digests. Replay
and search can require `expected_source_sha256`. `input_sha256` separately
identifies the supplied request bytes. Native structural keys use FNV64 and
preserve native cache semantics; they are not cryptographic source binding or
proof evidence. Their potentially large counters are decimal strings.

### Check an explicit assignment

```js
const replay = JSON.parse(query_json(JSON.stringify({
  op: "replay", source,
  expected_source_sha256: planned.source_sha256,
  bindings: [
    {node: 0, value: {kind: "bool", value: true}},
    {node: 1, value: {kind: "bool", value: true}}
  ]
})));
```

Bindings name source variable nodes. A native symbol shared by aliases may be
assigned only once. Types and bit-vector widths must match. Bindings admit the
four scalar literal kinds using the encodings above; bit-vector bindings use
`bits`, integer bindings use `value`, and Real bindings use `numerator` and
`denominator`.

Replay checks all original assertions and assumptions, including terms omitted
by a plan. `verified` means this assignment passed native original-term
checking; `rejected` identifies an unsatisfied original. Missing dependencies,
native evaluation declines and resource limits produce `unknown`. Replay does
not search for a model or admit a theorem.

Native Real division interpretations can be supplied as `real_div_zero`, an
array of `{numerator: {numerator, denominator}, quotient: {numerator,
denominator}}` objects. The outer `numerator` is the rational argument of the
native division function. Duplicate normalized keys are rejected. Interpretations
are preserved through replay; absent choices retain the evaluator's native
completion. Ordinary variable bindings are still required for every original
syntactic dependency.

### Search and inspect a model

```js
const solved = JSON.parse(query_json(JSON.stringify({
  op: "solve", source,
  expected_source_sha256: planned.source_sha256,
  limits: {timeout_ms: 3000, conflicts: 10000}
})));
```

Search uses the pure-Rust native dispatcher on the chosen plan. A SAT candidate
is projected to original source variable positions, with aliases sharing a
binding. Exact scalar values and native Real division interpretations are
admitted before formatting and then replayed in a newly constructed original
query. Only successful original replay publishes `sat` and `model`. Missing or
nonprojectable model values, failed replay and admission refusals remain
explicit nondecisions; the binding does not invent missing assignments.

`model.bindings` contains `node`, `name` and `value`. For a later replay, pass
only `{node, value}` for each binding, and preserve `model.real_div_zero`.
`model_replay` records the checking outcome and source association.

An `unsat` native result over submitted conjuncts also makes the full original
conjunction unsatisfiable. This route does not export a proof:
`proof_exported` and `kernel_admitted` are false. The `prove_unsat` option keeps
its native route-specific meaning and is not a promise that every dispatcher
route exports evidence. Native `unknown` reasons and operational failures remain
explicit. Use supported evidence-export routes when a proof artifact is needed.

### Evaluate a scalar function interpretation

`apply_function` imports an explicit table and evaluates one application:

```js
const applied = JSON.parse(query_json(JSON.stringify({
  op: "apply_function",
  interpretation: {
    params: [{kind: "integer"}],
    result: {kind: "bool"},
    default: {kind: "bool", value: false},
    entries: [{
      arguments: [{kind: "integer", value: "7"}],
      value: {kind: "bool", value: true}
    }]
  },
  arguments: [{kind: "integer", value: "7"}]
})));
// applied.value is {kind: "bool", value: true} on success.
```

Signature kinds are `bool`, `integer`, `real`, `bit_vector` with a `width`,
`float` with `exp` and `sig`, and `rounding_mode`. FP formats require exponent
and significand widths greater than one and total width at most 4096. FP and
rounding values use `bit_vector` literals at their signature's full width
(`exp + sig` or three bits). The owning signature determines their semantics:
FP NaNs share the native theory representative, signed zeros remain distinct,
and rounding codes five through seven complete to code four. This is theory
equality, distinct from the floating-point `fp.eq` predicate. `result_sort`
identifies the owning sort of the returned value. This support covers function
signatures and interpretations; FP arithmetic builders beyond the typed conversion nodes remain separate work.
Values use the existing literal kinds, including exact `algebraic_real`
descriptors. Every row is checked, including rows later overridden. Numerically
equal keys share an entry; the last definition wins. Results numerically equal
to the default remove an entry. `normalized_entries` reports the retained count.

Import, independent root checking, table normalization, application and result
projection share a cumulative numeric allowance. The boundary also limits input
bytes, value counts and projected precision/storage; conservative output charges
can decline work before output allocation. Results are computed values and carry
`kernel_admitted: false`. This operation evaluates a supplied interpretation;
source-level functions use the query schema below. Check capabilities in the
loaded bundle before using newly added routes.

A query source can declare signatures and reference them from application nodes:

```js
const source = {
  functions: [{name: "f", params: [{kind: "integer"}], result: {kind: "bool"}}],
  nodes: [
    {op: "integer", value: "7"},
    {op: "apply", function: 0, arguments: [0]}
  ],
  assertions: [{node: 1}]
};
const checked = JSON.parse(query_json(JSON.stringify({
  op: "replay", source,
  functions: [{function: 0, interpretation: {
    params: [{kind: "integer"}], result: {kind: "bool"},
    default: {kind: "bool", value: true}, entries: []
  }}]
})));
```

Function indices name source declarations; argument indices name earlier nodes.
Native arity and sort checks apply. Same-name/same-signature declarations share
one native identity; conflicting signatures and duplicate interpretations of an
alias are errors. Replay requires interpretations for every original function
dependency, including nullary applications. Missing dependencies return `unknown`.
All original assertions remain checked when a plan omits some assertions.

Search exports source-owned function defaults and rows in `model.functions` and
reimports them for original replay before publishing SAT. Replaying a serialized
model uses its `bindings`, `functions` and `real_div_zero` fields together. Function
values share model projection count/precision limits and the cumulative numeric
allowance. Empty declaration lists preserve the earlier canonical source digest.

### Admission and cancellation

The typed boundary admits request bytes, source nodes, native construction
expansion, depth, precision, retained storage and estimated work before native
construction. Current fixed maxima are 1 MiB input, 2,048 combined source and
literal nodes, 16,384 constructed native nodes, 4,096-bit precision, depth 128,
262,144 cumulative bits and 100,000,000 estimated work units. These estimates
are admission accounts, not measurements of total process memory or time.

Queries additionally bound scope and label metadata, repeated planning work,
assigned arithmetic growth and model projection. Search accepts these options:

| Option | Default | Maximum |
|---|---:|---:|
| `timeout_ms` | 3,000 | 60,000; must be positive |
| `conflicts` | 10,000 | 1,000,000 |
| `native_nodes` | 16,384 | 16,384 |
| `cnf_variables` | 262,144 | 262,144 |
| `cnf_clauses` | 1,000,000 | 1,000,000 |
| `prove_unsat` | `true` | Boolean |

Conflicts count native CDCL conflicts; budgets across different algorithms are
not equivalent work units. Search deadlines are cooperative. Parsing, admission
and serialization are separate work, so a timeout is not a hard call deadline.
The playground's Cancel action terminates the worker. In typed-query mode,
search settings come from JSON; the separate SMT-LIB timeout input is disabled.

## Prerequisites

- Rust 1.88 or newer;
- `wasm32-unknown-unknown` from `rustup`;
- `wasm-pack` **0.14.0**;
- Python 3 or another static HTTP server for local preview.

Install the exact packaging tool used by this guide:

```sh
rustup target add wasm32-unknown-unknown
cargo install wasm-pack --version 0.14.0 --locked
```

Do not omit the version while using Axeyum's Rust 1.88 minimum. As of the
2026-08-07 validation, unpinned `cargo install wasm-pack` resolves 0.15.0, whose
locked dependencies require Rust 1.91. Version 0.14.0 was clean-environment
tested with Rust and Cargo 1.88.0.

## Compile the Rust target

This is the smallest WASM compile check; it does not generate browser glue:

```sh
cargo build -p axeyum-wasm --target wasm32-unknown-unknown
```

Host tests exercise the same exported Rust function without a browser:

```sh
cargo test -p axeyum-wasm
```

## Build the browser bundle

Run this from the repository root:

```sh
wasm-pack build crates/axeyum-wasm \
  --target web \
  --out-dir ../../docs/playground/pkg \
  --out-name axeyum_wasm \
  --release
```

`--out-dir` is relative to `crates/axeyum-wasm`, not the shell's current
directory; the two `..` components are intentional. The command produces:

```text
docs/playground/pkg/
├── axeyum_wasm.js
├── axeyum_wasm_bg.wasm
├── axeyum_wasm.d.ts
├── axeyum_wasm_bg.wasm.d.ts
└── package.json
```

The bundle is generated output. Do not commit it. Rebuild it after changing the
binding, solver, parser, or locked dependency graph.

## Serve and open the page

ES-module imports and WebAssembly loading require HTTP; opening `index.html` as
a `file://` URL is not a supported workflow.

```sh
python3 -m http.server --bind 127.0.0.1 \
  --directory docs/playground 8080
```

Then open:

- <http://127.0.0.1:8080/index.html> for the solver;
- <http://127.0.0.1:8080/exercises.html> for the exercises.

The status line must say `engine ready · axeyum-wasm 0.1.0`. If it says `demo
mode (no engine)`, inspect the browser console and the troubleshooting section
below.

## Smoke cases

The free-form page includes four useful boundaries:

1. `x + 1 = 0` over eight bits returns `sat`;
2. `x = 0` and `x = 1` returns `unsat`;
3. the 8,192-bit multiplication example returns replay-checked `sat` through
   preprocessing without constructing the oversized multiplication circuit;
4. malformed SMT-LIB returns `error`; arithmetic scripts use the full dispatcher.

The first result establishes that a model exists and has passed internal replay;
the page does not render `x = #xff`. The session API exposes `(get-model)`
and `(get-value (x))` when the value itself is required.

## JSON embedding surface

The generated module exports:

```text
solve_smtlib_json(input: string, timeout_ms: number) -> string
solve_smtlib_session_json(input: string, timeout_ms: number) -> string
optimize_smtlib_json(input: string, timeout_ms: number, lexicographic: boolean) -> string
cas_json(request: string) -> string
cas_json_with_limits(request: string, limits: string) -> string
solver_json(request: string) -> string
solve_cnf_json(request: string) -> string
cnf_session_json(request: string) -> string
new CnfSession(limits: string); execute_json(operation: string) -> string; free()
check_cnf_evidence_json(request: string) -> string
check_lean_export_json(input: string, max_line_bytes: number, max_records: number) -> string
check_geometry_certificate_json(input: string, max_bytes: number) -> string
version() -> string
```

Parse the first result as JSON:

```json
{
  "status": "sat",
  "logic": "QF_BV",
  "expected": null,
  "detail": ""
}
```

`expected` only echoes `(set-info :status ...)`; it is never consulted when
solving. Treat `status` as a four-way result. In particular, never turn
`unknown` or `error` into `unsat`.

The exported calls are synchronous. The playground runs them in a dedicated
module Web Worker, so the page remains responsive. Cancel terminates the worker
and loads a new engine; cancellation produces no solver verdict. Session
timeouts apply per query and optimization timeouts per objective. Neither is a
hard interruption or total-script deadline. Custom integrations can use the
same worker approach.

## CI-equivalent Node smoke

Repository CI separately checks the raw WASM build with matching
`wasm-bindgen-cli` 0.2.123 and executes SAT/UNSAT cases under Node:

```sh
cargo build -p axeyum-wasm --target wasm32-unknown-unknown
cargo install wasm-bindgen-cli --version 0.2.123 --locked
wasm-bindgen --target nodejs --out-dir target/wasm-smoke \
  target/wasm32-unknown-unknown/debug/axeyum_wasm.wasm
AXEYUM_WASM_BUILD_PROFILE=debug \
  node scripts/measure-wasm-qfbv.cjs target/wasm-smoke/axeyum_wasm.js 1
```

Run the broader runtime checks against that same generated module:

```sh
node scripts/check-wasm-runtime.cjs target/wasm-smoke/axeyum_wasm.js
```

The shared cases also run in a browser. Generate web-target glue, serve the
repository root, then open the smoke page:

```sh
wasm-bindgen --target web --out-dir target/wasm-browser \
  target/wasm32-unknown-unknown/debug/axeyum_wasm.wasm
python3 -m http.server --bind 127.0.0.1 8765
# http://127.0.0.1:8765/scripts/check-wasm-runtime-browser.html?module=../target/wasm-browser/axeyum_wasm.js
```

A successful page reports a nonzero check count and `status: passed`. These
checks cover theory routes, scoped sessions, models, cores, proof output,
command errors, zero-budget unknown, and optimization. To verify the playground
worker, generate the web bundle into `docs/playground/pkg` and open
`/scripts/check-wasm-playground.html` from the same repository-root server.
That page checks model/proof display, priority optima, cancellation and a fresh
worker solving after cancellation.

This validates Node-target glue and real solver calls. The `wasm-pack --target
web` build plus an HTTP page load is a separate browser-packaging check; neither
one alone proves the other.

## Deployment

Deploy `index.html`, `exercises.html`, and the generated `pkg/` directory under
the same static origin. The server must serve `.wasm` files as
`application/wasm`. No solver process is required server-side.

The query remains inside the page's JavaScript/WASM runtime, subject to the
browser, extensions, and static host you chose. “Client-side” is an architecture
statement, not a claim that an arbitrary hosting environment is confidential.

## Troubleshooting

### `wasm-pack` fails on Rust 1.88

Confirm the pinned version:

```sh
wasm-pack --version
# wasm-pack 0.14.0
```

Reinstall with `cargo install wasm-pack --version 0.14.0 --locked`. The current
0.15.0 dependency graph requires a newer compiler than Axeyum's MSRV.

### The page says `demo mode (no engine)`

Check all three generated paths:

```sh
test -f docs/playground/pkg/axeyum_wasm.js
test -f docs/playground/pkg/axeyum_wasm_bg.wasm
test -f docs/playground/pkg/package.json
```

Serve the directory over HTTP and inspect the browser console. A missing JS or
WASM request usually means the bundle was built into the wrong relative
directory.

### A query returns `error`

The binding reports malformed/unsupported syntax and fatal solver failures.
That is distinct from `unknown`, which means a well-formed admitted query was
not decided within the active procedure or budget.

### A query returns `unknown`

Read `detail`. Timeouts and deterministic encoding limits are expected bounded
outcomes. Reduce the query/width or use the native APIs with an explicitly
reviewed budget; do not relabel the result.

### In-memory Lean kernel admission

`check_lean_export_json(ndjson, max_line_bytes, max_records)` checks a
lean4export 3.1.0 stream in a fresh independent kernel. Both limits are positive
u32 values; newline bytes and the metadata record count toward the limits.
The playground's **Lean kernel import** example uses 16 MiB per record and
two million records. Import has no clock timeout; Cancel terminates the worker.

Success returns schema `axeyum.lean-import.v1`, status `checked`, assurance
`kernel_admitted`, exact input SHA-256, untrusted exporter provenance, counts,
structural declaration/dependency identities, and actual per-declaration kernel
`footprints`. Each footprint root and assumption has a name and content SHA-256.
Check the assumptions before treating an admitted theorem as axiom-free; opaque
and quotient declarations count according to the kernel's native convention.
Display names are labels; structural identities distinguish declaration content.

Resource or unsupported-profile declines return `unknown` with category
`resource_limit` or `unsupported`. Invalid JSON/topology returns `error`;
a rejected declaration returns `rejected` with category `kernel`. Failures
publish no partial declaration manifest or footprint. No kernel handles escape.
A successful receipt checks the **delivered bytes**: format 3.1 has no footer,
and authenticating the producer's intended whole export needs an externally
known digest or manifest. Producer metadata alone does not authenticate it.

### Independent CNF evidence checking

`check_cnf_evidence_json(JSON.stringify(request))` accepts these strict requests:

| `op` | Fields besides `op` |
|---|---|
| `model` | `formula`: DIMACS text, `assignment`: Boolean array |
| `drat` | `formula`, `proof`: DRAT text, `max_steps`: u32 |
| `drat_binary` | `formula`, `proof`: byte array, `max_steps`: u32 |
| `lrat` | `formula`, `proof`: LRAT text, `max_steps`: u32 |

Assignment index zero is DIMACS variable 1; every declared variable needs a
value. A successful receipt has schema `axeyum.cnf-evidence.v1`, status
`verified`, and claim `sat` for a checked model or `unsat` for a checked proof
that derives the empty clause. Invalid candidates are `rejected`; malformed
input is `error`; incomplete proofs and exhausted step budgets are `unknown`.
An incorrect model does not imply UNSAT, and an incomplete proof does not imply
SAT. Zero is a valid step budget and permits no proof steps.

All variants also accept an optional strict `limits` object with u32 fields:

| Field | Default |
|---|---:|
| `max_request_bytes` | 16,777,216 |
| `max_formula_bytes` | 2,097,152 |
| `max_proof_bytes` | 4,194,304 text UTF-8 or raw binary bytes |
| `max_clauses` | 200,000 source clauses |
| `max_literals` | 2,000,000 source literal occurrences |
| `max_assignment_values` | 100,000 Boolean values |
| `max_proof_literals`, `max_proof_references` | 2,000,000 each |
| `max_step_literals`, `max_step_references` | 100,000 each |

A fixed 16 MiB cap applies before JSON decoding, even with a raised profile.
Source/proof bytes and conservative parser-vector addressing are admitted before
native parsing. Binary DRAT and LRAT still parse whole proofs within those byte
bounds; text DRAT remains streaming. Parsed source counts and assignment values
are admitted before checking. Proof literals/references and source-plus-added
storage are admitted before native verification. References count LRAT hints,
RAT candidate IDs and their hints, and deletion IDs. DRAT deletion literals count
toward cumulative proof volume; deletion never refunds storage admission.
Per-step and cumulative proof limits apply to checking, not to the earlier
byte-bounded parsing. Native sparse variable namespaces remain supported.

Resource refusals return `unknown` with reasons such as `request_byte_limit`,
`formula_byte_limit`, `proof_byte_limit`, `clause_limit`, `literal_limit`,
`assignment_value_limit`, `step_limit`, `step_literal_limit`,
`step_reference_limit`, `proof_literal_limit`, `proof_reference_limit`,
`parser_address_space_limit` or `checker_storage_address_space_limit`.
They carry no claim. Non-error results after decoding report `effective_limits`,
`evidence_kind` and the exact source `formula_sha256`; early admission refusals
can omit evidence digests. Errors can omit this context. The fixed predecode
refusal only reports schema, status and reason. Successful receipts also bind evidence using SHA-256:
UTF-8 proof text, raw binary bytes, or the compact JSON Boolean array.

These receipts check the supplied CNF; they do not supply an SMT lowering/lift
map or authenticate a producer. Admission is neither a hard heap nor wall-clock
budget. Propagation and RAT search remain separate work. Use a worker for
cancellation; the playground's **DRAT proof check** and **bounded proof check**
examples run in a worker and display their receipts.

### Direct CNF search

`solve_cnf_json(JSON.stringify({formula, limits: {max_conflicts: 100000}}))`
searches DIMACS with the pure Rust CDCL engine. `formula` is DIMACS text;
`limits` is optional, with optional u32 fields:

| Field | Default | Admission point |
|---|---:|---|
| `max_request_bytes` | 16777216 | Entire JSON request; optional stricter limit after decoding |
| `max_variables` | 100000 | Declared variable population before solver allocation |
| `max_clauses` | 200000 | Parsed clause population before search |
| `max_literals` | 2000000 | Parsed literal occurrences before solver allocation |
| `max_conflicts` | 100000 | Native deterministic conflict budget; zero admits no search |
| `max_proof_steps` | 1000000 | Before each proof step is recorded |
| `max_proof_literals` | 2000000 | Cumulative recorded literals, including deletion steps |
| `max_proof_bytes` | 4194304 | Conservative text estimate: 12 per literal plus 4 per step |

A fixed16 MiB ceiling also applies before JSON decoding. Unknown fields,
incorrect types and malformed DIMACS return `error`. Scoped admission returns
`unknown` with a reason; it never fabricates a verdict. Search responses and
admission refusals report `effective_limits` and an exact `formula_sha256` under schema
`axeyum.cnf-solve.v1`. A lower request-byte refusal still reports these fields;
the fixed predecode refusal only reports schema/status/reason.

SAT returns `assignment` (including unused declared variables) and assurance
`model_rechecked`. UNSAT returns text `proof`, `proof_kind: "drat"`,
`proof_sha256`, and assurance `drat_rechecked`. The binding independently
checks the native result against the parsed source. Replay stored results with
`check_cnf_evidence_json`, using `op: "model"` or `op: "drat"` and the original
DIMACS bytes. A checker failure returns an error. These are CNF receipts;
Lean admission and SMT lowering/lifting remain separate.

Proof recording is admitted during search, before each step copy and permanent
learned-clause allocation. The recorder requires the actual source formula and
checks variable IDs/tables, source-plus-derived clause/literal addressing and
proof-vector capacity. These target checks remain independent of raised limits.
Native source literals are reported as `literals`.

Producer refusals use `proof_step_limit`, `proof_literal_limit`,
`proof_byte_limit`, `proof_address_space_limit`, `variable_address_space_limit`
or `clause_storage_address_space_limit`; source input refusals also include
`literal_limit`. A proof limit can stop a search that might otherwise find SAT.
No partial proof is published as UNSAT. Conflict counts do not bound propagation;
no control here is a hard heap/time ceiling.
Calls are synchronous; the playground's **CNF solve + proof** example runs in
a worker, which can be terminated to cancel. Its JSON controls supply budgets.

### Configured solver requests

`solver_json('{"op":"capabilities"}')` lists the supported controls. To run:

```js
const result = JSON.parse(solver_json(JSON.stringify({
  op: "run", mode: "session", input: smtlib,
  config: {timeout_ms: 2000, node_budget: "100000", model_preference: "zero"}
})));
```

Modes are `solve`, `session`, `box`, and `lex`, with the same result fields as
the simpler entry points, plus schema `axeyum.solver.v1` and `effective_config`.
The effective object can be reused as `config` for another request. The
playground's **configured solver** example uses its JSON budgets and disables
the separate timeout input. Cancel still terminates its worker.

Budget fields `resource_limit`, `memory_limit_mb`, `node_budget`,
`cnf_variable_budget`, and `cnf_clause_budget` accept **u64 decimal strings**.
`timeout_ms` accepts a u32 number. Omitted/null limits inherit native defaults;
omitted/null timeout means no clock budget. Zero values pass through unchanged.
Unknown fields, numeric budgets supplied as JSON numbers, overflows, and bad
enums are errors. The catalog lists all Boolean fields, including proof,
preprocessing, inprocessing, lazy BV, profiling and warm-session controls.

`model_preference` is `any`, `zero`, or `least-unsigned`; preferences are
heuristics. `bit_lowering` is `{kind: "eager"}`, `{kind: "demand_sliced"}`, or
`{kind: "range_sliced", policy: {...}}`. Policy fields are optional; defaults
come from the native range-demand policy. Four fields use u64 strings:
`min_term_bits_available`, `min_estimated_bits_avoided`,
`min_exact_bits_avoided`, and `analysis_work_budget`. The other two,
`min_estimated_avoided_percent` and `min_exact_avoided_percent`, are numbers
from 0 through 100.

Controls retain native scope: resource limits count conflicts on native CDCL
routes; node/encoding budgets apply at their native admission boundaries.
Memory MB controls the portable encoding estimate, without a WASM RSS probe
or hard heap cap. Timeouts remain cooperative and per query/objective, with
parsing outside the budget. Child options can be inert when their parent
feature is disabled. `prove_unsat` requests the native SAT-BV proof discipline,
not universal kernel proofs. Inprocessing retains its existing local-check and
equisatisfiability accounting. `xor_cdcl_fallback` can use trusted Gaussian
UNSAT reasoning; its SAT models still replay. Channel progress hooks and the
retired `native_cdcl` no-op are excluded from this JSON API.

### Geometry certificate replay

`check_geometry_certificate_json(originalJsonText, max_bytes)` replays native
`axeyum-geometry-certificate` artifacts without running their producer. The
playground's **geometry certificate** example checks the committed Thales
artifact in a cancellable worker with a 16 MiB input ceiling.

A successful receipt has schema `axeyum.geometry-evidence.v1`, status `verified`,
assurance `geometry_polynomial_rechecked`, the exact input SHA-256, and native
report counts for conclusions, used conditions, generic/degenerate witnesses,
and numeric checks. These are cofactor identities in the supplied generators
and saturation relations. English labels are not interpreted and kernel
admission is separate. Inspect the formal artifact context rather than treating
a title as a proved theorem.

Pass the **original JSON string**. Coefficients are native integer rational
pairs and can exceed JavaScript Number precision; parsing and reserializing
through Numbers can change the statement. The wrapper bounds JSON nesting
before the native codec and preserves the exact original bytes.

Malformed/profile or empty-claim input returns `error`; oversized input returns
`unknown`. Native failure returns `rejected`, which means the proof candidate
was not accepted, not that the mathematical theorem is false. Native arithmetic
limits can also cause rejection. The byte ceiling is not a heap or time bound;
use worker cancellation for long checks. Native numeric defaults are retained,
and the receipt reports the number of points actually checked.


## Incremental CNF sessions

`new CnfSession(JSON.stringify(limits))` owns a warm pure Rust CDCL instance.
Call `session.execute_json(JSON.stringify(operation))` and parse its JSON reply.
Call `session.free()` when finished; use a worker to isolate synchronous search.
For a single request, `cnf_session_json(JSON.stringify({limits, operations}))`
creates one session and returns an ordered `results` array. Each operation has
its own status; the batch envelope's `ok` means the batch was processed.

```js
const session = new wasm.CnfSession('{}');
try {
  session.execute_json(JSON.stringify({op: 'add_clause', literals: [1]}));
  session.execute_json(JSON.stringify({op: 'push'}));
  session.execute_json(JSON.stringify({op: 'add_clause', literals: [-1, 2]}));
  const under = JSON.parse(session.execute_json(JSON.stringify({op: 'solve', assumptions: [-2]})));
  // under is UNSAT with a replayed DRAT proof and failed_assumptions [-2].
  session.execute_json(JSON.stringify({op: 'pop'}));
  const after = JSON.parse(session.execute_json(JSON.stringify({op: 'solve', assumptions: [-2]})));
  // after is SAT: the scoped clause has been deactivated.
} finally { session.free(); }
```

Strict operations:

| Operation | Fields | Meaning |
|---|---|---|
| `reserve` | `variables` | Ensure user variables 1 through this count exist |
| `add_clause` | `literals` | Signed, nonzero integer DIMACS literals; empty clause allowed |
| `push` | none | Create a nested clause scope |
| `pop` | `count` (default 1) | Deactivate the requested innermost scopes |
| `solve` | `assumptions` (default []), optional `max_conflicts` | Temporary assumptions for this solve only |
| `set_phase` | `polarity`: true, false or null | Native search phase preference |
| `set_keep_trail` | `enabled` | Enable or disable native trail reuse |
| `inspect` | none | Inspect explicit user/native maps and scope selectors |

User IDs remain stable when new variables are added after internal scope
selectors. Each solve activates current selectors and deactivates popped ones.
Popped clauses remain stored in the warm engine. Replies include deterministic
session counters, active scopes, learned clauses, retained/reused trail counts,
and effective limits. Search counters do not establish a performance speedup.

SAT replies contain `assignment`, exact active query `formula`, its hash, and
`assurance: "lifted_model_rechecked"`. Both encoded and projected assignments
are checked. UNSAT replies contain `proof`, `proof_kind: "drat"`, its hash,
`assurance: "drat_rechecked"`, and the exact `formula` used for proof replay.
That formula contains active original user clauses plus `failed_assumptions`,
a checked subset of the requested assumptions. `query_formula` contains all
requested assumptions; both source hashes are included. `search_core` also
reports native scope entries for diagnosis. No minimality is claimed.
Replay the exported source/model or source/proof with `check_cnf_evidence_json`.

UNSAT publication runs an additional bounded cold proof search over the original
user formula and independently checks DRAT. The warm conclusion alone is never
published as certified UNSAT. Insufficient proof/search admission returns
`unknown`; malformed operations return `error`. A declined operation may have
consumed an operation slot or reserved variables; inspect the session afterward.
If an operation completes but its response exceeds the output cap, its effects
remain in the owned session. Batch output admission can stop after a processed
prefix; it does not roll back operations.

Default profile limits:

| Field | Default |
|---|---:|
| `max_request_bytes`, `max_response_bytes` | 16,777,216 each |
| `max_operations` | 1,024; non-inspect operations in an owned session, total operation-array length in a batch |
| `max_user_variables` | 100,000 |
| `max_native_variables` | 101,024 |
| `max_clauses` | 200,000 |
| `max_literals` | 2,000,000 user literals; scope guards add at most one per stored clause |
| `max_clause_literals`, `max_assumptions` | 100,000 each |
| `max_scopes` | 1,024 created over the session lifetime |
| `max_conflicts` | 100,000 per search |
| `max_total_conflicts` | 200,000 warm plus cold conflict admission |
| `max_derived_clauses` | 100,000 cumulative warm derived additions, including terminal empty clauses |
| `max_derived_literals` | 2,000,000 cumulative literals in warm derived additions |
| `max_proof_steps` | 1,000,000 |
| `max_proof_literals` | 2,000,000 |
| `max_proof_bytes` | 4,194,304 conservative text estimate |
| `max_formula_bytes` | 2,097,152 per exported source |

The native conflict budget admits analyses; observation counters can include
one final refused conflict. The lifetime counter can therefore finish one above
its admission limit, after which further searches are refused. Derived-addition
quotas count admitted additions and do not have this observation overhead.

A fixed 16 MiB decoding cap applies even with a raised profile. Target address
checks remain independent of profile values. Formula text and proof steps are
admitted before their export allocations. Output limits bound serialization
publication; a compact refusal envelope is still returned for a smaller cap.
They are not heap quotas. Warm derivation quotas are charged atomically at the
native sink boundary before permanent allocation. They are not refunded by
popping scopes, deleting clauses or starting another solve. `session.derivation`
reports admitted counts as decimal strings and the last warm refusal.
`derived_clause_limit` and `derived_literal_limit` return unknown; target storage
refusals use `clause_storage_address_space_limit` or
`clause_record_address_space_limit`. The instance profile remains immutable.
A refused sink step clears the incomplete trail before reuse, while valid
learned clauses and heuristics remain. A SAT model requiring no new derivation
can still succeed with zero remaining warm quota.

`session.stored_clauses` and `stored_literals` count physical native slots,
including deletion tombstones. They differ from live learned-clause counts and
from cumulative admitted additions, which also count terminal empty steps.
The cold proof search has its own per-search recording limits and independent
source binding. Analysis scratch space, source copies, allocator overhead and
checker work are not a hard memory/time budget. A worker can be terminated by
the application when a hard deadline is needed. No kernel admission is claimed.

### Native floating-point formula builders

Typed nodes `fp_unary` (`kind`, `exp`, `sig`, `arg`) and `fp_binary`
(`kind`, `exp`, `sig`, `lhs`, `rhs`) reuse the native FP formula builders.
Unary kinds are `is_nan`, `is_infinite`, `is_zero`, `is_subnormal`, `is_normal`,
`is_negative`, `is_positive`, `abs`, `neg`; binary kinds are `eq`, `lt`, `leq`,
`gt`, `geq`. Operands may be BV bits or matching typed FP terms. Formats require
components greater than one and total width at most128, matching native builder
support. Wider valid formats return a resource refusal on this route. Sign
operations return typed FP terms; predicates return Bool. `fp_binary.eq` is
IEEE equality (NaN unequal, signed zeros equal); generic `binary.eq` retains
theory equality. Admission reserves128 native nodes and32 depth levels per
FP builder before construction. These conservative bounds can decline long
chains. Arithmetic and nondeterministic min/max workflows remain separate.

### Explicit construction allowances

Direct typed `build` requests may supply `limits`; query sources may supply
`construction_limits`. Fields are `native_nodes`, `depth`, `cumulative_bits`,
`work`. Omitted fields retain existing defaults. Discovery reports defaults and
hard ceilings in `construction_limits`. A policy above a ceiling is an input
error; exhaustion under an accepted policy returns `unknown`. Zero is allowed.

For example, `limits: {depth: 200}` permits a deeper direct term while keeping
other defaults. The equivalent query source uses
`construction_limits: {depth: 200}`. Query replay uses that source policy for
source/binding preflight and assigned-value reconstruction. Omitting the source
field preserves the prior canonical source digest. Changing an explicit policy
changes the source digest, so callers should refresh expected digests.

Request bytes, source-node count, peak width, scope depth, numeric evaluation,
traversal, output and search limits still apply independently. These are logical
accounts, not a hard heap/time guarantee. Larger construction allowances do not
by themselves add arithmetic operations or change native semantics.

### FP arithmetic circuits

`fp_arithmetic` takes `kind`, `exp`, `sig`, `arguments` (earlier node indices),
and optional `rounding`. Kinds are `add`, `sub`, `mul`, `div`, `sqrt`, `fma`,
`round_to_integral`. Sqrt and rounding take one argument, FMA three, others two.
Rounding names are `nearest_even` (default), `nearest_away`, `toward_zero`,
`toward_positive`, `toward_negative`. Inputs are exact BV bits or matching typed
FP terms; results have their FP sort and an exact BV-backed evaluation payload.

Arithmetic circuits require larger construction reservations than classification.
Supply explicit `limits` for a direct build, or source `construction_limits` for
a query; capability discovery reports supported ceilings. Native unsupported
formats, working-width declines and exhausted accounts return `unknown`.
Native exact constant-fold routes remain available for typed literal conversions.
No host floating-point parser or conversion is used at the binding boundary.

Original-query replay evaluates these native circuits. It does not independently
prove the FP encoding or admit a kernel theorem. Remainder, conversions and
min/max workflows remain separate work.

### FP format conversion

`fp_convert` takes `arg` (an earlier node), `source_exp`, `source_sig`, `exp`,
`sig`, and optional `rounding` using the existing five FP rounding names. It
accepts source-width BV bits or a matching typed FP term and produces a typed
FP term in the target format. Evaluated payloads remain exact bit strings.

The native circuit unpacks and repacks under the selected mode. Working width
reserves both formats' exponent and significand space. Source exponent width63
remains supported; target exponent widths63 or greater, source widths above63,
and native working widths above128 decline as `unknown`. Invalid formats and
operand sort/width mismatches are input errors. Explicit construction allowances
may be needed, and independent numeric/replay limits still apply.

Peak intermediate precision is reserved separately from the target result
precision. Original-query replay retains typed source assignments and checks
conversion assertions; computed results do not constitute kernel admission.

### Integer bit vectors to floating point

`fp_from_bit_vector` numerically converts an earlier bit-vector node. Supply its
`width`, destination `exp` and `sig`, and optionally `signed: true` for two's
complement input. The five `rounding` modes match `fp_convert`; nearest_even is
the default. The result has the destination floating-point sort. Use
`float_from_bits` when the input already holds an FP encoding.

Construction requires explicit limits sufficient for the native packing circuit.
Invalid source sorts are errors; unsupported resource ranges return unknown.

### Exact rational constants to floating point

`fp_from_rational` accepts decimal-string `numerator` and `denominator`,
destination `exp` and `sig`, and optional `rounding` (nearest_even by default).
Both small and promoted rational components are rounded exactly once. Negative
denominators normalize normally; zero denominators are errors. Construction
limits and the shared rational-pool capacity apply. The result has the requested
floating-point sort. This route converts constants.

### Function interpretation targets

Typed build and query results include `function_signatures`, listing each
binding index, name, parameter sorts and result sort from the native arena.
When supplying a query interpretation, use either `function: 0` or
`function_name: "f"`. Supply exactly one selector. Both forms receive the same
signature checks, and two selectors resolving to the same native function cannot
supply duplicate interpretations. Exported models retain index-based bindings.

### Floating point to integer bit vectors

`fp_to_bit_vector` takes an earlier `arg`, source `exp` and `sig`, output `width`,
and optional `signed` and `rounding`. Finite in-range values use native rounding.
For exceptional values, discovery lists shared completion functions with
`completion: true`. Supply interpretations through the usual named or indexed
query function bindings. Missing interpretations leave dependent replay unknown.
Completion names are opaque; use the discovered signatures. Resource declines
return unknown and do not select an arbitrary completion result.

### Floating point to exact Real

`fp_to_real` accepts an earlier `arg` and source `exp` and `sig`. Successful finite
conversion is exact. NaN/infinity use a shared Real-valued completion discovered
in `function_signatures`; provide its interpretation through query function
bindings. Missing interpretations and native numeric declines return unknown.
The strict evaluator may require an interpretation for symbolic finite inputs.
Construction limits and cumulative numeric replay admission both apply.

The typed IR construction API also defines `fp_remainder` with `lhs`, `rhs`,
`exp` and `sig`. It accepts F16 `(5,11)`, F32 `(8,24)` and F64 `(11,53)` operands
as matching raw bit vectors or typed floats and returns a typed float. IEEE
remainder uses a nearest-even integer quotient, so the node has no rounding-mode
field. Other formats decline under the current native symbolic boundary.
Construction reserves circuit width, nodes and depth before invoking native FP
builders. Portable runtime verification of this addition is still pending.

Typed `fp_select` nodes use `kind: "min"` or `"max"`, `lhs`, `rhs`, `exp` and
`sig`. Opposite-signed-zero results have two shared, independent BV1 sign choices
per format and operator, one for each argument order. Query planning lists these
as nullary completion functions. Supply their interpretations through the same
named-function model interface used by FP conversions; changing an interpretation
changes replayed zero signs. The adapter delegates ordering and NaN handling to
native min/max. Portable validation of this addition is pending.

Typed strings use `{"op":"string","code_points":[65,0,55296]}` and
`{"op":"string_variable","name":"s"}`. Code points are exact integers from
0 through 196607, matching the native SMT alphabet, including surrogate values.
Use `string_concat` with `lhs`/`rhs` and `string_length` with `arg`; equality and
conditional selection use the generic typed nodes. Query assignments and model
values use `{"kind":"string","code_points":[...]}`. No Unicode normalization
or host string conversion occurs.

Construction and assigned values are admitted before use. Materialized strings
are limited to 4096 elements, with cumulative construction/evaluation limits
also applying. An unassigned symbol's mathematical domain is unrestricted;
resource declines do not assert a length bound. Balanced literal construction
keeps native DAG depth logarithmic. String-bearing direct builds share one native
admitted evaluation memo. Portable validation of these new nodes is pending.

### Typed query export

`query_json` accepts `export_smtlib` with the same typed `source` used by `plan`,
`solve` and `replay`. The complete original query is exported: assertions and
assumptions are active; scopes and labels preserve provenance in `plan`.

```js
const exported = JSON.parse(query_json(JSON.stringify({
  op: "export_smtlib",
  source,
  limits: { output_bytes: 1048576, result_bytes: 2097152 }
})));
if (exported.status === "ok") {
  console.log(exported.smtlib);
  console.log(exported.symbol_map, exported.function_map);
}
```

Symbols, functions and uninterpreted sorts receive distinct names derived from
native identities. `symbol_map[].source_nodes` lists source variable aliases.
`function_map[].declarations` indexes the response's `function_signatures` and
`function_declarations` arrays, including generated completion declarations.
Use these maps to interpret external models; source names can coincide across
native namespaces. The script uses `(set-logic ALL)`, which the consuming SMT
implementation must support.

The export retains `source_sha256`; optional `expected_source_sha256` rejects a
mismatched source. Its assurance is `native_smtlib_serialization`, without a
solver verdict or kernel admission. Serialization is not proof evidence.

Capabilities publish default allowances and ceilings for `nodes`, `edges`,
`numeric_bits`, `name_bytes`, `sort_components`, `work`, `storage`, `output_bytes`
and `result_bytes`. Existing construction limits apply independently. Work and
storage are conservative logical accounts, not hard heap/time limits. Exhaustion
returns `unknown` without partial text or mappings. Excessive ceilings or malformed
fields return `error`. The response-size allowance includes JSON escaping and
reserves common envelope space before final serialization.

### Flat scalar sequences

Typed `ir_json` builds and query sources accept `sequence_empty`,
`sequence_unit`, `sequence_concat` and `sequence_length`. Empty sequences use
`element` with the scalar function-sort schema: bool, integer, real, bit_vector,
float or rounding_mode. Unit/length use an earlier `arg`; concat uses earlier
`lhs` and `rhs`. Elements must be scalar and native element sorts must agree.

```js
const built = JSON.parse(ir_json(JSON.stringify({op: "build", nodes: [
  {op: "bool", value: true},
  {op: "sequence_empty", element: {kind: "bool"}},
  {op: "sequence_unit", arg: 0},
  {op: "sequence_concat", lhs: 1, rhs: 2},
  {op: "sequence_length", arg: 3}
]})));
```

Generic results have `kind: "sequence"`, an owning `element` sort and `elements`
containing ordinary scalar wire values. Float/rounding-mode elements retain
their owning sort alongside the native bit-vector value encoding. BV18 generic
sequences retain every bit pattern; existing strings retain their code-point
encoding. An ITE with a generic sequence branch uses generic output encoding.
Generic concat/length also accept strings; string-specific operations require
string wire operands.

Materialized sequences have at most 4096 elements. Construction charges nominal
128-byte vector slots plus element precision, with independent structural/work
and admitted numeric evaluation budgets. Larger values can need raised
construction allowances; exhaustion returns unknown. These logical reservations
are not hard heap/time quotas. Scalar assignments can replay sequence formulas
and complete queries can be exported. The variable/model extension is described
below; no new solver completeness or theorem admission is claimed.

### Generic sequence variables and exact assignments

The structured sequence adapter accepts a literal with an owning scalar element
sort and scalar value objects:

```json
{"op":"sequence","element":{"kind":"integer"},"elements":[
  {"kind":"integer","value":"-17"},
  {"kind":"integer","value":"23"}
]}
```

Use `sequence_variable` with `name` and `element` to declare an open sequence.
A query replay binding uses `{"kind":"sequence","element":...,"elements":[...]}`
as its value. The owning element sort is mandatory for empty sequences too.
FP and rounding-mode element values use exact bit-vector payloads; the owning
sort supplies their semantic type. Nested and mismatched elements are rejected.
Function signatures and interpretations remain scalar.

Literal construction uses balanced native concatenation. Every embedded scalar
counts toward the request's term-and-binding node ceiling, with additional
native helper-node, precision, depth, retained-slot and work admission. Symbolic
sequence shapes describe construction metadata; they do not constrain the
mathematical length of a variable. Assignment-dependent evaluation uses the
native admitted evaluator and recomputes replay shapes from supplied literals.

Generic model projection retains the source element sort and exact values, then
requires complete original-query assignment replay. Unsupported projections
return `unknown`. This adapter is under native and portable validation; the
earlier flat-constructor runtime checkpoint does not verify this extension.
