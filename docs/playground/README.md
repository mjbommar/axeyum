# WASM Solver Playground

Run Axeyum **in your browser** — paste an SMT-LIB query, press Solve, get a
verdict. The solver is compiled to WebAssembly and runs *client-side*: no server,
no solver install, and the query is not sent to a solver service.

This is our answer to "interactive, executable docs" (the Verso / Jupyter
inspiration). Instead of a notebook kernel, the reader runs the **actual solver**
— so a playground example can't silently drift from the code, because it *is* the
code. See the rationale in [internals/documentation.md](../internals/documentation.md).

## Two pages

- **[`index.html`](index.html)** — the free-form multi-theory solver: paste an
  SMT-LIB query or session, inspect model/proof responses, or optimize integer
  and unsigned-bit-vector objectives. Solving runs in a dedicated worker;
  Cancel terminates the current computation and reloads the engine.
- **[`exercises.html`](exercises.html)** — the **self-checking exercise widget**
  for the [K-12 curriculum](../curriculum/k12/README.md): pose → student answers →
  the real solver grades by *replay* ("find x") or *assert-the-negation*
  ("is it always true?"), with solver-checked verdict feedback. The current
  exercise page displays verdict feedback; the free-form page also exposes
  session models and proof output.

## Try it

Open [`index.html`](index.html) from a built docs site (or any static server).
A starter query is pre-loaded:

```smt2
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(assert (= (bvadd x #x01) #x00))
(check-sat)
```

Expected: **`sat`** (the internally replayed witness is `x = #xff`, although
the single-verdict mode displays only the verdict). Select Session and add
`(get-model)` or `(get-value (x))` to see the witness. Toggle to the
contradictory variant for **`unsat`**. The wide product also has a replayed
witness through preprocessing. Set the timeout to zero for a classified
**`unknown`** resource outcome.

## Status

The playground UI ([`index.html`](index.html)) is complete and ships with a
graceful fallback: until the WASM bundle is built, it explains how to enable
live solving and still lets you read/edit examples. The binding crate
([`crates/axeyum-wasm`](../../crates/axeyum-wasm)) is a workspace member. Host
tests exercise real SAT/UNSAT queries, models, and optimization. CI compiles the
full pure-Rust solver for `wasm32-unknown-unknown` and executes shared runtime
checks under Node. The same cases have a browser smoke page in `scripts/`.

The group examples demonstrate order, membership, standalone orbit, stabilizer,
and resource refusal. A successful group result enables **Check group receipt**,
which submits its receipt through the same worker for independent native replay.
The button is disabled during a query and after a refusal or a completed check.

The candidate **integer Smith form** and **integer Hermite form** examples use
exact integer matrices. **Check algebra receipt** retains the originally
submitted matrix independently of the returned receipt, even after editing the
query. A successful native replay reports `kernel_admitted:false`. The normal-
form route has shared work/storage/cell/iteration and output admission; it does
not use the solver timeout. Actual browser validation of this candidate remains
pending. See [integer normal forms](../user-guide/wasm-cas.md#integer-normal-forms-isolated-candidate)
for the domain, request shape, limits and assurance contract.

## Build the bundle (activation)

```sh
# one-time
rustup target add wasm32-unknown-unknown
cargo install wasm-pack --version 0.14.0 --locked

wasm-pack build crates/axeyum-wasm --target web \
  --out-dir ../../docs/playground/pkg --out-name axeyum_wasm --release

# serve the docs (the page needs to be over http for ES-module imports)
python3 -m http.server --bind 127.0.0.1 \
  --directory docs/playground 8080   # → http://127.0.0.1:8080
```

`wasm-pack` emits `docs/playground/pkg/axeyum_wasm.js` + `.wasm`; the page
imports them automatically. (`pkg/` is generated — git-ignore it.)
The output directory is relative to the binding crate, which is why the build
command uses `../../docs/...`. For the tested toolchain, deployment boundary,
CI-equivalent smoke, and troubleshooting, see the
[WASM user guide](../user-guide/wasm.md).

## How it works

```mermaid
flowchart LR
    ta["SMT-LIB textarea"] --> js["index.html (JS)"]
    js -->|"request"| worker["solver-worker.js"]
    worker -->|"verdict / session / optimization"| wasm["axeyum_wasm.wasm<br/>(pure-Rust full solver)"]
    wasm -->|"JSON response"| worker
    worker -->|"response"| js
    js --> out["verdict panel<br/>sat / unsat / unknown"]
    classDef a fill:#eef,stroke:#557;
    classDef w fill:#e7f6e7,stroke:#2e7d32;
    class ta,js,out a;
    class wasm w;
```

The binding uses the native full pure-Rust SMT-LIB front door. A `sat` retains
original-query replay checks. Session mode displays ordered models, values,
cores, checked Alethe proofs and explicit unsupported/error responses. Enable
`:produce-proofs` or `:produce-unsat-cores` before requesting those artifacts.
An UNSAT verdict without an artifact is not itself a portable proof.

Optimization has independent (`box`) and priority (`lex`) modes. Priority mode
stops after the first objective without a finite optimum. Values are exact
decimal strings; the API does not return an optimality certificate or model.
Search budgets are cooperative and per query/objective. Cancel terminates the
worker, discarding the computation, and starts a fresh engine. Query text stays
in the page. See the [WASM guide](../user-guide/wasm.md) for API contracts.

## Why this is the right interactivity for Axeyum

- **WASM over Jupyter** — no kernel server; the solver is Rust, so WebAssembly is
  the native fit, and it runs entirely client-side (great for static docs / CI).
- **Real engine over canned output** — examples execute the committed solver, so
  they stay correct by construction (the Verso spirit, solver-flavored).
- **Pure Rust** — the `full` solver feature includes no native oracle or C/C++
  dependency. Browser clock handling follows ADR-0017 and ADR-2201. Bundle size
  and latency remain measured deployment questions.


The isolated **circle homology** and **integral torsion** examples use
`integral_homology` over the integers. **Check algebra receipt** retains the
submitted source and domain for independent replay, even if the editor changes.
These examples await host and actual WASM/browser validation. Native receipt
checking reports `kernel_admitted: false`; quota refusal publishes no partial
certificate. See [integral homology](../user-guide/wasm-cas.md#integral-homology-isolated-candidate).

## Typed term construction and evaluation

Select **Typed terms (JSON)** or choose the bit-vector examples. The worker calls
`ir_json` to build a request-owned Bool/BitVec/Int/rational Real DAG, inspect its native sorts and
canonical node indices, and evaluate closed terms. References name earlier
positions in the request. Bit-vector values use full-width MSB-first binary
strings, including the 129-bit example. Symbol-dependent evaluation returns
`unknown`. Results carry the request hash and native evaluation assurance.

`{"op":"capabilities"}` lists the implemented node/operator population and
fixed byte, node, width, depth and cumulative admission limits. Resource
ceilings return `unknown`; Cancel terminates the worker. Raw native indices in
a response are diagnostic values scoped to that request. The current slice
covers Bool/BitVec builders, checked integer/rational arithmetic and typed conversions; arrays, FP, quantified construction
and query workflows remain separate implementation work.

The shared Node/Chromium runtime cases compare finite independent BigInt
results, type/source distinctions and admission outcomes on the actual generated
module. These comparisons are regression evidence; they do not admit theorems.

Integer literals and computed values use signed decimal strings. Native checked
arithmetic keeps its range and operator distinctions: wide operands support the
native exact wide rules; an overflowing narrow calculation or unsupported
magnitude combination returns row-level `unknown`. Integer symbols retain
unrestricted domains and remain unevaluated without assignments. Precision
growth, literal decoding, retained storage and work share the typed-term budget.
The native zero-divisor completion is an evaluation convention. It is not a
universally proved value for an underspecified SMT operator.

Integer-to-BV nodes use `{op:"int_to_bit_vector",arg,width}` to take the exact
low bits of an earlier integer, including negative and wide values. Reverse
nodes use `{op:"bit_vector_to_integer",arg}`; native checked-range declines
stay `unknown`. Conversion admission charges source precision and destination
width before evaluation. These isolated candidate additions still require their
actual target/runtime and final integration gates.

Choose **exact rational terms** for the typed Real example. Rational literals
use `{op:"real",numerator:"3",denominator:"-6"}` and normalize to exact decimal
components with a positive denominator. The native checked field operations
can return row-level `unknown`; a wide literal does not opt every operation
into arbitrary-precision arithmetic. Rational floor and integrality are exact;
integer-to-real retains the native checked input support. Real symbols keep
unrestricted domains and remain unevaluated without assignments.

Numerator/denominator decoding, normalization and intermediate precision share
the request budget. Wide literals use the same native rational pool as the
CAS; a native promotion-capacity refusal returns `unknown`. No pool handles
cross the wire. The division-by-zero completion belongs to native evaluation,
not a universally proved choice for an underspecified SMT operation.

## Query planning and assignment replay

Choose **query plan** or **assignment replay**. The worker calls `query_json`
with an owned `source` containing typed `nodes`, scopes, assertions and
assumptions. Entry and target indices name source nodes. Scope0 is the root;
additional scopes name earlier parents. Scopes carry provenance and every
assertion and assumption stays active. Full, support and exact plans report
kept/dropped entries with their original roles and labels.

Replay accepts literal `bindings` to variable nodes, and optional
`real_div_zero` numerator/quotient rational interpretations. It checks all
original terms, including dropped terms. An unsatisfied term returns
`rejected`; missing dependencies, native declines and resource ceilings return
`unknown`. Assignments are bounded again before arithmetic; symbolic metadata
does not restrict variable domains. Native checking assurance and source
digests accompany the result. Structured search uses native scalar dispatch;
a SAT model is published only after its projected assignment satisfies the full
original query. UNSAT remains a native solver verdict without an exported proof.

Algebraic real bindings carry low-degree-first integer polynomial coefficients
and strict rational lower/upper endpoints. Import independently checks root
isolation; model projection checks the native descriptor again. Decimal parsing,
normalization, exact projection and replay share one numeric allowance. Root-
dependent arithmetic uses native admission rather than rational size estimates.
Capabilities report the numeric ceilings and replay reports cumulative logical
usage. These estimates are not hard heap or wall-clock bounds. Algebraic division
can still decline; aggregate/function model values remain outside this schema.

The source SHA-256 covers the canonical typed source object; an optional
`expected_source_sha256` binds replay to a prior plan. The raw request digest
also captures proposed values. Native structural FNV64 keys are exposed for
cache/plan inspection with exact decimal-string counters. Labels remain part
of source identity even when a structural key stays unchanged.
