# ADR-8240: Typed WASM arrays preserve owning sorts and replay original models

- Status: Proposed
- Date: 2026-12-12
- Depends on: ADR-8040, ADR-5200

## Decision

Expose flat scalar array variables, constant arrays, select and store as owned
JSON DAG nodes. Constant defaults, store indices and values refer to earlier
request nodes. Array equality and conditionals use the existing typed operators.
Index and element sorts cover the six admitted scalar sorts. Nested and opaque
components remain on the migration queue rather than being silently coerced.

Model and replay literals carry both owning component sorts, a default scalar
literal and an ordered list of index/value overrides. Import uses the native
admitted constructor and stores, so duplicate semantic keys implement ordered
last-write semantics. Exact algebraic Real descriptors use independent existing
root checking. Projection preserves exact promoted values and physical FP/RMode
bits at their declared sorts. It emits deterministic native entry order.

Use native admitted evaluation for every DAG containing an array node. Reserve
retained map slots and conservative entry bounds during construction, including
conditional copies;charge entry counts toward binding/model populations. Parse,
copy,compare,normalize and project under the same cumulative native allowance.
Reject compound payloads before recursive scalar parsing. Preserve source IDs
and digest binding. A solver SAT result is published only after admitted replay
of the complete original query;native UNSAT retains its existing assurance.

## Evidence required

Build/store/select and assignment replay across all36 scalar component pairs;
finite-domain extensional equality;wide keys and promoted payloads;FP/RMode
owning metadata;algebraic keys;conditional maps;wrong types,missing bindings,
false assertions and source mismatches. Discriminate population,retained storage,
precision and work limits with positive controls. Delete selected guards only
in isolated snapshots. Require native tests,Clippy,Rust1.88 target checking,
and actual Node/Chromium debug/release execution before calling the route
portable-validated. No full migration or kernel proof follows from this ADR.
