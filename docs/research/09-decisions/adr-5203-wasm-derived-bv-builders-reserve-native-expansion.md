# ADR-5203: WASM derived BV builders reserve native expansion

Status: Accepted
Date: 2026-12-11

## Decision

Extend the request-owned typed DAG with native zero/sign extension, constant
rotation, repetition and explicit unsigned width coercion. Add the native
signed/unsigned addition, subtraction and multiplication overflow predicates
and signed-negation overflow predicate. Native constructors and evaluation
remain the semantic authority; no second evaluator or new IR operator is added.
References remain earlier request indices, values stay full-width binary
strings, and all symbol-dependent expressions remain unevaluated.

Derived builders can allocate many nodes behind one request node. Before
construction, reserve their native application/constant upper bounds, peak
internal bit width and additional DAG depth. The existing precision account
can overestimate a result's width; it must never underestimate an internal
intermediate. Store output precision separately from a builder's peak charge,
so later consumers of a narrowed BV or a Boolean result do not inherit the
wide intermediate reservation. Reserve at most16,384 native nodes per request in addition to the
existing2,048 request-node ceiling. Charge cumulative storage and squared-bit
work for the full allocation reservation, with at least one result-row charge
for identity builders. Interning does not refund preflight reservations.

| Native builder | Allocations reserved | Additional depth | Peak precision |
|---|---:|---:|---|
| zero/sign extension | 1 | 1 | source + extension |
| constant rotation | 1 | 1 | source |
| unsigned coercion | 1 | 1 | max(source, destination) |
| repetition by n >= 1 | n - 1 | n - 1 | n * source |
| unsigned addition overflow | 6 | 4 | source + 1 |
| signed addition overflow | 8 | 5 | source |
| unsigned subtraction overflow | 1 | 1 | source |
| signed subtraction overflow | 9 | 5 | source |
| negation overflow | 2 | 1 | source |
| unsigned multiplication overflow | 3 | 2 | source |
| signed multiplication overflow | 7 | 6 | 2 * source |

The bounds follow the current native builder definitions; any change to their
expansion must revalidate these reservations. Ordinary checked arithmetic
precedes native construction, including overflow of count/width arithmetic.
Zero repetition and zero coercion width are input errors. Excess peak width,
expanded depth, native allocation, cumulative bits or work return unknown.
Rotation amounts normalize natively modulo operand width, including zero and
the maximum u32 amount. Zero extension amounts and repetition by one retain
their native meaning; same-width coercion and repetition by one share identity.

## Validation and boundaries

Native tests compare actual allocation deltas and TermStats depth with the
reservations, check exact structural results and overflow corners, and check
refusal boundaries before construction. A scratch deletion of the native-node
admission guard must kill exactly its dedicated test. Independent finite
bit-string/BigInt cases must run on actual Node and Chromium WASM in debug and
release, with the complete generated package. Syntax and static reachability
checks alone are not execution evidence or coverage parity.

No proof checker, mathematical certificate or kernel admission changes. Query
construction, assignments, rewriting/lowering and other typed sorts remain
separate extensions under the foundational DAG.
