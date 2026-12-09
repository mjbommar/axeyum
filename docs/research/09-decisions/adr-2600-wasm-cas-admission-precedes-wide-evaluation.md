# ADR-2600: WASM CAS admission precedes wide evaluation

Status: accepted
Date: 2026-12-08

## Context

A small request for2^4294967295 can trigger enormous native exact arithmetic.
Output limits and a pool-entry count do not bound an individual promoted value.
Many intermediate values can also consume substantial append-only pool memory.
JSON decoding itself preceded every existing per-domain admission check.

## Decision

Keep cas_json and its request/schema format, with explicit default admission.
Add cas_json_with_limits(request_json, limits_json), returning the effective
resource profile. It can raise or lower defaults without changing native
arithmetic semantics. Limit configuration text to8192 UTF8 bytes before parsing;
limit the request before serde decoding. The WASM ABI has already converted
incoming strings at that point, so this does not bound initial marshalling.

Defaults:64MiB request bytes,315000 significant integer-literal characters,
1048576 estimated component bits,100000 evaluation AST nodes and67108864 total
estimated work bits (the last is a u64 decimal string). Literal admission covers
rational components and arbitrary-precision GCD operands before integer parsing.
Leading signs/zeros do not consume significant-character admission; malformed
integers still use native parsing when admitted.

Before scalar eval, closed normalization and closed numeric matrix-entry eval,
estimate rational numerator/denominator widths and cumulative intermediate
volume. Bounded small arithmetic can establish tighter exact estimates. Powers
use exponent-width estimates and a repeated-squaring volume allowance;0/±1
remain fast at the u32 exponent limit. Saturation conservatively declines.
The preflight can recognize missing bindings, unsupported heads and zero
denominators without evaluating a huge prefix; denominator-first ordering is
preserved. Native evaluation remains the only
producer of returned numerical values.

Admission failures are typed unknowns. Conservative estimates can decline
valid computations; callers may raise a profile. They are not CPU instruction,
heap, deadline or exact normalized-size promises. Literal normalization and
interning occur before growth estimation. Persistent pool growth across calls,
symbolic transformation expansion and matrix product/elimination intermediates
remain separate resource-audit work. All closed numeric entries across a matrix request share
one admission context. Do not describe this as a universal memory cap.

## Validation

Preserve native small/wide answers and total power/undefined-division behavior.
Pair every admission decline with a positive control. Demonstrate UTF8 byte
admission before malformed-request decoding, literal/node and cumulative-volume
admission, large powers declining before evaluation, and configured admission
through the actual worker. Mutation uses a safe2^256 counterexample under a
128-bit estimate budget: delete the growth guard and exactly one test must die.
Never mutation-test the catastrophic exponent itself. Execute actual debug and
optimized Node/Chromium suites and maintain the native/kernel source frames.
