# ADR-5340: WASM construction accounts are explicit and bounded

Status: accepted
Date: 2026-12-11

## Context

Native FP arithmetic expands into BV circuits with intermediate widths and
linear-depth helpers. Fixed construction accounts suitable for elementary terms
cannot be assumed sufficient for every native arithmetic format. Admission must
precede expansion, and an explicit larger allowance must cover original replay.
This decision supplies construction policy; it does not expose FP arithmetic.

## Decision

Direct `build` accepts optional `limits`; query sources accept optional
`construction_limits`. Both use one schema for native-node reservations,
expanded depth, cumulative reserved bits and squared-bit work. Omitted fields
retain existing defaults. An absent source policy is omitted from canonical
serialization, preserving existing source digests.

| Account | Default | Hard ceiling |
|---|---:|---:|
| native_nodes | 16384 | 131072 |
| depth | 128 | 4096 |
| cumulative_bits | 262144 | 67108864 |
| work | 100000000 | 10000000000 |

Zero allowances are valid and can refuse nonempty work. Policies above a hard
ceiling are input errors; admitted policy exhaustion is `unknown`. Request bytes,
source-node count, peak width, scope depth, traversal limits, numeric evaluation,
model output and solver budgets retain their independent limits. These accounts
are logical reservations, not hard heap/time guarantees.

Use the same selected policy for source-plus-binding preflight, assigned-value
shape reconstruction and original-query replay planning. Query work includes its
existing conservative traversal/repeated-evaluation estimates. A larger policy
does not omit dropped original assertions or weaken completeness checks.
Capability defaults and ceilings derive from the same policy definition.

## Validation

Tests cover default depth refusal, explicit deeper construction and original
replay, zero work/storage/node refusals and hard-ceiling rejection. Native and
portable validation are pending. Arithmetic-specific expansion bounds, isolated
controls and runtime evidence remain separate obligations.
