# ADR-7340: Native SMT-LIB export has explicit resource admission

Status: Accepted
Date: 2026-12-12

## Context

ADR-7240 permits an output sink to stop appends. Before a public WASM route can
use it, planning metadata, source names, sort expansion and exact numeric
formatting also require admission. Final output length alone is insufficient.

## Decision

Add native `write_script_with_limits` with typed `ExportLimits` and
`ExportLimit` outcomes. Admit reachable nodes and argument edges before growing
planning structures; admit names before cloning and sort components before
recursive legacy formatting. Traverse sort structure iteratively and decline
nesting beyond 128. Inspect promoted rational component metadata before cloning
or decimal conversion. Charge numeric formatting live for each rendered
occurrence, not only once per distinct DAG value. Bound output appends and
return no partial script on failure.

Storage reservations are cumulative logical units: node/edge metadata, escaped
name copies, sort formatting, numeric scratch and possible output-capacity
growth. Work includes planning, naming collision probes, numeric formatting and
output. These are explicit conservative accounts, not exact allocator usage,
CPU instruction counts, a wall-clock deadline or hard process limits. Overflow
and address-space constraints decline. Only reachable terms consume population
allowances; an unrelated arena population is not the authority.

Keep the existing unlimited writer API. Sort function declarations by borrowed
names instead of allocating names during comparison. No new operators,
certificate checks, proofs or universal round-trip support are established.

## Validation and remaining obligations

Use ordinary valid terms to test each allowance, exact output boundaries,
promoted decimal work, unused arena terms and overdeep sort refusal. Preserve
full native package and Clippy checks. Isolated guard-removal controls and
portable resource validation remain necessary. The WASM adapter also needs
source/name/model mapping and semantic-fragment review before public exposure.
