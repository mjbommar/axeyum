# ADR-5840: Function model targets have names and native signatures

Status: accepted
Date: 2026-12-12

## Context

Exceptional FP conversions need shared completion functions with model replay.
Typed query interpretation bindings currently use source declaration indices.
Before adding generated completion declarations, callers need stable target
names and a way to inspect validated signatures.

## Decision

Add `function_signatures` to typed construction and query results. Each row
carries its wire binding index, native declaration name, parameter sorts and
result sort. Derive those signatures from the constructed native arena, with
source declaration order retained, including aliases.

Interpretation bindings accept exactly one non-null selector: the existing
`function` index or `function_name`. Resolve a name only among this request's
declared binding targets. Reject absent, ambiguous or unknown selectors and
retain exact native signature validation. Deduplicate by native FuncId after
resolution so an index/name alias cannot supply two interpretations. Projected
models continue using indices to preserve existing serialized output.

Names and lookup work are admitted before searching. Construction/query input,
model size and cumulative numeric budgets still apply. This increment establishes
model discovery/import plumbing; it does not expose exceptional FP conversions
or invent completion interpretations.

## Validation obligations

Inspect signatures through construction and planning. Replay positive and false
assignments with named functions, and reject ambiguous/missing/unknown selectors
and duplicate index/name aliases. Preserve existing index-based tests and model
round trips. Native tests and actual WASM runtime are separate evidence.
