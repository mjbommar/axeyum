# ADR-6840: Typed strings use native flat sequences and shared admitted evaluation

Status: Accepted
Date: 2026-12-12

## Decision

Expose exact string literals as code-point arrays, string variables, binary
concatenation and integer length. Native representation is Seq(BitVec(18));
code points range from zero through 0x2ffff, including values that cannot be
represented as Rust Unicode scalar values. No host string conversion participates
in semantics. Literal construction balances native unit/concat nodes, preserving
order. Generic equality and ITE retain native sort checking.

Track sequence lengths separately from scalar precision. Bound literal and
materialized concatenation length, native allocations, added depth and retained
payload. Unassigned string symbols have unrestricted mathematical domains;
assigned literal values are admitted independently before original-query replay.
Oversized inputs/results return a resource decline rather than adding a semantic
length assertion. Model values use the same exact code-point codec.

String-bearing direct builds share a native admitted evaluation memo and one
cumulative numeric/storage allowance. The new memo entry point retains native
ownership and assignment-invalidation requirements; cache hits admit copying and
failed calls may leave valid intermediate entries. Sequence vectors have no
numeric component precision of their own; element copies retain numeric bounds.
Length-result precision follows the integer length, rather than sequence payload.

## Obligations and limits

Test NUL, alphabet boundaries, non-BMP and surrogate code points, invalid points,
empty/assigned/shared strings, ordering of balanced construction, output length
and retained-value admission, source binding and projected-model replay. The
first typed string workflow does not expose all native sequence element sorts,
regex/lowering APIs or string-specific solver operators. Those remain in scope
for later increments. Browser behavior needs generated-package runtime evidence;
finite examples and native tests alone do not prove complete migration.
