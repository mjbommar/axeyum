# ADR-8480: Attach query-bound miter evidence to BV clausal refutations

Status: proposed
Date: 2026-12-13

## Context

[ADR-0234](adr-0234-real-query-qfbv-faithfulness.md) establishes the
benchmark miter route. The general evidence path can return a verified
DRAT proof while leaving bit lowering in the trusted reduction base.
The solver review reproduced three pure-BV examples where the
independent miter succeeds on the active query.

## Decision

After obtaining a checked clausal proof for an eligible plain BV
query, attempt the independent-reference miter and retain both
refutations when it certifies. Reuse the already produced query proof.
The consumer rebuilds both CNFs against the supplied assertions before
checking their respective refutations. A failed binding or check
returns failed evidence. A reported production/reference divergence is
a soundness alarm.

The initial attempt is admitted at an estimated 20,000 production
Tseitin clauses and capped at 25 ms of cooperative proof-search time,
sharing any tighter caller deadline. The estimate bounds admission,
and construction and completed-proof checking keep their existing
semantics. Unsupported or inconclusive attempts retain the prior
clausal evidence and its uncertified bit-blast step.

## Scope and alternatives

Term enumeration and Alethe keep priority. The portable artifacts are
the two DIMACS/DRAT pairs. A source-level guarantee still depends on the
independent reference encoding and deterministic Tseitin construction.
FP-to-BV lowering and array reduction have their own trust steps and
receive no credit from this raw BV route.

Re-running the query proof search would duplicate already checked work.
Storing a trust flag alone would provide no replayable reduction proof.

The store-value route may also retain the miter over the re-derived
scalar equality. Its array-elimination step still establishes why
the equality follows. The miter cannot replace that source check.
The replay first verifies the original array conjunct and derives its
last-write value equality. It then binds both BV proof subjects to
the equality before checking their refutations.

The miter estimate can discount explicit zero padding on both operands
of a multiplier whose full width is at most 128 bits. It charges the
active partial-product area and a full-width pass. The solver's
production memory-admission estimate continues to charge the full
word width. Construction and proof replay still use the original
terms and their full widths.

The reference miter also accepts Float carriers when all lowered IR
operators are covered. It independently implements NaN canonicalization
on Float-producing terms and handles the bit reinterpretation node.
This checks the IR-to-bit-circuit step. It leaves the front end's
SMT-LIB FP operations and rounding translation in the FP trust step.
