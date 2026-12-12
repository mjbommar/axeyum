# ADR-7040: SMT-LIB export preserves promoted rationals and nullary term sorts

Status: Accepted
Date: 2026-12-12

## Context

Typed IR export must handle values already accepted by native construction.
The writer reads RealConst numerator/denominator through i128-only accessors,
which panic when the corresponding promoted component is larger. Its generic
application renderer also omits the owning sort on empty sequences and renders
nullary function applications with an empty argument list.

## Decision

Render rational components from the shared exact rational representation,
retaining Real-typed decimal numerals, positive denominators and explicit signs.
Promote parsed decimal literals through the shared exact numeric allowance and
rational pool when the small path does not fit. Admit denominator precision and
storage before construction; resource or pool exhaustion is an explicit
ResourceLimit result, preserving the front door unknown outcome. Remove
fractional trailing zeros before materialization.
Emit empty sequences with their qualified owning sequence sort. Emit nullary
function applications as their function identifier. Keep the existing shared
DAG naming and ordering contract.

## Obligations

Use ordinary values to test large positive/negative numerators and denominators,
empty sequences of multiple element sorts and nullary function applications.
Compare exported/reparsed semantics and ensure supported small cases retain
canonical output. Native serialization fixes do not establish a WASM export API:
output/work/storage admission and portable execution remain separate work.
No universal round-trip or external-solver coverage follows from finite tests.
