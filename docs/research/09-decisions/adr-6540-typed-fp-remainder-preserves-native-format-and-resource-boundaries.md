# ADR-6540: Typed FP remainder preserves native format and resource boundaries

Status: Accepted
Date: 2026-12-12

## Decision

Expose a typed `fp_remainder` node with earlier-node `lhs` and `rhs` references
and explicit `exp` and `sig` metadata. It has no rounding argument: IEEE remainder
uses the nearest-even integer quotient and an exactly representable result.
Accept matching raw bit vectors or typed floats. Return a typed float. Delegate
semantics to native constant folding followed by the validated symbolic builder.

Initially admit F16, F32 and F64, matching the native symbolic format boundary;
other formats return a resource decline even when a constant might be foldable.
This uniform boundary makes resource admission independent of constant folding.
Reserve peak register width, native node allocations and added DAG depth before
construction. Use the existing cumulative width/work/construction admission.
For F16 the peak is the scaled integer width; for F32/F64 it is twice the
significand width plus four. Structural regressions must check actual native
widths, allocations and depth against those reservations.

## Assurance

The node creates no new interpretation or completion functions. NaNs, infinities,
zero divisors, ties and signed zeros follow the native IEEE remainder route.
Existing typed query/model replay retains source association. Resource accounts
are logical reservations, not hard heap/time guarantees. Native tests alone do
not establish browser execution; actual generated debug and release packages
require their own runtime checks. Implementation and structural verification are
in progress; this decision does not claim completed exposure.
