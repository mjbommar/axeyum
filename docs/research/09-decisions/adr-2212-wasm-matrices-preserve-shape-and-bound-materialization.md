# ADR-2212: WASM matrices preserve shape and bound materialization

Status: accepted
Date: 2026-12-08

## Decision

Add a `matrix` domain to `cas_json`, reusing its structured expressions, exact
rational strings and injective variable mapping. The domain request contains
`operation` and optional u32 `max_cells` (default one million). Operation names
and their capabilities catalog share one typed macro definition.

Matrices carry u32 `rows`, u32 `cols`, and row-major `data`. This preserves
zero-row/zero-column shapes that nested arrays cannot distinguish. Validate
data length using a u64 product before target-width conversion so malformed
huge shapes agree between native and wasm32. Malformed shapes are errors;
native algebraic declines and materialization/dimension limits remain unknown.

Expose native constructors, transpose, ring operations, Hadamard/Kronecker
products, powers, determinant/Bareiss/cofactor/adjugate/trace, rational row
reduction/rank/solve/null space/LU, QR and Cholesky. Inverse uses the existing
rational solve against identity. No new matrix algorithm or kernel theorem
producer is introduced. Results are computed, not certificates. Property flags
are explicitly named `*_recognized`: false is failure to recognize a property,
not a mathematical refutation.

## Allocation contract

Before native allocation, bound each input/output grid's cells and each axis by
max_cells, and require target dimensions to fit u32. Bounding axes is necessary:
a billion-by-zero grid has no entries but elimination can allocate a billion
row vectors. Preflight multiplication/Kronecker output dimensions, augmented
solve/inverse widths, null-space worst-case basis size and QR's square factor.
This is a conservative materialization admission rule; callers can raise the
ceiling. It is not a hard byte-memory or time bound, nor a count of every
simultaneously live matrix. Some algebraic routines have much larger computation
cost than their grid size, including symbolic cofactor expansion. Worker
termination remains cancellation.

## Verification

Host controls cover known exact inverse/determinant/rank, malformed grids,
zero shapes, constructor ceilings and target-dimension overflow. Shared actual
WASM checks reconstruct inverse, solve, LU, null-space, QR and Cholesky results,
check target-width-independent malformed inputs, zero-axis ceilings, unsupported
symbolic elimination and variable hygiene. The playground exposes an exact
inverse example through the existing CAS worker mode.
