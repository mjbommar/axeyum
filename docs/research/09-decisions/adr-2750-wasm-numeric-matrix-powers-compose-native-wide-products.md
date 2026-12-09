# ADR-2750: WASM numeric matrix powers compose native wide products

Status: accepted
Date: 2026-12-08

## Context

The native symbolic Matrix::pow algorithm multiplies once per exponent. Its
structural admission prevents runaway work, but cannot make large finite-order
exponents practical. Numeric matrices also unnecessarily retained bounded-only
input precision even though native mul_wide already supplies exact products.

## Decision

For positive powers of fully numeric square matrices, orchestrate repeated
squaring in the WASM binding using native Matrix::mul_wide. Evaluate closed
rational entries with the existing admission context. Every accumulator product
and factor square goes through the existing numeric matrix-product admission
before native arithmetic. Charge one node visit per exponent-bit loop even
for empty matrices. Skip the unused final square. No rational arithmetic is
duplicated, and no native/kernel dependency is changed.

This exposes exact wide input, intermediate and output rationals for matrix
powers. A u32 exponent takes at most32 loop visits and63 matrix products.
Effective resource profiles remain replayable; estimates may decline before
producing very large results. A native arithmetic refusal remains unknown.

Zero exponent and non-square shape rejection do not evaluate unused entries;
conversion still validates shape, literal syntax and literal admission. Zero
exponent returns the native identity. Closed expressions which cannot evaluate
numerically retain the native symbolic power representation when bounded.
Non-numeric powers use the existing admitted linear algorithm. Promoted values
mixed with symbolic entries still decline explicitly outside the native route.
A computed formal expression is not a definedness or kernel theorem claim.

## Validation

Compare small dense signed matrix powers against independent naive BigInt
iteration. Cover wide fractions and output reuse, wide shear matrices, maximum
u32 powers of unit/rotation/nilpotent/empty matrices, and input/loop/product
budget boundaries with raised-budget positive controls. Preserve zero-exponent
unused-entry behavior, malformed literals, invalid shapes and symbolic fallback.

Mutation populations use only safe small exponents: delete the shared numeric
power product admission or loop visit and require exactly one focused test to
die. Keep the existing structural mutation's symbolic-power control effective.
Execute actual debug/release Node and Chromium suites and the new worker example.
Run workspace libraries separately from the unchanged live kernel dependency
frame. Symbolic expansion, clone-byte amplification, elimination and persistent
pool growth remain separate resource work; this is not a hard heap/time cap.
