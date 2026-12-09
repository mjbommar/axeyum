# ADR-2700: WASM matrix structural work is admitted before recursion

Status: accepted
Date: 2026-12-08

## Context

A cell limit alone admits expensive native symbolic matrix algorithms.
Determinant constructs every branch of a Laplace expansion, even for a diagonal
matrix. Cofactor and adjugate reuse that recursion. Native matrix powers perform
one multiplication per exponent, including for zero-dimensional matrices.
Small requests can therefore run for impractical amounts of time.

## Decision

Reuse the configurable max_evaluation_nodes request budget for structural work.
Before calling the native determinant, cofactor or adjugate, admit raw recursive
visits T(0)=T(1)=1 and T(n)=1+n*T(n-1). Charge T(n) for determinant, T(n-1) for
a valid cofactor and n*n*T(n-1) for adjugate. An empty adjugate needs zero visits.
Compute the recurrence iteratively and stop as soon as the remaining budget is
exceeded; saturate products conservatively. This avoids costly native recursion
and does not introduce a hard matrix-dimension cutoff.

For native linear powers, admit exponent*(1+n*n*(1+2*n)) visits before the loop:
one loop visit plus output and multiply/accumulate visits per multiplication.
An empty matrix still charges each step. Zero exponents need no multiplication
work. Only valid square operations charge work; native non-square and invalid
cofactor-index unknown behavior is preserved.

Native CAS remains the sole arithmetic producer. No native kernel dependency
changes. Limits can be raised through cas_json_with_limits. Bareiss determinant
remains an explicitly selected, cubic numeric route; its operations are not
metered by this recursion count. This is structural admission, not a CPU, heap,
symbolic expansion, expression-size or rational-growth guarantee. Elimination,
symbolic canonicalization and persistent promoted pools remain separate audits.

## Validation

Use small discriminating determinants, signed cofactors, adjugates and powers
with low-budget declines and raised-budget exact results. Preserve empty/one-cell
conventions, zero exponents and invalid shapes/indices. Verify symbolic results
as well as constants. Native catastrophic exponents and determinants are never
run in a mutation population; test extreme parameters only in the arithmetic-free
preflight. Delete each of the four binding admission calls in isolated snapshots:
each deletion must kill exactly one focused test. Run real debug/release Node
and Chromium suites, playground checks and the required workspace library gate.
