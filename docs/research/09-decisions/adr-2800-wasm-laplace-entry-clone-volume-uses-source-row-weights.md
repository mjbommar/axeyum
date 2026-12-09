# ADR-2800: WASM Laplace entry clone volume uses source row weights

Status: accepted
Date: 2026-12-09

## Context

Raw recursive-visit admission does not account for large entry trees or names.
A large variable name in an8x8 matrix can be cloned thousands of times even
though Laplace recursion fits the default node budget. Cell counts and name
character counts do not cover this amplification.

## Decision

Add max_matrix_entry_clone_bytes to CAS admission: default67108864, a u64
decimal string. Validate it before request decoding and include it in effective
profiles. Before native determinant/cofactor/adjugate execution, admit nominal
source-entry cloning volume for grid/minor construction and raw Laplace entry
clones. Keep the existing recursive-visit guard first. Resource exhaustion or
checked estimate overflow returns unknown/cas_matrix_entry_clone_budget.

A source entry's portable payload is64 bytes per CasExpr node plus native
variable-name UTF8 bytes, including injective renaming. Rational handles do not
clone the promoted-value pool. Report the node weight through capabilities.
The weight is independent of target pointer size. It is not an allocator or
exact heap measurement.

Inside cofactor_det, source row weights are C(1,0)=1, C(n,0)=1 and
C(n,r)=(n-1)*(1+C(n-1,r-1)). Determinant adds one full-grid clone. Cofactor
adds a full-grid clone plus a minor clone and its recursive cost. Adjugate
sums the costs of all native cofactors: each source row's coefficient is n*n
plus (n-1) times the sum of its surviving minor-row weights, including minor
construction. Columns are symmetric inside each recursive determinant.
Use checked arithmetic and stop on overflow; never saturate into an admitted
maximum budget. This keeps row-sensitive requests usable without imposing a
fixed size cutoff or a worst-row multiplier on every entry.

Zero-dimensional operations and invalid shapes/indices retain their existing
semantics. Native CAS remains the only mathematical producer. No native or
kernel dependency changes. New raw operator nodes, canonicalization, rendering,
allocator overhead, other native cloning and persistent pools remain outside
this estimate; it is not a universal heap, byte or CPU cap.

## Validation

Compare closed-form costs with an independent recursive trace of native clone
actions across small matrices and all their cofactors. Account for nested AST
variants and UTF8 bytes using the same portable node weight on every target.
Exercise exact budget boundaries, native positive results, row-position and
Unicode contrasts, strict profiles and empty/invalid cases. Test the dangerous
large-name case only in the arithmetic-free estimator. In an isolated snapshot,
delete clone-volume subtraction and require exactly one focused test to die.
Run actual debug/release Node/Chromium and the required host/workspace gates.
