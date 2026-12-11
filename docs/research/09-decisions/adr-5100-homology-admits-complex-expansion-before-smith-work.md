# ADR-5100: Homology admits complex expansion before Smith work

Status: implementation in progress
Date: 2026-12-10

## Context

ADR-5000 admits integer normal forms and source-bound replay. Homology must first
expand canonical simplicial complexes and build their integral boundaries. The
existing62-vertex subset-mask guard and checked dense shape products do not
establish cumulative arithmetic/storage admission. The foundational DAG requires
semantics and evidence contracts before new exposure.

## Decision

Add admitted complex/boundary prerequisites under homology::admitted, sharing the
caller-owned NormalformBudget with later reduction, replay and projection. Keep
existing native entry points available. Preserve sorting/deduplication, complete
face closure, deterministic row/column ordering and the alternating boundary
signs. An admitted Boolean counter replaces fixed-width subset enumeration;
work/storage refusal limits expansion without an arbitrary smaller dimension cap.

Charge source copies/sorting, counter/subset traversal, repeated face attempts,
ordered-set metadata, row indexes, deletion scratch and dense grids before the
corresponding operation. Borrow canonical row keys rather than clone them.
Numeric-cell admission and actual CasExpr payload admission conservatively cover
the boundary representation; conversion into integer grids spends allowance
again. Quotas are cumulative; temporaries are not refunded. Nominal accounting
is distinct from a hard allocator or deadline.

These APIs return canonical complexes/boundaries only. They do not produce or
verify homology, imply kernel admission, or expose a WASM route. Full homology
still requires independent expected-complex identity, complete dimension coverage,
chain composition, source-bound Smith identities/unimodularity/shape, invariant
recomputation, shared imported/publication replay and wire admission. Relative,
cohomology and persistence routes require their own contracts.

## Validation

Compare ordinary complexes and boundaries with existing native semantics; use
quota predicates with positive controls and repeated calls under one allowance.
Run native check/Clippy/focused/full CAS and isolated ordinary guard controls;
then broad/kernel integration. Actual WASM builds and Node/browser/UI checks
remain requirements for exposure, not conclusions of this prerequisite.

## Engine composition implementation

The separate admitted::engine stage composes these prerequisites into complete
integral homology receipts. It carries the canonical complex and exact full
degree populations, replays each Smith receipt against an independently rebuilt
boundary, checks chain compositions with checked integer arithmetic, recomputes
counts/Betti/torsion/Euler, and compares all claims. Source copies, containers,
scans, arithmetic and independent publication replay share the same allowance.
The earlier prerequisite APIs still only construct complexes and boundaries.
Engine implementation does not itself establish validation, kernel admission
or WASM exposure; all native/control/broad/runtime gates remain required.


## Coefficient-homology replay scope

Before exposing coefficient homology, bind the outer F2/Q dimension and exact
rank/Betti degree populations to the independently supplied complex. Wrapped
integer replay establishes its own scope; it does not substitute for checking
the outer coefficient population. Add this native prerequisite separately
from admitted rank algorithms and the eventual coefficient WASM adapter.
