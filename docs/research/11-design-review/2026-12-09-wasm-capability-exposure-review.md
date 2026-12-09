# WASM capability exposure review — 2026-12-09

This is a scoped source review and a list of further work, not a claim of complete
native API coverage. The overall objective remains to expose as much useful
Axeyum functionality as the WASM runtime can support. A successful group endpoint
does not close that objective.

## Current boundaries

The current binding dispatch is defined in
[the WASM library](../../../crates/axeyum-wasm/src/lib.rs) and
[the CAS request catalog](../../../crates/axeyum-wasm/src/cas.rs).
The public native CAS module surface is declared in
[the CAS library](../../../crates/axeyum-cas/src/lib.rs).
Module availability alone establishes neither a JSON route nor admitted execution.
A symbolic expression bearing a function name is also not evidence that its native
algorithm is exposed.

The main-checkout group bridge exposes admitted order, membership, standalone
orbit, stabilizer and receipt-checking operations. Its debug/release Node and
Chromium checks and playground checks have passed. The isolated
`agent/wasm/group-abelian-admission` branch adds direct abelianness production and
replay. That extension has passed host and both debug/release Node/Chromium/playground
validation and its additional wire replay guard controls. These are separate source frames. Neither runtime checkpoint implies
completion of the live workspace or full kernel gates.

## Source-backed candidates for further review

The following native entry points exist. Their inclusion here is a review target,
not a conclusion that an entire module is absent from every existing route. A
complete exposure audit still needs to map all nested request catalogs and native
call sites, including aliases and indirect dispatch.

| Native family and source | Observed basis | Required work before a new public route |
| --- | --- | --- |
| [Permutation-group enumeration](../../../crates/axeyum-cas/src/permgroup.rs) | Public coset, Cayley-table, center, derived-subgroup and conjugacy-class producers; several use fixed enumeration bounds. The Cayley producer allocates a square table. | Admit retained permutation images, canonical keys, frontier nodes and table cells before growth. Charge construction and replay cumulatively. Recheck source action, subgroup relationships and complete claimed sets. A fixed enumeration count alone does not bound degree-dependent storage. |
| [Matrix groups](../../../crates/axeyum-cas/src/matgroup.rs) | Public generator constructors and action certificates connect matrix groups to permutation groups. | Review action construction before entering the already-admitted permutation-group path. Define matrix/field encoding, action-point volume, arithmetic work and certificate projection limits. The downstream budget cannot admit an upstream allocation retroactively. |
| [Character tables](../../../crates/axeyum-cas/src/chartable.rs) | Public cyclotomic operations, character-table certificates/checking, and an abelian-group table producer. | Review conductor-dependent coefficient growth, exact wide-value conversion, table dimensions and replay costs; preserve source group and table identities. Do not infer resource admission merely from a checker existing. |
| [Cofactor reduction](../../../crates/axeyum-cas/src/groebner_cert.rs) | Public reduction APIs already have reduction-step, pair-iteration, basis-size and per-polynomial term limits. | Determine which limits are shared across a request, and admit coefficient widths, aggregate retained terms and output cofactors. Specify statement binding and independent equality reconstruction before publication. Existing native limits are a useful starting point, not proof of an end-to-end wire budget. |
| [Simplicial homology](../../../crates/axeyum-cas/src/homology.rs) | Complex construction expands faces; boundary matrices, homology production and verification are public. The constructor's dimension restriction protects its subset representation. | Admit face expansion, retained vertices, boundary cells and elimination intermediates before growth. Bind canonical input complexes and verify the claimed result. A representation-width guard does not establish an interactive work bound. |
| [Number fields](../../../crates/axeyum-cas/src/numberfield.rs) | Public number-field construction and exact element operations over wide rational coefficients. | Review minimal-polynomial validation, coefficient growth, reduction work, retained field identity and exact input/output conversion. A proposed shared rational pool is a design possibility, not a measured optimization here. |
| [Binary-extension traces](../../../crates/axeyum-cas/src/gf2_extension.rs) | Public trace/shard functions and a limit profile covering field degree, polynomial degree and candidate population. | Review coefficient/report/shard volume, candidate work, combination replay and source identity. Preserve each report's exact mathematical scope; a tested-order exclusion must not become an unrestricted conclusion. |

The requirements column describes proposed admission and evidence obligations.
It does not assert that every listed native checker has been reviewed or that any
particular route currently violates an obligation. No new public API or trust
boundary is decided by this table; implementations need the repository's normal
ADR, source review and validation process.

## Evidence required for each exposure

1. Enumerate the actual JSON operations and their native implementations. State
   unsupported inputs and distinguish mathematical failure, resource refusal and
   parse errors.
2. Define stable exact wire values and the complete source statement. Preserve
   producer distinctions and version the evidence contract when semantics change.
3. Admit input decoding, algorithm work, retained structures, conversion and
   receipt replay before their respective growth. Logical budgets do not promise
   a heap quota or wall-clock deadline. Check target addressability separately.
4. Recheck produced wire receipts through the same imported-receipt checker
   before publication. Preserve `unknown` without a certified claim on refusal.
5. Validate real wasm32 debug and release artifacts in Node and a browser, plus
   applicable worker UI paths. Count executed tests and verify source/artifact
   identity. Scope conclusions to the tests and source frame actually checked.
6. Use isolated guard-deletion controls and valid native receipts or ordinary
   mathematical predicate questions. This review provides no forged certificate,
   trigger construction or operational reproduction procedure.

Performance improvements remain hypotheses until a benchmark compares defined
workloads and artifacts. Lower allocation counts or logical work observations on
individual cases do not establish a general speedup.


## Cayley source-binding prerequisite

Review of the native Cayley verifier found no explicit inclusion check for the
original source generators in its supplied table element index. The isolated
`agent/wasm/group-enumeration-admission` branch adds that obligation alongside
verified source order, exact cardinality, closure and group-law checks. Source
inclusion and equal verified cardinality bind the closed table to the named group.
This is a source-level finding with isolated native validation; no acceptance
example or altered certificate was constructed. An ordinary element-set predicate
control passed. This patch does not establish bounded enumeration or WASM
exposure, and it does not change either currently frozen validation frame.


The same isolated enumeration branch adds a native admitted closure primitive
with borrowed generators, a separate element ceiling, cumulative permutation/key
image and node accounting, and canonical result order. This implementation
and its valid-data/guard controls passed isolated native validation. It is a shared
prerequisite, not completed Cayley/coset producer-and-checker admission or a public
WASM route. Existing validation frames are unchanged.


A further isolated hardening checks every table element's action degree before
key projection. Its ordinary-permutation helper control passed, alongside107
focused tests, Clippy and a source-bound full CAS audit (2209 passed,11 ignored,
2220 actual names). The earlier source-inclusion/enumeration snapshot and its
five controls have their own recorded frame; the two checkpoints are preserved
separately. These local results establish the stated test outcomes, not universal
implementation correctness or a completed public WASM table/coset operation.


## Admitted tables/cosets and further source review checkpoint

The isolated enumeration branch now implements admitted table/coset producers,
native checkers and v1 WASM claims (bridge b306a25cb; playground a3ce67af1).
Native117 focused tests, all-target Clippy and full CAS2219 passed/11 ignored
across2230 actual names pass on its recorded native source. Nine corrected native
controls each kill one test. Two initial order-control survivors exposed
self-referential test budgets; the corrected expectations derive from direct
native order checking. WASM host159 and all-target Clippy pass. Real target,
browser, workspace and combined kernel gates are still pending. Earlier paragraphs
record earlier prerequisite checkpoints; they do not describe this branch's
current implementation. Main and abelian runtime artifacts remain unchanged.

Two additional source distinctions inform the next exposure work:

- `groebner_cert::reduce_many_with_cofactors_traced` creates one native budget,
  constructs one tracked basis, then reduces targets through that budget. This
  establishes shared native step accounting for that entry point. It does not
  establish admission of all coefficient widths, aggregate output cofactors,
  wire conversion or independent reconstruction. A nonzero remainder does not
  justify a satisfiability claim.
- `numberfield::NumberField::new` checks a nonconstant monic modulus and invokes
  irreducibility analysis, distinguishing undecided analysis from irreducibility.
  `InverseCertificate::verify` checks vector dimensions, nonzero input and the
  reduced product identity. That receipt's identity check alone is not a replay
  of the field constructor's irreducibility analysis. A proposed field route
  must preserve the field-construction obligation separately and budget its
  factorization work, alongside modular arithmetic and exact conversions.

These are source observations, not newly executed runtime evidence or reports
of an accepted invalid receipt. Proposed admission designs remain unimplemented.
