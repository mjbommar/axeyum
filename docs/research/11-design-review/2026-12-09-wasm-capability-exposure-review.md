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


## Native declaration and outer request census

A mechanical census of the current CAS library source finds 71 module
declarations: 64 public and 7 private. This is the declared
module population to audit, not a public function count or a coverage score.
Private modules may export operations through the library's reexports; public
modules may be reached indirectly through other native algorithms. The current
outer CAS request macro declares 53 distinct operation labels. Nested domain
catalogs, SMT dispatch, geometry and proof bindings need their own call tracing.

Outer request labels, directly extracted from `cas.rs`:

`capabilities`, `integer_gcd`, `matrix`, `boolean`, `finite_field`, `gf2`, `number_theory`, `permutation`, `permutation_group`, `statistics`, `fps`, `sequences`, `analytic_series`, `normalize`, `simplify`, `trigsimp`, `simplify_radicals`, `expand_trig`, `evaluate_trig`, `expand_log`, `logcombine`, `conjugate`, `expand`, `cancel`, `real_part`, `imaginary_part`, `modulus`, `argument`, `factor`, `apart`, `sum_polynomial`, `leading_coeff`, `content`, `primitive_part`, `discriminant`, `differentiate`, `differentiate_n`, `forward_difference`, `backward_difference`, `poly_gcd`, `poly_lcm`, `resultant`, `equal`, `prove_derivative`, `integrate`, `poly_div`, `degree`, `coeff`, `series`, `solve`, `real_root_intervals`, `substitute`, `eval`.

All declared native modules (alphabetical), with declaration visibility only:

| Module source | Declaration |
| --- | --- |
| [algebraic](../../../crates/axeyum-cas/src/algebraic.rs) | public |
| [approx](../../../crates/axeyum-cas/src/approx.rs) | public |
| [assumptions](../../../crates/axeyum-cas/src/assumptions.rs) | public |
| [boolean](../../../crates/axeyum-cas/src/boolean.rs) | public |
| [boolean_anf](../../../crates/axeyum-cas/src/boolean_anf.rs) | public |
| [boolean_circuit](../../../crates/axeyum-cas/src/boolean_circuit.rs) | public |
| [bounded_poly](../../../crates/axeyum-cas/src/bounded_poly.rs) | private; inspect reexports |
| [chartable](../../../crates/axeyum-cas/src/chartable.rs) | public |
| [cofactor_ansatz](../../../crates/axeyum-cas/src/cofactor_ansatz.rs) | public |
| [combinatorics](../../../crates/axeyum-cas/src/combinatorics.rs) | public |
| [enclosure](../../../crates/axeyum-cas/src/enclosure.rs) | public |
| [enclosure_integral](../../../crates/axeyum-cas/src/enclosure_integral.rs) | public |
| [enclosure_special](../../../crates/axeyum-cas/src/enclosure_special.rs) | public |
| [extremum](../../../crates/axeyum-cas/src/extremum.rs) | public |
| [factor_int](../../../crates/axeyum-cas/src/factor_int.rs) | private; inspect reexports |
| [fps](../../../crates/axeyum-cas/src/fps.rs) | public |
| [fps_amplitude](../../../crates/axeyum-cas/src/fps_amplitude.rs) | public |
| [fps_analytic](../../../crates/axeyum-cas/src/fps_analytic.rs) | public |
| [geometry](../../../crates/axeyum-cas/src/geometry.rs) | public |
| [geometry_beyond](../../../crates/axeyum-cas/src/geometry_beyond.rs) | public |
| [geometry_certify](../../../crates/axeyum-cas/src/geometry_certify.rs) | public |
| [geometry_check](../../../crates/axeyum-cas/src/geometry_check.rs) | public |
| [geometry_corpus](../../../crates/axeyum-cas/src/geometry_corpus.rs) | public |
| [geometry_json](../../../crates/axeyum-cas/src/geometry_json.rs) | public |
| [gf2](../../../crates/axeyum-cas/src/gf2.rs) | public |
| [gf2_artifact](../../../crates/axeyum-cas/src/gf2_artifact.rs) | public |
| [gf2_extension](../../../crates/axeyum-cas/src/gf2_extension.rs) | public |
| [gf2_independent](../../../crates/axeyum-cas/src/gf2_independent.rs) | public |
| [gf2_search](../../../crates/axeyum-cas/src/gf2_search.rs) | public |
| [gf2_shard](../../../crates/axeyum-cas/src/gf2_shard.rs) | public |
| [gf2_tensor](../../../crates/axeyum-cas/src/gf2_tensor.rs) | public |
| [gfp](../../../crates/axeyum-cas/src/gfp.rs) | public |
| [gosper](../../../crates/axeyum-cas/src/gosper.rs) | private; inspect reexports |
| [groebner](../../../crates/axeyum-cas/src/groebner.rs) | public |
| [groebner_cert](../../../crates/axeyum-cas/src/groebner_cert.rs) | public |
| [homology](../../../crates/axeyum-cas/src/homology.rs) | public |
| [hyperbolic](../../../crates/axeyum-cas/src/hyperbolic.rs) | public |
| [interval_arith](../../../crates/axeyum-cas/src/interval_arith.rs) | public |
| [inverse](../../../crates/axeyum-cas/src/inverse.rs) | public |
| [linear_elim](../../../crates/axeyum-cas/src/linear_elim.rs) | public |
| [matgroup](../../../crates/axeyum-cas/src/matgroup.rs) | public |
| [matgroup_q](../../../crates/axeyum-cas/src/matgroup_q.rs) | public |
| [matrix](../../../crates/axeyum-cas/src/matrix.rs) | private; inspect reexports |
| [mvpoly](../../../crates/axeyum-cas/src/mvpoly.rs) | public |
| [mvt](../../../crates/axeyum-cas/src/mvt.rs) | public |
| [normalforms](../../../crates/axeyum-cas/src/normalforms.rs) | private; inspect reexports |
| [ntheory](../../../crates/axeyum-cas/src/ntheory.rs) | public |
| [ntheory_advanced](../../../crates/axeyum-cas/src/ntheory_advanced.rs) | public |
| [ntheory_certify](../../../crates/axeyum-cas/src/ntheory_certify.rs) | public |
| [ntheory_more](../../../crates/axeyum-cas/src/ntheory_more.rs) | public |
| [numberfield](../../../crates/axeyum-cas/src/numberfield.rs) | public |
| [numberfield_ideals](../../../crates/axeyum-cas/src/numberfield_ideals.rs) | public |
| [orthopoly](../../../crates/axeyum-cas/src/orthopoly.rs) | public |
| [partial_fractions](../../../crates/axeyum-cas/src/partial_fractions.rs) | public |
| [permgroup](../../../crates/axeyum-cas/src/permgroup.rs) | public |
| [permutation](../../../crates/axeyum-cas/src/permutation.rs) | public |
| [probability](../../../crates/axeyum-cas/src/probability.rs) | public |
| [qe](../../../crates/axeyum-cas/src/qe.rs) | public |
| [ratint](../../../crates/axeyum-cas/src/ratint.rs) | private; inspect reexports |
| [rationality](../../../crates/axeyum-cas/src/rationality.rs) | public |
| [real_algebraic](../../../crates/axeyum-cas/src/real_algebraic.rs) | public |
| [series](../../../crates/axeyum-cas/src/series.rs) | private; inspect reexports |
| [sets](../../../crates/axeyum-cas/src/sets.rs) | public |
| [sos](../../../crates/axeyum-cas/src/sos.rs) | public |
| [special](../../../crates/axeyum-cas/src/special.rs) | public |
| [stats](../../../crates/axeyum-cas/src/stats.rs) | public |
| [sturm](../../../crates/axeyum-cas/src/sturm.rs) | public |
| [taylor](../../../crates/axeyum-cas/src/taylor.rs) | public |
| [telescoping](../../../crates/axeyum-cas/src/telescoping.rs) | public |
| [telescoping_check](../../../crates/axeyum-cas/src/telescoping_check.rs) | public |
| [telescoping_json](../../../crates/axeyum-cas/src/telescoping_json.rs) | public |

This census closes the enumeration step only. It makes no claim that an
unlisted nested operation is absent, that every declaration is reachable in a
particular build, or that any module has complete admitted WASM coverage.
