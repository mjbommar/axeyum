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

The main-checkout group bridge now includes admitted order, membership, standalone
orbit, stabilizer, abelianness, Cayley-table, coset and receipt-checking operations.
The abelianness/table/coset extension was integrated from enumeration branch
403d97ea1 after source-bound native, host, both wasm32 runtime profiles, workspace,
full solver and complete kernel test audits passed. The minimum premerge
all-target build passed as well. Center remains a separate isolated extension;
its runtime checks have passed but its kernel validation is still running.
These checkpoints do not establish complete native coverage or a full post-merge
aggregate result. Earlier scoped observations below retain their historical
source frames; later implementation checkpoints supersede their pending status.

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


## Outer CAS dispatch call trace

Read every arm of the outer `run` match and matched the following partition to
all53 labels extracted from its request macro, requiring exact set equality and
no duplicates. This traces the outer boundary only. It is not a transitive call
graph or a native-module coverage score, and adds no runtime evidence.

| Outer labels | Native path observed | Result scope |
| --- | --- | --- |
| `capabilities` | Outer operation/function/limit catalogs. | Metadata; not evidence that every named native family has a callable operation. |
| `integer_gcd` | Exact native extended GCD and the binding Bezout receipt check. | Rechecked exact integer identity. |
| `matrix`, `boolean`, `finite_field`, `gf2`, `number_theory`, `permutation`, `permutation_group`, `statistics`, `fps`, `sequences`, `analytic_series` | Delegates to the corresponding nested request runner. | Per-domain output and admission contracts; catalog tracing must continue inside each domain. |
| `normalize` | Admitted rational evaluation for closed inputs; bounded polynomial normalization for the supported symbolic route. | Computed expression. Wide symbolic cases can decline; other native normalization callers are separate. |
| `simplify`, `trigsimp`, `simplify_radicals`, `expand_trig`, `evaluate_trig`, `expand_log`, `logcombine`, `conjugate`, `expand`, `cancel`, `real_part`, `imaginary_part`, `modulus`, `argument` | Calls the matching native symbolic operation after expression conversion. | Computed expression or native decline; this outer arm does not add a portable replay receipt. |
| `factor`, `apart`, `sum_polynomial`, `leading_coeff`, `content`, `primitive_part`, `discriminant`, `poly_gcd`, `poly_lcm`, `resultant`, `poly_div`, `degree`, `coeff`, `series` | Native polynomial/series helper calls; poly_div returns quotient/remainder, degree a value, others expressions. | Computed output; internal native normalization does not imply use of the binding bounded-normalization route. |
| `differentiate`, `differentiate_n`, `forward_difference`, `backward_difference` | Native expression derivative methods or native finite-difference helpers. | Computed expressions; certified derivative identity is a separate operation. |
| `equal`, `prove_derivative` | Native identity/derivative producer followed by the matching native replay helper. | Preserves decided equality/inequality or unknown and complete replay context; no kernel admission. |
| `integrate` | Native antiderivative candidate, then derivative receipt replay against the supplied integrand. | Computed candidate with nested certificate; the nested status and equality conclusion remain relevant. |
| `solve` | Native solve, including its supported polynomial and transcendental fragments. | Computed roots can be partial; irreducible cubic/higher real roots may be omitted and trig cases can be principal solutions. |
| `real_root_intervals` | Native univariate coefficient extraction and Sturm isolation. | Computed half-open intervals for distinct real roots on success; no portable root receipt in this outer arm. |
| `substitute` | Native expression substitution after conversion. | Computed expression; no separately emitted equality receipt. |
| `eval` | Binding admitted exact evaluator over converted expression and renamed bindings. | Computed exact rational value or native/resource decline. |

The outer `respond` function validates the limit profile and input byte ceiling
before typed request decoding. Named limits have narrower documented scopes:
the admitted symbolic normalizer is called in `normalize`; root isolation calls
native coefficient extraction and Sturm work directly. Native Sturm code has
its own degree/iteration guards, which do not by themselves establish cumulative
admission of preprocessing, coefficient growth, retained intermediates, rational
pool growth or output conversion. Extending shared admission through those
phases is further work, not a newly verified resource defect or measured bound.

The native `solve` documentation and implementation explicitly permit omitted
roots. Its `computed` result must not become a general no-root or complete-solve
claim. `real_root_intervals` has a distinct native contract but the outer binding
does not emit a separately replayable root-analysis receipt. No acceptance
example, altered certificate or operational reproduction was constructed.


## Nested statistics call trace

Read the complete nested catalog and execution match in
[the statistics binding](../../../crates/axeyum-wasm/src/cas_statistics.rs),
and the corresponding execution match in
[native bounded statistics](../../../crates/axeyum-cas/src/stats/bounded.rs).
The catalog has exactly seven labels: `capabilities`, `mean`, `median`, `mode`,
`variance`, `sample_variance`, `covariance`. Exact catalog equality was checked;
this is source evidence, not a new runtime run or a transitive coverage score.

All six numerical labels select the corresponding native bounded operation.
Variance and covariance use population divisors; sample variance uses n−1.
Median averages the middle pair for even populations. Mode returns all tied
maximal-frequency values in sorted order, including an empty list for empty
input. Outputs are exact computed rational values, without a portable
statistics proof receipt or kernel-admission claim. Undefined native results
map to `unknown`; mismatched covariance lengths map to `invalid`.

Admission has two layers: raw count/component-text estimates before BigRational
conversion, then native bounded arithmetic using the remaining work budget.
Native accounting includes comparisons and source/result copies, with separate
component/intermediate width checks and addressability checks. The estimate and
charged native work share the reported work allowance. Conservative unreduced
bounds can refuse a calculation whose final reduced result would be small.
These logical charges do not count GCD steps, CPU time or total heap use.
This route explicitly avoids shared Rational-pool interning; shared-pool
conversion opportunities elsewhere must not be attributed to this implementation.

The outer byte ceiling still precedes typed decoding. Domain numerical admission
is subsequent to typed JSON parsing and is not a claim that every parser
allocation is individually admitted. This trace adds no measured performance
result and makes no claim about the other nested domain catalogs.


## Complete nested CAS request-label census

Primary source checkpoint f72da64d1 declares the following eleven nested domain
catalogs. Extracted each complete operation macro or enum and checked unique
labels. Separately spelled capability arrays match the corresponding enum
labels exactly; macro catalogs generate their metadata from the same literals.
The census has125 domain-qualified operation paths, including eleven
`capabilities` entries and producer/checker routes. Repeated names in different
domains are separate paths. This number is not a native-function count, a
transitive call graph, a runtime result, or a completeness score for native CAS.
It is not added to the outer53 labels to manufacture a capability total.

| Domain | Declared labels | Operations |
| --- | ---: | --- |
| [matrix](../../../crates/axeyum-wasm/src/cas_matrix.rs) | 24 | `capabilities`, `identity`, `zeros`, `transpose`, `add`, `sub`, `mul`, `hadamard`, `kronecker`, `pow`, `determinant`, `bareiss_determinant`, `cofactor`, `adjugate`, `trace`, `rref`, `rank`, `solve`, `inverse`, `null_space`, `lu`, `properties`, `qr`, `cholesky` |
| [boolean](../../../crates/axeyum-wasm/src/cas_boolean.rs) | 9 | `capabilities`, `inspect`, `evaluate`, `truth_table`, `properties`, `equivalent`, `to_dnf`, `to_cnf`, `simplify_qmc` |
| [finite_field](../../../crates/axeyum-wasm/src/cas_finite_field.rs) | 13 | `capabilities`, `normalize`, `add`, `sub`, `mul`, `scale`, `neg`, `div_rem`, `gcd`, `pow_mod`, `is_irreducible`, `factor_berlekamp`, `roots` |
| [gf2](../../../crates/axeyum-wasm/src/cas_gf2.rs) | 11 | `capabilities`, `normalize`, `add`, `mul`, `square`, `div_rem`, `gcd`, `certify_irreducible`, `encode_half_degree_artifact`, `check_half_degree_artifact`, `check_irreducible_certificate` |
| [number_theory](../../../crates/axeyum-wasm/src/cas_number_theory.rs) | 9 | `capabilities`, `certify_prime`, `check_primality_certificate`, `certify_composite`, `check_composite_certificate`, `certify_factorization`, `check_factorization_certificate`, `certify_crt`, `check_crt_certificate` |
| [permutation](../../../crates/axeyum-wasm/src/cas_permutation.rs) | 10 | `capabilities`, `identity`, `from_cycles`, `compose`, `inverse`, `cycles`, `order`, `sign`, `apply`, `power` |
| [permutation_group](../../../crates/axeyum-wasm/src/cas_group.rs) | 9 | `capabilities`, `abelianness`, `cayley_table`, `cosets`, `order`, `membership`, `orbit`, `stabilizer`, `check` |
| [statistics](../../../crates/axeyum-wasm/src/cas_statistics.rs) | 7 | `capabilities`, `mean`, `median`, `mode`, `variance`, `sample_variance`, `covariance` |
| [fps](../../../crates/axeyum-wasm/src/cas_fps.rs) | 23 | `capabilities`, `from_coefficients`, `zero`, `one`, `constant`, `identity`, `coefficient`, `truncate`, `add`, `sub`, `mul`, `neg`, `scale`, `shift_left`, `shift_right`, `derivative`, `integral`, `compose`, `inverse`, `reversion`, `rational_expansion`, `from_recurrence`, `check` |
| [sequences](../../../crates/axeyum-wasm/src/cas_fps_sequences.rs) | 5 | `capabilities`, `guess_linear_recurrence`, `rational_generating_function`, `guess_p_recursive`, `check` |
| [analytic_series](../../../crates/axeyum-wasm/src/cas_fps_analytic.rs) | 5 | `capabilities`, `radius_of_convergence`, `coefficient_asymptotics`, `dominant_pole_amplitude`, `check` |

The primary group catalog above has nine labels. Isolated center and conjugacy
branches add their own labels; their source and validation frames must remain
separate until integration. This table supersedes only the earlier statement
that nested catalogs had not been enumerated. Initial dispatch and result/admission-scope traces now cover all eleven nested
catalogs below, including the primary matrix/group catalogs; none of these traces is a transitive native-coverage
or comprehensive allocator/work-admission proof. The analytic catalog names do not strengthen finite-sample
asymptotic evidence into a limit proof.

## Conjugacy exposure prerequisite under isolated validation

The primary legacy conjugacy verifier checks partition and generator-conjugation
closure. These checks alone do not explicitly establish that each block is one
conjugation orbit. The isolated conjugacy branch adds that obligation and member
action dimensions, then an admitted exact-orbit producer and independent replay.
Corrected native focused validation passed12 tests with exact source, binary and
test-name audits. An initial diagnostic-order regression was corrected while
retaining the existing test and its expected error priority. These are finite
test results for source97bb6ce5, not a universal correctness proof or kernel
admission. Focused host4 and both crate Clippy gates have also passed. Four native and three
wire guard controls each killed one test (seven total). Full CAS2234/0/11
and host166/0/0 passed. Both debug/release wasm32 build/Clippy/Node7544/Chromium7544/UI198 passed
with source/artifact audits; workspace/solver/kernel gates remain pending. No
altered certificate or acceptance reproduction was constructed.


## Nested prime-field polynomial call trace

Read the complete dispatch in
[the finite-field binding](../../../crates/axeyum-wasm/src/cas_finite_field.rs)
and the native entry points in [gfp](../../../crates/axeyum-cas/src/gfp.rs) and
[number theory](../../../crates/axeyum-cas/src/ntheory.rs). The following disjoint
partition matches all13 declared operation labels exactly. This is source
evidence, without a new execution or a transitive native coverage claim.

| Labels | Observed native path | Result scope |
| --- | --- | --- |
| `capabilities` | Binding catalogs and exact-primality limit metadata. | Metadata only. |
| `normalize` | Parse coefficients, then native gfp addition with the zero polynomial. | Computed canonical coefficient vector. |
| `add`, `sub`, `mul`, `scale`, `neg`, `div_rem`, `gcd`, `pow_mod` | Corresponding native gfp function over normalized inputs. | Computed coefficients or quotient/remainder; undefined division/modulus paths decline. |
| `is_irreducible` | Native gfp irreducibility decision after Frobenius-workspace preflight. | Computed boolean or native decline; no portable irreducibility receipt. |
| `factor_berlekamp`, `roots` | Native factorization followed by binding product reconstruction and irreducibility rechecks. Roots are selected from the resulting linear factors, sorted and deduplicated. | Computed factorization/root values with replay flag; no separately imported factorization receipt or kernel theorem. |

Except for metadata, field admission parses the modulus as i128, checks that it
is at least2 and below the native deterministic primality threshold, and calls
the native primality predicate. Values outside that exactness range decline;
a composite modulus is invalid. Coefficients use constant-first decimal strings,
with the zero polynomial represented by an empty vector. For the zero
polynomial, the roots route reports all field elements through a marker rather
than enumerating them. This is distinct from an empty list of roots.

Existing controls admit each coefficient vector before native integer projection
and bound returned coefficient vectors. Multiplication and modular-power routes
preflight nominal convolution workspace. Higher-degree factorization/root
work additionally checks field-enumeration volume and individual degree-squared
matrix size; Frobenius preflight also checks its supported modulus width.
The factor replay constrains multiplicities and accumulated degree, reconstructs
the original polynomial with its unit, and rechecks irreducibility.

These named controls are not a shared cumulative polynomial-work allowance,
an allocator quota, or a wall-clock bound. This trace does not establish
admission of every factorization intermediate, repeated replay cost, output
conversion allocation or target addressability under every raised profile.
Those remain explicit review obligations before claiming comprehensive runtime
admission. No altered certificate, operational reproduction or performance
measurement was produced.


## Nested permutation and Boolean call traces

Read the complete dispatch and native entry points for
[permutations](../../../crates/axeyum-wasm/src/cas_permutation.rs) /
[native permutations](../../../crates/axeyum-cas/src/permutation.rs), and
[Boolean expressions](../../../crates/axeyum-wasm/src/cas_boolean.rs) /
[native Boolean expressions](../../../crates/axeyum-cas/src/boolean.rs).
The following disjoint partitions match their ten and nine labels exactly.
These traces add source evidence, without new runtime or benchmark results.

| Permutation labels | Observed path and result |
| --- | --- |
| `capabilities` | Metadata and exact operation/limit catalog. |
| `identity`, `from_cycles` | Native constructors followed by image projection; explicit zero-based action degree and disjoint-cycle validation. |
| `compose`, `inverse` | Native permutation primitives; composition is left after right. |
| `cycles`, `order`, `sign`, `apply` | Corresponding native methods. Order is a decimal u128 value with overflow declining; out-of-range points are invalid. |
| `power` | Binding repeated squaring with native composition and identity, preserving the full parsed u64 exponent. |

All permutation outputs are computed values, without a separately replayable
permutation proof receipt. The mutable request budget charges input validation,
primitive degree visits, explicit cycle/point visits and image projection.
Degree admission includes target vector addressability using native and JSON
slot sizes. These logical point charges do not count all allocator bytes or
CPU instructions, and degree checks alone do not establish admission of every
parser or projection allocation under arbitrarily raised profiles.

| Boolean labels | Observed path and result |
| --- | --- |
| `capabilities` | Metadata and native variable ceiling. |
| `inspect`, `evaluate` | Native variable/size inspection or evaluation; evaluation requires every used variable to have an assignment. |
| `truth_table`, `properties` | Native truth-table enumeration; properties are computed over that table. |
| `equivalent` | Native exhaustive equivalence over the union of input variables after row admission. |
| `to_dnf`, `to_cnf`, `simplify_qmc` | Native transformation, output-node check, refusal of introduced variable names, and native exhaustive equivalence replay before returning the expression. |

Boolean exhaustive replay covers the complete finite assignment population
for the admitted variables. Under the native evaluator's semantics, it
establishes that finite Boolean equivalence; it is not analogous to checking
a finite prefix of an unbounded coefficient limit. The response is still a
computed/rechecked value rather than a portable kernel proof.

Row admission checks both the native variable ceiling and the requested row
limit. CNF/DNF routes precompute the full normal-form node count before building
the output AST; QMC's output-node check occurs after native simplification.
Input AST conversion precedes these row checks. Consequently the output-node
profile does not establish an input-AST or QMC-workspace cap, cumulative
replay-work admission, or a hard heap/time bound. The outer request-byte limit
remains a separate enclosing control. No altered receipt or operational
reproduction was constructed.


## Nested binary-polynomial and number-theory call traces

Read both complete binding dispatches and their named native producer/checker
entry points. Exact disjoint partitions below match all11 GF2 and9 number-theory
labels. This is source evidence; no new runtime, mutation or performance result
is attributed to this trace.

| [GF2 labels](../../../crates/axeyum-wasm/src/cas_gf2.rs) | Observed path and result scope |
| --- | --- |
| `capabilities` | Metadata, operation catalog and portable degree/format limits. |
| `normalize`, `add`, `mul`, `square`, `div_rem`, `gcd` | Native packed polynomial construction or Gf2Context arithmetic; computed exponent vectors or quotient/remainder. |
| `certify_irreducible`, `check_irreducible_certificate` | Native certificate production/import, then both packed Rabin and dense-coefficient replay. Imported replay binds the exact input polynomial. |
| `encode_half_degree_artifact`, `check_half_degree_artifact` | Native canonical artifact encoding/decoding and validation, with exact subject binding on encode. Report includes the raw-byte digest and the artifact's restricted statement. |

The [GF2 native producer](../../../crates/axeyum-cas/src/gf2.rs) documents `None`
as reducibility; the binding returns a computed false irreducibility result in
that case. Resource errors instead decline. A positive certificate is replayed
by [both representations](../../../crates/axeyum-cas/src/gf2_independent.rs).
[Artifact validation](../../../crates/axeyum-cas/src/gf2_artifact.rs) additionally
checks the half-degree nonleading-tail restriction and both replay routes.
The artifact's producer label is untrusted metadata. These are CAS-internal
claims, without kernel admission or an unrestricted search-family conclusion.

GF2 profiles bound candidate/intermediate degree, Frobenius records, native
word work, independent coefficient work, projected exponent volume and artifact
bytes/labels. Input and projected-output exponents share an allowance. However,
`output()` extracts the native exponent vector before debiting that allowance;
this is not an admission-before-every-allocation proof. Producer, packed replay
and dense replay use their own native contexts/limits, so their named work caps
must not be described as one cumulative lifetime allowance. The portable degree
guard does not establish a total heap/time bound.

| [Number-theory labels](../../../crates/axeyum-wasm/src/cas_number_theory.rs) | Observed path and result scope |
| --- | --- |
| `capabilities` | Metadata, i128 encoding and receipt/depth/residue limits. |
| `certify_prime`, `check_primality_certificate` | Native Pratt producer and checker, with recursively encoded/imported receipts. |
| `certify_composite`, `check_composite_certificate` | Native compositeness producer and checker over the exact supplied subject. |
| `certify_factorization`, `check_factorization_certificate` | Native factorization producer and checker; subject records absolute-value factorization and original input/unit. |
| `certify_crt`, `check_crt_certificate` | Native CRT producer and checker over the ordered residue/modulus pairs; preserves solution and inconsistency variants. |

Every successful number-theory producer is replayed with its matching
[native checker](../../../crates/axeyum-cas/src/ntheory_certify.rs) before
publication. Imported receipts use that same checker. A native unavailable
producer maps to `unknown`; it is not a primality, compositeness or CRT
inconsistency conclusion. This differs from the explicitly documented GF2
reducibility `None` contract. Receipt checks remain CAS-internal, without a
kernel proof or a completeness guarantee for native search.

Number-theory controls count recursive receipt nodes and factor/child slots,
limit decoding/encoding depth, bound CRT residue population, and admit producer
magnitude for prime/composite/factorization routes. Producer magnitude is not
a bound on imported subjects or CRT inputs. Recursive source receipt conversion
is charged, but these controls do not establish admission of native search or
every arithmetic replay step. In prime/factor production, most certificate
volume is charged during encoding after native search/replay, rather than
before every producer allocation. No single cumulative work, total heap or
wall-clock bound follows. No altered certificate or reproduction was constructed.


## Nested sequence and analytic-series call traces

Read the complete [sequence dispatch](../../../crates/axeyum-wasm/src/cas_fps_sequences.rs)
and [analytic dispatch](../../../crates/axeyum-wasm/src/cas_fps_analytic.rs),
their publication/import paths and named native entry points. Each partition
below matches all five labels exactly. This is source review, without new
certificate acceptance evidence or a mathematical completeness claim.

| Sequence labels | Observed path and checked scope |
| --- | --- |
| `capabilities` | Metadata explicitly limits claims to the supplied finite term population. |
| `guess_linear_recurrence` | Native recurrence search; publication binds and rechecks the supplied terms and fitted count. Native decline is unknown. |
| `rational_generating_function` | Recheck imported recurrence, produce native generating function, bind its denominator/numerator shape and fitted terms to that recurrence, then replay its expansion receipt. |
| `guess_p_recursive` | Admit candidate search shapes, call native search, bind/recheck the returned finite equations and terms. Zero requested order is normalized to one and reported as effective search. |
| `check` | Core FPS receipt checker or the extra P-recursive/generating-function checker, preserving the carried kind and scope. |

These routes certify compatibility with the supplied prefix, not that an
external infinite sequence obeys the recurrence or generating function. Failed
bounded search is unknown, not a proof of global non-recurrence. The binding
shares FPS raw-value, width and nominal work admission through search,
revalidation and conversion. P-recursive preflight charges shape visits and
estimates viable matrix shapes using actual row/column dimensions. Those
estimates are not a measured CPU or total allocator bound.

| Analytic labels | Observed path and checked scope |
| --- | --- |
| `capabilities` | Metadata distinguishes native replay from a coefficient-asymptotic limit proof. |
| `radius_of_convergence` | Native radius producer, request binding and native receipt verification. Preserve exact/algebraic, infinite or lower-bound scope as carried. |
| `coefficient_asymptotics` | Native producer with bound source function and requested sample schedule; replay finite coefficients, ratios/errors and nested radius/exponent claims. Publication status is sampled. |
| `dominant_pole_amplitude` | Native amplitude producer and request-bound replay of pole/amplitude/tail-gap data plus its finite coefficient cross-check window. |
| `check` | Decode, admit and call the matching native verifier for radius, coefficient samples, amplitude or standalone factor-modulus bound. |

A finite coefficient window does not itself establish an asymptotic limit or
an unrestricted remainder estimate. Replay conclusions must retain their
carried structural and bound distinctions. A factor-product identity alone
does not validate every factor annotation that influences a radius conclusion;
the previously reviewed zero-multiplicity issue is not reproduced here.

Analytic admission checks source/analysis degree, expanded degree, factor and
multiplicity populations, coefficient widths/counts and sample count/index.
Producer-shape estimates and receipt-replay estimates consume the shared FPS
nominal work allowance. Native Sturm/resultant/field computations still require attention to
intermediate growth and lifetime retention; nominal bit-work is not a hard heap
or time quota. Shared rational-pool conversion can avoid duplicate representation
work but does not by itself establish admission of cumulative pool growth.

Publication currently verifies the native analytic receipt before wire
projection; imported checking decodes and verifies the wire representation.
This source trace does not prove every projection preserves every distinction
or provide a malformed counterexample. It records the order of those phases,
which differs from the new group route's automatic post-projection replay.
Native computational declines map to unknown; a native producer's failed
mathematical verification is an error and an imported failed receipt is rejected.
No forged certificate, trigger construction or operational reproduction was made.


## Nested formal-series call trace

Read the complete [FPS binding](../../../crates/axeyum-wasm/src/cas_fps.rs),
publication/import helpers and named [native series methods](../../../crates/axeyum-cas/src/fps.rs).
This partition matches all23 labels exactly; it is source evidence rather than
a new runtime result or transitive native coverage measurement.

| Labels | Observed path and scope |
| --- | --- |
| `capabilities` | Known-order, exact coefficient and finite-identity metadata. |
| `from_coefficients`, `zero`, `one`, `constant`, `identity` | Native finite-series construction; ordinary input arrays are padded/truncated to the declared precision. |
| `coefficient`, `truncate` | Query a known coefficient or lower precision; an unknown coefficient remains unknown. |
| `add`, `sub`, `mul`, `neg`, `scale` | Corresponding native arithmetic with computed finite output; binary precision is the smaller input order. |
| `shift_left`, `shift_right` | Native multiplication/division by a power of x, preserving the operation's known precision and side conditions. |
| `derivative`, `integral` | Native calculus with precision adjustment; the binding refuses an order-zero derivative rather than asserting an unknown coefficient. |
| `compose` | Native composition after nominal work admission; native side-condition decline is unknown. |
| `inverse`, `reversion`, `rational_expansion` | Native producer, exact request/result/order binding and native finite truncation-identity replay before publication. |
| `from_recurrence` | Native unrolling, initial-prefix consistency, returned recurrence/result binding and finite-equation replay. |
| `check` | Decode and replay the carried inverse/reversion/expansion identity or recurrence certificate. Imported identity series require canonical full known-coefficient arrays. |

Known order N describes coefficients through N, rather than analytic
convergence. An identity at that order does not certify an infinite analytic
function or an external sequence's future terms. Recurrence construction
requires an equation to check; the binding records the initial prefix through
the requested output precision rather than claiming a statement about
unreturned higher terms.

This route uses owned arbitrary-precision rational coefficients without IR
promotion-pool interning. `max_coefficients` counts decoded input/receipt
coefficients, not all generated or retained output coefficients. Order and
target slot-addressability checks govern series expansion; raw text/component
checks precede rational parsing, and arithmetic, replay and projection consume
one nominal bit-work allowance. Output projection does not become a separately
instrumented total-allocation budget. Publication verifies native receipts
before wire projection, while imported checking decodes and verifies wire
receipts. These phase facts are review obligations, not evidence of a
projection defect, a hard heap/time bound or a newly measured performance gain.
No altered certificate or operational reproduction was constructed.


## Nested primary permutation-group call trace

Read the complete [primary group dispatch](../../../crates/axeyum-wasm/src/cas_group.rs),
common publication/import path and named admitted native methods. This
partition matches the primary catalog's nine labels exactly. Isolated center
and conjugacy extensions have their own source/runtime receipts; they are not
counted as integrated primary operations here.

| Labels | Native path and receipt scope |
| --- | --- |
| `capabilities` | Metadata, complete receipt schema and separate native/wire limit profiles. |
| `order` | Admitted group construction and complete order-certificate projection/replay. |
| `membership` | Admitted construction and native containment receipt, preserving member, nonmember and action-degree mismatch distinctions. |
| `orbit` | Standalone admitted orbit production/replay over the supplied generators and point; no group-order construction is required. |
| `stabilizer` | Native admitted orbit/stabilizer production with both complete order receipts and point/orbit relation replay. |
| `abelianness` | Native pointwise generator commutation and matching positive/negative receipt replay, without constructing a group order or temporary product permutations. |
| `cayley_table`, `cosets` | Admitted finite enumeration and native table/coset producer/checker, including complete source orders and the explicit element ceiling. Cosets bind both ordered generator sources. |
| `check` | Decode the carried typed receipt and use the corresponding admitted native checker. |

Production compares the receipt's complete statement with the request, then
checks the wire-projected receipt before publication. Imported checking uses
the same path. Source statements preserve ordered original generators, plus
subject, point or subgroup source where applicable. Native construction,
production and replay share one GroupBudget; codecs and digest preparation
share a separate cumulative WireBudget. Neither counter is a literal allocator
or wall-clock quota. The enumeration ceiling must not be applied to unrelated
order/orbit/commutation routes. CAS receipt verification is not kernel admission.

## Nested symbolic-matrix call trace

Read all24 labels in [the matrix binding](../../../crates/axeyum-wasm/src/cas_matrix.rs),
its conversion/power helpers, [evaluation admission](../../../crates/axeyum-wasm/src/cas_resources.rs),
and named native [Matrix methods](../../../crates/axeyum-cas/src/matrix.rs) /
[free functions](../../../crates/axeyum-cas/src/lib.rs). This route carries
structured symbolic CAS entries, not the separate native matrix-group action
certificate family. The following partition matches the catalog exactly.

| Labels | Observed native path |
| --- | --- |
| `capabilities` | Operation, representation, power-algorithm and shape-limit metadata. |
| `identity`, `zeros` | Native constructors after independent dimension/cell checks. |
| `transpose` | Wide-capable structural conversion and native transpose. |
| `add`, `sub`, `hadamard` | Corresponding native symbolic matrix methods. |
| `mul` | Evaluate closed rational entries with the shared evaluator, admit the product, then select wide exact or ordinary native multiplication. |
| `kronecker` | Check product dimensions and output shape before native Kronecker construction. |
| `pow` | Exact numeric repeated squaring with per-product admission, or admitted native symbolic fallback. Zero power/shape rejection avoids evaluating unused entries. |
| `determinant`, `bareiss_determinant`, `cofactor`, `adjugate`, `trace` | Matching native operations; recursive cofactor routes additionally use expansion and entry-clone preflight. |
| `rref`, `rank`, `null_space` | Native elimination/rank/basis routines, with the binding's relevant materialization checks. |
| `solve`, `inverse` | Closed-rational conversion, augmented-shape admission and native wide solve; inverse solves against identity. |
| `lu`, `qr`, `cholesky` | Native decomposition routines and structured computed matrices; QR additionally checks its square auxiliary shape. |
| `properties` | Native structural recognition flags, explicitly named recognized rather than general symbolic property decisions. |

Matrix results are computed values, with native declines remaining unknown;
this binding does not emit separately replayable matrix proof receipts.
Shape validation checks exact row-major data length, dimensions and individual
cell materializations. Selected multiplication/power/recursive-cofactor paths
use the shared evaluator's work, growth or clone estimates. Other arms do not
therefore acquire an implicit cumulative native workspace allowance.

A per-matrix cell ceiling is not a total bound on retained matrices, expression
growth, wide-value pool retention, output conversion or all elimination/decomposition
intermediates. Wide support is selected by operation; it must not be inferred
for every matrix arm from a successful wide multiply/solve. These source traces
provide neither an operational counterexample nor a hard heap/time or
performance claim.


## Polynomial and root-analysis admission follow-through

The outer root route calls native `real_root_intervals`, which extracts
univariate coefficients before calling [Sturm isolation](../../../crates/axeyum-cas/src/sturm.rs).
The current native implementation uses checked machine rational arithmetic,
passes256 to square-free reduction as the GCD iteration parameter, and has an
isolation worklist guard of100,000 iterations. The IR GCD uses that parameter
as a loop bound plus four; it does not reject input degree above256. These are
observed local controls, not a cumulative request budget or a pre-allocation
dense-degree limit.
The following are requirements for an admitted extension, not implemented or
measured guarantees from this review:

- Admit coefficient extraction and polynomial expansion before materializing
  dense vectors, including degree, aggregate coefficients and arithmetic growth.
- Share work and retained-storage accounting across square-free reduction, GCD,
  Sturm-chain construction, sign evaluation and isolation worklists. Account for
  simultaneously retained chains, coefficients and endpoint values.
- Admit resultant matrix dimensions, cell population and determinant workspace
  before construction. Native `resultant_of_coeffs` builds a Sylvester matrix;
  a bound on either input degree alone is not total workspace accounting.
- Include repeated analysis/replay and output conversion in request accounting.
  Shared rational pools can reuse wide-value representation but require their
  own retained-entry and component-growth admission; the current machine-rational
  Sturm route must not be described as already using that wide path.
- Preserve mathematical scope: distinct-root counts and half-open isolation
  intervals differ from multiplicity, approximation accuracy and complete
  symbolic solving. A proposed approximation export must verify its requested
  accuracy postcondition on every successful return, including resource exits.

The native `count_real_roots` and `approximate_real_roots` helpers are candidate
capabilities; they are not labels in the current outer CAS catalog. Exposing
those helpers requires an explicit result/decline contract and admission through
the phases above. This review supplies no failing input, altered certificate,
operational reproduction, demonstrated accuracy failure or performance result.


## Initial non-CAS export review

The primary generated JavaScript module exports twelve functions and one class.
Two functions are the previously reviewed CAS entry points. The remaining
export partition below is an initial binding trace, not transitive native
coverage or a new browser test. The generated module also contains loading
helpers, which are outside this application-export count.

| Exports | Result and admission scope observed in the binding |
| --- | --- |
| `version` | Crate version metadata. |
| `solve_smtlib_json` | Native pure-Rust dispatcher verdict and logic/expected-status metadata. Expected status is not solver evidence. |
| `solve_smtlib_session_json` | Ordered native session responses, including model/value/core/proof queries and explicit unsupported/error responses. Timeout is per query. |
| `optimize_smtlib_json` | Native box or lexicographic optimization outcomes with decimal exact values. Timeout is cooperative per objective; parsing is outside it. |
| `solver_json` | Typed configuration plus solve/session/box/lex dispatch. u64 limits use decimal strings; effective settings are returned. Memory admission is a portable encoding estimate, not a WASM RSS probe or hard heap cap. |
| `solve_cnf_json` | Native CDCL search, source-model revalidation for SAT and independent DRAT revalidation for UNSAT before proof publication. Request/formula/search/proof counters have distinct scopes. |
| `CnfSession`, `cnf_session_json` | Warm incremental native CDCL instance or operation batch; session controls include variables, clauses/literals, operations/scopes, conflicts, derived clauses and proof/response volume. Batch response accounting includes accumulated results. |
| `check_cnf_evidence_json` | Source-formula assignment evaluation or DRAT/binary-DRAT/LRAT checking; proof bytes, steps, literals/references and addressability checks are distinct. Parsing and checker admission occur in format-specific phases. |
| `check_geometry_certificate_json` | Exact original bytes reach the native geometry codec after byte/nesting checks; requires a polynomial conclusion. Native cofactor/saturation identities are checked, while theorem titles and prose are not interpreted. The byte ceiling is not total algebra-work admission. |
| `check_lean_export_json` | Native NDJSON importer and kernel admission, declaration identities and actual environment axiom footprints. Line/record limits include metadata/newlines; delivered bytes have no authenticated completeness footer. This is stronger evidence than a CAS computed result, with the reported assumptions still relevant. |

These exports are synchronous. Their local counters and cooperative timeouts
do not establish global request cancellation, cumulative heap admission or
complete proof availability for every solver verdict. The Lean report's
provenance is untrusted metadata rather than byte authentication. No altered
artifact or operational reproduction was constructed during this review.


## Remaining native permutation-group candidates

The main module reexports [Sylow/structural operations](../../../crates/axeyum-cas/src/permgroup_sylow.rs)
and [isomorphism/presentation operations](../../../crates/axeyum-cas/src/permgroup_iso.rs).
They must be included when assessing further group exposure; reading only the
main file's methods misses this surface. These names are candidates, not
additional labels in the current primary WASM catalog:

| Native family | Admission and result obligations before exposure |
| --- | --- |
| `derived_subgroup` | Native production currently materializes all ordered-pair commutators after an element ceiling of2,000. Admit pair work, permutation products/inverses, retained generators and subgroup construction/replay cumulatively; preserve both complete orders and action dimensions. |
| `sylow_subgroup`, `sylow_count` | Admit candidate search, subgroup construction, conjugation/recount and certificate copying; preserve prime/source identities and the distinction between a subgroup and a certified count. |
| `is_normal`, `normal_closure`, `quotient_order` | Preserve ambient/subgroup action, containment and normality obligations. Admit conjugation/closure and both producer/checker paths; a quotient order is not a quotient multiplication table. |
| `invariants`, `distinguish` | Review their dependent center/derived/order/conjugacy computations. A differing invariant can distinguish groups; agreement of the carried tuple is not an isomorphism conclusion. |
| `isomorphism` | Preserve explicit isomorphic, not-isomorphic and unknown outcomes. The native negative reasons distinguish an invariant difference from constrained-search exhaustion. Admission must cover candidate generation, backtracking/relators, subgroup construction and replay; an element bound alone is not a search-work bound. |
| `presentation` | Preserve relators, source order and completed-versus-declined coset enumeration. Admit relator word volume, table construction and checker work. A declined enumeration must not be promoted to a completed cardinality argument. |

These are source-review requirements, not completed admitted implementations,
new runtime evidence or a claim that every native group helper was traced.
The prospective center/conjugacy integration remains separate and gated.


### Structural group call paths and admission boundaries

Source inspection of `permgroup_sylow.rs` distinguishes the following native
paths. These are implementation observations, not new test results or
additional WASM labels. The existing fixed enumeration ceilings do not
constitute cumulative admission for these paths.

| Candidate | Current producer and replay path | Required admitted boundary |
| --- | --- | --- |
| Normality | `is_normal` checks common action and subgroup-generator membership, enumerates both groups, then checks conjugation of subgroup elements by ambient elements. `NormalityCertificate::verify` rechecks both order receipts and containment; the positive branch repeats the exhaustive conjugation check. The negative branch checks witness membership and tests its conjugate against an enumeration of the subgroup. | Account for both order replays, membership traces, enumerations, inverse/product images, canonical keys and lookups, receipt copies, and result publication. Preserve distinct normal/non-normal outcomes and limit refusal. Both branches need admission even though their enumeration scopes differ. |
| Normal closure | `normal_closure` enumerates the ambient group, collects conjugates of the supplied subgroup generators, constructs a new group and copies three order receipts. Replay checks all three orders and action dimensions, checks containment, regenerates the conjugate generators and compares complete canonical element sets. | Admit the retained conjugate-generator volume before subgroup construction, both canonical sets, each enumeration and independent replay. Preserve the requirement that the input subgroup lies in the ambient group. Deduplicating conjugate generators is a possible implementation choice; no memory or speed improvement has been measured here. |
| Quotient order | `quotient_order` calls `is_normal`; replay verifies its nested normality receipt, requires the normal branch, checks nonzero divisor and divisibility, then compares the exact order quotient. | Carry the normality workload and complete source/subgroup identities into both production and replay budgets. The returned scalar establishes an order, not representatives, multiplication, or a quotient action. |
| Sylow subgroup | Production enumerates the ambient group, collects prime-power-order elements and repeatedly constructs candidate generated subgroups until reaching the target prime part. Replay checks both orders, common action, the claimed exponent/order and generator containment. | Validate the prime-domain precondition independently before making a Sylow claim; admit element-order calculations, candidate-list storage, repeated subgroup construction/membership, receipt copying and replay. These requirements do not assert a demonstrated failure. |
| Sylow count | Production and replay enumerate the ambient and supplied subgroup, materialize canonical conjugate-subgroup sets and count distinct sets. Replay also checks the arithmetic count conditions. | Bind the supplied subgroup to a checked Sylow premise for the same ambient group and prime, rather than treating a conjugate count alone as that premise. Admit the nested retained image sets, conjugations, sorting/comparison and all premise replay. Arithmetic count conditions do not replace the subgroup premise. |
| Invariants and distinction | Production composes abelianness, center, derived-subgroup and conjugacy results, plus an element-order histogram. Replay checks the component receipts, equality of their ambient order receipts, scalar fields, histogram and sorted class sizes. `distinguish` compares the tuple in a fixed priority order. | Share cumulative admission across all component computations and repeated receipts; admit element-order arithmetic, histogram nodes, class-size storage and copies. Preserve agreement as failure to distinguish by this tuple, with no isomorphism conclusion. |

The isolated admitted center/conjugacy/derived implementations are separate
from these legacy composing methods: adding admitted leaf methods does not
implicitly redirect `invariants` or its checker. Any future binding for the
composite must explicitly select the admitted paths and maintain a shared
budget through all of them. This is a source-level integration obligation,
not evidence of a new runtime failure.

Further source inspection fixes two composite admission details. The native
[`Permutation::order`](../../../crates/axeyum-cas/src/permutation.rs) computes
cycle lengths and combines them with checked LCM arithmetic; its Euclidean GCD
loop and cycle-storage allocations also need admission when called for every
element in an invariant histogram. Arithmetic overflow must retain its native
decline behavior. Structural equality of the nested ambient order receipts,
histogram comparison, and sorting/comparison of class sizes need charged work
as well as charged storage. Binding each component to its own source does not
require the two groups passed to `distinguish` to have equal action degrees:
the existing native D4/Q8 comparison uses degrees four and eight. Agreement of
the invariant tuple remains only an agreement result. These are source-review
requirements, not implemented admitted helpers or measured runtime gains.

For the Sylow routes, `p_adic_valuation` currently delegates to native integer
factorization and selects the entry matching the requested prime. Thus it is
not merely repeated division by an unchecked base. A new admitted route must
account for that factorization or replace it with an independently checked,
budgeted prime-domain and full-prime-part computation; bounding group
enumeration alone does not account for the arithmetic helper. No measured
arithmetic failure is asserted here.

The count receipt carries two order receipts, a prime and a count; it does not
carry a nested `SylowCertificate`. Its replay currently checks the two orders,
common action, count congruence/divisibility and the recomputed conjugate count.
A future admitted count route therefore needs an explicit independently checked
Sylow premise for those same source groups before interpreting the conjugate
count as the number of Sylow subgroups. This is an exposure requirement derived
from the call path, not a constructed counterexample or a new runtime result.

### Isomorphism and presentation replay review

Further source inspection of
[`permgroup_iso.rs`](../../../crates/axeyum-cas/src/permgroup_iso.rs)
identifies the following requirements for the next admitted implementation.
These are observed call paths and prospective admission requirements, not new
runtime tests, demonstrated failures, kernel theorems or performance results.

* Positive isomorphism replay verifies three complete orders: the left source,
  right source and generated image subgroup. It checks image count/action,
  image subgroup source equality, target membership, element-order preservation,
  regenerated Schreier relations and full image order. Source actions can have
  different degrees. Admission must cover these independent checks and receipt
  copies, including the relation derivation; checking only the returned map or
  equal source orders would omit existing obligations.
* Search prepares conjugacy data for both sources and enumerates the target.
  Each source strong generator gets a retained candidate list selected by its
  element order and conjugacy-class size. Backtracking evaluates complete
  assignments against relations and constructs generated image subgroups.
  Charge candidate-list storage, repeated class/key comparisons, assignment
  copies, relation evaluation and each subgroup construction to one allowance.
  An explicit search-depth policy is also needed for the recursive traversal.
  The native order ceiling alone does not measure any of these costs.
* Native search returns an `Option` for its private search result, with `None`
  covering both prerequisite declines and absence of a successful assignment.
  An admitted replacement must distinguish a resource/representation decline
  from completed exhaustion. Only completed exhaustion can support the native
  negative-search conclusion. Its receipt replay reconstructs both source
  groups and repeats the search; that repeated workload needs admission too.
  A differing invariant remains a separate negative reason. Tuple agreement
  alone supplies neither the positive nor the exhausted-search conclusion.
* Presentation production retains a sorted set of Schreier relations and runs
  bounded coset enumeration. A completed result carries another copy of the
  relations and the table. Admit word construction, sorting/deduplication,
  copies, table cells, scans, coincidence queues and redirects before growth.
  Enumeration can retain merged-away rows, so admission must account for
  transient allocated rows rather than just the final live coset count.
* Presentation replay always checks the complete group order and evaluates
  each carried relation in that group. The declined enumeration branch returns
  after these checks: successful receipt replay in this branch does not assert
  that coset enumeration completed or establish the presented group's order.
  The wire result must retain that distinction explicitly.
* A completed table is checked for shape, range, inverse columns and relation
  closure, then compared to a new run of the same deterministic enumeration
  engine. The presentation also binds generator count, exact relations and
  order to the group receipt. Same-engine replay plus structural checks is the
  observed guarantee; an independent enumeration algorithm or kernel admission
  has not been established by this review.

No isomorphism or presentation WASM operation is added by this review. Genuine
receipt round trips, finite native comparisons and quota-boundary tests will
be evidence for the eventual implementation, rather than universal proofs of
these algorithms.

### Coset-enumeration admission map and declined-result scope

A further trace of `find`, `resolve`, `scan_and_close`,
`process_coincidences` and `enumerate_cosets` in the same native module gives
the following implementation requirements. These are source observations and
requirements for an admitted replacement, not newly executed tests or a
reported failing certificate.

| Native phase observed | Admission required before exposure |
| --- | --- |
| Column preparation | Check doubled generator-count arithmetic, decoded relation indices and contiguous-vector headroom before converting all relation words to column vectors. Admit word visits, outer headers and retained column entries. |
| Initial and newly defined cosets | Admit each optional-transition row, redirect index and alive marker before growth. Charge the outer row header separately from its cells. The native row bound counts retained backing rows, including rows later merged away. |
| Union-find and transition resolution | Charge every pointer-halving step and transition lookup; the number of retained rows alone does not bound repeated visits. Preserve deterministic smaller-index survivors. |
| Relation scans | Charge forward/backward scan iterations and all newly defined rows. A finite row-bound decline must stay distinct from shared work/storage refusal. |
| Coincidence processing | Admit each queued pair before enqueueing, each queue visit, redirect traversal and per-column transplant/consistency check. Merging happens immediately in the current engine; changing that order would require renewed result/replay validation. |
| Completion passes | Charge repeated passes and the scan for the lowest undefined transition. Preserve coset/relation/column order so replay remains deterministic. |
| Compaction | Admit live-id and full backing-row index vectors, then new outer rows and every compacted transition cell. Old rows remain retained while the compact table is built, so final output size is insufficient admission. |
| Completed receipt replay | Admit structural table checks, temporary relation-column lists, the new enumeration, exact table comparison, relation copies and group-order replay. Output conversion and publication replay remain separate consumers of the same request allowance. |

`PresentationCertificate::verify` currently checks the group-order receipt and
evaluates every carried relation before inspecting the enumeration outcome. Its
`Declined` branch then returns success without re-running enumeration or checking
the carried decline bound. The observed mathematical assurance of that branch
is therefore the checked relations in the group; receipt success does not itself
verify that enumeration exceeded that reported bound or completed a presented
order argument.

Before a presentation export, close the result contract explicitly: distinguish
checked relations, a completed table/order argument, algorithmic bound decline
and shared resource refusal. If a decline-bound observation is advertised as
replayed evidence, its corresponding bounded computation must be checked; if it
is only producer metadata, label it accordingly. Neither a declined branch nor
a structurally closed table alone establishes the full presented order. The
existing completed checker also repeats its deterministic enumeration engine;
that assurance must not be described as a second independent algorithm or
kernel admission.

### Consumer contract for admitted isomorphism and presentation

Source review of the separate native search frame535eccca and presentation
frame3e5a6781 identifies the next wire requirements. These implementations are
not yet combined with the invariant wire frame11279f2f or exposed in WASM.
Their repaired positive-replay helper files are byte-identical; their module
and public-export additions require an additive merge. The prospective consumer
must retain these distinctions rather than reduce them to a boolean:

| Native result | Wire data and replay required |
| --- | --- |
| Isomorphic | Carry all three complete order receipts and ordered generator images. Bind both independent source actions and generator sequences to the statement; replay the positive certificate under the request allowance before publication. |
| Not isomorphic: invariant difference | Carry the complete distinction receipt, including both nested invariant receipts and the named differing field. Preserve the existing distinction codec and replay rather than replacing it with a tuple summary. |
| Not isomorphic: exhausted search | Carry both complete source-order receipts. Replay reconstructs both groups and repeats the complete admitted search, including fresh conjugacy data. Producer success alone does not pay for or establish publication replay. |
| Unknown: native search ceiling | Preserve the native bound and both source orders as decimal wide values. This branch provides no positive or negative isomorphism certificate. A caller element limit or shared-budget refusal remains a separate resource outcome. |
| Presentation: completed enumeration | Carry source order, signed relators, generator count, complete transition table and its claimed order. Replay checks the presentation obligations, structural table conditions and the deterministic enumeration result. This is same-engine replay, not an independent enumeration algorithm or kernel theorem. |
| Presentation: algorithmic bound decline | Carry source order, signed relators and the actual carried coset bound. The new admitted replay checks relations and repeats that bounded enumeration, requiring a decline. This does not establish a completed presentation-order argument. |
| Resource or representation refusal | Preserve the typed refusal and omit a mathematical conclusion/certificate. A refusal while importing, converting or independently replaying a successful producer result prevents publication of that result as checked. |

Import must charge every nested receipt, generator image, signed word, row
header and transition cell before allocation, using checked target-width
conversions. Signed relator letters need an explicit wire representation and
range checks before conversion to the native signed index type. Wide orders
must retain exact decimal encoding. The current dual-source statement fields
supply the two action degrees; presentation also needs its requested coset
bound bound into the statement. One shared allowance must cover construction,
production, wire conversion, import and publication replay.

Before runtime exposure, validate the combined native source, genuine positive
and both negative receipt families, explicit unknown/decline outcomes, and
quota refusals in host and both actual WASM profiles. Existing native-suite and
debug invariant-wire results do not establish these new consumer paths.


### Root-analysis phase and result contract

Further inspection of `Polynomial::to_univariate`, `univariate_coeffs`,
`resultant_of_coeffs` in the CAS library, the machine Sturm module and the IR
polynomial helpers establishes these call paths. These are source observations
and implementation requirements, not new runtime measurements or demonstrated
incorrect outputs.

| Phase | Observed work and admission required |
| --- | --- |
| Expression to coefficients | `univariate_coeffs` calls native `normalize` and then `to_univariate`. The latter grows a dense vector from monomial exponents. Admit normalization work, monomial/name retention, dense length and target addressability before growth; a later GCD iteration bound cannot cover this allocation. |
| Square-free reduction | Derivative, Euclidean remainders, monic normalization and exact division retain coefficient vectors. Charge their visits, arithmetic, copies and overlapping storage. Keep representation overflow distinct from work/storage refusal and from a zero polynomial's non-finite root set. |
| Sturm chain | Retain the input, derivative and successive negated remainders. Admit each retained member and temporary remainder before growth, plus sign evaluation of every coefficient at every endpoint. |
| Isolation | Build the chain and Cauchy bound, then visit a worklist of endpoint/count tuples. A split evaluates variations at its midpoint and both endpoints; charge repeated visits and both new tuples. The legacy worklist guard returns a decline when exhausted. |
| Approximation | The outer helper computes square-free reduction and calls isolation, which computes it again. Refinement evaluates a lower-endpoint sign and successive midpoint signs. A prepared analysis could retain one square-free polynomial/chain for repeated operations; that is a design option, not a measured optimization. |
| Refinement success | The legacy refinement guard leaves its loop and proceeds to a midpoint return; exact midpoint evaluation is another success path. An admitted implementation must verify the requested accuracy condition or exact-root condition on every success path and return a typed refusal when the condition cannot be established. This trace establishes no failing input or observed accuracy violation. |
| Interval scope and ordering | Isolation intervals are half-open and may use root endpoints. Refine using a condition valid for those endpoints, such as checked variation counts, rather than silently adding a non-root endpoint assumption. Legacy final sorting maps an unavailable checked comparison to equality; an admitted output must establish ordering/disjointness or decline. No ordering failure is asserted here. |
| Resultants | Coefficients are wrapped as constant-polynomial cells before the Sylvester matrix and determinant routines. Admit checked summed dimensions, every cell/header and determinant workspace before construction; include coefficient-vector copies and output conversion. |

The machine Sturm implementation is deliberately retained as an independent
counterpart to the bignum arithmetic route, as documented in its module and
ADR-1710. Admission work must preserve that distinction; replacing both with
one chain would erase the differential check. A shared rational pool can help
wide input/output representation, but it does not turn this checked i128 engine
into a wide-arithmetic engine. Pool retention and component growth need their
own accounting if the wide path is extended.

A coefficient-input engine is a useful implementation boundary. It does not
finish admission for the existing expression-input root route until bounded
normalization/dense extraction, analysis, repeated checking and output conversion
all consume the same request allowance. Preserve distinct-root rather than
multiplicity semantics, empty results for nonzero constants, explicit zero-
polynomial scope and arithmetic/resource refusals. No new native or WASM route
is implemented or verified by this review.

## Matrix-group action and arithmetic admission review

This is a source trace of `matgroup.rs`, `ntheory.rs` and the existing
`permgroup_admitted.rs`, not an executed matrix-group WASM route or a
demonstrated failing input. The public surface includes modular determinants,
vector/projective constructors, action certificates, special-determinant
classification and single-element order certificates. A native action
certificate and a permutation-group order certificate establish different
obligations; neither should be replaced with an unbound order summary.

| Phase and source observation | Requirement before exposure |
| --- | --- |
| `MatrixGroup::build` checks primality/dimension and validates/inverts generators before calling `enumerate_points`. Each determinant copies a square matrix and performs elimination. | Admit dimensions, all matrix cells/headers/copies, repeated primality/inversion/elimination work and generator volume before that work. The later point ceiling does not account for these earlier phases. |
| `enumerate_points` computes a checked target-width power, visits raw vectors, and uses a sorted set of retained points. Projective normalization occurs during that scan. The set-size ceiling is checked after insertion. | Admit raw-vector visits as well as retained-point count, vector coordinates, set nodes/comparisons, normalization inversions and eventual list conversion. A projective image count alone does not describe the scan's work. Check addressability separately from portable logical counters. |
| Matrix-vector products, matrix-matrix products, determinant elimination and projective normalization use direct signed integer multiply/add/subtract before modular reduction. | Establish a sufficient arithmetic range before calling this path, or use checked/overflow-safe modular primitives and typed refusal. Valid residues alone do not supply that range argument. No overflow execution is asserted here. |
| `ntheory::is_prime` documents exact correctness below its deterministic range and probable-prime scope above it. Matrix-group construction calls that predicate. | A field-labelled certified route needs an exact primality obligation in its admitted domain or independent exact prime evidence. Do not silently upgrade the predicate's documented scope for a wider field parameter. |
| Producer and `ActionCertificate::verify` independently enumerate points and recompute each generator image, including determinant validation, index maps and bijection checks. Production retains original matrices/points plus a clone of generator images before downstream group construction. | Charge both complete action computations, every retained copy and temporary vector/map under one request allowance. Bind prime, dimension, action kind, ordered matrices, canonical ordered point set and corresponding ordered permutation images. Replay imported wire data before publication. |
| `MatrixGroup::build` enters the ordinary `PermutationGroup::from_generators` after action construction; the admitted constructor takes a caller-owned mutable `GroupBudget`. Some existing constructors/order paths use `expect` after downstream `Option` results. | A new admitted action path must enter `from_generators_admitted` with the remaining allowance and carry build/order-representation declines as typed results. A valid action dimension is not itself an argument that every order representation fits. This source review establishes no panic input. |
| `special_certificate` recomputes determinants and clones matrices; `is_special` constructs that receipt even when returning a boolean. Its checker recomputes determinants/classification. | Admit repeated elimination and copies; bind the determinant classification to the already validated action/source. All supplied generators having determinant one establishes the generated group's containment condition; it does not alone identify that group with the full special linear group. |
| `order_of_element` uses the faithful vector action. Its checker recomputes the action/permutation order, then checks matrix powers and reduced powers using order factorization. | Admit the action twice, cycle/order work, factorization, matrix powering and copies; preserve both checks and exact representation refusals. Complete source/action binding remains necessary even if a scalar claimed order agrees. |

Vector action and projective action require different result labels. The
faithful vector-action image has the original generated matrix group's order.
A projective action reports the order of the generated image on lines; it
need not retain the order of the original matrix group. Determinant-one or
invertible generator classification alone does not prove that the generators
generate the full named classical group. An adapter must report the actual
generated source and action, without assigning a stronger group identity.

The first implementation boundary to resolve is cumulative admission for
action construction and independent action replay before using the existing
admitted permutation machinery. These are requirements for further work,
not a chosen new public API, a performance measurement or new proof evidence.

### Matrix bridge budget and arithmetic reuse boundary

A further source trace identifies implementation boundaries before an admitted
matrix adapter can reuse the permutation-group engine. These observations do
not establish a runtime failure or a chosen new public API.

- `GroupBudget::charge`, `tick`, `slots` and `nodes` are `pub(super)` inside
  `permgroup_admitted`; the sibling public `matgroup` module cannot call them
  directly. An admitted bridge needs an explicit internal charging boundary or
  a caller-owned composition that shares work with the downstream group budget.
  Merely passing the remaining budget after unrestricted action construction
  cannot account for the earlier work. The exact internal interface remains
  an implementation decision to record before changing that boundary.
- `storage_addressable` sizes image slots as `usize`, word slots as at least
  `i64`, and collection headers separately. Matrix entries/point coordinates
  are `i128`. Reusing an image count as a matrix-cell count would not establish
  the corresponding contiguous-vector size check. Admit actual coordinate and
  row/header sizes with checked arithmetic, including retained and temporary
  copies, before allocation. Portable logical counters and target byte limits
  remain distinct obligations.
- `ntheory::mul_mod` already implements the unsigned modular multiplication
  used by its primality/exponentiation paths, but it is private to that module.
  Its existence is a reuse candidate, not evidence that the direct signed
  products in matrix arithmetic use it. Before sharing it, state and preserve
  its reduced-operand/modulus preconditions and charge its work. Inversion
  additionally enters `extended_gcd`; a multiplication change alone does not
  establish admission or representation bounds for that path.

The intended exposure remains vector and projective actions with their distinct
result scopes, complete source-bound action data and independent replay. These
requirements do not select an arbitrary small-field shortcut as the final
capability. Wider domains still require exact field evidence and arithmetic and
resource obligations; unsupported evidence must remain a typed decline. No new
matrix route, benchmark result or kernel theorem follows from this trace.

## Character-table assurance and admission boundary

These observations come from `chartable.rs`, particularly its explicit
checker-scope documentation, `CharacterTableCertificate::verify`, cyclotomic
arithmetic and the abelian producer. They are source observations, not runtime
results or a constructed acceptance counterexample.

The supplied-table checker validates classes, square dimensions, the field
determined by the recomputed group exponent, row/column orthogonality, positive
integral degrees dividing the group order, exactly one trivial row and Galois
consistency. The module explicitly states that these checks do not establish
that every row is the character of a representation. A future imported-table
route must retain that limited conclusion. The module has no nonabelian table
producer.

The abelian producer additionally requires singleton classes and constructs
rows by propagating generator images as homomorphisms over the element list.
That producer property does not transfer to arbitrary imported rows merely
because the necessary-condition checker passes. A route seeking the stronger
abelian conclusion needs independent imported-row homomorphism checks bound
to complete checked group/class data, plus row distinctness, cardinality and
completeness obligations. This is a future contract requirement, not a claim
that such admitted replay exists.

| Observed work | Admission required before exposure |
| --- | --- |
| Cyclotomic degree performs a totient scan; reduction reconstructs the modulus and retains rational vectors. Products allocate convolution storage; Galois substitution constructs powers and scaled coefficients. | Charge conductor scans, modulus construction/reduction, coefficient widths, vectors and temporaries before growth. Modulus reuse is an optimization hypothesis, without measured benefit here. |
| Class replay derives representatives, orders and exponent. Galois checking builds image keys and repeatedly composes powers. | Charge action-degree-dependent keys, class storage, order/exponent work, powers and complete replay. Use checked exponent/dimension arithmetic and typed representation refusals. |
| Orthogonality traverses triples of indices using exact cyclotomic arithmetic; every cell retains a coefficient vector. | Admit cells, aggregate coefficient slots/widths, cubic relation work, conjugations and reduction temporaries. Row count alone does not bound bytes or arithmetic. |
| Abelian production bounds generator-image tuples by4096 after class construction and element/key copies; each tuple propagates over element/generator edges and may retain a full row. | Charge upstream group/class work, every propagation, assignments, retained rows, sorting/deduplication and conversion. The tuple ceiling is not a cumulative request budget. |

Existing shared rational-pool infrastructure may support exact coefficient
conversion, but retention, conversion and replay still need admission. No new
WASM operation, certificate fixture, performance result or kernel theorem is
introduced by this review.

## Number-field and quadratic-unit exposure scopes

Source inspection of `numberfield.rs` establishes the distinctions below. This
is a review of prospective exposure, not an executed WASM route or evidence of
a demonstrated invalid acceptance.

| Native path | Checked scope and requirement for wire exposure |
| --- | --- |
| `NumberField::new` | Trims the polynomial, requires positive degree and monicity, and decides irreducibility through the native rational factorization path. Coefficients outside that path's representable domain can yield `IrreducibilityUndecided`; preserve that decline rather than assuming a field. Admit normalization, conversion, factorization, repeated work on error paths and retained field identity. |
| `InverseCertificate::verify` | Checks coefficient-vector dimensions, nonzero element and the reduced product identity modulo the supplied polynomial. It does not call `NumberField::new`. A result labelled as a field inverse must separately bind the receipt to an admitted validated field; the polynomial identity alone is a different obligation. This is a source contract distinction, not a forged-receipt observation. |
| `NormTraceCertificate::verify` | Reconstructs a validated field and multiplication matrix, checks a supplied monic degree-n polynomial annihilates that matrix, and independently checks norm by determinant and trace by diagonal sum. Preserve those concrete checks. A separate public full-characteristic-polynomial claim needs its own reviewed obligation rather than being inferred from the route's name or comment. Charge field revalidation, matrix construction, polynomial evaluation, determinant and exact coefficient growth cumulatively. |
| Element minimal-polynomial route | Preserve the stated monic, annihilating and irreducible obligations, including the containing field and element identities. Admit polynomial evaluation, rational factorization and all intermediate coefficient/matrix storage before publication replay. |
| `FundamentalUnitCertificate::verify` | Checks a positive nonsquare radicand, positive representative and exact norm ±1. `ExhaustiveBelow` additionally replays the search over smaller positive second coordinates; `Uncertified` carries no checked minimality conclusion. Preserve that distinction and the module's `Z[sqrt(d)]` ring scope rather than silently changing the ring of units. |

The producer's minimality-search ceiling does not itself admit arbitrary imported
receipt replay. The actual carried search bound and wide-integer arithmetic
must consume the request allowance before loops or growth. A verified positive
unit with unverified minimality remains a useful result, with precisely that
scope; a resource refusal cannot promote it to a minimality conclusion.

Exact coefficients need stable decimal rational encoding, complete modulus and
element binding and shared-pool accounting where conversion uses the rational
pool. Pool reuse is not evidence that coefficient growth, dense matrices or
polynomial arithmetic have been admitted. No certificate fixture, trigger, new
public route, benchmark or kernel proof is provided by this review.

## Isolated matrix implementation and validation checkpoint

The earlier matrix tables record the source review that motivated implementation.
An isolated candidate now implements admitted determinant/primality prerequisites,
canonical vector/projective point construction, native action/group construction
and source-bound replay (ADR4500; native bridge473862575). The WASM adapter
55ed1cf0a/ea787c23d exposes action, group-order and receipt-check requests in that
candidate. Local source integration is underway; primary package validation and the fresh
aggregate gate remain pending.

The adapter uses nonnegative decimal strings for exact scalars, charges input
conversion before scanning/parsing, and preserves typed representation/resource
refusals. A shared native MatrixBudget spans construction and replay; cumulative
wire accounting covers conversion and receipt projection. Imported receipts bind
to explicit expected modulus, dimension, action and ordered generators. Action
and order conclusions remain separate. Vector order describes the generated
matrix group; projective order describes its image. Results explicitly label
native replay with `kernel_admitted:false`. These are source contract observations,
not a proof that every possible request is handled within every proposed limit.

Finite validation evidence: native bridge2305CAS tests passed/11ignored; all9
native bridge and8adapter guard deletions were independently checked with passing
baselines and one failing designated test per deletion. The adapter206host tests
passed. Actual debug and release WASM each passed8291checks in Node and Chromium plus333
playground checks, with pinned source, stage-exit, log and artifact hash audits.
Full workspace libraries independently passed8891/16ignored, including kernel
2654/1ignored. Explicit full-feature solver tests independently passed2010;
release all-target compilation independently checked all26libraries.
Both WASM profiles are independently verified.
These tests establish their observed results; they do not prove universal
correctness, kernel admission, benchmark gains or primary deployment.
[Execution evidence and retained limitations](../../plan/notes/wasm-runtime.md).
