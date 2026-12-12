# axeyum-wasm

WebAssembly binding for Axeyum's full pure-Rust SMT-LIB dispatcher. No native
solver or server is required. The single-query API returns JSON with distinct
`sat`, `unsat`, `unknown`, and `error` statuses and declared logic/status metadata.

`solve_smtlib_session_json` also exposes ordered incremental queries, assumptions,
models, values, assertion queries, unsat cores and checked Alethe proof output.
`optimize_smtlib_json` exposes independent and lexicographic Int/unsigned-BV
objectives with exact decimal-string optima and per-objective search budgets.

Unsupported commands and command-state errors remain explicit in the response
stream. Models and proofs retain the native solver's replay/checking boundaries
and representability limitations.

```sh
scripts/cargo-serialized.sh test -p axeyum-wasm
scripts/cargo-serialized.sh build -p axeyum-wasm --target wasm32-unknown-unknown
```

`cas_json` adds structured native CAS operations, exact rational values, and
independently rechecked equality/integration witnesses. See the
[WASM CAS guide](../../docs/user-guide/wasm-cas.md) for the wire format.

See the [WebAssembly user guide](../../docs/user-guide/wasm.md) for packaging.
Generated `pkg/` output is not committed. Calls are synchronous; solver timeouts
are cooperative query budgets. Use a worker for a responsive UI and cancellation
during long runs.

`check_lean_export_json(ndjson, max_line_bytes, max_records)` independently
admits an in-memory lean4export stream and returns declaration identities and
actual kernel axiom footprints. No arena handles escape; see the
[WASM guide](../../docs/user-guide/wasm.md) for limits and completion semantics.

`check_cnf_evidence_json(request)` independently checks full CNF models and
text/binary DRAT or textual LRAT against explicit DIMACS premises. Proof step
limits and optional source/proof volume admission decline as unknown; incomplete
proofs never certify UNSAT. A fixed predecode cap and target parser/storage checks
remain independent of raised profiles; these are not heap or time quotas.

`CnfSession` retains native CDCL state across JSON operations for clause additions,
nested scopes and temporary assumptions. `cnf_session_json(request)` executes a
batch in one session. SAT models are projected and rechecked; UNSAT answers carry
an independently checked proof over active original clauses and a checked
assumption subset. Lifetime derived-addition/literal quotas stop before
permanent growth, with counters and safe recovery after refusal. See [incremental CNF](../../docs/user-guide/wasm.md#incremental-cnf-sessions).

`solve_cnf_json(request)` searches DIMACS directly with the native CDCL core.
SAT returns a rechecked total Boolean assignment; UNSAT returns independently
checked text DRAT. Both can be replayed through the evidence endpoint. Strict
JSON controls admit input size, variables, clauses, literals and conflicts.
The shared source-aware recorder admits proof steps/literals/bytes during
production before storage grows; target vector addressing is checked separately.
See the [WASM guide](../../docs/user-guide/wasm.md#direct-cnf-search).

`solver_json(request)` adds strict configured solve/session/box/lex requests,
with budget strings, native BV policies, model preferences and replayable
effective configuration. Request `{"op":"capabilities"}` for its control catalog.

The CAS `matrix` domain adds exact symbolic/rational matrix operations,
elimination and decompositions with explicit zero-dimensional shapes and an
adjustable materialization ceiling. Its operation catalog is available through
`{op: "matrix", request: {operation: {op: "capabilities"}}}`.

`integer_gcd` in the CAS API produces arbitrary-precision, statement-bound
Bézout receipts checked by the shared arithmetic verifier. Integer inputs,
gcd and cofactors are decimal strings, including values beyond i128.

`check_geometry_certificate_json(input, max_bytes)` independently replays native
geometry cofactor artifacts, preserving exact JSON integer bytes and reporting
actual checker coverage. Its scope is the artifact's formal polynomial context;
prose labels and kernel admission are separate.

The CAS `boolean` domain exposes named formulas, strict evaluation, truth tables,
semantic properties, equivalence, full normal forms and QMC simplification.
Enumeration and output nodes have explicit admission limits; transformations
pass exhaustive equivalence replay. See the [CAS guide](../../docs/user-guide/wasm-cas.md#named-boolean-algebra).

The CAS `finite_field` domain adds exact prime-field polynomial arithmetic,
division, gcd, modular powers, irreducibility, factorization and complete roots.
Factor replay preserves the non-monic unit; zero polynomials represent all field
roots explicitly. See the [CAS guide](../../docs/user-guide/wasm-cas.md#prime-field-polynomials).

Scalar and matrix rational inputs accept arbitrary-precision decimal components,
so large exact outputs can be reused without narrowing. Literal promotion pool
exhaustion remains an explicit unknown result through both routes.

The CAS `gf2` domain exposes bounded binary polynomial arithmetic and Rabin
irreducibility receipts, with a separately callable identity checker bound to
the requested polynomial. Exponent arrays use parity: duplicates cancel.
See the [CAS guide](../../docs/user-guide/wasm-cas.md#binary-polynomials-and-rabin-receipts).

The CAS `number_theory` domain exposes independently replayed prime, composite,
absolute-value factorization and CRT receipts, including both CRT directions.
Stored checkers are callable separately from producer search. See the
[CAS guide](../../docs/user-guide/wasm-cas.md#number-theory-receipts).

The GF(2) domain also encodes and checks native canonical half-degree artifacts,
preserving their exact bytes, statement and dual-checker boundary. Stored
artifacts can project their full receipt back into the general polynomial API.
See the [CAS guide](../../docs/user-guide/wasm-cas.md#canonical-binary-polynomial-artifacts).

`cas_json_with_limits(request_json, limits_json)` configures request/literal and
exact-evaluation admission. The original `cas_json` uses documented defaults.
Conservative growth and volume estimates decline as unknown before native
wide evaluation. Laplace recursion and symbolic linear matrix-power work also consume
the node budget; Laplace operations also admit nominal source-entry cloning
volume. Larger numeric determinants can use the separate Bareiss route.
Numeric matrix powers use repeated squaring and shared admission for native exact
rational products, supporting wide values and large finite-order exponents.
See the [resource guide](../../docs/user-guide/wasm-cas.md#cas-resource-admission).

Symbolic polynomial normalization admits actual native term work and nominal
monomial/name cloning through configurable profiles. It retains practical
binomial expansion, cancellation and native overflow/fragment declines; see the
[resource guide](../../docs/user-guide/wasm-cas.md#cas-resource-admission).

The CAS `permutation` domain exposes exact native bijections, composition,
inverse, cycles, parity, order, point application and full-u64 powers. Degree
and nominal point-work admission are configurable; large orders are decimal
strings. See the [CAS guide](../../docs/user-guide/wasm-cas.md#exact-permutations).

The CAS `statistics` domain computes all six rational statistics with native
bounded arbitrary-precision arithmetic and per-request values, including wide
means and centered moments. Profiles admit component/intermediate widths and
nominal work; results carry `work_bits_used` without a proof claim. See
[exact statistics](../../docs/user-guide/wasm-cas.md#exact-statistics).

The CAS `fps` domain exposes first-class arbitrary-precision formal power
series, finite-precision arithmetic/calculus and independently replayed inverse,
reversion, rational expansion and recurrence receipts. It avoids the IR rational
pool and preserves unknown coefficients beyond truncation. See the
[CAS guide](../../docs/user-guide/wasm-cas.md#formal-power-series).

The CAS `sequences` domain adds linear and polynomial recurrence discovery,
rational generating functions and complete native certificate replay. These
receipts certify the supplied finite term population. They do not prove a law
for future terms. Arbitrary-precision coefficients share the FPS admission
profile. See the [sequence guide](../../docs/user-guide/wasm-cas.md#sequence-recurrences).

The CAS `analytic_series` domain adds convergence radii, finite coefficient
asymptotic evidence, exact dominant-pole amplitudes and complete native replay.
It preserves lower-bound and algebraic radius claims, all nested witnesses and
finite-sample scope. Shape, width and nominal work admission precede native
production/checking. See the [analytic guide](../../docs/user-guide/wasm-cas.md#analytic-series-evidence).

The CAS `permutation_group` domain exposes native order, membership, standalone
orbit, stabilizer, abelianness, Cayley-table, coset, center, conjugacy-class and derived-subgroup operations with cumulative
resource admission and complete
receipt replay. Produced receipts can be checked again through the same domain;
see [permutation groups](../../docs/user-guide/wasm-cas.md#permutation-groups).

Permutation-group requests also expose admitted `normality` and `quotient_order`,
binding both ordered generator sources and replaying complete order/witness
receipts before publication. See the CAS guide for limits and result scope.

`normal_closure` carries three complete group orders and independently checks
the exact regenerated closure, with both ordered input sources bound.

`sylow_subgroup` and `sylow_count` bind a decimal prime, replay complete group
orders and establish the same-source Sylow premise before accepting a subgroup
or count. Enumeration, prime arithmetic, candidate/retained-set volume and
publication/import replay share cumulative admission. See the CAS guide.

`invariants` retains the complete order, abelianness, center, derived-subgroup
and conjugacy receipts, together with the element-order histogram and sorted
class sizes. `distinguish` compares two such tuples, with independent action
degrees and ordered generator sources. A differing field distinguishes the
groups; `invariant_agreement` establishes agreement of the tuple and carries no
isomorphism claim. Decimal strings preserve wide orders. Native construction,
conversion and independent replay share admission limits; a resource refusal
publishes neither a claim nor a certificate.

`query_json({op: "export_smtlib", source})` exports the complete typed query
with canonical declaration names, source identity maps and explicit resource
allowances. It preserves assertions, assumptions and the original source digest.
This returns serialization, without a solver verdict or kernel admission.
See [typed query export](../../docs/user-guide/wasm.md#typed-query-export).
