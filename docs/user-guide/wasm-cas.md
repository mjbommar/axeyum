# Computer algebra in WebAssembly

`cas_json(request: string) -> string` exposes the native pure-Rust computer
algebra library. The playground's **Computer algebra (JSON)** mode runs this
API in a worker and displays the full response. **Cancel** terminates that
worker; CAS has no native wall-clock budget, so the solver timeout field is
disabled in this mode.

Start with discovery:

```js
const catalog = JSON.parse(cas_json('{"op":"capabilities"}'));
console.log(catalog.operations, catalog.unary_functions);
```

The operation list comes from the same definition as request deserialization.
The unary-function examples include every native head, including parameterized
Bessel, root and polygamma functions. Unknown fields and operation names return
`error` instead of being silently ignored.

## Expressions

Expressions are structured JSON trees; rendered CAS text is not an input format.

| `kind` | Fields |
|---|---|
| `rational` | `numerator`, `denominator`: exact decimal strings |
| `var` | `name`: any UTF-8 string |
| `named_constant` | `name`: `pi` or `imaginary_unit` |
| `add`, `mul` | `args`: expression array (empty denotes zero/one) |
| `neg` | `arg` |
| `div` | `numerator`, `denominator`: expressions |
| `pow` | `base`, `exponent`: nonnegative `u32` |
| `call` | `function`, `arg` |

A function is a string such as `"sin"`, `"ln"`, `"sqrt"`, or a parameterized
object such as `{"bessel_j":2}` or `{"nth_root":3}`. The capabilities response
provides valid examples. Root degrees start at two. Bessel heads support the
full `u32` order range through backward recurrences at the maximum. Polygamma
heads also retain that range for identity checks; derivative operations return
`unknown` when a successor or intermediate order cannot be represented.
Rational input and output components are arbitrary-precision decimal strings.
A zero denominator or malformed integer is an input error. Large scalar and
matrix rational outputs can be passed back into the same API without rounding.
Ordinary literals retain the native i128 fast path; wider values normalize
through the existing exact arithmetic implementation. Wide computation is
currently enabled for exact evaluation, closed rational normalization, matrix
transpose and rational-constant matrix product/solve/inverse/power. The capabilities
response lists `wide_rational_routes`. Other fragments retain their native
range and return `unknown` with `wide_rational_outside_native_route` for promoted
values. Large components reducing to small rationals remain usable throughout.

Native promotion uses a deduplicated, append-only pool shared by the runtime's
requests and intermediate arithmetic. `capabilities.rational_pool_capacity`
reports its total distinct-value capacity. Literal admission at capacity returns
`unknown` with reason `rational_literal_pool_capacity`, including through matrix
conversion. This is not a per-request byte/time bound or a promise to intercept
every native arithmetic failure. Worker cancellation/recreation releases the
instance. The playground includes a wide rational example.

Ordinary variables are renamed injectively on entry and restored on output.
Thus an ordinary variable named `I` remains a variable; the imaginary constant
requires an explicit `named_constant` node. Variable parameters and evaluation
binding keys use the original names. Canonical atoms appearing inside witnesses
are tagged `canonical_atom` and are output-only, preserving their distinction
from ordinary variables.

## Operations and fields

Every row uses `op` plus the listed fields. See discovery for the current list.

| Operations | Fields |
|---|---|
| `normalize`, `expand`, `cancel`, `simplify`, `trigsimp`, `simplify_radicals`, `expand_trig`, `evaluate_trig`, `expand_log`, `logcombine`, `conjugate`, `real_part`, `imaginary_part`, `modulus`, `argument` | `expr` |
| `differentiate`, `integrate`, `factor`, `apart`, `sum_polynomial`, `leading_coeff`, `content`, `primitive_part`, `discriminant`, `forward_difference`, `backward_difference`, `degree`, `solve`, `real_root_intervals` | `expr`, `var` |
| `poly_gcd`, `poly_lcm`, `poly_div`, `resultant` | `left`, `right`, `var` |
| `equal` | `left`, `right` |
| `prove_derivative` | `expr`, `var`, `claimed` |
| `coeff` | `expr`, `var`, `power`: nonnegative `u32` |
| `series`, `differentiate_n` | `expr`, `var`, `order`: nonnegative `u32` |
| `substitute` | `expr`, `var`, `replacement` |
| `eval` | `expr`, `bindings`: name → `{numerator, denominator}` |
| `capabilities` | no additional fields |

Results carry `schema: "axeyum.cas.v1"`. Ordinary results use `computed` and an
`expr` or operation-specific fields: division has `quotient`/`remainder`, solve
has `roots`, integration has `antiderivative`/`certificate`, and evaluation,
degree and root intervals have `value`. Exact evaluation uses the native
rational fragment; unsupported heads or missing bindings return `unknown`.
Other native declines, including unsupported fragments and exact-arithmetic
limits, also remain `unknown`. Invalid requests return `error` with detail.

## Calculus example

```js
const x = {kind: "var", name: "x"};
const square = {kind: "pow", base: x, exponent: 2};
const integral = JSON.parse(cas_json(JSON.stringify({
  op: "integrate", expr: square, var: "x"
})));
console.log(integral.antiderivative, integral.certificate);
```

The certificate reports `status: "certified"`, `assurance: "cas_rechecked"`,
and `equal: true` when native independent revalidation accepts the symbolic
derivative identity. Derivative receipts include `source`, `variable`, `claimed`
and `derivative_reference`, whose `normalization` is `direct`, `radicals` or
`half_angle` and whose `left`/`right` are the exact rechecked pair. This preserves
the full native Gaussian/Weierstrass routes and records their replay context. The bounded witness is a `canonical_expression`; the
unbounded witness is `integer_monomials`, with exact coefficient strings and
structured symbol/exponent pairs. These are CAS witnesses. Kernel theorem
admission and analytic domain/branch side conditions remain separate contracts.

Equality tests symbolic identity. `equal: false` means the expressions differ
as identities; they may coincide at particular arguments. Inspect the inner
certificate status and `equal` flag on integration results: a computed candidate
alone does not assert a certified antiderivative. Unknown never becomes a
certificate merely because a checker received no decided claim.

## Exact matrices

The `matrix` domain uses the same structured expression entries and variable
hygiene. Matrices are `{rows, cols, data}` with u32 dimensions and row-major
entries. Explicit dimensions preserve shapes such as zero-by-three.

```js
const entry = n => ({kind: "rational", numerator: String(n), denominator: "1"});
const a = {rows: 2, cols: 2, data: [1, 2, 3, 5].map(entry)};
const result = JSON.parse(cas_json(JSON.stringify({
  op: "matrix", request: {max_cells: 1000000, operation: {op: "inverse", input: a}}
})));
// result.matrix.data is [-5, 2, 3, -1], as structured exact entries.
```

Discover names with `{op: "matrix", request: {operation: {op: "capabilities"}}}`.

| Operations | Operation fields |
|---|---|
| `identity` | `size` |
| `zeros` | `rows`, `cols` |
| `transpose`, `determinant`, `bareiss_determinant`, `adjugate`, `trace`, `rref`, `rank`, `inverse`, `null_space`, `lu`, `properties`, `qr`, `cholesky` | `input` matrix |
| `add`, `sub`, `mul`, `hadamard`, `kronecker`, `solve` | `left`, `right` matrices |
| `pow` | `input`, u32 `exponent` |
| `cofactor` | `input`, u32 `row`, u32 `col` |

Matrix results use `matrix`; determinants/cofactors/trace use `expr`; rank uses
`rank`; null space uses `basis`. LU returns `lower`, `upper`, `permutation`,
with `P A = L U`; QR returns `orthogonal`, `upper`, with `A = Q R`. Properties
return Boolean `*_recognized` fields. False means not recognized by native CAS,
not a refutation. Results are `computed`, without a kernel or certificate claim.
Rational elimination declines on unsupported symbolic entries or arithmetic
limits. Singular inverse/unique-solve requests return `unknown`.

`max_cells` defaults to one million. It bounds grid cell counts **and each axis**,
including zero-cell matrices, plus conservative workspace/output shapes for
augmented elimination, null-space bases and QR. Oversized requests return
`unknown`; malformed data lengths return `error`. Dimensions must fit u32 on
all targets. The ceiling is adjustable and is neither a hard byte-memory nor
a time budget; symbolic determinants can be expensive even on small grids.
Use the worker's Cancel control. The playground includes an exact inverse example.

Numeric `pow` evaluates closed rational entries and uses repeated squaring with
native exact rational multiplication. Inputs and intermediate values can promote
beyond i128, and outputs can be reused as inputs. Every multiplication shares
the request's component-width, work-volume and node admission; each exponent
bit also charges a loop visit. A maximum-u32 exponent takes32 loop visits, so
unit, finite-order and empty matrices remain practical at that exponent.

Symbolic entries retain the admitted native linear-power route. A zero exponent
returns identity without evaluating entries, while still validating input syntax
and shape. Undefined closed expressions that remain symbolic keep their native
representation. A computed formal expression is not a numerical definedness
claim or a kernel theorem. The playground includes a large rotation-power example.

## Certified integer GCD

`{op: "integer_gcd", left: "...", right: "..."}` accepts arbitrary-size decimal
integer strings. It returns `status: "certified"` with assurance
`integer_bezout_rechecked`, normalized `left`/`right`, non-negative `gcd`, and
`cofactor_left`/`cofactor_right`, all as decimal strings. The receipt satisfies
`left * cofactor_left + right * cofactor_right = gcd`; the checker also verifies
common divisibility and sign. Both request inputs are bound to the certificate.
The zero/zero convention returns gcd zero. This is independently checked exact
arithmetic, without a kernel theorem claim. It represents magnitudes beyond
i128 and JavaScript Number, including gcd(-2^127, 0) = 2^127.

The playground includes an integer GCD certificate example. Malformed integer
text returns `error`; run calls in a worker for cancellation. No time or hard
memory ceiling is implied by arbitrary-precision arithmetic.


## Named Boolean algebra

The `boolean` domain wraps the native named-formula engine:

```json
{"op":"boolean","request":{"max_rows":4096,"max_expression_nodes":100000,"operation":{"op":"truth_table","expr":{"kind":"implies","left":{"kind":"var","name":"p"},"right":{"kind":"var","name":"q"}}}}}
```

AST nodes are `const` with `value`, `var` with `name`, `not` with `arg`,
`and`/`or`/`xor` with `args`, and `implies`/`iff` with `left` and `right`.
Names are literal UTF-8, including names such as `true`; constants are explicit.
Empty conjunction is true; empty disjunction and xor are false.

| Operation | Inputs | Result fields |
|---|---|---|
| `capabilities` | none | `operations`, defaults and native limits |
| `inspect` | `expr` | sorted `variables`, AST `nodes` |
| `evaluate` | `expr`, `assignment` (name → Boolean) | `value` |
| `truth_table` | `expr` | sorted `variables`, `rows` |
| `properties` | `expr` | `tautology`, `satisfiable`, `contradiction`, `rows_checked` |
| `equivalent` | `left`, `right` | `equivalent`, union `variables`, `rows_checked` |
| `to_dnf`, `to_cnf`, `simplify_qmc` | `expr` | output `expr`, `nodes`, `equivalent_rechecked`, `rows_checked` |

Successful calculations have `status: computed`. A truth-table row is
`[values, output]`; rows follow ascending binary order, first variable most
significant. Evaluation requires every referenced variable, including operands
whose value cannot change the result. Missing assignments return `error`;
extra assignments are allowed. Equivalent formulas are compared over their
complete variable union.

Enumeration requires at most20 variables and at most `max_rows` assignments
(default4096). These independent limits return `unknown` when exceeded. Even a
constant requires one row; zero denies enumeration. Inspection and evaluation
do not enumerate. Raising `max_rows` admits larger tables up to the native cap.

Full DNF/CNF output size is checked before constructing the AST. Every
transformation must fit `max_expression_nodes`, preserve variable names, and
pass exhaustive native equivalence replay. QMC uses a greedy essential-first
cover; the API makes no global minimum-size claim. These are computed Boolean
results, without a Lean kernel theorem claim.

The node budget admits output expressions; it is not a limit on JSON parsing,
QMC workspace or wall time. Prime-implicant generation can be expensive even
with modest tables. Use a worker and Cancel. The playground includes a Boolean
simplification example.


## Prime-field polynomials

Use `op: finite_field` for the native GF(p) coefficient-vector API:

```json
{"op":"finite_field","request":{"prime":"5","operation":{"op":"factor_berlekamp","input":["2","0","2"]}}}
```

Coefficients are i128 decimal strings, constant first; `["2","0","2"]`
means 2+2x². Outputs are reduced into [0,p), with high-degree zeros removed.
The zero polynomial is `[]`. Prime and coefficients must be strings; modular
exponents are u64 decimal strings. A composite modulus returns `error`.
Primality must be established within the native deterministic test's exact
range (exclusive bound in `capabilities`); larger moduli return `unknown`,
without interpreting a probable prime as a field.

| Operation | Inputs | Result fields |
|---|---|---|
| `capabilities` | none (prime optional here) | operations, defaults and exact prime bound |
| `normalize`, `neg` | `input` | `coefficients` |
| `add`, `sub`, `mul`, `gcd` | `left`, `right` | `coefficients` |
| `scale` | `input`, `scalar` string | `coefficients` |
| `div_rem` | `left`, `right` | `quotient`, `remainder` |
| `pow_mod` | `input`, `exponent` string, `modulus` | `coefficients` |
| `is_irreducible` | `input` | `irreducible` Boolean |
| `factor_berlekamp` | `input` | `unit` string, `factors`, `factorization_rechecked` |
| `roots` | `input` | `roots`, `all_field_elements`, optionally `factorization_rechecked` |

Results are `computed`, without a Lean kernel theorem claim. GCD is monic,
with gcd(0,0)=0. Division by a normalized zero polynomial and a zero modular
polynomial return `unknown`; a nonzero constant modulus gives zero remainder.
Factorization of zero and irreducibility of zero/constants are undefined and
return `unknown`.

Each factor is `{coefficients:[...], multiplicity:n}` and is monic. The original
leading coefficient is returned as `unit`, so the example returns unit2 and the
factors x+2 and x+3. Their product, including the unit and multiplicities, is
reconstructed and native irreducibility is rechecked before publication.

Roots are sorted distinct decimal strings, derived from that rechecked
factorization so the returned list is complete. The zero polynomial instead
returns `all_field_elements:true, roots:null`, representing the whole field
without allocating every element. A nonzero constant or a polynomial without
field roots returns `all_field_elements:false, roots:[]`. Declines remain
`unknown`; they never masquerade as empty root lists.

Optional request limits are `max_coefficients` (default4096 per vector, including
convolution intermediates), `max_matrix_cells` (default1000000 for each square
Berlekamp matrix) and `max_field_elements` (u64 string, default `"65536"`, for
higher-degree splitting). Admission limits return `unknown`. Higher-degree
Frobenius methods also require p to fit u64; linear arithmetic and roots work
above u64 within the exact primality range. Limits do not bound total heap or
wall time. Use a worker and Cancel for expensive computations. The playground
includes a finite-field factorization example.

## Binary polynomials and Rabin receipts

The `gf2` domain operates on GF(2)[x]. A polynomial is an array of nonnegative
u32 exponents: `[0,1,3]` means 1+x+x³, `[]` is zero, and repeated exponents
cancel modulo two. Returned arrays are ascending and unique. All nine operation
names are discoverable with `{"op":"gf2","request":{"operation":{"op":"capabilities"}}}`.

```json
{"op":"gf2","request":{"operation":{"op":"certify_irreducible","input":[0,1,3]}}}
```

Arithmetic operations are `normalize`/`square` with `input`, and
`add`/`mul`/`div_rem`/`gcd` with `left` and `right` arrays. Results contain
`exponents`; division contains `quotient` and `remainder`. Arithmetic responses
include the native approximate `word_ops` as a decimal string. Division by zero
returns `unknown` with reason `gf2_division_by_zero`; gcd(0,0) is zero.

`certify_irreducible` returns `irreducible`, and a complete `certificate` for
positive results after independent native replay. A negative result is a
computation without a reducibility certificate. Zero and constant inputs decline
with `gf2_not_positive_degree`. A positive receipt contains `polynomial`,
`frobenius` entries (`quotient`, `remainder`), and `bezout` entries
(`prime_divisor`, `polynomial_coefficient`, `frobenius_coefficient`).

To check a stored receipt, send `check_irreducible_certificate` with a separate
`input` polynomial and the `certificate`. The checker requires the certificate's
canonical subject to equal the requested input, then independently checks all
Rabin identities. Successful replay returns `status:"checked"`, `valid:true` and
`evidence_scope:"cas-internal"`. Invalid subjects or identities return `invalid`;
no kernel admission is implied. Unknown fields and malformed arrays are errors.

Optional request `limits` defaults to `max_input_degree:4096`,
`max_intermediate_degree:8192`, `max_frobenius_steps:4096`,
`max_word_ops:"50000000"`, `max_coefficient_ops:"500000000"`,
`max_exponents:100000`. Exponent admission is shared
across input, receipt fields and output; duplicate entries also consume this
budget. Degree, exponent, record, Frobenius and native word-work exhaustion
return explicit unknown reasons. The work limit applies per native context;
production and independent replay each receive one context. JSON decoding,
wall time and total heap use are not capped by these controls. Worker
cancellation terminates the runtime instance.

Positive replay uses both native checkers: packed Rabin identities and a separate
dense byte-coefficient implementation that shares no packed arithmetic, division,
gcd or producer verdict. `max_coefficient_ops` (decimal string, default
"500000000") bounds the dense checker's work separately; declines include
`phase:"dense_coefficients"`. The result names both `checkers`. Degree settings
above1073741822 decline with `gf2_addressable_degree_limit`, keeping two dense
polynomial degrees plus one representable as a wasm32 vector capacity. This
arithmetic bound does not promise that a requested allocation fits available RAM.

## Number-theory receipts

The `number_theory` domain produces and checks native exact-integer certificates.
All integers are i128 decimal strings; exponents and CRT indices are u32 JSON
integers. Its catalog is available with
`{"op":"number_theory","request":{"operation":{"op":"capabilities"}}}`.

```json
{"op":"number_theory","request":{"operation":{"op":"certify_crt","residues":[["1","4"],["3","6"]]}}}
```

This returns a `certificate` with `kind:"solution"`, `solution:"9"` and
`modulus:"12"`. The spacing is the least common multiple. Unsolvable questions
produce `kind:"inconsistent"` with `left` and `right` conflict indices. Empty
CRT has solution0, modulus1. Moduli must be positive; arbitrary signed residues,
including i128 minimum/maximum, are supported. A consistent system whose least
spacing overflows i128 can decline as unknown.

| Producer | Separate checker | Question | Certificate |
|---|---|---|---|
| `certify_prime` | `check_primality_certificate` | `input` | Pratt witness tree |
| `certify_composite` | `check_composite_certificate` | `input` | Nontrivial `divisor` |
| `certify_factorization` | `check_factorization_certificate` | `input` | `factors` and `primality` trees |
| `certify_crt` | `check_crt_certificate` | `residues` | Tagged solution/conflict |

Each checker takes the original question plus `certificate`. Producer success
returns `status:"certified"` after independent native replay; stored checking
returns `checked` or `invalid` and a `valid` Boolean. Results label their original
`subject` and `evidence_scope:"cas-internal; no kernel admission"`. Producer
failure returns `unknown`, including when a prime/composite receipt is simply
not applicable; it never asserts the opposite mathematical claim.

A Pratt receipt contains a decimal-string `witness`, a strictly ascending
`factors` array of `[prime, exponent]` pairs multiplying to n-1, and matching
`subcerts` recursively certifying the factor bases. For prime2, factors and
subcerts are empty. Factorization receipts contain strictly ascending `factors`
and matching `primality` Pratt trees. They certify |n| and retain signed input
and unit in the subject. Both ±1 have empty factorizations; zero declines.

Optional request `limits` defaults to `max_producer_abs:"1000000000"`,
`max_certificate_units:4096`, `max_certificate_depth:64`, `max_residues:256`.
Magnitude admission applies to integer producers, so callers can explicitly
raise it; stored checkers and CRT values use the full i128 format. Units count
certificate nodes plus factor and child slots. Depth settings above128 decline;
serde's JSON recursion limit also applies. Forged factors with base<2 or
exponent outside1..128 are invalid before native replay. Oversized receipts,
excessive depth/residue counts and producer magnitude admission return unknown.
Malformed decimal strings and unknown fields are errors.

These controls do not provide a hard JSON size, heap, work or deadline bound.
Native factorization/search can be expensive; receipt output admission can
still decline after production. Worker cancellation terminates the call.

## Canonical binary polynomial artifacts

The `gf2` domain adds `encode_half_degree_artifact` and
`check_half_degree_artifact`. They use native format
`axeyum-gf2-half-degree-irreducible`, version1. Its exact statement is
`monic irreducible f over GF(2), deg(f)=n, deg(f-x^n)<=floor(n/2)` for the
particular polynomial carried by the artifact. A general irreducibility receipt
can fail the additional half-degree shape check.

Encoding takes `input` (the exponent-array question), `certificate` (a complete
Rabin receipt), and nonempty `id`/`producer` labels. The certificate must match
the separately supplied input. Successful encoding verifies the shape and both
packed/dense arithmetic implementations, then returns `artifact` as a canonical
JSON string. Words are little-endian arrays of16-digit lowercase hexadecimal
strings; native field order, indentation and final newline are preserved.

To check a saved artifact, send its **original JSON bytes as a string**:

```json
{"op":"gf2","request":{"operation":{"op":"check_half_degree_artifact","input":"<original canonical JSON including final newline>","include_certificate":true}}}
```

`include_certificate` defaults to false. When true, the checked result also
contains a complete general exponent-array `certificate`, reusable with
`check_irreducible_certificate`. Its projection uses `max_exponents`; a
metadata-only check avoids projecting all witness polynomials.

Successful results contain `status:"checked"`, `valid:true`, actual statement,
polynomial, degree, tail bound, metadata, UTF-8 `byte_length` and `sha256` of the
exact artifact bytes. Labels are untrusted provenance. These CAS identity
checks do not create a kernel theorem. Minification, altered field order,
missing newline, malformed words, changed theorem identity or failed algebra
are rejected; no generic JSON reserialization substitutes for the input.

Additional request limits default to `max_artifact_bytes:33554432`,
`max_id_bytes:256`, `max_producer_bytes:256`. Native typed byte/work/degree
budget exhaustion returns unknown. Native JSON/format rejection returns invalid
under the chosen profile, including its label-length and packed-word bounds;
this does not assert mathematical reducibility. Existing packed and dense
arithmetic budgets also apply per context/pass. The native canonical reader
checks both representations during conversion and again during canonical
rendering. These controls do not impose a hard total heap/time bound, and
encoding can decline after constructing its serialized output.

## CAS resource admission

`cas_json` uses default admission. To configure it, call
`cas_json_with_limits(request_json, limits_json)` with the same request and a
separate JSON resource profile. The result retains `axeyum.cas.v1` and includes
`resource_limits` when a valid explicit profile was supplied. Capabilities report
`bounded_entrypoint`, defaults and the scope of growth admission.

```js
const result = JSON.parse(wasm.cas_json_with_limits(
  JSON.stringify({op: "eval", expr: {
    kind: "pow", base: {kind: "rational", numerator: "2", denominator: "1"},
    exponent: 256
  }, bindings: {}}),
  JSON.stringify({max_estimated_bits: 512})
));
```

The same request declines under a128-bit estimate budget. These are conservative
estimates, so a raised budget can admit the same mathematical question. Defaults:

| Limit | Default | Scope |
|---|---|---|
| `max_input_bytes` | 67108864 | UTF-8 request bytes before serde decoding |
| `max_literal_digits` | 315000 | Significant rational-component/GCD integer characters before parsing |
| `max_estimated_bits` | 1048576 | Estimated numerator/denominator component widths |
| `max_evaluation_nodes` | 100000 | Evaluation/polynomial AST nodes, numeric matrix visits, and selected structural work |
| `max_estimated_work_bits` | `"67108864"` | Cumulative estimated intermediate volume, u64 decimal string |
| `max_matrix_entry_clone_bytes` | `"67108864"` | Nominal source-entry cloning volume for Laplace matrix operations, u64 decimal string |
| `max_polynomial_terms` | 65536 | Terms per completed intermediate in symbolic polynomial normalize |
| `max_polynomial_depth` | 128 | Polynomial AST depth, root0 |
| `max_polynomial_term_work` | `"1048576"` | Polynomial constructors/key visits and multiplication pairs |
| `max_polynomial_clone_bytes` | `"67108864"` | Nominal polynomial monomial/name construction and cloning |

Limits JSON itself has an8192-byte admission bound. Unknown controls, malformed
profiles and invalid integers are errors; exceeded admission returns unknown
with a specific reason. Leading signs and zeroes do not consume significant
literal admission. The byte check happens after the WASM ABI has marshalled its
string, so it cannot prevent that initial allocation.

Growth/node/volume checks cover scalar evaluation, closed rational normalization
and closed numeric matrix-input evaluation plus constant matrix-product
intermediates. Numeric matrix inputs and products share one context. Each output
cell, multiplication and accumulation consumes a node visit; estimated products
and partial sums consume the same component and volume admission. Empty inner
products still admit every zero output cell. Symbolic products retain their
existing route outside this estimate. Small checked arithmetic can establish
exact widths; larger estimates
use safe component-size bounds and repeated-squaring volume allowances. Powers
of0/±1 stay supported at the u32 exponent limit. Division by zero preserves the
native denominator-first decline without evaluating an irrelevant huge numerator.
Returned numerical values still come from the native evaluator.

The same node budget also admits the native Laplace recursion for `determinant`,
`cofactor` and `adjugate`: `T(0)=T(1)=1`, `T(n)=1+n*T(n-1)`. A determinant charges
`T(n)` visits, a valid cofactor charges `T(n-1)`, and an adjugate charges
`n*n*T(n-1)` (zero for an empty adjugate). This admits recursion structure, not
symbolic canonicalization or the sizes of entry expressions. With default
admission, a9x9 Laplace determinant declines; `bareiss_determinant` remains the
separate native cubic route for rational-constant matrices. Its arithmetic and
operation counts are outside this structural admission.

Laplace operations also admit source-entry cloning volume before native grid
and minor construction. The estimate uses64 bytes per expression node plus the
UTF-8 bytes of native variable names, including their injective renaming. It
counts the native row-dependent cloning multiplicities for determinant, cofactor
and adjugate rather than a worst-row bound for every entry. The node weight is
portable across host/WASM builds and is reported by capabilities as
`matrix_entry_clone_node_bytes`. Checked estimate overflow declines. Empty
operations and invalid indices do not charge source clones they will not make.
Exhaustion returns `unknown` with `cas_matrix_entry_clone_budget`; raising
`max_matrix_entry_clone_bytes` can admit the same question.

This is cumulative nominal source-entry clone volume, not measured allocations
or peak heap use. New operator nodes, canonical polynomial expansion, rendering,
allocator overhead and unrelated native clones are outside this estimate.

Numeric `pow` uses repeated squaring: admit the closed input entries, one loop
visit per exponent bit, and every actual native product using the shared numeric
matrix admission. Empty matrices still charge each loop visit. The symbolic
fallback retains native linear multiplication and charges
`exponent * (1 + n*n*(1+2*n))` visits before its loop. Exponent0 returns identity
without evaluating entries and needs no multiplication visits. Non-square matrices and invalid
cofactor indices keep their native unknown result without charging work they
will not execute. Raising `max_evaluation_nodes` can admit the same question.
These counts do not measure arbitrary symbolic expression expansion.

Symbolic polynomial `normalize` uses native `normalize_with_limits`. It admits
input nodes/depth and each constructor or arithmetic operation using the actual
prepared polynomial maps. Addition charges key visits; multiplication charges
term pairs. Nominal payload is64 per monomial plus64 and UTF-8 name bytes per
variable-power key. Arithmetic work/payload is admitted before native calls.
Completed term counts are checked after each result; they are not instantaneous
allocation limits. This supports cancellation under a one-term limit and
`(x+y)^100` under101 terms instead of estimating2^100 outputs. Full-u32 variable
powers remain supported. Original coefficient/exponent and fragment declines
remain unknown; exhausted policies use `cas_normalization_*_budget` reasons.

These polynomial controls apply to the symbolic `normalize` operation. Closed
rational normalization retains its separately admitted wide evaluator. Other
CAS operations invoking native normalization internally retain their existing
policies; this does not meter every simplification/equality/calculus/matrix call.
Native coefficient precision is unchanged. Output rendering, allocator overhead
and persistent promoted values are outside this nominal clone-volume estimate.

These limits do not impose a total heap, CPU or wall-clock cap. Literal
normalization/interning precedes growth estimation. Matrix elimination
intermediates, symbolic expansion, output materialization and persistent pool
growth across calls remain outside these estimates. The native promoted-value
pool is append-only for the runtime instance; terminating a worker discards it.
The playground's CAS admission mode sends profile text directly to this entry
point and allows a declined example to be retried with a raised budget.


## Exact permutations

```json
{"op":"permutation","request":{"operation":{"op":"power","input":[1,2,0,4,3],"exponent":"18446744073709551615"}}}
```

This returns `status: "computed"`, `images: [0,1,2,4,3]`, and
`effective_limits`. One-line `images[i]` is the image of zero-based point `i`;
each supplied array must be a bijection of `0..input.length`.
Request `operation: {op: "capabilities"}` for the catalog and defaults.

| Operation | Fields besides `op` | Result field |
|---|---|---|
| `identity` | `degree`: u32 | `images` |
| `from_cycles` | `degree`, `cycles`: array of point arrays | `images` |
| `compose` | `left`, `right`: image arrays | `images` (left after right) |
| `inverse` | `input`: image array | `images` |
| `cycles` | `input` | `cycles`, omitting fixed points |
| `order` | `input` | `order`: decimal string, exact through u128 |
| `sign` | `input` | `sign`: +1 or -1 |
| `apply` | `input`, `points`: u32 array | `values` in request order |
| `power` | `input`, `exponent`: u64 decimal string | `images` |

Cycle construction requires disjoint cycles; omitted points stay fixed and
empty cycles are allowed. Degree zero is supported, with order 1 and sign +1.
Invalid bijections/cycles/points and unequal composition degrees are `invalid`.
Native order overflow is `unknown` with reason `permutation_order_overflow`.
Results are native computations; they carry no proof or kernel-admission claim.

Optional `request.limits` accepts `max_degree` (u32, default 65536) and
`max_point_work` (u64 decimal string, default `"1048576"`). Degree is admitted
before native allocation. Nominal point work adds one degree for every native
primitive, input validation and image projection; cycle input also charges
its outer cycle count and supplied points, and apply charges its point count.
Every binary-squaring composition consumes work before execution. For example,
identity degree 3 requires 6 units (construction and projection). Zero-degree
identity admits zero work. Exceeding admission returns `unknown` with reason
`permutation_degree_budget` or `permutation_point_work_budget`; raising the
reported effective limits permits replay. Independently, impossible target
vector sizes return `permutation_address_space_limit`; this checks the native,
nested-cycle and JSON projection slot sizes against the target allocation
address bound before construction. Raising limits cannot bypass that bound.
Unknown fields and incorrect JSON
types are errors. Invalid `max_point_work` text is a configuration error.

This work metric is a scoped estimate, not a hard heap/time limit. The enclosing
CAS controls request-byte admission; use a worker for responsiveness and
termination. The playground's **permutation power** example runs there.


## Exact statistics

```json
{"op":"statistics","request":{"operation":{"op":"mean","input":[{"numerator":"1","denominator":"2"},{"numerator":"3","denominator":"2"}]}}}
```

This returns `status: "computed"`, `value: {numerator: "1", denominator: "1"}`
and `effective_limits`. Components are decimal integer strings, normalized by
the shared rational decoder; denominators must be nonzero. Query
`operation: {op: "capabilities"}` for the catalog and defaults.

| Operation | Data fields | Result |
|---|---|---|
| `mean` | `input`: Fraction array | `value`: Fraction |
| `median` | `input` | `value`: Fraction |
| `mode` | `input` | `values`: sorted array of all tied modes |
| `variance` | `input` | `value`: population variance, divisor n |
| `sample_variance` | `input` | `value`: Bessel-corrected variance, divisor n-1 |
| `covariance` | `xs`, `ys`: equal-length Fraction arrays | `value`: population covariance |

Empty mode is defined as `[]`; when all values are distinct, every value is a
mode. Other empty statistics and sample variance with fewer than two values
return `unknown` with reason `statistics_undefined`. Unequal covariance lengths
are `invalid`; malformed exact data is `error`.

These operations invoke native bounded arbitrary-precision rational algorithms.
Wide arithmetic is available for all six operations, including singleton means,
even medians and centered moments with very large offsets. Values are owned
per request; this route does not promote them into the shared rational pool.
Legacy native checked-i128 APIs keep their original overflow contract. These
results are computations without a proof certificate or kernel-admission claim.

`work_bits_used` is a decimal string: the raw preflight estimate plus native
work admitted before arithmetic, comparisons, copies and index allocations/
writes. Sorting uses deterministic fallible merge sorting of indices, so a
comparison can decline before its cross-products are allocated. Native input
and output component widths are checked separately from conservative unreduced
intermediate bounds. A small reduced answer may still require a raised
intermediate limit. This is nominal bit volume, not gcd steps or a CPU/heap cap.

Optional `request.limits` has these strict fields:

| Field | Default | Scope |
|---|---:|---|
| `max_values` | 100000 | Total values, including both covariance datasets |
| `max_component_bits` | 1048576 | Conservative raw decimal estimate and actual native input/output component widths |
| `max_intermediate_bits` | 4194304 | Conservative unreduced arithmetic/comparison component widths |
| `max_estimated_work_bits` | `"67108864"` | u64 string; raw preflight plus charged native nominal bit volume |

Resource reasons are `statistics_value_budget`,
`statistics_component_bit_budget`, `statistics_intermediate_bit_budget`,
`statistics_work_budget` and `statistics_address_space_limit`. They are
separate from undefined statistics and invalid dataset shapes. Unknown fields and incorrect
JSON types are errors; invalid work-limit text is a configuration error.
The returned effective limits can be reused or raised to replay a request.

For significant decimal length d, component width is estimated by
max(1,ceil(d*3322/1000)). Given total values N, largest estimated width B and
raw component bytes T, work is N*F*(4*B+4)+4*T. F is 8 for mean, 16 for
variance/sample variance/covariance, and 6+2*ceil(log2(max(N,1))) for median/mode.
Signs and leading zeros are ignored for width but included in raw byte work.
For example, mean of integer Fractions 1 and 2 requires 336 nominal units.
These are conservative volume estimates, not gcd/comparison, CPU or heap caps.

The enclosing CAS request-byte/literal-digit controls still apply. Scalar
evaluation growth/node/work controls have their own scope; statistics controls
live inside the domain request. Use a worker for responsiveness and termination.
The playground's **exact statistics** example computes sample variance.

## Formal power series

```json
{"op":"fps","request":{"operation":{"op":"inverse","input":{"order":8,"coefficients":[{"numerator":"1","denominator":"1"},{"numerator":"-1","denominator":"1"}]}}}}
```

A series wire value is `{order: N, coefficients: Fraction[]}`, low degree first.
Order N means coefficients 0..=N are known. The example returns the nine known
coefficients of 1/(1-x), plus an independently rechecked native identity receipt.
Fractions use arbitrary-precision decimal components directly; this domain
avoids the persistent IR rational pool. Returned `series` values can be reused.

Query `operation: {op: "capabilities"}` for the operation catalog and defaults.

| Operation | Fields besides `op` | Result |
|---|---|---|
| `from_coefficients` | `input`: series | Pads/truncates coefficients to the declared order |
| `zero`, `one`, `identity` | `order`: u32 | Zero, one, or x at the requested order |
| `constant` | `order`, `value`: Fraction | Constant series |
| `coefficient` | `input`, `index`: u32 | `value`: Fraction; past known order is unknown |
| `truncate` | `input`, `order` | Re-truncate to min(input order, requested order) |
| `add`, `sub`, `mul` | `left`, `right`: series | Coefficient sum/difference/Cauchy product at minimum order |
| `neg` | `input` | Negation |
| `scale` | `input`, `factor`: Fraction | Scalar multiple |
| `shift_left` | `input`, `amount`: u32 | Multiply by x^amount, retaining the input order |
| `shift_right` | `input`, `amount` | Divide by x^amount when low coefficients vanish; lower the order |
| `derivative` | `input` | Derivative with one fewer known order |
| `integral` | `input` | Integral with zero constant and one more known order |
| `compose` | `outer`, `inner`: series | Outer(inner(x)); inner constant must be zero |
| `inverse` | `input` | Checked multiplicative inverse; constant must be nonzero |
| `reversion` | `input` | Checked compositional inverse; constant zero and known linear term nonzero |
| `rational_expansion` | `numerator`, `denominator`: Fraction arrays; `order` | Checked rational-function expansion |
| `from_recurrence` | `coefficients`, `initial_terms`: Fraction arrays; `order` | Checked recurrence unrolling |
| `check` | `certificate` | Independently check a stored native identity/recurrence |

Ordinary operations return `computed` and `series`. Coefficient lookup beyond
known precision returns `unknown/fps_coefficient_unknown`. Order-zero derivative
returns `unknown/fps_derivative_precision`: no derivative coefficient is known.
A left shift beyond truncation is zero, including full-u32 amounts; a right
shift beyond truncation declines. Native side-condition declines use
`unknown/fps_native_decline`. A rational expansion requires nonempty denominator
with nonzero constant; neither input polynomial may extend past the order.

Inverse, reversion, rational expansion and recurrence return `certified` with
assurance `fps_identity_rechecked`, `series` and a complete `certificate`.
The identity is finite: modulo x^(order+1), or every carried recurrence equation.
It is not an analytic convergence statement or Lean kernel admission. Recurrence
coefficients are c1,...,ck in a_n=sum(c_i*a_(n-i)); `order` selects the last
produced term. Supplied initial terms retained by that order must be consistent
when enough terms are present to check an equation. Producer recurrence receipts
report the actual `equations_checked`.

Store the entire certificate and send `{op: "check", certificate}` later.
Certificate kinds and carried fields are:

| Kind | Fields besides `kind` |
|---|---|
| `inverse` | `series`, `inverse`, `order` |
| `reversion` | `series`, `reversion`, `order` |
| `rational_expansion` | `numerator`, `denominator`, `expansion`, `order` |
| `recurrence` | `coefficients`, `terms`, `order` (recurrence degree), `terms_fitted` |

Certificate series must carry exactly order+1 coefficients. Missing/trailing
entries are rejected instead of silently padded/truncated. Claimed orders,
term counts and every supplied coefficient reach native verification unchanged.
False, mismatched or vacuous evidence is `rejected`; admission exhaustion is
`unknown`; malformed data is `error`. A verified stored receipt names its kind
and order. Producer receipts also bind source inputs, output and precision.

Optional `request.limits` accepts:

| Field | Default |
|---|---:|
| `max_order` | 128 |
| `max_coefficients` (total decoded input coefficients) | 65536 |
| `max_component_bits` (raw decimal width estimate) | 1048576 |
| `max_estimated_work_bits` (u64 decimal string) | `"8589934592"` |

Target order/vector capacity is checked independently of raised limits. Resource
reasons are `fps_order_budget`, `fps_address_space_limit`,
`fps_coefficient_budget`, `fps_component_bit_budget` and `fps_work_budget`.
Input text, dense construction, native arithmetic and independent replay consume
conservative nominal coefficient/bit work before the corresponding call.
Magnitude estimates use maximum numerator bits plus non-unit denominator bit
sums, with operation-specific precision/degree growth estimates. These are not
hard CPU/heap limits or counts of gcd/comparison steps. Responses include
`effective_limits` and string `work_bits_used`; work refusals may include the
next required cumulative `required_work_bits`, not a promise of the whole
request's final cost. Limits can be raised for larger computations.

The enclosing CAS byte/literal-digit controls still apply. Use a worker for
responsiveness and termination; the playground's **formal series proof** example
computes a rational expansion with a reusable receipt. Recurrence guessing and
P-recursive fits use the [sequence domain](#sequence-recurrences). Analytic and
convergence operations remain separate native families.

## Sequence recurrences

```json
{"op":"sequences","request":{"operation":{"op":"guess_p_recursive","terms":[{"numerator":"1","denominator":"1"},{"numerator":"1","denominator":"1"},{"numerator":"2","denominator":"1"},{"numerator":"6","denominator":"1"},{"numerator":"24","denominator":"1"},{"numerator":"120","denominator":"1"}],"max_order":1,"max_degree":1}}}
```

The five operations are `capabilities`, `guess_linear_recurrence {terms}`,
`rational_generating_function {recurrence}`,
`guess_p_recursive {terms,max_order,max_degree}` and `check {certificate}`.
Fractions use the same arbitrary-precision decimal strings as FPS. No expression
or persistent IR promotion pool is involved.

Successful producers return `certified/sequence_prefix_rechecked`, a complete
`certificate`, `terms_checked`, and `claim_scope: "supplied terms only"`.
Recurrences also report `equations_checked`. This is a checked finite fit,
not an induction proof or a theorem about unobserved terms. Linear discovery
uses the native Berlekamp–Massey implementation. Its `recurrence` certificate
also replays through `fps.check`. Generating functions consume a verified
recurrence certificate and use exactly its stored terms as the initial data.

P-recursive certificates carry `kind: "p_recursive"`, `coefficients` (one
low-degree-first polynomial for each forward shift), `terms`, `order`, `degree`
and `terms_fitted`. The checked equations are
`sum_i p_i(n) * terms[n+i] = 0`, where `p_i` is the polynomial
in coefficient slot `i`. All claimed metadata is preserved
on replay, including nonvacuity conditions. Search normalizes `max_order` to at
least one and reports `effective_search`. Native declines retain the reasons
`sequence_no_terms`, `sequence_underdetermined` (with unknown/equation counts),
and `sequence_no_recurrence_found`. Linear discovery can return
`sequence_linear_guess_declined`.

Generating-function certificates carry `kind: "generating_function"`,
`numerator`, `denominator`, `terms` and the complete nested FPS `expansion`
identity. Native checking binds the outer polynomials and finite terms to that
identity. Producer publication additionally binds the denominator to the
requested recurrence. `check` accepts these two additional certificate kinds
and all core FPS kinds; it returns `verified` or `rejected` after native replay.
Malformed data returns `error`; invalid supplied recurrence data returns
`invalid`. Resource declines remain `unknown`.

`request.limits` reuses the [FPS profile](#formal-power-series), including its
order, total decoded coefficient count, raw component width and cumulative
nominal work limits. Polynomial search charges skipped shape visits and the
actual dimensions and coefficient growth of every viable matrix shape before
entering native search. Target pointer arithmetic is checked independently of
raised work limits. These are conservative admission scores, not hard heap or
time limits. The playground's **sequence recurrence** example fits factorials.

## Analytic series evidence

```json
{"op":"analytic_series","request":{"operation":{"op":"radius_of_convergence","numerator":[{"numerator":"1","denominator":"1"}],"denominator":[{"numerator":"1","denominator":"1"},{"numerator":"0","denominator":"1"},{"numerator":"1","denominator":"1"}]}}}
```

All polynomial coefficient arrays are low degree first, using arbitrary-precision
Fraction strings. The operations are:

| Operation | Inputs | Successful result |
|---|---|---|
| `capabilities` | none | operations, default profile and native tolerances |
| `radius_of_convergence` | `numerator`, `denominator` | `certified/analytic_radius_rechecked` |
| `coefficient_asymptotics` | both polynomials, `base` | `sampled/asymptotic_verified_at_finite_n` |
| `dominant_pole_amplitude` | both polynomials, `base` | `certified/dominant_pole_amplitude_rechecked` |
| `check` | `certificate` | `verified` with the certificate's own assurance/scope |

These receipts use native mathematical replay, not kernel admission or Lean
proofs. Radius conclusions retain four distinct kinds: `infinite`, `exact`
(with rational `value`), `algebraic` (a polynomial and coarse/refined brackets),
and `lower_bound` (with `value`). A lower bound is never relabeled as exact.
Split identities, coprimality witnesses, positive factor support, modulus routes
and root analysis are retained and checked.

Coefficient-asymptotic evidence carries the three indices `base`, `2*base`,
`4*base`, exact coefficients, normalized ratios and relative errors. Nested
radius and exponent claims are also rechecked. Shrinking errors at those finite
indices do not prove a limit. Stored replay retains the finite-sample assurance;
its `verified` status describes those carried quantities. Native tolerances
are advertised in `capabilities`. A larger base may be needed to reach them.
A periodic function can also fit selected finite indices while lacking a
single dominant-pole amplitude. Those outcomes remain separate.

Dominant-pole amplitudes retain the exact rational/algebraic pole, its
multiplicity, amplitude coordinates, cofactor, certified tail gap and a finite
consecutive coefficient window. Competing dominant moduli are declined rather
than averaged. The exact amplitude and tail argument have their own checks;
the finite window is a cross-check, not the sole justification.

Every producer returns a complete `certificate` in the form
`{"kind":"radius","data":{...}}`, with corresponding kinds
`coefficient_asymptotics` and `dominant_pole_amplitude`. `check` also accepts
`factor_modulus_bound` data taken from a radius receipt. All native fields
survive round trips, including per-factor route, multiplicity, lower bound and
modulus polynomial, Bezout data, every bracket, sample count and tolerance.
Standalone factor error context uses index zero. Producer publication additionally
binds the actual function and requested sample population.

Malformed JSON/Fractions return `error`. Semantic certificate refusal returns
`rejected`; computational primitive declines remain `unknown`, with native
detail. Producer declines use `analytic_native_decline` and preserve a native
kind plus fields such as measured tolerance error or competing-factor count.
Nested amplitude radius declines retain their `radius` stage and cause. A
producer/checker disagreement returns `error`. Empty/zero denominators and
denominators vanishing at the origin retain native declines.

The strict `request.limits` profile has these defaults:

| Field | Default | Scope |
|---|---:|---|
| `max_polynomial_degree` | 32 | raw polynomial vectors and expanded factor products |
| `max_analysis_degree` | 512 | carried and route-derived modulus/root-analysis shapes |
| `max_factors` | 32 | actual carried factors; conservative producer shape bound |
| `max_total_multiplicity` | 32 | actual carried powers and sample exponents |
| `max_sample_index` | 2048 | actual and derived native sample indices |
| `max_samples` | 128 | finite sample populations and carried quantity arrays |
| `max_coefficients` | 65,536 | cap applied separately to decoded inputs and complete native receipt footprint |
| `max_component_bits` | 1,048,576 | conservative decimal input width and actual native component width |
| `max_estimated_work_bits` | `"1125899906842624"` | cumulative nominal multiphase bit-work; u64 decimal string |

Admission uses actual carried data, not just declared metadata. Expanded
polynomial degrees and sample-index products are checked against target vector
addressing independently of caller-raised limits. Work admission includes
polynomial/root-analysis shapes, coefficient growth and finite series work.
Producer shape bounds are conservative; stored replay can admit a smaller
actual shape. An unknown resource result does not refute the mathematical claim.

Raw parsing/work reasons reuse the FPS budget reasons. Domain-specific reasons
include `analytic_degree_budget`, `analytic_analysis_degree_budget`,
`analytic_factor_budget`, `analytic_factorization_shape_budget`,
`analytic_multiplicity_budget`, `analytic_expanded_degree_budget`,
`analytic_sample_index_budget`, `analytic_sample_count_budget`,
`analytic_coefficient_budget` and `analytic_component_bit_budget`.
Parsed requests carry `effective_limits`; active-budget responses report
`work_bits_used` as a decimal string. Enclosing CAS byte/literal limits still
apply, and can independently limit replay of a large generated receipt.

The work score is an admission model, not heap bytes or a hard deadline. Use a
worker for responsiveness and termination. Native factorization and other
primitives retain width/cost limits even with a raised profile. The bridge
avoids expression/IR promotion and retains the native arbitrary-precision root
fallback and scalar-content normalization. The playground demonstrates a
complex-root convergence radius and finite coefficient evidence separately.


## Permutation groups

The `permutation_group` domain exposes admitted native Schreier–Sims operations:
`capabilities`, `order`, `membership`, `orbit`, `stabilizer`, `abelianness`,
`cayley_table`, `cosets`, `center`, `conjugacy_classes`, `derived_subgroup`,
`normality`, `quotient_order`, `normal_closure`, `sylow_subgroup`, `sylow_count`,
`invariants`, `distinguish`, and `check`.
For example, the order of the symmetric group on three points:

```json
{"op":"permutation_group","request":{"operation":{"op":"order","degree":3,"generators":[[1,0,2],[1,2,0]]}}}
```

Points and permutation images are zero-based u32 JSON numbers. Each generator
must be a bijection of the declared degree. Generator order and duplicates are
preserved in receipts. Membership additionally takes `subject`; orbit and
stabilizer take `point`. Ask `capabilities` for the exact limit profile.
An orbit query computes closure directly from the supplied action: it does not
construct an order chain or require the group order to fit u128.

Successful production returns `certified` with a schema-versioned `certificate`.
Submit that object through `{"op":"check","certificate":...}` as the inner
operation to independently replay it. Production decodes and rechecks its own
wire receipt before publication, using the same checker as imported receipts.
Order checking includes original-generator inclusion, terminal stabilizer
triviality and Schreier closure. Membership preserves member, nonmember and
degree-mismatch conclusions. Stabilizer replay checks ambient membership and the
orbit–stabilizer relation. These are native receipt checks, not kernel admissions.
The playground supplies examples and a **Check group receipt** button.

Orders are u128 decimal strings; signed generator-word codes are i64 decimal
strings. A terminal nonmembership residual point is `null`; an actual point zero
is `0`. `source_sha256` hashes the compact typed source statement (claim kind,
degree, ordered original generators, subject and point, with unused fields null).
`certificate_sha256` hashes compact typed certificate serialization, not arbitrary
JSON formatting or a display's reordered keys.

Optional `request.limits` admits cumulative native work, permutation-image
volume, word-code volume, collection nodes, and wire payload items/bytes.
Construction, conversion and replay share their respective budgets; checking
does not reset them. Degree and target-addressability checks apply separately.
The outer CAS input-byte limit applies before JSON decoding. These logical
volume limits are not heap or wall-clock quotas. Exhaustion or unrepresentable
order returns `unknown` without a certificate; it establishes no group claim.


`abelianness` takes `degree` and `generators` and checks their commutativity
directly, without enumeration or a group-order chain. The result's `abelian`
Boolean distinguishes the conclusions. A nonabelian receipt records two source
generator indices whose products differ. An abelian receipt rechecks all pairs.
The explicit degree and ordered generators are part of the source digest, and
publication decodes and checks the wire receipt before returning it. Native work
admission is shared across production and replay; codec conversion has its own
payload admission. No temporary native product permutations are allocated.

```json
{"op":"permutation_group","request":{"operation":{"op":"abelianness","degree":3,"generators":[[1,0,2],[0,2,1]]}}}
```

`cayley_table` takes `degree` and `generators` and returns a canonical element
list and its exact multiplication table. `cosets` additionally takes
`subgroup_generators` of the same degree and returns representatives of a
verified disjoint cover. Both source order receipts are checked. A subgroup
that is not contained in the ambient group is an invalid request.

```json
{"op":"permutation_group","request":{"operation":{"op":"cosets","degree":3,"generators":[[1,2,0],[1,0,2]],"subgroup_generators":[[1,0,2]]},"limits":{"max_elements":100}}}
```

Cayley tables, cosets, centers and conjugacy classes enumerate elements. Their `max_elements` limit defaults to
10,000 and applies to production and imported replay; it does not restrict order,
membership, orbit, stabilizer or abelianness queries. Work and storage-volume
budgets can refuse a request below that ceiling. Table cells and row headers,
enumeration keys, native receipt copies and wire payloads are admitted before
growth. There is no partial certificate on exhaustion. The native legacy table
producer retains its separate fixed ceiling; the admitted route uses the caller's
ceiling, including for groups larger than 120 elements.

Coset source hashes additionally bind the ordered `subgroup_generators`, including
duplicates. That field is omitted for earlier claim kinds, preserving their typed
source serialization. Table replay checks the certified source order, distinct
correct-degree elements, source inclusion and every multiplication entry. These
facts identify the entire generated permutation group, whose group laws are
inherited from permutation composition. No kernel admission is claimed.


`center` takes `degree` and `generators` and returns the exact group center's
order, with complete ambient and center order receipts. It independently
enumerates the ambient group, selects elements commuting with every source
generator, and compares that exact set with the claimed center subgroup on
replay. Both receipts must use the same action degree. Pointwise commutation
checks allocate no temporary product permutations. Construction, receipt copies,
enumeration and post-wire replay share native admission; codec payload admission
covers both order receipts. `max_elements` applies to this route too. Exhaustion
returns `unknown` with no receipt or claim. These are native checks, not kernel
admissions.

```json
{"op":"permutation_group","request":{"operation":{"op":"center","degree":4,"generators":[[1,2,3,0],[0,3,2,1]]},"limits":{"max_elements":100}}}
```


`conjugacy_classes` takes `degree` and `generators`. It returns the group order,
class count and complete class partition in a portable receipt. Each class is
one exact orbit under generator conjugation. Replay independently verifies the
source order and recomputes the orbits, then checks exact disjoint coverage;
class or member presentation order does not affect the mathematical claim.
The source hash still binds the ordered original generators, including duplicates.

```json
{"op":"permutation_group","request":{"operation":{"op":"conjugacy_classes","degree":3,"generators":[[1,2,0],[1,0,2]]},"limits":{"max_elements":100}}}
```

The explicit `max_elements` ceiling applies to the ambient enumeration and the
total members in a receipt. Construction, conjugation, retained classes, exact
wire conversion and replay share their respective cumulative budgets. A limit
refusal returns `unknown` without a certified claim or certificate. These are
logical work and representation limits, rather than a wall-clock or heap quota.


`derived_subgroup` takes `degree` and ordered `generators`. It returns exact
ambient and derived orders with both complete order receipts. Production
enumerates the ambient group, computes all ordered-pair commutators while
retaining distinct images, and constructs their generated subgroup. Replay
independently checks both orders, the common action and exact derived closure.
`max_elements` and the cumulative native allowance must admit enumeration; all
products, temporary keys, subgroup construction and receipt copies spend that
allowance. Wire conversion and publication/import replay also remain admitted.
A resource refusal returns unknown with no partial claim. These logical
counters are not hard heap or time quotas, and no speedup is claimed.

```json
{"op":"permutation_group","request":{"operation":{"op":"derived_subgroup","degree":3,"generators":[[1,2,0],[1,0,2]]},"limits":{"max_elements":100}}}
```


`normality` and `quotient_order` take `degree`, ordered ambient `generators`
and ordered `subgroup_generators`. Both groups must act on the same points and
the subgroup must be contained in the ambient group. `normality` returns a
certified boolean `normal`: a false result includes a checked conjugating
element and subgroup element whose conjugate leaves the subgroup. A true
result checks all conjugations in the admitted finite enumeration. Both
complete group-order receipts and the exact ordered source lists are carried.

`quotient_order` requires a normal subgroup and returns the exact decimal-string
order quotient. It supplies no quotient multiplication table or action. A
non-normal subgroup returns `invalid` for this request; use `normality` to obtain
a checked non-normality witness. Resource refusal remains `unknown` with no
claim or partial receipt. Production, containment, conjugation, retained keys,
receipt/witness copies and independent replay share cumulative native admission;
wire conversion and publication/import replay have their own cumulative
allowance. `max_elements` applies to each complete enumeration. These logical
counters are not hard time or heap quotas.

```json
{"op":"permutation_group","request":{"operation":{"op":"quotient_order","degree":3,"generators":[[1,2,0],[1,0,2]],"subgroup_generators":[[1,2,0]]},"limits":{"max_elements":100}}}
```


`normal_closure` takes `degree`, ordered ambient `generators` and ordered
`subgroup_generators`, with common action and subgroup containment required.
It returns the exact order of the smallest normal subgroup of the ambient
group containing the supplied subgroup, carrying complete ambient, subgroup
and closure order receipts. Production admits every conjugation and retains
distinct conjugate-generator images before constructing the closure. Replay
checks all three orders, containment and the exact regenerated closure.

The element ceiling and cumulative native work/storage allowance cover
construction and independent replay; wire conversion and publication/imports
also spend cumulative admission. Resource refusal returns `unknown` without a
partial claim or receipt. These counters are not hard heap/time quotas, and
no performance gain has been measured for deduplication.

```json
{"op":"permutation_group","request":{"operation":{"op":"normal_closure","degree":3,"generators":[[1,2,0],[1,0,2]],"subgroup_generators":[[1,0,2]]},"limits":{"max_elements":100}}}
```

`sylow_subgroup` takes `degree`, ordered ambient `generators` and `prime`, a
canonical unsigned decimal string. The prime must divide the ambient group
order. It returns a subgroup with the full prime-part order, a numeric `exponent`
and two complete order receipts. Prime-domain/full-prime-part arithmetic,
canonical enumeration, element-order work, candidate subgroup construction,
receipt copies and independent replay share cumulative native admission.

`sylow_count` also takes ordered `subgroup_generators`. It independently checks
that this subgroup is Sylow for the same ambient group and prime, then counts
all distinct conjugate subgroups. The decimal `n_p` is an exact finite count;
arithmetic congruence/divisibility conditions accompany exact replay. A supplied
subgroup that does not establish the Sylow premise is rejected.

Both routes bind the prime and ordered ambient generators; counting also binds
the ordered subgroup generators. Complete receipts can be imported with `check`.
`max_elements` bounds the admitted finite group orders/enumerations. Native and
wire admission includes publication and imported replay; a resource refusal
returns `unknown` without a partial claim or receipt. Logical counters are not
hard heap or time quotas. The assurance remains native receipt replay.

```json
{"op":"permutation_group","request":{"operation":{"op":"sylow_subgroup","degree":3,"generators":[[1,2,0],[1,0,2]],"prime":"2"},"limits":{"max_elements":100}}}
```

```json
{"op":"permutation_group","request":{"operation":{"op":"sylow_count","degree":3,"generators":[[1,2,0],[1,0,2]],"subgroup_generators":[[1,0,2]],"prime":"2"},"limits":{"max_elements":100}}}
```

`invariants` takes `degree` and ordered `generators`. It returns exact decimal
`order`, `center_order` and `derived_order`, Boolean `abelian`, an
`element_order_counts` list of decimal orders and numeric counts, and sorted
decimal `conjugacy_class_sizes`. The certificate retains all component receipts,
including the abelianness witness and complete conjugacy classes. Native replay
checks the tuple and binds every component to the same ordered source.

`distinguish` additionally takes `other_degree` and ordered `other_generators`.
The two permutation actions can have different degrees. Both action degrees
and both ordered generator sources enter the source digest. A returned
`comparison: "distinguished"` identifies the first differing invariant in the
native order: group order, abelianness, center order, derived order, element-order
histogram, then conjugacy-class sizes. A returned
`comparison: "invariant_agreement"` with `difference: null` establishes only
agreement of this tuple. It does not establish an isomorphism. Both complete
invariant receipts are carried and independently replayed.

Construction, retained element/class/histogram data, conversion and publication
replay share cumulative admission. `max_elements` bounds the finite enumerations;
work, image, word, node and wire quotas retain their separate scopes. Imported
receipts also spend conversion and native replay budgets. Resource refusal
returns `unknown` without a partial claim or certificate. These are logical
resource counters, not a hard heap ceiling, cancellation guarantee or kernel
proof. No optimization gain is implied.

```json
{"op":"permutation_group","request":{"operation":{"op":"invariants","degree":3,"generators":[[1,2,0],[1,0,2]]},"limits":{"max_elements":100}}}
```

For example, a cyclic group of order six and the symmetric group on three
points have equal orders but different abelianness:

```json
{"op":"permutation_group","request":{"operation":{"op":"distinguish","degree":6,"generators":[[1,2,3,4,5,0]],"other_degree":3,"other_generators":[[1,2,0],[1,0,2]]},"limits":{"max_elements":100}}}
```


`isomorphism` takes two independently sized source actions using `degree`,
ordered `generators`, `other_degree` and ordered `other_generators`. A checked
positive result carries all three order receipts and generator images. Checked
negative results distinguish a complete invariant difference from completed
constrained-search exhaustion. Invariant agreement alone gives neither result.
The native order ceiling returns `unknown`; shared resource refusals also return
`unknown`, with separate reasons and without a certificate. Publication and
import recheck the complete receipts under cumulative request allowances.

`presentation` takes `degree`, ordered `generators` and `max_cosets` (at most
the native 20,000 retained-coset bound). It carries the complete source order,
signed relators and either a full completed table or an explicit bounded decline.
A completed result reports `presented_order`; a declined result reports its
checked `bound` and no completed presented order. The requested coset bound
enters the source statement, and a decline must replay at that same bound.
Completed table replay repeats the deterministic native enumeration engine;
it is not an independent enumeration algorithm or a kernel theorem. Native
work/storage and codec limits are cumulative admission counts, not hard heap
or elapsed-time guarantees. The playground offers positive/negative map,
completed presentation and bound-decline samples, each independently replayable.

## Admitted real-root computations

The candidate `root_analysis` operation accepts `input` with either
`kind: "coefficients"` and an LSB-first `values` array of rational fractions,
or `kind: "expression"` with `expr` and `var`. Its nested `operation` chooses
`kind: "count"` with `lower`/`upper`, `kind: "isolate"`, or
`kind: "approximate"` with a positive rational `width`. Counts and intervals
concern distinct roots on `(lower, upper]`. Approximations carry
`absolute_error_at_most`; all results have `status: "computed"`, without a
proof certificate. Nonzero constants have no roots. Zero-polynomial isolation
returns `unknown` with `cas_root_infinite_roots`; an empty-domain count is zero.

Optional nested `limits` specify `max_degree` and `max_output_bytes` as numbers,
and `max_work`, `max_coefficients`, `max_intervals`, `max_iterations` as u64
decimal strings. Defaults are degree256, work100000000, coefficients4000000,
intervals100000, iterations100000 and root payload4194304 bytes. The outer
`cas_json_with_limits` polynomial node/depth/term/work/payload limits also apply.
Conversion and native analysis consume one shared allowance, including nominal
output admission before publication. Counters estimate work and payload; they
are not hard heap/time limits. Effective root limits and usage accompany success. u64 usage counters are decimal
strings; the normalization-node counter is a u32 JSON number.

Fractions are reduced before checked machine conversion. Larger raw decimal
components are supported when their reduced value fits the machine route; the
outer max_estimated_bits profile bounds temporary component estimates. Parsing
and reduction work/workspace consume the shared root allowance before growth.
Irreducible wide values decline without promotion into the shared rational pool. No partial root array is
published on refusal. `real_root_intervals` uses the same admitted isolation
core and default root limits. The isolated candidate still requires actual
WASM/browser validation and integration before becoming part of the primary
playground bundle.

## Matrix actions and generated image orders (isolated candidate)

`matrix_group` accepts a `request` containing `operation` and optional `limits`
(the permutation-group work/image/word/node and wire ceilings) plus
`matrix_limits` (`max_dimension`, default64; `max_bytes`, a u64 decimal string,
default33554432). Matrix source data uses exact decimal strings throughout:

```json
{"op":"matrix_group","request":{"operation":{"op":"order","source":{"modulus":"3","dimension":1,"action":"vector","generators":[[["2"]]]}}}}
```

The `action` operation checks the encoding on all canonical nonzero vectors or
projective representatives and returns no order claim. `order` checks the
action, its ordered source binding and the permutation order receipt. For
`vector`, that gives the generated matrix-group order; for `projective`, only
the image order on lines. The example has vector order2 and projective image
order1. Arbitrary determinant-one generators do not establish generation of
a full named classical group. These are native replay results, not kernel
admission. `check` accepts an unchanged complete `certificate` and explicit
`expected` source, and applies the same replay/admission path.

Scalars must be nonnegative i128 decimal strings and canonical field residues;
moduli outside the native exact-primality predicate domain need additional
exact evidence and decline. Raw scalar length, nested wire items/bytes, native
matrix workspace and permutation resources are admitted separately. One
native budget covers construction and replay; wire conversion/projection
usage is cumulative and reported separately. These nominal counters are not
hard allocator/time limits. Refusals return `unknown` with no partial order
or certificate. Compilation, host/runtime/browser/worker checks and primary
integration remain pending for this isolated candidate.

## Integer normal forms (isolated candidate)

`integer_normal_forms` provides `capabilities`, `smith_normal_form`,
`hermite_normal_form`, and `check` under `request.operation`. A matrix has u32
`rows` and `cols`, with exactly `rows * cols` signed decimal integer strings in
row-major `data`. Empty axes retain their dimensions. Entries must fit i128 and
use at most 40 raw bytes; outputs use canonical decimal strings. This route
has no promoted-rational or symbolic arithmetic fallback.

```json
{"op":"integer_normal_forms","request":{"operation":{"op":"smith_normal_form","source":{"rows":2,"cols":2,"data":["4","6","2","8"]}}}}
```

For this ordinary matrix the expected Smith diagonal is `(2, 10)`; the row-style
Hermite form is `[[2, 8], [0, 10]]`. A published native receipt checks `U*A*V=D`
for Smith or `U*A=H` for Hermite, integral unimodularity of the transforms, and
the appropriate canonical shape. `check` takes the unchanged produced
`certificate` and an independently supplied `expected` matrix. It binds the
complete expected source before converting transform entries into native
matrices, then replays the same native obligations. The receipt schema is `axeyum.integer_normal_forms.v1`.

Successful production returns `certified`; imported replay returns `verified`.
Both report `kernel_admitted:false`: native integer checking does not admit a
kernel theorem. Invalid source/receipt data returns `error`. Resource, integer
range and checked-intermediate arithmetic refusals return `unknown`, without a
partial certificate. A check response does not duplicate the input receipt.

Optional `request.limits` uses these defaults:

| Field | Encoding | Default |
|---|---|---|
| `work` | u64 decimal string | `"100000000"` |
| `coefficients` | u64 decimal string | `"4000000"` |
| `storage_bytes` | u64 decimal string | `"134217728"` |
| `iterations` | u64 decimal string | `"100000"` |
| `output_bytes` | u32 JSON number | `4194304` |

One cumulative allowance covers typed conversion, integer search, matrix and
scratch storage, independent publication/import replay, and output projection.
Counters are not replenished per phase; `usage` returns exact decimal strings.
`output_bytes` admits a conservative mathematical-result JSON size before
projection. Diagnostics follow the outer CAS response contract. Outer
`cas_json_with_limits` input-byte admission bounds raw JSON parsing separately.
These logical counters are not hard heap or wall-clock limits; Cancel terminates
the worker. Fields and syntax are strict: unknown fields and invalid admitted
shapes or syntax return errors. Resource/range admission may refuse a scalar
before parsing it. No setting is silently ignored.

The playground includes **integer Smith form**, **integer Hermite form**, and
**Check algebra receipt**. The button retains the submitted matrix separately
from the returned receipt, including after editor changes, and is cleared during
a query, cancellation, refusal or completed check. Host/native tests and native
guard controls support this candidate; actual WASM/browser validation and final
integration remain pending for the current combined source.


## Integral homology (isolated candidate)

`integral_homology` provides `capabilities`, `homology`, and `check`. This is
an isolated implementation awaiting host, WASM and browser validation; it is not
part of the currently integrated playground package. It computes unreduced
simplicial homology over the integers, using the shared admission profile from
[integer normal forms](#integer-normal-forms-isolated-candidate).

A source is a list of maximal simplices, each given by `u32` vertex labels:

```json
{"op":"integral_homology","request":{"operation":{"op":"homology","source":{"maximal_simplices":[[0,1],[1,2],[0,2]]}}}}
```

This ordinary circle has free ranks `(1,1)`, no torsion, and Euler characteristic
zero. Input simplex order, vertex order and duplicate vertices are normalized;
vertex labels remain part of the checked source. Empty simplices contribute no
faces. The empty complex follows the native convention: dimension zero, one
zero-valued free-rank entry, and Euler characteristic zero.

A successful producer returns `status: "certified"`, a complete `report`, and a
versioned `axeyum.integral_homology.v1` certificate. The report contains
`simplex_counts`, `betti`, `torsion` and `euler_characteristic`; all numbers in
these report fields are decimal strings. Torsion contains nontrivial positive
integer invariant factors in degree order. Boundary matrices preserve empty
axes and encode entries as signed `i128` decimal strings.

The certificate carries its source, complete maximum dimension, Smith receipts
for every boundary through dimension plus one, and its complete invariant
report. The native checker rebuilds boundaries from the independently supplied
expected source, checks all Smith identities and integral unimodularity,
checks adjacent boundary products are zero, and recomputes the entire report.
Production also imports and checks the projected wire receipt before returning
it. These native conclusions use
`assurance: "native_integral_homology_receipt_rechecked"` and
`kernel_admitted: false`.

To check a genuine certificate returned by that producer, retain the submitted
source separately and provide it as `expected`:

```js
const checked = JSON.parse(cas_json(JSON.stringify({
  op: "integral_homology",
  request: {operation: {op: "check", certificate: result.certificate,
                        expected: submittedSource}}
})));
```

Checking returns `status: "verified"` and an independently recomputed report;
it does not duplicate the certificate. Source equality includes labels and
complete dimension. Resource, addressability and checked arithmetic refusal
return `unknown` without a partial certificate; malformed input or rejected
receipts return `error`.

One cumulative allowance covers source conversion and canonical expansion,
boundary construction, Smith search and verification, chain products, report
recomputation, wire import/publication replay and output projection. Complex
expansion is exponential in simplex width, and dense boundary matrices may be
large even for compact input. Charges precede the admitted allocations and
work; these are nominal cumulative costs, not hard heap or elapsed-time limits.
The outer CAS input-byte cap bounds raw JSON before typed admission. The worker
**Cancel** control still terminates the computation.

The isolated playground includes **circle homology**, **integral torsion**, and
**Check algebra receipt**. Replay retains the submitted source and domain
independently of the returned certificate and subsequent editor changes. Actual
Node, Chromium and playground checks remain pending for this candidate.
