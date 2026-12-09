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
Rational input components and their normalized pair must fit `i128`; a zero
denominator is an input error. Output uses decimal strings even for coefficients
that exceed that width.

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
