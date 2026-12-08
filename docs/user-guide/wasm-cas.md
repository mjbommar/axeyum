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
