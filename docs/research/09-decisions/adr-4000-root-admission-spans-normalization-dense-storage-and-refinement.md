# ADR-4000: Root admission spans normalization, dense storage and refinement

Status: implementation in progress
Date: 2026-12-10

## Context

The expression root path normalizes a polynomial and materializes dense
coefficients before entering the machine Sturm routines. The value256 passed
to the IR GCD bounds Euclidean iterations, not this earlier dense allocation.
Local degree/iteration guards do not constitute cumulative request admission.
The legacy machine and bignum Sturm routes are intentionally independent;
merging both implementations would erase a differential oracle.

## Decision

Introduce a reusable native checked-i128 root analysis with one mutable budget
across bounded normalization, degree/dense conversion, square-free reduction,
chain construction, evaluation, worklists, postcondition checks and results.
Preserve the existing normalizer entrypoint's behavior; a private persistent
normalization budget permits its existing node/work/payload limits to span
multiple root preparations. Numeric workspace consumes that same nominal
payload allowance. Numeric work includes normalization term work and admitted
conservative bounds for the existing polynomial-division primitives.

Check actual mathematical degree and vector addressability before dense
expression growth. Track cumulative coefficient slots, interval tuples,
worklist/refinement iterations and operation/visit work. These are portable
logical/nominal admission counts, not hard heap or elapsed-time guarantees.
Use fixed nominal numeric/header sizes for shared byte consumption, with
separate actual target-size/addressability checks.
Retain only private computed analysis state; no imported receipt or kernel
proof format is introduced.

Root counts concern distinct roots in half-open intervals. Nonzero constants
have no roots; empty intervals have count zero. The zero polynomial on a
nonempty domain reports an infinite-root refusal instead of a finite count.
Numeric arithmetic declines, the existing combined unsupported/representation
symbolic-normalization decline, and configured resource refusals remain typed
and cannot supply a partial mathematical result.

Retain one square-free polynomial and chain for repeated operations. Refinement
uses variation counts valid at half-open endpoints. A successful approximation
must have a verified narrow interval or an exactly evaluated root; resource
exits return refusal. Isolation checks cardinality, each final count and
ordering/disjointness under the same allowance. Reuse is a design choice, not
a measured speed or memory improvement.

Leave legacy machine Sturm and the bignum counterpart unchanged. Validate
ordinary finite inputs against native counting/isolation, exact small rational
reference enclosures and quota/shared-budget predicates. No altered certificate
or operational reproduction is needed. A future WASM adapter must include
input/output conversion and repeated analysis in request admission; this native
increment alone does not finish the existing outer route. Wide rational pools
remain a distinct representation/admission question, not an implied extension
of this machine-arithmetic engine.

## Binding contract

The proposed `root_analysis` request accepts either LSB-first coefficient
fractions or a structured expression with a named variable. Operations count
distinct roots on `(lower, upper]`, isolate all distinct real roots, or compute
rational approximations with a positive absolute error bound. These are native
computed answers, without imported certificates or kernel admission. The existing
`real_root_intervals` operation moves onto this admitted isolation path.

Conversion visits, encoded names, AST/vector payload and numeric input slots
consume the same native budget before construction. Machine fractions use the
nonpromoting checked constructor; wide representation declines without growing
the shared rational pool. Limits include actual degree, work, coefficient slots,
interval tuples, iterations and a conservative root-response byte allowance.
The existing outer polynomial limits bound normalization and shared payload.
Output is admitted before conversion/publication; no partial list on refusal.
Effective numeric limits are canonicalized before echoing them. Initial JSON
parsing remains bounded by the outer request-byte and serde recursion checks;
logical admission counters are not a hard heap/time cap. Browser compatibility
and accuracy testing remain independent requirements before integration.

## Native representation boundary

The reusable admitted engine must enforce its machine-rational domain itself,
including coefficient arrays, symbolic constants, count endpoints and
approximation width. The WASM decoder's nonpromoting constructor remains a
separate boundary. The native coefficient scan charges visits before rejecting
a promoted value, and root-only normalization rejects promoted constants before
coefficient arithmetic. The standalone bounded normalizer keeps its existing
behavior. Scalar endpoints/width refuse the promoted representation before
small-component access or comparison. Typed `WideInput` reports this scope;
there is no implied extension of root arithmetic or wide-component budgeting.
No failing call is used to establish the source finding. Validation uses
genuine native wide arithmetic to produce valid scalar data, then checks the
defined refusal under the hardened implementation and an ordinary root count.

## Reducible wire components

Machine-valued fractions may have larger raw decimal numerator/denominator
components. Preserve that existing decoding capability: retain the allocation-
free machine path, and normalize wider components temporarily before direct
checked demotion. An irreducible value outside the machine domain still declines.
No unsupported root input is inserted into the shared rational pool.

Before temporary BigInt/BigRational construction, bound component bit estimates
using the outer max_estimated_bits profile and target addressability; charge
parse/reduction work and nominal workspace to the same root allowance. These
are portable estimates, not hard heap/time guarantees. The native machine
engine and independent bignum root engine remain unchanged. A validated older
WASM artifact accepted an ordinary reducible-component quadratic; new native/
wire/runtime cases retain that compatibility and check lower bit/work profiles.
