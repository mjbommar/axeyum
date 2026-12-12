# ADR-5440: WASM FP arithmetic reserves native circuits

Status: accepted
Date: 2026-12-11

## Context

Classification does not account for the much larger native arithmetic circuits.
Unpacking, normalization, rounding and restoring square root introduce wider
intermediates and linear-depth helper chains. The native evaluator executes the
same circuit that the solver uses; replay does not independently prove that an
FP circuit implements IEEE arithmetic. Existing native validation remains the
producer assurance, and no kernel admission follows from this binding.

## Decision

Expose `fp_arithmetic` with a native operation kind, exponent/significand widths,
ordered earlier-node arguments and a static rounding mode. Initial kinds are
add/sub/mul/div/sqrt/fma/round_to_integral. Remainder, format conversions,
integer/Real conversions and hidden-choice min/max remain separate obligations.

Validate arity and format before expansion. Preserve native unsupported-format
and working-width declines as `unknown`. Encoded FP width is at most128; exponent
width must be below63 for the shared signed-constant arithmetic. Accept raw BV
or matching typed FP inputs. Full-width native extraction handles symbolic typed
values. Typed constant conversions use native owning-sort canonicalization and
retain native exact constant-fold routes. Stamp results back to their FP sort.

Use one of the following working widths W, including native exponent headroom:

| Kind | W |
|---|---|
| add/sub/div | max(2s+5, e+4) |
| mul | max(2s+3, e+4) |
| fma | max(3s+5, e+4) |
| round_to_integral | max(s+4, e+4) |
| sqrt | even ceiling of max(s+1+2(ceil((s+1)/2)+3), e+4) |

Before native construction reserve peak precision max(W,e+s), 1024+64W native
nodes and additional depth128+8W (sqrt:128+12W). Output precision is e+s.
These conservative bounds account for fixed helper calls, linear CLZ chains,
and the restoring-square-root loop. Producer changes require structural bound
revalidation. Explicit construction accounts from ADR-5340 can admit these
larger circuits; exhaustion remains `unknown`. Their ceilings do not disable
independent numeric evaluation, output or solver limits.

Correct native round-to-integral's working width to include exponent headroom;
its unpack/pack helpers need both exponent and significand space. Decline
exponents outside shared i64-constant range before those helpers. Test ordinary
integral and fractional values in each rounding mode; do not infer correctness
from successful construction alone.

## Validation status

Full corrected FP71 tests,296 binding tests and all-target FP/WASM Clippy passed.
Structural small/standard-format reservation tests and original replay ran.
Two isolated edits each kill their intended test within the five-test focused
rounding suite; exact source/edit/log audits passed. Actual release WASM passed
29171 assertions each in Node and Chromium and430 UI checks, including explicit
rejection of a false assignment. Source/artifact/log/package audit passed.
Debug build/runtime and broader final-source integration remain pending.
Finite examples and structural cases are not a universal soundness proof.
