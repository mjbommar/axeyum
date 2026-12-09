# ADR-3000: WASM statistics preserve native exact arithmetic

- Status: accepted
- Date: 2026-12-09

## Context

The native stats module exposes six exact rational algorithms without symbolic
normalization. They are absent from the WASM domain surface. Standard deviation,
correlation and probability routines reach additional symbolic machinery and
need separate resource/certificate review. Native checked arithmetic deliberately
declines rather than promotes its intermediates (ADR-1702); a binding must not
silently replace these algorithms with formulas that have different declines.

## Decision

Expose mean, median, mode, population variance, sample variance and population
covariance through CAS `statistics`. Decimal numerator/denominator components
use the existing Fraction decoder, including normalization, arbitrary-precision
promotion and typed pool exhaustion. Invoke the existing native algorithms;
return computed exact Fraction values, with no certificate or kernel claim.

Arithmetic intermediates must demote to native i128 components. Wider inputs
can still participate in exact comparisons, modes and odd medians; an even wide
median can cancel to a representable result. Preserve native arithmetic declines
as `statistics_native_arithmetic_decline`. Undefined empty statistics and
sample variance with fewer than two values are `statistics_undefined`. Empty
mode is a defined empty array. Unequal covariance dataset lengths are invalid;
malformed rational components or zero denominators are errors.

Admit total input count before native conversion (both covariance datasets),
raw decimal component width before BigInt parsing and nominal bit work before
native algorithms. Domain defaults: max_values 100,000, max_component_bits
1,048,576 and max_estimated_work_bits 67,108,864 (u64 decimal string). Input width
uses max(1,ceil(significant_digits*3322/1000)); leading sign/zeros do not affect
that estimate. Raw component bytes are separately charged, including padding.

For total count N, maximum component estimate B and raw component byte sum T,
nominal work is N*F*(4*B+4)+4*T. F is 8 for mean, 16 for variance/sample variance/
covariance, and 6+2*ceil(log2(max(N,1))) for median/mode. Empty inputs have zero
work. Checked estimator overflow declines as resource unknown. These are scoped
volume estimates, not bounds on gcd iterations, comparison counts, CPU or heap.
Effective domain limits are returned. The enclosing CAS byte/literal-digit
limits still apply; its scalar evaluation controls are a separate scope.

## Validation contract

Host and actual debug/release WASM in Node/Chromium. Independently enumerate
rational arrays through length 4; compare moments using E[X²]-E[X]² and
E[XY]-E[X]E[Y], not the native deviation loop. Check sample/population difference,
sorted frequency-map modes, medians, empty/singleton cases and unequal means in
covariance. Include wide retained values, exact ordering/cancellation, reused
outputs, native arithmetic declines, denominator zero, strict profiles and
zero/exact/raised admission boundaries including padded literals. Delete each
new admission guard in an isolated snapshot and require exactly one test to die.
Add and browser-test a worker playground example.

## Consequences

All six algorithms in the existing stats module become directly callable.
Wider arithmetic statistics, standard deviation/correlation, probability,
formal series and analytic domains remain distinct expansion work. No native
source, arithmetic, proof format or dependency is changed here.
