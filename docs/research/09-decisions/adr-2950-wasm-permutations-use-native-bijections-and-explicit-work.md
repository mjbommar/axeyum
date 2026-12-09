# ADR-2950: WASM permutations use native bijections and explicit work

- Status: accepted
- Date: 2026-12-09

## Context

The native CAS has exact, validated permutations but the WASM CAS has no direct
combinatorics domain. These linear primitives can be exposed independently of
Schreier–Sims group construction, whose build/work/certificate admission needs
separate review. Native sources and the trust anchor need not change.

## Decision

Add the CAS `permutation` domain with capabilities, identity, disjoint-cycle
construction, composition, inverse, cycles, order, sign, point application and
powers. Inputs/outputs are zero-based one-line image arrays, with u32 indices
and degrees. Native `Permutation::from_images` validates every supplied image
array; native `from_cycles` checks disjointness and bounds. Empty permutations,
empty cycles and fixed points retain native semantics. Invalid permutations,
mismatched degrees and out-of-range point requests are `invalid`.

Composition is `left` after `right`. Powers use existing native composition
and identity under binary squaring; exponents are u64 decimal strings, avoiding
JavaScript precision loss. Orders use native checked u128 LCM and return decimal
strings; overflow is explicitly `unknown`. Parity is native +1/-1. All these
results are `computed`, without a certificate or kernel-admission claim.

Optional strict domain limits default to degree 65,536 and 1,048,576 nominal point
work. Admit degree before native allocation. Independently reject a degree whose largest vector
slot (including JSON projection and nested cycle storage) would exceed the
target isize::MAX allocation bound. Raised profiles cannot bypass this target
address-space admission. Charge one degree per input
validation, native primitive and image projection; cycle construction also
charges outer cycles and their supplied points, and apply charges requested
points. Every binary power composition is admitted before execution. This is
an explicit portable volume metric, not a literal CPU/heap bound. Controls and
exponents that need u64 precision cross as strings. Effective limits accompany
responses; callers can raise them within their represented integer ranges.
The enclosing CAS entrypoint supplies request-byte admission and worker
termination supplies cancellation. No ambient state or failure sentinel.

## Validation contract

Host and actual debug/release WASM in Node/Chromium; all permutations through
degree 4, all S3 products, independent inverse/action/parity/order references,
cycle reconstruction and powers reduced by independently computed order.
Include zero degree, invalid bijections/cycles/points, unequal degrees, exact
work boundaries, full-u64 exponents/work controls, large exact orders and native
order overflow. Include raised maximum profiles that formerly trapped on
WASM vector-capacity overflow, and verify the instance remains usable. Each admission guard deletion must kill exactly one test in an
isolated snapshot. Add a worker playground example and verify it in a browser.

## Consequences

The complete existing permutation primitive surface becomes callable without
adding a group engine or changing native arithmetic. Group BSGS/order/membership
certificates and enumeration remain a separate expansion item requiring their
own construction/checking admission. This domain does not imply those routes
are bounded or exposed.
