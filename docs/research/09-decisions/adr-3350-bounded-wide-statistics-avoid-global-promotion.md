# ADR-3350: Bounded wide statistics avoid global rational promotion

Status: accepted
Date: 2026-12-09

## Context

The six rational statistics exposed in WASM call legacy checked-i128 native
arithmetic. Exact wide singleton means and even narrow inputs whose sum exceeds
i128 therefore decline. Wide literal conversion also uses the shared rational
pool, whose lifetime is longer than a request.

## Decision

Add `stats::bounded::compute` in the native CAS for mean, median, mode,
population/sample variance and population covariance over borrowed BigRational
datasets. Preserve legacy checked-i128 APIs and their overflow behavior. The
WASM statistics bridge will decode directly to owned big rationals, invoke this
native path and render decimal components without promoting to the global pool.
These are computed exact statistics, not certificates or kernel declarations.

Admission covers total input values, actual input/output component widths,
conservative unreduced arithmetic/comparison component widths, source/result
copies and cumulative nominal bit volume. Use deterministic fallible merge
sorting of indices so comparison work can decline before multiplication rather
than hiding fallible arithmetic inside an infallible sort comparator. Check
actual output widths before publication. Sorting includes index allocation and
writes. No gcd-step, allocator-overhead, peak-heap or wall-clock guarantee is
claimed. Conservative unreduced bounds may decline a small reduced answer.

The native engine uses the defining mean and centered second-moment formulas.
Tests compare an explicit finite small population with the unchanged legacy
implementation and use independent pairwise moment identities for wide offsets.
Undefined statistics, mismatched datasets and each resource limit are distinct.
Raw native representations with nonpositive denominators decline before
arithmetic; the WASM decimal decoder canonicalizes valid denominator signs.
The WASM profile will retain existing controls, add an intermediate-component
limit, and expose charged work. Existing narrow arithmetic declines become
computed wide results when admitted; callers must accept this capability gain.

## Validation before landing

Native/reference tests, lower/raised admission controls and isolated guard
mutations; host and actual WASM tests with independent exact references; full
workspace and native dependency gates. Runtime integration and final evidence
are pending.


## Measured validation

Native focused15 and host119 tests pass, as do native/WASM host all-target
Clippy. Debug/release wasm32 builds and target Clippy pass. Node and Chromium
7012 checks each in both profiles pass; playground115 each pass. Independent
JS references include wide numerators/denominators, pairwise moments, exact
sorting, actual output widths, work boundaries and denominator sign handling.
Native mutation baseline11 and bridge baseline7 pass; their eight/three guard
deletions each kill exactly one intended test in isolated trees.

The current workspace completion audit passes6014/0/15 across25 authority
library targets, with exact test-name/binary/source checks. The fresh native
dependency gate remains running and is tracked in the runtime lane notes. The native source frame changed, so previous
full-kernel evidence is not reused. No full-native completion or benchmark
speedup is claimed while that gate remains running.
