# ADR-3250: WASM analytic series preserve proof scope and admit work

- Status: accepted
- Date: 2026-12-09

## Context

Native analytic-series APIs carry complete radius, coefficient-asymptotic and
dominant-pole amplitude certificates. Exposing only rendered conclusions would
discard the evidence and mix mathematical conclusions with finite-sample
observations. ADR-3150 repairs positive factor support; ADR-3200 removes
implicit shared-pool promotion from machine conversion paths.

## Decision

Add CAS `analytic_series`: capabilities, radius_of_convergence,
coefficient_asymptotics, dominant_pole_amplitude and check. Decode rationals
directly through the existing FPS budget/parser, with no arithmetic copy or
expression/IR promotion. Preserve every native certificate field, including
modulus route, multiplicities, split/Bezout polynomials, all algebraic brackets,
coefficient samples, amplitude coordinates and tail gaps. Replay also accepts
standalone factor-modulus certificates, with index zero used for error context.

Radius producers return certified/analytic_radius_rechecked, retaining the
infinite/exact/algebraic/lower_bound distinction. Coefficient-asymptotic
producers return sampled/asymptotic_verified_at_finite_n. Their nested radius
and exponent are rechecked, but finite coefficient ratios and shrinking errors
do not prove a limit. Dominant-pole amplitude receipts retain the exact pole,
amplitude and tail argument plus their finite coefficient cross-check window.
These are native mathematical checks, not kernel admission or Lean proofs.

Publish a producer result only after binding the actual normalized function
and requested sample indices, admitting its complete native data, and replaying
the native checker. Stored data is never rewritten to repair metadata. Reject
semantic checker errors; report computational primitive declines as unknown.
In particular, an irreducibility route that conflates a reducible factor and a
primitive decline cannot justify a mathematical refutation. A producer/checker
disagreement is an error, not a successful answer.

Admission controls bound raw polynomial and analysis degrees, factor count,
total multiplicity, sample indices/counts, total rational count/component width
and cumulative nominal bit-work. Apply them before production and replay.
Compute expanded product degrees and native sample-index products with checked
arithmetic and target vector address admission independently of raised limits.
Charge actual carried populations, including nested duplicates, and derive
expected analysis sizes from the factor route rather than trusting the stored
modulus-polynomial length. Producer admission uses conservative input-derived
shape bounds; stored replay uses actual carried shapes. Full-width scalar
normalization and optional checked machine routes remain native operations.

The multiphase bit-work score is a conservative admission model, not a hard
allocator or wall-clock limit. A worker remains the responsiveness/termination
boundary. Caller-raised limits preserve the native routes; native factorization
and other primitives can still decline. No radius, asymptotic or amplitude
conclusion is inferred merely from passing resource admission.

## Validation

Exercise all radius conclusion variants, factor routes, rational/algebraic/wide
amplitudes, finite-sample quantities and native declines through complete
codec round trips. Use valid native results to test request binding and direct
checker-result controls to test error propagation. Include degenerate
denominator families in deterministic coverage. Require measured guard
mutations, actual WASM execution in Node/Chromium and playground checks in
both build profiles. Browser checks independently evaluate known rational
functions and carried finite quantities. Native dependency gates retain their
own source frame; adding a WASM wrapper does not complete a live kernel run.
