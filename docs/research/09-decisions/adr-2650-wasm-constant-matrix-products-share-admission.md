# ADR-2650: WASM constant matrix products share admission

Status: accepted
Date: 2026-12-08

## Context

ADR-2600 admitted numeric matrix inputs, leaving native product intermediates
unmetered. An outer product can replicate a large input value across many
outputs, exhausting the promoted-value pool's memory well before its entry
count. Input and output cell counts alone do not cover this growth.

## Decision

Before multiplying fully rational-constant matrices, preflight every dot
product with the existing private component-width and cumulative-volume
estimator. Reuse the request context already charged for numeric input
preparation. Admit the initial zero, each multiplication and each partial sum;
charge a node visit per output cell and arithmetic operation. Empty inner
dimensions still charge every zero output. Saturated estimates conservatively
decline. Incompatible shapes keep native unknown semantics.

The native small/symbolic or wide method still produces every returned value.
No matrix arithmetic producer or kernel dependency changes. Constant detection
precedes preflight: symbolic products retain their existing behavior outside
this estimate. Callers can raise the same explicit profile to admit declined
numeric products. This extends ADR-2600; matrix elimination, symbolic expansion,
output encoding, ABI marshalling and persistent pools remain separate audits.
These estimates do not promise a hard total heap or instruction ceiling.

## Validation

Use safe 2x1 by 1x2 outer products of 2^256: inputs fit 300-bit admission while
products do not; independently check the admitted result as 2^512. Exercise
shared work/node exhaustion and raised-budget positive controls. Cover empty
inner dimensions with an exact output-node boundary. Delete only the product
preflight invocation in a snapshot and require exactly one focused test to die.
Run real debug/release Node and Chromium populations, preserving existing
symbolic matrix regressions and the separate kernel dependency frame.
