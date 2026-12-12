# ADR-6440: Symbolic FP remainder uses modular repeated squaring

Status: Accepted
Date: 2026-12-12

## Context

The existing F32/F64 remainder circuit performed a reduction step for each
possible exponent difference. Its formula depth therefore grew with exponent
range. Browser construction requires explicit admission of circuit growth.

## Decision

Keep the validated F16/F32/F64 public format boundary. Retain the scaled-integer
F16 encoding. For F32/F64, compute the significand residue modulo twice the
divisor using modular repeated squaring, processing the exponent-difference bits.
The residue identifies truncated quotient parity as well as remainder. Use
2*sig_bits+4-bit registers so products of residues fit without truncation. The
positive exponent difference fits the exponent field width. Negative differences
use the existing exact adjacent-binade adjustment. Retain exceptional selection,
nearest-even ties and signed-zero semantics.

## Consequences

The modular stage has one iteration per exponent bit, rather than per exponent
value. This reduces formula depth but introduces multiplication and remainder
nodes; it does not establish an improvement in solver runtime. WASM allocation,
width, depth and work reservations must be measured against the resulting DAG
before public exposure. Native supported formats remain unchanged.

The existing four symbolic remainder regression tests pass on the first modular
revision. An enriched F64 test passes on the current revision against both the
constant integer route and a separate host fmod/nearest-even implementation.
These are finite comparisons; full current-source gates and WASM admission are
separate obligations.
