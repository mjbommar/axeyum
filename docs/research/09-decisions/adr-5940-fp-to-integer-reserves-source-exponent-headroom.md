# ADR-5940: FP-to-integer reserves source exponent headroom

Status: accepted
Date: 2026-12-12

## Context

Native signed/unsigned FP-to-bit-vector circuits unpack a source exponent before
rounding and checking the destination range. Working width must represent that
exponent even when source significand and destination integer widths are small.

## Decision

Share a width-admission helper across `to_ubv_sym` and `to_sbv_sym`. Compute
`max(destination_width + source_sig + 4, source_exp + 4)` with checked addition.
Preserve source exponent width63, which the unpacker's signed constants support;
decline source64+ before those helpers. Zero destination width, arithmetic
width overflow, or working width above128 retains the existing native fallback
behavior. This is distinct from the semantic exceptional-input fallback.

The future WASM route must refuse unsupported circuit-resource ranges before
construction and use shared, typed completion-function interpretations only
for the semantic exceptional cases. A resource decline must not masquerade as
an arbitrary result of an otherwise defined conversion. This change alone adds
no FP-to-integer WASM node.

## Validation obligations

Exercise positive and negative1.5, five modes, unsigned/signed outputs and
source exponent widths10/15/63; retain a distinct fallback value so accidentally
using the fallback fails. Check explicit exponent64 refusal for both entrypoints.
Full native tests, isolated guard controls, completion models and actual WASM
execution remain separate obligations. Finite tests do not prove IEEE parity.
