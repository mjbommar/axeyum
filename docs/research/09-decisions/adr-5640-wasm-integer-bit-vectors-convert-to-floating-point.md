# ADR-5640: WASM integer bit vectors convert to floating point

Status: accepted
Date: 2026-12-12

## Context

The native FP provider offers signed and unsigned integer bit-vector conversion.
A typed browser workflow needs to preserve the source interpretation, rounding
mode and destination format. Packing also requires destination exponent headroom.

## Decision

Expose `fp_from_bit_vector` with `arg`, `width`, `exp`, `sig`, optional `signed`
(default false), and optional `rounding` (nearest_even by default). The operand
must have exactly the stated bit-vector sort. Signed input means two's complement,
including its minimum value. Dispatch to native `from_sbv` or `from_ubv` and stamp
the result with the destination Float sort. This operation is numeric conversion;
`float_from_bits` continues to supply bit reinterpretation.

Native working precision is `max(source_width, destination_sig,
destination_exp)+4`. Refuse destination exponent63+ before signed packing
constants. Native widths above128 remain declined. WASM validates formats and
reserves peak precision, allocations and depth before construction, using the
same conservative linear packing bounds as format conversion. Output precision
is the destination encoded width. Resource refusal is unknown; ill-sorted input
is an error. Existing independent evaluation and query limits continue to apply.

## Validation obligations

Exact signed/unsigned values, all five rounding modes, minimum signed integers,
zero and overflow, original-term positive/rejected replay, source width and
format errors, and structural peak/node/depth bounds. Actual WASM runtime
validation is required in both profiles. Finite tests do not prove IEEE encoding
correctness, universal operation parity or kernel admission.
