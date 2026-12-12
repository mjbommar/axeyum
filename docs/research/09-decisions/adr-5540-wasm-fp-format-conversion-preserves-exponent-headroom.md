# ADR-5540: WASM FP format conversion preserves exponent headroom

Status: accepted
Date: 2026-12-11

## Context

Native format conversion unpacks one IEEE encoding and repacks its value into
another. Working precision must include both exponent and significand widths;
significand-only reservation is insufficient for valid formats with a wider
exponent. The two exponent roles have different signed-constant requirements.

## Decision

Add `fp_convert` with `arg`, `source_exp`, `source_sig`, `exp`, `sig` and optional
static `rounding` (the existing five modes, default nearest_even). Validate both
formats and accept raw BV or matching typed FP input. Use native owning-sort
canonicalization and full-width extraction, then native `to_fp` and a typed FP
result stamp. No host float parser or numerical narrowing is introduced.

Correct native working width to
`max(source_exp, source_sig, target_exp, target_sig)+4`. The unpacker's
`2^(source_exp-1)` fits signed constants through source width63; the packer's
`2^target_exp` requires target width below63. Preserve source63 rather than
unnecessarily narrowing it. Decline unrepresentable exponent constants before
calling these helpers. Both encoded widths and native working width are at
most128; native unsupported widths remain `unknown` at the binding boundary.

Reserve peak precision `max(source_encoded_width, target_encoded_width, W)`,
1024+64W native nodes and additional depth128+8W before construction. Output
precision is the target encoded width, so narrowing consumers do not inherit
peak working precision. Use shared explicit construction accounts and original
query replay. Computation/replay is not independent proof of the native IEEE
encoding and admits no kernel theorem.

## Validation status

Native corrected seven focused regressions and all-target FP Clippy passed.
Full native FP73 tests passed. Binding checks, structural format-pair/mode
reservation tests, exact-bit examples, original replay, controls and actual WASM
runtime evidence for this conversion slice remain pending. Finite tests do not
establish universal soundness.
