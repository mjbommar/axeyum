# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**WIP, 2026-12-11.** Full migration across all27 provider roles remains active.
Active: wasm-topdown-implementation-2026-12-11. Stable validation checkout:
wasm-fp-arithmetic-ops-2026-12-11; update only after all frame jobs close.
New fp_convert accepts typed/BV inputs, source/target formats and five rounding
modes. Native to_fp now reserves both exponent widths, preserves source63 and
declines source64+/target63+ before signed-constant helpers. Peak/source/target
precision is separate from output precision; node/depth reservations precede
construction. ADR5540 records contracts. Focused7/FP Clippy and full FP73 PASS.
Binding300 tests/Clippy PASS, including405 structural format-pair/mode cases,
exact bits, verified/rejected original replay and declines. Compiled populations
73/300 audited. Focused7 baseline; each of2 isolated guard edits kills1 intended
test; exact source edits/log hashes/populations audited. Conversion both profiles29226 Node/Chromium plus430 UI PASS; combined audit
PASS, release restored. New integer-to-FP native headroom/range correction:
focused9/FP Clippy PASS; full75 running. fp_from_bit_vector implemented;
full binding/Clippy running,1500 structural cases; runtime/replay tests pending. Remainder/integer/Real/min-max still open.
Frozen40d/c9 arithmetic frame:71 FP/296 binding tests/all-target Clippy PASS;
independent compiled population/source audit PASS. Two isolated rounding edits
each kill exactly1 intended test within baseline5; exact-edit/log audits PASS.
Both actual WASM profiles29171 Node/29171 Chromium/430 UI and target Clippy
PASS; independent2449 product/27 runtime source/artifact/log/package audits
PASS, release restored. Strict false-assignment rejection ran. Not conversion
validation. Full arithmetic examples remain finite evidence, no kernel theorem.
Frozen b8bc construction policy:292 native tests/Clippy, focused ceiling control
and both profiles29117 Node/Chromium/430 UI plus independent audits PASS.
Earlier scalar/functions/models and builder frames are recorded in lane notes.
Constructed model roundtrips prove projection/replay, not search discovery.
No push/deployment/full parity/coverage-percent claim. Accounts are logical,
not hard heap/time guarantees; native replay does not prove IEEE encodings.
Frozen aac baseline:2011 full solver tests/workspace build PASS; kernel2654
PASS/1 ignored (25322.17s). Workspace terminal FAIL:solver2010 pass/1 timeout-budget failure.
Workspace/frontdoor/frontier/ledger/final-source gates incomplete; main ledger
replay failed. Historical gates do not validate current code.
Conversion runtime55 cases syntax PASS; validation ff be61; both builds/target Clippy PASS.
Next: conversion/controls/runtime; remaining FP and sorts, rewrites/lifting,
kernel/CAS/consumers and final integration. [Evidence](../notes/wasm-topdown.md).
