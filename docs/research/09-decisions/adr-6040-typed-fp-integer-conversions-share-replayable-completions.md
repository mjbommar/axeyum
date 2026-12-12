# ADR-6040: Typed FP integer conversions share replayable completions

Status: accepted
Date: 2026-12-12

## Context

FP-to-integer conversion is partially specified on NaN, infinity and out-of-range
values. Those choices remain functional: semantically equal FP arguments under
the same format, output width, signedness and rounding mode share one result.
Independent choices per syntax occurrence would lose congruence.

## Decision

Expose `fp_to_bit_vector` with `arg`, source `exp`/`sig`, output `width`, optional
`signed` (false), and optional static `rounding` (nearest_even). Accept matching
raw BV or typed FP input. Admit the native circuit width before construction;
unsupported resource ranges are unknown, never semantic completion values.
Try the native exact constant fold first; otherwise use the signed/unsigned
symbolic producer. This avoids unbound completion dependencies for defined
ground values under the strict native evaluator.

Derive one internal function per operation signature, taking the native Float
sort and returning the output BV sort. Canonical owning-sort FP arguments retain
NaN equivalence and signed-zero distinctions. Append generated declarations in
sorted name order after user declarations and deduplicate operation keys.
Reject a user declaration whose name collides with a generated completion name.
The names are opaque binding targets; clients discover them in function_signatures,
where generated rows carry completion:true. No function interpretation is
invented. Existing named/index interpretation import and native signature checks
apply; omitted interpretations leave dependent replay unknown.

Project generated function models through the existing checked scalar model
wire and replay original terms. Generated declarations are in-memory metadata,
not part of the caller's source digest: strip/rederive them before canonical
source serialization, including recursive projected-model replay. User-declared
function indices remain unchanged; projected completion indices are deterministic.

Reserve peak encoded/working/output precision and conservative node/depth
accounts before circuit construction. These logical accounts do not promise
hard heap/time bounds. Completion discovery may list a function whose branch is
not reached by a particular finite input; such an interpretation is unnecessary
when native original-term evaluation does not use it.

## Validation obligations

Check circuit bounds, defined finite results, explicit resource/input declines,
shared completions for distinct encodings of NaN, missing interpretations,
projected native models, and source digest stability across rederivation.
Native tests, isolated controls and actual WASM execution are separate evidence;
constructed models do not establish search discovery or universal IEEE parity.
