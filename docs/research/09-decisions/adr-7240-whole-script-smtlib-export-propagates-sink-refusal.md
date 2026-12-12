# ADR-7240: Whole-script SMT-LIB export propagates sink refusal

Status: Accepted
Date: 2026-12-12

## Context

ADR-7140 streams individual term bodies. The outer writer still assembled a
preamble and whole term bodies into temporary Strings, and discarded formatting
results. A fallible term sink alone cannot limit the complete export.

## Decision

Expose native `write_script_into(arena, assertions, sink) -> fmt::Result`.
Stream the preamble, parameter lists, shared definitions, assertions and final
check-sat into that sink. Propagate every output error immediately. Keep the
String-returning `write_script` as an infallible-sink wrapper with identical
successful text. A caller must treat partial output after refusal as failed.

## Limits and obligations

The sink bounds appended output bytes. Arena traversal/planning, generated-name
storage, sort/name strings and numeric conversions still need independent
pre-admission before use from WASM. This API does not claim heap/time bounds,
new supported semantics, proof checking or universal SMT-LIB round trips.

Test output refusal at every byte boundary of a script containing sort/symbol/
function declarations, shared definitions and multiple assertions. Include the
exact-success boundary and reparse the complete output. Retain native package
and Clippy checks; portable export remains future work.
