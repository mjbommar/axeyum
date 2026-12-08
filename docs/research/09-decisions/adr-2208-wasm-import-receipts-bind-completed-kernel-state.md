# ADR-2208: WASM import receipts bind completed kernel state

Status: accepted
Date: 2026-12-08

## Decision

Expose `check_lean_export_json(input, max_line_bytes, max_records)` over the
existing pure-Rust lean4export 3.1.0 importer. Each call owns a fresh kernel and
publishes a receipt only after the entire delivered stream has admitted through
`Kernel::add_declaration` and the importer's existing group/package gates.
No kernel or arena-relative handle crosses the JavaScript boundary.

A successful `axeyum.lean-import.v1` receipt reports `checked` with assurance
`kernel_admitted`, the imported declaration/dependency identity manifest, and
one actual kernel axiom-footprint row per environment declaration. Footprints
come from `Kernel::axiom_footprint`, enumerating NameIds from the environment;
no display-name lookup or source-text inference establishes trust. Each root
and assumption carries its structural declaration SHA-256. Opaque and quotient
assumptions retain the native kernel footprint convention. Rows are sorted for
deterministic output. A checked theorem may still depend on assumptions.

The receipt includes a SHA-256 of the exact UTF-8 input bytes. Producer metadata
is reported as untrusted provenance. Format 3.1 has no authenticated footer:
completion means the delivered bytes were checked, not that the producer's
intended complete export was delivered. Authenticating a whole export requires
an externally known digest or manifest.

## Declines and resources

Positive u32 line-byte and record limits map explicitly into native ImportLimits.
Metadata counts as a record; line limits include newlines. Native resource and
unsupported-profile declines are unknown with distinct categories; invalid
syntax/topology is error; independent kernel rejection is rejected. Failure
publishes neither declaration manifests nor partial footprints.

Imports are synchronous and have no clock timeout. Worker termination supplies
cancellation in the playground, whose import mode uses the native default
16 MiB line / two-million-record ceilings. Limits constrain parsing growth,
not a hard process-memory or checking-time budget.

## Verification

Host tests cover the official eight-declaration export, actual distinct
footprints, deterministic receipts, malformed data, resource ceilings, and a
forged theorem body rejected by the kernel with no partial publication. Shared
Node/Chromium cases exercise a small assumption-dependent theorem in actual
WASM, including the forged proof and both limit classes. The playground exposes
that stream and its full receipt through the existing cancellable worker.
