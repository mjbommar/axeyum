# ADR-2250: WASM geometry replay preserves exact certificate bytes

Status: accepted
Date: 2026-12-08

## Decision

Expose `check_geometry_certificate_json(input, max_bytes)` over the existing
native geometry certificate codec and independent checker. No producer runs.
The receipt binds the original UTF-8 bytes with SHA-256 and reports the native
conclusion, used-condition, generic/degenerate-witness and numeric-point counts.
A nonempty conclusion population is required; empty claims cannot yield a
verification-shaped result.

The mathematical scope is cofactor identities in the stated polynomial
generators and saturation relations, with the native witness controls. The
receipt does not interpret English theorem labels or establish kernel admission.
In particular, do not infer a separate coordinate-elimination theorem merely
from a prose title: the supplied artifact's formal polynomial context, including
its declared inverse-variable roles and generators, is what was checked.
A native rejected candidate is rejected, without asserting its theorem false;
parse/profile failures are errors. Byte-budget exhaustion is unknown.

## Exactness and resources

Run serde JSON validation first to bound nesting before invoking the native
recursive codec. Never reserialize that intermediate Value. Its general numeric
representation is not the native exact-integer certificate grammar. Feed the
untouched bytes to the native reader, which reads signed integer rational pairs
and checks zero denominators. A regression uses two coefficients near 10^36
whose difference is one: a floating round trip loses the identity.

The u32 byte ceiling bounds delivered input, not total heap or computation.
Native checking uses its fixed default numeric grid; actual exercised counts
are reported. Arithmetic/resource limitations can also cause native rejection,
which means the candidate was not accepted rather than a counterexample to the
mathematical statement. Calls are synchronous and the playground worker provides
cancellation, using a 16 MiB input ceiling. No hard clock bound is claimed.

## Verification

Host controls replay a committed Thales artifact, reject a forged cofactor,
refuse empty/malformed/deeply nested inputs, enforce byte admission and preserve
the exact large-coefficient cancellation case. Shared Node/Chromium cases check
the same formal contracts; the playground runs the full Thales artifact in its
worker. Out-of-tree mutations ignore the checker verdict or reserialize input
through generic numbers: each must kill exactly one intended test.
