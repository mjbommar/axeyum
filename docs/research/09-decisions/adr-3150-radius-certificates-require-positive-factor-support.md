# ADR-3150: Radius certificates require positive factor support

- Status: accepted
- Date: 2026-12-09

## Context

Reviewing native analytic-series evidence before exposing it through WASM found
a false acceptance in `RadiusCertificate::verify`. The factor-product identity
uses each factor's multiplicity, but the global modulus polynomial includes
every carried factor. A zero-power factor therefore leaves the rational
function unchanged while introducing a spurious singularity into the radius
conclusion.

The review established a false acceptance involving zero-multiplicity factor
data. The pre-fix regression failed, and the positive-multiplicity requirement
closes that acceptance. This is a native analytic certificate defect; it does
not demonstrate a kernel admission defect. These analytic operations have not
yet been exposed through the direct WASM FPS bridge.

## Decision

Require positive multiplicity in `FactorModulusBound::verify`, returning
`AnalyticError::ZeroFactorMultiplicity {factor}` for a zero power. Standalone
factor replay and the enclosing radius checker share this obligation. Do not
silently discard zero-power entries: untrusted evidence must preserve its
claimed factor population, and malformed support must be rejected.

Producer factorization already emits positive multiplicities. The guard makes
the support used by radius inference coincide with the support witnessed by
the product identity. It also applies to nested radius certificates used by
coefficient asymptotics and dominant-pole amplitudes.

## Validation

A focused regression includes valid positive-multiplicity controls and both
standalone and enclosing certificate checks. Analytic tests pass62; isolated
deletion of the new guard kills exactly1 test. Current-source workspace
validation passes5982 with15 ignored across25 audited library binaries. The
refreshed full kernel dependency frame passes2654 with1 ignored across2655
authority names in83 batches; completion audits check actual test lists, binary
hashes and unchanged source fingerprints. Actual WASM runtime validation and
Clippy cover both build profiles. These gates validate the repair; they do not
claim that the broader analytic WASM bridge has already been implemented.
