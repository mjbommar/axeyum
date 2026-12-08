# ADR-2207: WASM calculus certificates carry normalization context

Status: accepted
Date: 2026-12-08

## Context

Native prove_derivative first tests the direct derivative identity, then retries
with radical normalization and the existing half-angle normalization. A returned
ZeroTest can therefore belong to a normalized reference pair. Rechecking every
such witness against only the original spelling would reject supported Gaussian
and Weierstrass integrals; omitting the context would also hide a distinction
made by the producer.

## Decision

Add replay_derivative_certificate, returning an optional DerivativeReplay with
an explicit Direct/Radicals/HalfAngle tag and the exact checked expression pair.
It reconstructs the reference derivative through the fallible API, replays only
the existing equivalence normalizations, and independently invokes
recheck_zero_test. Unknown and unrepresentable reference derivatives return
None. The replay describes the first checked reference family; it does not
claim to describe the producer's search history.

The WASM prove_derivative operation reuses the full native producer. Both that
operation and integration serialize the source, variable, claim, and normalized
reference pair alongside the rechecked witness. A second context check at the
binding's serialization boundary remains. No certificate is promoted merely
because the producer labeled it certified.

The replay trust base includes the native symbolic derivative and the existing
radical/trigonometric equivalence rules. These are CAS rechecked identities;
this API does not add declarations to the Lean kernel or discharge analytic
side conditions through kernel proof terms.

## Controls

Direct, Gaussian radical, and Weierstrass half-angle witnesses must replay with
their actual contexts. Wrong-statement witnesses, unknown claims, and
unrepresentable reference derivatives must fail. Delete the unknown-evidence
guard in an out-of-tree mutation: exactly the unknown-as-evidence test must die.
