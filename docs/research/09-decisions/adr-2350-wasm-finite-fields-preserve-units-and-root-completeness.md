# ADR-2350: WASM finite fields preserve units and root completeness

Status: accepted
Date: 2026-12-08

## Context

The native GF(p) module is a standalone coefficient-vector API absent
from the WASM binding. Its factorization returns monic factors, discarding the
original leading coefficient. Its roots helper returns the empty vector for
both no roots and some native declines, including the zero polynomial.

## Decision

Add a finite_field domain to cas_json using native GF(p) arithmetic, division,
gcd, modular powers, irreducibility and Berlekamp factorization. Coefficients
are constant-first i128 decimal strings, normalized into [0,p) with no trailing
zeros; [] represents zero. Prime and u64 exponent/budget values are strings.
Validate primality within the native deterministic exactness bound; at or above
that bound return unknown, without promoting a probable prime to a field.

Factorization returns the original canonical leading coefficient as unit,
monic factors and multiplicities. Before returning it, check degree bounds,
positive multiplicities, monicity, native Rabin irreducibility and exact product
reconstruction including the unit. These are computed results with native
replay; no Lean kernel theorem or new proof format is claimed.

Compute complete root sets from the rechecked irreducible factorization. Linear
factors contribute their unique roots; higher-degree irreducibles contribute
none. Return sorted distinct decimal-string roots. A zero polynomial instead
returns all_field_elements:true and roots:null, representing the whole field
without enumerating it. Constants have no roots. Never translate a decline into
an empty complete root list. Linear operations work even above u64 when native
primality remains exact; higher-degree Frobenius routes decline past u64.

## Resources and validation

Admit input/output and intermediate convolution coefficient lengths (default4096),
individual Berlekamp square-matrix cells (default1000000), and field elements
for higher-degree splitting (default65536). These do not bound total heap or
wall time. Native partial operations, zero division/modulus, factorization of zero and
irreducibility of zero/constants remain explicit unknown results.
Calls stay synchronous and cancellable by terminating the worker.

Pin normalization, non-monic units, repeated factors, exact large integers,
prime certainty, target/workspace limits and linear roots above u64. Generated
seed classes must include normalized zero divisors and moduli, with positive
controls. Compare root sets to exhaustive independent small-field evaluation.
Delete product binding and irreducibility replay in separate isolated mutations;
each must kill exactly one dedicated forged-factorization test. Execute shared Node and Chromium WASM cases.
