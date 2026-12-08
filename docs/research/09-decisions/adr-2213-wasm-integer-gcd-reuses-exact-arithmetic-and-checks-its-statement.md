# ADR-2213: WASM integer GCD reuses exact arithmetic and checks its statement

Status: accepted
Date: 2026-12-08

## Decision

Expose `integer_gcd` through the existing CAS JSON API. Inputs and outputs are
arbitrary-precision decimal strings. Reuse `axeyum_arith::extended_gcd` and its
BezoutCertificate, re-exported from CAS ntheory, rather than create another
Euclidean algorithm or serialize the legacy saturating i128 GCD result.

Before publishing a certified/integer_bezout_rechecked receipt, bind both
certificate inputs to the parsed request and call the existing independent
certificate verifier. Return normalized left/right inputs, non-negative gcd,
and both cofactors. The verifier checks sign, the Bézout identity and common
divisibility, including its explicit zero/zero convention. This is arithmetic
certificate replay, not kernel declaration admission. Malformed integers are
errors; execution is synchronous and worker cancellation remains available.

## Native boundary defects found during review

The existing i128 extended_gcd promised not to overflow but panicked at
MIN / -1. Reproduce the failure before repair. When either input is i128::MIN,
reuse the shared exact producer and convert the bounded coefficients back.
Keep the ordinary-input algorithm and deterministic coefficients unchanged.
For gcd magnitude 2^127, preserve the legacy negative-gcd convention rather
than pretending it is a representable positive i128. The WASM operation uses
the exact producer directly and therefore has no such range restriction.
Correct the legacy gcd documentation: saturation also occurs at MIN/0 and
0/MIN, not only MIN/MIN.

A second negative control contradicted the native primality exactness range.
The implementation tested the first twelve prime bases but quoted the exclusive
bound for thirteen. The composite 318665857834031151167461 equals
399165290221 * 798330580441 and passed that test. Add base41 to match the existing
range contract, expose the exclusive bound as DETERMINISTIC_PRIME_LIMIT, and
correct the claim that no known larger composite passes. At the bound itself,
a passing result is already only probable-prime evidence.

The distinction and values are Sorenson–Webster, Theorem1.1:
[Strong Pseudoprimes to Twelve Prime Bases](https://arxiv.org/html/1509.00864v1).
This does not make primality or factorization beyond that range certified.
Future WASM exposure must carry that distinction explicitly.

## Verification

Native tests reproduce both failures before production edits, then cover signed
minimum-input Bézout identities using BigInt arithmetic and the factored
pseudoprime. Binding tests accept a full 2^127 magnitude and reject forged
cofactors and a valid witness for different inputs. Shared actual WASM cases
independently compute GCD and Bézout identities with JavaScript BigInt over
minimum, zero, signed and 200-digit fixed-seed inputs. Out-of-tree mutation
controls remove the minimum fallback, the thirteenth base, certificate replay,
and request binding; each must kill exactly one intended regression.
