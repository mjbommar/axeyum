# ADR-2400: WASM rational input reuses native arbitrary precision

Status: accepted
Date: 2026-12-08

## Context

The CAS wire format already returns arbitrary-size decimal rational components,
but its input parser only accepted i128. This prevented large exact scalar and
matrix outputs from being fed back into the same API. Native Rational already
supports arbitrary precision with a deduplicated, append-only promotion pool.

## Decision

Keep the existing tagged AST and decimal-string format. Retain the native i128
fast path; parse wider components through axeyum-arith's existing BigInt and
BigRational types, then call Rational::from_big_rational. The small constructor is wide_new, not
the deliberately declining checked_new. Normalize signs and
gcd exactly, demoting to the small native representation whenever possible.
Reject malformed integers and denominator zero before ratio construction.

Literal promotion can decline at native pool capacity. Preserve this as typed
binding failure, returning status unknown with reason rational_literal_pool_capacity.
Do not misclassify resource exhaustion as invalid mathematical input. Carry the
same typed failure through nested expression and matrix conversion. Existing
parse/validation failures remain errors, without sentinel-string matching.

Expose the native total pool capacity in CAS capabilities. The pool is per
runtime instance, shared across requests and intermediate arithmetic; it is
not a per-call byte or time limit. This change classifies literal admission;
it does not add a general heap cap or intercept every native arithmetic failure.
Cancellation still terminates the worker. The default dependency path remains
pure Rust; add only the existing axeyum-arith dependency edge.

## Validation

Round-trip promoted scalar output and wide evaluation bindings; reconstruct a
matrix identity using wide inverse output. Reduce large numerator/denominator
pairs to small canonical values and compare generated wide fractions against
an independent JavaScript BigInt gcd/sign oracle. Include zero denominators in
both small and wide seed classes. Inject a declining promotion boundary to
verify scalar and matrix resource classification without mutating or filling
the global pool. Run host and real Node/Chromium WASM suites.

## Native arithmetic remains opt-in

ADR-1702 deliberately preserves declining checked arithmetic. Add eval_wide and
rational-constant Matrix::solve_wide/mul_wide routes sharing the existing
evaluator/elimination implementation under an explicit arithmetic policy.
Legacy eval/solve remain bounded. Wide exponentiation uses repeated squaring,
avoiding needless final squaring and linear work at the u32 exponent limit.

The binding opts into wide evaluation, closed rational normalization, matrix
transpose and rational-constant matrix product/solve/inverse. Other native
fragments still assume i128 accessors; reject wide values with explicit unknown
reason wide_rational_outside_native_route before calling those methods. Large
components reducing to small rationals remain usable everywhere. Advertise the
wide route set explicitly. This does not assert that every CAS algorithm has
been widened; the larger runtime capability review remains active.

Preserve the legacy overflow-decline tests and add wide arithmetic/product
reconstruction and singularity controls. Delete the legacy-route admission
guard in a snapshot; exactly the dedicated range-boundary test must fail.
