# ADR-2850: WASM polynomial normalization has explicit native admission

Status: accepted
Date: 2026-12-09

## Context

The polynomial normalizer's bounded-coefficient path has no work budget. A
product of distinct (x_i+1) factors can grow exponentially without overflowing
any coefficient. BigRatFunc fallback budgets do not protect that earlier path.
A naive terms^exponent estimate would also block ordinary (x+y)^100, whose
canonical result has101 terms. Ambient limits on unrelated callers could turn
previously infallible assumptions into panics or change their decline behavior.

## Decision

Add normalize_with_limits with explicit PolynomialLimits and a native outcome
separating normalized polynomials, original native declines and configured
limits. It orchestrates the same private constructors/add/mul/neg operations;
repeated squaring uses those native products. No coefficient arithmetic is
duplicated. Original normalize and its other callers remain unchanged. There
is no ambient budget or placeholder polynomial on failure.

Native defaults:100000 AST nodes, depth128 (root0),65536 terms in each completed
polynomial,1048576 term-work units and67108864 nominal clone bytes. Constructor
terms, addition key visits and multiplication pairs consume work. Payload is
64 per monomial plus64 and UTF8 name bytes per variable-power key. Constructors
and operation work/payload are admitted before native calls. Term counts are
checked on completed results, not as an instantaneous allocation bound; this
preserves cancellation and low-term binomials. Checked estimates decline on
overflow. Non-polynomial heads keep the native immediate decline; arithmetic
and exponent overflow keep native decline semantics.

WASM symbolic polynomial normalize uses this API. Closed rational normalization
keeps its separately admitted wide evaluator. Reuse max_evaluation_nodes and
add max_polynomial_depth, max_polynomial_terms, max_polynomial_term_work and
max_polynomial_clone_bytes; u64 budgets are decimal strings. Validate profiles
before request decoding. Native limited outcomes become specific unknowns.
This covers that normalize entry point, not every native normalization call in
simplification/equality/calculus/matrices. Rendering, allocator overhead,
persistent pools and other algorithms retain their separate resource work.
No universal heap/CPU or kernel-proof claim is made.

## Validation

Compare admitted results and native declines with original normalization.
Admit (x+y)^100 under101 completed terms, cancellation under one term, and full
u32 variable powers. Use safe six-factor products and low budgets with positive
controls for every admission kind. Preserve unsupported heads and division by
zero, zero/empty cases, and native i128 overflow. Delete each native admission
guard in a snapshot and require one intended test failure; separately replace
the WASM route with unbounded normalize and require its routing test to fail.
Execute actual debug/release Node/Chromium, workspace tests and a fresh kernel
dependency frame. The completed765d58da1 kernel run is prior-frame evidence once
this native CAS dependency changes.
