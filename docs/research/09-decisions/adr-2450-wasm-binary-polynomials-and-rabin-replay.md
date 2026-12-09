# ADR-2450: WASM binary polynomials and Rabin replay

Status: accepted
Date: 2026-12-08

## Decision

Add a structured `gf2` CAS domain over existing native `Gf2Poly` and
`Gf2Context`. Polynomial wire values are arrays of u32 exponents. Bit i is the
coefficient of x^i, repeated entries cancel modulo two, and [] denotes zero.
Output exponents are ascending and unique. Addition is XOR; multiplication is
carryless. Division returns quotient and remainder. The zero-divisor case and
irreducibility of zero/constants are explicit unknowns, preserving native
partial contracts rather than inventing a mathematical verdict.

Expose normalization, addition, multiplication, squaring, division, gcd, Rabin
certificate production, and separately callable certificate checking. A receipt
contains the complete native Frobenius chain and distinct-prime Bezout
obligations. Replay first binds its canonical polynomial to the separately
supplied question, then calls the independent native checker. Invalid identities
are invalid, resource declines are unknown, malformed JSON is an error. Producer
success is replayed before returning a positive result. Reducibility reports
are computations, not independently certified factorization receipts.

Evidence is cas-internal exact polynomial identities; this does not create a
kernel theorem or bypass Kernel::add_declaration. The foundational DAG's
representation and evidence obligations are met by the existing polynomial
semantics, explicit wire conversion and independent replay route. No native
oracle, filesystem or additional dependency is introduced.

## Limits

Carry native input/intermediate degree, Frobenius-step and u64 word-work ceilings
through the request. Parse word work from a decimal string. Bound input and
output exponent materialization cumulatively with max_exponents (default100000).
Reject oversized exponents before native polynomial allocation. Limit incoming
Frobenius and Bezout record counts before conversion. The native work ceiling is
per context: certificate production and its independent replay use separate
contexts, so it is not a total request instruction count. These are admission
and approximate arithmetic bounds, not a hard JSON byte, heap or time cap.
Cancellation continues to terminate the containing worker.

## Validation contract

Compare arithmetic and irreducibility on a nonempty exhaustive small-polynomial
population against independent JavaScript BigInt carryless arithmetic and trial
division. Include zero divisors, zero/constants, positive degree-one controls,
reducible squares, malformed inputs, admission boundaries and tampered complete
receipts. Replay returned receipts as separate requests. Delete the binding's
subject guard in a snapshot and require exactly one dedicated host test to die.
Run the shared suite against real Node and Chromium WASM.

Positive replay uses both native checkers: packed Rabin identities and a separate
dense byte-coefficient implementation that shares no packed arithmetic, division,
gcd or producer verdict. `max_coefficient_ops` (decimal string, default
"500000000") bounds the dense checker's work separately; declines include
`phase:"dense_coefficients"`. The result names both `checkers`. Degree settings
above1073741822 decline with `gf2_addressable_degree_limit`, keeping two dense
polynomial degrees plus one representable as a wasm32 vector capacity. This
arithmetic bound does not promise that a requested allocation fits available RAM.
