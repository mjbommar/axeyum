# ADR-2500: WASM number-theory receipts use native checkers

Status: accepted
Date: 2026-12-08

## Decision

Add a structured number_theory CAS domain exposing native producer/checker
pairs for primality, compositeness, prime factorization of absolute value, and
general CRT. Reuse ntheory_certify's certificate distinctions: recursive Pratt
witnesses, nontrivial composite divisors, complete factorization plus prime
receipts, and separate CRT solution/inconsistency variants. Every integer is an
i128 decimal string; exponents and conflict indices are u32 JSON integers.

A producer returns certified only after native independent replay. Failure to
produce a receipt is unknown, never an opposite mathematical verdict. A stored
receipt is checked against the explicit original integer or congruence list;
wrong statements, incomplete factors and forged directions fail native replay.
Factorization explicitly certifies |n|; the response retains signed input and
unit. CRT carries the least common multiple and canonical solution, or a pair
of conflicting indices. Both directions have separate wire variants.

Evidence remains cas-internal, with no Kernel::add_declaration claim. No new
arithmetic, native oracle or dependency is added. The foundational DAG's
representation/evidence obligations use the existing exact integer semantics,
strict wire conversion, and independently callable replay. The prerequisite
CRT signed-residue checker repair landed765d58da1 before this route was added.

## Admission and resources

Bound integer-producer magnitude (default1000000000), CRT residue count
(default256), certificate nodes plus factor/child slots (default4096), and
conversion depth (default64). Limits and input fields are strict. Depth settings
above128 decline; serde's JSON recursion limit also applies. Certificate factors
must have bases>=2 and exponents1..128 before native replay, avoiding native
per-exponent work on forged base0/1 inputs. Larger powers cannot represent a
valid prime factorization within the i128 subject domain.

Magnitude admission applies to integer producers only, not stored checkers or
CRT moduli/residues. Native Pollard factorization and witness search have no
caller work/deadline parameter. Explicitly advertise that these controls do not
bound total work, JSON allocation, heap or time. Cancellation terminates the
worker. Output admission may decline after native production. Never replace a
native decline with a primality/compositeness or inconsistency claim.

## Validation

Round-trip all four receipt families. Independently enumerate small primality,
factorization and CRT questions in JavaScript, preserving units and complete
prime witnesses. Include empty CRT, zero/negative moduli, compatible shared
moduli, inconsistent pairs, i128 extreme residues, leastness forgeries, wrong
subjects, missing factors, invalid prime powers and admission boundaries.
Delete stored CRT replay in a snapshot; exactly its dedicated forgery test must
die. Execute shared cases in real Node and Chromium, debug and optimized WASM.
