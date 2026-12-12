# ADR-7140: SMT-LIB term rendering streams into a fallible sink

Status: Accepted
Date: 2026-12-12

## Context

The shared-DAG writer gives multiply referenced applications names, but its
inline renderer retained a formatted String for every visited term. A deep
unshared chain therefore copied and retained every rendered ancestor. A bound
on final output alone would not account for those intermediate strings.

## Decision

Render inline bodies iteratively into a `fmt::Write` sink. Pending fragments
hold term references or fixed punctuation. Emit named child references through
the existing shared-definition map; keep the existing script planning, naming,
ordering and special SMT-LIB spellings. Propagate sink refusal immediately.
The existing String-returning writer uses an infallible String sink.

## Scope and obligations

This is native export preparation, not a new public WASM export route. Numeric
formatting and sort/name formatting still need pre-admission, and whole-script
planning, pending references, output and work still need explicit limits.
Quantifier scope, datatype spelling and namespace review remain independent
semantic obligations. Streaming does not establish universal round-trip support.

Run the SMT-LIB package tests, covering promoted rational values, qualified
empty sequences, nullary functions, arrays, quantifiers and shared DAGs. Add a
deep unshared-chain test that counts emitted bytes and sink calls and verifies
that a small sink allowance refuses before traversing the complete term.
