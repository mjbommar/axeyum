# ADR-8447: Confirm bounded string cores after each deletion

Status: accepted
Date: 2026-12-12

## Context

A string query asserted three named formulas. The first fixed a string
to a one-character literal, the second fixed it to a two-character
literal and the third required length above 100. Axeyum correctly
refuted the conjunction. Deletion over the packed formula reported the
third label alone. A 101-character model satisfies that constraint.
Checking only the original conjunction cannot certify the returned core.

[SMT-LIB 2.7, section 4.2.7](https://smt-lib.org/papers/smt-lib-reference-v2.7-r2025-07-07.pdf#page=74)
also separates support from labels. Unnamed assertions and current
assumptions stay in the background. A proof request requires the last
check to have used no assumptions.

## Decision

When the string gate is active, require the unbounded relaxation to
refute the whole selection, each proposed smaller selection and the
final selection. Use the unknown seed of `StringGate::confirm` so a
packed refutation cannot suffice. Reuse one trial buffer. Share a
deadline across trials, check cancellation, and decline on an expired
budget. Unknown trials retain their assertion. The ordinary core path
continues to use the generic deletion algorithm.

Only session output projects onto named labels. The typed core accessor
keeps its documented synthetic indices for unnamed entries. Refuse proof
retrieval after nonempty assumptions before consulting any emitter.
A subsequent plain or empty-assumption check can establish eligibility
again. Apply position checks to explicit typed proof and core requests.

## Alternatives

Publishing the full set of labels after every bounded refutation loses
useful reduction. Rechecking only the final packed subset would detect
the bad answer but could miss an alternative core supported by the
unbounded checks.

## Consequences

The string abstraction is incomplete. Some UNSAT queries can still lack
a reportable core. An inconclusive deletion can leave redundant elements.
The abstraction and its side facts remain trusted for this path. A core
does not constitute an independently checked proof. The cooperative
deadline gates trials and return, but individual subsolves inside one
confirmation can still overrun the remaining time.
