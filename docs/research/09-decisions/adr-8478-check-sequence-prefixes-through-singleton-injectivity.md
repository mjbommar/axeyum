# ADR-8478: Check sequence prefixes through singleton injectivity

Status: accepted
Date: 2026-12-13

Index-summary: Replay a negated sequence prefix contradicted by a prefix between explicit singletons.

If `(seq.unit a)` is a prefix of `(seq.unit b)`, both sequences
have length one, so their elements are equal. For sequence-valued
elements, equality implies a prefix in either direction. A positive
suffix relation from the singleton `true` to the singleton Boolean
prefix proposition also establishes that proposition.

The typed source witness cites a positive singleton-prefix premise
and a negated prefix of its two elements. It checks both ranks and
element sorts from the source declarations, including nested
sequences with String elements. It recognizes a direct negation and
a Boolean if-then-else with the false and true branches in that order.
Discovery bounds candidate comparisons, and replay checks the two
cited premises without a fixed-width sequence encoding.
