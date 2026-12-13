# ADR-8469: Check explicit sequence extraction emptiness

Status: accepted
Date: 2026-12-13

Index-summary: Lower comparisons between an explicit extract and a typed empty sequence through the source length rule.

The vendored `seq-eval-extract` case compares an explicit integer
sequence extraction against a typed empty sequence. The cvc5 argument
`-1` is a signed numeral token. The standard spelling is `(- 1)`.

Compare the length of the explicit sequence extraction with zero. An
extraction is empty if the requested length is nonpositive, the start
is negative, or the start is at or beyond the source length. For a
positive length at an in-bounds start it contains at least one element.
Both equality polarities follow from the same condition.

Evaluate and type-check the atomic elements of each singleton before
returning the comparison result. The explicit concatenation traversal
uses the existing constructor limit. Resolve numeral parameters only
where their spelling is unbound and honor either signed spelling here.
The normal parser continues to handle identifiers with that spelling.
The source rule writes a Boolean result without imposing packed bounds
on the literal values or the sequence's length. Fresh evidence replay
recomputes the same typed comparison from the original commands.
