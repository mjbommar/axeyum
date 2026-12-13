# ADR-8468: Qualify empty sequences from comparison peers

Status: accepted
Date: 2026-12-13

Index-summary: Resolve the cvc5 bare empty sequence in a binary comparison using the peer's source declaration.

The cvc5 regression `issue8148-const-mv` uses the bare identifier
`seq.empty` in an equality with a declared Boolean sequence. The
standard `(as seq.empty (Seq E))` spelling carries its own element sort.

Accept a bare `seq.empty` in a binary equality or distinct comparison
with an identifier that resolves to a declared sequence term. Use the
element width recorded at that term's source declaration. Evaluate the
peer once, construct the same packed constant and zero-length fact as the
qualified form, and use the existing comparison path. Explicit
bindings of `seq.empty` still use ordinary identifier resolution.
The rule does not infer a type from a packed width shared with an
ordinary bit-vector or from the presence of some other sequence sort.

The original empty Boolean sequence has an out-of-bounds access at
index zero. The witness replay checks the empty word and the selected
Boolean value. Both polarities are satisfiable with the corresponding
out-of-bounds interpretation. Existing congruence continues to govern
repeated applications.
