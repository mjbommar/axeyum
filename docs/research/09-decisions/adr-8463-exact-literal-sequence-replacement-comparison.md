
# ADR-8463: Compare literal sequence replacements without packing

Status: accepted
Date: 2026-12-13

Index-summary: Evaluate explicit literal seq.replace_all equality and disequality as exact scalar sequence comparisons.

The word solver decided the original `seq-eval-replace-all` contradiction.
Its bounded arena did not carry a faithful source certificate. A comparison
over explicit scalar literals can be lowered exactly during parsing and
checked against the original query by the existing evidence front door.

Recognize binary equality or disequality around a `seq.replace_all`
application and an explicit expected sequence. Each operand is a tree
of literal units and concatenations, or a typed empty sequence. The
scalar parser retains exact Bool, Int and Real values. Require one
common element sort across all four operands. Respect declared operators
and scoped bindings.

Consume non-overlapping matches from left to right, with the empty
pattern acting as the identity. Compare each output fragment directly
against the expected sequence. This avoids constructing a potentially
expanded intermediate word. Cap constructor visits per operand at
8,192 and the product of source and pattern lengths at 4,096. Overflow
of an admission cap is a resource decline.

The active assertion receives an ordinary Boolean term. Fresh source
replay repeats the exact lowering and invokes the ordinary evidence
checker. Symbolic replacements, unsupported element sorts and sequence
values outside the explicit forms continue to their existing routes.
