# ADR-8460: Lower the bvite source extension to typed core terms

Status: accepted
Date: 2026-12-12

Ten fixed QF_BV corpus inputs use the cvc5 bit-vector conditional. Its
guard is one bit and its two value operands are bit vectors of the
same sort. The previous diagnostic substituted standard syntax before
running the solver. This left the original input unadmitted.
[cvc5 operator contract](https://cvc5.github.io/docs/latest/api/cpp/enums/kind.html#_CPPv4N4cvc54Kind13BITVECTOR_ITEE)

Lower `(bvite g x y)` in the shared application parser to
`(ite (= g #b1) x y)`. Check arity and bit-vector sorts at admission.
The existing typed conditional checks exact branch sort equality.
An active function declaration of the same name keeps its declared
signature. Scoped assertions and assumptions use the same application
boundary. The writer emits the standard spelling for lowered expressions.

The lowering adds one guard equality and shares each parsed operand.
It introduces no independent decision procedure or IR operator.
SAT models replay over the lowered meaning of each original assertion.
For UNSAT, existing BV lowering and independent proof replay apply
to the same typed roots. Benchmark joins retain the untouched input
hash, including when a proof carries canonicalized expressions or
clauses. A hash records source identity separately from proof checking.

Keeping the prior diagnostic substitution would test only generated
inputs. Adding a dedicated IR operation would require separate
evaluation, lowering and evidence contracts for the same conditional
semantics.
