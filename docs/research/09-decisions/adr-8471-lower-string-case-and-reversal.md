# ADR-8471: Lower string case conversion and reversal

Status: accepted
Date: 2026-12-13

Index-summary: Preserve string length for ASCII case conversion and packed reversal, with source word replay.

The [cvc5 string theory reference](https://cvc5.github.io/docs/cvc5-1.4.2/theories/strings.html)
specifies ASCII-only case conversion and reversal of code-point order.
Implement these extensions in the bounded byte encoding and in the
source word evaluator.

Packed case conversion tests each byte against the selected ASCII letter
interval and toggles bit five only on a match. This preserves the
untouched bytes and canonical zero padding. Packed reversal first
reverses all byte slots and then shifts the padding to the high end in
one variable shift. Both operations preserve the length field and
share the operand's length expression in the unbounded abstraction.
The reversal construction visits each byte once.

The source evaluator uses code points and leaves non-ASCII characters
unchanged in case conversion. The packed byte alphabet still limits
which words can be represented in the packed route. A refutation from
that route remains subject to the existing bounded-string gate.
