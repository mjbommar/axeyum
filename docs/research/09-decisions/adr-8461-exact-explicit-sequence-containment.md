# ADR-8461: Lower containment over explicit sequence constructors exactly

Status: accepted
Date: 2026-12-12

A sequence expression can consist entirely of unit constructors and
concatenations without declaring a sequence sort. The packed parser
needs a registered element sort and therefore refuses these inputs.
Containment is a contiguous subsequence relation.
[cvc5 sequence contract](https://cvc5.github.io/docs/cvc5-1.4.2/theories/sequences.html)

When the script has no packed sequence sort, recognize `seq.contains`
over two nonempty trees of `seq.unit` and `seq.++` or `seq.concat`.
Accept the cvc5 corpus spelling `str.contains` on the same explicit
sequence trees. Preserve declared operators and macros. Parse every
element with the usual scoped scalar parser. Require a common Bool,
Int or Real sort before drawing a conclusion from lengths.

Reduce containment to equality at each aligned element for each
possible contiguous window. The parser shares parsed elements and
constructs at most 4,096 scalar comparisons. Limit source constructor
visits to 8,192 per tree. There is no fixed-width encoding or range
restriction on these exact scalar elements. Proofs and models use
existing Boolean and scalar arithmetic paths. General sequence values,
different element sorts and sequence-valued elements remain outside
this route.

For all-literal operands, check the same bounded set of windows over
canonical interned scalar constants. Equal values have equal IDs for
Booleans, narrow and wide integers, and reduced rational values. Emit
a Boolean constant so the direct clausal path can check the original
query after parsing. Symbolic comparisons still use typed equality.

In the packed route, require the exact declared element sort before
applying `seq.unit`'s carrier conversion. A Bool and a one-bit BV, or
an Int and a 16-bit BV, can share a representation width while retaining
different source sorts. Accepting a same-width value from the wrong
sort would let that representation pass as a typed sequence element.

Inferring a whole-script sequence sort from a local constructor would
broaden width-based aliasing to unrelated terms. Keeping explicit
constructors in the shared application parser preserves their local
semantics while avoiding a second runtime sequence representation.
