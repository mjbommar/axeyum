# ADR-0029: SMT-LIB string front-end over the bounded-string BV lowering

Status: accepted (equality slice implemented 2026-06-14; full str.* front end deferred)
Index-summary: SMT-LIB string front-end over the bounded-string BV lowering (equality slice done; full str.* deferred)
Index-status: accepted
Date: 2026-06-14

## Context

The bounded-string theory (`axeyum-solver`'s `strings::BoundedString`, ADR-0025)
is now broad and well-tested: `str.len`/`=`/`++`/`at`/`substr`/`contains`/
`prefixof`/`suffixof`/`indexof`/`replace`/`replace_all`/`<`/`<=`/`to_int`/
`from_int`/`is_digit` and regex membership `str.in_re` (NFA-compiled). But it is
reachable **only through its Rust API** — the SMT-LIB text front door
(`solve_smtlib`, ADR-0018) has no `String` sort, no `"..."` literal lexing, and
no `str.*` dispatch. So real QF_S benchmarks cannot be fed as text, which is the
primary way the stack is exercised against Z3/cvc5 for parity.

The obstacle is structural, not algorithmic. The parser's every expression
builder returns `Result<TermId, SmtError>` — a single term handle. A
*string-valued* expression is not one term: `BoundedString` represents a string
as a `StrTerm { len, content }` **pair** of bit-vector terms (ADR-0025, no IR
`Sort::String`). String-producing operators (`str.++`, `str.substr`,
`str.replace`, `str.at`-as-string) compose, so a string subexpression can be an
arbitrary tree, not just a leaf. Threading that through requires the parser's
result type to carry both shapes. This is new public surface and a parser-wide
change, so it is decided here rather than in code.

Closes the "strings reachable from SMT-LIB text" half of ADR-0025's deferred
work; the unbounded string theory remains separate future work.

## Decision

**Wire strings into the SMT-LIB parser over the existing `BoundedString`
lowering, with no new IR sort.** Concretely:

- The parser gains a result type `Parsed = Term(TermId) | Str(StrTerm)` for
  expression translation; existing call sites that require a `TermId` (Bool/BV/
  Int/Real/FP contexts) reject a `Str` with a sort error, and the new `str.*`
  handlers accept/produce `Str`.
- A single `BoundedString` instance with a fixed `max_len` (default 16 — the
  ADR-0025 cap that keeps `content` within the 128-bit BV cap; overridable via a
  parser option / `set-option`) backs every string in a script. `String`-sorted
  `declare-fun`/`declare-const` allocate a fresh `StrTerm` (and assert its
  well-formedness, `len ≤ max_len`, as a side constraint).
- `"..."` string literals lex to constant `StrTerm`s; `str.*` operators and the
  `re.*` regex constructors dispatch to the matching `BoundedString`/`Regex`
  methods. Operators whose result exceeds the bound (a literal longer than
  `max_len`, a `++` that could overflow) are a clean `Unsupported`, never a
  silent truncation.
- **Model extraction**: a `sat` model's `StrTerm` (the lifted `len`/`content` BV
  values) is decoded back to a Rust `String` for `get-value`/the model, and the
  result stays replay-checkable through the bit-vector path (every `str.*`
  lowered to BV/Bool, so the existing "evaluate the original term against the
  lifted model" check applies unchanged).

The fragment is explicitly the **bounded-model-checking slice** (the shape
CBMC/Kani use): strings up to `max_len` decide soundly; longer ones are
`Unsupported`, never wrong.

## Evidence

- The `BoundedString` solver is already implemented, tested (28 cases incl.
  regex, `to_int`, `replace_all`), and BV-lowered — so this ADR is *plumbing*
  over a proven core, not a new decision procedure. The risk is confined to the
  parser, where a wrong translation surfaces as a parse/sort error or a
  replay-rejected model, not a wrong `sat`/`unsat`.
- The same "front door over a lowering" shape already works for FP
  (`(_ FloatingPoint eb sb)`, `fp.*`) and arrays — strings differ only in
  needing the two-term `StrTerm`, which the `Parsed` enum localizes.

## Alternatives

- **First-class `Sort::String`/`Sort::Seq` in the IR.** The complete approach and
  the prerequisite for *unbounded* strings, but it is the multi-crate `Sort`
  cascade ADR-0022 measured (~18 files) plus a native sequence decision
  procedure. Deferred: the bounded BV front-end lands a usable, sound slice now,
  exactly as bounded LIA/array elimination preceded their fuller procedures.
- **A separate string-only entry point** (not the main `solve_smtlib`). Rejected:
  real benchmarks mix strings with BV/Int constraints, so strings must live in
  the one parser, not a sibling.
- **Keep strings API-only.** Rejected: it blocks text-level QF_S parity testing,
  the whole point of the front door.

## Implementation status

First slice landed 2026-06-14 — the **string-equality fragment**, with a simpler
representation than the `Parsed = Term | Str` plan: a `String` is a single packed
bit-vector (length in the low bits, content above) with a **canonical
well-formedness constraint** (padding bytes forced zero) asserted at
`declare-const`. Because padding is canonical, two equal strings share one bit
pattern, so `=` / `distinct` / `not` over strings decide as plain bit-vector
(in)equality through the existing path — **no operator-dispatch / `Parsed` change
needed for equality**. `parse_sort` recognizes `String`/`Seq`; `"..."` literals
pack to constants. The initial bound was 8 bytes; the 2026-07-25 corpus-driven
follow-up raises declared strings/literals to `STRING_MAX_LEN = 12` and temporary
concatenation results to `STRING_BOUND_CAP = 24`. Over-length terms remain a clean
`Unsupported`. Tested end-to-end through `solve_smtlib`
(`decides_string_equality_sat`/`_unsat`, `decides_string_disequality_sat`).

**Deferred (the `Parsed = Term | Str` refactor still applies):** `str.len`
(returns `Int` — needs a BV→Int bridge), `str.++`/`substr`/`replace` (string
*results*, which compose and need the typed result), `str.contains`/`prefixof`/
`suffixof`/`in_re` (would dispatch to `BoundedString`), `get-value` decoding back
to a string, and a larger/configurable bound. The equality slice proves the
single-packed-BV representation end to end and is useful on its own
(configuration/matching-style string-equality constraints).

## Consequences

- *Easier:* QF_S benchmarks become text-parseable and differentially testable
  against Z3/cvc5 (within the length bound); the broad `BoundedString` surface
  becomes user-visible.
- *Harder / to watch:* the `Parsed` enum touches every parser expression site
  (mechanical but wide); `max_len` is a soundness-relevant knob (too small →
  more `Unsupported`, never wrong); model extraction must round-trip
  `len`/`content` to the exact significant bytes.
- *Revisited when:* unbounded strings are taken on (first-class `Sort::Seq`),
  which would supersede the bound — at which point this front-end becomes the
  fast bounded path under a complete procedure.
- *Unchanged:* no new IR sort; soundness rests on the existing BV path and model
  replay; `Unsupported`/`unknown` stay first-class.

## Follow-up (2026-07-25): correlated fixed-splice bounds

The packed lowering recognizes the exact generated form

`substr(s,0,i) ++ literal ++ substr(s,i+|literal|,len(s)-(i+|literal|))`

and concatenates it directly into the base string's packed bound. Summing the
operands' independent maxima rejects the common one-character case as
`12 + 1 + 12 = 25`, even though its actual length is always at most twelve. For
`L = len(s)` and `j = i + |literal|`, the exact result length is
`min(L,i) + |literal| + max(L-j,0)`. When `j` is within the base bound, this is
at most that bound for all `L`, including the short-string cases where the form
is not equivalent to `str.update`.

On the retained Leetcode residual at the same 250 ms internal budget, this moves
six `findLadders` rows from `unknown` to three replay-checked `sat` and three
bound-independent `unsat`. All six agree with Z3 4.13.3 and retained cvc5 1.3.4;
the exact competition CLI reports 60/71 decisions, 11 unknown, and WRONG=0.

## Follow-up (2026-07-25): 12-byte declared / 24-byte concat window

Three remaining Leetcode QF_SLIA SAT rows had concrete Z3 witnesses of lengths
9, 10, and 11; the 8-byte packed window could not represent any of them. The
front door now uses 12 bytes for declared strings and literals, and permits a
temporary concatenation result through 24 bytes so two full-width operands do
not turn otherwise-supported formulas into parse declines. The packed lowering,
canonical well-formedness constraints, exact-integer model projection, and
original-query replay are unchanged.

At the same 250 ms internal budget, the exact 71-row Leetcode selection moves
64→67 decisions: all three gains are replay-checked SAT, no previous decision is
lost, and WRONG remains zero. The four residual rows are UNSAT and require
content/length or semantic fixed-splice reasoning rather than a larger witness
window.

### Packed sequence access under concatenation

A packed `seq.at` result keeps the operand layout for consumers that expect
the declared packed width. The parser records that this result is empty or
has one element. Reversal can return that term directly. If concatenation
would exceed its existing packed limit, it may use the proven smaller
capacity when sizing the result. It reads the low length bit and extracts
the first element at the original layout's offset. A compact result must
still decode to the same element width. This rule supplies an exact
intermediate bound within the existing encoding, and bounded exhaustion
still passes through the source verdict gate.

### Length of packed sequence concatenations

For a direct `seq.len` of a builtin concatenation, evaluate and validate the
packed operands, then add the decoded length fields as integers. This avoids
constructing packed concatenated contents for a scalar consumer and allows
the sum to exceed the content ceiling. The unbounded length abstraction
uses the sum of the operand abstractions. Bounds on declared operands and
the source verdict gate continue to apply. User-defined heads and consumers
that require concatenated contents follow the existing term parser.

### Suffix of a two-part packed sequence

For a builtin two-part concatenation in the suffix position of
`seq.suffixof`, match the operands against adjacent intervals ending at the
haystack's actual length. Both intervals may be empty. The matcher grows
a shared comparison prefix for each interval start and records where the
left operand can end. This takes quadratic work in the maximum haystack
length and stores one accumulated predicate per split. It validates all
three packed operand widths and avoids an intermediate packed sequence.
The source length abstraction retains the necessary condition that the
sum of the two suffix lengths is at most the haystack length. The
declared operand bounds and the existing verdict gate continue to apply.

### Comparing a packed sequence with a two-part concatenation

Binary equality and distinctness can compare a builtin two-part
concatenation with another packed sequence on either side. A fitting
concatenation uses the existing packed comparison. Otherwise, equality
requires the left part to be a prefix, the right part to be a suffix,
and the sum of their lengths to equal the compared length. The length
sum is widened before addition so it cannot wrap. Binary distinctness
negates this relation. Operand layout bounds and the unbounded verdict
gate continue to apply.

### Comparing a first replacement with its source sequence

When a binary equality or distinctness compares a builtin first
replacement with its own text, the parser can use containment and
pattern equality. If the pattern occurs, the prefix and suffix around
its first occurrence are shared by both sequences. Cancellation makes
the result equal to the original exactly when the pattern equals the
replacement. If no occurrence exists, the original is returned.
Both occurrences of the source identifier are evaluated in order and
must resolve to the same term for this path. The operand bounds and
the unbounded verdict gate still apply. A consumer that needs the
replacement sequence still uses the packed construction and its cap.

### Nonexpanding symbolic sequence replacement

A symbolic `seq.replace_all` can use a replacement packed in at most one
slot. Build the output of each input suffix in reverse order. At a match
starting at the current position, emit the replacement and reuse the
output at the position after the match. Otherwise, emit the current
element and reuse the next position. A zero-length pattern takes the
copy path. Each step consumes at least one input element and emits at
most one, so the original input layout suffices. The scan uses at most
quadratic work in the input capacity and keeps one state per suffix.
Wider symbolic replacements still decline. Ground folding retains its
existing result-cap check.

The parser also recognizes a prefix or suffix formed by the corresponding
operand of a builtin binary sequence concatenation, without constructing
the joined contents. Both references must resolve to the same term and
all the element widths must match. Operand evaluation order, packing
limits and the bounded verdict gate continue to apply.

### Symbolic singleton membership and regex nullability

Direct membership in a symbolic `str.to_re` compares the subject with
the singleton's string value. For a literal empty subject and a composite
regex containing a symbolic singleton, compile the empty-word test into
Boolean operations. Each symbolic singleton contributes an empty-string
test, concatenation and intersection use conjunction, and union uses
disjunction. Complement and difference use the corresponding Boolean
operations. Star and option admit the empty word after validating their
operand, and plus inherits its operand's empty-word test. Closed leaves
and closed indexed subexpressions use the existing compiler.

The parser checks string operands through the normal scoped term stack
and retains the regex depth limit. Packed singleton tests are opaque in
the unbounded relaxation, because the operand may depend on the packing
bound. Composite symbolic matching on a general subject and the regex
replacement consumers need their own encodings.

### Interval matching for composite symbolic regexes

For composite symbolic membership, compute one Boolean predicate per
substring and language subexpression. Singleton predicates compare
length and bytes, concatenation enumerates split points, and Boolean
language operators combine the same intervals. Repetition considers
positive-length steps, with the empty case handled separately. Thus
a nullable repeated expression cannot produce an epsilon cycle.
Membership selects the entry ending at the actual subject length.

The same predicates guide `str.replace_re_all` on a ground subject
with a ground zero- or one-byte replacement. Each step chooses the
shortest nonempty match at the current start or copies one character.
Already-computed suffixes preserve left-to-right, nonoverlapping
replacement. The output cannot grow. The matcher admits up to 24
subject slots and 64 regex nodes and retains the existing depth check.
Indexed symbolic repetition and symbolic ranges are declined. The
bounded verdict gate still applies, and composite membership atoms
remain opaque in the unbounded abstraction.

### Nonexpanding replacements on packed subjects

The interval splice accepts symbolic subjects for regex replace-all
with a ground zero- or one-byte replacement, and for first regex
replacement with an empty replacement. At each input position the
scan guards the candidate end by the actual subject length and gives
the shortest match priority. Replace-all ignores empty intervals and
uses the already-computed replacement result of the later suffix.
First replacement allows empty intervals and uses the untouched
suffix after a match. These cases cannot outgrow the input layout.
Plain symbolic replace-all uses a singleton interval table with the
same nonempty-match rule, including identity on an empty pattern.
Existing concrete folds remain the primary route for ground calls.

### Unbounded length facts for nonexpanding replacement

An admitted nonexpanding interval splice records
`len(result) <= len(input)` in the source length abstraction. Each
replace-all match consumes at least one character and emits at most
one. First replacement emits none. The fact relies on source
semantics and survives removal of packed length bounds.

The independent string-length certifier also preserves the input
length structurally for replace-all with a literal pattern and an
equal-code-point-length literal replacement. For regex replace-all
this rule requires a singleton literal pattern. Its source reader
declines shadowed replacement operators. Certificate replay derives
the linear terms again from the carried source commands.
