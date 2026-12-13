# ADR-8474: Guard symbolic string code points

Status: accepted
Date: 2026-12-13

Index-summary: Admit representable symbolic code points without treating the Unicode-only window as empty, and lower the decimal observer exactly.

The [SMT-LIB Unicode Strings theory](https://smt-lib.org/theories-UnicodeStrings.shtml)
defines `str.from_code` on all code points through `0x2FFFF`. Valid
points above 255 are outside the current packed alphabet.

Admit a symbolic packed conversion under the disjunction that the code
point fits in one byte or is invalid in the source theory. The packed
result is exactly one byte in the former case and empty in the latter.
Attach the guard to the consuming assertion or temporary assumption
using the existing encoding-guard machinery. A packed refutation
requires source confirmation with the guard removed. Unsupported
contexts retain the existing decline when the guard cannot be scoped.

The decimal observer `str.to_int (str.from_code n)` needs no packed
word. Return `n - 48` for ASCII digits and `-1` otherwise. This
lowering covers valid code points outside the byte alphabet as well.
When a one-slot word is the subject of replacement with a literal
needle, only a one-byte needle can match. The result selects the
replacement or original word with one equality.

The packed digit predicate requires a singleton word and an ASCII digit.
Source witness replay checks this directly on code points and admits
closed regex membership within fixed syntax and word-length limits.
