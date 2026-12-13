# ADR-8473: Lower replacements with a fixed match schedule

Status: accepted
Date: 2026-12-13

Index-summary: Reuse bounded concatenation for known literal matches and replay the whole-word regex self-replacement identity.

The [SMT-LIB Unicode Strings theory](https://smt-lib.org/theories-UnicodeStrings.shtml)
specifies left-to-right nonoverlapping `str.replace_all` and
leftmost-shortest nonempty matches for `str.replace_re_all`.

When the subject and needle are literals, discover the literal match
positions before lowering the replacement. Concatenate untouched
literal segments and copies of the same symbolic replacement term.
Reuse the packed concatenation capacity check. Record output length
as the remaining literal length plus the match count times the
replacement length. The source evaluator independently scans code
points and bounds its output work. An empty needle leaves the subject
unchanged.

If the regex is a singleton of the subject surrounded on both sides by
the universal language, every match contains the whole subject. For a
nonempty subject the only possible match inside it is the entire word.
Replacing it with itself leaves it unchanged. For the empty subject
there is no nonempty match. The parser checks this typed shape before
omitting the packed replacement. The source rewrite checker independently
checks the contradictory comparison with the original subject.
