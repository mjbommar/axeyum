# ADR-8472: Admit regex search from an index

Status: accepted
Date: 2026-12-13

Index-summary: Find the earliest eligible regex match with the existing bounded interval table and certify a source start-bound contradiction.

The [cvc5 string theory reference](https://cvc5.github.io/docs/cvc5-1.4.2/theories/strings.html)
defines `str.indexof_re` as the least matching position at or after the
start index, with `-1` for failure or an invalid start.

Reuse the bounded regex interval table. Filter each possible match by
the actual end of the subject. Fold the eligible starts from right to
left so an earlier match wins. Keep the existing interval constructor
and capacity limits. A match that consumes no bytes may start at the end
of the string. A negative starting index fails even when the regex
accepts the empty word.

An empty-language search returns `-1`. If its subject is a total
`str.replace_re_all` with a closed, supported regex, type-check the
replacement's inputs and validate that regex without constructing the
replacement output. This also avoids imposing the packed result limit
on a value that cannot affect the search.

For literal start positions, expose the necessary disjunction that the
result either equals `-1` or reaches the given start. The source rewrite
certificate separately checks a typed result equality, a nonnegative
lower bound, and an upper bound strictly before that start. It checks
these active conjuncts independently of the match table.
