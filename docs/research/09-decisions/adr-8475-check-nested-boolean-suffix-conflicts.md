# ADR-8475: Check nested Boolean suffix conflicts

Status: accepted
Date: 2026-12-13

Index-summary: Refute incompatible singleton suffix requirements on a length-one Boolean sequence before requiring packed nested sorts.

The vendored `nested-const-unsat` script asserts that the same sequence
is a suffix of two singleton words whose nested Boolean leaves differ.
The script also asserts that this common suffix has length one. A
length-one suffix of a singleton equals the whole singleton, and
repeated singleton construction preserves the inequality of the two
Boolean leaves. The length premise is essential because the empty word
is a suffix of both singletons.

Use the existing bounded source rewrite context to validate the full
active query. Track the nesting depth of Boolean sequence sorts and
require both operands of each suffix predicate to have the same sort.
A witness cites the length equality and the two positive suffix
predicates. Replay checks every cited premise against the typed source.

When packing declines, the source fallback may decide this validated
contradiction. It preserves the original session commands and provides
source evidence through the evidence API. Nested Boolean sequence
declarations on this path require the validated refutation. A changed
or missing premise returns to the existing solver admission rules.

Timed ingestion uses the same source fallback as the ordinary parser.
It checks the deadline before trying the fallback and again before
returning the reconstructed session. This lets evidence production
retain the path that produced the source verdict.
