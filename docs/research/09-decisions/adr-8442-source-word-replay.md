# ADR-8442: Check source-only word assignments separately from flat SAT models

Status: accepted
Date: 2026-12-12

## Context

The [solver feedback review](../08-planning/research-questions.md#solver-trace-feedback)
found seven SAT inputs for which the source route returned concrete words
and no flat model. Their packed assertion lists cannot validate the source
witness. Four use regex membership, outside the bounded witness probe's
evaluator. Treating its boolean failure as a rejected model would confound
a missing operator with a counterexample.

## Decision

`SmtLibSolved::replay_source_words` borrows the returned SAT assignment and
reads the internal `!weq!` symbols for every declared string in the saved
source problem. It never synthesizes missing values. Require sequences of
18-bit elements in the SMT-LIB alphabet. Use
`SourceStringSatProblem::check_word_bindings` to check the stored active
source assertions as a conjunction. Check equality, containment and
ground membership, with optional negations. Terms can be variables,
literals or concatenations. Check regex membership by position reachability
through the reference matcher. The literal decoder and regex translation
are shared with search. This is a second evaluation with that shared trust
boundary. It cannot establish independent parser correctness.

Limit the checker to 32 string variables, no declared integers, 128 code
points per word or concatenation, 128 syntax nodes and 128 literal token
bytes across assertions, and numeric regex indices through 64. Limit
lookups before copying sequence values. The bounds constrain the diagnostic
cost of copying, regex translation, recursive matching and nullable loops.
They are conservative admission limits for the measured fragment.
An out-of-scope input, missing value or unsupported expression yields
`None`. Only full evaluation gives a pass or rejection. An earlier false
assertion cannot hide an unsupported later one.

## Evidence

The regression fixtures in `source_word_witnesses_are_checked_against_the_original_query`
exercise seven original SAT assignments, seven changed bindings and seven
wrong-width bindings. The parser controls include excessive repetition,
oversized input, missing and extra bindings and an unsupported expression
after a mismatch. The paired-run reader checks evidence kind, presence,
time, agreement and the worker exit separately.

## Alternatives

An empty flat assertion list accepts every assignment. Packing every witness
can truncate long words or large characters. A second solver run can
produce a different witness. Extending the candidate generator's evaluator
would change the search population and per-candidate cost.

## Consequences

Only missing-flat SAT cases attempt word replay in `route_pairs`. The new
archive marker `source_words: true` requires explicit result and timing
fields in every row, both null when unattempted. Historic archives keep
their original fields. Source-only replay contributes its own coverage
count. It confers no preference, training approval, UNSAT evidence or
new solver capability.
