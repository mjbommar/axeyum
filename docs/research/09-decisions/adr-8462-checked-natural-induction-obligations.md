# ADR-8462: Check natural induction through source-derived obligations

Status: accepted
Date: 2026-12-13

Index-summary: Rebuild the base and step of guarded natural induction from the source and check two arithmetic DPLL refutations.

The natural induction decision route accepts a single negated integer
universal with a syntactic nonnegative guard. It can establish UNSAT
when the base and successor cases are refuted. An e-graph retry cannot
generally turn that result into a finite instance-set proof.

Add an evidence variant containing two arithmetic DPLL refutations in
base and step order. Both producer and checker reuse the induction
obligation builder. The checker recognizes the negated universal
again, derives the initial and successor cases, instantiates source
hypotheses at the required points, and uses a fresh step symbol.
Neither the premises nor the substitutions are supplied by the
certificate. The ground checker verifies each refutation against the
obligation reconstructed in its own arena.

Search uses private copies so temporary generated terms cannot affect
the next obligation. Timed production uses a speculative budget of at most one second and
at most one third of the evidence time remaining. Both subchecks share that budget, and production verifies
each proof against its unchanged obligation arena. Ground cases outside the arithmetic checker fall
through to the existing evidence and decision routes.

The evidence is an in-tree proof of the guarded induction result. Its
two ground kernels and the induction rule remain part of replay. The
whole variant carries no standalone external proof format. The natural
induction route's base and step can be reconstructed as a separate
Lean integration.
