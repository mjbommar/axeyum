# ADR-8451: Reject lexical capture in named subterms

Status: accepted
Date: 2026-12-12

## Context

A subterm annotated inside a let or quantifier could export an enclosing
variable into the script's named-term table. After substitution a let
variable might already look like a ground constant. Checking the
lowered term would therefore miss the invalid source dependency.
[SMT-LIB 2.7, page 59](https://smt-lib.org/papers/smt-lib-reference-v2.7-r2025-07-07.pdf#page=59)
requires the subterm to be closed.

## Decision

Record the number of enclosing named annotations beside each local
term. At lookup reject any local bound at a different annotation depth.
Bindings inside a sibling annotation leave scope before its registration,
so equal depth is sufficient. A binding introduced inside the annotated
term is legal. Parallel let values still evaluate
in the old environment. Macro actuals evaluate at the caller and a
fresh environment holds the formals at level zero. Expanding a macro
cannot smuggle a parameter out through a name in its body. Discard
an optional trigger that would reference an outer local across a named
boundary. Script declarations are outside this lexical table.

## Alternatives and consequences

Scanning the entire subtree at every annotation would revisit nested
terms and require another implementation of lexical shadowing. The
iterative reader already knows which binder owns a reference. The
first version stored a machine-word level and a stack of boundaries.
The compact version uses a checked u32 nesting count and no separate
annotation stack. A counter overflow declines the input. The number of enclosing scopes does not
affect the lookup count. This checks evaluated terms. It does not
validate unexpanded macro bodies, guarantee source-only fallback
coverage, or retire ordinary declarations after a pop.
