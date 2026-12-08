# ADR-2211: CNF OR and parity collectors use explicit stacks

Status: accepted
Date: 2026-12-08

## Decision

Finish the adjacent sparse-CNF collector repair begun in ADR-2204 by replacing
the private-OR planning collector, skipped-OR encoding collector, private-XOR
parity collector, and XOR-extraction chain walker with explicit LIFO worklists.
Push right children before left children to preserve the recursive visitation
order, helper-node order, leaf order, and deterministic emitted artifacts.

Every existing privacy/fanout, skip, gate-recognition, inversion and arity test
remains unchanged. OR collection still declines if a leaf has no CNF variable.
Parity inversion is accumulated only for expanded heads; literal leaves retain
their own signs. The extraction walk checks its existing greater-than-three
cutoff before each next item, including its existing fourth-terminal-leaf
behavior. No extra traversal budget, changed gate choice or new lowering rule
is introduced. The private parity helper now returns unit because its old
Option result could only be Some; the outer collector still applies the same
empty/maximum-arity and helper-presence checks.

## Evidence

The 20,000-depth OR test passed under the repository's 16 MiB RUST_MIN_STACK.
With an explicit 256 KiB thread stack, the original implementation aborted with
stack overflow. The same test passes after the repair and checks exact leaf
and helper order for both planning and encoding. This is a constrained native
stack experiment, not a claim that browser stack capacities are identical.
A second 20,000-depth recognized XOR-chain test on the same stack checks honest
arity decline. The previous deep-AND regression remains in the focused suite.
Existing exhaustive small-circuit assignment/lifting tests and the full CNF
suite cover the encoding semantics; real Node/Chromium tests cover the WASM
front doors linked to these routines.

## Audit scope

These four routines are reached by sparse encoding or its XOR hint extraction.
Other recursive code in the crate includes Alethe S-expression parsing,
interpolation expressions, cube-tree checking and combinatorial generators.
Those are distinct APIs with different input/resource contracts; this change
does not claim that every CNF consumer is recursion-free. SAT-model lifting and
the reachable-node traversal already use forward DAG iteration/worklists.
