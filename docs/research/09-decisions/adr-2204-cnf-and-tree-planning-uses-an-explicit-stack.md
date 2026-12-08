# ADR-2204: CNF AND-tree planning uses an explicit stack

Status: accepted
Date: 2026-12-08

## Finding

A real WASM query with 8,192-bit multiplication and additional unsigned bounds
trapped with Maximum call stack size exceeded. Its stack repeatedly named
axeyum_cnf::collect_private_and_leaf. The sparse CNF planner recursively walked
private AND trees whose depth is driven by circuit width, not Rust source size.
The browser has a substantially smaller call stack than the native hosts.

## Decision

Replace that recursive descent with an explicit Vec of pending literals.
Push right then left to preserve the previous left-before-right traversal,
helper-node order, leaf order and emitted CNF determinism. Keep every special
parity/not-AND case and every sharing/skipped-node condition unchanged. This
changes storage for traversal, not the encoding or model/proof boundary.

## Validation

Encode a 20,000-deep private AND tree in the CNF unit suite and check that it
still yields one input binding and one unit clause per leaf. Preserve the
existing CNF encoder tests and execute the original bounded wide query in real
WASM. Re-run the shared browser/Node cases after rebuilding the bundle.
Other recursive planner helpers remain an audit item; this ADR does not claim
all possible circuit shapes have been shown stack-safe.
