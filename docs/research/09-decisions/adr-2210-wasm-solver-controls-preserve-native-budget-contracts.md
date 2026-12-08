# ADR-2210: WASM solver controls preserve native budget contracts

Status: accepted
Date: 2026-12-08

## Decision

Add `solver_json` with strict `capabilities` and `run` requests. Run selects
`solve`, `session`, `box`, or `lex`, supplies SMT-LIB input, and optionally
supplies typed native configuration. The existing timeout-only functions share
the same response helpers and retain their JSON contracts.

Expose native conflict/resource, memory-estimate, DAG-node, CNF-variable and
CNF-clause budgets; preprocessing/inprocessing, proof and experimental BV
controls; model preference; and eager/demand/range lowering, including all six
range-policy fields. Large integers use unsigned u64 decimal strings to avoid
JavaScript Number rounding. Timeout milliseconds use u32. Range percentages
must be at most 100. Unknown keys, invalid enum values and invalid numeric
encodings fail before native solving. Omitted values inherit native defaults;
omitted/null timeout is unbounded. Zero budgets pass through unchanged.

The response uses schema `axeyum.solver.v1` and carries the effective native
configuration, which can be replayed as a config object. The config field macro
is also the catalog authority for budget/switch names. An exhaustive native
struct pattern and enum matches require review when native controls grow.
Native channel progress hooks are not JSON controls; the retired native_cdcl
switch remains a documented excluded no-op.

## Limits and assurance

Each control retains its native route-specific meaning. Conflict budgets are
not general work counters. Memory MB bounds the portable encoding estimate;
WASM has no Linux RSS probe and this is not a hard heap cap. Timeouts are
cooperative, per query/objective, and do not bound parsing. Model preferences
are heuristics, not minimum-model proofs. Native options may ignore subordinate
switches when their parent feature is disabled.

`prove_unsat` selects the native SAT-BV proof discipline; it does not turn all
solver routes into kernel theorems. Inprocessing retains its existing local
DRAT checks and equisatisfiability accounting. Opting into xor_cdcl_fallback can
use the existing trusted Gaussian UNSAT route; replayed SAT models remain
mandatory. Effective controls and native evidence contracts must accompany any
assurance claim. No new solver rule or proof calculus is introduced here.

## Runtime and verification

Configured requests run in the playground's cancellable worker; the separate
solver timeout input is disabled because budgets are carried in the JSON.
Host and shared Node/Chromium tests include enforced zero node budget, u64::MAX
round-trip, invalid/overflowing fields and range percentages, every lowering
mode and Boolean control, each model preference, session values, and both
optimization modes. Effective-config replay is a runtime control.
