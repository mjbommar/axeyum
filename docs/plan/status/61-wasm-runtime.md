# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-09; CON consumer work, user-directed).**
Broad solver/session/optimization, CAS and evidence routes exposed. Current
checkpoint ecb6e5c6a adds CNF derivation and source-aware proof admission.
Full scope and historical gates in [notes](../notes/wasm-runtime.md).

Validated ADR3400: Boolean native lifetime derived-addition/literal quotas, charged
before permanent allocation; no deletion/solve refunds. Sink refusal resets the
incomplete retained trail while preserving valid learned clauses/heuristics.
Native storage counters distinguish live clauses, physical tombstones and
admitted additions. Target checks include ID/table/vector capacity and duplicate
watches. WASM selects bounded warm search and publishes counters/typed declines.
A shared bounded source-aware recorder now covers cold session proofs AND
one-shot CNF production; one-shot proof limits previously checked only afterward.
Adds source-literal and target-variable admission to the one-shot route.
SAT/UNSAT retain original-source checks and independent DRAT replay.
Current-source workspace independently audited:6027/0/15 across25 populations,
including nativeCNF652 and WASM128. Full solver2010 and frontier12 pass with
actual --list/binary/source audits. Frontier comparable, not ratchetable.
Debug/release WASM build/target Clippy, Node/Chromium7037 each and playground119
pass; current native/WASM all-target Clippy passes. Native11/shared proof5/
replay3/session9 mutations each kill exactly1 test (baselines4/4/4/14).
The local playground retains the final release artifact. Logs and audits prefix
/var/tmp/axeyum-wasm-derived-cnf-. This increment is complete; broader goal is not.
No performance claim. Conflict observation can include a final refused event;
derivation quotas count admitted additions and do not overshoot.

Wide-statistics native dependency gate2095917/tool20487 remains RUNNING, prefix
/var/tmp/axeyum-wasm-kernel-wide-statistics-bound; isolated target
/var/tmp/axeyum-kernel-wide-statistics-target. Source
 a8d4307d1ae4082bc9e9ed66100874cd9cef97f7bf9cfa04963bb1592750d93a.
Binaryda64617eadd00b1230682c645ea759085c5334df2070d1dcd5e03434715061cf.
Last independent audit79 batches/2528 of2655 names,2527/0/1; actual --list, every
completed log/name and hashes match. Full auditor tool97308 waits for terminal
exit0 and exact coverage. Preserve ONE40G runtime + at most two8G jobs (56G sum).
NO native kernel/CAS/IR/arith or manifest edits until completion. CNF is outside
that dependency frame; do not restart/duplicate the gate on observation timeout.

Next: standalone CNF evidence request/proof-volume admission, then remaining
checker/elimination/cloning/pool/group/wide-symbolic-statistics resource routes.
Broader WASM goal remains active.
