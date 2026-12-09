# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-09; CON consumer work, user-directed).**
Broad solver/session/optimization, CAS and evidence routes exposed. Last commit
5b7b4190b adds bounded wide statistics; prior72d8ce6ac owned warm CNF sessions.
Full scope and historical gates in [notes](../notes/wasm-runtime.md).

Current ADR3400: Boolean native lifetime derived-addition/literal quotas, charged
before permanent allocation; no deletion/solve refunds. Sink refusal resets the
incomplete retained trail while preserving valid learned clauses/heuristics.
Native storage counters distinguish live clauses, physical tombstones and
admitted additions. Target checks include ID/table/vector capacity and duplicate
watches. WASM selects bounded warm search and publishes counters/typed declines.
A shared bounded source-aware recorder now covers cold session proofs AND
one-shot CNF production; one-shot proof limits previously checked only afterward.
Adds source-literal and target-variable admission to the one-shot route.
SAT/UNSAT retain original-source checks and independent DRAT replay.
Host128 and native/WASM all-target Clippy passed; current native mutation
baseline4 tests and all11 deletions each kill exactly1 test. Source-captured
workspace/full-solver/frontier and final target/mutation gates remain running.
Final shared proof5, replay3 and session9 controls pending. Logs use prefix
/var/tmp/axeyum-wasm-derived-cnf-.
No full increment completion or performance claim. Conflict observation counters
can include one final refused event; new derivation quotas do not overshoot.

Wide-statistics native dependency gate2095917/tool20487 remains RUNNING, prefix
/var/tmp/axeyum-wasm-kernel-wide-statistics-bound; isolated target
/var/tmp/axeyum-kernel-wide-statistics-target. Source
 a8d4307d1ae4082bc9e9ed66100874cd9cef97f7bf9cfa04963bb1592750d93a.
Binaryda64617eadd00b1230682c645ea759085c5334df2070d1dcd5e03434715061cf.
Last independent audit71 batches/2272 of2655 names,2271/0/1; actual --list, every
completed log/name and hashes match. Full auditor tool97308 waits for terminal
exit0 and exact coverage. Preserve ONE40G runtime + at most two8G jobs (56G sum).
NO native kernel/CAS/IR/arith or manifest edits until completion. CNF is outside
that dependency frame; do not restart/duplicate the gate on observation timeout.

Next: finish/audit current CNF gates and commit lane state, then address remaining
checker/elimination/cloning/pool/group/wide-symbolic-statistics resource routes.
Broader WASM goal remains active.
