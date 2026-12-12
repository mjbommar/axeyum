# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**WIP, 2026-12-12.** Full migration across all27 provider roles remains active.
Active: wasm-topdown-implementation-2026-12-11. Stable validation checkout:
wasm-fp-arithmetic-ops-2026-12-11; update only after all frame jobs close.

FP-to-Real a486:FP81/binding317/Clippy PASS. Both portable profiles29529
Node/Chromium and430 UI PASS; independent2449 product/33 runtime source,
artifact, stage-log and local release package consistency audit PASS. Controls
completed; independent control audit pending. ADR6140/6240.

Remainder cf70 both29609 Node/Chromium+430 UI and independent source/artifact
audit PASS; native FP84/binding320/Clippy and parity control PASS. ADR6340/6440/6540.

Min/max9027 both29711 Node/Chromium+430 UI PASS; independent2484 selected
product/35 runtime/artifact/log/package audit PASS. Native FP86/binding323/Clippy
PASS. Sequence5459 full153 IR/Clippy PASS; two removed reservations eachkill1,
independent exact-edit/population audit PASS.
Typed strings (ADR6840):exact code points,balanced literals,concat,length,
variables,assigned/model replay. Current IR154 and binding327 PASS; IR/solver/
WASM all-target Clippy PASS. Native search found a Seq panic in optional encoding
cost measurement; canonical sort preflight fixes it (ADR6940), focused1 PASS.
Full solver/frontier14012 running; frontdoor/workspace gates remain required.
Shared148 string runtime assertions syntax PASS; prospective29859/430.
Committed cdc36734c; frozen validation debug16171 and isolated cost control
88565 running. Source2486/runtime36 authority fixed at prospective29859/430.
Portable execution, broader gates and control audit pending.


Earlier scalar/function/model and FP portable frames are recorded in lane notes.
Finite tests do not establish universal coverage.

Merge hygiene available checks PASS; shape-duplicates/kernel projection
unavailable, pinned inventory has no subject. Frozen aac full solver2011 PASS,
kernel2654 PASS/1ignored. Workspace terminalFAIL:solver2010 pass/1 timeout-budget
failure. Later frontdoor/frontier/ledger stages not run. Main ledger replay
failed; three timeouts unresolved. Historical gates do not validate current code.
Final-source aggregate gates remain incomplete.

Next: strings portable/solver gates; remaining sorts, rewrites/lifting,
kernel/CAS/consumers and integration. No push/deployment/full parity/coverage-
percent claim. Resource accounts are logical, not hard heap/time guarantees.
[Evidence](../notes/wasm-topdown.md).
