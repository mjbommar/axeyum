# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-09; user-directed).**
Full scope and historical checkpoints: [notes](../notes/wasm-runtime.md).
Validated5a1cf3881/ADR3450 remains the prior browser release: Node/Chromium7081,
playground124; its earlier kernel frame is historical after native CAS changes.

ADR3500 native group checking now includes complete Schreier closure, original
source inclusion, terminal triviality, relative residual prefixes and ambient
stabilizer membership. Native standalone orbit receipts avoid order construction.
Current native focused93/full CAS2195/0/11 across2206 actual names and all-target
Clippy pass. Existing25 mutations each kill1; standalone orbit5 each kill1 in a
separate successful run (the combined launch exited2 on an unregistered label).
CAS frame20588da0538def3e5ca7f8d37e2505fab4cc486d06243078fa3342dbb6d90258.

Native kernel gate LIVE PID2495603, prefix
/var/tmp/axeyum-wasm-kernel-permgroup-bound. Independently audited448/2655 names,
448/0/0; incomplete. Source2713c681ceddc0427876d7212c5f9eac16d1ad1a6681836d7db3f2a20ea5f6b8.
Native kernel/CAS/IR/arith/manifests/root Cargo remain FROZEN. One40G runtime;
at most two8G cargo jobs concurrently. Do not restart a live gate.

WASM bridge implemented: order/membership/orbit/stabilizer/check, source-bound
versioned codec, shared construction/conversion/replay admission; produced wire
receipts decoded and checked before publication. Host focused13 pass current
source (149 total previously); current target debug/release build/Clippy/Node
and5 isolated WASM replay mutations running (four imported-route guards each
kill1 so far). Debug target build/Clippy and Node/Chromium7292 each PASS; debug
playground154 PASS including worker replay. Release build/Clippy/runtime pending.
No forged certificates or reproduction procedures are constructed.

Queue LIVE PID2517101 (tool61684), prefix /var/tmp/axeyum-wasm-permgroup-:
waits live mutation supervisor2510352, then10 codec mutations, workspace25/audit,
host Clippy and full solver. Target supervisor2510355/tool11740 stays live.
All Rust remains frozen for source-bound target/workspace frames.

Next: inspect current target/mutation jobs, finish full host/workspace gates,
run real Node/Chromium and playground on both profiles, audit exact sources and
artifacts, and commit checkpoint. Update native kernel partial/full evidence.
Other checker/elimination/cloning/pool/wide-symbolic-statistics routes remain.
Broad goal active; no benchmark speedup or completion claim.
