# Direct abelianness WASM extension

Developed in /var/tmp/axeyum-wasm-group-abelian to preserve main's long-running
native dependency and workspace source frames. Native source frame
cdd5fb33d9a26bed02b41b9d53cdd498b42792375ebaa7e43929830e7d3473d6
passes7 focused tests, all-target CAS Clippy,6 mutations each kill1 and full CAS
2202/0/11 across2213 actual binary-listed test names. Binary SHA256
723e2ac04a57024aad179d73c1e010e404ff02774ff6bf0e45af862cd66c922b.
Audit prefix /var/tmp/axeyum-wasm-group-abelian-cas-current.

WASM operation/claim abelianness preserves explicit degree, ordered original
generators and duplicates. Nonabelian result carries two u32 witness indices;
abelian result rechecks all pairs. Native comparison uses no product allocations
or BSGS/order construction. Source digest uses kind abelianness and null unused
subject/point. Produced wire receipt is decoded and replayed under the same
native lifetime budget before publication. Codec payload admission is cumulative.
Existing v1 receipt variants retain their formats.

Three new host tests cover both conclusions, valid receipt replay, exact source
binding, dimensions, large actions and resource refusal before publication or
imported replay. Shared runtime adds72 checks (7364 expected), playground adds
2 examples and10 checks (164 expected). No actual new WASM test pass claimed yet.
Host/Clippy/debug+release target+Node supervisor2555729/tool27537, script/log
/var/tmp/axeyum-wasm-abelian-bridge-validation.{py,log}. Two isolated wire replay
controls are queued under2556389/tool71967, prefix
/var/tmp/axeyum-wasm-abelian-wire-mutations. Native supervisor2541180 completed.
Use separate artifact/browser paths so main's validated playground release is
preserved. Main native/kernel frame is not evidence for this changed CAS branch.


## Host and isolated browser queue checkpoint

All152 WASM host tests pass, including3 new direct abelianness cases. Log
/var/tmp/axeyum-wasm-abelian-host.log. Host all-target Clippy running; actual
WASM target/Node gates follow in supervisor2555729/tool27537. Native source
still matches the full CAS frame above; no Rust edits since bridge commit.
Browser supervisor2559753/tool63928 waits for actual debug Node7364 success,
then checks Chromium7364 and playground164 for debug, waits target completion,
and checks both for release. Script/log /var/tmp/axeyum-wasm-abelian-browser.
It hashes source files, JS/HTML test/UI inputs, and generated JS/WASM artifacts
before/after each profile; copies packages only into the isolated worktree.
Separate local HTTP server localhost8766/tool30660; main package/8765 preserved.
Browser results remain pending. Wire mutation supervisor2556389 still waits.

New note was initially invisible to gen-plan before it was tracked, leaving
CATALOG stale. Regenerated after commit; gen-plan --check and check-links now
pass. Commit the generated CATALOG correction with this checkpoint.


Host all-target Clippy completed exit0 (2m32s). Actual debug WASM build also
completed; debug target Clippy is live. Node/browser results remain pending;
no source or test-input changes during the source-bound target build. Main
workspace and kernel gates still run, so no integration occurred. Branch plan
and repository link checks pass following the catalog correction.
