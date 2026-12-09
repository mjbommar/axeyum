# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-09; CON consumer work, user-directed).**
Broad solver/session/optimization, CAS and evidence routes exposed. Latest
landed analytic APIs412f68e5b; sequence361b6c81e; native factor supportf6eba0df3;
non-pooling machine paths30b5d9691. Full scope in [notes](../notes/wasm-runtime.md).

Current increment: owned warm CNF sessions and JSON batches, persistent clauses,
nested scopes, temporary assumptions, explicit user/selector maps, native trail
and learned-clause reuse. SAT checks encoded and projected models. UNSAT adds a
bounded cold search over active original user clauses plus a checked assumption
subset, then independent DRAT replay; exact proof/query sources and hashes are
returned. ADR3300/API guide/playground preserve assurance and budget boundaries.
Host116/all-target Clippy pass. Debug/release builds/target Clippy pass;
Node/Chromium6976 each and UI111 each, both profiles, pass. Isolated baseline10
passes; all8 guard deletions each kill exactly1 intended test. Workspace25-library
gate/audit pass6000/0/15; source
3f3d225b563afd1d46459de25e17e08fdd3f98040bed14ffb0a85719de82a5d5.
Prefix/var/tmp/axeyum-wasm-cnf-session-. Release15,274,492 bytes/gzip4,396,860;
SHAf8eb58058b09a5266258b92b76238f1974d8bc480076b8c76f496f0963609a74;
playground package matches. Formatting, syntax, indices and links pass.
Current increment gates complete; no benchmark speedup claim.

Native dependency gate FINISHED and independently re-audited:2654 passed/0
failed/1 ignored, all2655 actual --list names across83 batches. Prefix
/var/tmp/axeyum-wasm-kernel-analytic-machine-bound; source
09f4f242811b15fc85474a22389dd2fee132d4b8bd9562012420fe77b5295334;
binaryd53b6934e9a62ed3eca6487eb8742261d2058a07511b53df608a9808016ad384.
Terminal exit0/completion-audit.json verified; prior40G reservation released.
No native changes in current CNF bridge increment; no duplicate kernel run.

Prior analytic gates: host106, Node/Chromium3366 each/debug+release, UI106 each,
8 isolated deletions each kill1; workspace5990/0/15 across25 libraries/source
539276e92345a21c399badb8e4f4a8fec630bd6a64a10def61684c73117ca3f9.
Prior release15,090,943 bytes/gzip4,348,876; detailed provenance in notes.

Next: continue wide statistics/groups and remaining rational/group/
checker/elimination/cloning/pool routes. Broad user goal remains active.
