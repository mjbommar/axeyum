# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-09; CON consumer work, user-directed).**
Broad pure-Rust solver/session/optimization, structured CAS and evidence routes
are exposed. Statistics82a9e93f3; permutations b06a35bb0; checked CNF e26a5bcb2;
bounded normalization b975185f4; 23 first-class FPS operations a3fd341a8.
Full scope and historical measurements in notes.

Current increment adds sequences: native linear/P-recursive discovery, rational
generating functions and complete stored evidence replay. Direct BigRational
decoding shares FPS admission. Publication binds actual terms/count and
generating-function recipe. Preserve polynomial order/degree/nonvacuity and all
nested identity fields. Receipts explicitly certify supplied finite terms only.
Actual target shape products checked independently of caller-raised work caps.
No native sources/dependencies changed. Host99/all-target clippy pass.
Actual debug/release WASM builds and target Clippy pass. Node/Chromium3196
each, UI100 each in both profiles pass; release playground package matches.
Sequence mutation baseline5 and each of4 deletions kills exactly1 test.
Core FPS baseline6 and each of9 deletions kills exactly1 test.
Current workspace COMPLETED:5981 passed/0 failed/15 ignored across25 Cargo
authority libraries. Completion audit validates exact --list names, summaries,
binary hashes and unchanged source fingerprint
519ac9ee1c15031f607462458d3218149b8433ef07af95b8e5bb02177500e1bd.
Source freeze lifted. All13 sequence/core-FPS mutations kill exactly1 test
each; formatting, syntax, generated indexes and links pass. Receipt prefix
/var/tmp/axeyum-wasm-sequences-.

Prior FPS workspace gate COMPLETED: 5976 passed/0 failed/15 ignored across25
Cargo-authority library binaries. Completion audit validates individual test
names, binary hashes and source fingerprint
bfeeacb2b4de950baff119f3da6647e6e3c9be7a0c4ac5d2c96b0a76ad716d48.
Prefix/var/tmp/axeyum-wasm-fps-bound-workspace. This predates sequence edits.

Full normalization-frame kernel gate COMPLETED: 83 valid batches,2655 authority
names,2654 passed/0 failed/1 ignored. Independent completion audit checks every
name against actual --list, batch ranges, binary hash and native fingerprint
251c6809f5cb6675234367a3a371b3466e71f08e642babdde70194a5e20f08fd.
Prefix/var/tmp/axeyum-wasm-kernel-normalization. The40G reservation is released;
preserve isolated binary/receipts. Kernel remains current while native sources
stay unchanged. No duplicate full kernel run needed for WASM-only edits.

Next: extend FPS analytic, wide statistics/groups and incremental CNF; bound
remaining
rational/group/checker/elimination/cloning/pool routes.
[Measurements](../notes/wasm-runtime.md).
