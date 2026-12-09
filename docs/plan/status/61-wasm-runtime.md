# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-09; CON consumer work, user-directed).**
Broad pure-Rust solver/session/optimization, structured CAS and evidence routes
are exposed. Bounded polynomial normalization landed b975185f4. Full remaining
scope and source audit are in notes.

Current increment adds solve_cnf_json: native DIMACS/CDCL search, independently
rechecked total assignments or returned DRAT proofs, exact source/proof digests,
strict effective admission profiles and dedicated worker playground mode.
No native source/dependency changes. Proof-step admission follows production;
conflict limits are not propagation/time/heap caps. Rational normalization and
eager simplification still need explicit native budgets; a polynomial preflight
would neither bound their full paths nor preserve accounting.

Host79 and all-target clippy pass. Actual WASM debug/release builds and target
clippy pass; Node/Chromium1836 each and UI88 each pass in both profiles. Runtime
independently truth-enumerates64 clause subsets and replays every model/proof.
Checker mutation baseline3 passes; removing complete-proof acceptance kills
exactly1 negative test. Current release workspace excluding kernel5961 passed/
0 failed/15 ignored,25 library binaries (21 nonempty/4 zero-library populations),
including CAS2161,solver2010,WASM79. Registry1288 signatures (151 certified-
signature/111 checker/1026 other), not kernel or browser proof coverage.
Formatting, JS syntax, ADR index and links pass. Release web13,774,117 bytes;
deterministic gzip4,028,777 bytes; SHA256
55da56c56f59954077048257641aa166dbef2f19162d7ffe17247e85e053de18.
Playground package byte-matches release; glue target/wasm-cnf-{debug,release}-
{node,web}.

Fresh normalization-frame kernel supervisor1410676 is live;10 valid batches,
320/2655 authority names covered so far. One40G runtime reserved; do not restart
or overwrite isolated binary. Prefix/var/tmp/axeyum-wasm-kernel-normalization
holds driver, manifest, source hashes, logs and exit receipt only when terminal.
Native source fingerprint251c6809f5cb6675234367a3a371b3466e71f08e642babdde70194a5e20f08fd.
Prior CRT2654 passed/0 failed/1 ignored is PRE-NORMALIZATION historical evidence.

Next: audit fresh kernel completion; extend native rational
normalization accounting, elimination/rendering/clones/persistent pools; expose
incremental CNF/assumptions, groups and remaining useful algebra/analytic APIs.
Scoped admission and linkage do not imply full heap/CPU caps or full coverage.
[Review and measurements](../notes/wasm-runtime.md).
