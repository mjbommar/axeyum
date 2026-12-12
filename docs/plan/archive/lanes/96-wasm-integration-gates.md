# Lane: wasm-integration-gates — integrate validated WASM capabilities

<!-- plan-section: lane-status -->

**Historical WASM lane paused (`PAUSED`, wasm-handoff, 2026-12-12).**
Implementation is paused by user request. This file preserves an earlier
component checkpoint;its dated WIP text and gate counts are historical.
[The consolidated roadmap](../../notes/wasm-roadmap-2026-12-12.md) owns current
WASM state and remaining work. Do not infer a final-source pass from this snapshot.

### Historical checkpoint


**WASM expansion integration (`WIP`, 2026-12-11).**
Corrected candidate 0873f7272 is imported into this commit: admitted Smith/Hermite
normal forms, source-bound integral homology and their wire/UI routes, homology
coefficient population guards, and native interval-endpoint canonicalization.
Candidate frame b4589f2e actual debug/release independently PASS:Node8715,
Chromium8715 andUI372 per profile. Complete26-library workspace independently
PASS:8949passed/0failed/16ignored; kernel2654/0/1; CAS2344/0/11; WASM225/0/0.
Explicit fullsolver2010/0/0 and all-target26 libraries/1067 artifact units independently
PASS. Six front-door suites independently PASS:2+48+13+82+13+12=170 tests;
frontier reference artifacts retained outside tracked inputs.
Original copy-guard failures remain retained; two corrected copy probes each
kill1test. Source bridges and two fresh publication/replay controls PASS, with
no claim of a fresh all-native guard run. Exact reviewed code hashes preserved.
Component lanes 88–95,97–99 close in this commit; their notes retain history.
Primary package is still the older bundle until regeneration. Its ignored local
TypeScript declarations omit CnfSession and the two CNF entry points present
in JavaScript; regenerate all binding outputs together. No deployment claim.
Earlier actual aggregate FAILED on 24fact-replay timeouts,2663not-run; later
recipes were not executed. Warm samples do not clear that failure.
Next: static integration checks/commit, regenerate complete primary package,
actual primary Node/Chromium/UI checks, required final-source gates and genuine
full just check. Keep receipts native replay, kernel_admitted:false.
Broader user goal now requires all relevant workspace functionality; lane 100
tracks top-down coverage, including a newly observed search wasm32 clock-type
compile failure. Original candidate remains frozen for that separate check.
[Evidence and remaining work](../../notes/wasm-integration-gates.md).
