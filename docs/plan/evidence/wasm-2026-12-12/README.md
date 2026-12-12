# WASM handoff evidence — 2026-12-12

These are retained results for the [WASM roadmap](../../notes/wasm-roadmap-2026-12-12.md).
[The manifest](manifest.json) hashes every copied result. The typed-array audit
and source manifest name `d3cb28ac9`; both actual profiles passed30,383 Node and
Chromium checks plus430 UI checks each. The compound-equality before/native/
Clippy logs concern the later implementation `d50c8f5f2`:1positive/3failures
before repair,then325passing IR tests,Clippy and Rust1.88 WASM target checking. These scopes are distinct.

Audit/receipt filenames retain their original version. Absolute paths in them
refer to this host's retained artifacts and logs; raw WASM and generated local
packages are not committed here. The relative source manifest supports matching
inputs to the named Git revision. The record is finite regression evidence,
not complete native coverage or a full workspace/aggregate pass.

Admitted-array and native-array control summaries cover six and seven guards,
respectively. The newer typed-array and compound control runs were pending at
handoff; they are not represented as completed audits in this bundle.
