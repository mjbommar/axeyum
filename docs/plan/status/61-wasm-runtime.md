# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-08; CON consumer work, user-directed).**
Baseline exposed scalar QF_BV only. Expanding to the existing pure-Rust full
SMT-LIB dispatcher and ordered sessions (models, values, cores, checked proofs).
The first full wasm32 check exposed 50 clock/type errors. Target-aware clock
repairs now pass `check -p axeyum-wasm --target wasm32-unknown-unknown`; all
3 binding host tests pass (multi-theory verdicts, session/model/value handling,
error boundaries). Real WASM execution and aggregate regressions are unverified.
Next: execute the Node gate, broaden runtime theory/evidence cases; audit
optimization, CAS and kernel interfaces; update playground and CI. Detailed
remaining requirements: [review](../notes/wasm-runtime.md).
