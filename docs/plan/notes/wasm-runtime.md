# WASM runtime expansion review — 2026-12-08

User objective: carefully and comprehensively review and expand axeyum-wasm to
include as much capability as possible within the WASM runtime.

## Baseline evidence

`crates/axeyum-wasm/Cargo.toml` enabled only `qfbv`. The binding manually walked
ScriptCommand assertions and accepted only QF_BV. There were two host tests.
The browser JSON omitted models, values, cores, proofs and multiple queries.
The first `check -p axeyum-solver --features full --target wasm32-unknown-unknown`
failed with 50 errors: missing Duration and mixed std/web-time Instant types.
Several fully-qualified std Instant calls would compile but panic in WASM.

## Implemented increment (focused checks passed)

- Full pure-Rust SMT-LIB front door for the existing single-query export.
- Session JSON with exhaustive response matching, preserving command order,
  scoped queries, assumptions, model/value rendering, cores, checked Alethe
  proofs, assertion inspection, options and echo.
- Target-aware clocks in solver, parser and shared stop/deadline helper.
- Host tests for multi-theory verdicts, metadata independence, session scopes,
  model/value responses and distinction between fatal and command-state errors.
- Real debug WASM built successfully and generated with wasm-bindgen 0.2.123.
  `node scripts/check-wasm-runtime.cjs target/wasm-smoke/axeyum_wasm.js`: 32
  checks passed. Shared cases include symbolic FP and datatype witnesses,
  quantified UF instantiation, nonlinear BV existential witnesses, array
  read-over-write, UF congruence, integer integrality, real intervals, strings,
  partial-operator totality, session outputs and zero-budget unknown.
- The same 32 cases passed in Chromium headless through HTTP with web-target
  glue; page result `{"status":"passed","checks":32}`. Browser executable:
  ms-playwright chromium_headless_shell-1254 (preinstalled). The reproducible
  page is `scripts/check-wasm-runtime-browser.html`, documented in the guide.
- The existing QF_BV smoke ran 3 workloads, 100 warmups plus 1 measured call
  each, successfully. CI now also executes the broader Node gate.
- IR library: 104 tests passed. Initial workspace compilation exposed missing
  Instant imports in IR/parser test modules after the clock repair. Both are
  repaired; the workspace library retry is running, with no pass claimed.
- `check -p axeyum-wasm --target wasm32-unknown-unknown`: passed after repairs
  (two existing target-specific warnings remain).
- `test -p axeyum-wasm --lib`: 3 passed, 0 failed. The first run exposed the
  native echo response retaining quotes; the expectation now pins that contract.
- `gen-plan.py --check`, `git diff --check`, and Node script syntax: passed.

## Required remaining review and verification

1. Execute generated glue under Node and a browser, including nontrivial UF,
   arithmetic, arrays, FP, datatypes, strings and quantified queries. A trivial
   tautology cannot establish a theory backend's runtime viability.
2. Exercise assumptions, reset, unsupported commands, JSON escaping, cores,
   checked proof output, unknown and explicit resource bounds. Integrate a
   nonempty runtime gate into CI alongside the existing QF_BV smoke.
3. Review and expose useful existing optimization/model-preference interfaces.
   Audit found both optimize_smtlib helpers explicitly discard SolverConfig and
   call default-config optimizers; repair and regress budget propagation first;
   session support does not automatically expose native optimization APIs.
4. Inventory standalone CAS, Lean kernel/import, rewriting, and evidence
   checking interfaces for useful browser exports. Full solver linkage alone
   does not expose those libraries to JavaScript.
5. Review native thread/filesystem/environment assumptions. Portfolio and some
   reconstruction helpers use std threads; these need safe WASM behavior before
   exposing their routes. Existing source-string probes disable native absolute
   deadlines on WASM and retain deterministic node caps; review their budgets.
6. Update playground examples, UI claims, model/proof display and worker usage.
   The current page still describes the old scalar-only binding.
7. Run workspace library, solver full library and required text-front-door
   regression suites; formatting, lint, links, generated plan/ADR gates. Target
   compilation, host tests and runtime execution are separate evidence.

Do not treat this inventory as a claim that every named theory is complete.
Do not turn unsupported or unknown into unsat. Preserve original-term model
replay and explicit proof verification. ADR-2201 records the API decision.
