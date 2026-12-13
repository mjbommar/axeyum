# Solver review lanes A, B and C

Use this split with the [review checklist](solver-review-checklist.md) and
[existing evidence](solver-review-record.md). All three lanes can start from
solver revision `20c0cbec1`. Record the actual revision of every experiment.
Ownership assigns work. Only the checklist's required records establish coverage.

A single maintainer carries all three lanes. Use the lane worktrees to keep
changes attributable and carry cross-lane findings into one integration run.
For changes that span lanes, follow the same original query through input
scope, search, model or proof checking, and telemetry before publishing.

| Lane | Question | Branch | Sibling worktree | First deliverable |
|---|---|---|---|---|
| **A** | How does search reach a decision, and what does it cost? | `review/solver-finite` | `axeyum-finite` | Compare direct, eager, lazy and automatic BV on the same formulas. Trace a model and a refutation through preprocessing. |
| **B** | Did we solve the exact problem the caller asked? | `review/solver-sessions` | `axeyum-sessions` | Revisit the seven string SAT cases without flat replay. Check each original source witness, including a deliberately damaged binding. |
| **C** | What can we independently check and safely learn from? | `review/solver-evidence` | `axeyum-evidence` | Audit the 88 unchecked UNSAT paths by proof availability, then run valid and corrupted controls for each available checker. |

The first tasks use the [221-path regression diagnostics](../../../bench-results/solver-review-20261212/feedback-ten.json).
These are inspected development inputs. Keep fresh evaluation families separate.

## A. Search, encodings and ground theories

- Own sections 3 and 4, including DIMACS in section 2, and the ground BV,
  FP, datatype, array, equality, arithmetic, combination and CAS engines in
  section 5. Own optimization, Horn solving, induction, interpolation,
  synthesis and search algorithms in section 6.
- Follow direct APIs, automatic dispatch, incremental search, portfolios
  and fallback. Compare offline and online SAT state reuse. Count distinct
  DAG nodes, visits, copies, CNF size, propagations, conflicts and restarts.
  Separate construction, search, lifting and checking time.
- Start with `sat_bv_backend.rs`, `lazy_bv.rs` and `auto.rs` in
  `crates/axeyum-solver/src`. Check small domains by enumeration. Preserve
  lowering maps and send a source-bound witness or proof to C. Ask B to
  reproduce any door-dependent disagreement.
- Own the 10 Sort, 8 TermNode, 82 Op, 11 Construct and 3 BitLoweringMode
  entries, including cross-layer checks supplied by B and C.

## B. Inputs, sessions and application semantics

- Own public entry points and build exposure in section 1, section 2
  except DIMACS, strings, sequences and regex in section 5, and application
  lowering, verification, property, machine and scenario callers in section 6.
  Own native, Python, Wasm, Node and browser parity in section 9.
- Compare the same active assertions through single-query, session,
  incremental and typed calls. Exercise scopes, assumptions, restart,
  shadowing, trailing commands, parser limits and unsupported syntax.
  Trace the exact query identity into model printing and evidence requests.
- Start with `axeyum-smtlib/src/parse.rs` and
  `axeyum-solver/src/smtlib.rs` under `crates/`. For a source-only SAT
  result, retain the original assertions and the returned witness. Report
  missing, rejected and errored checks separately. Never replay an empty
  lowered view as evidence for a nonempty source.
- Own 32 command keywords, 17 ScriptCommand entries and 3 ModelPreference
  entries. Send A the lowered reproducer and C the source and active scope.

## C. Quantifiers, evidence, telemetry and integration

- Own quantified search in section 5, section 7, the telemetry consumers
  in section 8 and the combined evaluation in section 9. Compare residual
  subqueries with source verdicts. Trace proof production, checking,
  reconstruction, axiom footprints and fact-ledger admission separately.
- Start with `route_trace.rs`, `certify.rs`, `reconstruct.rs` and
  `trust.rs` in `crates/axeyum-solver/src`. For each checker, change a
  premise, scope or witness and require the check to fail. Confirm that
  timeouts and incomplete traces cannot inherit a successful result.
- Own CheckResult, UnknownKind, RouteOutcome, DeclineReason, Budget,
  VerifierRejected, UnsupportedDetail, 15 TrustId and 65 ProofFragment
  entries. Reconcile the 37 pinned lists, unpinned populations, additional
  route names, and section 11 file counts against the integrated revision.
- Maintain the combined review record and checklist. Publish per-family
  gains, losses, disagreements, latency distributions, PAR-2, memory and
  evidence coverage. Rank causes only after all lanes reconcile coverage.

## Ownership at shared boundaries

Sections 1, 8, 10 and 11 apply to every lane. Each lane traces callers,
resource limits, stop behavior, failure handling and costs in its own code.
C reconciles the totals. Crate names below omit `axeyum-`.

| Owner | Crates or modules | Registered routes at the baseline |
|---|---|---|
| A | aig, arith, bv, cas, cnf, egraph, fp, ir, query, rewrite, search, solver dispatch and ground backends | All 12 DispatchRoute names, plus `probe` |
| B | evm, machine, property, property-macros, py, scenarios, smtlib, strings, verify, verify-macros, wasm, solver input and session code | All 14 `fd:` names |
| C | bench, lean-import, lean-kernel, machine-evidence, solver quantifiers, models, certificates, reconstruction and telemetry | All 18 `q:` names |

These are 26 whole crates plus the shared solver crate. The three route
sets total 45. The 12 dispatch names are already in that total. For a new
or unregistered name, the producer's owner adds it to their record and C
checks the mapping. Split a grouped route into its actual engines.

A edits `auto.rs`, backend dispatch and portfolio policy. B edits
`smtlib.rs` and session adapters. C edits `route_trace.rs`, shared evidence
formats and benchmark readers. For example, C reviews a quantified branch
inside `auto.rs` and gives A the failing test and proposed change. The
file owner applies it. Agree on schema changes and compatibility before
changing both sides. Keep behavior fixes separate from instrumentation
changes so paired runs can distinguish their effects.

## Running and closing a lane

1. Read `PLAN.md` and the checklist in your own worktree. Use the lane's
   own build directory. Coordinate expensive runs so simultaneous jobs
   do not distort timing or memory measurements.
2. Write findings to `docs/plan/notes/solver-review-a.md`,
   `solver-review-b.md` or `solver-review-c.md`. Keep raw evidence in
   separate lane subdirectories under `bench-results/`. Use the seven
   required fields in the checklist for each implementation and execution
   mode. Include reviewed/total, explicit exclusions and unresolved cases.
3. For each handoff include revision, features, input digest, command,
   seed, policy, limits, expected and observed result, evidence status and
   artifact path. Report wrong answers immediately. Preserve the smallest
   counterexample and an automated regression before measuring speed.
4. Use the repository's lane status helper for `103 solver-finite`,
   `104 solver-sessions` or `105 solver-evidence`. Update only your own
   status source and regenerate `PLAN.md` with `python3 scripts/gen-plan.py`.
   C regenerates shared indexes after integration and checks them again.
5. C integrates reviewed changes on `review/solver-stack`, reruns joint
   controls and recounts inventories with `scripts/solver-review-inventory.py`.
   Keep missing records open. A successful run alone closes no checklist item.
6. Publish the integrated revision to `main` with the affected topic tips.
   Verify that the remote `main` contains the published A, B and C tips.

### Verify the Wasm target

The local pre-push workspace gate lints the host target. The
`wasm-qfbv` job in `.github/workflows/ci.yml` builds the actual target
and executes the Node runtime suite. To reproduce those two checks
with the lockfile's wasm-bindgen CLI from the integrated checkout:

```sh
cargo build --locked -p axeyum-wasm --target wasm32-unknown-unknown
wasm-bindgen --target nodejs --out-dir target/wasm-smoke \
  target/wasm32-unknown-unknown/debug/axeyum_wasm.wasm
node scripts/check-wasm-runtime.cjs target/wasm-smoke/axeyum_wasm.js
```

Use the same build for Chromium with web-target glue. Serve
`scripts/check-wasm-runtime-browser.html` and its imported modules from
the same origin as the glue. Record the binary SHA and the runtime
results for each host.

### Feedback and RLHF safeguards

Axeyum supplies authoritative results. Keep external comparisons in labeled
differential runs. Join trials by source digest and active query, preserve
the full attempt order, and distinguish the final decider from the costliest
stage. Record trace overhead with paired runs. Exclude partial traces,
unverified results and conflicting evidence from positive labels. Group
duplicates and related generators before splitting data. Keep human choices
separate from automated replay, solver model preferences and timing.
The starting audit contains **zero human preferences**. Any proposed
policy needs independent replay, a held-out comparison against the fixed
baseline, and rollback on a correctness or evidence regression.
