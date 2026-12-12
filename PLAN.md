# Axeyum plan, status, and next actions

> **Generated; do not edit by hand.** Sources: project-wide sections in
> [`docs/plan/global/`](docs/plan/global/README.md), one file per lane in
> [`docs/plan/status/`](docs/plan/status/README.md). Edit **your lane's file**
> and run `python3 scripts/gen-plan.py`; `--check` is a gate. This file was
> touched 67 times in 24 hours by concurrent lanes on 2026-08-13/14 and one
> lane's edit was swept into another's commit — that is what the split fixes.

**Canonical project tracker.** This is the repository's single mutable source
for current project status, ordered work, blockers, and resume guidance. Read it
first; a lane updates its own file under `docs/plan/status/`, never this one.

- Last consolidated: **2026-10-05**, against `main` at `a38d5f5da`
  (2026-09-17). All work has been paused since that commit; nothing is in
  flight, and every lane file was archived the same day.
- Status vocabulary: `TODO` · `WIP` · `BLOCKED` · `DONE` · `PAUSED`.
- History moved out of this file. The 770 lane files of the August–September
  campaigns are in [`docs/plan/archive/lanes/`](docs/plan/archive/README.md);
  the global sections this rewrite replaced (A1–A13, L0–L4) are preserved
  verbatim in `docs/plan/archive/global-2026-09-17/`; the index of every dated
  plan note and what superseded it is [`docs/plan/CATALOG.md`](docs/plan/CATALOG.md).

`STATUS.md` is a compatibility pointer and there is no root `TODO.md`. Dated
notes under [`docs/plan/`](docs/plan/README.md),
[`docs/research/`](docs/research/README.md) and
[`bench-results/`](bench-results/README.md) are evidence and task detail; they
do not set order or current state. This file does.

## Status

Axeyum is a working research-grade reasoning stack: a pure-Rust default path,
replay-checked SAT models, several independently checked UNSAT evidence routes,
broad but uneven theory support, an independent Lean-core checker and importer,
a kernel-checked fact library, a CAS, and three external consumers. It is not
yet a drop-in Z3 replacement or a replacement for Lean.

Every number below names its source. "(not re-run)" means it was copied from
the cited file on 2026-10-05, not re-measured.

### Solver — the parity ledger

Latest entry per division by **solver commit** in
[`bench-results/PARITY.md`](bench-results/PARITY.md): all sixteen were taken on
2026-09-11, fifteen at `c1d6db6fe` against cvc5 1.3.4 (Bitwuzla 0.9.1 for QF_ABV, QF_BV and QF_FP), QF_UFLRA at
`14712b1f4` against z3 4.13.3. **0 disagreements in every division.** Axeyum /
reference on identical 200-file lists, 24 s:

| ≥ 95 % | 85–95 % | < 85 % |
|---|---|---|
| QF_UF 200/200 · QF_FP 199/200 · QF_SLIA 193/194 · QF_RDL 152/154 · UF 90/93 · QF_BV 186/194 | QF_ABV 186/197 · QF_S 186/197 · QF_IDL 113/123 · QF_UFLIA 161/180 · QF_LIA 119/139 | QF_LRA 107/145 · QF_UFLRA 142/198 · QF_NRA 117/186 · QF_DT 114/192 · QF_NIA 41/87 |

The ledger frame is old: `c1d6db6fe` is 976 commits behind `a38d5f5da`. Gains
measured after it are **not ledger entries** and are listed separately:

- **2026-09-17 board A/B** ([README](bench-results/board-ab-20260917-adr2142/README.md)):
  Axeyum alone, 16 × 200 files, `60e23fa39` decides **2,432 of 3,200** (+8 over
  its parent, 0 losses, 0 of 4,380 `:status` disagreements). Where that board
  differs most from the ledger: QF_NIA **87** (ledger 41), QF_DT **171** (114),
  QF_NRA 124 (117), QF_UFLIA 167 (161), QF_UFLRA 149 (142). No reference ran.
- **Shipped after that board** (ADR A/Bs, pinned lists;
  [coordinator record](docs/plan/archive/lanes/coordinator-three-repos-2026-09-16.md)):
  QF_LRA 107 → 113 ([ADR-2147](docs/research/09-decisions/adr-2147-a-violated-disequality-is-a-case-split-not-an-unknown.md)),
  QF_UFLRA 148 → 150, UFNIA 54 → 61
  ([ADR-2148](docs/research/09-decisions/adr-2148-nia-lemmas-versus-slice-versus-iteration.md)).
- The five weakest divisions each have a mechanism named at `file:line`
  ([stock-take, 2026-09-16](docs/plan/five-divisions-stock-take-2026-09-16.md)).

### Library, CAS, Lean

- **Facts** (counted 2026-10-05 over `artifacts/facts/*.json`): **2,971** —
  proved 2,692 · open 267 · computed 5 · refuted 4 · conjectured 3.
- **Trusted surface** (`docs/plan/lean-axiom-ledger-v1.json`, population as of
  2026-08-17, not re-run — `gen-lean-axiom-ledger.py --check` builds Rust):
  30 declared axioms, all in the `axreal` package; every other prelude 0.
  **Declared is not reached**
  ([ADR-0509](docs/research/09-decisions/adr-0509-the-trusted-surface-is-measured-as-reached-not-only-declared.md)):
  both are published, and the 30 are reached by no shipped route — the package
  is kept as the negative control those measurements are read against.
- **CAS** (`scripts/check-cas-trust-registry.py`, run 2026-10-05): 1,280 public
  functions — 151 certified, 110 checker, 1,019 uncertified; floor 151 held.
- **Lean replay** ([ADR-1661](docs/research/09-decisions/adr-1661-the-replay-census-covers-every-carrier-and-type-valued-theorems-are-a-named-class.md),
  2026-09-10, not re-run): of 4,478 proved declarations pinned Lean accepts
  4,394; 50 are `Type`-valued theorems Lean refuses; 34 are blocked behind them.
  What "Lean compatible" means is fixed in
  [`14-lean-lang.md`](docs/math-department/14-lean-lang.md) (ADR-1668).

### Evidence

- **QF_BV certification** (`PARITY.md` evidence entry, 2026-08-17,
  `c799be2f7`, not re-run): 93/130 UNSAT certified (71.5 %), 79/130 re-checked
  from serialized text alone, 0 certificates failed. The other 37 are bare UNSAT.
- **SAT engine**: the native core is the only engine
  ([ADR-1908](docs/research/09-decisions/adr-1908-the-native-core-is-the-one-cdclt-driver-cdclt-is-demoted-to-an-oracle.md));
  BatSat is removed and the referee is an external CaDiCaL/Kissat binary on
  our DIMACS text
  ([ADR-1910](docs/research/09-decisions/adr-1910-the-sat-referee-is-an-external-binary-reading-dimacs-text-and-batsat-is-removed.md)).

### Recent landed changes that set the next direction

| Date | Commit | Result |
|---|---|---|
| 2026-11-09 | `d0db9a442` | Real-statute rules-as-code: § 1030 lift, provision-keyed rule IR, CFAA pack with 8 checked obligations. |

Rows come from active lane files; with none active the table is empty. The
2026-09-17 results above are the last landings.

## Next Actions

**P0 preempts every track:** a wrong verdict, a crash, data loss, or a gate that
cannot fail (or is red) is reproduced, root-caused, regressed and repaired
first. Otherwise work runs in five tracks; within a track, take the first
unblocked item. Tracks may run in parallel, one lane per item.

**Top-down WASM implementation (`WIP`, 2026-12-11; user-directed).**
Objective: carefully and comprehensively implement all relevant Axeyum
functionality in axeyum-wasm, working from user workflows down to providers.
Cargo metadata establishes 27 workspace packages; the current wasm32 normal
dependency graph selects 16. Selection is not API exposure or full feature
coverage. No unselected package is deemed irrelevant solely from that graph.
Current binding source declares 12 exported functions and 1 class. The imported CAS
catalog has 57 top-level entries with nested domain operations. Existing solver,
session, optimization, CNF, evidence/Lean/geometry replay and CAS entry points
are the baseline, not a claim that every native operation is exposed.
Local generated JavaScript and TypeScript disagree on CnfSession and two CNF
functions; regenerate and validate the complete package after lane 96 integration.
The isolated search clock repair passed actual wasm32 compilation of eight
libraries selected together, including axeyum-wasm. Native release all-target
Clippy passed and all152 search library tests passed; test listings and executed
populations agree. These are compilation/native regression results, not new
public search APIs or browser execution. The original four E0308 failures remain
retained. Native timing keeps std::time::Instant; wasm32 uses web_time::Instant.
Next: finish current integration/package gates; map
construct/import, transform/plan, solve/optimize, model inspection, evidence,
CAS and domain-consumer workflows to native capability families; implement
missing relevant routes in dependency order with exact values, shared admission,
source binding and explicit assurance. ADRs precede new public contracts.
All remaining workflow mappings and relevance dispositions are pending review.
[Inventory, evidence and next steps](docs/plan/notes/wasm-topdown.md).

**Solver architecture (`WIP`, solver-architecture, 2026-12-12).** The earlier review was selective. The [complete review checklist](docs/plan/notes/solver-review-checklist.md) inventories the remaining audit, including both route registries and all workspace Rust files. Review status is open. The freshness checker now reads the complete ledger and reports 16 stale divisions. Full walks on 20 pinned QF_UFLRA inputs took 12.7–12.8 ms versus 36.7–38.5 ms previously. Word-only fallback now shares the prepared forms and all 378 SMT-LIB library and integration tests pass. A typed-parse sample reached 80/80 across four datatype divisions. Second review reproduced a wrong string verdict after check-sat, found quadratic equality preprocessing and profiled quantified dispatch on 80 datatype inputs. Single checks now use their active assertions and plain long-string sessions return one answer per check. Single-check source-only sessions now preserve echoes and explicitly decline unavailable outputs. Word skeletons reuse source facts. Online UFBV tracks shared DAG cost across pop and commits only accepted terms. Estimating 2,048 successive roots took 0.20 ms versus 71 ms in isolation. All 63 UFBV tests passed. All 60 checks in 36 generated string sessions agreed with cvc5 after fixing two more capacity refusals. Offline QF_UF now keeps one incremental SAT solver for pure Boolean refinement. The pigeonhole fixture went from a debug timeout at 600 s to 1.95 s. All 37 e-graph tests pass in both builds. All 2,012 release solver library tests and 12 progress-frontier tests passed. The earlier workspace run terminated with exit 143 in the Lean kernel and predates the final two code changes. Verify the final workspace before merge and refresh the paired board. See the [implementation plan](docs/plan/notes/solver-architecture.md).

**Rules-as-code (`WIP`, rules-as-code, 2026-11-09).** 18 U.S.C. § 1030 is lifted
from GovInfo (`scripts/uscode_lift.py`: 104 provisions, 49 resolved reference
targets) and compiled through the provision-keyed rule IR (`scripts/rules_ir.py`:
anchor, literal, dependency, and reference gates). The CFAA pack has 8 checked
obligations in `rules_as_code_examples` (4 certified `unsat-arith-dpll`, 4
replayed `sat` findings) and a 221,184-row three-way validator sweep. Next, in
order: lift the OLRC USLM XML for Title 18 and diff it against the GovInfo lift;
model § 1030(b) and the attempt clauses; model the (g) limitations period as date
arithmetic; lift § 1029 and check a rule spanning both sections. Detail:
[`docs/rules-as-code/ROADMAP.md`](docs/rules-as-code/ROADMAP.md).

**WASM runtime (`WIP`, wasm-runtime, 2026-12-11; user-directed).**
The active objective is to work top-down and implement all relevant Axeyum
functionality in axeyum-wasm. Lane100 owns the workspace-wide workflow and
capability inventory; lane 96 owns integration and final gates.
Previously integrated group, root-analysis and matrix-action functionality is
preserved. This commit adds admitted integer normal forms and integral homology,
with exact wire values, cumulative admission, independent expected-source
binding and replay before publication. Native interval-set canonicalization and
homology population guards are included. No new kernel-theorem claim.
Corrected candidate 0873 actual debug/release Node/Chromium8715each/UI372 PASS;
workspace8949/0/16 over 26 libraries, kernel2654/0/1, explicit fullsolver2010/0/0,
all-target26 libraries/1067units and six front-door suites170/0/0 independently PASS.
These are candidate-source results. The primary package still needs a complete
rebuild and fresh execution, including coherent generated TypeScript declarations.
Earlier primary aggregate failed24fact-replay timeouts and remains unresolved.
No overall green aggregate, full native-feature coverage, deployment or general
performance gain is claimed. The CAS 40–60percent estimate is a planning
hypothesis, not measured coverage; linkage and API entry counts are not coverage.
[Runtime history](docs/plan/notes/wasm-runtime.md).
[Integration](docs/plan/notes/wasm-integration-gates.md).
[Top-down implementation](docs/plan/notes/wasm-topdown.md).

**Earlier combined group validation (`WIP`, wasm-group-integration, 2026-12-10).**
Historical sourceb418b6ee and scoped native/runtime/broad receipts retained in
[notes](docs/plan/notes/wasm-group-integration.md). Superseded by group codec08d24378 and current
capability integration. Earlier kernel waiter retired before build as redundant;
no kernel pass or failure inferred from that retirement. Latest codec/root and
final combined fresh kernel gates remain required. No parent runtime result
establishes a pass for the combined source. Lane remains active until final
integration validation, then archive with notes/links preserved.

**Invariant exposure (`WIP`, wasm-group-invariants, 2026-12-10).**
Isolated from combined571379619; older combined/runtime frames unchanged.
Helper847bac2bc uses admitted cycles/checked LCM in Sylow production. Old
49a01ba6 helper4/Sylow6/Clippy/storage1/1 PASS; native binary and immutable
Git2333-file source audit retained before composite extension.

Native invariant producer/replayf880f2c85 composes admitted abelian, center,
derived, conjugacy and element-order histogram under one GroupBudget. Full
source-order comparison, word/index handling, class sorting/copies and every
component/tuple field are checked. Public certificate shape unchanged.
Firstf2e5f8df tests3+4+6 PASS, Clippy failed4; binary retained, no full run.
Lintc607c34d7 names variants and borrows errors; no suppression.

Fresh40cb67c4 on2334files: invariant3/helper4/Sylow6/native Clippy and full
CAS2259/0/11 (2270names) independently source/binary/list/log audited PASS.
Binary0ca1e71f. Source/storage controls-v3 terminal0, each baseline1/killed1 PASS.
Registry163 retains all earlier rows; signature counts are not proofs.
Old40cb67c4 binary/Git checkpoint retained before extending source.
New admitted distinction written: two independent actions, fixed first-field
priority and agreement without isomorphism. Four tests/one scalar guard
control written, not yet compiled. No host/WASM/broad/kernel result.

Next: validate distinction, add WASM producer/codec/replay,
then fresh host, both WASM profiles, broad and kernel gates. Matching tuples
will establish only agreement; distinct source degrees remain allowed.
Details: [notes](docs/plan/notes/wasm-group-invariants.md).

Distinction checkpointf15f96491 (8files/stat verified) frozen oncf6e78f4
(2335files). Followup-v4 PID3283341: distinction4/0/0 PASS; remaining focused,
Clippy/full CAS running. Three controls-v4 PID3283427 wait for followup.
No WASM route yet; use explicit independent degree/source binding in codec.

**Earlier invariant/dual-source codec (`WIP`, wasm-group-invariants-wire, 2026-12-10).**
Historical source11279f2f and scoped native/runtime/broad receipts retained in
[notes](docs/plan/notes/wasm-group-invariants-wire.md). Superseded by group codec08d24378 and current
capability integration. Earlier kernel waiter retired before build as redundant;
no kernel pass or failure inferred from that retirement. Latest codec/root and
final combined fresh kernel gates remain required. No parent runtime result
establishes a pass for the combined source. Lane remains active until final
integration validation, then archive with notes/links preserved.

**Isomorphism/presentation consumer (`WIP`, wasm-group-iso-presentation-wire, 2026-12-10).**
Isolated from wiref84a86d35/source11279f2f; assembled native search535eccca and
presentation3e5a6781, including repaired positive helper, eight native files,
seven controls and additive public/module exports. Shared helper byte-identical;
all299 prior registry rows retained, one presentation producer row added.
Formatting/registry PASS; stale frontier census regenerated and --check PASS.
Independent audit: only two normalized provenance digests changed; snapshot
unknown. Hygiene-v2 terminal0 with shape duplicate/projection kernel checks
skipped/unanswerable; these remain gaps. Primary metadata
repairs still need reconciliation at integration.
Separate native suite passes do not validate this assembled source. Fresh
Both parent controls now PASS; Clippy/fullCAS controller3409090 running.
No new WASM operation or consumer validation yet; codec remains invariant wire.
Next: compile/check combined native source, preserve source frames and gates,
then complete isomorphism/presentation codecs, shared admission and independent
publication/import replay, host/runtime/UI/broad/kernel validation.
Details: [notes](docs/plan/notes/wasm-group-iso-presentation-wire.md).

**Isomorphism/presentation WASM consumer (`WIP`, wasm-group-iso-presentation-codec, 2026-12-10).**
Isolated child preserves native d0de3374. Historicalf8e63d3a host Clippy/fullhost
189/0/0 independently audited; binary594235f2 retained before edits. Old queued
controls cancelled before scratch work, no control result.
Current v2 adds explicit equality of carried decline bound and requested
statement bound, scalar predicate test/sixth guard; no altered certificates.
Shared Node/Chromium21operation catalog and complete-result cases connected;
four playground samples/replay checks and guide added. Prior route compatibility
hashes captured from actual validated WASM76ac62f9, not guessed.
Current08d24378 formatting/JS/embedded syntax and host release Clippy PASS;
fullhost190/0/0 independently audited/retained33f3b573 PASS;
All6guards independently audited1/1 over unchanged08source. Target-v1
PID3484592 debug build/Clippy/Node8176/Chromium8176/UI315 PASS,
and release each Node8176/Chromium8176/UI315 independently audited PASS.
ReleaseWASMe4a5f137 (16284135bytes/gzip4673161). Broad-v1 terminal0:
workspace6195/0/15 over25nonkernel populations, fullsolver2010/0/0 and
minimum26libraries/952artifact units PASS. Independent population/artifact
rechecks retained; fresh kernel/merged source pending. Broad-v1 and fresh codec kernel-v1 queued behind target,
aggregate-v18 and broad prerequisites; no new kernel build yet. Main aggregate
v18 live after retained checker failures and repairs. No current
consumer execution or speed/kernel-proof claim.
Next: fresh host/six guards, actual runtime/UI/broad/kernel, root checker repair
and integration. [Notes](docs/plan/notes/wasm-group-iso-presentation-codec.md).

**Root-analysis admission (`WIP`, wasm-root-analysis-admission, 2026-12-10).**
Isolated from primary5a9f8d8f7; active aggregate/group codec sources unchanged.
Written reusable machine-rational root analysis and shared normalization/root
budget, true pre-dense degree/address checks, numeric workspace accounting,
checked count/isolation/refinement and explicit success/refusal scope. Legacy
machine/bignum Sturm unchanged. Seven ordinary/native-reference/quota tests
PASS7/0/0; all-target release check/Clippy and fullCAS2226/0/11 PASS.
Actual test authority2237 matches execution; source619e14e2/binary56801395.
Two isolated admission controls now running. No WASM exposure or speed claim.
ADR4000 records semantics and scope; future conversion/publication work remains.
Next: complete admission guard controls, consumer conversion/publication, then
consumer/broad/kernel integration. [Notes](docs/plan/notes/wasm-root-analysis-admission.md).

**Root binding (`WIP`, wasm-root-analysis-wire, 2026-12-10).**
Isolated basef397ff8c8; original root/group/aggregate source frames untouched.
Written nested count/isolate/approximate route over expression or coefficient
input, and replacement of legacy outer isolation with admitted core. Conversion
visits/payload, numeric input and root output share core allowance. Machine
conversion declines without pool promotion. Fresh followup-v2 all-target release compilation/Clippy independently audited
PASS;5focused and164fullhost tests PASS, independently audited/retained
d2930779 over sourcea8191541. FullCAS building; no actual WASM result.
36control harness tests PASS;3binding guards queued. Prior queued Clippy
cancellation before refinements retained, no failure/pass inferred.
Actual target-v1 waits native/guard success; HTTP8777 verified exact source.
Broad-v1/kernel-v1 supervisors queued behind target/aggregate/broad success.
Shared Node/browser cases and three UI examples written; JS/HTML parse PASS.
ADR4000 binding contract appended; primary bundle unchanged.
Next: native check/Clippy/focused/fullhost/fullCAS, guard controls, actual debug
and release WASM/Node/browser/UI, broad/kernel and final integration.
[Notes](docs/plan/notes/wasm-root-analysis-wire.md).

**Native root domain (`WIP`, wasm-root-machine-domain, 2026-12-10).**
Isolated child of root-wire5be9d8446; original runtime/control sources unchanged.
Written typed WideInput refusal for promoted coefficient/scalar inputs and
root-only normalization constant screening before arithmetic. Public standalone
normalizer unchanged. Eight native focused tests written (one new ordinary
scalar/refusal case); native all-target release compilation/Clippy PASS,
CAS/host compile/Clippy and36harness tests PASS. Native focused8/0/0
independently audited/retained93bae389. Fullhost164/0/0 and
fullCAS2227/0/11 independently audited/retained PASS. Four of five guard
deletions independently verified baseline1/killed1; output guard running.
Parenta819 passed5focused/164host/fullCAS2226/0/11; those results do not cover
this source. ADR4000 records native vs decoder boundaries.
Target/broad/kernel waiters retired before build as superseded by component
normalization20088479f; no runtime outcome inferred. Native guards continue.
Next: finish remaining parent control; latest child actualWASM/broad/kernel and
merged source validation. [Notes](docs/plan/notes/wasm-root-machine-domain.md).

**Root scalar normalization (`WIP`, wasm-root-component-normalization, 2026-12-10).**
Isolated child of8453aa720, native CAS/IR unchanged from hardened3dsource.
Validated releaseWASM e4a5 accepted ordinary larger raw fraction components
reducing to machine value; new decoder's direct i128 parsing needed compatibility
follow-through. Written temporary normalization with component bit, shared work/
payload and target-address admission, then checked nonpromoting demotion.
Six host focused tests written;2new guard deletions and actual runtime cases
added. All4CAS/host check/Clippy stages and native8focused PASS;
36control harness tests PASS. Host6focused/fullhost/fullCAS pending.
Seven controls and fresh target/broad/kernel waiters queued; HTTP8779 exact.
Next: fresh host gates, guards, actual profiles/broad/kernel and integration.
[Notes](docs/plan/notes/wasm-root-component-normalization.md).

**Combined capability source (`WIP`, wasm-capability-integration, 2026-12-10).**
Isolated integration of component-normalization916b5501b and group codecaaefe648a.
Resolved playground modes, guide and353-suite registry from independently
checked preview-v2/union-v4; regenerate catalog/PLAN. Main latest LRA/control
and review/status evidence preserved. No full merged runtime/kernel pass.
Parent validation continues independently; no primary pkg publication.
Assembly44e0ee8ae committed61files. Registry/harness36 and hygiene-v2 PASS;
shape/kernel projection checks skipped explicitly. Primary connected-binding
repair05a52c5b4 copied exactly, including genuine regression fixture.
Native followup-v1 source29cf29f6: all4check/Clippy and8focused native PASS,
independently audited/retained7bfbffb9. FullCAS listing matches2298names/11ignored;
not full execution. Remaining host-focused/full suites pending; requires196host
name unions,11CASignored. Controls-v2 queued:11suites/13guard deletions.
Actual debug/release target-v1 and broad-v1 queued behind native/controls.
Expected UI324 derived from checked codec315 plus three root samples (9checks);
HTTP8780 served source byte equality PASS, no actual browser result.
Next: finish native/guards, actual debug/release WASM, broad,
solver and kernel gates. [Notes](docs/plan/notes/wasm-capability-integration.md).

**Matrix action adapter (`WIP`, wasm-matrix-action-wire, 2026-12-10).**
Isolated child of native bridge94876122d; parent guard frame remains frozen.
Written matrix_group action/order/check route with exact decimal sources,
existing order codec, shared native construction/replay allowance, cumulative
wire conversion/projection admission and expected-source binding. Distinguishes
faithful vector group order from projective image order, native replay from
kernel admission. Ten ordinary/genuine-receipt tests written, not executed.
First check retired before Cargo (exit143) to add required replay/output
tests and runtime cases; no validation outcome. Five suites/eight adapter
guard deletions registered,36harness PASS. Shared actual runtime cases and
three playground examples written; JS syntax PASS only. UI expected333.
Control union366 independently verified, preserving every parent suite.
Catalog54operations plus discovery;62examples/chips preserve parent59.
UI333 derived from324+9, not an actual browser result.
Fresh check-v2 native host release all-target compilation PASS1m45s, source/
exit/log independently verified. Clippy PASS2m16s with warnings denied.
Native-v1 terminal0:10focused/full206host independently PASS on99a286db.
All196parent tests preserved plus10; executable60777978 retained. Native
CAS/IR/arithmetic/Cargo bytes match parent2305CAS/11ignored frame. No child
CAS rerun claim. Adapter5suites/8guards started; results pending. Target-v1 queued
behind host0 and8adapter+9bridge+13combined guard successes. Both profiles,
Node/Chromium/UI333 required. HTTP8781/CDP9230/bindgen preflight PASS setup
only. Guards/actual WASM/broad remain unverified.
Parent native bridge2305CAS/11ignored,18focused independently verified.
Next: compile, inspect actual diagnostics, adapter guards/runtime cases/catalog,
then full native/host, actual profiles and integration gates. No deployment.
[Notes](docs/plan/notes/wasm-matrix-action-wire.md).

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
[Evidence and remaining work](docs/plan/notes/wasm-integration-gates.md).

### SOL — Solver parity

Close the measured gap to the named reference division by division, never
trading a verdict for speed. Every lever ships only under the ship criterion
(0 stable losses, 0 flips, ≥ 1 stable gain on pinned **and** held-out); a lever
that fails it stays OFF with its A/B in an ADR. Detail:
[families](docs/plan/families/README.md),
[stock-take 2026-09-16](docs/plan/five-divisions-stock-take-2026-09-16.md),
[CDCL consolidation plan](docs/solver-comparison-2026-09/12-cdcl-consolidation-plan.md).

1. **SOL-1 Re-measure the board on head.** The ledger frame `c1d6db6fe` is 976
   commits behind `a38d5f5da`; the A13 frame `db31113fa` is 425 behind; and the
   ledger is badly stale for QF_NIA (41 ledger vs 87 on the 09-17 board) and
   QF_DT (114 vs 171). Run all 16 lists through `scripts/parity-run.sh` at one
   commit, plus a same-day z3/cvc5 reference board on the identical lists.
   *Exit:* 16 ledger entries at one solver commit, 0 disagreements, and
   `scripts/check-parity-freshness.py` exits 0 (it exits 2 today — ENG-1).
2. **SOL-2 Finish CDCL(T) consolidation (phase B4).** ADR-1908 made the native
   core the one CDCL(T) driver, but `ufbv_online.rs:1468` and `:3498` still
   build `CdclT`; ADR-1913 scopes it as a swap gated on one probe. *Exit:* no shipping path
   constructs `CdclT`; board verdict-invariant against SOL-1.
3. **SOL-3 Linear arithmetic depth** (QF_LRA 107/145, QF_UFLRA 142/198,
   QF_IDL 113/123 on the ledger). In order: budget hand-back from a
   non-converging online search (the `ecoliMILP` shape) and the `sc-19…25`
   search cost; the 7 files stopped at a pivot-0 deadline poll
   (`simplex.rs:1441`); the 49 `cilled`/`minepump` QF_UFLRA files that land at
   ~25 s; `dl-online` as a portfolio arm and QF_IDL's 19 early declines.
   *Exit per lever:* ship criterion, plus the five LRA/DL/LIA z3 fuzzes green.
4. **SOL-4 Nonlinear and quantified** (QF_NIA, QF_NRA, UF/UFNIA/UFLIA).
   67 of 116 undecided QF_NIA rows timed out inside the linear relaxation
   (stock-take, before ADR-2148 shipped); S12's
   coefficient-width rung was never built; ADR-2149 (nested-binder activation)
   is registered OFF with no A/B run; ADR-2134 (+4 pinned QF_NRA, 0 held-out
   movers) stays OFF. *Exit:* one shipped lever per division under the ship
   criterion, or an ADR recording why the named mechanism is not the block.
5. **SOL-5 Dispatch cost and cause coverage.** `int-real-relax` decides 0 of
   198 rows while costing 754 s (ADR-2106); QF_RDL's last 2 files have no
   census; the families tree has no files for QF_DT, QF_S, QF_UFLRA and calls
   QF_FP "not entered". *Exit:* the rung is budgeted or removed by A/B; every
   ledger division has a family file with a cause or an explicit "no".

### LIB — Library and the flywheel

Make the flywheel automatic: the system should establish theorems nobody wrote
proofs for, through the one trust anchor (ADR-0601), as graded statement
families (ADR-0603). The metric is the trusted base and unassisted results, not
volume. The L0–L4 programme (ADR-0717) is done through S6, C3, G5 and D5;
what remains is below. Detail:
[throughput](docs/formalized-math-2026-08/05-throughput.md),
[CAS](docs/math-department/13-computer-algebra.md).

1. **LIB-1 Closed-loop batch discovery (D6).** *Exit:* a batch establishes a
   theorem whose checked proof consumes a theorem an earlier batch established,
   with no human-written target proof and an empty axiom footprint.
2. **LIB-2 Statement families, MOS-0.** None of the MOS files exist yet
   (`artifacts/statement-families/`, `scripts/check-statement-families.py`).
   *Exit:* every family row resolves to its declaration and receipt, and the
   targeted negative controls fail.
3. **LIB-3 CAS remainders.** Seven items of `13-computer-algebra.md` are `[~]`
   (1, 3–7, 9), e.g. moving four of five CAS arithmetic copies onto
   `axeyum-arith`, Galois groups, multivariate factorization. *Exit:* each item's
   own remainder, and the certified floor in `check-cas-trust-registry.py`
   rises above 151.
4. **LIB-4 Library artifact compatibility C4/C5.** C4's first demand-gated
   feature measured +0 population survival (ADR-1667). *Exit:* a C4 feature with
   nonzero survival, or C4 closed by ADR; C5 stays conditional on adapter use.

### EVD — Evidence and Lean

Every unsat/valid carries a machine-checkable proof, and every claim names
which check it passed. Detail: [evidence family](docs/plan/families/evidence/README.md),
[Lean](docs/math-department/14-lean-lang.md),
[proof-gap matrix](docs/plan/generated/proof-gap-matrix.md).

1. **EVD-1 Re-measure QF_BV evidence on head** (last: 93/130 certified,
   2026-08-17) and split the bare-UNSAT rows by route provenance; re-check
   whether the two QF_NIA `IntPow2` proof-production errors recorded in August
   still reproduce. *Exit:* a fresh evidence-mode ledger entry; zero production
   errors; certified, text-rechecked, arena-checked and bare counts kept apart.
2. **EVD-2 Delete the SOS reconstruction fallback.** ADR-1673 relabelled it and left
   deletion open; `reconstruct_sos_certificate_wrapper_to_lean_module` is still
   in `axeyum-solver/src/reconstruct.rs`.
   *Exit:* the wrapper is gone and no reconstruction emits a statement-only shim.
3. **EVD-3 Lean residuals.** ℤ and an LRAT route for `by axeyum` (ADR-1666 is
   ℕ only); the 50 `Type`-valued theorems and 34 blocked declarations
   (ADR-1661); the unfinished 1,077-command audit (107 excluded). *Exit:*
   each closes with its own run and regenerated Lean matrices
   (`gen-lean-compatibility.py --check`, `gen-lean-complete-parity.py --check`).
4. **EVD-4 Propositional SAT entry.** RAT in the backward elaborator, the last
   piece after ADR-1722. *Exit:* RAT proofs elaborate to LRAT checked by
   `check_lrat`.

### CON — Consumers

Real users drive the product surface: the Python bindings, cindergraph (C
source graphs) and Glaurung (binary analysis) consume Axeyum; the SMT-LIB front
door serves everyone else. Foreign repositories are pushed only by the user.

1. **CON-1 Glaurung's default-backend decision.** Its ADR-0272 timing
   campaign was inconclusive; re-register it with a work-bounded budget.
   *Exit:* a registered campaign result that decides the default.
2. **CON-2 The defects pipeline over a real C library** (cindergraph → QF_BV
   → `axeyum_cli` → sanitizer replay; `python/examples/cindergraph_defects/`).
   *Exit:* findings on an unmodified upstream library, each replayed.
3. **CON-3 cindergraph's `for (;;)` empty-body policy.** Needs a Joern run.
   *Exit:* the policy pinned by a test against recorded Joern output.
4. **CON-4 SMT-LIB session semantics.** ADR-0342 is still `proposed`:
   scoped declarations under `push`/`pop`, reset epochs, atomic continued
   errors; then `define-fun-rec`, full `(reset)`, parametric `declare-sort`.
   *Exit:* accepted ADR; textual fixtures compare ordered outputs; a malformed
   command cannot partially mutate session state.

### ENG — Engineering hygiene

Gates that cannot fail, stale labels and abandoned state are how false claims
ship. Detail: [architecture review](docs/research/11-design-review/2026-08-27-architecture-review.md),
[gate divergence](docs/refactor-2026-08/gate-divergence-2026-08-14.md).

1. **ENG-1 Red gates.** On `a38d5f5da`, 25 `check.sh` steps fail when run
   alone, including `check-parity-freshness.py` (exit 2: the `PARITY.md:1972`
   "Budget curve" header), `shape-duplicates`, `proposition-duplication`,
   `merge-hygiene`, `carcara-gate` and `kernel-stack-envelope`; 79 more failed
   only in a parallel sweep and are unconfirmed. The consolidation fixed three
   (`plan-authority`, `example-inventory-count`, its controls). List and method:
   [gate sweep 2026-10-05](docs/plan/gate-sweep-2026-10-05.md); the `just`-only
   `check-parity-docs.py` adds 104 errors (92 of them undocumented examples). *Exit:* every step
   exits 0 alone on main (or is removed by an ADR), the unconfirmed 79 are
   classified, and each repaired guard has a control that kills exactly one test.
2. **ENG-2 Worktrees and branches.** `git worktree list` showed 201 entries on
   2026-10-05 before this consolidation (198 under `.claude/worktrees/`); 14 branches are unmerged into `main` (13 dated
   2026-08-22…31, one 2026-09-01). *Exit:* a read-only inventory classifies
   each (dirty/merged/unmerged/target size); unmerged work is merged or
   recorded abandoned; then exact-target removal.
3. **ENG-3 ADR status sweep.** 81 of 1,003 ADRs read `proposed` (counted 2026-10-05 from each file's first status line), including
   shipped decisions (ADR-2121, ADR-2126, ADR-2142). *Exit:* every decision on
   `main` reads `accepted`; every OFF lever reads `proposed` or `deferred` with
   its A/B.
4. **ENG-4 Split `creal.rs`.** It fuses name registry, field struct, build
   order and dispatch (441 fields at the review; 11,595 lines on 2026-10-05, after a partial split — topological order and the generated `STEPS` table landed, ADR-1512/1530). *Exit:* the review's split
   lands with prelude projection byte-identical and the kernel suites green.

## Families and divisions

The per-division source of truth for **state, cause, lever and exit criterion**
is [`docs/plan/families/`](docs/plan/families/README.md); measurements live in
the [ledger](bench-results/PARITY.md). This table is the index.

| Family | On the board | State, 2026-10-05 |
|---|---|---|
| [SMT, quantifier-free](docs/plan/families/smt-quantifier-free/README.md) | 15 divisions | QF_UF closed at 200/200; every other gap has a named cause except QF_RDL's last 2 (not re-censused since S1). The family tree has no files yet for QF_DT, QF_S and QF_UFLRA, and still lists QF_FP and QF_UFLRA as "not entered" although both have ledger rows (SOL-5). |
| [SMT, quantified](docs/plan/families/smt-quantified/README.md) | UF (90/93) | cause measured ([uf.md](docs/plan/families/smt-quantified/uf.md)); nested-binder activation measured and OFF (ADR-2149, proposed). UFNIA, UFLIA, AUFDTLIRA are scored on A13 lists, not the board. |
| [Certificate chain](docs/plan/families/evidence/README.md) | none, by construction | a division can reach parity with empty certificates and no board row shows it — hence EVD. |
| [Propositional SAT](docs/plan/families/sat/README.md) | not entered | CNF entry point and binary DRAT landed (ADR-1722); RAT in the backward elaborator is the piece left. |
| [SMT-COMP other tracks](docs/plan/families/smt-comp-tracks/README.md) | not entered | model validation is the cheap entry. |
| [Hardware model checking](docs/plan/families/model-checking/README.md) | not entered | best architectural fit (AIGER in, AIG certificate out); unscoped. |
| [Boolean optimization / counting](docs/plan/families/boolean-optimization/README.md) | not entered | no input formats. |

Two standing cautions. **Our reference is not the frontier** in several
divisions — OpenSMT, Yices2 and SMTInterpol lead some logics we score against
cvc5, so "parity" means parity with the named reference
([survey](docs/research/02-ecosystems/competition-landscape-2026-09/README.md)).
And **a division without an established cause gets a census, not a slice.**

## Workstream state

All tracks except ENG are `PAUSED` since `a38d5f5da` (2026-09-17) with nothing in flight;
the state column is what a resuming lane inherits.

| Track | State | Boundary |
|---|---|---|
| SOL — solver parity | `PAUSED`; A13 queue closed 2026-09-17 (ADR-2147 and ADR-2148 shipped, ADR-2134 and ADR-2149 OFF) | Every measured number is on an old frame; SOL-1 re-measure gates any new scoring. |
| LIB — library / flywheel | `PAUSED`; L0–L4 phases done through S6, C3, G5, D5 (2026-08-30/31) | The loop has closed by hand, never automatically (LIB-1); statement families not started (LIB-2). |
| EVD — evidence and Lean | `PAUSED`; Lean chair's Next Ten all ticked; BatSat removed (ADR-1910) | QF_BV evidence last measured 2026-08-17; SOS fallback still present. |
| CON — consumers | `PAUSED`; the 2026-09-16 improvement lists closed for Axeyum (16/16) | Glaurung's default-backend decision is open (CON-1); cindergraph and Glaurung are pushed by the user only. |
| ENG — hygiene | `TODO`; planning consolidated 2026-10-05 (lanes archived, size gate fixed) | 25 gates red when run alone on `a38d5f5da` (ENG-1); 198 agent worktrees and 14 unmerged branches (ENG-2). |

Public documentation is guarded rather than tracked: all 261 Cargo examples and
the consumer 48-case aggregate are checked by `scripts/check-parity-docs.py`
and `scripts/gen-example-inventory.py`.

## Resume protocol

1. Read this file first. Do not reconstruct priority from dated notes, archived
   lane files, branch names, or worktree age.
2. Verify live state (`git status --short --branch`, `git fetch origin`,
   `git rev-parse HEAD origin/main`, `git worktree list`). Re-derive any
   baseline you will score against; the boards quoted in Status are snapshots.
3. Pick the first unblocked item of the relevant track in **Next Actions**
   (P0 work preempts). Read its linked detail and the
   [foundational DAG](docs/research/08-planning/foundational-dag.md) before
   editing.
4. Open a lane file `docs/plan/status/<lane>.md` naming the item ID (e.g.
   `SOL-2`), with a `lane-status` block and landed rows
   ([format](docs/plan/status/README.md)). Work in an isolated worktree; one
   writer per branch.
5. Iterate on the narrowest relevant tests; run the aggregate gate once on the
   finished branch and confirm nonzero test counts. Commit with
   `scripts/lane-commit.sh`; merge and push per
   [multi-agent-operations](docs/contributor-guide/multi-agent-operations.md).
6. When the item meets its exit criterion (or is refuted), mark the lane `DONE`,
   **move the file to `docs/plan/archive/lanes/`**, update the item's line in
   the track here if its state changed, and run `python3 scripts/gen-plan.py`.
   Keep at most ~25 active lane files.

## Planning rules

- **One mutable tracker.** `PLAN.md`, generated from `docs/plan/global/` and
  active lane files. `STATUS.md` is a pointer; no root `TODO.md`; no other
  document may claim project-wide priority.
- **Dated notes are evidence, not queue.** A note under `docs/plan/` (stock-takes,
  gap logs, "what to build", improvement lists, roadmaps) records what was
  measured and proposed on its date. Anything still open from it is either an
  item here or not scheduled.
- **Labels.** Items are `SOL-n`, `LIB-n`, `EVD-n`, `CON-n`, `ENG-n`. Older
  labels (A1–A13, L0–L4, S1–S12, C/D/G phases, MOS-, W-, chair "Next Ten") are
  historical; resolve them through [`docs/plan/CATALOG.md`](docs/plan/CATALOG.md) and the archive.
- **Lane lifecycle.** A lane file exists only while its item is active. On
  `DONE` it moves to `docs/plan/archive/lanes/`; at most ~25 are active.
- **Evidence outranks prose.** Benchmark TSV/JSON, generated matrices, test
  output, Git objects and remote refs decide status; correct prose that disagrees.
- **Wrong verdicts preempt everything (P0):** a wrong sat/unsat, a crash, data
  loss, or a gate that cannot fail is reproduced, root-caused, regressed and
  repaired before any breadth or performance item.
- **No false green.** A focused pass is not a full gate; a running job is not a
  pass; a local commit is not integration; a pinned-list gain alone ships nothing
  (the ship criterion is 0 stable losses, 0 flips, ≥ 1 stable gain on pinned
  and held-out).
- **No journal growth.** Global sections carry state, order and exits; detail
  goes in a dated note or artifact. `scripts/check-plan-authority.py` caps
  `global/` at 32,000 bytes and each lane file at 3,000.
- **Decisions require ADRs** for public operators, rewrites, encodings,
  backends, evidence artifacts, logic fragments, and priority-changing
  architecture.
- **Determinism and replay are promises:** stable order, explicit seeds and
  limits, original-term SAT replay, independent UNSAT checking.
- **Graph rank is advisory.** Degree, centrality and cost estimates never bypass
  fact-frontier legality, held-out isolation, or the theorem-credit contract.
- **Proof data does not leak into autonomous discovery:** proof/value edges may
  sequence work but are excluded from producer inputs and autonomous credit.

## Durable detail map

- **History:** [`docs/plan/CATALOG.md`](docs/plan/CATALOG.md) (every dated plan note, its date, what
  superseded it); [`docs/plan/archive/`](docs/plan/archive/README.md) (lane files
  under `lanes/`, the replaced global sections under `global-2026-09-17/`).
- **Measurements:** [`PARITY.md`](bench-results/PARITY.md) (read the latest
  entry per division by solver commit), [`SCOREBOARD.md`](bench-results/SCOREBOARD.md),
  [families](docs/plan/families/README.md),
  [proof-gap matrix](docs/plan/generated/proof-gap-matrix.md),
  [capability matrix](docs/research/08-planning/capability-matrix.md).
- **Foundations:** [roadmap](docs/research/08-planning/roadmap.md),
  [foundational DAG](docs/research/08-planning/foundational-dag.md),
  [research questions](docs/research/08-planning/research-questions.md),
  [ADR index](docs/research/09-decisions/README.md),
  [2026-08-27 architecture review](docs/research/11-design-review/2026-08-27-architecture-review.md).
- **Mathematics and Lean:** [math department](docs/math-department/README.md)
  (chairs, [CAS](docs/math-department/13-computer-algebra.md),
  [Lean](docs/math-department/14-lean-lang.md)); fact ledger `artifacts/facts/`
  (`scripts/validate-facts.py`).
- **Strategy, frozen history:** `docs/refactor-2026-08/`,
  `docs/mathematics-2026-08/`, [`docs/formalized-math-2026-08/`](docs/formalized-math-2026-08/05-throughput.md)
  — read for reasoning, not for queue.
- **Working practice:** [contributor guide](docs/contributor-guide/README.md),
  [multi-agent operations](docs/contributor-guide/multi-agent-operations.md),
  public summary [`PROJECT-STATE.md`](docs/PROJECT-STATE.md).

## Consolidation record

### 2026-10-05

`PLAN.md` had grown to 75,717 lines and its global sections were three to seven
weeks stale. The 770 lane files moved to `docs/plan/archive/lanes/`; the replaced
sections are kept verbatim in `docs/plan/archive/global-2026-09-17/`; A1–A13
and L0–L4 became five tracks. Stale claims corrected, each checked against the
tree at `a38d5f5da`:

- The header said "last consolidated 2026-08-13" and cited A5-era SHAs.
- Status and Workstream quoted 2026-08-21 and 2026-09-05 parity numbers; every
  division has a 2026-09-11 ledger entry, and the 09-17 board is newer still.
- A13 read `PAUSED` with items 1–4 open; all four closed on 2026-09-17
  (`f7cd4195f`, `aa4ea0b6b`, `aab5d2db7`, `4d7c61ad5`). Its item 5 said the
  frame was 313 commits behind; it is now 425.
- A12 asked for a `CdclT` ADR and BatSat retirement; ADR-1908 and ADR-1910 are
  both accepted, and BatSat is out of `Cargo.lock`. Only phase B4 is left.
- L0–L4 read `TODO`; the phase lane files report S0–S6, C0–C3, G0–G5, D0–D5
  done on 2026-08-30/31. Only D6, C4 and C5 remain.
- A9 listed four open Lean items; `14-lean-lang.md` ticks all ten.
- Families said QF_RDL had "fourteen" unexplained files; the ledger gap is 2.
- The math chair's "Next Five" landed on 2026-09-06 and was never ticked.

### 2026-08-05

Removed two conflicting append-only root journals and one subsidiary live
tracker, made this file the only project-level authority, and corrected five
stale claims (CAS wave 24, an August-1 resume block, seven-vs-eleven divisions,
T3.5 ordering, PLAN-vs-STATUS authority). Detail is in Git history.
