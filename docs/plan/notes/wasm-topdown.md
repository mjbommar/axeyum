# WASM top-down implementation — 2026-12-11

The user replaced the earlier expansion objective with: **carefully and
comprehensively work top-down to implement all relevant axeyum functionality in
axeyum-wasm**. Existing validated work remains part of this objective. Completion
requires a capability/workflow audit and implemented, verified routes for all
relevant functionality; passing the current integration batch is not completion.

## Authoritative baseline

The initial inventory comes from actual Cargo metadata, the wasm32 normal
Cargo dependency graph, binding source and generated local package declarations.
External evidence is retained at `/var/tmp/axeyum-wasm-top-down-workspace-inventory-v3.json`
and `/var/tmp/axeyum-wasm-top-down-runtime-dependencies-v1.txt`. There are 27 workspace
packages and16 selected runtime providers. Native providers not selected include
EVM, machine/evidence, property, verification, search and scenarios; Python,
macros and benchmark packages require explicit relevance/portable-core review.
Compilation, linkage, exposed operations, and full native-feature support are
separate facts. No package is excluded merely because today's graph omits it.

The binding source has 12 free-function exports plus CnfSession. The first
inventory observer incorrectly stopped at the first cfg(test) attribute, which
can guard an import or helper; v2 corrected the scan and reconciled it with
actual JavaScript exports. The ignored local TypeScript file lacks CnfSession,
cnf_session_json and solve_cnf_json present in JavaScript. This is an observed
local bundle mismatch, not evidence about any published distribution. The
primary rebuild must replace both declaration files as well as JavaScript/WASM.

The imported CAS catalog has 57 top-level entries; several contain nested domains.
The historical CAS capability table provides 38overlapping area rows. The initial
checklist in `/var/tmp/axeyum-wasm-cas-area-exposure-checklist-v1.json` records 20
partial catalog mappings, 12unmapped rows, 3related paths needing function tracing,
2replay-only areas and 1then-isolated homology candidate. It does not measure a
percentage. The 40–60percent CAS-breadth estimate communicated to the user is an
unmeasured planning hypothesis; it is not a completion criterion or native API
coverage result. These dated observations precede this integration commit.

## Portability finding

`/var/tmp/axeyum-wasm-topdown-portability-v1.py` uses a fresh mutable NAS cache,
8GB/no-swap, locked offline wasm32 library checks for seven runtime-consumer
packages on unchanged candidate sources. It FAILED with four E0308 diagnostics:
search passes std::time::Instant to CNF APIs expecting web_time::Instant on
wasm32. Native compilation had passed. This establishes a target-specific type
boundary issue, not a mathematical defect or an invalid-certificate acceptance.
The failure, source frame, log and receipt are retained. Follow the existing
ADR-0017 clock policy, then rerun portability/native checks. Compilation alone
will not establish browser execution, thread/I/O suitability or API admission.

## Implementation order and evidence

1. Finish the reviewed normal-form/homology integration and full primary bundle.
2. Repair search clock portability and review other unselected runtime providers.
3. Map complete user workflows and native operation families, including model and
   evidence inspection, structured inputs, CAS and domain consumers. Record
   unsupported cases and reasoned relevance dispositions; do not substitute a
   syntactic public-function denominator for actual reachability.
4. Implement missing relevant contracts in dependency order after reviewing the
   foundational DAG and required ADRs. Admit decoding, native growth, retained
   output and replay cumulatively; preserve exact values and typed unknown.
5. Verify real wasm32 debug/release execution in Node/Chromium and relevant
   worker/UI paths, plus appropriate native controls and final-source gates.

The workspace-wide mappings remain incomplete. Current receipts are finite test
and replay evidence, not universal correctness or new kernel admission.

The [dated workspace inventory](../../research/11-design-review/2026-12-11-wasm-topdown-inventory.json) records the package baseline and explicit pending mappings. It is evidence, not a replacement for the generated plan.

## Search clock implementation — 2026-12-11

The isolated portability child of e7af2935f now follows ADR-0017: search
uses std::time::Instant on native targets and web_time::Instant on wasm32
through one private alias shared by harness, multiplicative-circuit and
certification timing. The initial four E0308 failures remain retained.
No checker algorithm or result semantics changed; target compilation, native
search tests and browser behavior still require their own evidence.

Primary e7af2935f post-integration hygiene exited0: generated trackers,
shape duplication, partition edges and kernel projection all reported current/ok.
Pinned inventories were explicitly n/a-empty; no overall aggregate pass inferred.
Clock implementation changes only target-specific imports and the existing
web-time workspace dependency edge; Cargo.lock changes by one dependency entry.
The implementation checkpoint is committed before validation; native and target
results remain pending and must be recorded separately.

## Search clock validation — 2026-12-11

Both controllers completed with exit0 on implementation4752e612c, source frame
b19653f228ce1cb6d88de62a00ab4ab21775132d6d18af8bc9e4ece9a7c97778.
The target check selected EVM, machine, machine-evidence, verify, property,
search, scenarios and axeyum-wasm together and reconciled all eight wasm32
library artifact records. Native release all-target Clippy passed; all152 search
library tests passed (zero failed/ignored), with binary listing and execution
populations equal. The retained binary SHA256 is
9d753f6dfce5741ea8a900fcd4bdbf6012ac15b6cc75908cc8eb1a18baa91d85.
External receipts: /var/tmp/axeyum-wasm-topdown-portability-v2-receipt.json and
/var/tmp/axeyum-wasm-search-clock-native-v1-receipt.json. Their source frame and
HEAD agree; neither establishes browser execution or new public APIs. The
original failed portability probe remains preserved. Full primary package
regeneration, runtime checks and aggregate gates remain pending.

## Workflow/provider map — 2026-12-11

The [workflow map](../../research/11-design-review/2026-12-11-wasm-workflow-map.md)
assigns roles to all27 workspace packages and orders remaining work from typed
problem construction through transformations, solving, evidence and domain
consumers. Python/macros/CLI are host adapters; their underlying capabilities
remain on the parity checklist rather than being excluded. This is a high-level
source review, not an operation-level reachability census or coverage percentage.
The next foundation is admitted typed IR construction/import and inspection;
query/planning/lowering and consumer contracts depend on it.
Primary source2bc4c6be3 remains frozen under complete package validation while
this map is prepared in an isolated child. No package/runtime pass inferred.

## Primary validation running — 2026-12-11

Primary2bc4c6be3 is frozen. Package controller
/var/tmp/axeyum-wasm-primary-package-v1.py (PID391967; exec83242) passed debug
wasm32 build, target Clippy and actual Node8715; Chromium/UI/release remain
pending. It preserves the old package and replaces every generated output,
including both declaration files, checking generated hashes and CNF API names.
Its mutable Cargo target is /var/tmp/axeyum-wasm-primary-package-target-v1;
never confuse this with older immutable archived-cache symlinks.
Postmerge hygiene exec6888 is still running the real constructed shape check;
no skip or pass inferred. Full actual just check controller
/var/tmp/axeyum-wasm-primary-aggregate-v2.py (exec93687) waits for package exit0,
then builds authentic kernel-test/benchmark prerequisites and runs the unchanged
aggregate. Earlier aggregate exit1 remains unresolved until actual new results.
The review /var/tmp/axeyum-wasm-typed-ir-boundary-review-v1.json retains source
hashes and ownership, expansion-admission, memo-invalidation and scoped-command
observations for the next typed IR contract; no new API is implemented by it.

## Typed term implementation checkpoint — 2026-12-11

ADR-5200 defines owned admitted DAGs before query/consumer extensions. The
isolated ir_json slice constructs Bool/BitVec primitives, variables, explicit
unary/binary operations, ite, extraction and concatenation; closed terms use
native memoized evaluation. Input indices name earlier request nodes, while
native canonical indices remain diagnostic. Exact full-width binary strings
preserve widths on both sides of128. Symbol dependencies remain unevaluated
unknown; no SAT/proof admission claim. Request bytes, nodes, width, depth and
cumulative bit/work estimates are checked before native construction. Oversized
input is declined before hashing. Five new ordinary host tests cover totality,
sharing/type distinctions, invalid references/literals, independent resource
populations, bit order and source binding. They are written, not yet run.
Native/target Clippy, nonzero host tests, admission controls, actual browser/Node
and full generated declarations remain required before this slice is validated.
Primary package and aggregate pins remain unchanged in the separate checkout.

## Primary package complete; typed-term test review — 2026-12-11

Primary2bc4c6be3 frame576e04b3740f5b055091800e1bf8193f286e5cb133be57e15b2e7f6736b08a50:
both actual profiles PASS Node8715/Chromium8715/UI372. Independent source,
14stage log/artifact and complete declaration-name reconciliation PASS;
installed release bytes match all four generated files. External audit:
/var/tmp/axeyum-wasm-primary-package-independent-v1-audit.json. Postmerge
hygiene0 includes real constructed shape and projection checks. Aggregate v2
has started authentic prerequisite builds, not yet an aggregate pass.

Typed-term ec1c44f24 frame97ac45bd3097b30756eac5dd354185cd8745e02d93bf224d64d801c04f83e8bc:
native all-target Clippy, five focused tests and all230 binding tests PASS,
zero failed/ignored; listing/event populations equal. Retained binary SHA256
c52b31127573e6777f8830c96a3cc720052adce7eb30ed80d15f494620cbb8a7.
Target all-target Clippy also PASS. Neither establishes actual WASM execution.

Review found the positive concat example's identical operands could not detect
an operand swap. This checkpoint changes only test bodies: unequal high/low
operands and distinct true/false conditional arms; production prefix unchanged.
No native engine defect was demonstrated. Runtime/control v1 waiters were
retired before work while native validation was still pending; exit1/retirement
receipts preserve their unstarted status, not pass/failure measurements.
External v2 cases add independent literal SHA256 comparisons and conditional
cases, with a pre-execution authority of3464 checks; v1 authority3454 retained.
Fresh v2 native/target, runtime and guard-controller scripts are prepared but
not yet launched at this checkpoint. No current corrected-test result inferred.
