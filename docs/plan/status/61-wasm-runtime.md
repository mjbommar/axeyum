# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-09; CON consumer work, user-directed).**
Validated5a1cf3881/ADR3450: standalone CNF evidence admission. Workspace6036/0/15
across25 non-kernel populations, full solver2010/0/0, debug/release target build/
Clippy, Node/Chromium7081 each, playground124 each,19 mutations kill1 each.
The earlier native kernel frame passed2654/0/1 across all2655 actual names;
CAS now changes below, so that completed frame is historical, not current proof.
Full scope/history in [notes](../notes/wasm-runtime.md).

Current ADR3500: native prerequisites for permutation-group WASM functionality.
Shared deterministic Schreier-Sims producer admits degree/work/image/word/node
volume before growth. Default constructors use an unconfigured budget; bounded
queries share one cumulative budget with no refunds. Identity checks avoid
identity allocation; orbit traversal avoids generator clones.
Independent order replay now checks canonical Schreier closure, terminal
stabilizer triviality and original-generator inclusion, in addition to prior
word/orbit/product checks. Relative nonmembership requires fixed prefixes;
orbit/stabilizer replay requires common action and ambient-group membership.
Signed-code inversion/decoding is total for the existing encoding.
New controls use native valid receipts and ordinary mathematical predicate
questions; no forged certificate, trigger or reproduction is constructed.
Current focused89 tests and all-target CAS Clippy pass. Native full CAS
intermediate2191/0/11 passes; final source-captured audit68094 runs after minor
helper/control refinement. Mutation18929:25 controls, admission14 already kill1
each from green11 baseline; chain/origin/index/code suites pending. Logs prefix
/var/tmp/axeyum-wasm-permgroup-.
No full native/CAS/kernel or WASM validation claim for this increment yet.
Native source is frozen through current local gates; do not start a new kernel
frame until the source-captured CAS audit and all mutations pass. No gate is restarted
because an observation times out.

Next: finish native controls/gates, then add the WASM group domain, explicit
receipt codec, input/output admission and browser examples/checks. Keep native
Schreier-Sims rather than restrict exposure to low-degree enumeration.
Other checker/elimination/cloning/pool/wide-symbolic-statistics routes remain.
Broader WASM objective is active; no performance or completion claim.
