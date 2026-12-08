# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-08; CON consumer work, user-directed).**
Exposed full SMT-LIB/sessions/optimization, scalar CAS,24 matrix operations,
Lean admission, CNF evidence and typed solver controls. Added arbitrary-size
integer_gcd with statement-bound, independently verified Bézout receipts.
Number-theory review reproduced/fixed MIN/-1 extended-GCD panic and a primality
range mismatch (12 bases implementing the 13-base bound); base41 now matches
the documented exclusive range (ADR-2213). Ordinary GCD fast path preserved.
Current WASM347 Node/Chromium checks; playground44; binding25; clippy pass.
Current native CAS release2151 passed,11 ignored; ntheory18 passed. Four new
mutants each killed one intended test; earlier four controls also passed.
Prior CNF648/depth3, SMT-LIB/session102+34 and string gates158 passed.
Non-kernel workspace release completed exit0:5889 passed across25 binaries,
15 ignored; its CAS/binding artifacts predate this integer increment.
Kernel exact-name batches have352/2655 tests covered so far; runner726797 is
live. Its static binary predates the new CAS dependency fixes. Whole workspace
retries terminated earlier, not green; no current aggregate pass claimed.
Next: commit integer increment; finish remaining capability/recursion review,
release-artifact/runtime audit and required gate populations including dispatch.
[Review and measurements](../notes/wasm-runtime.md).
