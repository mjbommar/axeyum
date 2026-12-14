# Lane: uscode-lift-uslm — U.S. Code lifted from OLRC USLM XML

<!-- plan-section: lane-status -->

**USLM lift (`WIP`, uscode-lift-uslm, 2026-12-14).** `scripts/uscode_uslm.py`
lifts USLM sections and whole titles into `axeyum.uscode.lifted/v2` from markup
only (status and transfer redirects, tables, footnote anchors, typed notes,
source credit, enacting Act, linked references). 18 U.S.C. § 1030 agrees with
the GovInfo lift on all 104 provisions (15 texts differ in quote style only);
Title 2 at release point 119-142 is summarized (1,612 sections). Gates: 18
tests, 14 mutation guards, two check.sh freshness steps. Next: resolve
Act-relative words ("this title", "this Act") to the recorded enacting Act's
unit. Not covered: the 29 internal references v1 resolves from prose carry no
USLM markup, so v1 stays their source. Detail:
[`docs/rules-as-code/uscode/README.md`](../../rules-as-code/uscode/README.md#lifting-from-uslm-olrc-release-points).

<!-- plan-section: landed-changes -->

| 2026-12-14 | `a9ab91e93` | Rechecked all 104 provisions against GovInfo and passed all 18 USLM tests. |
| 2026-11-27 | `94f9d37ee` | USLM lifter (`scripts/uscode_uslm.py`): § 1030 v2 lift and GovInfo diff, Title 2 summary, 18 tests, 14 mutation guards. |
