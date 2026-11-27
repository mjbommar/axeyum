# Lifting the U.S. Code

A rule model is only as trustworthy as its link to the text it encodes. This
directory holds the first step of that link: a U.S. Code section lifted from its
published rendering into a computable object that a rule model can be checked
against.

```text
sources/USCODE-2023-title18-partI-chap47-sec1030.htm   GovInfo rendering (input, committed)
lifted/usc-t18-s1030.json                              lifted section, v1 (generated, committed)
sources/usc18@119-142-s1030.xml                        OLRC USLM excerpt (input, committed)
lifted/usc-t18-s1030.uslm.json                         lifted section, v2 from USLM (generated, committed)
lifted/usc-t18-s1030.diff.json                         GovInfo v1 against USLM v2 (generated, committed)
lifted/usc-t02@119-142.summary.json                    counts for the whole-title lift of Title 2 (generated, committed)
```

Regenerate and check:

```sh
python3 scripts/uscode_lift.py \
  docs/rules-as-code/uscode/sources/USCODE-2023-title18-partI-chap47-sec1030.htm \
  docs/rules-as-code/uscode/lifted/usc-t18-s1030.json [--check]
```

## What is lifted

The input is the GPO HTML rendering that GovInfo publishes for each section
(here 18 U.S.C. § 1030, United States Code 2023 Edition, current through
2024-01-03; SHA-256 recorded in the output). The lift records only structure the
text states explicitly. It does not interpret the law.

| Component | § 1030 | What it is |
|---|---:|---|
| `provisions` | 104 | The outline: 10 subsections, 32 paragraphs, 39 subparagraphs, 15 clauses, 8 subclauses, each with a USLM-style identifier (`/us/usc/t18/s1030/c/4/A/i/VI`), its citation, its own text, any trailing flush text, and editorial footnotes. |
| `cross_references` | 29 internal, 14 external | Internal references resolved to 49 provision targets, including relative ("subparagraph (B)"), anchored ("subparagraphs (A) or (B) of subsection (a)(5)"), and ranged ("subclauses (I) through (VI) of subparagraph (A)(i)") forms. External references keep their citation (`15 U.S.C. § 1602(n)`, `Federal Reserve Act § 25(a)`). |
| `definitions`, `term_uses` | 13 terms | Each "the term X means" in (e), and every provision whose text uses the term (longest match first, so "protected computer" is not also counted as "computer"). |
| `quantities` | 20 | Dollar thresholds with their comparator, imprisonment maxima, periods, and counts, each attached to the provision that states it. |

## Using the lifted section

[`scripts/uscode_query.py`](../../../scripts/uscode_query.py) answers questions
directly from the lifted object. Three that matter for § 1030:

```text
$ python3 scripts/uscode_query.py docs/rules-as-code/uscode/lifted/usc-t18-s1030.json quantities --kind money_usd
18 U.S.C. § 1030(a)(4): money_usd <= 5000   "not more than $5,000"
18 U.S.C. § 1030(c)(2)(B)(iii): money_usd > 5000   "exceeds $5,000"
18 U.S.C. § 1030(c)(4)(A)(i)(I): money_usd >= 5000   "aggregating at least $5,000"
```

One section states the same amount with three comparators. A rule author who
transcribes "$5,000" without its comparator is wrong at exactly $5,000 in at
least one of the three places.

```text
$ python3 scripts/uscode_query.py docs/rules-as-code/uscode/lifted/usc-t18-s1030.json cited-by c/4/A/i
18 U.S.C. § 1030(c)(4)(A)(i) and its descendants are cited 3 times:
  18 U.S.C. § 1030(c)(4)(B)(i)  "subclauses (I) through (VI) of subparagraph (A)(i)"  -> …(I), …(II), …(III), …(IV), …(V), …(VI)
  18 U.S.C. § 1030(g)  "subclauses (I), (II), (III), (IV), or (V) of subsection (c)(4)(A)(i)"  -> …(I), …(II), …(III), …(IV), …(V)
  18 U.S.C. § 1030(g)  "subsection (c)(4)(A)(i)(I)"  -> …(I)
```

The six harm factors are defined once and reused twice, by the felony maximum
for (a)(5)(A) and by the civil action, and the two reuses take different subsets.
A rule model can encode the factors once and let both consumers depend on that
encoding; the lifted references are what make the dependency checkable.

```text
$ python3 scripts/uscode_query.py docs/rules-as-code/uscode/lifted/usc-t18-s1030.json term "protected computer"
defined: 18 U.S.C. § 1030(e)(2) ("protected computer" means)
used in 10 provisions:
  18 U.S.C. § 1030(a)(2)(C)
  …
```

The rule compiler [`scripts/rules_ir.py`](../../../scripts/rules_ir.py) uses the
same object to gate a rule model: anchors must occur in their provision, numeric
literals must match the provision's quantities and comparators, dependencies
must follow structure, references, or defined terms, and every reference leaving
a modeled provision must be consumed or scoped out. The worked example is
[Computer Fraud and Abuse Act V0](../examples/cfaa-1030-v0/README.md).

## Extraction hazards met in § 1030

Each of these produced a wrong lift on the first attempt and is now handled and
documented in `uscode_lift.py`:

- **Footnote markers inline with text.** GovInfo places superscript footnote
  anchors in the text ("subclauses⁵ (I), (II)…"); stripped naively they become
  "subclauses 5 (I)". The lift removes the markers and keeps the footnote bodies
  ("So in original. Probably should be 'subclause'.") as editorial metadata on
  the provision: 7 such notes in § 1030.
- **Ambiguous enumerators.** "(i)" is a subsection in § 1030(i) and a clause in
  § 1030(c)(2)(B)(i); "(I)" is a subparagraph in § 1030(e)(4)(I) and a subclause
  in § 1030(c)(4)(A)(i)(I). The lift assigns each enumerator by whether it
  continues an open sequence or opens the first child of the deepest open level,
  and fails on any enumerator that fits more than one level.
- **Combined enumerators.** "(5)(A) knowingly causes…" opens paragraph (5) and
  subparagraph (A) in one line; (5) has no text of its own.
- **Flush text.** "shall be punished as provided in subsection (c)" follows the
  list in (a) and belongs to (a), not to (a)(7)(C).
- **References into other laws.** "paragraphs (1) and (3) of section 1(b) of
  the International Banking Act of 1978" names paragraphs of another statute and
  must not resolve inside § 1030; "section 25 or section 25(a) of the Federal
  Reserve Act" coordinates two sections of the same Act, so the bare "section 25"
  is not 18 U.S.C. § 25.
- **Capitalized terms.** The defined term "State" must not match inside
  "United States".

## Lifting from USLM (OLRC release points)

[`scripts/uscode_uslm.py`](../../../scripts/uscode_uslm.py) reads the USLM XML
that the Office of the Law Revision Counsel publishes for each release point.
USLM states what the GovInfo path infers: every unit has an `identifier`, a
`num`, its own `chapeau` / `content` / `continuation`; a section has `@status`,
notes typed by `@topic`, a `sourceCredit` whose `ref` elements name the laws,
and `ref href` links. The lift reads only markup. It does not read prose (no
keyword lists or regular expressions over statute text); the words "this
title", "this Act", "this joint resolution" stay unresolved, and the lift
supplies the enacting Act and its unit that a later step resolves them to.

```sh
# Fetch (pinned SHA-256; public, no login; generic user agent). The files land in
# corpus/public/uscode/uslm/<release>/, the gitignored public-corpus tier.
python3 scripts/uscode_uslm.py fetch 119-142 2 18

# One section, from the release zip or from a committed excerpt (same v2 shape).
python3 scripts/uscode_lift.py docs/rules-as-code/uscode/sources/usc18@119-142-s1030.xml \
  docs/rules-as-code/uscode/lifted/usc-t18-s1030.uslm.json [--check]
python3 scripts/uscode_uslm.py excerpt corpus/public/uscode/uslm/119-142/xml_usc18@119-142.zip \
  /us/usc/t18/s1030 docs/rules-as-code/uscode/sources/usc18@119-142-s1030.xml [--check]

# A whole title: the full lift (16 MB for Title 2) stays in the corpus tier;
# the counts are committed.
python3 scripts/uscode_uslm.py title corpus/public/uscode/uslm/119-142/xml_usc02@119-142.zip \
  corpus/public/uscode/lifted/usc-t02@119-142.json \
  --summary docs/rules-as-code/uscode/lifted/usc-t02@119-142.summary.json [--check]

# GovInfo v1 against USLM v2 for the same section.
python3 scripts/uscode_uslm.py diff docs/rules-as-code/uscode/lifted/usc-t18-s1030.json \
  docs/rules-as-code/uscode/lifted/usc-t18-s1030.uslm.json [--out FILE [--check]]

python3 -m unittest scripts.tests.test_uscode_uslm      # 18 tests
python3 scripts/tests/mutation_controls.py uscode-uslm  # 14 guards, each kills >= 1 test
```

The excerpt is the section's bytes from the release XML, wrapped in the
document's own `uscDoc` start tag and `meta`; its header comment records the
zip, member, both SHA-256s and the byte range, and `excerpt --check` re-derives
it. An excerpt has no chapter context, so `section.containers` is empty there.

### The v2 object (`axeyum.uscode.lifted/v2`)

Provisions keep the v1 shape (`id`, `parent`, `level`, `enumerator`,
`citation`, `text`, `footnotes`, `continuation`, `children`); `level` is the
USLM element name (`subsection` … `subclause`, `item`, `subitem`, `level`).
New or changed fields:

| Field | Where | From markup |
|---|---|---|
| `heading` | provision, section | `<heading>`; v1 kept headings inside `text`. |
| `status` | section (`current` when absent), provision (only when present) | `@status`: `repealed`, `omitted`, `transferred`, `renumbered`. |
| `status_refs` | section | `ref href`s in the heading of a removed section (the repealing law). |
| `transferred_to`, `redirect` | section | USC `ref href`s in the `codification` notes of a `transferred` / `renumbered` section; `redirect` follows the chain within the title (`complete` when it ends at a current section). Missing or several targets are diagnostics, never guessed. |
| `tables` | provision, section | XHTML `<table>` (or USLM `layout`): `rows[].part` (`head`/`body`/`foot`), `rows[].cells[].text` (each cell a quotable unit, with its own `refs` / `footnote_anchors`), `offset` into the field where the table sits. |
| `footnote_anchors` | provision, section | `ref class="footnoteRef"`, and a bare `<sup>N</sup>` that repeats footnote N of the same section, removed from the text; `{field, footnote, marker, offset}`. A `<sup>` that is a fraction numerator (`<sup>1</sup>⁄<sub>12</sub>`) stays text; any other `<sup>` stays text and is reported. |
| `notes` | top level | Every section note: `topic` (`@topic`), `group` (`editorialNotes` / `statutoryNotes` from the preceding cross-heading), `heading`, `text`, `refs`; footnotes are notes with `topic: "footnote"` and `anchors`. |
| `source_credit` | top level | The credit split at each `/us/pl/…` or `/us/act/…` ref into `laws[]`: `act` (`/us/pl/99/177`, `/us/act/1914-06-04/ch103`), `unit` parsed from the href (`[["title","II"],["section","256"]]`), `date`, `statutes` (`/us/stat/…`), and the group's raw `text`. |
| `enacting_act` | top level | The first law in the credit (OLRC lists the enacting law first), with its unit: the referent for Act-relative words. |
| `cross_references` | top level | Every `ref href` in statute text: `from`, `field`, `offset`, `raw`, `href`, `scope` (`internal`, `title`, `usc`, `law`, `statute`), `exists` (checked for `internal`; the title lift checks `title`), `unresolved`, and in a title lift `target_status` / `redirect` when the target section was removed. |
| `diagnostics` | top level | `unknown_element`, `unknown_class`, `unmatched_sup`, `footnote_unresolved`, `missing_identifier`, `transfer_target_missing` / `_ambiguous` / `_dangling`. |

The inline whitelist is `ref date inline span b i sub sup br a`; `inline` may
carry `small-caps`, `span` may carry `date`. The OLRC XHTML's publisher element
`<cap-smallcap>` is, in USLM, `<inline class="small-caps">`. The GovInfo path
now has its own whitelist (`a sup cap-smallcap i em b strong span br`) and fails
the lift on any other element instead of stripping it; § 1030 is unchanged.

`definitions`, `term_uses` and `quantities` are not produced from USLM: USLM has
no markup for them, and the v1 extractors read prose. `uscode_query.py` answers
`summary`, `show` (with table rows), `cites`, `cited-by` and `notes` on a v2
object and refuses `term` / `quantities`.

### 18 U.S.C. § 1030: GovInfo against USLM

`lifted/usc-t18-s1030.diff.json` (GovInfo 2023 edition, current through
2024-01-03; USLM release point 119-142):

- 104 provisions in both, same identifiers, levels and parents; flush text on
  (a) in both; footnotes on the same 7 provisions, same bodies.
- 15 provision texts differ, all in quote style only (GovInfo prints `"` and
  `'`, OLRC `“ ” ’`); 0 differ otherwise.
- USLM links 8 references, all leaving the section (`15 U.S.C. 1681`,
  `52 U.S.C. 30101(1)`, …). The 29 internal references v1 resolves from prose
  ("subsection (c)") carry no markup in USLM, so v1 remains the source for them.
- USLM adds: 6 footnote bodies as anchored notes, 5 typed notes, the source
  credit (13 laws), and the enacting Act, Pub. L. 98–473, title II, § 2102(a).

### Title 2, release point 119-142

From `lifted/usc-t02@119-142.summary.json`:

| | USLM 119-142 | Title 2 log (XHTML, 118-41) |
|---|---:|---:|
| Sections | 1,612 | 1,609 |
| in force (`current` / "text") | 1,028 | 1,025 |
| transferred (XHTML: "empty") | 370 | 370 |
| repealed | 153 | 153 |
| omitted | 61 | 61 |
| in-force sections with notes | 905 | 904 |
| sections with footnote markers | 102 | 102 |
| sections with statute tables | 2 (§ 631, § 904) | 2 |
| small capitals in statute text | 47 `inline.small-caps` | 47 `cap-smallcap` |

On the 1,609 sections both sources share, status agrees on every one; the three
extra sections (§ 1828, § 5607, § 6161) were enacted after 118-41. (The OLRC
site served only the current release point on 2026-11-26, so the comparison is
across releases; the 2023 XHTML numbers are from that project's log.)

- Transfers: 369 of 370 transferred sections have a target in their
  codification note. 365 have exactly one: 319 redirect to an in-force Title 2
  section, 33 to other titles (32 to Title 52, outside this lift), and 13 to
  Title 2 sections that were later repealed (several inside repealed ranges such
  as §§ 5126–5129), so a citation to the old number ends at a repeal, not at
  text. §§ 59c, 65e, 125a and 1201 cite two sections each and are reported as
  ambiguous, not resolved; §§ 701–709 name only "the Appendix to Title 5" in
  prose and are reported (`transfer_target_missing`).
- Footnotes: 124 bodies, 195 anchors (a body repeated by bare `<sup>` anchors
  each place). One fraction, 4579(c)(2)(B) `1⁄12th`, stays text.
- Notes by kind: codification 1,076, amendments 422, effective date of
  amendment 417, removal description 383, miscellaneous 381, references in
  text 241, effective date 242, change of name 104, prior provisions 66, short
  title of amendment 46, short title 24, transfer of functions 23, and 8 rarer
  kinds; 124 footnotes.
- Enacting Acts: 1,028 credits, 1,004 linked; 992 sections have an enacting law
  (837 public laws, 155 pre-1957 acts) across 251 distinct laws; 24 credits cite
  only the Revised Statutes or similar without a link and are listed.
- References: 1,639 `ref href`s in statute text (747 to Title 2, 498 to other
  titles, 199 to public laws, 195 to the Statutes at Large). None dangles; 8
  point at removed sections, among them § 1435(a)(3)'s heading "Section 1207a of
  this title", which falls in the repealed range §§ 1203–1218. Of 12,262 refs in
  notes, 56 point at Title 2 units that no longer exist (historical amendment
  notes).
- Diagnostics: 0 unknown elements or classes; 7 reports (4 ambiguous and 1
  missing transfer target, 2 unmatched `<sup>` in a note of § 358). Title 18
  lifts with 0 unknown elements as well.

What markup cannot give, and stays for a later (model) step: resolving "this
title" / "this Act" / "this part" to the enacting Act's unit; broken
references written in prose without a link (Title 2 log entry 10: 906(j)(3)
"paragraph (1)"); renamed entities (entry 11); and the renumbering targets of
`renumbered` sections in Title 18, which appear only in heading prose
("Renumbered §§ 216, 217") and are reported as missing.

## Scope and next steps

The GovInfo lifter handles one section rendering at a time; the USLM lifter
handles a section or a whole title. The next inputs are the eCFR XML, whose
outline has the same shape, and the Act-relative resolution described above.
The point-in-time question (which edition, current through which public law)
is recorded in the lifted object and is part of every generated obligation's
header.

## Related work

The representation of the Code as a hierarchy with a citation network follows
earlier empirical work on the U.S. Code:

- M. J. Bommarito II and D. M. Katz, "Properties of the United States Code
  citation network," arXiv:0911.1751 (2009).
- M. J. Bommarito II and D. M. Katz, "A mathematical approach to the study of
  the United States Code," *Physica A* 389(19):4195–4200 (2010),
  arXiv:1003.4146.
- D. M. Katz and M. J. Bommarito II, "Measuring the complexity of the law: the
  United States Code," *Artificial Intelligence and Law* 22(4):337–374 (2014).
- J. B. Ruhl, D. M. Katz, and M. J. Bommarito II, "Harnessing legal
  complexity," *Science* 355(6332):1377–1378 (2017).
- C. Coupette, J. Beckedorf, D. Hartung, M. Bommarito, and D. M. Katz,
  "Measuring law over time: A network analytical framework with an application
  to statutes and regulations in the United States and Germany," *Frontiers in
  Physics* 9:658463 (2021), arXiv:2101.11284.

Those papers measure structure across the whole Code. This directory uses the
same structure at the level of one section, as the reference a formal rule model
is checked against.
