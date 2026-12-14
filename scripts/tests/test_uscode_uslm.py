#!/usr/bin/env python3
"""Gates of the USLM lift (`scripts/uscode_uslm.py`) and the GovInfo inline whitelist.

Run: `python3 -m unittest scripts.tests.test_uscode_uslm -v`

Each fixture is a snippet extracted from the OLRC release point 119-142
(`xml_usc02@119-142.zip`), trimmed to the elements the gate reads, except the
unknown-element fixture, which is the 2 U.S.C. 904(b) snippet with one element
renamed. Every gate has a test that fails when the gate is removed; the
mutations are registered in `scripts/tests/mutation_controls.py` (suite
`uscode-uslm`).
"""

from __future__ import annotations

import importlib.util
import json
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = ROOT / "scripts"


def _load(name: str):
    spec = importlib.util.spec_from_file_location(name, SCRIPTS / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


uslm = _load("uscode_uslm")
govinfo = _load("uscode_lift")

HEAD = (
    '<uscDoc identifier="/us/usc/t2" xmlns="http://xml.house.gov/schemas/uslm/1.0" '
    'xmlns:dc="http://purl.org/dc/elements/1.1/"><meta><docPublicationName>Online@119-142'
    "</docPublicationName></meta><main><title identifier=\"/us/usc/t2\"><num value=\"2\">Title 2—</num>"
    "<heading>THE CONGRESS</heading>"
)
TAIL = "</title></main></uscDoc>"

# 2 U.S.C. 61: an editorial-transfer stub. No statute text; the target is in the
# codification note. The priorProvisions note also cites a USC section, which
# is NOT a transfer target.
TRANSFER_STUB = """
<section status="transferred" identifier="/us/usc/t2/s61"><num value="61">§ 61.</num><heading> Transferred</heading>
<notes type="uscNote">
<note role="crossHeading" topic="editorialNotes"><heading class="centered"><b>Editorial Notes</b></heading></note>
<note topic="codification" id="n1"><heading class="centered smallCaps">Codification</heading>
<p class="indent0">Section 61 was editorially reclassified as <ref href="/us/usc/t2/s4574">section 4574 of this title</ref>.</p></note>
<note topic="priorProvisions" id="n2"><heading class="centered smallCaps">Prior Provisions</heading>
<p>A prior section 61 was classified to <ref href="/us/usc/t2/s60a">section 60a of this title</ref>.</p></note>
</notes></section>
<section identifier="/us/usc/t2/s4574"><num value="4574">§ 4574.</num><heading> Payment of salaries</heading>
<content><p class="indent0">Salaries shall be paid monthly.</p></content>
<sourceCredit>(<ref href="/us/pl/89/90/s1">Pub. L. 89–90, § 1</ref>, <date date="1965-07-27">July 27, 1965</date>, <ref href="/us/stat/79/280">79 Stat. 280</ref>.)</sourceCredit>
</section>
"""

# 2 U.S.C. 25b: repealed; the heading names the repealing law.
REPEALED = """
<section status="repealed" identifier="/us/usc/t2/s25b"><num value="25b">§ 25b.</num><heading> Repealed. <ref href="/us/pl/104/186/tII/s202/1">Pub. L. 104–186, title II, § 202(1)</ref>, <date date="1996-08-20">Aug. 20, 1996</date>, <ref href="/us/stat/110/1724">110 Stat. 1724</ref></heading>
<notes type="uscNote"><note topic="removalDescription" id="n3"><p class="indent0">Section related to the Delegate from the District of Columbia.</p></note></notes>
</section>
<section status="repealed" identifier="/us/usc/t2/s1203...1218"><num value="1203 to 1218">§§ 1203 to 1218.</num><heading> Repealed.</heading></section>
"""

# 2 U.S.C. 904(a): the 8-row timetable (header + first two rows kept).
TABLE_904A = """
<section identifier="/us/usc/t2/s904"><num value="904">§ 904.</num><heading> Reports and orders</heading>
<subsection identifier="/us/usc/t2/s904/a"><num value="a" class="bold">(a)</num><heading class="bold"> Timetable</heading><content><p class="indent0">The timetable with respect to this subchapter for any budget year is as follows:<table xmlns="http://www.w3.org/1999/xhtml" id="t1">
<colgroup><col/><col/></colgroup>
<thead><tr class="header"><th><p><b>Date:</b></p></th><th><p><b>Action to be completed:</b></p></th></tr></thead>
<tbody>
<tr><td><p class="leaders"><span>January 21</span></p></td><td><p>Notification regarding optional adjustment of maximum deficit amount.</p></td></tr>
<tr><td><p>5 days before the President’s budget submission</p></td><td><p>CBO sequestration preview report.</p></td></tr>
</tbody></table>
</p></content></subsection>
<subsection identifier="/us/usc/t2/s904/c"><num value="c" class="bold">(c)</num><content> On the dates specified in <ref href="/us/usc/t2/s904/a">subsection (a)</ref>, OMB and CBO shall issue a preview report; see also <ref href="/us/usc/t2/s1207a">section 1207a of this title</ref> and <ref href="/us/usc/t2/s9999">section 9999 of this title</ref>.</content></subsection>
<sourceCredit>(Added <ref href="/us/pl/99/177/tII/s254">Pub. L. 99–177, title II, § 254</ref>, <date date="1985-12-12">Dec. 12, 1985</date>, <ref href="/us/stat/99/1078">99 Stat. 1078</ref>; amended <ref href="/us/pl/112/25/tI/s104">Pub. L. 112–25, title I, § 104</ref>, <date date="2011-08-02">Aug. 2, 2011</date>, <ref href="/us/stat/125/246">125 Stat. 246</ref>.)</sourceCredit>
<notes type="uscNote">
<note role="crossHeading" topic="editorialNotes"><heading class="centered"><b>Editorial Notes</b></heading></note>
<note topic="amendments" id="n4"><heading class="centered smallCaps">Amendments</heading><p>2011—Subsec. (a). <ref href="/us/pl/112/25">Pub. L. 112–25</ref> amended table generally.</p></note>
<note role="crossHeading" topic="statutoryNotes"><heading class="centered"><b>Statutory Notes and Related Subsidiaries</b></heading></note>
<note topic="effectiveDate" id="n5"><heading class="centered smallCaps">Effective Date</heading><p>Section effective Dec. 12, 1985.</p></note>
</notes>
</section>
"""

# 2 U.S.C. 904(f)(4) style footnote: a footnoteRef with its inline footnote
# body, then a bare <sup>1</sup> repeating it, and a typeset fraction (4579).
FOOTNOTES = """
<section identifier="/us/usc/t2/s905"><num value="905">§ 905.</num><heading> Footnotes</heading>
<subsection identifier="/us/usc/t2/s905/a"><num value="a">(a)</num><content> differences in the amount of sequesterable <ref class="footnoteRef" idref="fn1">1</ref><note type="footnote" id="fn1"><num>1</num> So in original. Probably should be “sequestrable”.</note> resources for any budget account.</content></subsection>
<subsection identifier="/us/usc/t2/s905/b"><num value="b">(b)</num><content> the Office of Compliance <sup>1</sup> duly authorized, not exceeding <sup>1</sup>⁄<sub>12</sub>th of the limitation.</content></subsection>
</section>
"""

# Small capitals in a quoted heading are on the whitelist; the 904(b) snippet
# with an undeclared element and an undeclared class is not.
SMALL_CAPS = """
<section identifier="/us/usc/t2/s906"><num value="906">§ 906.</num><heading> <inline class="small-caps">In General</inline>.—</heading>
<content> The Architect may acquire property.</content></section>
"""
UNKNOWN = """
<section identifier="/us/usc/t2/s907"><num value="907">§ 907.</num><heading> Submission</heading>
<content> Each report <cap-smallcap>required</cap-smallcap> by this section shall be submitted <inline class="blink">promptly</inline>.</content></section>
"""


def doc(*sections: str) -> bytes:
    return (HEAD + "".join(sections) + TAIL).encode("utf-8")


def title_lift(*sections: str) -> dict:
    root = uslm.parse(doc(*sections))
    return uslm.lift_title_root(root, uslm.doc_meta(root))


def by_id(lifted: dict) -> dict:
    return {body["section"]["id"]: body for body in lifted["sections"]}


def provision(body: dict, pid: str) -> dict:
    return next(node for node in body["provisions"] if node["id"] == pid)


class StatusTests(unittest.TestCase):
    def test_transfer_stub_status_and_target_come_from_markup(self):
        sections = by_id(title_lift(TRANSFER_STUB))
        stub = sections["/us/usc/t2/s61"]["section"]
        self.assertEqual(stub["status"], "transferred")
        # The priorProvisions ref (s60a) is not a transfer target.
        self.assertEqual(stub["transferred_to"], ["/us/usc/t2/s4574"])
        self.assertEqual(stub["redirect"]["final"], "/us/usc/t2/s4574")
        self.assertTrue(stub["redirect"]["complete"])
        self.assertEqual(sections["/us/usc/t2/s4574"]["section"]["status"], "current")

    def test_repealed_section_keeps_repealing_law_refs(self):
        sections = by_id(title_lift(REPEALED))
        repealed = sections["/us/usc/t2/s25b"]["section"]
        self.assertEqual(repealed["status"], "repealed")
        self.assertEqual(repealed["status_refs"], ["/us/pl/104/186/tII/s202/1", "/us/stat/110/1724"])
        self.assertEqual(repealed["transferred_to"], [])

    def test_removed_section_without_target_is_reported(self):
        stub = TRANSFER_STUB.replace('<ref href="/us/usc/t2/s4574">section 4574 of this title</ref>', "the Appendix")
        lifted = title_lift(stub)
        kinds = [d["kind"] for d in by_id(lifted)["/us/usc/t2/s61"]["diagnostics"]]
        self.assertIn("transfer_target_missing", kinds)


class TableTests(unittest.TestCase):
    def test_904a_table_is_rows_of_quotable_cells(self):
        node = provision(by_id(title_lift(TABLE_904A))["/us/usc/t2/s904"], "/us/usc/t2/s904/a")
        self.assertEqual(node["text"], "The timetable with respect to this subchapter for any budget year is as follows:")
        (table,) = node["tables"]
        self.assertEqual(table["offset"], len(node["text"]))
        self.assertEqual([row["part"] for row in table["rows"]], ["head", "body", "body"])
        self.assertEqual(
            [[cell["text"] for cell in row["cells"]] for row in table["rows"]],
            [
                ["Date:", "Action to be completed:"],
                ["January 21", "Notification regarding optional adjustment of maximum deficit amount."],
                ["5 days before the President’s budget submission", "CBO sequestration preview report."],
            ],
        )
        self.assertEqual(by_id(title_lift(TABLE_904A))["/us/usc/t2/s904"]["diagnostics"], [])


class FootnoteTests(unittest.TestCase):
    def setUp(self):
        self.body = by_id(title_lift(FOOTNOTES))["/us/usc/t2/s905"]

    def test_footnote_marker_is_not_fused_into_text(self):
        node = provision(self.body, "/us/usc/t2/s905/a")
        self.assertEqual(node["text"], "differences in the amount of sequesterable resources for any budget account.")
        self.assertEqual(node["footnotes"], ["So in original. Probably should be “sequestrable”."])
        self.assertEqual(node["footnote_anchors"], [{"field": "text", "footnote": "fn1", "marker": "1", "offset": 42}])
        self.assertEqual(node["text"][:42], "differences in the amount of sequesterable")

    def test_footnote_is_a_note_anchored_to_each_position(self):
        (note,) = [n for n in self.body["notes"] if n["topic"] == "footnote"]
        self.assertEqual(note["anchor"], {"provision": "/us/usc/t2/s905/a", "field": "text", "offset": 42})
        self.assertEqual([a["provision"] for a in note["anchors"]], ["/us/usc/t2/s905/a", "/us/usc/t2/s905/b"])

    def test_repeated_sup_marker_is_dropped_but_fraction_is_kept(self):
        node = provision(self.body, "/us/usc/t2/s905/b")
        self.assertEqual(node["text"], "the Office of Compliance duly authorized, not exceeding 1⁄12th of the limitation.")
        self.assertEqual([a["via"] if "via" in a else a["marker"] for a in node["footnote_anchors"]], ["1"])
        self.assertEqual(self.body["diagnostics"], [])


class WhitelistTests(unittest.TestCase):
    def test_small_caps_inline_is_whitelisted(self):
        body = by_id(title_lift(SMALL_CAPS))["/us/usc/t2/s906"]
        self.assertEqual(body["section"]["heading"], "In General.—")
        self.assertEqual(body["diagnostics"], [])

    def test_unknown_element_and_class_are_reported_not_dropped(self):
        body = by_id(title_lift(UNKNOWN))["/us/usc/t2/s907"]
        self.assertEqual(
            body["section"]["text"], "Each report required by this section shall be submitted promptly."
        )
        found = sorted((d["kind"], d["element"]) for d in body["diagnostics"])
        self.assertEqual(found, [("unknown_class", "inline"), ("unknown_element", "cap-smallcap")])

    def test_govinfo_inline_whitelist_rejects_unknown_tags(self):
        text, _ = govinfo.clean_inline("by <cap-smallcap>this</cap-smallcap> Act", {})
        self.assertEqual(text, "by this Act")
        with self.assertRaises(govinfo.LiftError):
            govinfo.clean_inline("by <table><tr><td>x</td></tr></table> Act", {})

    def test_doctype_is_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "evil.xml"
            path.write_bytes(b'<?xml version="1.0"?><!DOCTYPE x [<!ENTITY a "b">]>' + doc(SMALL_CAPS))
            with self.assertRaises(uslm.LiftError):
                uslm.read_source(path)


class NotesAndActsTests(unittest.TestCase):
    def setUp(self):
        self.body = by_id(title_lift(TABLE_904A))["/us/usc/t2/s904"]

    def test_notes_are_typed_by_topic_and_group(self):
        notes = [(n["topic"], n["group"], n["heading"]) for n in self.body["notes"]]
        self.assertEqual(
            notes,
            [("amendments", "editorialNotes", "Amendments"), ("effectiveDate", "statutoryNotes", "Effective Date")],
        )
        self.assertEqual(self.body["notes"][0]["refs"][0]["href"], "/us/pl/112/25")

    def test_enacting_act_and_unit_come_from_the_first_credited_law(self):
        enacting = self.body["enacting_act"]
        self.assertEqual(enacting["act"], "/us/pl/99/177")
        self.assertEqual(enacting["unit"], [["title", "II"], ["section", "254"]])
        self.assertEqual(enacting["statutes"], ["/us/stat/99/1078"])
        laws = self.body["source_credit"]["laws"]
        self.assertEqual([law["act"] for law in laws], ["/us/pl/99/177", "/us/pl/112/25"])
        self.assertEqual(laws[1]["date"], "2011-08-02")

    def test_pre_1957_act_href_names_the_law_by_date_and_chapter(self):
        law = uslm.parse_law_href("/us/act/1914-06-04/ch103/s1")
        self.assertEqual(law["act"], "/us/act/1914-06-04/ch103")
        self.assertEqual(law["unit"], [["section", "1"]])


class ReferenceTests(unittest.TestCase):
    def test_refs_are_data_and_dangling_targets_are_flagged(self):
        lifted = title_lift(TABLE_904A, REPEALED)
        refs = {r["href"]: r for r in by_id(lifted)["/us/usc/t2/s904"]["cross_references"]}
        self.assertEqual(refs["/us/usc/t2/s904/a"]["scope"], "internal")
        self.assertTrue(refs["/us/usc/t2/s904/a"]["exists"])
        # 1207a is inside the repealed range 1203...1218: it exists, as a repealed section.
        self.assertTrue(refs["/us/usc/t2/s1207a"]["exists"])
        self.assertEqual(refs["/us/usc/t2/s1207a"]["target_status"], "repealed")
        self.assertFalse(refs["/us/usc/t2/s9999"]["exists"])
        self.assertEqual(lifted["summary"]["statute_references_dangling"],
                         [{"from": "/us/usc/t2/s904/c", "href": "/us/usc/t2/s9999"}])


class CommittedLiftTests(unittest.TestCase):
    """The committed § 1030 lifts are fresh, and the GovInfo lift is unchanged."""

    def test_uslm_1030_lift_is_fresh(self):
        source = ROOT / "docs/rules-as-code/uscode/sources/usc18@119-142-s1030.xml"
        out = ROOT / "docs/rules-as-code/uscode/lifted/usc-t18-s1030.uslm.json"
        lifted = uslm.lift_section(source, None)
        self.assertEqual(uslm.dump(lifted), out.read_text(encoding="utf-8"))
        self.assertEqual(lifted["summary"]["provisions"], 104)

    def test_govinfo_1030_lift_is_unchanged(self):
        source = ROOT / "docs/rules-as-code/uscode/sources/USCODE-2023-title18-partI-chap47-sec1030.htm"
        out = ROOT / "docs/rules-as-code/uscode/lifted/usc-t18-s1030.json"
        self.assertEqual(govinfo.render(govinfo.lift(source)), out.read_text(encoding="utf-8"))

    def test_1030_outline_agrees_across_sources(self):
        v1 = json.loads((ROOT / "docs/rules-as-code/uscode/lifted/usc-t18-s1030.json").read_text(encoding="utf-8"))
        v2 = json.loads((ROOT / "docs/rules-as-code/uscode/lifted/usc-t18-s1030.uslm.json").read_text(encoding="utf-8"))
        diff = uslm.diff_v1_v2(v1, v2)
        self.assertEqual((diff["only_govinfo"], diff["only_uslm"], diff["level_mismatches"]), ([], [], []))
        self.assertEqual(diff["text_mismatches_not_quotes_only"], 0)
        self.assertTrue(diff["continuation"]["same"])
        self.assertTrue(diff["footnotes"]["same_placement"])


if __name__ == "__main__":
    unittest.main()
