#!/usr/bin/env python3
"""Lift U.S. Code sections from OLRC USLM XML (release-point downloads).

The GovInfo HTML path in `scripts/uscode_lift.py` infers the outline from
enumerators in running text. USLM states it: every unit carries an
`identifier`, a `num`, and its own `chapeau` / `content` / `continuation`, and
the section carries `@status`, notes typed by `@topic`, a `sourceCredit` whose
`ref` elements name the enacting and amending laws, and `ref href` links for
cross-references. This module reads only that markup. It does not read prose:
no keyword lists, no regular expressions over statute text. Words such as
"this title" or "this Act" are left for a later step; the lift supplies the
structure that step needs (the enacting Act and its unit for every section).

Output (`axeyum.uscode.lifted/v2`) keeps the v1 provision shape (`id`,
`parent`, `level`, `enumerator`, `citation`, `text`, `footnotes`,
`continuation`, `children`) and adds:

- `section.status` from `@status` (`current` when absent), `status_refs`
  (refs in the heading of a removed section, e.g. the repealing law), and
  `transferred_to` (USC refs in the section's codification notes when the
  status is `transferred` or `renumbered`);
- `tables`: statute tables as rows of cells, each cell a quotable unit, with
  the character offset where the table sits in the node's text;
- footnotes: `ref class="footnoteRef"` (and a bare `<sup>N</sup>` that repeats a
  footnote number already defined in the section) is removed from the text;
  the body is kept as a `footnote` note anchored to (provision, field, offset);
- `notes`: every section note with its `@topic` kind and editorial/statutory
  group;
- `source_credit`: the credit split into law groups at each `/us/pl` or
  `/us/act` ref, with the law's unit path parsed from the href, its date and
  Statutes at Large refs; `enacting_act` is the first group (OLRC lists the
  enacting law first);
- `cross_references`: every `ref href` in statute text, with scope and whether
  the target exists in what was lifted;
- `diagnostics`: elements or classes not on the whitelist, footnote markers
  that resolve to nothing, provisions without an identifier. Nothing unknown
  is passed silently.

Usage:

    python3 scripts/uscode_uslm.py section SOURCE OUT.json [--section ID] [--check]
    python3 scripts/uscode_uslm.py title SOURCE OUT.json [--summary SUMMARY.json] [--check]
    python3 scripts/uscode_uslm.py excerpt SOURCE ID OUT.xml [--check]
    python3 scripts/uscode_uslm.py diff GOVINFO_V1.json USLM_V2.json
    python3 scripts/uscode_uslm.py fetch RELEASE TITLE... [--dest DIR]

SOURCE is a release-point zip (`xml_usc18@119-142.zip`), the XML member, or an
excerpt written by `excerpt`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
import urllib.request
import xml.etree.ElementTree as ET
import zipfile
from pathlib import Path
from typing import Any

SCHEMA = "axeyum.uscode.lifted/v2"
TITLE_SCHEMA = "axeyum.uscode.title-lift/v1"
USLM = "http://xml.house.gov/schemas/uslm/1.0"
XHTML = "http://www.w3.org/1999/xhtml"
ROOT = Path(__file__).resolve().parents[1]

# Release points fetched and pinned. The OLRC download page serves the current
# release point; prior points were unavailable (404) on 2026-11-26.
RELEASES = {
    "119-142": {
        "xml_usc02@119-142.zip": "81ced535645eaf25e4375ce740a24e019f82c4ed41a435b19b92fb7352013b7a",
        "xml_usc18@119-142.zip": "14d9cf0ecaeb557246546fb837d2fa2e0871ae0d73e27ab8ea954d0f1de57836",
        "htm_usc02@119-142.zip": "84cd0c723701094854b79dbfd3504cc45158bb04020bd6183c15eb431103bb71",
    },
}
DOWNLOAD = "https://uscode.house.gov/download/releasepoints/us/pl/{congress}/{law}/{name}"
DEFAULT_DEST = ROOT / "corpus" / "public" / "uscode" / "uslm"

# Outline units, outermost first. `level` is USLM's generic unit.
OUTLINE = (
    "section",
    "subsection",
    "paragraph",
    "subparagraph",
    "clause",
    "subclause",
    "item",
    "subitem",
    "subsubitem",
    "level",
)
# Containers above sections (recorded as context, never as provisions).
CONTAINERS = ("title", "subtitle", "chapter", "subchapter", "part", "subpart", "division")
# Inline elements whose text is statute text. Anything else is reported.
INLINE = frozenset({"ref", "date", "inline", "span", "b", "i", "sub", "sup", "br", "a"})
# Classes allowed on `inline` / `span`; an unknown presentation class is reported
# because publishers encode meaning in them (cf. XHTML `<cap-smallcap>`).
INLINE_CLASSES = {
    "inline": frozenset({None, "small-caps"}),
    "span": frozenset({None, "date"}),
}
# Block elements whose text joins the enclosing field with a space.
BLOCK = frozenset(
    {
        "p",
        "num",
        "heading",
        "subheading",
        "chapeau",
        "content",
        "continuation",
        "proviso",
        "note",
        "notes",
        "sourceCredit",
        "signature",
        "name",
    }
    | set(OUTLINE)
    | set(CONTAINERS)
)
TABLE_PARTS = {"thead": "head", "tbody": "body", "tfoot": "foot"}
LAYOUT_ROWS = {"header": "head", "tocItem": "body", "row": "body"}
REMOVED = ("transferred", "renumbered")
# One private-use character marks an event position while whitespace is
# normalised; the source must not contain it.
MARK = "\ue000"
POINT_EVENTS = {"footnote", "table"}
WS = re.compile(r"\s+")


class LiftError(Exception):
    pass


def local(el: ET.Element) -> str:
    return el.tag.rsplit("}", 1)[-1] if isinstance(el.tag, str) else ""


def namespace(el: ET.Element) -> str:
    return el.tag[1:].split("}", 1)[0] if isinstance(el.tag, str) and el.tag.startswith("{") else ""


def u(tag: str) -> str:
    return f"{{{USLM}}}{tag}"


# ---------------------------------------------------------------------------
# Source loading


def read_source(path: Path) -> tuple[bytes, dict[str, Any]]:
    raw = path.read_bytes()
    info: dict[str, Any] = {"file": path.name, "sha256": hashlib.sha256(raw).hexdigest()}
    if path.suffix == ".zip":
        with zipfile.ZipFile(path) as archive:
            members = [name for name in archive.namelist() if name.endswith(".xml")]
            if len(members) != 1:
                raise LiftError(f"{path.name}: expected one XML member, found {members}")
            data = archive.read(members[0])
        info["member"] = members[0]
        info["member_sha256"] = hashlib.sha256(data).hexdigest()
    else:
        data = raw
    head = data[:4096]
    if b"<!DOCTYPE" in head or b"<!ENTITY" in data:
        raise LiftError(f"{path.name}: DTD/entity declarations are refused")
    excerpt = re.search(rb"<!-- axeyum-excerpt (\{.*?\}) -->", head)
    if excerpt:
        info["excerpt_of"] = json.loads(excerpt.group(1))
    return data, info


def parse(data: bytes) -> ET.Element:
    if MARK.encode("utf-8") in data:
        raise LiftError("source contains the private-use marker character U+E000")
    return ET.fromstring(data)


def doc_meta(root: ET.Element) -> dict[str, Any]:
    meta = root.find(u("meta"))
    publication = meta.findtext(u("docPublicationName")) if meta is not None else None
    release = publication.split("@", 1)[1] if publication and "@" in publication else None
    return {
        "publisher": "Office of the Law Revision Counsel (OLRC), U.S. House of Representatives",
        "format": "USLM XML",
        "title": root.get("identifier"),
        "publication": publication,
        "release_point": release,
        "converter": meta.findtext("{http://purl.org/dc/elements/1.1/}creator") if meta is not None else None,
        "created": meta.findtext("{http://purl.org/dc/terms/}created") if meta is not None else None,
    }


# ---------------------------------------------------------------------------
# Text buffers with positioned events


class Buffer:
    """Accumulates text and events, then normalises whitespace once."""

    def __init__(self) -> None:
        self.parts: list[str] = []
        self.events: list[dict[str, Any]] = []

    def add(self, text: str | None) -> None:
        if text:
            self.parts.append(text)

    def mark(self, kind: str, **data: Any) -> dict[str, Any]:
        event = {"kind": kind, **data}
        self.parts.append(MARK)
        self.events.append(event)
        return event

    def finish(self) -> tuple[str, list[dict[str, Any]]]:
        raw = WS.sub(" ", "".join(self.parts))
        out: list[str] = []
        index = 0
        for position, char in enumerate(raw):
            if char != MARK:
                out.append(char)
                continue
            event = self.events[index]
            index += 1
            if event["kind"] in POINT_EVENTS and out and out[-1] == " ":
                following = raw[position + 1 : position + 2]
                if following in ("", " ") or following in ".,;:)]":
                    out.pop()
            event["offset"] = len(out)
        text = "".join(out)
        lead = len(text) - len(text.lstrip())
        stripped = text.strip()
        for event in self.events:
            event["offset"] = max(0, min(event["offset"] - lead, len(stripped)))
        return stripped, self.events


class Context:
    """Per-section state: footnote bodies, diagnostics, tables."""

    def __init__(self, section_id: str, diagnostics: list[dict[str, Any]]) -> None:
        self.section_id = section_id
        self.diagnostics = diagnostics
        self.footnotes: dict[str, dict[str, Any]] = {}
        self.footnote_by_marker: dict[str, str] = {}
        self.fraction_sups: set[int] = set()

    def report(self, kind: str, where: str, **data: Any) -> None:
        self.diagnostics.append({"kind": kind, "section": self.section_id, "where": where, **data})


def walk(el: ET.Element, buf: Buffer, ctx: Context, where: str, quoted: bool = False) -> None:
    """Append `el` (element text, children, tail excluded) to `buf`."""
    tag = local(el)
    if tag == "ref" and el.get("class") == "footnoteRef":
        marker = "".join(el.itertext()).strip()
        buf.mark("footnote", footnote=el.get("idref"), marker=marker, via="footnoteRef")
        return
    if tag == "note" and el.get("type") == "footnote":
        return  # body collected by collect_footnotes; anchored by its ref
    if tag == "sup" and not len(el):
        marker = (el.text or "").strip()
        if id(el) in ctx.fraction_sups:
            buf.add(el.text)  # numerator of a typeset fraction: <sup>1</sup>⁄<sub>12</sub>
            return
        if marker in ctx.footnote_by_marker:
            # A repeated footnote is printed as a bare superscript number.
            buf.mark("footnote", footnote=ctx.footnote_by_marker[marker], marker=marker, via="sup")
            return
        ctx.report("unmatched_sup", where, marker=marker)
        buf.add(el.text)
        return
    if tag in ("table", "layout", "toc"):
        buf.mark("table", table=read_table(el, ctx, where))
        return
    if tag == "ref":
        buf.mark("ref", href=el.get("href"), quoted=quoted)
        buf.add(el.text)
        for child in el:
            walk(child, buf, ctx, where, quoted)
            buf.add(child.tail)
        buf.mark("ref_end")
        return
    if tag == "quotedContent":
        buf.mark("quote")
        buf.add(el.text)
        for child in el:
            walk(child, buf, ctx, where, True)
            buf.add(child.tail)
        buf.mark("quote_end")
        return
    if tag in INLINE:
        if tag in INLINE_CLASSES and el.get("class") not in INLINE_CLASSES[tag]:
            ctx.report("unknown_class", where, element=tag, cls=el.get("class"))
    elif tag in BLOCK:
        buf.add(" ")
    else:
        ctx.report("unknown_element", where, element=tag, namespace=namespace(el))
    buf.add(el.text)
    for child in el:
        walk(child, buf, ctx, where, quoted)
        buf.add(child.tail)
    if tag in BLOCK:
        buf.add(" ")


def render(el: ET.Element, ctx: Context, where: str, include_self: bool = True) -> tuple[str, list[dict[str, Any]]]:
    buf = Buffer()
    if include_self:
        walk(el, buf, ctx, where)
    return buf.finish()


def read_table(el: ET.Element, ctx: Context, where: str) -> dict[str, Any]:
    """Read an XHTML table (or a USLM layout) into rows of quotable cells."""
    tag = local(el)

    def cell(c: ET.Element) -> dict[str, Any]:
        buf = Buffer()
        buf.add(c.text)
        for child in c:
            walk(child, buf, ctx, where)
            buf.add(child.tail)
        text, events = buf.finish()
        out: dict[str, Any] = {"text": text}
        for attr in ("colspan", "rowspan"):
            if c.get(attr):
                out[attr] = int(c.get(attr))
        anchors = [anchor(e) for e in events if e["kind"] == "footnote"]
        if anchors:
            out["footnote_anchors"] = anchors
        refs = ref_spans(events, text)
        if refs:
            out["refs"] = refs
        return out

    rows: list[dict[str, Any]] = []
    columns = None
    if tag == "table":
        columns = sum(1 for c in el.iter() if local(c) == "col") or None

        def table_rows(node: ET.Element, part: str) -> None:
            for child in node:
                name = local(child)
                if name == "tr":
                    cells = []
                    for c in child:
                        if local(c) in ("td", "th"):
                            cells.append(cell(c))
                        else:
                            ctx.report("unknown_element", where, element=local(c), namespace=namespace(c))
                    rows.append({"part": part, "cells": cells})
                elif name in TABLE_PARTS:
                    table_rows(child, TABLE_PARTS[name])
                elif name in ("colgroup", "col", "caption"):
                    continue
                else:
                    ctx.report("unknown_element", where, element=name, namespace=namespace(child))

        table_rows(el, "body")
    else:
        for child in el.iter():
            name = local(child)
            if name in LAYOUT_ROWS:
                rows.append({"part": LAYOUT_ROWS[name], "cells": [cell(c) for c in child if local(c) == "column"]})
    return {"element": tag, "element_id": el.get("id"), "columns": columns, "rows": rows}


def anchor(event: dict[str, Any]) -> dict[str, Any]:
    return {"footnote": event["footnote"], "marker": event["marker"], "offset": event["offset"]}


def ref_spans(events: list[dict[str, Any]], text: str) -> list[dict[str, Any]]:
    spans = []
    stack: list[dict[str, Any]] = []
    for event in events:
        if event["kind"] == "ref":
            stack.append(event)
        elif event["kind"] == "ref_end" and stack:
            start = stack.pop()
            spans.append(
                {
                    "href": start["href"],
                    "raw": text[start["offset"] : event["offset"]],
                    "offset": start["offset"],
                    "quoted": start["quoted"],
                }
            )
    spans.sort(key=lambda span: span["offset"])
    return spans


def collect_footnotes(section: ET.Element, ctx: Context) -> None:
    # A typeset fraction is <sup>n</sup>U+2044<sub>d</sub>: a sup whose tail is the
    # fraction slash and whose next sibling is a sub. That sup is a numerator.
    for parent in section.iter():
        kids = list(parent)
        for left, right in zip(kids, kids[1:]):
            if local(left) == "sup" and local(right) == "sub" and (left.tail or "").strip() == "\u2044":
                ctx.fraction_sups.add(id(left))
    for note in section.iter(u("note")):
        if note.get("type") != "footnote":
            continue
        num = note.find(u("num"))
        marker = "".join(num.itertext()).strip() if num is not None else ""
        buf = Buffer()
        buf.add(num.tail if num is not None else note.text)
        for child in note:
            if child is num:
                continue
            walk(child, buf, ctx, f"footnote {note.get('id')}")
            buf.add(child.tail)
        text, _ = buf.finish()
        ctx.footnotes[note.get("id")] = {"marker": marker, "text": text, "anchors": []}
        # A later bare <sup>N</sup> repeats the most recent footnote numbered N.
        ctx.footnote_by_marker[marker] = note.get("id")


# ---------------------------------------------------------------------------
# Provisions


def citation(title_num: str, section_num: str, path: list[str], plural: bool) -> str:
    mark = "§§" if plural else "§"
    return f"{title_num} U.S.C. {mark} {section_num}" + "".join(f"({token})" for token in path)


class SectionLift:
    def __init__(self, el: ET.Element, title_num: str, diagnostics: list[dict[str, Any]]) -> None:
        self.el = el
        self.title_num = title_num
        self.ids = (el.get("identifier") or "").split()
        if not self.ids:
            raise LiftError("section without identifier")
        self.id = self.ids[0]
        self.ctx = Context(self.id, diagnostics)
        self.nodes: list[dict[str, Any]] = []
        self.refs: list[dict[str, Any]] = []
        self.notes: list[dict[str, Any]] = []
        self.section_num = (el.find(u("num")).get("value") if el.find(u("num")) is not None else "") or ""
        self.provision_notes: list[tuple[str, ET.Element]] = []

    def run(self) -> dict[str, Any]:
        collect_footnotes(self.el, self.ctx)
        root = self.provision(self.el, None, [])
        self.read_notes()
        return root

    def field(self, node: dict[str, Any], name: str, buf: Buffer) -> None:
        """Store a field's text and attach its footnotes, tables and refs.

        `heading` and `continuation` are stored only when non-empty (v1 shape);
        `num` stores nothing: its markers are anchored, its text is the
        enumerator.
        """
        text, events = buf.finish()
        if name == "text" or (text and name != "num"):
            node[name] = text
        for event in events:
            if event["kind"] == "footnote":
                body = self.ctx.footnotes.get(event["footnote"])
                where = {"provision": node["id"], "field": name, "offset": event["offset"]}
                if body is None:
                    self.ctx.report("footnote_unresolved", node["id"], footnote=event["footnote"])
                    continue
                body["anchors"].append(where)
                node.setdefault("footnote_anchors", []).append({"field": name, **anchor(event)})
                node["footnotes"].append(body["text"])
            elif event["kind"] == "table":
                table = event["table"]
                table["field"] = name
                table["offset"] = event["offset"]
                node.setdefault("tables", []).append(table)
                for row_index, row in enumerate(table["rows"]):
                    for cell_index, cell in enumerate(row["cells"]):
                        for ref in cell.get("refs", []):
                            self.add_ref(node["id"], f"{name}/table{len(node['tables']) - 1}/r{row_index}/c{cell_index}", ref)
                        for fn in cell.get("footnote_anchors", []):
                            body = self.ctx.footnotes.get(fn["footnote"])
                            if body is not None:
                                body["anchors"].append({"provision": node["id"], "field": f"{name}/table", "offset": fn["offset"]})
        for ref in ref_spans(events, text):
            self.add_ref(node["id"], name, ref)

    def add_ref(self, origin: str, field: str, ref: dict[str, Any]) -> None:
        self.refs.append({"from": origin, "field": field, **ref})

    def provision(self, el: ET.Element, parent: dict[str, Any] | None, path: list[str]) -> dict[str, Any]:
        tag = local(el)
        num_el = el.find(u("num"))
        enumerator = num_el.get("value") if num_el is not None else None
        if parent is None:
            node_id = self.id
        else:
            node_id = el.get("identifier")
            if not node_id:
                node_id = f"{parent['id']}/{enumerator or tag}"
                self.ctx.report("missing_identifier", node_id, element=tag)
        own_path = path if parent is None else path + [node_id.rsplit("/", 1)[-1]]
        node: dict[str, Any] = {
            "id": node_id,
            "parent": parent["id"] if parent else None,
            "level": tag,
            "enumerator": enumerator,
            "citation": citation(self.title_num, self.section_num, own_path, len(self.ids) > 1),
        }
        if el.get("status"):
            node["status"] = el.get("status")
        heading, text, continuation, num_marks = Buffer(), Buffer(), Buffer(), Buffer()
        node["footnotes"] = []
        children: list[str] = []
        seen_child = False
        for child in el:
            name = local(child)
            if name == "num":
                # Footnote markers can sit in the num; the enumerator is @value.
                for sub in child:
                    walk(sub, num_marks, self.ctx, node_id)
            elif name == "heading":
                heading.add(child.text)
                for sub in child:
                    walk(sub, heading, self.ctx, node_id)
                    heading.add(sub.tail)
            elif name in OUTLINE:
                seen_child = True
                child_node = self.provision(child, node, own_path)
                children.append(child_node["id"])
            elif name == "continuation":
                walk(child, continuation, self.ctx, node_id)
            elif name == "notes":
                self.provision_notes.append((node_id, child))
            elif name == "sourceCredit":
                self.source_credit_el = child
            else:
                walk(child, continuation if seen_child else text, self.ctx, node_id)
        self.field(node, "num", num_marks)
        self.field(node, "heading", heading)
        self.field(node, "text", text)
        self.field(node, "continuation", continuation)
        node["children"] = children
        order = ("id", "parent", "level", "enumerator", "citation", "status", "heading", "text",
                 "footnotes", "footnote_anchors", "tables", "continuation", "children")
        node = {key: node[key] for key in order if key in node}
        if parent is not None:
            self.nodes.append(node)
        return node

    def read_notes(self) -> None:
        # provision() queued every <notes> with the unit that holds it.
        for origin, notes_el in self.provision_notes:
            group = None
            for note in notes_el:
                if local(note) != "note":
                    self.ctx.report("unknown_element", origin, element=local(note), namespace=namespace(note))
                    continue
                if note.get("role") == "crossHeading":
                    group = note.get("topic")
                    continue
                heading_el = note.find(u("heading"))
                heading = render(heading_el, self.ctx, origin)[0] if heading_el is not None else None
                buf = Buffer()
                buf.add(note.text)
                for child in note:
                    if child is heading_el:
                        continue
                    walk(child, buf, self.ctx, f"note {note.get('id')}")
                    buf.add(child.tail)
                text, events = buf.finish()
                record: dict[str, Any] = {
                    "id": note.get("id"),
                    "topic": note.get("topic"),
                    "group": group,
                    "anchor": {"provision": origin},
                    "heading": heading,
                    "text": text,
                    "refs": ref_spans(events, text),
                }
                tables = [e["table"] for e in events if e["kind"] == "table"]
                if tables:
                    record["tables"] = tables
                self.notes.append(record)
        for note_id, body in self.ctx.footnotes.items():
            if not body["anchors"]:
                self.ctx.report("footnote_unanchored", self.id, footnote=note_id)
            self.notes.append(
                {
                    "id": note_id,
                    "topic": "footnote",
                    "group": "footnote",
                    "anchor": body["anchors"][0] if body["anchors"] else None,
                    "anchors": body["anchors"],
                    "marker": body["marker"],
                    "heading": None,
                    "text": body["text"],
                    "refs": [],
                }
            )


# ---------------------------------------------------------------------------
# Source credit and the enacting-Act map

UNIT_PREFIXES = (
    ("spt", "subpart"),
    ("sch", "subchapter"),
    ("st", "subtitle"),
    ("pt", "part"),
    ("ch", "chapter"),
    ("d", "division"),
    ("t", "title"),
    ("s", "section"),
)


def parse_law_href(href: str) -> dict[str, Any] | None:
    """Split a USLM law href into the law and the unit path within it."""
    segs = href.strip("/").split("/")
    if len(segs) < 3 or segs[0] != "us":
        return None
    if segs[1] == "pl" and len(segs) >= 4:
        law = {"kind": "public_law", "act": f"/us/pl/{segs[2]}/{segs[3]}", "congress": segs[2], "number": segs[3]}
        rest = segs[4:]
    elif segs[1] == "act":
        # Pre-1957 laws: /us/act/<date>/ch<N>; the chapter number names the law.
        if len(segs) >= 4 and segs[3].startswith("ch"):
            law = {"kind": "act", "act": f"/us/act/{segs[2]}/{segs[3]}", "date": segs[2]}
            rest = segs[4:]
        else:
            law = {"kind": "act", "act": f"/us/act/{segs[2]}", "date": segs[2]}
            rest = segs[3:]
    else:
        return None
    unit: list[list[str]] = []
    in_section = False
    for seg in rest:
        if in_section:
            unit.append(["sub", seg])
            continue
        for prefix, name in UNIT_PREFIXES:
            if seg.startswith(prefix) and len(seg) > len(prefix):
                unit.append([name, seg[len(prefix):]])
                in_section = name == "section"
                break
        else:
            unit.append(["unknown", seg])
    law["unit"] = unit
    return law


def read_source_credit(el: ET.Element | None, ctx: Context) -> dict[str, Any] | None:
    if el is None:
        return None
    buf = Buffer()
    walk(el, buf, ctx, f"sourceCredit {el.get('id')}")
    text, _ = buf.finish()
    groups: list[dict[str, Any]] = []
    lead: list[str] = [el.text or ""]
    current: dict[str, Any] | None = None

    def tail_into(node: ET.Element) -> None:
        if current is not None:
            current["_text"].append(node.tail or "")
        else:
            lead.append(node.tail or "")

    for child in el.iter():
        if child is el:
            continue
        name = local(child)
        if name == "ref":
            href = child.get("href") or ""
            raw = WS.sub(" ", "".join(child.itertext())).strip()
            law = parse_law_href(href)
            if law is not None:
                current = {"position": len(groups), "href": href, "raw": raw, **law, "statutes": [], "_text": [raw]}
                current.setdefault("date", None)
                groups.append(current)
            elif href.startswith("/us/stat/"):
                parts = href.split("/")
                entry = {"href": href, "raw": raw, "volume": parts[3] if len(parts) > 3 else None,
                         "page": parts[4] if len(parts) > 4 else None}
                if current is None:
                    current = {"position": len(groups), "href": None, "raw": None, "kind": "statute_only",
                               "act": None, "unit": [], "date": None, "statutes": [], "_text": []}
                    groups.append(current)
                current["statutes"].append(entry)
                current["_text"].append(raw)
            else:
                ctx.report("source_credit_ref", ctx.section_id, href=href)
            tail_into(child)
        elif name == "date":
            if current is not None and current["date"] is None:
                current["date"] = child.get("date")  # /us/act groups already carry theirs
            if current is not None:
                current["_text"].append(WS.sub(" ", "".join(child.itertext())))
            tail_into(child)
        elif name in INLINE:
            tail_into(child)
        # unknown elements were already reported by walk()
    for group in groups:
        group["text"] = WS.sub(" ", "".join(group.pop("_text"))).strip()
    return {
        "text": text,
        "lead": WS.sub(" ", "".join(lead)).strip(),
        "laws": groups,
        "linked": bool(groups),
    }


# ---------------------------------------------------------------------------
# Section and title lifts


def containers_of(path: list[ET.Element]) -> list[dict[str, Any]]:
    out = []
    for el in path:
        if local(el) in CONTAINERS:
            num = el.find(u("num"))
            heading = el.find(u("heading"))
            out.append(
                {
                    "level": local(el),
                    "identifier": el.get("identifier"),
                    "num": num.get("value") if num is not None else None,
                    "heading": WS.sub(" ", "".join(heading.itertext())).strip() if heading is not None else None,
                }
            )
    return out


def iter_sections(root: ET.Element):
    """Yield (section element, container path) for codified sections only.

    Sections quoted inside notes or quotedContent are text, not Code sections.
    """

    def visit(el: ET.Element, path: list[ET.Element]):
        for child in el:
            name = local(child)
            if name == "section":
                yield child, path
            elif name in ("notes", "note", "quotedContent", "toc", "meta"):
                continue
            else:
                yield from visit(child, path + [child])

    yield from visit(root, [])


def lift_section_el(el: ET.Element, path: list[ET.Element], title_num: str) -> dict[str, Any]:
    diagnostics: list[dict[str, Any]] = []
    sl = SectionLift(el, title_num, diagnostics)
    sl.source_credit_el = None
    root = sl.run()
    status = el.get("status") or "current"
    status_refs = []
    if el.get("status"):
        heading_el = el.find(u("heading"))
        if heading_el is not None:
            _, events = render(heading_el, sl.ctx, sl.id)
            status_refs = [e["href"] for e in events if e["kind"] == "ref"]
    transferred_to: list[str] = []
    if status in REMOVED:
        for note in sl.notes:
            if note["topic"] == "codification":
                for ref in note["refs"]:
                    href = ref["href"] or ""
                    if href.startswith("/us/usc/") and href not in transferred_to:
                        transferred_to.append(href)
        if not transferred_to:
            sl.ctx.report("transfer_target_missing", sl.id, status=status)
        elif len(transferred_to) > 1:
            sl.ctx.report("transfer_target_ambiguous", sl.id, targets=transferred_to)
    credit = read_source_credit(sl.source_credit_el, sl.ctx)
    enacting = None
    if credit and credit["laws"] and credit["laws"][0]["act"]:
        first = credit["laws"][0]
        enacting = {
            "act": first["act"],
            "kind": first["kind"],
            "href": first["href"],
            "raw": first["raw"],
            "unit": first["unit"],
            "date": first["date"],
            "statutes": [s["href"] for s in first["statutes"]],
            "basis": "first law listed in the source credit",
        }
    section: dict[str, Any] = {
        "id": sl.id,
        "identifiers": sl.ids,
        "number": sl.section_num,
        "citation": root["citation"],
        "heading": root.get("heading", ""),
        "status": status,
        "status_source": "uslm @status" if el.get("status") else "no @status (in force)",
        "status_refs": status_refs,
        "transferred_to": transferred_to,
        "containers": containers_of(path),
        "text": root.get("text", ""),
    }
    for key in ("continuation", "footnote_anchors", "tables"):
        if key in root:
            section[key] = root[key]
    section["footnotes"] = root["footnotes"]
    section["top_level"] = root["children"]
    known = {sl.id} | {node["id"] for node in sl.nodes}
    for ref in sl.refs:
        classify_ref(ref, sl.id, title_num, known)
    return {
        "section": section,
        "provisions": sl.nodes,
        "cross_references": sl.refs,
        "notes": sl.notes,
        "source_credit": credit,
        "enacting_act": enacting,
        "diagnostics": diagnostics,
    }


def section_of(href: str) -> str | None:
    parts = href.split("/")
    if len(parts) >= 5 and parts[1] == "us" and parts[2] == "usc" and parts[4].startswith("s"):
        return "/".join(parts[:5])
    return None


def classify_ref(ref: dict[str, Any], section_id: str, title_num: str, known: set[str]) -> None:
    href = ref.get("href") or ""
    title_prefix = f"/us/usc/t{title_num}/"
    if href == section_id or href.startswith(section_id + "/"):
        scope = "internal"
    elif href.startswith(title_prefix):
        scope = "title"
    elif href.startswith("/us/usc/"):
        scope = "usc"
    elif href.startswith(("/us/pl/", "/us/act/")):
        scope = "law"
    elif href.startswith("/us/stat/"):
        scope = "statute"
    else:
        scope = "other"
    ref["scope"] = scope
    ref["targets"] = [href]
    if scope == "internal":
        ref["exists"] = href in known
    else:
        ref["exists"] = None  # checked by the title lift when the target is in it
    ref["unresolved"] = [href] if ref["exists"] is False else []


def section_summary(lifted: dict[str, Any]) -> dict[str, Any]:
    provisions = lifted["provisions"]
    levels: dict[str, int] = {}
    for node in provisions:
        levels[node["level"]] = levels.get(node["level"], 0) + 1
    tables = sum(len(n.get("tables", [])) for n in provisions) + len(lifted["section"].get("tables", []))
    topics: dict[str, int] = {}
    for note in lifted["notes"]:
        topics[note["topic"]] = topics.get(note["topic"], 0) + 1
    scopes: dict[str, int] = {}
    for ref in lifted["cross_references"]:
        scopes[ref["scope"]] = scopes.get(ref["scope"], 0) + 1
    return {
        "provisions": len(provisions),
        "by_level": dict(sorted(levels.items(), key=lambda kv: OUTLINE.index(kv[0]))),
        "tables": tables,
        "footnotes": topics.get("footnote", 0),
        "footnote_anchors": sum(len(n.get("footnote_anchors", [])) for n in provisions)
        + len(lifted["section"].get("footnote_anchors", [])),
        "notes_by_topic": dict(sorted(topics.items())),
        "references_by_scope": dict(sorted(scopes.items())),
        "unresolved_references": sum(1 for r in lifted["cross_references"] if r["unresolved"]),
        "diagnostics": len(lifted["diagnostics"]),
    }


def load_root(source: Path) -> tuple[ET.Element, dict[str, Any]]:
    data, info = read_source(source)
    root = parse(data)
    if local(root) != "uscDoc" or namespace(root) != USLM:
        raise LiftError(f"{source.name}: not a USLM uscDoc")
    meta = doc_meta(root)
    meta.update(info)
    return root, meta


def title_number(root: ET.Element) -> str:
    ident = root.get("identifier") or ""
    match = re.fullmatch(r"/us/usc/t(\w+)", ident)
    if not match:
        raise LiftError(f"document identifier {ident!r} is not a USC title")
    return match.group(1)


def lift_section(source: Path, section_id: str | None) -> dict[str, Any]:
    root, meta = load_root(source)
    return lift_section_root(root, meta, section_id, source.name)


def lift_section_root(root: ET.Element, meta: dict[str, Any], section_id: str | None, name: str = "source") -> dict[str, Any]:
    title_num = title_number(root)
    found = [(el, path) for el, path in iter_sections(root)
             if section_id is None or section_id in (el.get("identifier") or "").split()]
    if len(found) != 1:
        raise LiftError(f"expected one section {section_id or ''} in {name}, found {len(found)}")
    el, path = found[0]
    body = lift_section_el(el, path, title_num)
    lifted = {"schema": SCHEMA, "generated_by": "python3 scripts/uscode_uslm.py section", "source": meta}
    lifted.update(body)
    lifted["summary"] = section_summary(lifted)
    return lifted


def lift_title(source: Path) -> dict[str, Any]:
    root, meta = load_root(source)
    return lift_title_root(root, meta)


def lift_title_root(root: ET.Element, meta: dict[str, Any]) -> dict[str, Any]:
    title_num = title_number(root)
    sections = []
    for el, path in iter_sections(root):
        body = lift_section_el(el, path, title_num)
        body["summary"] = section_summary(body)
        sections.append(body)
    # Every identifier the title defines, outside notes and quoted text.
    known: set[str] = set()

    def collect(el: ET.Element) -> None:
        for child in el:
            if local(child) in ("notes", "note", "quotedContent", "toc", "meta"):
                continue
            for ident in (child.get("identifier") or "").split():
                known.add(ident)
            collect(child)

    collect(root)
    index = SectionIndex(title_num)
    for body in sections:
        index.add(body["section"])

    def exists(href: str) -> bool:
        return href in known or index.covers(href)

    def check(ref: dict[str, Any]) -> None:
        href = ref.get("href") or ""
        if href.startswith(f"/us/usc/t{title_num}/") or href == f"/us/usc/t{title_num}":
            ref["exists"] = exists(href)
            target = index.find(section_of(href) or "")
            if target is not None and href not in known:
                ref["via_range"] = target["id"]
            if target is not None and target["status"] != "current":
                ref["target_status"] = target["status"]
                if target["transferred_to"]:
                    ref["redirect"] = redirect(target["id"], index)
        ref["unresolved"] = [href] if ref.get("exists") is False else []

    for body in sections:
        for ref in body["cross_references"]:
            check(ref)
        for note in body["notes"]:
            for ref in note["refs"]:
                check(ref)
        section = body["section"]
        if section["transferred_to"]:
            section["redirect"] = redirect(section["id"], index)
            for target in section["transferred_to"]:
                if target.startswith(f"/us/usc/t{title_num}/") and not exists(target):
                    body["diagnostics"].append(
                        {"kind": "transfer_target_dangling", "section": section["id"], "where": section["id"], "target": target}
                    )
        body["summary"] = section_summary(body)
    act_map: dict[str, dict[str, Any]] = {}
    for body in sections:
        enacting = body["enacting_act"]
        if enacting is None:
            continue
        entry = act_map.setdefault(enacting["act"], {"kind": enacting["kind"], "sections": []})
        entry["sections"].append({"section": body["section"]["id"], "unit": enacting["unit"], "href": enacting["href"]})
    lifted = {
        "schema": TITLE_SCHEMA,
        "generated_by": "python3 scripts/uscode_uslm.py title",
        "source": meta,
        "title": {"id": root.get("identifier"), "number": title_num},
        "sections": sections,
        "act_map": dict(sorted(act_map.items())),
    }
    lifted["summary"] = title_summary(lifted)
    return lifted


def section_key(number: str) -> tuple:
    """Order section numbers ("60e–3" < "60e–14" < "61") by their digit and letter runs."""
    return tuple((0, int(part)) if part.isdigit() else (1, part) for part in re.findall(r"\d+|[A-Za-z]+", number))


class SectionIndex:
    """Sections of one title by identifier, including ranges ("s5126...5129")."""

    def __init__(self, title_num: str) -> None:
        self.prefix = f"/us/usc/t{title_num}/s"
        self.exact: dict[str, dict[str, Any]] = {}
        self.ranges: list[tuple[tuple, tuple, dict[str, Any]]] = []

    def add(self, section: dict[str, Any]) -> None:
        for ident in section["identifiers"]:
            self.exact[ident] = section
            if ident.startswith(self.prefix) and "..." in ident:
                low, high = ident[len(self.prefix):].split("...", 1)
                self.ranges.append((section_key(low), section_key(high), section))

    def find(self, section_id: str) -> dict[str, Any] | None:
        if section_id in self.exact:
            return self.exact[section_id]
        if not section_id.startswith(self.prefix):
            return None
        key = section_key(section_id[len(self.prefix):])
        hits = [section for low, high, section in self.ranges if low <= key <= high]
        return hits[0] if len(hits) == 1 else None

    def covers(self, href: str) -> bool:
        # A range section has no sub-units, so only a whole-section href is covered.
        return section_of(href) == href and self.find(href) is not None


def redirect(start: str, index: SectionIndex) -> dict[str, Any]:
    """Follow transfer links within the title until a section that is not removed."""
    chain = [start]
    current = index.find(start)
    while current is not None:
        targets = current["transferred_to"]
        if len(targets) != 1:
            return {"chain": chain, "final": chain[-1] if len(chain) > 1 else None,
                    "complete": len(chain) > 1 and current["status"] == "current", "ambiguous": len(targets) > 1}
        nxt = targets[0]
        if nxt in chain:
            return {"chain": chain + [nxt], "final": None, "complete": False, "cycle": True}
        chain.append(nxt)
        current = index.find(section_of(nxt) or nxt)
    # The last target is outside this title (or not a section): followed as far as the title allows.
    return {"chain": chain, "final": chain[-1], "complete": False, "ambiguous": False}


def title_summary(lifted: dict[str, Any]) -> dict[str, Any]:
    sections = lifted["sections"]

    def count(values) -> dict[str, int]:
        out: dict[str, int] = {}
        for value in values:
            out[str(value)] = out.get(str(value), 0) + 1
        return dict(sorted(out.items()))

    statute_refs = [r for b in sections for r in b["cross_references"]]
    note_refs = [r for b in sections for n in b["notes"] for r in n["refs"]]
    removed = [b for b in sections if b["section"]["status"] in REMOVED]
    diagnostics = [d for b in sections for d in b["diagnostics"]]
    table_sections = [b["section"]["id"] for b in sections if b["summary"]["tables"]]
    footnote_sections = [b["section"]["id"] for b in sections if b["summary"]["footnotes"]]
    current = [b for b in sections if b["section"]["status"] == "current"]
    return {
        "sections": len(sections),
        "by_status": count(b["section"]["status"] for b in sections),
        "current_with_text": sum(1 for b in current if b["provisions"] or b["section"]["text"]),
        "current_with_notes": sum(1 for b in current if any(n["topic"] != "footnote" for n in b["notes"])),
        "removed_with_transfer_target": sum(1 for b in removed if b["section"]["transferred_to"]),
        "removed_without_transfer_target": [b["section"]["id"] for b in removed if not b["section"]["transferred_to"]],
        "redirect_chains_longer_than_one": sum(
            1 for b in removed if b["section"].get("redirect") and len(b["section"]["redirect"]["chain"]) > 2
        ),
        "provisions": sum(b["summary"]["provisions"] for b in sections),
        "sections_with_tables": table_sections,
        "statute_tables": sum(b["summary"]["tables"] for b in sections),
        "sections_with_footnotes": len(footnote_sections),
        "footnotes": sum(b["summary"]["footnotes"] for b in sections),
        "footnote_anchors": sum(b["summary"]["footnote_anchors"] for b in sections),
        "notes_by_topic": count(n["topic"] for b in sections for n in b["notes"]),
        "notes_by_group": count(n["group"] for b in sections for n in b["notes"]),
        "statute_references": len(statute_refs),
        "statute_references_by_scope": count(r["scope"] for r in statute_refs),
        "statute_references_dangling": [
            {"from": r["from"], "href": r["href"]} for r in statute_refs if r.get("exists") is False
        ],
        "statute_references_to_removed_sections": count(r["target_status"] for r in statute_refs if r.get("target_status")),
        "note_references": len(note_refs),
        "note_references_dangling": sum(1 for r in note_refs if r.get("exists") is False),
        "source_credit": {
            "sections_with_credit": sum(1 for b in sections if b["source_credit"]),
            "linked": sum(1 for b in sections if b["source_credit"] and b["source_credit"]["linked"]),
            "unlinked": [b["section"]["id"] for b in sections if b["source_credit"] and not b["source_credit"]["linked"]],
            "with_enacting_act": sum(1 for b in sections if b["enacting_act"]),
            "enacting_act_kinds": count(b["enacting_act"]["kind"] for b in sections if b["enacting_act"]),
            "distinct_enacting_acts": len(lifted["act_map"]),
        },
        "diagnostics_by_kind": count(d["kind"] for d in diagnostics),
        "unknown_elements": count(d.get("element") for d in diagnostics if d["kind"] in ("unknown_element", "unknown_class")),
    }


# ---------------------------------------------------------------------------
# Excerpts, diff, fetch


def excerpt(source: Path, section_id: str) -> bytes:
    data, info = read_source(source)
    text = data.decode("utf-8")
    needle = f'identifier="{section_id}"'
    hits = [m.start() for m in re.finditer(re.escape(needle), text)]
    starts = [text.rfind("<section", 0, h) for h in hits]
    starts = [s for s, h in zip(starts, hits) if s >= 0 and ">" not in text[s:h]]
    if len(starts) != 1:
        raise LiftError(f"{section_id}: expected one <section> start, found {len(starts)}")
    start = starts[0]
    depth, pos = 0, start
    tag = re.compile(r"<(/?)section\b")
    for match in tag.finditer(text, start):
        depth += -1 if match.group(1) else 1
        if depth == 0:
            pos = text.index(">", match.end()) + 1
            break
    else:
        raise LiftError(f"{section_id}: unterminated section")
    root_open = re.search(r"<uscDoc\b[^>]*>", text).group(0)
    meta = re.search(r"<meta>.*?</meta>", text, re.S).group(0)
    begin = len(text[:start].encode("utf-8"))
    end = len(text[:pos].encode("utf-8"))
    origin = {
        "file": info["file"],
        "sha256": info["sha256"],
        "member": info.get("member"),
        "member_sha256": info.get("member_sha256"),
        "section": section_id,
        "bytes": [begin, end],
    }
    head = '<?xml version="1.0" encoding="UTF-8"?>\n'
    comment = f"<!-- axeyum-excerpt {json.dumps(origin, sort_keys=True)} -->\n"
    return (head + comment + root_open + "\n" + meta + "\n<main>\n" + text[start:pos] + "\n</main>\n</uscDoc>\n").encode("utf-8")


def diff_v1_v2(v1: dict[str, Any], v2: dict[str, Any]) -> dict[str, Any]:
    """Compare a GovInfo v1 lift with a USLM v2 lift of the same section."""
    a = {n["id"]: n for n in v1["provisions"]}
    b = {n["id"]: n for n in v2["provisions"]}

    def norm(text: str | None) -> str:
        return WS.sub(" ", (text or "").replace(" ", " ")).strip()

    def own(node: dict[str, Any]) -> str:
        # v1 keeps a provision's heading inside its text; v2 separates it.
        return norm(node.get("text"))

    # GovInfo prints straight quotes where OLRC prints typographic ones.
    quotes = str.maketrans({"\u201c": '"', "\u201d": '"', "\u2018": "'", "\u2019": "'"})
    text_diffs = []
    for pid in sorted(set(a) & set(b), key=list(b).index):
        if own(a[pid]) != own(b[pid]):
            text_diffs.append(
                {
                    "provision": pid,
                    "quotes_only": own(a[pid]).translate(quotes) == own(b[pid]).translate(quotes),
                    "govinfo": own(a[pid]),
                    "uslm": own(b[pid]),
                }
            )
    foot_text_a = {pid: n["footnotes"] for pid, n in a.items() if n["footnotes"]}
    foot_text_b = {pid: n["footnotes"] for pid, n in b.items() if n["footnotes"]}
    v1_external = sorted({r["citation"] for r in v1["cross_references"] if r["scope"] == "external"})
    v2_hrefs = sorted({r["href"] for r in v2["cross_references"]})
    cont_a = {pid: norm(n.get("continuation")) for pid, n in a.items() if n.get("continuation")}
    cont_b = {pid: norm(n.get("continuation")) for pid, n in b.items() if n.get("continuation")}
    foot_a = {pid: len(n["footnotes"]) for pid, n in a.items() if n["footnotes"]}
    foot_b = {pid: len(n["footnotes"]) for pid, n in b.items() if n["footnotes"]}
    return {
        "govinfo": {"file": v1["source"]["file"], "current_through": v1["source"].get("current_through")},
        "uslm": {"file": v2["source"]["file"], "release_point": v2["source"].get("release_point")},
        "provisions": {"govinfo": len(a), "uslm": len(b), "common": len(set(a) & set(b))},
        "only_govinfo": sorted(set(a) - set(b)),
        "only_uslm": sorted(set(b) - set(a)),
        "level_mismatches": [pid for pid in set(a) & set(b) if a[pid]["level"] != b[pid]["level"]],
        "parent_mismatches": [pid for pid in set(a) & set(b) if a[pid]["parent"] != b[pid]["parent"]],
        "text_mismatches": text_diffs,
        "continuation": {
            "govinfo": cont_a,
            "uslm": cont_b,
            "same": cont_a == cont_b,
        },
        "footnotes": {
            "govinfo": foot_a,
            "uslm": foot_b,
            "same_placement": foot_a == foot_b,
            "same_text_up_to_quote_style": {k: [norm(t).translate(quotes) for t in v] for k, v in foot_text_a.items()}
            == {k: [norm(t).translate(quotes) for t in v] for k, v in foot_text_b.items()},
        },
        "references": {
            "govinfo_internal_from_prose": sum(1 for r in v1["cross_references"] if r["scope"] == "internal"),
            "govinfo_external_citations_from_prose": v1_external,
            "uslm_ref_hrefs": v2_hrefs,
            "note": "USLM marks up references that leave the section; references between units of "
            "the section (\"subsection (c)\") carry no href, so the v1 prose resolver has no markup counterpart.",
        },
        "text_mismatches_not_quotes_only": sum(1 for d in text_diffs if not d["quotes_only"]),
    }


def fetch(release: str, titles: list[str], dest: Path) -> list[Path]:
    pins = RELEASES.get(release)
    if pins is None:
        raise LiftError(f"release point {release} is not pinned in RELEASES")
    congress, law = release.split("-")
    out = []
    for title in titles:
        for kind in ("xml",):
            name = f"{kind}_usc{int(title):02d}@{release}.zip"
            if name not in pins:
                raise LiftError(f"{name} is not pinned")
            target = dest / release / name
            if not target.exists():
                target.parent.mkdir(parents=True, exist_ok=True)
                url = DOWNLOAD.format(congress=congress, law=law, name=name)
                request = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (generic research client)"})
                with urllib.request.urlopen(request, timeout=120) as response:
                    data = response.read()
                if hashlib.sha256(data).hexdigest() != pins[name]:
                    raise LiftError(f"{name}: sha256 mismatch against the pin")
                target.write_bytes(data)
            elif hashlib.sha256(target.read_bytes()).hexdigest() != pins[name]:
                raise LiftError(f"{target}: sha256 mismatch against the pin")
            out.append(target)
    return out


def dump(obj: Any) -> str:
    return json.dumps(obj, indent=2, ensure_ascii=False) + "\n"


def write_or_check(path: Path, text: str, check: bool) -> bool:
    if check:
        current = path.read_text(encoding="utf-8") if path.exists() else ""
        if current != text:
            print(f"error: {path} is stale; rerun scripts/uscode_uslm.py", file=sys.stderr)
            return False
        return True
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    return True


def report_diagnostics(diagnostics: list[dict[str, Any]], limit: int = 20) -> None:
    for entry in diagnostics[:limit]:
        print(f"  diagnostic: {json.dumps(entry, ensure_ascii=False)}", file=sys.stderr)
    if len(diagnostics) > limit:
        print(f"  ... {len(diagnostics) - limit} more diagnostics", file=sys.stderr)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = parser.add_subparsers(dest="command", required=True)
    p = sub.add_parser("section")
    p.add_argument("source", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("--section")
    p.add_argument("--check", action="store_true")
    p = sub.add_parser("title")
    p.add_argument("source", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("--summary", type=Path)
    p.add_argument("--check", action="store_true")
    p = sub.add_parser("excerpt")
    p.add_argument("source", type=Path)
    p.add_argument("section")
    p.add_argument("out", type=Path)
    p.add_argument("--check", action="store_true")
    p = sub.add_parser("diff")
    p.add_argument("govinfo", type=Path)
    p.add_argument("uslm", type=Path)
    p.add_argument("--out", type=Path)
    p.add_argument("--check", action="store_true")
    p = sub.add_parser("fetch")
    p.add_argument("release")
    p.add_argument("titles", nargs="+")
    p.add_argument("--dest", type=Path, default=DEFAULT_DEST)
    args = parser.parse_args(argv)
    try:
        if args.command == "section":
            lifted = lift_section(args.source, args.section)
            ok = write_or_check(args.out, dump(lifted), args.check)
            s = lifted["summary"]
            print(
                f"lifted {lifted['section']['citation']} ({lifted['section']['status']}): "
                f"{s['provisions']} provisions, {s['tables']} tables, {s['footnotes']} footnotes, "
                f"{sum(s['notes_by_topic'].values())} notes, {sum(s['references_by_scope'].values())} references, "
                f"{s['unresolved_references']} unresolved, {s['diagnostics']} diagnostics"
            )
            report_diagnostics(lifted["diagnostics"])
            return 0 if ok else 1
        if args.command == "title":
            lifted = lift_title(args.source)
            ok = write_or_check(args.out, dump(lifted), args.check)
            if args.summary:
                summary = {"schema": TITLE_SCHEMA + "#summary", "source": lifted["source"], "summary": lifted["summary"]}
                ok = write_or_check(args.summary, dump(summary), args.check) and ok
            s = lifted["summary"]
            print(
                f"lifted {lifted['title']['id']}: {s['sections']} sections {s['by_status']}, "
                f"{s['provisions']} provisions, {s['statute_tables']} statute tables, {s['footnotes']} footnotes, "
                f"{s['statute_references']} statute refs ({len(s['statute_references_dangling'])} dangling), "
                f"{sum(s['diagnostics_by_kind'].values())} diagnostics"
            )
            return 0 if ok else 1
        if args.command == "excerpt":
            data = excerpt(args.source, args.section)
            if args.check:
                ok = args.out.exists() and args.out.read_bytes() == data
                if not ok:
                    print(f"error: {args.out} differs from a fresh excerpt", file=sys.stderr)
                return 0 if ok else 1
            args.out.write_bytes(data)
            print(f"wrote {args.out} ({len(data)} bytes)")
            return 0
        if args.command == "diff":
            v1 = json.loads(args.govinfo.read_text(encoding="utf-8"))
            v2 = json.loads(args.uslm.read_text(encoding="utf-8"))
            result = diff_v1_v2(v1, v2)
            text = dump(result)
            if args.out:
                if not write_or_check(args.out, text, args.check):
                    return 1
            else:
                sys.stdout.write(text)
            p_ = result["provisions"]
            print(
                f"diff: {p_['govinfo']} GovInfo vs {p_['uslm']} USLM provisions, {p_['common']} common, "
                f"{len(result['text_mismatches'])} text mismatches "
                f"({result['text_mismatches_not_quotes_only']} beyond quote style), "
                f"continuation same={result['continuation']['same']}, "
                f"footnotes same placement={result['footnotes']['same_placement']} text={result['footnotes']['same_text_up_to_quote_style']}",
                file=sys.stderr,
            )
            return 0
        if args.command == "fetch":
            for path in fetch(args.release, args.titles, args.dest):
                print(path)
            return 0
    except LiftError as error:
        print(f"error: {error}", file=sys.stderr)
        return 1
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
