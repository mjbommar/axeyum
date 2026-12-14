#!/usr/bin/env python3
"""Tests for the typed rules IR (schema axeyum.rules-ir/v2, ADR-2160) in scripts/rules_ir.py.

One test per feature and per gate, each on a minimal pack built in a temporary
directory, so deleting one gate in rules_ir.py kills the test named after it.
The regression fixtures under docs/rules-as-code/regressions/title2-typed/
replay the high-severity findings of the Title 2 encoding audit: every audited
fact pattern now gets the answer the statute requires, and the old rule either
no longer type-checks or still gives the audited wrong answer (so the fixture
is what changed, not the facts).

The semantic gates (vacuity, depends_on, input sensitivity, exception effect) take
a solver; tests pass a stand-in (FakeSolver) so they run without a build, and the
tests that need the real rules_check binary (AXEYUM_RULES_CHECK, or a build under
CARGO_TARGET_DIR or ./target) skip, saying so, when it is absent. The rejected
fixtures under docs/rules-as-code/regressions/title2-vacuous/ are audited
encodings that passed every earlier gate; each must fail its semantic gate.

The quantity sidecar (quantities.json) has delete-one-check controls: each of
its checks (quote verbatim, value per kind, comparator set, duplicates, keys,
source kind, schema tag, gate integration, provenance) is required by a test.

Run:    python3 scripts/tests/test-rules-ir-typed.py
Mutate: RULES_IR_PATH=/path/to/mutated/rules_ir.py python3 scripts/tests/test-rules-ir-typed.py
        (the module under test is loaded from that path; the fixtures stay in the tree).
The SMT side of the differential (evaluate() versus the emitted obligations) is
decided by `cargo test -p axeyum-solver --features full --test rules_as_code_examples`.
"""

from __future__ import annotations

import atexit
import importlib.util
import json
import os
import shutil
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
MODULE_PATH = Path(os.environ.get("RULES_IR_PATH", ROOT / "scripts" / "rules_ir.py"))
_spec = importlib.util.spec_from_file_location("rules_ir_under_test", MODULE_PATH)
ir = importlib.util.module_from_spec(_spec)
assert _spec.loader is not None
sys.modules["rules_ir_under_test"] = ir
_spec.loader.exec_module(ir)
ir.ROOT = ROOT  # a mutated copy outside the tree still resolves repo paths

REGRESSIONS = ROOT / "docs" / "rules-as-code" / "regressions" / "title2-typed"
REJECTED = ROOT / "docs" / "rules-as-code" / "regressions" / "title2-vacuous"
CFAA = ROOT / "docs" / "rules-as-code" / "examples" / "cfaa-1030-v0" / "rules.json"

SECTION = "/us/usc/t99/s1"
TEXT_A = (
    "The officer shall file the notice at least 90 days before the effective date, "
    "and debate shall be limited to not more than ten hours, unless waived by the Committee. "
    "The fee may not exceed $5,000, or 2.5 percent of the appropriation, for the fiscal year."
)
TEXT_B = "The report shall be submitted not later than December 15 next following the close of the fiscal year."


def day(text: str) -> int:
    return ir.parse_date(text, "test")


class Pack:
    """A minimal v2 pack written to a temporary directory."""

    def __init__(self, quantities: list[dict] | None = None, sidecar: dict | None = None, **rules) -> None:
        base = Path(tempfile.mkdtemp(prefix="rules-ir-test-"))
        atexit.register(shutil.rmtree, base, True)
        lifted = {
            "schema": "axeyum.uscode.lifted/v1",
            "generated_by": "test fixture",
            "source": {"edition": "test", "current_through": "2024-01-01", "sha256": "0" * 64},
            "section": {"id": SECTION, "citation": "99 U.S.C. § 1", "heading": "Test", "top_level": []},
            "provisions": [
                {"id": f"{SECTION}/a", "parent": SECTION, "level": "subsection", "enumerator": "a",
                 "citation": "99 U.S.C. § 1(a)", "text": TEXT_A, "footnotes": [], "children": []},
                {"id": f"{SECTION}/b", "parent": SECTION, "level": "subsection", "enumerator": "b",
                 "citation": "99 U.S.C. § 1(b)", "text": TEXT_B, "footnotes": [], "children": []},
            ],
            "cross_references": [],
            "definitions": [],
            "term_uses": [],
            "quantities": [
                {"provision": SECTION + q.pop("at", "/a"), **q} for q in (quantities or [])
            ],
        }
        (base / "lifted.json").write_text(json.dumps(lifted))
        data = {
            "schema": "axeyum.rules-ir/v2",
            "id": "test_pack",
            "lifted": str(base / "lifted.json"),
            "facts": [],
            "predicates": [],
            "obligations": [],
        }
        data.update(rules)
        if sidecar is not None:
            (base / "quantities.json").write_text(json.dumps(sidecar))
            data["quantities"] = "quantities.json"
        self.path = base / "rules.json"
        self.path.write_text(json.dumps(data))

    def load(self):
        return ir.Rules(self.path)

    def problems(self) -> list[str]:
        return self.load().trace()["problems"]


def fact(name: str, sort: str, **extra) -> dict:
    return {"name": name, "sort": sort, "provision": "/a", "anchor": "the effective date", **extra}


def pred(name: str, sort: str, expr: str, anchor: str = "the effective date", provision: str = "/a", **extra) -> dict:
    return {"name": name, "sort": sort, "provision": provision, "anchor": anchor, "expr": expr, **extra}


TYPED_FACTS = [
    fact("d1", "Date", domain={"min": "2020-01-01", "max": "2030-12-31"}),
    fact("d2", "Date", domain={"min": "2020-01-01", "max": "2030-12-31"}),
    fact("m1", "Money", domain={"min": "$0", "max": "$1000000"}),
    fact("m2", "Money", domain={"min": "$0", "max": "$1000000"}),
    fact("h1", "Duration", unit="hours", domain={"min": "0 hours", "max": "100 hours"}),
    fact("s1", "Duration", unit="seconds", domain={"min": "0 seconds", "max": "1000000 seconds"}),
    fact("n1", "Int", domain={"min": 0, "max": 100}),
    fact("y1", "Year", domain={"min": 2018, "max": 2032}),
    fact("flag", "Bool"),
]
TYPED_VALUES = {
    "d1": "2024-01-31", "d2": "2024-12-15", "m1": "$1000", "m2": "$25.50", "h1": "10 hours",
    "s1": "3600 seconds", "n1": 7, "y1": 2025, "flag": True,
}


def typed_pack(**rules) -> Pack:
    base = {"facts": TYPED_FACTS, "lists": [{"name": "both", "sort": "Money", "items": ["m1", "m2"]}]}
    base.update(rules)
    return Pack(**base)


# ---------------------------------------------------------------------------
# Calendar and money semantics (the definitions evaluate() and the SMT share)


class CalendarSemantics(unittest.TestCase):
    def test_add_months_clamps_to_month_end(self) -> None:
        self.assertEqual(ir.cal_add_months(day("2024-01-31"), 1), day("2024-02-29"))
        self.assertEqual(ir.cal_add_months(day("2023-01-31"), 1), day("2023-02-28"))
        self.assertEqual(ir.cal_add_months(day("2024-03-31"), -1), day("2024-02-29"))
        self.assertEqual(ir.cal_add_months(day("2024-02-29"), 12), day("2025-02-28"))
        self.assertEqual(ir.cal_add_months(day("2024-11-30"), 3), day("2025-02-28"))

    def test_us_federal_fiscal_year(self) -> None:
        self.assertEqual(ir.cal_fiscal_year_of(day("2024-09-30"), 10), 2024)
        self.assertEqual(ir.cal_fiscal_year_of(day("2024-10-01"), 10), 2025)
        self.assertEqual(ir.cal_fiscal_year_of(day("2024-10-01"), 1), 2024)
        self.assertEqual(ir.cal_fiscal_year_of(day("2024-07-01"), 7), 2025)
        self.assertEqual(ir.cal_fiscal_year_start(2025, 10), day("2024-10-01"))
        self.assertEqual(ir.cal_fiscal_year_end(2025, 10), day("2025-09-30"))

    def test_next_date_after_is_strict(self) -> None:
        self.assertEqual(ir.cal_next_date_after(day("2024-12-15"), 12, 15), day("2025-12-15"))
        self.assertEqual(ir.cal_next_date_after(day("2024-12-14"), 12, 15), day("2024-12-15"))
        self.assertEqual(ir.cal_next_date_after(day("2024-09-30"), 2, 29), day("2025-02-28"))

    def test_rounding_modes(self) -> None:
        cases = {
            "floor": {Fraction(5, 2): 2, Fraction(-5, 2): -3, Fraction(7, 3): 2},
            "ceil": {Fraction(5, 2): 3, Fraction(-5, 2): -2, Fraction(7, 3): 3},
            "half_up": {Fraction(5, 2): 3, Fraction(-5, 2): -2, Fraction(7, 3): 2},
        }
        for mode, table in cases.items():
            for value, expected in table.items():
                self.assertEqual(ir.round_fraction(value, mode), expected, (mode, value))

    def test_typed_fact_values(self) -> None:
        self.assertEqual(ir.parse_money("$1,234.56", "t"), 123456)
        self.assertEqual(ir.parse_money("-$5", "t"), -500)
        with self.assertRaisesRegex(ir.RulesError, "YYYYMMDD"):
            ir.parse_date(20241015, "t")
        with self.assertRaisesRegex(ir.RulesError, "not in days"):
            ir.parse_value("Duration:days", "90 hours", "t")
        with self.assertRaisesRegex(ir.RulesError, "Money"):
            ir.parse_value("Money", 5000, "t")


# ---------------------------------------------------------------------------
# One example per operator (the same examples as docs/rules-as-code/typed-ir.md)


class Operators(unittest.TestCase):
    EXAMPLES = [
        ("(date 2024-12-15)", "Date", "2024-12-15"),
        ("(add_days d1 30)", "Date", "2024-03-01"),
        ("(add_days d1 (days 30))", "Date", "2024-03-01"),
        ("(add_months d1 1)", "Date", "2024-02-29"),
        ("(add_years d1 1)", "Date", "2025-01-31"),
        ("(days_between d1 d2)", "Duration:days", "319 days"),
        ("(year_of d2)", "Year", 2024),
        ("(fiscal_year_of d2)", "Year", 2025),
        ("(fiscal_year_of d2 1)", "Year", 2024),
        ("(fiscal_year_start y1)", "Date", "2024-10-01"),
        ("(fiscal_year_end y1)", "Date", "2025-09-30"),
        ("(date_in_year y1 2 29)", "Date", "2025-02-28"),
        ("(next_date_after d2 12 15)", "Date", "2025-12-15"),
        ("(< d1 d2)", "Bool", True),
        ("(to_unit h1 seconds)", "Duration:seconds", "36000 seconds"),
        ("(<= s1 (to_unit (hours 10) seconds))", "Bool", True),
        ("(+ m1 m2)", "Money", "$1025.50"),
        ("(sum both)", "Money", "$1025.50"),
        ("(max m1 m2)", "Money", "$1000.00"),
        ("(min m1 m2)", "Money", "$25.50"),
        ("(* 3 m2)", "Money", "$76.50"),
        ("(percent_of m1 2.5 floor)", "Money", "$25.00"),
        ("(percent_of m2 2.5 floor)", "Money", "$0.63"),
        ("(percent_of m2 2.5 ceil)", "Money", "$0.64"),
        ("(percent_of m2 2.5 half_up)", "Money", "$0.64"),
        ("(= (usd 25) (percent_of m1 2.5))", "Bool", True),
        ("(= m2 (percent_of m1 2.5))", "Bool", False),
        ("(round (scale m2 1 3) floor)", "Money", "$8.50"),
        ("(round_up_multiple m2 (usd 10))", "Money", "$30.00"),
        ("(round_down_multiple m2 (usd 10))", "Money", "$20.00"),
        ("(round_up_multiple m1 (usd 1000))", "Money", "$1000.00"),
        ("(>= y1 (year_number 2025))", "Bool", True),
        ("(- y1 (year_number 2020))", "Int", 5),
        ("(ite flag (days 3) (days 7))", "Duration:days", "3 days"),
    ]

    def test_operator_examples(self) -> None:
        rules = typed_pack().load()
        for text, type_, expected in self.EXAMPLES:
            lowerer = ir.Lowerer(rules, "t", rules._resolve)
            low = lowerer.lower(ir.parse_sexpr(text))
            self.assertEqual(low.type, type_, text)
            value = rules.eval_expr(text, TYPED_VALUES)
            self.assertEqual(ir.render_value(type_, value), expected, text)

    def test_month_arithmetic_rejects_unbounded_dates(self) -> None:
        pack = typed_pack(facts=[fact("free", "Date")])
        rules = pack.load()
        with self.assertRaisesRegex(ir.RulesError, "bounded argument"):
            ir.Lowerer(rules, "t", rules._resolve).lower(ir.parse_sexpr("(add_months free 1)"))


# ---------------------------------------------------------------------------
# Unit checking


class UnitChecking(unittest.TestCase):
    ERRORS = [
        ("(<= s1 (hours 10))", "Duration:seconds with Duration:hours.*to_unit"),
        ("(<= s1 36000)", "bare number carries no unit"),
        ("(< d1 20240101)", "Date with Int"),
        ("(+ d1 90)", "use add_days"),
        ("(- d2 d1)", "days_between"),
        ("(= m1 5)", "Money with Int"),
        ("(< m1 h1)", "Money with Duration:hours"),
        ("(to_unit (seconds 10) hours)", "would round"),
        ("(to_unit (months 1) days)", "no fixed length"),
        ("(* m1 n1)", "nonlinear"),
        ("(+ y1 y1)", "Year can only be offset"),
        ("(year 2)", "ambiguous"),
        ("(add_days d1 h1)", "add_days adds Duration:days"),
        ("(+ (percent_of m1 2.5) h1)", "compares Exact:Money with Duration:hours|incompatible|Money"),
    ]

    def test_incompatible_sorts_and_units_are_compile_errors(self) -> None:
        rules = typed_pack().load()
        for text, pattern in self.ERRORS:
            with self.assertRaisesRegex(ir.RulesError, pattern, msg=text):
                ir.Lowerer(rules, "t", rules._resolve).lower(ir.parse_sexpr(text))

    def test_unrounded_percent_cannot_be_a_money_rule(self) -> None:
        pack = typed_pack(predicates=[pred("fee", "Money", "(percent_of m1 2.5)")])
        with self.assertRaisesRegex(ir.RulesError, "predicate fee .* Exact:Money.*round"):
            pack.load()

    def test_v1_rejects_typed_sorts(self) -> None:
        pack = Pack(schema="axeyum.rules-ir/v1", facts=TYPED_FACTS)
        with self.assertRaisesRegex(ir.RulesError, "fact d1: sort Date needs schema"):
            pack.load()


# ---------------------------------------------------------------------------
# Literal gate: a literal must be a stated quantity in the stated unit


class LiteralGate(unittest.TestCase):
    QUANTITIES = [
        {"kind": "period", "comparator": ">=", "value": 90, "unit": "day", "raw": "at least 90 days before"},
        {"kind": "period", "comparator": "<=", "value": 10, "unit": "hour", "raw": "not more than ten hours"},
        {"kind": "money_usd", "comparator": "<=", "value": 5000, "raw": "may not exceed $5,000"},
        {"kind": "percent", "comparator": "=", "value": 2.5, "raw": "2.5 percent"},
    ]

    def pack(self, expr: str, facts: list | None = None) -> Pack:
        return Pack(self.QUANTITIES, facts=facts or TYPED_FACTS, predicates=[pred("p", "Bool", expr)])

    def test_stated_literals_pass(self) -> None:
        pack = self.pack("(and (>= (days_between d1 d2) (days 90)) (<= h1 (hours 10)) (<= m1 (usd 5000)) (= m2 (percent_of m1 2.5)))")
        self.assertEqual(pack.problems(), [])

    def test_literal_unit_must_match_lifted_quantity(self) -> None:
        problems = self.pack("(<= h1 (to_unit (days 10) hours))").problems()
        self.assertTrue(any("predicate p: literal (days 10) has the wrong unit" in p for p in problems), problems)

    def test_bare_literal_where_text_states_money(self) -> None:
        facts = [fact("amount", "Int", domain={"min": 0, "max": 100000})]
        problems = self.pack("(<= amount 5000)", facts).problems()
        self.assertTrue(any("literal 5000 has the wrong unit" in p and "(usd 5000)" in p for p in problems), problems)

    def test_unstated_literal(self) -> None:
        problems = self.pack("(>= (days_between d1 d2) (days 30))").problems()
        self.assertTrue(any("literal (days 30) is not a quantity stated" in p for p in problems), problems)

    def test_comparator_must_match_text(self) -> None:
        problems = self.pack("(> (days_between d1 d2) (days 90))").problems()
        self.assertTrue(any("compares with > (days 90)" in p for p in problems), problems)


# ---------------------------------------------------------------------------
# Quantity sidecar: quantities a model read, checked by code


def sidecar(*entries: dict, source: dict | None = None) -> dict:
    return {
        "schema": "axeyum.rules-quantities/v1",
        "source": source or {"kind": "model", "model": "test-model", "run": "r1", "extracted_at": "2026-11-26"},
        "quantities": [{"provision": SECTION + entry.pop("at", "/a"), **entry} for entry in entries],
    }


def ten_hours(**override) -> dict:
    return {"quote": "not more than ten hours", "kind": "duration", "value": "10 hours", "comparator": "le", **override}


class QuantitySidecar(unittest.TestCase):
    EXPR = "(<= h1 (hours 10))"

    def pack(self, *entries: dict, expr: str | None = None, source: dict | None = None, **rules) -> Pack:
        return Pack(
            [], sidecar(*entries, source=source), facts=TYPED_FACTS,
            predicates=[pred("p", "Bool", expr or self.EXPR)], **rules,
        )

    def rejected(self, *entries: dict, source: dict | None = None) -> str:
        with self.assertRaises(ir.RulesError) as caught:
            self.pack(*entries, source=source).load()
        return str(caught.exception)

    def test_literal_matched_only_via_sidecar_passes_and_records_provenance(self) -> None:
        rules = self.pack(ten_hours()).load()
        trace = rules.trace()
        self.assertEqual(trace["problems"], [])
        [record] = trace["literal_provenance"]
        self.assertEqual(record["literal"], "(hours 10)")
        self.assertEqual(record["comparators"], ["<="])
        self.assertTrue(record["sidecar_only"])
        self.assertEqual(
            record["grounds"],
            [{"from": "sidecar", "source": "model", "index": 0, "quote": "not more than ten hours", "comparator": "le"}],
        )
        _, compiled = ir.compile_rules(rules)
        self.assertEqual(compiled["counts"]["sidecar_only_literals"], 1)
        self.assertEqual(compiled["quantities"]["source"]["model"], "test-model")
        self.assertEqual(compiled["literal_provenance"], [record])

    def test_without_the_sidecar_the_literal_is_unstated(self) -> None:
        problems = Pack([], facts=TYPED_FACTS, predicates=[pred("p", "Bool", self.EXPR)]).problems()
        self.assertTrue(any("literal (hours 10) is not a quantity stated" in p for p in problems), problems)

    def test_lifter_and_sidecar_grounds_are_both_recorded(self) -> None:
        lifter = [{"kind": "money_usd", "comparator": "<=", "value": 5000, "raw": "may not exceed $5,000"}]
        entry = {"quote": "may not exceed $5,000", "kind": "money", "value": "$5000", "comparator": "le"}
        rules = Pack(lifter, sidecar(entry), facts=TYPED_FACTS, predicates=[pred("p", "Bool", "(<= m1 (usd 5000))")]).load()
        [record] = rules.trace()["literal_provenance"]
        self.assertEqual([g["from"] for g in record["grounds"]], ["lifter", "sidecar"])
        self.assertFalse(record["sidecar_only"])

    def test_quote_must_occur_verbatim_in_its_provision(self) -> None:
        message = self.rejected(ten_hours(quote="not more than 10 hours"))
        self.assertIn("'not more than 10 hours'", message)
        self.assertIn(f"quote does not occur verbatim in {SECTION}/a", message)
        # The words are in (a), not in (b): the quote is checked against the provision it names.
        message = self.rejected(ten_hours(at="/b"))
        self.assertIn(f"quote does not occur verbatim in {SECTION}/b", message)

    def test_provision_must_exist(self) -> None:
        self.assertIn("is not in the lifted section", self.rejected(ten_hours(at="/z")))

    def test_value_must_parse_for_its_kind(self) -> None:
        bad = [
            ("duration", "ten hours"), ("duration", "10 hour"), ("duration", "10 fortnights"),
            ("money", "5000"), ("date", "2024-13-01"), ("date", "13-01"), ("date", "20241215"),
            ("percent", "2.5%"), ("count", "seven"), ("year", "-1977"), ("fraction", "1/0"), ("duration", 10),
        ]
        for kind, value in bad:
            with self.subTest(kind=kind, value=value):
                self.assertIn(repr(value), self.rejected(ten_hours(kind=kind, value=value)))

    def test_kind_must_be_known(self) -> None:
        self.assertIn("kind must be one of", self.rejected(ten_hours(kind="period")))

    def test_comparator_must_be_in_the_set(self) -> None:
        for comparator in ("<=", "null", "at_most"):
            with self.subTest(comparator=comparator):
                self.assertIn("comparator must be one of", self.rejected(ten_hours(comparator=comparator)))

    def test_no_duplicate_quantity(self) -> None:
        message = self.rejected(ten_hours(), ten_hours(quote="ten hours"))
        self.assertIn("duplicates quantity 0", message)
        # Same value with a different comparator is a different statement.
        self.pack(ten_hours(), ten_hours(quote="ten hours", comparator=None)).load()

    def test_entry_keys_are_closed_and_complete(self) -> None:
        self.assertIn("unknown keys ['valeu']", self.rejected({**ten_hours(), "valeu": "1"}))
        entry = ten_hours()
        del entry["comparator"]
        self.assertIn("missing keys ['comparator']", self.rejected(entry))

    def test_source_kind_is_model_or_manual(self) -> None:
        self.assertIn("source.kind must be one of", self.rejected(ten_hours(), source={"kind": "llm"}))
        self.assertIn("source.model must name the model", self.rejected(ten_hours(), source={"kind": "model"}))
        self.pack(ten_hours(), source={"kind": "manual"}).load()

    def test_schema_tag_is_checked(self) -> None:
        pack = self.pack(ten_hours())
        path = pack.path.parent / "quantities.json"
        data = json.loads(path.read_text())
        data["schema"] = "axeyum.rules-quantities/v0"
        path.write_text(json.dumps(data))
        with self.assertRaises(ir.RulesError) as caught:
            pack.load()
        self.assertIn("schema must be", str(caught.exception))

    def test_sidecar_comparator_and_unit_are_enforced(self) -> None:
        problems = self.pack(ten_hours(), expr="(< h1 (hours 10))").load().trace()["problems"]
        self.assertTrue(any("compares with < (hours 10)" in p for p in problems), problems)
        problems = self.pack(ten_hours(), expr="(<= h1 (to_unit (days 10) hours))").load().trace()["problems"]
        self.assertTrue(any("literal (days 10) has the wrong unit" in p for p in problems), problems)
        problems = self.pack(ten_hours(comparator=None)).load().trace()["problems"]
        self.assertTrue(any("states ['no comparator'] (hours 10)" in p for p in problems), problems)

    def test_grounds_are_the_entries_with_the_comparator_used(self) -> None:
        rules = self.pack(ten_hours(comparator=None), ten_hours(quote="ten hours")).load()
        [record] = rules.trace()["literal_provenance"]
        self.assertEqual([g["quote"] for g in record["grounds"]], ["ten hours"])

    def test_lifter_eq_comparator_reads_as_equality(self) -> None:
        lifter = [{"kind": "money_usd", "comparator": "eq", "value": 5000, "raw": "$5,000"}]
        pack = Pack(lifter, facts=TYPED_FACTS, predicates=[pred("p", "Bool", "(= m1 (usd 5000))")])
        self.assertEqual(pack.problems(), [])

    def test_recurring_month_day(self) -> None:
        entries = (
            {"at": "/b", "quote": "not later than December 15 next following", "kind": "date", "value": "12-15", "comparator": "le"},
        )
        rules = Pack(
            [], sidecar(*entries), facts=TYPED_FACTS,
            predicates=[pred("p", "Bool", "(<= d1 (next_date_after d2 12 15))", anchor="December 15", provision="/b")],
        ).load()
        self.assertEqual(rules.trace()["problems"], [])

    def test_v1_rejects_a_sidecar(self) -> None:
        pack = Pack([], sidecar(ten_hours()), schema="axeyum.rules-ir/v1",
                    facts=[fact("n", "Int")], predicates=[pred("p", "Bool", "(> n 0)")])
        with self.assertRaises(ir.RulesError) as caught:
            pack.load()
        self.assertIn("needs schema", str(caught.exception))


# ---------------------------------------------------------------------------
# Unknown is a first-class result


GAP = [{"name": "g", "why": "test gap"}]


class Unknown(unittest.TestCase):
    def test_unknown_refuses_to_be_a_bool(self) -> None:
        with self.assertRaises(ir.RulesError):
            bool(ir.UNKNOWN)
        self.assertEqual(ir.render_value("Bool", ir.UNKNOWN), "unknown")

    def test_kleene_semantics(self) -> None:
        rules = typed_pack(gaps=GAP, predicates=[pred("p", "Bool", "(unknown g)", needs=["g"])]).load()
        table = {
            "(and false p)": False,
            "(and true p)": ir.UNKNOWN,
            "(or true p)": True,
            "(or false p)": ir.UNKNOWN,
            "(not p)": ir.UNKNOWN,
            "(=> false p)": True,
            "(ite p true true)": ir.UNKNOWN,
            "(= p true)": ir.UNKNOWN,
        }
        for text, expected in table.items():
            self.assertIs(rules.eval_expr(text, TYPED_VALUES), expected, text)

    def test_unknown_rule_must_declare_needs(self) -> None:
        pack = typed_pack(gaps=GAP, predicates=[pred("p", "Bool", "(or flag (unknown g))")])
        with self.assertRaisesRegex(ir.RulesError, r"predicate p can be unknown through \['g'\]"):
            pack.load()

    def test_dependent_rule_inherits_needs(self) -> None:
        pack = typed_pack(
            gaps=GAP,
            predicates=[pred("p", "Bool", "(unknown g)", needs=["g"]), pred("q", "Bool", "(and flag p)")],
        )
        with self.assertRaisesRegex(ir.RulesError, "predicate q can be unknown"):
            pack.load()

    def test_needs_cannot_be_declared_without_a_gap(self) -> None:
        pack = typed_pack(gaps=GAP, predicates=[pred("p", "Bool", "flag", needs=["g"])])
        with self.assertRaisesRegex(ir.RulesError, "predicate p declares needs"):
            pack.load()

    def test_partial_necessary_and_sufficient(self) -> None:
        rules = typed_pack(
            gaps=GAP,
            predicates=[
                pred("nec", "Bool", "flag", needs=["g"], partial={"mode": "necessary", "gap": "g"}),
                pred("suf", "Bool", "flag", needs=["g"], partial={"mode": "sufficient", "gap": "g"}),
            ],
        ).load()
        on = rules.evaluate(TYPED_VALUES)
        off = rules.evaluate({**TYPED_VALUES, "flag": False})
        self.assertIs(on["nec"], ir.UNKNOWN)
        self.assertIs(off["nec"], False)
        self.assertIs(on["suf"], True)
        self.assertIs(off["suf"], ir.UNKNOWN)

    def test_partial_goal_is_decided_on_two_rails(self) -> None:
        rules = typed_pack(gaps=GAP, predicates=[pred("p", "Bool", "(or flag (unknown g))", needs=["g"])]).load()
        files = rules.emit_obligation_v2(
            {"id": "q", "expected": "unknown", "question": "?", "provisions": ["/a"], "assert": "p"}
        )
        self.assertEqual([(f["smt2"], f["expected"]) for f in files],
                         [("smt2/q.definite.smt2", "unsat"), ("smt2/q.possible.smt2", "sat")])
        self.assertIn("(define-fun p__known () Bool", files[0]["text"])
        self.assertIn("(assert p__known)\n(assert p)\n(check-sat)", files[0]["text"])
        self.assertIn("(assert (or (not p__known) p))", files[1]["text"])

    def test_complete_goal_cannot_expect_unknown(self) -> None:
        rules = typed_pack(predicates=[pred("p", "Bool", "flag")]).load()
        with self.assertRaisesRegex(ir.RulesError, "complete goal"):
            rules.emit_obligation_v2({"id": "q", "expected": "unknown", "question": "?", "provisions": ["/a"], "assert": "p"})


# ---------------------------------------------------------------------------
# Structural gates


class FakeSolver:
    """Stands in for rules_check: returns one verdict and records what it was asked."""

    def __init__(self, verdict: str) -> None:
        self.verdict = verdict
        self.texts: list[str] = []

    def decide(self, text: str) -> str:
        self.texts.append(text)
        return self.verdict


def real_solver():
    """The built rules_check binary, or None (tests that need it are skipped, and say so)."""
    return ir.find_solver()


class ExceptionGate(unittest.TestCase):
    """Option (b) of ADR-2160: an exception reaches each outcome it qualifies and can change it."""

    EXCEPTION = {"name": "waiver", "helper": "flag", "provision": "/a", "anchor": "unless waived by the Committee",
                 "qualifies": ["p", "q"]}

    def pack(self, uses_in_q: bool, uses_in_r: bool) -> Pack:
        return typed_pack(
            exceptions=[self.EXCEPTION],
            predicates=[
                pred("p", "Bool", "(and (< d1 d2) (not flag))"),
                pred("q", "Bool", "(and (< m2 m1) (not flag))" if uses_in_q else "(< m2 m1)"),
                pred("r", "Bool", "(or flag (< m2 m1))" if uses_in_r else "(< m2 m1)"),
            ],
        )

    def test_exception_reaches_every_outcome_it_qualifies(self) -> None:
        problems = self.pack(uses_in_q=False, uses_in_r=False).problems()
        self.assertIn("predicate q is qualified by exception waiver but never reaches its helper flag", problems)

    def test_no_outcome_references_an_exception_it_is_not_listed_on(self) -> None:
        problems = self.pack(uses_in_q=True, uses_in_r=True).problems()
        self.assertTrue(any(p.startswith("predicate r references exception waiver") for p in problems), problems)

    def test_consistent_exception_passes(self) -> None:
        self.assertEqual(self.pack(uses_in_q=True, uses_in_r=False).problems(), [])

    def route_pack(self, outcome: str = "(and waived_route (< m2 m1))") -> Pack:
        """The pipeline's form: the outcome reaches the helper through another rule."""
        exception = {**self.EXCEPTION, "qualifies": ["outcome"]}
        return typed_pack(
            exceptions=[exception],
            predicates=[pred("waived_route", "Bool", "(and (< d1 d2) (not flag))"), pred("outcome", "Bool", outcome)],
        )

    def test_reaching_the_helper_through_another_rule_is_accepted(self) -> None:
        pack = self.route_pack()
        self.assertEqual(pack.problems(), [])
        gates = pack.load().semantic_gates(None)
        self.assertEqual(gates["problems"], [])
        effect = [r for r in gates["records"] if r["gate"] == "exception"]
        self.assertEqual(effect, [{"gate": "exception", "exception": "waiver", "predicate": "outcome",
                                   "by": "witness", "verdict": "sat"}])

    def test_rule_off_every_route_still_may_not_read_the_helper(self) -> None:
        exception = {**self.EXCEPTION, "qualifies": ["outcome"]}
        problems = typed_pack(
            exceptions=[exception],
            predicates=[pred("outcome", "Bool", "(and (< m2 m1) (not flag))"), pred("other", "Bool", "(or flag (< d1 d2))")],
        ).problems()
        self.assertTrue(any(p.startswith("predicate other references exception waiver") for p in problems), problems)

    def test_exception_without_effect_fails(self) -> None:
        """Attached but inert: the outcome reads the helper, yet toggling it changes nothing."""
        rules = self.route_pack("(and (< m2 m1) (or waived_route (not waived_route)))").load()
        self.assertEqual(rules.trace()["problems"], [])
        problems = rules.semantic_gates(FakeSolver("unsat"))["problems"]
        self.assertIn("exception waiver has no effect on outcome: toggling flag never changes its value", problems)
        undecided = rules.semantic_gates(None)["problems"]
        self.assertTrue(any(p.startswith("exception waiver on outcome: effect undecided") for p in undecided), undecided)

    def test_exception_without_effect_is_refuted_by_the_solver(self) -> None:
        solver = real_solver()
        if solver is None:
            self.skipTest("rules_check is not built (set AXEYUM_RULES_CHECK or CARGO_TARGET_DIR)")
        rules = self.route_pack("(and (< m2 m1) (or waived_route (not waived_route)))").load()
        self.assertIn("exception waiver has no effect on outcome: toggling flag never changes its value",
                      rules.semantic_gates(solver)["problems"])

    def test_predicate_helper_is_toggled_in_the_obligation(self) -> None:
        exception = {**self.EXCEPTION, "helper": "approved", "qualifies": ["outcome"]}
        rules = typed_pack(
            exceptions=[exception],
            predicates=[pred("approved", "Bool", "(and flag (< d1 d2))"), pred("outcome", "Bool", "(and (< m2 m1) (not approved))")],
        ).load()
        gates = rules.semantic_gates(None)
        self.assertEqual(gates["problems"], [])
        text = next(f["text"] for f in gates["files"] if f["smt2"] == "smt2/gate-exception-waiver-outcome.smt2")
        self.assertIn("(define-fun a_approved () Bool true)", text)
        self.assertIn("(define-fun b_approved () Bool false)", text)
        self.assertEqual(text.count("(declare-const m1 Int)"), 1, "inputs are shared between the copies")

    def test_helper_must_be_bool(self) -> None:
        exception = {**self.EXCEPTION, "helper": "m1", "qualifies": ["p"]}
        problems = typed_pack(exceptions=[exception], predicates=[pred("p", "Bool", "(< m2 m1)")]).problems()
        self.assertIn("exception waiver: helper m1 is Money, not Bool", problems)


class ChoiceGate(unittest.TestCase):
    CHOICE = {"name": "reading", "kind": "selector", "provision": "/a", "anchor": "the effective date",
              "readings": ["first", "second"]}

    def test_unused_choice_blocks(self) -> None:
        problems = typed_pack(choices=[self.CHOICE], predicates=[pred("p", "Bool", "flag")]).problems()
        self.assertTrue(any(p.startswith("choice reading is used by no predicate") for p in problems), problems)

    def test_unused_choice_with_reason_passes(self) -> None:
        choice = {**self.CHOICE, "out_of_scope": "the model fixes reading 1 because ..."}
        self.assertEqual(typed_pack(choices=[choice], predicates=[pred("p", "Bool", "flag")]).problems(), [])

    def test_used_choice_cannot_be_out_of_scope(self) -> None:
        choice = {**self.CHOICE, "out_of_scope": "x"}
        problems = typed_pack(choices=[choice], predicates=[pred("p", "Bool", "(= reading 1)")]).problems()
        self.assertIn("choice reading is used by a predicate but also declared out of scope", problems)

    def test_unused_parameter_blocks(self) -> None:
        constants = [{"name": "CAP", "sort": "Money", "value": "$5000"}]
        problems = typed_pack(constants=constants, predicates=[pred("p", "Bool", "flag")]).problems()
        self.assertTrue(any(p.startswith("parameter CAP is used by no predicate") for p in problems), problems)

    def test_unused_gap_blocks(self) -> None:
        problems = typed_pack(gaps=GAP, predicates=[pred("p", "Bool", "flag")]).problems()
        self.assertIn("gap g is declared but no rule needs it", problems)

    def test_choice_reading_index_is_checked(self) -> None:
        with self.assertRaisesRegex(ir.RulesError, "readings 1..2, not 3"):
            typed_pack(choices=[self.CHOICE], predicates=[pred("p", "Bool", "(= reading 3)")]).load()


class DeadlineGate(unittest.TestCase):
    LEAD = pred("lead", "Duration", "(days_between d1 d2)", unit="days")

    def test_deadline_flag_is_retired(self) -> None:
        with self.assertRaisesRegex(ir.RulesError, "`deadline` is retired.*deadline_met.*time_limited"):
            typed_pack(predicates=[pred("filed_on_time", "Bool", "flag", deadline=True)]).load()

    def test_deadline_met_must_read_time(self) -> None:
        problems = typed_pack(predicates=[pred("filed_on_time", "Bool", "flag", deadline_met=True)]).problems()
        self.assertIn("predicate filed_on_time is marked deadline_met but reads no Date or Duration input", problems)
        self.assertIn("predicate filed_on_time is marked deadline_met but compares no Date or Duration with a limit", problems)

    def test_deadline_met_must_compare_time(self) -> None:
        predicates = [self.LEAD, pred("filed_on_time", "Bool", "(and flag (distinct lead (days 0)))", deadline_met=True)]
        problems = typed_pack(predicates=predicates).problems()
        self.assertEqual(problems, ["predicate filed_on_time is marked deadline_met but compares no Date or Duration with a limit"])

    def test_deadline_met_must_be_bool(self) -> None:
        problems = typed_pack(predicates=[pred("due", "Date", "(add_days d1 (days 0))", deadline_met=True)]).problems()
        self.assertIn("predicate due is marked deadline_met but is Date, not Bool", problems)

    def test_deadline_met_reading_time_through_a_dependency_passes(self) -> None:
        predicates = [self.LEAD, pred("filed_on_time", "Bool", "(and flag (>= lead (days 0)))", deadline_met=True)]
        self.assertEqual(typed_pack(predicates=predicates).problems(), [])

    def test_time_limited_duty_needs_no_time_but_names_its_check(self) -> None:
        predicates = [
            self.LEAD,
            pred("filed_on_time", "Bool", "(and flag (>= lead (days 0)))", deadline_met=True),
            pred("notice_owed", "Bool", "flag", time_limited="filed_on_time"),
        ]
        self.assertEqual(typed_pack(predicates=predicates).problems(), [])

    def test_time_limited_companion_must_exist(self) -> None:
        problems = typed_pack(predicates=[pred("notice_owed", "Bool", "flag", time_limited="missing")]).problems()
        self.assertIn("predicate notice_owed is time_limited by 'missing', which is not another predicate", problems)

    def test_time_limited_companion_is_another_rule(self) -> None:
        predicates = [self.LEAD, pred("filed_on_time", "Bool", "(and flag (>= lead (days 0)))", deadline_met=True,
                                      time_limited="filed_on_time")]
        problems = typed_pack(predicates=predicates).problems()
        self.assertEqual(problems, ["predicate filed_on_time is time_limited by 'filed_on_time', which is not another predicate"])

    def test_time_limited_companion_must_check_time(self) -> None:
        predicates = [pred("other", "Bool", "(< m2 m1)"), pred("notice_owed", "Bool", "flag", time_limited="other")]
        problems = typed_pack(predicates=predicates).problems()
        self.assertIn("predicate notice_owed is time_limited by other, but other reads no Date or Duration input", problems)


# ---------------------------------------------------------------------------
# Goal emission: one assert per top-level conjunct


def bool_atoms(expr) -> set[str]:
    if isinstance(expr, list) and expr and expr[0] in ("and", "or", "not", "=>"):
        return set().union(*(bool_atoms(arg) for arg in expr[1:]))
    if isinstance(expr, bool):
        return set()
    return {ir.render_sexpr(expr)}


def bool_eval(expr, assignment: dict[str, bool]) -> bool:
    if isinstance(expr, bool):
        return expr
    if isinstance(expr, list) and expr and expr[0] in ("and", "or", "not", "=>"):
        values = [bool_eval(arg, assignment) for arg in expr[1:]]
        return {"and": all, "or": any}.get(expr[0], lambda v: (not v[0]) if expr[0] == "not" else (not v[0] or v[1]))(values)
    return assignment[ir.render_sexpr(expr)]


def propositionally_equal(a, b) -> bool:
    """Equal under every truth assignment of the non-connective subterms (sound for and-flattening)."""
    import itertools  # noqa: PLC0415

    atoms = sorted(bool_atoms(a) | bool_atoms(b))
    assert len(atoms) <= 16, atoms
    return all(
        bool_eval(a, dict(zip(atoms, values))) == bool_eval(b, dict(zip(atoms, values)))
        for values in itertools.product([False, True], repeat=len(atoms))
    )


class GoalEmission(unittest.TestCase):
    def test_conjuncts_flatten_nested_and_and_keep_the_formula(self) -> None:
        for text, expected in [
            ("(and a (and b (or c d)) (not e))", ["a", "b", "(or c d)", "(not e)"]),
            ("(and (and (= x 1) true) (and (and y)))", ["(= x 1)", "y"]),
            ("(or a b)", ["(or a b)"]),
        ]:
            expr = ir.parse_sexpr(text)
            parts = ir.conjuncts(expr)
            self.assertEqual([ir.render_sexpr(part) for part in parts], expected, text)
            self.assertTrue(propositionally_equal(["and", *parts], expr), text)

    def test_goal_and_pins_are_separate_asserts(self) -> None:
        rules = typed_pack(predicates=[pred("p", "Bool", "(and (< d1 d2) (< m2 m1))")]).load()
        obligation = {"id": "q", "expected": "sat", "question": "?", "provisions": ["/a"],
                      "given": {"flag": True, "m2": "$1"}, "assert": "(and p (and flag (< m2 m1)))"}
        text = rules.emit_obligation_v2(obligation)[0]["text"]
        lines = text.splitlines()
        self.assertEqual(lines[-4:], ["(assert p)", "(assert flag)", "(assert (< m2 m1))", "(check-sat)"])
        self.assertIn("(assert (= flag true))", lines)
        self.assertIn("(assert (= m2 100))", lines)
        self.assertIn("(assert (<= 0 m1))", lines)
        self.assertFalse([line for line in lines if line.startswith("(assert (and ")], text)

    def test_fixture_goal_asserts_are_the_goal(self) -> None:
        """For every fixture obligation: the trailing asserts conjoin to exactly the goal formula."""
        checked = 0
        for directory in fixture_dirs():
            rules = ir.Rules(directory / "rules.json")
            for obligation in rules.data["obligations"]:
                files = {f["smt2"]: f["text"] for f in rules.emit_obligation_v2(obligation)}
                copies = obligation.get("copies") or [""]
                lowerer = ir.Lowerer(rules, "goal", rules._copy_resolver(copies))
                goal = lowerer.lower(ir.parse_sexpr(obligation["assert"]))
                if goal.known is True:
                    pairs = [("", goal.val)]
                else:
                    pairs = [(".definite", ["and", goal.known, goal.val]), (".possible", ["or", ["not", goal.known], goal.val])]
                for suffix, assertion in pairs:
                    lines = files[f"smt2/{obligation['id']}{suffix}.smt2"].splitlines()
                    parts = ir.conjuncts(assertion) or [True]
                    tail = lines[-1 - len(parts):-1]
                    self.assertEqual(tail, [f"(assert {ir.render_sexpr(part)})" for part in parts], obligation["id"])
                    emitted = [ir.parse_sexpr(line[len("(assert "):-1]) for line in tail]
                    self.assertTrue(propositionally_equal(["and", *emitted], assertion), obligation["id"])
                    checked += 1
        self.assertGreaterEqual(checked, 20)

    def test_no_v2_fixture_file_wraps_an_assert_in_and(self) -> None:
        for directory in fixture_dirs():
            for path in sorted((directory / "smt2").glob("*.smt2")):
                wrapped = [line for line in path.read_text().splitlines() if line.startswith("(assert (and ")]
                self.assertEqual(wrapped, [], f"{directory.name}/{path.name}")
        cfaa = [line for path in (CFAA.parent / "smt2").glob("*.smt2") for line in path.read_text().splitlines()]
        self.assertTrue(any(line.startswith("(assert (and ") for line in cfaa), "v1 (CFAA) keeps its wrapped form")


# ---------------------------------------------------------------------------
# Semantic gates: vacuity, depends_on, input sensitivity (decided by a witness or the solver)


class VacuityGate(unittest.TestCase):
    VACUOUS = "(>= m1 (usd 0))"  # true on the whole domain ($0..$1,000,000): any amount passes

    def test_vacuous_rule_is_rejected_by_the_solver_verdict(self) -> None:
        rules = typed_pack(predicates=[pred("p", "Bool", self.VACUOUS)]).load()
        solver = FakeSolver("unsat")
        problems = rules.semantic_gates(solver)["problems"]
        self.assertEqual(problems, [
            "predicate p is vacuous: no input changes its value (solver: unsat); "
            "fix the rule or declare `constant` with the reason"])
        self.assertEqual(len(solver.texts), 1)
        self.assertIn("(assert (not (= a_p b_p)))", solver.texts[0])
        self.assertIn("(declare-const a_m1 Int)", solver.texts[0])
        self.assertIn("(declare-const b_m1 Int)", solver.texts[0])

    def test_vacuity_is_never_concluded_from_sampling(self) -> None:
        rules = typed_pack(predicates=[pred("p", "Bool", self.VACUOUS)]).load()
        problems = rules.semantic_gates(None)["problems"]
        self.assertEqual(len(problems), 1)
        self.assertIn("predicate p: vacuity gate undecided: no witness", problems[0])
        self.assertEqual(rules.semantic_gates(FakeSolver("sat"))["problems"], [], "the solver, not the sample, decides")

    def test_vacuous_rule_is_refuted_by_the_real_solver(self) -> None:
        solver = real_solver()
        if solver is None:
            self.skipTest("rules_check is not built (set AXEYUM_RULES_CHECK or CARGO_TARGET_DIR)")
        rules = typed_pack(predicates=[pred("p", "Bool", self.VACUOUS), pred("ok", "Bool", "(< m2 m1)")]).load()
        problems = rules.semantic_gates(solver)["problems"]
        self.assertEqual([x for x in problems if x.startswith("predicate p is vacuous")], problems)
        self.assertEqual(len(problems), 1)
        # The unpinned obligation for a rule that can change is sat for the solver too.
        item = rules.gate_obligation("probe", "sat", "?", "ok")
        self.assertEqual(solver.decide(item["text"]), "sat")

    def test_compilation_fails_on_a_vacuous_rule(self) -> None:
        rules = typed_pack(predicates=[pred("p", "Bool", self.VACUOUS)]).load()
        with self.assertRaisesRegex(ir.RulesError, "semantic gate failed:\n  predicate p is vacuous"):
            ir.compile_rules(rules, FakeSolver("unsat"))

    def test_witness_decides_without_the_solver_and_pins_the_file(self) -> None:
        rules = typed_pack(predicates=[pred("p", "Bool", "(and flag (< m2 m1))")]).load()
        solver = FakeSolver("unsat")
        gates = rules.semantic_gates(solver)
        self.assertEqual(gates["problems"], [])
        self.assertEqual(solver.texts, [], "a witness pair needs no solver call")
        vacuity = next(f for f in gates["files"] if f["smt2"] == "smt2/gate-vacuity-p.smt2")
        self.assertTrue(vacuity["text"].startswith("; gate-vacuity-p for test_pack (sat)."))
        self.assertIn("(assert (= a_flag ", vacuity["text"])
        self.assertIn("Inputs pinned to the witness", vacuity["text"])
        self.assertEqual({r["by"] for r in gates["records"]}, {"witness"})

    def test_unknown_counts_as_a_value(self) -> None:
        rules = typed_pack(gaps=GAP, predicates=[pred("p", "Bool", "(or flag (unknown g))", needs=["g"])]).load()
        gates = rules.semantic_gates(FakeSolver("unsat"))
        self.assertEqual(gates["problems"], [], "true versus unknown is a change")
        text = next(f["text"] for f in gates["files"] if f["smt2"] == "smt2/gate-vacuity-p.smt2")
        self.assertIn("(assert (or (not (= a_p__known b_p__known)) (and a_p__known b_p__known (not (= a_p b_p)))))", text)

    def test_declared_constant_passes_and_its_obligation_is_unsat(self) -> None:
        rules = typed_pack(predicates=[pred("p", "Bool", "true", constant="the text makes it always apply")]).load()
        gates = rules.semantic_gates(FakeSolver("unsat"))
        self.assertEqual(gates["problems"], [])
        item = next(f for f in gates["files"] if f["smt2"] == "smt2/gate-constant-p.smt2")
        self.assertEqual(item["expected"], "unsat")

    def test_declared_constant_that_varies_fails(self) -> None:
        rules = typed_pack(predicates=[pred("p", "Bool", "flag", constant="claimed")]).load()
        self.assertEqual(rules.semantic_gates(None)["problems"],
                         ["predicate p is declared constant but takes different values on two inputs"])

    def test_constant_needs_a_reason(self) -> None:
        rules = typed_pack(predicates=[pred("p", "Bool", "true", constant=" ")]).load()
        self.assertEqual(rules.semantic_gates(None)["problems"],
                         ["predicate p: `constant` is the reason the value never changes (a string)"])


class InputSensitivity(unittest.TestCase):
    # m1 is read but cannot matter: (or (< m1 m2) (>= m1 m2)) is true for every m1.
    BLIND = "(and flag (or (< m1 m2) (>= m1 m2)))"

    def test_fact_that_cannot_matter_is_a_warning(self) -> None:
        rules = typed_pack(predicates=[pred("p", "Bool", self.BLIND)]).load()
        gates = rules.semantic_gates(FakeSolver("unsat"))
        self.assertEqual(gates["problems"], [])
        self.assertIn("predicate p reads m1, but no change to m1 alone changes its value", gates["warnings"])
        self.assertIn("predicate p reads m2, but no change to m2 alone changes its value", gates["warnings"])
        record = next(r for r in gates["records"] if r.get("input") == "flag")
        self.assertEqual(record["by"], "witness")

    def test_fact_with_a_role_that_cannot_matter_is_an_error(self) -> None:
        facts = [f if f["name"] != "m1" else {**f, "role": "circumstance"} for f in TYPED_FACTS]
        rules = typed_pack(facts=facts, predicates=[pred("p", "Bool", self.BLIND)]).load()
        gates = rules.semantic_gates(FakeSolver("unsat"))
        self.assertEqual(gates["problems"],
                         ["predicate p reads m1, but no change to m1 alone changes its value (role 'circumstance')"])
        text = next(f["text"] for f in gates["files"] if f["smt2"] == "smt2/gate-input-p-m1.smt2")
        self.assertEqual(text.count("(declare-const m2 Int)"), 1, "every other input is shared")
        self.assertIn("(declare-const a_m1 Int)", text)
        self.assertIn("(declare-const b_m1 Int)", text)

    def test_choice_that_cannot_matter_is_an_error(self) -> None:
        choice = {**ChoiceGate.CHOICE}
        rules = typed_pack(choices=[choice], predicates=[pred("p", "Bool", "(and flag (or (= reading 1) (= reading 2)))")]).load()
        problems = rules.semantic_gates(FakeSolver("unsat"))["problems"]
        self.assertEqual(problems, ["predicate p reads reading, but no change to reading alone changes its value "
                                    "(a choice that cannot matter is unused)"])

    def test_inputs_read_through_a_helper_rule_are_checked(self) -> None:
        predicates = [pred("helper", "Bool", "(< m1 m2)"), pred("p", "Bool", "(and flag (ite helper true true))")]
        gates = typed_pack(predicates=predicates).load().semantic_gates(FakeSolver("unsat"))
        self.assertIn("predicate p reads m1, but no change to m1 alone changes its value", gates["warnings"])

    def test_depends_on_an_input_never_read_is_fact_blind(self) -> None:
        rules = typed_pack(predicates=[pred("p", "Bool", "(< d1 d2)", depends_on=["m1"])]).load()
        self.assertEqual(rules.semantic_gates(None)["problems"],
                         ["predicate p is blind to m1: it depends_on m1 but never reads it"])

    def test_depends_on_an_input_that_cannot_matter_is_an_error(self) -> None:
        rules = typed_pack(predicates=[pred("p", "Bool", self.BLIND, depends_on=["m1"])]).load()
        problems = rules.semantic_gates(FakeSolver("unsat"))["problems"]
        self.assertEqual(problems, ["predicate p reads m1, but no change to m1 alone changes its value (it depends_on it)"])

    def test_depends_on_names_an_input(self) -> None:
        rules = typed_pack(predicates=[pred("q", "Bool", "flag"), pred("p", "Bool", "(and q (< d1 d2))", depends_on=["q"])]).load()
        self.assertIn("predicate p: depends_on names 'q', which is not a fact or choice", rules.semantic_gates(None)["problems"])

    def test_depends_on_that_matters_passes_by_witness(self) -> None:
        rules = typed_pack(predicates=[pred("p", "Bool", "(and flag (< m2 m1))", depends_on=["m1", "m2"])]).load()
        gates = rules.semantic_gates(None)
        self.assertEqual(gates["problems"], [])
        self.assertEqual(gates["warnings"], [])


class SolverWrapper(unittest.TestCase):
    """rules_check output is trusted only with re-checked evidence."""

    def fake_binary(self, line: str) -> "ir.Solver":
        base = Path(tempfile.mkdtemp(prefix="rules-ir-solver-"))
        atexit.register(shutil.rmtree, base, True)
        binary = base / "rules_check"
        binary.write_text(f"#!/bin/sh\necho '{line}'\n")
        binary.chmod(0o755)
        return ir.Solver(binary, timeout=30)

    def test_verdict_requires_rechecked_evidence(self) -> None:
        text = "; x for y (sat).\n(check-sat)\n"
        self.assertEqual(self.fake_binary("gate.smt2: unsat  evidence=x  certified=true  rechecked=true").decide(text), "unsat")
        self.assertEqual(self.fake_binary("gate.smt2: sat  evidence=x  certified=true  rechecked=true").decide(text), "sat")
        self.assertTrue(self.fake_binary("gate.smt2: unsat  evidence=x  certified=true  rechecked=false").decide(text).startswith("undecided"))
        self.assertTrue(self.fake_binary("gate.smt2: unknown  evidence=x  certified=false  rechecked=true").decide(text).startswith("undecided"))
        self.assertTrue(self.fake_binary("garbage").decide(text).startswith("undecided"))


# ---------------------------------------------------------------------------
# Regression fixtures and backward compatibility


def fixture_dirs() -> list[Path]:
    return sorted(path.parent for path in REGRESSIONS.glob("*/rules.json"))


def compiled_outputs(path: Path) -> dict[str, str]:
    rules = ir.Rules(path)
    outputs, _ = ir.compile_rules(rules)
    return outputs


class Fixtures(unittest.TestCase):
    def test_every_rules_file_matches_the_schema(self) -> None:
        try:
            import jsonschema  # noqa: PLC0415
        except ImportError:
            self.skipTest("jsonschema is not installed; the schema check did not run")
        schema = json.loads((ROOT / "artifacts" / "ontology" / "rules-ir.schema.json").read_text())
        paths = [CFAA] + [directory / "rules.json" for directory in fixture_dirs()] + sorted(REJECTED.glob("*/rules.rejected.json"))
        self.assertGreaterEqual(len(paths), 10)
        for path in paths:
            jsonschema.validate(json.loads(path.read_text()), schema)
        bad = json.loads(CFAA.read_text())
        bad["predicates"][0]["qualifeis"] = []  # a misspelled key must not pass silently
        with self.assertRaises(jsonschema.ValidationError):
            jsonschema.validate(bad, schema)

    def test_fixture_sidecars_match_the_schema_and_carry_literals(self) -> None:
        """Every fixture lists its hand-read quantities in quantities.json, and the gate depends on them."""
        try:
            import jsonschema  # noqa: PLC0415
        except ImportError:
            jsonschema = None
        schema = json.loads((ROOT / "artifacts" / "ontology" / "rules-quantities.schema.json").read_text())
        for directory in fixture_dirs():
            rules_data = json.loads((directory / "rules.json").read_text())
            self.assertEqual(rules_data.get("quantities"), "quantities.json", directory.name)
            data = json.loads((directory / "quantities.json").read_text())
            if jsonschema is not None:
                jsonschema.validate(data, schema)
            self.assertEqual(data["source"]["kind"], "manual", directory.name)
            compiled = json.loads((directory / "compiled.json").read_text())
            self.assertGreaterEqual(compiled["counts"]["sidecar_only_literals"], 1, directory.name)
            # Without the sidecar the same pack fails the literal gate.
            del rules_data["quantities"]
            bare = Path(tempfile.mkdtemp(prefix="rules-ir-bare-"))
            atexit.register(shutil.rmtree, bare, True)
            (bare / "rules.json").write_text(json.dumps(rules_data))
            problems = ir.Rules(bare / "rules.json").trace()["problems"]
            self.assertTrue(any("is not a quantity stated" in p for p in problems), directory.name)

    def test_fixtures_are_fresh(self) -> None:
        """Fresh, and compiled with no solver: every fixture gate is settled by a witness."""
        dirs = fixture_dirs()
        self.assertGreaterEqual(len(dirs), 6)
        for directory in dirs:
            outputs, _ = ir.compile_rules(ir.Rules(directory / "rules.json"), None)
            gate_files = [rel for rel in outputs if rel.startswith("smt2/gate-")]
            self.assertGreaterEqual(len(gate_files), 3, directory.name)
            orphans = sorted(
                str(path.relative_to(directory)) for path in (directory / "smt2").glob("*.smt2")
                if str(path.relative_to(directory)) not in outputs
            )
            self.assertEqual(orphans, [], f"{directory.name}: files the compiler no longer writes (the cargo test decides them)")
            for rel, text in outputs.items():
                on_disk = directory / rel
                self.assertTrue(on_disk.exists(), f"{directory.name}/{rel} missing; run rules_ir.py")
                self.assertEqual(on_disk.read_text(encoding="utf-8"), text, f"{directory.name}/{rel} is stale")

    def test_compilation_is_deterministic(self) -> None:
        path = REGRESSIONS / "usc-t2-s357-report-deadline" / "rules.json"
        self.assertEqual(compiled_outputs(path), compiled_outputs(path))

    def test_audited_patterns_now_get_the_statutory_answer(self) -> None:
        """Each audited fact pattern: the new rule differs from the audited value; the old rule is rejected or still wrong."""
        sections = set()
        for directory in fixture_dirs():
            rules = ir.Rules(directory / "rules.json")
            for case in rules.data.get("cases", []):
                audit = case.get("audit")
                if not audit:
                    continue
                sections.add(audit["section"])
                env = rules.evaluate(case["facts"])
                outcome = case["expect"]
                name = next(n for n in outcome if n == audit["outcome"] or n in rules.types)
                name = audit["outcome"] if audit["outcome"] in outcome else name
                new = env[name]
                self.assertIsNot(new, ir.UNKNOWN, case["id"])
                self.assertNotEqual(new, audit["rule_value"], f"{case['id']}: the new rule repeats the audited answer")
                try:
                    old = rules.eval_expr(audit["old_expr"], case["facts"], "old")
                except ir.RulesError:
                    continue  # the old encoding no longer type-checks
                self.assertEqual(old, audit["rule_value"], f"{case['id']}: old rule does not reproduce the audit")
        self.assertGreaterEqual(len(sections), 6, sections)

    def test_old_date_and_unit_encodings_no_longer_compile(self) -> None:
        rejected = {
            "usc-t2-s1151-notice": "(and notice_sent (>= designation_effective_date (+ notice_date 90)))",
            "usc-t2-s288j-debate-cap": "(and motion_to_proceed_agreed (> debate_plan_total 10))",
            "usc-t2-s4725-travel-limits": "(and (> continuous_period 0) (not ethics_committee_approval))",
        }
        for slug, old in rejected.items():
            rules = ir.Rules(REGRESSIONS / slug / "rules.json")
            with self.assertRaises(ir.RulesError, msg=slug):
                ir.Lowerer(rules, "old", rules._resolve).lower(ir.parse_sexpr(old))

    def test_differential_samples_cover_unknown_and_every_fixture(self) -> None:
        saw_unknown = False
        for directory in fixture_dirs():
            compiled = json.loads((directory / "compiled.json").read_text())
            differential = compiled.get("differential")
            self.assertIsNotNone(differential, directory.name)
            self.assertGreaterEqual(differential["samples"], 12, directory.name)
            rules = ir.Rules(directory / "rules.json")
            for row in differential["rows"]:
                env = rules.evaluate(row)
                saw_unknown |= any(env[name] is ir.UNKNOWN for name in rules.order)
        self.assertTrue(saw_unknown, "no differential sample exercises the unknown rail")

    # The audited encodings that type-checked and passed every gate of v2 before the
    # semantic gates (REPORT-v2's 23 high-severity misses): each is now rejected.
    REJECTIONS = {
        "usc-t2-s6314-fact-blind": [
            "predicate calendar_limit_equals_candidate is blind to candidate_limit: it depends_on candidate_limit but never reads it",
            "predicate calendar_limit_equals_candidate is blind to prior_state_authorizations: it depends_on "
            "prior_state_authorizations but never reads it",
        ],
        "usc-t2-s4579-any-amount-is-maximum": [
            "predicate is_maximum_amount is vacuous: no input changes its value (solver: unsat); "
            "fix the rule or declare `constant` with the reason",
        ],
        "usc-t2-s904-ignored-branch": [
            "predicate preview_paygo_percentage_requirement_satisfied reads medicare_percentage_comparison, but no change "
            "to medicare_percentage_comparison alone changes its value (role 'circumstance')",
        ],
    }

    def test_audited_vacuous_and_fact_blind_rules_are_rejected(self) -> None:
        solver = real_solver()
        paths = sorted(REJECTED.glob("*/rules.rejected.json"))
        self.assertEqual(sorted(path.parent.name for path in paths), sorted(self.REJECTIONS))
        for path in paths:
            expected = self.REJECTIONS[path.parent.name]
            rules = ir.Rules(path)
            self.assertEqual(rules.trace()["problems"], [], f"{path.parent.name} passes every structural gate")
            for verdicts in [FakeSolver("unsat")] + ([solver] if solver is not None else []):
                self.assertEqual(rules.semantic_gates(verdicts)["problems"], expected, path.parent.name)
            with self.assertRaisesRegex(ir.RulesError, "semantic gate failed", msg=path.parent.name):
                ir.compile_rules(rules, None)  # without a solver: undecided, still rejected
        if solver is None:
            self.skipTest("checked with a stand-in verdict only: rules_check is not built")

    def test_cfaa_v1_pack_compiles_byte_identically(self) -> None:
        directory = CFAA.parent
        outputs = compiled_outputs(CFAA)
        self.assertGreaterEqual(len(outputs), 9)
        for rel, text in outputs.items():
            self.assertEqual((directory / rel).read_text(encoding="utf-8"), text, rel)


if __name__ == "__main__":
    unittest.main(verbosity=1)
