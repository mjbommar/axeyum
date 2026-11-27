#!/usr/bin/env python3
"""Compile a provision-keyed rule model against a lifted U.S. Code section.

A rules file (`rules.json`) states facts, constants, and predicates. Every
predicate names the provision it encodes (a USLM-style identifier from the
lifted section JSON produced by `scripts/uscode_lift.py`) and quotes an anchor
phrase from that provision. One encoding then serves three consumers:

1. **Traceability.** `trace()` checks that each anchor occurs verbatim in its
   provision, that each numeric literal in a predicate matches a quantity the
   lifter extracted from that provision, or that a quote-checked quantity
   sidecar (`quantities.json`, v2) states there (value and comparator), that every
   dependency between predicates on different provisions is justified by the
   statute's own structure, cross-references, or defined-term uses, and that
   every internal cross-reference leaving a modeled provision is either
   consumed by the model or listed as out of scope with a reason.
2. **Evaluation.** `evaluate()` computes every predicate for a concrete fact
   pattern, so the same model answers "which clauses apply and what is the
   statutory maximum" without a solver.
3. **Obligations.** `emit_obligation()` writes an SMT-LIB 2 script per check
   (facts as constants, predicates as `define-fun`), which Axeyum decides and
   certifies in `crates/axeyum-solver/tests/rules_as_code_examples.rs`.

Expressions are SMT-LIB s-expressions over Bool and Int with `and`, `or`,
`not`, `=>`, `ite`, `=`, `distinct`, `<`, `<=`, `>`, `>=`, `+`, `-`, `*`, and an
n-ary `max` that emission expands to nested `ite`.

Schema `axeyum.rules-ir/v2` adds typed sorts (Date, Duration with a unit, Money
in cents, Year), date/money operators that lower exactly to QF_LIA, unit
checking, three-valued results (`unknown` gaps and partial rules), the
exception, choice, and time-limit gates, and semantic gates that ask whether a
value can change (vacuity, `depends_on`, input sensitivity, exception effect),
settled by an evaluate() witness or by Axeyum's `rules_check` (found through
AXEYUM_RULES_CHECK or CARGO_TARGET_DIR; without it an undecided gate fails). v2
emits each top-level conjunct as its own assert. The v2 surface is specified in
`docs/rules-as-code/typed-ir.md`; the decisions are ADR-2160. A v1 file compiles
exactly as before.

Usage:

    python3 scripts/rules_ir.py RULES.json [--check]

writes `smt2/<obligation>.smt2` and `compiled.json` next to RULES.json;
`--check` fails if any of them is stale.
"""

from __future__ import annotations

import argparse
import calendar
import datetime
import json
import math
import random
import re
import sys
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable

ROOT = Path(__file__).resolve().parents[1]
SExpr = Any  # str | int | bool | list[SExpr]


class RulesError(Exception):
    pass


# ---------------------------------------------------------------------------
# S-expressions


def parse_sexpr(text: str) -> SExpr:
    tokens = re.findall(r"\(|\)|[^\s()]+", text)
    position = 0

    def read() -> SExpr:
        nonlocal position
        if position >= len(tokens):
            raise RulesError(f"unexpected end of expression: {text}")
        token = tokens[position]
        position += 1
        if token == "(":
            items = []
            while position < len(tokens) and tokens[position] != ")":
                items.append(read())
            if position >= len(tokens):
                raise RulesError(f"unbalanced expression: {text}")
            position += 1
            return items
        if token == ")":
            raise RulesError(f"unexpected ')' in {text}")
        if re.fullmatch(r"-?\d+", token):
            return int(token)
        if re.fullmatch(r"-?\d+\.\d+", token):
            return Fraction(token)
        if token == "true":
            return True
        if token == "false":
            return False
        return token

    expr = read()
    if position != len(tokens):
        raise RulesError(f"trailing tokens in expression: {text}")
    return expr


def symbols(expr: SExpr) -> set[str]:
    if isinstance(expr, list):
        out: set[str] = set()
        for item in expr[1:]:
            out |= symbols(item)
        return out
    if isinstance(expr, str):
        return {expr}
    return set()


def int_literals(expr: SExpr) -> list[int]:
    if isinstance(expr, list):
        out: list[int] = []
        for item in expr[1:]:
            out.extend(int_literals(item))
        return out
    if isinstance(expr, int) and not isinstance(expr, bool):
        return [expr]
    return []


COMPARATORS = {"<", "<=", ">", ">="}
FLIP = {"<": ">", "<=": ">=", ">": "<", ">=": "<="}


def literal_comparisons(expr: SExpr) -> list[tuple[str, int]]:
    """(comparator as `var OP literal`, literal) for each var-vs-literal atom."""
    out: list[tuple[str, int]] = []
    if not isinstance(expr, list):
        return out
    head = expr[0]
    if head in COMPARATORS and len(expr) == 3:
        lhs, rhs = expr[1], expr[2]
        if isinstance(rhs, int) and not isinstance(rhs, bool) and not isinstance(lhs, int):
            out.append((head, rhs))
        elif isinstance(lhs, int) and not isinstance(lhs, bool) and not isinstance(rhs, int):
            out.append((FLIP[head], lhs))
    for item in expr[1:]:
        out.extend(literal_comparisons(item))
    return out


def render_sexpr(expr: SExpr) -> str:
    if isinstance(expr, list):
        if expr and expr[0] == "max":
            return render_sexpr(expand_max(expr[1:]))
        return "(" + " ".join(render_sexpr(item) for item in expr) + ")"
    if isinstance(expr, bool):
        return "true" if expr else "false"
    if isinstance(expr, int):
        return str(expr) if expr >= 0 else f"(- {-expr})"
    return expr


def expand_max(args: list[SExpr]) -> SExpr:
    if not args:
        raise RulesError("max needs at least one argument")
    acc = args[0]
    for item in args[1:]:
        acc = ["ite", [">=", acc, item], acc, item]
    return acc


def rename(expr: SExpr, mapping: dict[str, str]) -> SExpr:
    if isinstance(expr, list):
        return [expr[0]] + [rename(item, mapping) for item in expr[1:]]
    if isinstance(expr, str):
        return mapping.get(expr, expr)
    return expr


def eval_sexpr(expr: SExpr, env: dict[str, Any]) -> Any:
    if isinstance(expr, bool) or isinstance(expr, int):
        return expr
    if isinstance(expr, str):
        if expr not in env:
            raise RulesError(f"unbound symbol {expr}")
        return env[expr]
    head, args = expr[0], expr[1:]
    if head == "ite":
        return eval_sexpr(args[1] if eval_sexpr(args[0], env) else args[2], env)
    values = [eval_sexpr(item, env) for item in args]
    if head == "and":
        return all(values)
    if head == "or":
        return any(values)
    if head == "not":
        return not values[0]
    if head == "=>":
        return (not values[0]) or values[1]
    if head == "=":
        return all(value == values[0] for value in values[1:])
    if head == "distinct":
        return len(set(values)) == len(values)
    if head == "<":
        return values[0] < values[1]
    if head == "<=":
        return values[0] <= values[1]
    if head == ">":
        return values[0] > values[1]
    if head == ">=":
        return values[0] >= values[1]
    if head == "+":
        return sum(values)
    if head == "-":
        return -values[0] if len(values) == 1 else values[0] - sum(values[1:])
    if head == "*":
        product = 1
        for value in values:
            product *= value
        return product
    if head == "max":
        return max(values)
    raise RulesError(f"unsupported operator {head}")


def to_python(expr: SExpr) -> str:
    """Translate an expression to a Python expression over `env`."""
    if isinstance(expr, bool):
        return "True" if expr else "False"
    if isinstance(expr, int):
        return repr(expr)
    if isinstance(expr, str):
        return f"env[{expr!r}]"
    head, args = expr[0], [to_python(item) for item in expr[1:]]
    binary = {"<": "<", "<=": "<=", ">": ">", ">=": ">="}
    if head == "ite":
        return f"({args[1]} if {args[0]} else {args[2]})"
    if head == "and":
        return "(" + " and ".join(args) + ")"
    if head == "or":
        return "(" + " or ".join(args) + ")"
    if head == "not":
        return f"(not {args[0]})"
    if head == "=>":
        return f"((not {args[0]}) or {args[1]})"
    if head == "=":
        return "(" + " and ".join(f"{args[0]} == {other}" for other in args[1:]) + ")"
    if head == "distinct":
        return f"(len({{{', '.join(args)}}}) == {len(args)})"
    if head in binary:
        return f"({args[0]} {binary[head]} {args[1]})"
    if head == "+":
        return "(" + " + ".join(args) + ")"
    if head == "-":
        return f"(-{args[0]})" if len(args) == 1 else "(" + " - ".join(args) + ")"
    if head == "*":
        return "(" + " * ".join(args) + ")"
    if head == "max":
        return "max(" + ", ".join(args) + ")"
    raise RulesError(f"unsupported operator {head}")


# ---------------------------------------------------------------------------
# Typed layer (schema axeyum.rules-ir/v2; ADR-2160)
#
# Sorts: Bool, Int (a dimensionless count), Year (a calendar or fiscal year
# number), Date (day precision), Duration with a unit, Money (integer cents),
# and Exact:<base> (an unrounded rational produced by `scale`/`percent_of`,
# usable only in comparisons, `+`/`-`, and the rounding operators). Every
# non-Bool sort lowers to an SMT Int: a Date is its day number counted from
# 1970-01-01 (proleptic Gregorian), Money is cents, a Duration is a count of its
# unit, an Exact value is a numerator over a literal positive denominator.
#
# Values are three-valued. A predicate that can be unknown (it reaches an
# `(unknown gap ...)` leaf, is `partial`, or depends on one that is) must
# declare the gaps it `needs`; `evaluate` returns the `UNKNOWN` sentinel for it
# (Kleene strong semantics) and the emitted obligation carries a second Bool
# rail `P__known`, so the solver can only certify an answer that holds for every
# completion of the partial model.

SCHEMA_V1 = "axeyum.rules-ir/v1"
SCHEMA_V2 = "axeyum.rules-ir/v2"

FIXED_UNITS = {"seconds": 1, "minutes": 60, "hours": 3600, "days": 86400, "weeks": 604800}
CALENDAR_UNITS = ("months", "years")
UNITS = tuple(FIXED_UNITS) + CALENDAR_UNITS
UNIT_ALIASES = {**{unit: unit for unit in UNITS}, **{unit[:-1]: unit for unit in UNITS}}
ROUNDING_MODES = ("floor", "ceil", "half_up")
EPOCH_ORDINAL = datetime.date(1970, 1, 1).toordinal()
DEFAULT_FISCAL_YEAR_START_MONTH = 10
# Piecewise lowering (month arithmetic, fiscal years) enumerates the argument's
# range; a range wider than this is rejected rather than approximated.
MAX_PIECEWISE_SPAN = 400 * 366
SORT_NAMES = ("Bool", "Int", "Year", "Date", "Money", "Duration")
V2_RULE_KEYS = ("needs", "partial", "deadline", "deadline_met", "time_limited", "constant", "depends_on", "role")


class _Unknown:
    """The third truth value. It refuses to act as a Python bool."""

    _instance: "_Unknown | None" = None

    def __new__(cls) -> "_Unknown":
        if cls._instance is None:
            cls._instance = super().__new__(cls)
        return cls._instance

    def __repr__(self) -> str:
        return "UNKNOWN"

    def __bool__(self) -> bool:
        raise RulesError("UNKNOWN used as a truth value; test `value is UNKNOWN` first")


UNKNOWN = _Unknown()


def type_of_entry(entry: dict[str, Any], where: str) -> str:
    sort = entry.get("sort")
    if sort == "Duration":
        unit = UNIT_ALIASES.get(entry.get("unit", ""))
        if unit is None:
            raise RulesError(f"{where}: a Duration needs a unit, one of {list(UNITS)}")
        return f"Duration:{unit}"
    if sort not in SORT_NAMES:
        raise RulesError(f"{where}: unknown sort {sort!r}; use one of {list(SORT_NAMES)}")
    if "unit" in entry:
        raise RulesError(f"{where}: only a Duration carries a unit")
    return sort


def is_time(type_: str) -> bool:
    return type_ == "Date" or type_.startswith("Duration:")


def duration_unit(type_: str) -> str | None:
    return type_.split(":", 1)[1] if type_.startswith("Duration:") else None


def is_exact(type_: str) -> bool:
    return type_.startswith("Exact:")


def exact_base(type_: str) -> str:
    return type_[len("Exact:"):] if is_exact(type_) else type_


def additive(type_: str) -> bool:
    return type_ in ("Int", "Money") or type_.startswith("Duration:")


def day_to_date(day: int) -> datetime.date:
    try:
        return datetime.date.fromordinal(day + EPOCH_ORDINAL)
    except (ValueError, OverflowError) as error:
        raise RulesError(f"day number {day} is outside the supported calendar") from error


def date_to_day(value: datetime.date) -> int:
    return value.toordinal() - EPOCH_ORDINAL


def month_length(year: int, month: int) -> int:
    return calendar.monthrange(year, month)[1]


def calendar_date(year: int, month: int, day: int) -> int:
    """`year-month-day`, the day clamped to the month's last day (Feb 29 -> Feb 28)."""
    if not 1 <= year <= 9999:
        raise RulesError(f"year {year} is outside the supported calendar")
    return date_to_day(datetime.date(year, month, min(day, month_length(year, month))))


def cal_add_months(day: int, months: int) -> int:
    """Calendar months with end-of-month clamping: Jan 31 + 1 month = Feb 28/29."""
    start = day_to_date(day)
    index = start.year * 12 + (start.month - 1) + months
    year, month = divmod(index, 12)
    return calendar_date(year, month + 1, start.day)


def cal_year_of(day: int) -> int:
    return day_to_date(day).year


def cal_fiscal_year_of(day: int, start_month: int) -> int:
    """Fiscal years are named for the calendar year in which they end (FY2025 = Oct 2024-Sep 2025)."""
    value = day_to_date(day)
    return value.year + (1 if start_month > 1 and value.month >= start_month else 0)


def cal_fiscal_year_start(year: int, start_month: int) -> int:
    return calendar_date(year - 1, start_month, 1) if start_month > 1 else calendar_date(year, 1, 1)


def cal_fiscal_year_end(year: int, start_month: int) -> int:
    return cal_fiscal_year_start(year + 1, start_month) - 1


def cal_next_date_after(day: int, month: int, dom: int) -> int:
    """The first date strictly after `day` that is `month`/`dom` ("next following")."""
    year = day_to_date(day).year
    candidate = calendar_date(year, month, dom)
    return candidate if candidate > day else calendar_date(year + 1, month, dom)


def round_fraction(value: Fraction, mode: str) -> int:
    if mode == "floor":
        return value.numerator // value.denominator
    if mode == "ceil":
        return -((-value.numerator) // value.denominator)
    if mode == "half_up":  # floor(v + 1/2): ties go toward +infinity
        shifted = value + Fraction(1, 2)
        return shifted.numerator // shifted.denominator
    raise RulesError(f"unknown rounding mode {mode!r}; use one of {list(ROUNDING_MODES)}")


MONEY_RE = re.compile(r"^(-?)\$(\d[\d,]*)(?:\.(\d{2}))?$")
DURATION_RE = re.compile(r"^(-?\d+) ([a-z]+)$")
DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")


def parse_date(text: Any, where: str) -> int:
    if isinstance(text, int) and not isinstance(text, bool):
        raise RulesError(
            f"{where}: a Date is written 'YYYY-MM-DD', not the integer {text} "
            "(integer arithmetic on YYYYMMDD is not date arithmetic)"
        )
    if not isinstance(text, str) or not DATE_RE.match(text):
        raise RulesError(f"{where}: a Date is written 'YYYY-MM-DD', got {text!r}")
    try:
        return date_to_day(datetime.date.fromisoformat(text))
    except ValueError as error:
        raise RulesError(f"{where}: invalid date {text!r}") from error


def parse_money(text: Any, where: str) -> int:
    match = MONEY_RE.match(text) if isinstance(text, str) else None
    if match is None:
        raise RulesError(f"{where}: Money is written '$1234.56' or '$5000', got {text!r}")
    cents = int(match.group(2).replace(",", "")) * 100 + int(match.group(3) or 0)
    return -cents if match.group(1) else cents


def parse_value(type_: str, raw: Any, where: str) -> Any:
    if type_ == "Bool":
        if not isinstance(raw, bool):
            raise RulesError(f"{where}: expected true/false, got {raw!r}")
        return raw
    if type_ in ("Int", "Year"):
        if not isinstance(raw, int) or isinstance(raw, bool):
            raise RulesError(f"{where}: expected an integer, got {raw!r}")
        return raw
    if type_ == "Date":
        return parse_date(raw, where)
    if type_ == "Money":
        return parse_money(raw, where)
    unit = duration_unit(type_)
    if unit is not None:
        match = DURATION_RE.match(raw) if isinstance(raw, str) else None
        if match is None:
            raise RulesError(f"{where}: a Duration is written '<n> {unit}', got {raw!r}")
        if UNIT_ALIASES.get(match.group(2)) != unit:
            raise RulesError(f"{where}: value {raw!r} is not in {unit}, the unit this fact is declared in")
        return int(match.group(1))
    raise RulesError(f"{where}: cannot parse a value of sort {type_}")


def render_value(type_: str, value: Any) -> Any:
    if value is UNKNOWN:
        return "unknown"
    if type_ in ("Bool", "Int", "Year"):
        return value
    if type_ == "Date":
        return day_to_date(value).isoformat()
    if type_ == "Money":
        sign = "-" if value < 0 else ""
        return f"{sign}${abs(value) // 100}.{abs(value) % 100:02d}"
    unit = duration_unit(type_)
    if unit is not None:
        return f"{value} {unit}"
    return str(value)


# Intervals over the lowered integer (None = unbounded side; EMPTY = no known value).
EMPTY = "empty"
ALL: tuple[Any, Any] = (None, None)


def iv_point(value: int) -> tuple[int, int]:
    return (value, value)


def iv_add(a: Any, b: Any) -> Any:
    if a == EMPTY or b == EMPTY:
        return EMPTY
    lo = None if a[0] is None or b[0] is None else a[0] + b[0]
    hi = None if a[1] is None or b[1] is None else a[1] + b[1]
    return (lo, hi)


def iv_scale(a: Any, factor: Fraction | int, mode: str = "exact") -> Any:
    if a == EMPTY:
        return EMPTY
    factor = Fraction(factor)
    lo, hi = a
    if factor < 0:
        lo, hi = hi, lo
    new_lo = None if lo is None else lo * factor
    new_hi = None if hi is None else hi * factor
    lo_r = None if new_lo is None else round_fraction(Fraction(new_lo), "floor")
    hi_r = None if new_hi is None else round_fraction(Fraction(new_hi), "ceil")
    return (lo_r, hi_r)


def iv_union(a: Any, b: Any) -> Any:
    if a == EMPTY:
        return b
    if b == EMPTY:
        return a
    lo = None if a[0] is None or b[0] is None else min(a[0], b[0])
    hi = None if a[1] is None or b[1] is None else max(a[1], b[1])
    return (lo, hi)


def iv_bounded(a: Any) -> bool:
    return a != EMPTY and a[0] is not None and a[1] is not None


@dataclass
class Low:
    """One typed, lowered expression: its sort, SMT value and known rails, evaluator, range."""

    type: str
    val: SExpr
    ev: Callable[[dict[str, Any]], Any]
    known: SExpr = True
    iv: Any = ALL
    den: int = 1  # Exact only: the value is val / den
    lit: tuple[str, str | None, Any] | None = None  # a stated literal (kind, unit, value)


def conj(items: list[SExpr]) -> SExpr:
    items = [item for item in items if item is not True]
    if any(item is False for item in items):
        return False
    if not items:
        return True
    return items[0] if len(items) == 1 else ["and", *items]


def disj(items: list[SExpr]) -> SExpr:
    items = [item for item in items if item is not False]
    if any(item is True for item in items):
        return True
    if not items:
        return False
    return items[0] if len(items) == 1 else ["or", *items]


def negate(item: SExpr) -> SExpr:
    if item is True:
        return False
    if item is False:
        return True
    return ["not", item]


def conjuncts(item: SExpr) -> list[SExpr]:
    """The top-level conjuncts of a Bool term: nested `and` flattened, `true` dropped.

    v2 emits each as its own `(assert ...)`: a set of asserts means their
    conjunction, so the formula is unchanged, and the solver's preprocessing pins
    (substitutes) only top-level equalities, which a wrapping `and` hides.
    """
    if isinstance(item, list) and item and item[0] == "and":
        return [part for arg in item[1:] for part in conjuncts(arg)]
    if item is True:
        return []
    return [item]


def assert_lines(item: SExpr, mapping: dict[str, str] | None = None) -> list[str]:
    """`(assert C)` for each top-level conjunct C (renamed by `mapping`); `(assert true)` if none."""
    parts = conjuncts(rename(item, mapping) if mapping else item) or [True]
    return [f"(assert {render_sexpr(part)})" for part in parts]


def kleene_and(values: list[Any]) -> Any:
    if any(value is False for value in values):
        return False
    if any(value is UNKNOWN for value in values):
        return UNKNOWN
    return True


def kleene_or(values: list[Any]) -> Any:
    if any(value is True for value in values):
        return True
    if any(value is UNKNOWN for value in values):
        return UNKNOWN
    return False


def kleene_not(value: Any) -> Any:
    return UNKNOWN if value is UNKNOWN else not value


def strict(function: Callable[..., Any]) -> Callable[..., Any]:
    """Lift a total function to unknown-propagating."""

    def lifted(*values: Any) -> Any:
        if any(value is UNKNOWN for value in values):
            return UNKNOWN
        return function(*values)

    return lifted


# Forms whose arguments are not all symbols (for dependency extraction).
NON_SYMBOL_ARGS = {
    "date": "all",
    "year_number": "all",
    "usd": "all",
    "cents": "all",
    "unknown": "all",
    "sum": "all",
    "to_unit": {2},
    "percent_of": {2, 3},
    "scale": {2, 3, 4},
    "round": {2},
    "add_months": {2},
    "add_years": {2},
    "fiscal_year_of": {2},
    "fiscal_year_start": {2},
    "fiscal_year_end": {2},
    "date_in_year": {2, 3},
    "next_date_after": {2, 3},
}


def typed_symbols(expr: SExpr, lists: dict[str, dict[str, Any]]) -> set[str]:
    """Symbols an expression references; `(sum L)` references L's items."""
    if isinstance(expr, list):
        head = expr[0]
        if head in UNITS:
            return set()
        if head == "sum":
            if len(expr) == 2 and isinstance(expr[1], str) and expr[1] in lists:
                return set(lists[expr[1]]["items"])
            return set()
        skip = NON_SYMBOL_ARGS.get(head, set())
        out: set[str] = set()
        for index, item in enumerate(expr[1:], start=1):
            if skip == "all" or index in skip:
                continue
            out |= typed_symbols(item, lists)
        return out
    if isinstance(expr, str):
        return {expr}
    return set()


class Lowerer:
    """Type-checks one expression and lowers it to QF_LIA plus a Python evaluator."""

    def __init__(self, rules: "Rules", owner: str, resolve: Callable[[str], Low]) -> None:
        self.rules = rules
        self.owner = owner
        self.resolve = resolve
        self.aux: list[str] = []
        self.clauses: list[SExpr] = []
        self.literals: list[tuple[str, str | None, Any]] = []
        self.comparisons: list[tuple[str, tuple[str, str | None, Any]]] = []
        self.gaps: set[str] = set()
        self.time_comparisons = 0  # orderings of Date or Duration operands (the deadline_met gate)

    # -- helpers -------------------------------------------------------------

    def fail(self, message: str) -> RulesError:
        return RulesError(f"{self.owner}: {message}")

    def fresh(self) -> str:
        name = f"{self.owner}__a{len(self.aux) + 1}"
        self.aux.append(name)
        return name

    def atom(self, term: SExpr) -> SExpr:
        """Name a compound Int term so it is not repeated in every guard."""
        if isinstance(term, (str, int)) and not isinstance(term, bool):
            return term
        name = self.fresh()
        self.clauses.append(["=", name, term])
        return name

    def literal(self, kind: str, unit: str | None, value: Any) -> tuple[str, str | None, Any]:
        entry = (kind, unit, value)
        self.literals.append(entry)
        return entry

    @staticmethod
    def int_literal(item: SExpr) -> bool:
        return isinstance(item, int) and not isinstance(item, bool)

    def need_int_literal(self, item: SExpr, what: str) -> int:
        if not self.int_literal(item):
            raise self.fail(f"{what} must be an integer literal, got {render_sexpr(item)}")
        return item

    def need_mode(self, item: SExpr) -> str:
        if item not in ROUNDING_MODES:
            raise self.fail(f"rounding mode must be one of {list(ROUNDING_MODES)}, got {item!r}")
        return item

    def known_of(self, parts: list[Low]) -> SExpr:
        return conj([part.known for part in parts])

    def expect(self, low: Low, type_: str, where: str) -> None:
        if low.type != type_:
            raise self.fail(f"{where} must be {type_}, got {low.type}")

    # -- entry ---------------------------------------------------------------

    def lower(self, expr: SExpr) -> Low:
        if isinstance(expr, bool):
            return Low("Bool", expr, lambda env, v=expr: v)
        if isinstance(expr, int):
            lit = self.literal("count", None, Fraction(expr))
            return Low("Int", expr, lambda env, v=expr: v, iv=iv_point(expr), lit=lit)
        if isinstance(expr, Fraction):
            raise self.fail(f"decimal literal {expr} is only allowed inside usd, percent_of, or scale")
        if isinstance(expr, str):
            return self.resolve(expr)
        if not expr:
            raise self.fail("empty expression")
        head, args = expr[0], expr[1:]
        if not isinstance(head, str):
            raise self.fail(f"operator position holds {render_sexpr(head)}")
        if head in UNITS:
            return self.duration_literal(head, args)
        if head in UNIT_ALIASES:
            raise self.fail(
                f"({head} ...) is ambiguous; a Duration literal uses the plural unit ({UNIT_ALIASES[head]} N)"
                + (" and a year number is (year_number N)" if head == "year" else "")
            )
        method = getattr(self, "op_" + OPERATOR_METHODS.get(head, ""), None)
        if method is None or head not in OPERATOR_METHODS:
            raise self.fail(f"unsupported operator {head!r}")
        return method(head, args)

    # -- literals --------------------------------------------------------------

    def duration_literal(self, unit: str, args: list[SExpr]) -> Low:
        if len(args) != 1 or not self.int_literal(args[0]):
            raise self.fail(f"({unit} N) takes one integer literal")
        value = args[0]
        lit = self.literal("period", unit, Fraction(value))
        return Low(f"Duration:{unit}", value, lambda env, v=value: v, iv=iv_point(value), lit=lit)

    def op_date(self, head: str, args: list[SExpr]) -> Low:
        if len(args) != 1 or not isinstance(args[0], str):
            raise self.fail("(date YYYY-MM-DD) takes one ISO date")
        day = parse_date(args[0], self.owner)
        lit = self.literal("date", None, args[0])
        return Low("Date", day, lambda env, v=day: v, iv=iv_point(day), lit=lit)

    def op_year(self, head: str, args: list[SExpr]) -> Low:
        if len(args) != 1 or not self.int_literal(args[0]):
            raise self.fail("(year_number N) takes one integer literal")
        value = args[0]
        lit = self.literal("year", None, Fraction(value))
        return Low("Year", value, lambda env, v=value: v, iv=iv_point(value), lit=lit)

    def op_money(self, head: str, args: list[SExpr]) -> Low:
        if len(args) != 1 or not isinstance(args[0], (int, Fraction)) or isinstance(args[0], bool):
            raise self.fail(f"({head} N) takes one number")
        amount = Fraction(args[0])
        cents = amount * 100 if head == "usd" else amount
        if cents.denominator != 1:
            raise self.fail(f"({head} {args[0]}) is not a whole number of cents")
        value = int(cents)
        lit = self.literal("money_usd", None, Fraction(value, 100))
        return Low("Money", value, lambda env, v=value: v, iv=iv_point(value), lit=lit)

    def op_unknown(self, head: str, args: list[SExpr]) -> Low:
        if not args or not isinstance(args[0], str):
            raise self.fail("(unknown GAP [SORT [UNIT]]) names a declared gap")
        gap = args[0]
        if gap not in self.rules.gaps:
            raise self.fail(f"(unknown {gap}) names an undeclared gap; add it to `gaps`")
        entry: dict[str, Any] = {"sort": args[1] if len(args) > 1 else "Bool"}
        if len(args) > 2:
            entry["unit"] = args[2]
        type_ = type_of_entry(entry, self.owner)
        self.gaps.add(gap)
        val: SExpr = False if type_ == "Bool" else 0
        return Low(type_, val, lambda env: UNKNOWN, known=False, iv=EMPTY)

    # -- Boolean structure ---------------------------------------------------------

    def bool_args(self, head: str, args: list[SExpr], arity: int | None = None) -> list[Low]:
        if arity is not None and len(args) != arity:
            raise self.fail(f"{head} takes {arity} argument(s)")
        if not args:
            raise self.fail(f"{head} needs arguments")
        parts = [self.lower(arg) for arg in args]
        for part in parts:
            self.expect(part, "Bool", f"an argument of {head}")
        return parts

    def op_and(self, head: str, args: list[SExpr]) -> Low:
        parts = self.bool_args(head, args)
        return self.kleene_conj(parts, head)

    def kleene_conj(self, parts: list[Low], head: str = "and") -> Low:
        fs = [part.ev for part in parts]
        if all(part.known is True for part in parts):
            return Low("Bool", ["and", *[p.val for p in parts]], lambda env: all(f(env) for f in fs))
        # Known when every conjunct is known, or when some conjunct is known false.
        known = disj([self.known_of(parts)] + [conj([part.known, negate(part.val)]) for part in parts])
        val = conj([part.val if part.known is True else ["=>", part.known, part.val] for part in parts])
        return Low("Bool", val, lambda env: kleene_and([f(env) for f in fs]), known=known)

    def op_or(self, head: str, args: list[SExpr]) -> Low:
        parts = self.bool_args(head, args)
        return self.kleene_disj(parts)

    def kleene_disj(self, parts: list[Low]) -> Low:
        fs = [part.ev for part in parts]
        if all(part.known is True for part in parts):
            return Low("Bool", ["or", *[p.val for p in parts]], lambda env: any(f(env) for f in fs))
        known = disj([self.known_of(parts)] + [conj([part.known, part.val]) for part in parts])
        val = disj([conj([part.known, part.val]) for part in parts])
        return Low("Bool", val, lambda env: kleene_or([f(env) for f in fs]), known=known)

    def op_not(self, head: str, args: list[SExpr]) -> Low:
        (part,) = self.bool_args(head, args, 1)
        f = part.ev
        if part.known is True:
            return Low("Bool", ["not", part.val], lambda env: not f(env))
        return Low("Bool", ["not", part.val], lambda env: kleene_not(f(env)), known=part.known)

    def op_implies(self, head: str, args: list[SExpr]) -> Low:
        a, b = self.bool_args(head, args, 2)
        if a.known is True and b.known is True:
            fa, fb = a.ev, b.ev
            return Low("Bool", ["=>", a.val, b.val], lambda env: (not fa(env)) or fb(env))
        fa = a.ev
        not_a = Low("Bool", ["not", a.val], lambda env: kleene_not(fa(env)), known=a.known)
        return self.kleene_disj([not_a, b])

    def op_ite(self, head: str, args: list[SExpr]) -> Low:
        if len(args) != 3:
            raise self.fail("ite takes 3 arguments")
        cond, then, other = (self.lower(arg) for arg in args)
        self.expect(cond, "Bool", "the condition of ite")
        if then.type != other.type or is_exact(then.type):
            raise self.fail(f"ite branches must have one (rounded) sort, got {then.type} and {other.type}")
        fc, ft, fo = cond.ev, then.ev, other.ev

        def ev(env: dict[str, Any]) -> Any:
            chosen = fc(env)
            if chosen is UNKNOWN:
                return UNKNOWN
            return ft(env) if chosen else fo(env)

        if cond.known is True and then.known is True and other.known is True:
            known: SExpr = True
        else:
            branch = then.known if then.known == other.known else ["ite", cond.val, then.known, other.known]
            if then.known is True and other.known is True:
                branch = True
            known = conj([cond.known, branch])
        if then.type == "Bool":
            return Low("Bool", ["ite", cond.val, then.val, other.val], ev, known=known)
        target = self.fresh()
        self.clauses.append(["=>", cond.val, ["=", target, then.val]])
        self.clauses.append(["=>", ["not", cond.val], ["=", target, other.val]])
        return Low(then.type, target, ev, known=known, iv=iv_union(then.iv, other.iv))

    # -- comparisons -----------------------------------------------------------------

    def comparable(self, a: Low, b: Low, head: str) -> None:
        if exact_base(a.type) != exact_base(b.type):
            raise self.fail(
                f"{head} compares {a.type} with {b.type}; "
                + unit_hint(a.type, b.type)
            )

    def cross(self, a: Low, b: Low) -> tuple[SExpr, SExpr]:
        """Both sides over a common denominator (exact rational comparison)."""
        left = a.val if b.den == 1 else ["*", b.den, a.val]
        right = b.val if a.den == 1 else ["*", a.den, b.val]
        return left, right

    def choice_reading(self, args: list[SExpr], index: int) -> Low | None:
        """`(= CHOICE k)`: k indexes the choice's readings; it is not a statutory quantity."""
        if len(args) != 2 or not self.int_literal(args[index]):
            return None
        other = args[1 - index]
        choice = self.rules.choices.get(other) if isinstance(other, str) else None
        if choice is None or choice.get("kind") != "selector":
            return None
        value = args[index]
        if not 1 <= value <= len(choice["readings"]):
            raise self.fail(f"choice {other} has readings 1..{len(choice['readings'])}, not {value}")
        return Low("Int", value, lambda env, v=value: v, iv=iv_point(value))

    def op_compare(self, head: str, args: list[SExpr]) -> Low:
        if len(args) != 2:
            raise self.fail(f"{head} takes 2 arguments")
        a, b = (self.lower(arg) for arg in args)
        self.comparable(a, b, head)
        if a.type == "Bool":
            raise self.fail(f"{head} does not order Bool values")
        if is_time(exact_base(a.type)):
            self.time_comparisons += 1
        if b.lit is not None and a.lit is None:
            self.comparisons.append((head, b.lit))
        elif a.lit is not None and b.lit is None:
            self.comparisons.append((FLIP[head], a.lit))
        left, right = self.cross(a, b)
        op = {"<": lambda x, y: x < y, "<=": lambda x, y: x <= y, ">": lambda x, y: x > y, ">=": lambda x, y: x >= y}[head]
        fa, fb = a.ev, b.ev
        return Low("Bool", [head, left, right], lambda env: strict(op)(fa(env), fb(env)), known=self.known_of([a, b]))

    def op_equal(self, head: str, args: list[SExpr]) -> Low:
        if len(args) < 2:
            raise self.fail(f"{head} takes at least 2 arguments")
        parts = [self.choice_reading(args, index) or self.lower(arg) for index, arg in enumerate(args)]
        for part in parts[1:]:
            self.comparable(parts[0], part, head)
        if head == "distinct" and any(is_exact(part.type) for part in parts):
            raise self.fail("distinct over unrounded values is not supported")
        if len(parts) == 2:
            a, b = parts
            if b.lit is not None and a.lit is None:
                self.comparisons.append(("=", b.lit))
            elif a.lit is not None and b.lit is None:
                self.comparisons.append(("=", a.lit))
        fs = [part.ev for part in parts]
        if head == "distinct":
            val: SExpr = ["distinct", *[part.val for part in parts]]

            def ev(env: dict[str, Any]) -> Any:
                values = [f(env) for f in fs]
                if any(value is UNKNOWN for value in values):
                    return UNKNOWN
                return len(set(values)) == len(values)

        else:
            pairs = []
            for part in parts[1:]:
                left, right = self.cross(parts[0], part)
                pairs.append(["=", left, right])
            val = pairs[0] if len(pairs) == 1 else ["and", *pairs]

            def ev(env: dict[str, Any]) -> Any:
                values = [f(env) for f in fs]
                if any(value is UNKNOWN for value in values):
                    return UNKNOWN
                return all(value == values[0] for value in values[1:])

        return Low("Bool", val, ev, known=self.known_of(parts))

    # -- arithmetic ------------------------------------------------------------------

    def op_plus(self, head: str, args: list[SExpr]) -> Low:
        if len(args) < 2:
            raise self.fail("+ takes at least 2 arguments")
        parts = [self.lower(arg) for arg in args]
        types = [part.type for part in parts]
        if "Date" in types:
            raise self.fail("+ on a Date; use add_days, add_months, or add_years")
        if "Year" in types:
            if len(parts) != 2 or sorted(types) != ["Int", "Year"]:
                raise self.fail(f"a Year can only be offset by one Int, got {types}")
            fs = [part.ev for part in parts]
            return Low(
                "Year",
                ["+", parts[0].val, parts[1].val],
                lambda env: strict(lambda x, y: x + y)(fs[0](env), fs[1](env)),
                known=self.known_of(parts),
                iv=iv_add(parts[0].iv, parts[1].iv),
            )
        return self.linear_sum(parts, [1] * len(parts), "+")

    def linear_sum(self, parts: list[Low], signs: list[int], head: str) -> Low:
        base = exact_base(parts[0].type)
        for part in parts[1:]:
            self.comparable(parts[0], part, head)
        if not additive(base):
            raise self.fail(f"{head} is not defined on {parts[0].type}")
        exact = any(is_exact(part.type) for part in parts)
        den = 1
        for part in parts:
            den = den * part.den // math.gcd(den, part.den)
        terms: list[SExpr] = []
        iv: Any = iv_point(0)
        for part, sign in zip(parts, signs):
            factor = sign * (den // part.den)
            terms.append(part.val if factor == 1 else ["*", factor, part.val])
            iv = iv_add(iv, iv_scale(part.iv, sign))
        fs = [part.ev for part in parts]

        def ev(env: dict[str, Any]) -> Any:
            values = [f(env) for f in fs]
            if any(value is UNKNOWN for value in values):
                return UNKNOWN
            return sum(sign * value for sign, value in zip(signs, values))

        type_ = f"Exact:{base}" if exact else base
        return Low(type_, ["+", *terms], ev, known=self.known_of(parts), iv=iv, den=den)

    def op_minus(self, head: str, args: list[SExpr]) -> Low:
        if not 1 <= len(args) <= 2:
            raise self.fail("- takes 1 or 2 arguments")
        parts = [self.lower(arg) for arg in args]
        types = [part.type for part in parts]
        if "Date" in types:
            raise self.fail("- on a Date; use days_between or add_days with a negative count")
        if "Year" in types:
            if types == ["Year", "Year"]:
                type_ = "Int"
            elif types == ["Year", "Int"]:
                type_ = "Year"
            else:
                raise self.fail(f"- is not defined on {types}")
            fa, fb = parts[0].ev, parts[1].ev
            return Low(
                type_,
                ["-", parts[0].val, parts[1].val],
                lambda env: strict(lambda x, y: x - y)(fa(env), fb(env)),
                known=self.known_of(parts),
                iv=iv_add(parts[0].iv, iv_scale(parts[1].iv, -1)),
            )
        if len(parts) == 1:
            return self.linear_sum(parts, [-1], "-")
        return self.linear_sum(parts, [1, -1], "-")

    def op_times(self, head: str, args: list[SExpr]) -> Low:
        if len(args) < 2:
            raise self.fail("* takes at least 2 arguments")
        coefficient = 1
        variable: Low | None = None
        for arg in args:
            if self.int_literal(arg):
                self.literal("count", None, Fraction(arg))
                coefficient *= arg
            else:
                if variable is not None:
                    raise self.fail(
                        "* of two non-literal terms is nonlinear and cannot be lowered to QF_LIA; "
                        "use a literal coefficient, or mark the rule with (unknown GAP SORT)"
                    )
                variable = self.lower(arg)
        if variable is None:
            return Low("Int", coefficient, lambda env, v=coefficient: v, iv=iv_point(coefficient))
        if not additive(exact_base(variable.type)):
            raise self.fail(f"* is not defined on {variable.type}")
        f = variable.ev
        return Low(
            variable.type,
            ["*", coefficient, variable.val],
            lambda env: strict(lambda x: coefficient * x)(f(env)),
            known=variable.known,
            iv=iv_scale(variable.iv, coefficient),
            den=variable.den,
        )

    def op_extremum(self, head: str, args: list[SExpr]) -> Low:
        if not args:
            raise self.fail(f"{head} needs at least one argument")
        parts = [self.lower(arg) for arg in args]
        for part in parts[1:]:
            if part.type != parts[0].type:
                raise self.fail(f"{head} mixes {parts[0].type} and {part.type}")
        if parts[0].type == "Bool" or is_exact(parts[0].type):
            raise self.fail(f"{head} is not defined on {parts[0].type}")
        return self.extremum(head, parts)

    def extremum(self, head: str, parts: list[Low]) -> Low:
        fs = [part.ev for part in parts]
        pick = max if head == "max" else min

        def ev(env: dict[str, Any]) -> Any:
            values = [f(env) for f in fs]
            if any(value is UNKNOWN for value in values):
                return UNKNOWN
            return pick(values)

        ivs = [part.iv for part in parts if part.iv != EMPTY]
        iv: Any = EMPTY
        if ivs:
            los, his = [item[0] for item in ivs], [item[1] for item in ivs]
            if head == "max":  # lower bound: the largest finite lower bound; upper: unbounded if any is
                lo = max((x for x in los if x is not None), default=None)
                hi = None if None in his else max(his)
            else:
                lo = None if None in los else min(los)
                hi = min((x for x in his if x is not None), default=None)
            iv = (lo, hi)
        if len(parts) == 1:
            return parts[0]
        target = self.fresh()
        bound = ">=" if head == "max" else "<="
        for part in parts:
            self.clauses.append([bound, target, part.val])
        self.clauses.append(["or", *[["=", target, part.val] for part in parts]])
        return Low(parts[0].type, target, ev, known=self.known_of(parts), iv=iv)

    def op_sum(self, head: str, args: list[SExpr]) -> Low:
        if len(args) != 1 or not isinstance(args[0], str) or args[0] not in self.rules.lists:
            raise self.fail("(sum L) takes the name of a declared list")
        items = self.rules.lists[args[0]]["items"]
        parts = [self.lower(item) for item in items]
        return self.linear_sum(parts, [1] * len(parts), "sum")

    # -- units, scaling, rounding ----------------------------------------------------

    def op_to_unit(self, head: str, args: list[SExpr]) -> Low:
        if len(args) != 2 or args[1] not in UNIT_ALIASES:
            raise self.fail("(to_unit DURATION UNIT) names a unit")
        part = self.lower(args[0])
        source = duration_unit(part.type)
        target = UNIT_ALIASES[args[1]]
        if source is None:
            raise self.fail(f"to_unit converts a Duration, got {part.type}")
        if source not in FIXED_UNITS or target not in FIXED_UNITS:
            raise self.fail(
                f"to_unit {source} -> {target}: months and years have no fixed length; "
                "use add_months/add_years on a Date"
            )
        if FIXED_UNITS[source] % FIXED_UNITS[target]:
            raise self.fail(
                f"to_unit {source} -> {target} would round; convert the other operand to {source} instead"
            )
        factor = FIXED_UNITS[source] // FIXED_UNITS[target]
        f = part.ev
        return Low(
            f"Duration:{target}",
            part.val if factor == 1 else ["*", factor, part.val],
            lambda env: strict(lambda x: x * factor)(f(env)),
            known=part.known,
            iv=iv_scale(part.iv, factor),
            lit=part.lit,
        )

    def op_scale(self, head: str, args: list[SExpr]) -> Low:
        if head == "percent_of":
            if len(args) not in (2, 3):
                raise self.fail("(percent_of X P [MODE]) takes 2 or 3 arguments")
            pct = args[1]
            if not isinstance(pct, (int, Fraction)) or isinstance(pct, bool) or pct < 0:
                raise self.fail("the percentage in percent_of must be a non-negative number literal")
            self.literal("percent", None, Fraction(pct))
            ratio = Fraction(pct) / 100
            mode = args[2] if len(args) == 3 else None
        else:
            if len(args) not in (3, 4):
                raise self.fail("(scale X NUM DEN [MODE]) takes 3 or 4 arguments")
            num = self.need_int_literal(args[1], "the numerator of scale")
            den = self.need_int_literal(args[2], "the denominator of scale")
            if num < 0 or den <= 0:
                raise self.fail("scale takes a non-negative numerator and a positive denominator")
            self.literal("fraction", None, Fraction(num, den))
            ratio = Fraction(num, den)
            mode = args[3] if len(args) == 4 else None
        part = self.lower(args[0])
        base = exact_base(part.type)
        if not additive(base):
            raise self.fail(f"{head} is not defined on {part.type}")
        f = part.ev
        exact = Low(
            f"Exact:{base}",
            part.val if ratio.numerator == 1 else ["*", ratio.numerator, part.val],
            lambda env: strict(lambda x: Fraction(x) * ratio)(f(env)),
            known=part.known,
            iv=iv_scale(part.iv, ratio),  # range of the rational value, rounded outward
            den=part.den * ratio.denominator,
        )
        if mode is None:
            return exact
        return self.rounded(exact, self.need_mode(mode))

    def op_round(self, head: str, args: list[SExpr]) -> Low:
        if len(args) != 2:
            raise self.fail("(round X MODE) takes 2 arguments")
        part = self.lower(args[0])
        if not is_exact(part.type):
            raise self.fail(f"round takes an unrounded value, got {part.type}")
        return self.rounded(part, self.need_mode(args[1]))

    def rounded(self, part: Low, mode: str) -> Low:
        base = exact_base(part.type)
        f = part.ev
        ev = lambda env: strict(lambda x: round_fraction(Fraction(x), mode))(f(env))  # noqa: E731
        if part.den == 1:
            return Low(base, part.val, ev, known=part.known, iv=part.iv)
        d = part.den
        num = self.atom(part.val)
        target = self.fresh()
        if mode == "floor":  # d*r <= num <= d*r + d - 1
            self.clauses.append(["<=", ["*", d, target], num])
            self.clauses.append(["<=", num, ["+", ["*", d, target], d - 1]])
        elif mode == "ceil":  # d*r - d + 1 <= num <= d*r
            self.clauses.append(["<=", ["+", ["*", d, target], 1 - d], num])
            self.clauses.append(["<=", num, ["*", d, target]])
        else:  # half_up: floor((2*num + d) / (2d))
            self.clauses.append(["<=", ["*", 2 * d, target], ["+", ["*", 2, num], d]])
            self.clauses.append(["<=", ["+", ["*", 2, num], d], ["+", ["*", 2 * d, target], 2 * d - 1]])
        return Low(base, target, ev, known=part.known, iv=part.iv)

    def op_round_multiple(self, head: str, args: list[SExpr]) -> Low:
        if len(args) != 2:
            raise self.fail(f"({head} X STEP) takes 2 arguments")
        part = self.lower(args[0])
        step = self.lower(args[1])
        base = exact_base(part.type)
        if step.lit is None or not isinstance(step.val, int) or step.val <= 0:
            raise self.fail(f"the step of {head} must be a positive literal")
        if step.type != base or not additive(base):
            raise self.fail(f"{head} rounds {part.type} by a step of {step.type}")
        s, d = step.val, part.den
        up = head == "round_up_multiple"
        f = part.ev

        def ev(env: dict[str, Any]) -> Any:
            value = f(env)
            if value is UNKNOWN:
                return UNKNOWN
            k = round_fraction(Fraction(value) / s, "ceil" if up else "floor")
            return k * s

        num = self.atom(part.val)
        k = self.fresh()
        unit = s * d
        if up:  # unit*(k-1) < num <= unit*k
            self.clauses.append(["<=", ["+", ["*", unit, k], 1 - unit], num])
            self.clauses.append(["<=", num, ["*", unit, k]])
        else:  # unit*k <= num <= unit*k + unit - 1
            self.clauses.append(["<=", ["*", unit, k], num])
            self.clauses.append(["<=", num, ["+", ["*", unit, k], unit - 1]])
        iv = part.iv
        if iv != EMPTY:
            lo = None if iv[0] is None else round_fraction(Fraction(iv[0], 1) / s, "floor") * s
            hi = None if iv[1] is None else round_fraction(Fraction(iv[1], 1) / s, "ceil") * s + s
            iv = (lo, hi)
        return Low(base, ["*", s, k], ev, known=part.known, iv=iv)

    # -- dates -----------------------------------------------------------------------

    def date_arg(self, arg: SExpr, head: str) -> Low:
        part = self.lower(arg)
        self.expect(part, "Date", f"the date argument of {head}")
        return part

    def op_add_days(self, head: str, args: list[SExpr]) -> Low:
        if len(args) != 2:
            raise self.fail("(add_days DATE N) takes 2 arguments")
        date = self.date_arg(args[0], head)
        if self.int_literal(args[1]):
            self.literal("period", "days", Fraction(args[1]))
            count = Low("Duration:days", args[1], lambda env, v=args[1]: v, iv=iv_point(args[1]))
        else:
            count = self.lower(args[1])
            if count.type != "Duration:days":
                raise self.fail(
                    f"add_days adds Duration:days, got {count.type}"
                    + ("; convert with (to_unit X days) first" if duration_unit(count.type) == "weeks" else "")
                )
        fa, fb = date.ev, count.ev
        return Low(
            "Date",
            ["+", date.val, count.val],
            lambda env: strict(lambda x, y: x + y)(fa(env), fb(env)),
            known=self.known_of([date, count]),
            iv=iv_add(date.iv, count.iv),
        )

    def op_days_between(self, head: str, args: list[SExpr]) -> Low:
        if len(args) != 2:
            raise self.fail("(days_between EARLIER LATER) takes 2 arguments")
        a = self.date_arg(args[0], head)
        b = self.date_arg(args[1], head)
        fa, fb = a.ev, b.ev
        return Low(
            "Duration:days",
            ["-", b.val, a.val],
            lambda env: strict(lambda x, y: y - x)(fa(env), fb(env)),
            known=self.known_of([a, b]),
            iv=iv_add(b.iv, iv_scale(a.iv, -1)),
        )

    def piecewise(self, part: Low, function: Callable[[int], int], what: str, result: str) -> Low:
        """Exact lowering of a function of one bounded Int by runs of constant value or constant shift."""
        f = part.ev
        ev = lambda env: strict(function)(f(env))  # noqa: E731
        if part.iv == EMPTY:
            return Low(result, 0, ev, known=part.known, iv=EMPTY)
        if not iv_bounded(part.iv):
            raise self.fail(
                f"{what} needs a bounded argument to lower exactly to QF_LIA; "
                "declare a `domain` on the facts it reads"
            )
        lo, hi = part.iv
        if hi - lo > MAX_PIECEWISE_SPAN:
            raise self.fail(f"{what} argument range {hi - lo + 1} exceeds {MAX_PIECEWISE_SPAN}; narrow the domain")
        values = [function(x) for x in range(lo, hi + 1)]
        runs: list[tuple[int, int, str, int]] = []
        x = lo
        while x <= hi:
            i = x - lo
            shift = values[i] - x
            end_shift = x
            while end_shift + 1 <= hi and values[end_shift + 1 - lo] - (end_shift + 1) == shift:
                end_shift += 1
            end_const = x
            while end_const + 1 <= hi and values[end_const + 1 - lo] == values[i]:
                end_const += 1
            if end_const >= end_shift:
                runs.append((x, end_const, "const", values[i]))
                x = end_const + 1
            else:
                runs.append((x, end_shift, "shift", shift))
                x = end_shift + 1
        iv = (min(values), max(values))
        arg = self.atom(part.val)

        def piece(kind: str, amount: int) -> SExpr:
            if kind == "const":
                return amount
            return arg if amount == 0 else ["+", arg, amount]

        if len(runs) == 1:
            return Low(result, piece(runs[0][2], runs[0][3]), ev, known=part.known, iv=iv)
        target = self.fresh()
        for start, end, kind, amount in runs:
            guard: SExpr = ["=", arg, start] if start == end else ["and", ["<=", start, arg], ["<=", arg, end]]
            self.clauses.append(["=>", guard, ["=", target, piece(kind, amount)]])
        return Low(result, target, ev, known=part.known, iv=iv)

    def op_add_months(self, head: str, args: list[SExpr]) -> Low:
        if len(args) != 2:
            raise self.fail(f"({head} DATE N) takes 2 arguments")
        date = self.date_arg(args[0], head)
        count = self.need_int_literal(args[1], f"the count in {head}")
        unit = "months" if head == "add_months" else "years"
        self.literal("period", unit, Fraction(count))
        months = count if unit == "months" else 12 * count
        return self.piecewise(date, lambda day: cal_add_months(day, months), head, "Date")

    def fiscal_start(self, args: list[SExpr], index: int, head: str) -> int:
        if len(args) <= index:
            return DEFAULT_FISCAL_YEAR_START_MONTH
        month = self.need_int_literal(args[index], f"the start month of {head}")
        if not 1 <= month <= 12:
            raise self.fail(f"fiscal year start month must be 1..12, got {month}")
        return month

    def op_year_of(self, head: str, args: list[SExpr]) -> Low:
        if len(args) != 1:
            raise self.fail("(year_of DATE) takes 1 argument")
        return self.piecewise(self.date_arg(args[0], head), cal_year_of, head, "Year")

    def op_fiscal_year_of(self, head: str, args: list[SExpr]) -> Low:
        if len(args) not in (1, 2):
            raise self.fail("(fiscal_year_of DATE [START_MONTH]) takes 1 or 2 arguments")
        start = self.fiscal_start(args, 1, head)
        date = self.date_arg(args[0], head)
        return self.piecewise(date, lambda day: cal_fiscal_year_of(day, start), head, "Year")

    def op_fiscal_year_bound(self, head: str, args: list[SExpr]) -> Low:
        if len(args) not in (1, 2):
            raise self.fail(f"({head} YEAR [START_MONTH]) takes 1 or 2 arguments")
        start = self.fiscal_start(args, 1, head)
        year = self.lower(args[0])
        self.expect(year, "Year", f"the argument of {head}")
        function = cal_fiscal_year_start if head == "fiscal_year_start" else cal_fiscal_year_end
        return self.piecewise(year, lambda y: function(y, start), head, "Date")

    def month_day(self, args: list[SExpr], head: str) -> tuple[int, int]:
        month = self.need_int_literal(args[0], f"the month in {head}")
        day = self.need_int_literal(args[1], f"the day in {head}")
        if not 1 <= month <= 12 or not 1 <= day <= max(month_length(2000, month), 1):
            raise self.fail(f"{head}: {month}/{day} is not a calendar day")
        self.literal("month_day", None, f"{month:02d}-{day:02d}")
        return month, day

    def op_date_in_year(self, head: str, args: list[SExpr]) -> Low:
        if len(args) != 3:
            raise self.fail("(date_in_year YEAR MONTH DAY) takes 3 arguments")
        month, day = self.month_day(args[1:], head)
        year = self.lower(args[0])
        self.expect(year, "Year", "the year of date_in_year")
        return self.piecewise(year, lambda y: calendar_date(y, month, day), head, "Date")

    def op_next_date_after(self, head: str, args: list[SExpr]) -> Low:
        if len(args) != 3:
            raise self.fail("(next_date_after DATE MONTH DAY) takes 3 arguments")
        month, day = self.month_day(args[1:], head)
        date = self.date_arg(args[0], head)
        return self.piecewise(date, lambda d: cal_next_date_after(d, month, day), head, "Date")


OPERATOR_METHODS = {
    "and": "and",
    "or": "or",
    "not": "not",
    "=>": "implies",
    "ite": "ite",
    "=": "equal",
    "distinct": "equal",
    "<": "compare",
    "<=": "compare",
    ">": "compare",
    ">=": "compare",
    "+": "plus",
    "-": "minus",
    "*": "times",
    "max": "extremum",
    "min": "extremum",
    "sum": "sum",
    "date": "date",
    "year_number": "year",
    "usd": "money",
    "cents": "money",
    "unknown": "unknown",
    "to_unit": "to_unit",
    "percent_of": "scale",
    "scale": "scale",
    "round": "round",
    "round_up_multiple": "round_multiple",
    "round_down_multiple": "round_multiple",
    "add_days": "add_days",
    "add_months": "add_months",
    "add_years": "add_months",
    "days_between": "days_between",
    "year_of": "year_of",
    "fiscal_year_of": "fiscal_year_of",
    "fiscal_year_start": "fiscal_year_bound",
    "fiscal_year_end": "fiscal_year_bound",
    "date_in_year": "date_in_year",
    "next_date_after": "next_date_after",
}


def quantity_key(quantity: dict[str, Any]) -> tuple[str, str | None, Any, str | None, str] | None:
    """(kind, unit, value, comparator, raw) for a lifted quantity, in the literal gate's vocabulary."""
    kind, unit, value = quantity["kind"], quantity.get("unit"), quantity.get("value")
    if value is None:
        return None
    if kind == "imprisonment_max":
        kind = "period"
    if kind == "period":
        unit = UNIT_ALIASES.get(unit, unit)
    if kind in ("date", "month_day"):
        value = str(value)
    else:
        value = Fraction(str(value))
    comparator = quantity.get("comparator")
    return (kind, unit, value, LIFTER_COMPARATORS.get(comparator, comparator), quantity.get("raw", ""))


def show_literal(kind: str, unit: str | None, value: Any) -> str:
    number = str(value) if not isinstance(value, Fraction) or value.denominator != 1 else str(value.numerator)
    if isinstance(value, Fraction) and value.denominator not in (1,):
        number = str(float(value)) if kind != "fraction" else str(value)
    if kind == "period":
        return f"({unit} {number})"
    if kind == "money_usd":
        return f"(usd {number})"
    if kind == "percent":
        return f"{number}%"
    if kind == "year":
        return f"(year_number {number})"
    if kind == "date":
        return f"(date {value})"
    if kind == "month_day":
        return f"month-day {value}"
    return number


def describe_quantity(key: tuple[Any, ...]) -> str:
    kind, unit = key[0], key[1]
    return f"{kind} in {unit}" if unit else kind


def suggest_literal(key: tuple[Any, ...]) -> str:
    kind, unit, value = key[0], key[1], key[2]
    if kind == "count":
        return f"the bare number {show_literal(kind, unit, value)} compared with an Int"
    return show_literal(kind, unit, value)


def unit_hint(a: str, b: str) -> str:
    ua, ub = duration_unit(exact_base(a)), duration_unit(exact_base(b))
    if ua and ub:
        return f"convert one side with (to_unit X {ua if FIXED_UNITS.get(ua, 0) < FIXED_UNITS.get(ub, 0) else ub})"
    if "Date" in (a, b) and ("Int" in (a, b) or ua or ub):
        return "a Date is not a number; use days_between, add_days, or a (date YYYY-MM-DD) literal"
    if "Int" in (a, b):
        other = b if a == "Int" else a
        return f"a bare number carries no unit; write the literal as a {other} (for example {example_literal(other)})"
    return "the sorts are incompatible"


def example_literal(type_: str) -> str:
    unit = duration_unit(exact_base(type_))
    if unit:
        return f"({unit} N)"
    return {"Money": "(usd N)", "Date": "(date YYYY-MM-DD)", "Year": "(year_number N)"}.get(exact_base(type_), "N")


# ---------------------------------------------------------------------------
# Quantity sidecar (`quantities.json`, schema axeyum.rules-quantities/v1)
#
# Statutory quantities read by a model (or listed by hand), each with the exact
# words it was read from. The model reads; this code only checks: the quote
# occurs verbatim in the named provision, the value parses for its kind, the
# comparator is one of a closed set, and no entry is listed twice. Whether the
# quote says what the value says is the model's (and the reviewer's) claim;
# compiled.json records every literal that rests on a sidecar entry.

QUANTITIES_SCHEMA = "axeyum.rules-quantities/v1"
QUANTITY_SOURCE_KINDS = ("model", "manual")
QUANTITY_KINDS = ("date", "duration", "money", "percent", "count", "year", "fraction")
QUANTITY_COMPARATORS = {"le": "<=", "lt": "<", "ge": ">=", "gt": ">", "eq": "=", None: None}
QUANTITY_KEYS = {"provision", "quote", "kind", "value", "comparator", "note"}
LIFTER_COMPARATORS = {"eq": "="}  # the lifter writes a bare amount's comparator as "eq"
MONTH_DAY_RE = re.compile(r"^(\d{2})-(\d{2})$")
DECIMAL_RE = re.compile(r"^\d+(?:\.\d+)?$")
INTEGER_RE = re.compile(r"^\d+$")
FRACTION_RE = re.compile(r"^(\d+)/(\d+)$")


def sidecar_literal(kind: str, raw: Any, where: str) -> tuple[str, str | None, Any]:
    """A sidecar value as (kind, unit, value) in the literal gate's vocabulary."""
    if not isinstance(raw, str):
        raise RulesError(f"{where}: value must be a string in v2 value syntax, got {raw!r}")
    if kind == "date":
        if DATE_RE.match(raw):
            parse_date(raw, where)
            return ("date", None, raw)
        match = MONTH_DAY_RE.match(raw)
        if match is None:
            raise RulesError(f"{where}: a date is 'YYYY-MM-DD' or a recurring 'MM-DD', got {raw!r}")
        month, dom = int(match.group(1)), int(match.group(2))
        if not 1 <= month <= 12 or not 1 <= dom <= month_length(2000, month):
            raise RulesError(f"{where}: {raw!r} is not a calendar month-day")
        return ("month_day", None, raw)
    if kind == "duration":
        match = DURATION_RE.match(raw)
        unit = UNIT_ALIASES.get(match.group(2)) if match else None
        if match is None or unit is None or unit != match.group(2) or match.group(1).startswith("-"):
            raise RulesError(f"{where}: a duration is '<n> <unit>' with a plural unit in {list(UNITS)}, got {raw!r}")
        return ("period", unit, Fraction(int(match.group(1))))
    if kind == "money":
        return ("money_usd", None, Fraction(parse_money(raw, where), 100))
    if kind == "percent":
        if not DECIMAL_RE.match(raw):
            raise RulesError(f"{where}: a percent is a decimal number such as '2.5', got {raw!r}")
        return ("percent", None, Fraction(raw))
    if kind in ("count", "year"):
        if not INTEGER_RE.match(raw):
            raise RulesError(f"{where}: a {kind} is a non-negative integer such as '7', got {raw!r}")
        return (kind, None, Fraction(int(raw)))
    if kind == "fraction":
        match = FRACTION_RE.match(raw)
        if match is None or int(match.group(2)) == 0:
            raise RulesError(f"{where}: a fraction is 'NUM/DEN' such as '1/2', got {raw!r}")
        return ("fraction", None, Fraction(int(match.group(1)), int(match.group(2))))
    raise RulesError(f"{where}: kind must be one of {list(QUANTITY_KINDS)}, got {kind!r}")


def load_quantity_sidecar(path: Path, provisions: dict[str, dict[str, Any]]) -> dict[str, Any]:
    """Load and check a quantity sidecar; every defect is reported, then raised as one RulesError."""
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as error:
        raise RulesError(f"quantity sidecar {path.name}: cannot read: {error}") from error
    problems: list[str] = []
    if not isinstance(data, dict):
        raise RulesError(f"quantity sidecar {path.name}: expected a JSON object")
    if data.get("schema") != QUANTITIES_SCHEMA:
        problems.append(f"schema must be {QUANTITIES_SCHEMA!r}, got {data.get('schema')!r}")
    extra = sorted(set(data) - {"schema", "source", "quantities"})
    if extra:
        problems.append(f"unknown top-level keys {extra}")
    source = data.get("source")
    if not isinstance(source, dict) or source.get("kind") not in QUANTITY_SOURCE_KINDS:
        problems.append(f"source.kind must be one of {list(QUANTITY_SOURCE_KINDS)}")
        source = {}
    elif source["kind"] == "model" and not (isinstance(source.get("model"), str) and source["model"]):
        problems.append("source.model must name the model for a model extraction")
    entries = data.get("quantities")
    if not isinstance(entries, list):
        problems.append("quantities must be a list")
        entries = []
    checked: list[dict[str, Any]] = []
    seen: dict[tuple[Any, ...], int] = {}
    for index, entry in enumerate(entries):
        where = f"quantity {index}"
        if not isinstance(entry, dict):
            problems.append(f"{where}: expected an object")
            continue
        unknown_keys = sorted(set(entry) - QUANTITY_KEYS)
        missing = sorted({"provision", "quote", "kind", "value", "comparator"} - set(entry))
        if unknown_keys or missing:
            problems.append(f"{where}: unknown keys {unknown_keys}, missing keys {missing}")
            continue
        provision, quote = entry["provision"], entry["quote"]
        where = f"quantity {index} ({provision}, {quote!r})"
        if provision not in provisions:
            problems.append(f"{where}: provision {provision} is not in the lifted section")
            continue
        if not isinstance(quote, str) or not quote:
            problems.append(f"{where}: quote must be a non-empty string")
            continue
        if quote not in (provisions[provision].get("text") or ""):
            problems.append(f"{where}: quote does not occur verbatim in {provision}")
            continue
        if entry["comparator"] not in QUANTITY_COMPARATORS:
            problems.append(
                f"{where}: comparator must be one of {[c for c in QUANTITY_COMPARATORS if c]} or null, "
                f"got {entry['comparator']!r}"
            )
            continue
        try:
            literal = sidecar_literal(entry["kind"], entry["value"], where)
        except RulesError as error:
            problems.append(str(error))
            continue
        comparator = QUANTITY_COMPARATORS[entry["comparator"]]
        identity = (provision, literal, comparator)
        if identity in seen:
            problems.append(f"{where}: duplicates quantity {seen[identity]} (same provision, kind, value, comparator)")
            continue
        seen[identity] = index
        checked.append(
            {
                "index": index,
                "provision": provision,
                "key": (*literal, comparator, quote),
                "origin": {
                    "from": "sidecar",
                    "source": source.get("kind"),
                    "index": index,
                    "quote": quote,
                    "comparator": entry["comparator"],
                },
            }
        )
    if problems:
        raise RulesError(f"quantity sidecar {path.name}:\n  " + "\n  ".join(problems))
    return {"source": source, "entries": checked}


# ---------------------------------------------------------------------------
# Rules model


class Rules:
    def __init__(self, path: Path) -> None:
        self.path = path
        self.dir = path.parent
        self.data = json.loads(path.read_text(encoding="utf-8"))
        lifted_path = ROOT / self.data["lifted"]
        self.lifted = json.loads(lifted_path.read_text(encoding="utf-8"))
        self.base = self.lifted["section"]["id"]
        self.provisions = {node["id"]: node for node in self.lifted["provisions"]}
        self.schema = self.data.get("schema", SCHEMA_V1)
        if self.schema not in (SCHEMA_V1, SCHEMA_V2):
            raise RulesError(f"unknown rules schema {self.schema!r}")
        self.v2 = self.schema == SCHEMA_V2
        # Statutory quantities read by a model, checked against the provision text.
        self.sidecar: dict[str, Any] | None = None
        if "quantities" in self.data:
            if not self.v2:
                raise RulesError(f"a quantity sidecar needs schema {SCHEMA_V2!r}")
            self.sidecar = load_quantity_sidecar(self.dir / self.data["quantities"], self.provisions)
        self.facts = {fact["name"]: fact for fact in self.data["facts"]}
        self.constants = {const["name"]: const for const in self.data.get("constants", [])}
        self.predicates = {pred["name"]: pred for pred in self.data["predicates"]}
        self.implementations = {impl["name"]: impl for impl in self.data.get("implementations", [])}
        self.choices = {choice["name"]: choice for choice in self.data.get("choices", [])}
        self.lists = {item["name"]: item for item in self.data.get("lists", [])}
        self.gaps = {gap["name"]: gap for gap in self.data.get("gaps", [])}
        self.exceptions = list(self.data.get("exceptions", []))
        v2_only = [key for key in ("choices", "lists", "gaps", "exceptions", "cases", "differential") if key in self.data]
        if not self.v2 and v2_only:
            raise RulesError(f"{v2_only} need schema {SCHEMA_V2!r}")
        names = (
            list(self.facts)
            + list(self.constants)
            + list(self.predicates)
            + list(self.implementations)
            + list(self.choices)
            + list(self.lists)
        )
        duplicates = sorted({name for name in names if names.count(name) > 1})
        if duplicates:
            raise RulesError(f"duplicate names: {duplicates}")
        self.inputs: dict[str, dict[str, Any]] = {**self.facts, **self.choices}
        self.types: dict[str, str] = {}
        for kind, table in (
            ("fact", self.facts),
            ("constant", self.constants),
            ("predicate", self.predicates),
            ("implementation", self.implementations),
            ("list", self.lists),
        ):
            for name, entry in table.items():
                self.types[name] = type_of_entry(entry, f"{kind} {name}")
                if not self.v2 and self.types[name] not in ("Bool", "Int"):
                    raise RulesError(f"{kind} {name}: sort {self.types[name]} needs schema {SCHEMA_V2!r}")
                if not self.v2 and any(key in entry for key in V2_RULE_KEYS):
                    raise RulesError(f"{kind} {name}: {'/'.join(V2_RULE_KEYS)} need schema {SCHEMA_V2!r}")
                if "deadline" in entry:
                    raise RulesError(
                        f"{kind} {name}: `deadline` is retired (ADR-2160): mark the rule that checks the time "
                        "limit `\"deadline_met\": true`, and a duty that is owed under a time limit checked "
                        "elsewhere `\"time_limited\": \"<that rule>\"`"
                    )
        for name, choice in self.choices.items():
            if choice.get("kind") == "selector":
                if len(choice.get("readings", [])) < 2:
                    raise RulesError(f"choice {name}: a selector lists at least two readings")
                self.types[name] = "Int"
            elif choice.get("kind") == "flag":
                self.types[name] = "Bool"
            else:
                raise RulesError(f"choice {name}: kind must be 'selector' or 'flag'")
        self.exprs: dict[str, SExpr] = {}
        for table in (self.predicates, self.implementations):
            for name, entry in table.items():
                self.exprs[name] = parse_sexpr(entry["expr"])
        self.constraints = [parse_sexpr(item["expr"]) for item in self.data.get("constraints", [])]
        self.const_values = {
            name: parse_value(self.types[name], const["value"], f"constant {name}") if self.v2 else const["value"]
            for name, const in self.constants.items()
        }
        self.order = self._topological_order()
        # Type-check and lower every rule (v1 included: a v1 file must type-check
        # over Bool and Int; its emission and evaluation stay on the v1 path).
        self.low: dict[str, Low] = {}
        self.lowerers: dict[str, Lowerer] = {}
        self.needs: dict[str, set[str]] = {}
        for name in self.order:
            self._lower_rule(name)
        self.constraint_lows: list[tuple[Lowerer, Low]] = []
        for index, constraint in enumerate(self.constraints, start=1):
            lowerer = Lowerer(self, f"constraint{index}", self._resolve)
            low = lowerer.lower(constraint)
            lowerer.expect(low, "Bool", "a constraint")
            if low.known is not True or lowerer.gaps:
                raise RulesError(f"constraint {index} must be complete (no unknown gaps)")
            self.constraint_lows.append((lowerer, low))
        if self.v2:
            return
        # Compiled once; `evaluate` runs these instead of walking s-expressions.
        self._compiled = [
            (name, eval(compile("lambda env: " + to_python(self.exprs[name]), name, "eval"), {}))  # noqa: S307
            for name in self.order
        ]
        self._constraint_fns = [
            (constraint, eval(compile("lambda env: " + to_python(constraint), "constraint", "eval"), {}))  # noqa: S307
            for constraint in self.constraints
        ]

    # -- typing and lowering ---------------------------------------------------

    def domain_bounds(self, name: str) -> tuple[Any, Any] | None:
        if name in self.choices:
            if self.types[name] == "Int":
                return (1, len(self.choices[name]["readings"]))
            return None
        domain = self.inputs[name].get("domain")
        if not domain:
            return None
        if not self.v2:
            return (domain["min"], domain["max"])
        type_ = self.types[name]
        return (
            parse_value(type_, domain["min"], f"fact {name} domain"),
            parse_value(type_, domain["max"], f"fact {name} domain"),
        )

    def _resolve(self, name: str) -> Low:
        if name in self.inputs:
            bounds = self.domain_bounds(name)
            return Low(self.types[name], name, lambda env, n=name: env[n], iv=bounds or ALL)
        if name in self.constants:
            value = self.const_values[name]
            type_ = self.types[name]
            iv = ALL if type_ == "Bool" else iv_point(value)
            return Low(type_, name, lambda env, v=value: v, iv=iv)
        if name in self.low:
            low = self.low[name]
            known: SExpr = f"{name}__known" if self.needs[name] else True
            return Low(low.type, name, lambda env, n=name: env[n], known=known, iv=low.iv)
        if name in self.lists:
            raise RulesError(f"list {name} is used as a value; write (sum {name})")
        raise RulesError(f"unknown symbol {name}")

    def _lower_rule(self, name: str) -> None:
        kind = "predicate" if name in self.predicates else "implementation"
        entry = self.predicates.get(name) or self.implementations[name]
        lowerer = Lowerer(self, name, self._resolve)
        low = lowerer.lower(self.exprs[name])
        declared = self.types[name]
        if low.type != declared:
            hint = "; round it with (round X MODE) or give percent_of/scale a rounding mode" if is_exact(low.type) else ""
            raise RulesError(f"{kind} {name} is declared {declared} but its expression has sort {low.type}{hint}")
        gaps = set(lowerer.gaps)
        for dep in self.deps(name):
            gaps |= self.needs.get(dep, set())
        partial = entry.get("partial")
        if partial is not None:
            mode, gap = partial.get("mode"), partial.get("gap")
            if mode not in ("necessary", "sufficient"):
                raise RulesError(f"{kind} {name}: partial.mode must be 'necessary' or 'sufficient'")
            if gap not in self.gaps:
                raise RulesError(f"{kind} {name}: partial.gap {gap!r} is not a declared gap")
            if declared != "Bool":
                raise RulesError(f"{kind} {name}: only a Bool rule can be partial")
            gaps.add(gap)
            f = low.ev
            if mode == "necessary":
                # The expression is a necessary condition: false is definite, true is unknown.
                known = conj([low.known, negate(low.val)])
                low = Low("Bool", False, lambda env: False if f(env) is False else UNKNOWN, known=known)
            else:
                known = conj([low.known, low.val])
                low = Low("Bool", True, lambda env: True if f(env) is True else UNKNOWN, known=known)
        declared_needs = set(entry.get("needs", []))
        if declared_needs != gaps:
            missing = sorted(gaps - declared_needs)
            extra = sorted(declared_needs - gaps)
            detail = []
            if missing:
                detail.append(f"can be unknown through {missing} but does not declare them in `needs`")
            if extra:
                detail.append(f"declares needs {extra} it never reaches")
            raise RulesError(f"{kind} {name} " + " and ".join(detail))
        self.needs[name] = gaps
        self.low[name] = low
        self.lowerers[name] = lowerer

    def can_be_unknown(self, name: str) -> bool:
        return bool(self.needs.get(name))

    def pid(self, short: str) -> str:
        if short == self.base or short.startswith(self.base + "/"):
            return short
        return self.base + short if short.startswith("/") else short

    def short(self, full: str) -> str:
        return full[len(self.base):] if full.startswith(self.base) else full

    def provision_text(self, provision_id: str) -> str:
        node = self.provisions[provision_id]
        return " ".join(part for part in [node["text"], node.get("continuation", "")] if part)

    def deps(self, name: str) -> set[str]:
        expr = self.exprs[name]
        out = set()
        for symbol in typed_symbols(expr, self.lists):
            if symbol in self.predicates or symbol in self.implementations:
                out.add(symbol)
            elif symbol in self.inputs or symbol in self.constants:
                out.add(symbol)
            else:
                raise RulesError(f"{name} references unknown symbol {symbol}")
        return out

    def _topological_order(self) -> list[str]:
        order: list[str] = []
        state: dict[str, int] = {}

        def visit(name: str) -> None:
            if state.get(name) == 2:
                return
            if state.get(name) == 1:
                raise RulesError(f"cyclic rule dependency through {name}")
            state[name] = 1
            for dep in sorted(self.deps(name)):
                if dep in self.exprs:
                    visit(dep)
            state[name] = 2
            order.append(name)

        for name in sorted(self.exprs):
            visit(name)
        return order

    def sort_of(self, name: str) -> str:
        for table in (self.facts, self.constants, self.predicates, self.implementations):
            if name in table:
                return table[name]["sort"]
        raise RulesError(f"unknown symbol {name}")

    # -- evaluation --------------------------------------------------------

    def evaluate(self, facts: dict[str, Any]) -> dict[str, Any]:
        """Every predicate's value for a fact pattern.

        v2: facts are written in their typed form ('2024-10-15', '$5000',
        '3600 seconds'); the environment holds the lowered values (day
        numbers, cents, unit counts) and `UNKNOWN` for a rule the model cannot
        decide on these facts. Render a value with `render_value`.
        """
        if self.v2:
            return self._evaluate_v2(facts)
        missing = sorted(set(self.facts) - set(facts))
        extra = sorted(set(facts) - set(self.facts))
        if missing or extra:
            raise RulesError(f"fact pattern mismatch: missing {missing}, unknown {extra}")
        env: dict[str, Any] = dict(facts)
        for name, const in self.constants.items():
            env[name] = const["value"]
        for constraint, check in self._constraint_fns:
            if not check(env):
                raise RulesError(f"fact pattern violates model constraint {render_sexpr(constraint)}")
        for name, fact in self.facts.items():
            domain = fact.get("domain")
            if domain and not (domain["min"] <= env[name] <= domain["max"]):
                raise RulesError(f"fact {name}={env[name]} outside its domain")
        for name, function in self._compiled:
            env[name] = function(env)
        return env

    def _evaluate_v2(self, facts: dict[str, Any]) -> dict[str, Any]:
        missing = sorted(set(self.inputs) - set(facts))
        extra = sorted(set(facts) - set(self.inputs))
        if missing or extra:
            raise RulesError(f"fact pattern mismatch: missing {missing}, unknown {extra}")
        lowered = {name: parse_value(self.types[name], facts[name], f"fact {name}") for name in self.inputs}
        return self._eval_lowered(lowered)

    def _eval_lowered(self, inputs: dict[str, Any], overrides: dict[str, Any] | None = None) -> dict[str, Any]:
        """evaluate() over lowered input values; `overrides` fixes a rule's value (the exception toggle)."""
        env: dict[str, Any] = {}
        for name in self.inputs:
            env[name] = inputs[name]
            bounds = self.domain_bounds(name)
            if bounds and not (bounds[0] <= env[name] <= bounds[1]):
                raise RulesError(f"fact {name}={render_value(self.types[name], env[name])!r} outside its domain")
        env.update(self.const_values)
        for index, (_, low) in enumerate(self.constraint_lows, start=1):
            if low.ev(env) is not True:
                raise RulesError(f"fact pattern violates model constraint {index}")
        for name in self.order:
            env[name] = overrides[name] if overrides and name in overrides else self.low[name].ev(env)
        return env

    def eval_expr(self, text: str, facts: dict[str, Any], owner: str = "expr") -> Any:
        """Type-check, lower, and evaluate an ad hoc expression against a fact pattern."""
        lowerer = Lowerer(self, owner, self._resolve)
        low = lowerer.lower(parse_sexpr(text))
        return low.ev(self.evaluate(facts))

    def evaluate_interpreted(self, facts: dict[str, Any]) -> dict[str, Any]:
        """Reference evaluator: walks the s-expressions (used to cross-check `evaluate`)."""
        if self.v2:
            return self._evaluate_v2(facts)
        env: dict[str, Any] = dict(facts)
        for name, const in self.constants.items():
            env[name] = const["value"]
        for name in self.order:
            env[name] = eval_sexpr(self.exprs[name], env)
        return env

    # -- traceability ------------------------------------------------------

    @staticmethod
    def lineal(a: str, b: str) -> bool:
        """Same provision, or one is an ancestor of the other."""
        return a == b or a.startswith(b + "/") or b.startswith(a + "/")

    def related(self, a: str, b: str) -> bool:
        """Lineal, or siblings in one enumerated list below the section level."""
        if self.lineal(a, b):
            return True
        parent = self.provisions.get(a, {}).get("parent")
        return parent is not None and parent != self.base and parent == self.provisions.get(
            b, {}
        ).get("parent")

    def trace(self) -> dict[str, Any]:
        problems: list[str] = []
        anchored = []
        for table_name, table in (
            ("fact", self.facts),
            ("predicate", self.predicates),
            ("choice", self.choices),
            ("exception", {entry["name"]: entry for entry in self.exceptions}),
        ):
            for name, entry in table.items():
                provision = entry.get("provision")
                if provision is None:
                    if table_name != "fact":
                        problems.append(f"predicate {name} has no provision")
                    continue
                full = self.pid(provision)
                if full not in self.provisions:
                    problems.append(f"{table_name} {name} cites missing provision {provision}")
                    continue
                anchor = entry.get("anchor", "")
                if not anchor:
                    problems.append(f"{table_name} {name} has no anchor quote")
                elif anchor not in self.provision_text(full):
                    problems.append(f"{table_name} {name}: anchor not found in {provision}: {anchor!r}")
                else:
                    anchored.append(name)

        # Numeric literals must be quantities the lifter found in that provision.
        quantities: dict[str, list[dict[str, Any]]] = {}
        for quantity in self.lifted["quantities"]:
            quantities.setdefault(quantity["provision"], []).append(quantity)
        literal_checks = 0
        provenance: list[dict[str, Any]] = []
        if self.v2:
            literal_checks, provenance = self._typed_literal_gate(quantities, problems)
        for name, pred in ({} if self.v2 else self.predicates).items():
            full = self.pid(pred["provision"])
            expr = self.exprs[name]
            available = quantities.get(full, [])
            for literal in int_literals(expr):
                if literal == 0 or (literal == 1 and pred["sort"] == "Bool"):
                    continue
                if not any(q["value"] == literal for q in available):
                    problems.append(
                        f"predicate {name}: literal {literal} is not a quantity stated in {pred['provision']}"
                    )
                literal_checks += 1
            for comparator, literal in literal_comparisons(expr):
                matches = [q for q in available if q["value"] == literal]
                if matches and not any(q["comparator"] == comparator for q in matches):
                    stated = sorted({q["comparator"] for q in matches})
                    problems.append(
                        f"predicate {name}: compares with {comparator} {literal}, "
                        f"but {pred['provision']} states {stated} {literal}"
                    )

        # Every dependency between provisions must be justified by the text.
        cross = {}
        for ref in self.lifted["cross_references"]:
            for target in ref["targets"]:
                cross.setdefault(ref["from"], set()).add(target)
        term_defs = {entry["provision"]: entry["term"] for entry in self.lifted["definitions"]}
        term_uses = {entry["term"]: set(entry["provisions"]) for entry in self.lifted["term_uses"]}
        edges = []
        for name, pred in self.predicates.items():
            src = self.pid(pred["provision"])
            for dep in sorted(self.deps(name)):
                if dep not in self.predicates:
                    continue
                dst = self.pid(self.predicates[dep]["provision"])
                justification = None
                if self.related(src, dst):
                    justification = "structure"
                else:
                    for origin, targets in cross.items():
                        if self.lineal(origin, src) and any(
                            target == dst or dst.startswith(target + "/") or target.startswith(dst + "/")
                            for target in targets
                        ):
                            justification = f"cross-reference from {self.short(origin)}"
                            break
                if justification is None:
                    for def_provision, term in term_defs.items():
                        if self.related(def_provision, dst) and any(
                            self.related(use, src) for use in term_uses.get(term, set())
                        ):
                            justification = f'defined term "{term}"'
                            break
                if justification is None:
                    declared = pred.get("justify", {}).get(dep)
                    if declared:
                        justification = f"declared: {declared}"
                if justification is None:
                    problems.append(
                        f"predicate {name} ({pred['provision']}) uses {dep} "
                        f"({self.predicates[dep]['provision']}) with no textual justification"
                    )
                edges.append(
                    {
                        "from": name,
                        "to": dep,
                        "from_provision": pred["provision"],
                        "to_provision": self.predicates[dep]["provision"],
                        "justification": justification,
                    }
                )

        # Every cross-reference leaving a modeled provision is consumed or scoped out.
        modeled = {self.pid(pred["provision"]) for pred in self.predicates.values()}
        out_of_scope = {
            (self.pid(item["from"]), self.pid(item["target"])): item["reason"]
            for item in self.data.get("out_of_scope_refs", [])
        }
        consumed_refs = []
        for ref in self.lifted["cross_references"]:
            if ref["scope"] != "internal" or not any(
                ref["from"] == item or ref["from"].startswith(item + "/") for item in modeled
            ):
                continue
            for target in ref["targets"]:
                consumed = any(
                    edge
                    for edge in edges
                    if self.related(self.pid(edge["from_provision"]), ref["from"])
                    and (
                        self.pid(edge["to_provision"]) == target
                        or self.pid(edge["to_provision"]).startswith(target + "/")
                        or target.startswith(self.pid(edge["to_provision"]) + "/")
                    )
                )
                # A reference to an offense subsection is consumed by the fact
                # that selects that offense.
                fact_consumed = any(
                    fact.get("provision")
                    and (
                        self.pid(fact["provision"]) == target
                        or self.pid(fact["provision"]).startswith(target + "/")
                    )
                    for fact in self.facts.values()
                )
                status = "consumed" if consumed or fact_consumed else None
                if status is None and (ref["from"], target) in out_of_scope:
                    status = "out of scope: " + out_of_scope[(ref["from"], target)]
                if status is None:
                    problems.append(
                        f"cross-reference {self.short(ref['from'])} -> {self.short(target)} "
                        f"({ref['raw']!r}) is neither modeled nor declared out of scope"
                    )
                consumed_refs.append(
                    {
                        "from": self.short(ref["from"]),
                        "target": self.short(target),
                        "raw": ref["raw"],
                        "status": status,
                    }
                )
        structural = self._structural_gates(problems)
        return {
            "problems": problems,
            "structural": structural,
            "anchored": len(anchored),
            "literal_checks": literal_checks,
            "literal_provenance": provenance,
            "edges": edges,
            "references": consumed_refs,
        }

    def _typed_literal_gate(
        self, quantities: dict[str, list[dict[str, Any]]], problems: list[str]
    ) -> tuple[int, list[dict[str, Any]]]:
        """v2 literal gate: every literal is a stated quantity, in the unit the text states it.

        The stated quantities are the lifter's plus the checked sidecar's. Returns the
        number of literal checks and, per predicate and literal, the quantities it rests on.
        """
        sidecar: dict[str, list[tuple[tuple[Any, ...], dict[str, Any]]]] = {}
        for entry in (self.sidecar or {}).get("entries", []):
            sidecar.setdefault(entry["provision"], []).append((entry["key"], entry["origin"]))
        checks = 0
        provenance: list[dict[str, Any]] = []
        for name, pred in self.predicates.items():
            provision = pred["provision"]
            full = self.pid(provision)
            stated: list[tuple[tuple[Any, ...], dict[str, Any]]] = [
                (key, {"from": "lifter", "raw": quantity.get("raw", ""), "comparator": quantity.get("comparator")})
                for quantity in quantities.get(full, [])
                if (key := quantity_key(quantity))
            ] + sidecar.get(full, [])
            available = [key for key, _ in stated]
            lowerer = self.lowerers[name]
            used: dict[tuple[str, str | None, Any], set[str]] = {}
            for kind, unit, value in lowerer.literals:
                if isinstance(value, Fraction) and value == 0:
                    continue
                if kind == "count" and value == 1 and self.types[name] == "Bool":
                    continue
                checks += 1
                if any(q[:3] == (kind, unit, value) for q in available):
                    used.setdefault((kind, unit, value), set())
                    continue
                shown = show_literal(kind, unit, value)
                other = [q for q in available if q[2] == value]
                if other:
                    named = ", ".join(f"{q[4]!r} ({describe_quantity(q)})" for q in other)
                    problems.append(
                        f"predicate {name}: literal {shown} has the wrong unit: {provision} states {named}; "
                        f"write it as {suggest_literal(other[0])}"
                    )
                else:
                    problems.append(f"predicate {name}: literal {shown} is not a quantity stated in {provision}")
            for comparator, (kind, unit, value) in lowerer.comparisons:
                matches = [q for q in available if q[:3] == (kind, unit, value)]
                if matches and not any(q[3] == comparator for q in matches):
                    named = sorted({q[3] or "no comparator" for q in matches})
                    problems.append(
                        f"predicate {name}: compares with {comparator} {show_literal(kind, unit, value)}, "
                        f"but {provision} states {named} {show_literal(kind, unit, value)}"
                    )
                if (kind, unit, value) in used:
                    used[(kind, unit, value)].add(comparator)
            for literal, comparators in used.items():
                grounds = [
                    origin
                    for key, origin in stated
                    if key[:3] == literal and (not comparators or key[3] in comparators)
                ]
                record: dict[str, Any] = {
                    "predicate": name,
                    "provision": provision,
                    "literal": show_literal(*literal),
                }
                if comparators:
                    record["comparators"] = sorted(comparators)
                record["grounds"] = grounds
                record["sidecar_only"] = bool(grounds) and all(g["from"] == "sidecar" for g in grounds)
                provenance.append(record)
        return checks, provenance

    def _structural_gates(self, problems: list[str]) -> dict[str, int]:
        """Exceptions reach every outcome they qualify; choices and parameters are used; time limits read time.

        Whether an exception can change each outcome it qualifies (and whether a rule is
        vacuous or blind to a fact it is about) needs the solver: `semantic_gates`.
        """
        direct = {name: typed_symbols(self.exprs[name], self.lists) for name in self.predicates}
        # (a) An exception reaches every predicate it qualifies (directly or through other
        # rules; `semantic_gates` then requires it to be able to change each one), and a
        # predicate that references the helper directly is listed or lies on the route
        # from a listed predicate to the helper.
        for exception in self.exceptions:
            label = exception["name"]
            helper = exception.get("helper")
            qualifies = exception.get("qualifies", [])
            if helper not in self.predicates and helper not in self.inputs:
                problems.append(f"exception {label}: helper {helper!r} is not a predicate, fact, or choice")
                continue
            if self.types[helper] != "Bool":
                problems.append(f"exception {label}: helper {helper} is {self.types[helper]}, not Bool")
                continue
            if not qualifies:
                problems.append(f"exception {label} qualifies no predicate")
            routes: set[str] = set()
            for target in qualifies:
                if target not in self.predicates:
                    problems.append(f"exception {label} qualifies unknown predicate {target}")
                    continue
                _, reached = self.closure({target})
                if helper not in reached or target == helper:
                    problems.append(
                        f"predicate {target} is qualified by exception {label} but never reaches its helper {helper}"
                    )
                routes |= reached
            for target, used in sorted(direct.items()):
                if helper in used and target not in qualifies and target != helper and target not in routes:
                    problems.append(
                        f"predicate {target} references exception {label} (helper {helper}) "
                        "but the exception does not list it in `qualifies`"
                    )
        # (b) Every open choice and every parameter is used, or scoped out with a reason.
        used_by_rules = set().union(*direct.values()) if direct else set()
        used_by_any = used_by_rules | set().union(
            *(typed_symbols(self.exprs[name], self.lists) for name in self.implementations)
        )
        for table, kind, users in ((self.choices, "choice", used_by_rules), (self.constants, "parameter", used_by_any)):
            for name, entry in table.items():
                reason = entry.get("out_of_scope")
                if name not in users and not reason:
                    problems.append(
                        f"{kind} {name} is used by no predicate and has no `out_of_scope` reason "
                        "(an unused choice silently settles the question it leaves open)"
                    )
                elif name in users and reason:
                    problems.append(f"{kind} {name} is used by a predicate but also declared out of scope")
        reached = set().union(*self.needs.values()) if self.needs else set()
        for name, gap in self.gaps.items():
            if name not in reached and not gap.get("out_of_scope"):
                problems.append(f"gap {name} is declared but no rule needs it")
        # (c) A rule that decides whether a time limit is met (`deadline_met`) reads a Date
        # or Duration input and orders time values; a duty owed under a time limit checked
        # elsewhere (`time_limited`) names that rule, which must do the same.
        met = limited = 0
        for name, pred in self.predicates.items():
            if pred.get("deadline_met"):
                met += 1
                for issue in self.time_limit_issues(name):
                    problems.append(f"predicate {name} is marked deadline_met but {issue}")
            companion = pred.get("time_limited")
            if companion is None:
                continue
            limited += 1
            if companion not in self.predicates or companion == name:
                problems.append(
                    f"predicate {name} is time_limited by {companion!r}, which is not another predicate"
                )
                continue
            for issue in self.time_limit_issues(companion):
                problems.append(f"predicate {name} is time_limited by {companion}, but {companion} {issue}")
        return {
            "exceptions": len(self.exceptions),
            "choices": len(self.choices),
            "gaps": len(self.gaps),
            "deadline_met": met,
            "time_limited": limited,
            "partial_rules": sum(1 for name in self.predicates if self.needs.get(name)),
        }

    def time_limit_issues(self, name: str) -> list[str]:
        """Why `name` cannot be the rule that checks a time limit ([] when it can)."""
        issues = []
        if self.types[name] != "Bool":
            issues.append(f"is {self.types[name]}, not Bool")
        _, reached = self.closure({name})
        if not any(item in self.inputs and is_time(self.types[item]) for item in reached):
            issues.append("reads no Date or Duration input")
        if not any(self.lowerers[item].time_comparisons for item in reached if item in self.lowerers):
            issues.append("compares no Date or Duration with a limit")
        return issues

    # -- SMT-LIB emission --------------------------------------------------

    def closure(self, roots: set[str]) -> tuple[list[str], set[str]]:
        needed: set[str] = set()
        stack = list(roots)
        while stack:
            name = stack.pop()
            if name in needed:
                continue
            needed.add(name)
            if name in self.exprs:
                stack.extend(self.deps(name))
        return [name for name in self.order if name in needed], needed

    def emit_obligation(self, obligation: dict[str, Any]) -> str:
        copies = obligation.get("copies") or [""]
        goal = parse_sexpr(obligation["assert"])
        lines = [
            f"; {obligation['id']} for {self.data['id']} ({obligation['expected']}).",
            ";",
            f"; Generated by `python3 scripts/rules_ir.py {self.path.relative_to(ROOT)}`; do not edit.",
            f"; Source: {self.lifted['section']['citation']}, {self.lifted['source']['edition']}",
            f"; (current through {self.lifted['source']['current_through']}), lifted by scripts/uscode_lift.py.",
            ";",
        ]
        for line in wrap(obligation["question"], 76):
            lines.append(f"; {line}")
        lines.append(";")
        lines.append("; Provisions:")
        for provision in obligation["provisions"]:
            node = self.provisions[self.pid(provision)]
            lines.append(f"; - {node['citation']}")
        lines.append(f"(set-logic {obligation.get('logic', 'QF_LIA')})")

        roots = {symbol for symbol in symbols(goal)}
        base_roots = set()
        for root in roots:
            for prefix in copies:
                if prefix and root.startswith(prefix):
                    base_roots.add(root[len(prefix):])
                    break
            else:
                base_roots.add(root)
        ordered, needed = self.closure(base_roots)
        constraint_symbols = set()
        for constraint in self.constraints:
            constraint_symbols |= symbols(constraint)
        fact_names = [name for name in self.facts if name in needed or name in constraint_symbols]
        for prefix in copies:
            mapping = {
                name: prefix + name
                for name in list(self.facts) + list(self.predicates) + list(self.implementations)
            }
            for name in fact_names:
                lines.append(f"(declare-const {prefix}{name} {self.facts[name]['sort']})")
            for name in fact_names:
                domain = self.facts[name].get("domain")
                if domain:
                    lines.append(
                        f"(assert (and (<= {domain['min']} {prefix}{name}) "
                        f"(<= {prefix}{name} {domain['max']})))"
                    )
            for constraint in self.constraints:
                lines.append(f"(assert {render_sexpr(rename(constraint, mapping))})")
            for name in [n for n in self.constants if n in needed]:
                if prefix == copies[0]:
                    const = self.constants[name]
                    lines.append(f"(define-fun {name} () {const['sort']} {render_sexpr(const['value'])})")
            for name in ordered:
                if name in self.exprs:
                    sort = self.sort_of(name)
                    expr = rename(self.exprs[name], mapping)
                    if sort == "Int" and has_case_split(expr):
                        decls, clauses = lift_int(expr, prefix + name, [])
                        lines.append(f"(declare-const {prefix}{name} Int)")
                        for decl in decls:
                            lines.append(f"(declare-const {decl} Int)")
                        for clause in clauses:
                            lines.append(f"(assert {render_sexpr(clause)})")
                    else:
                        lines.append(f"(define-fun {prefix}{name} () {sort} {render_sexpr(expr)})")
        lines.append(f"(assert {render_sexpr(goal)})")
        lines.append("(check-sat)")
        return "\n".join(lines) + "\n"

    # -- SMT-LIB emission (v2) -----------------------------------------------

    def display_path(self) -> str:
        return str(self.path.relative_to(ROOT)) if self.path.is_relative_to(ROOT) else self.path.name

    def header_v2(self, ident: str, expected: str, question: str, provisions: list[str], note: str = "") -> list[str]:
        lifted = self.lifted
        lines = [
            f"; {ident} for {self.data['id']} ({expected}).",
            ";",
            f"; Generated by `python3 scripts/rules_ir.py {self.display_path()}`; do not edit.",
            f"; Source: {lifted['section']['citation']}, {lifted['source']['edition']}",
            f"; (current through {lifted['source']['current_through']}); lift: {lifted.get('generated_by', 'scripts/uscode_lift.py')}.",
            ";",
        ]
        for line in wrap(question, 76):
            lines.append(f"; {line}")
        if note:
            lines.append(";")
            for line in wrap(note, 76):
                lines.append(f"; {line}")
        lines.append(";")
        lines.append("; Provisions:")
        for provision in provisions:
            node = self.provisions[self.pid(provision)]
            lines.append(f"; - {node['citation']}")
        lines.append("(set-logic QF_LIA)")
        return lines

    def smt_value(self, type_: str, value: Any) -> str:
        if type_ == "Bool":
            return "true" if value else "false"
        return render_sexpr(value)

    # Pinned inputs are emitted as `(declare-const x)` + `(assert (= x v))`. Measured on
    # the debug build (2026-11-26): defining them with `define-fun` instead made the
    # 6314 audit obligation take 96 s instead of 0.0 s, with no gain elsewhere.
    PIN_AS_DEFINITION = False

    def body_v2(
        self,
        copies: list[str],
        roots: set[str],
        pins: dict[str, dict[str, Any]],
        shared: set[str] | frozenset[str] = frozenset(),
        overrides: dict[str, dict[str, bool]] | None = None,
    ) -> list[str]:
        """Declarations and definitions for each copy, for the closure of `roots`.

        Inputs in `shared` are one constant for all copies (declared once, unprefixed).
        `overrides[prefix][rule]` defines that copy's rule as a Bool constant instead of
        its expression (the semantic gates' exception toggle).
        """
        overrides = overrides or {}
        ordered, needed = self.closure(roots)
        constraint_symbols: set[str] = set()
        for constraint in self.constraints:
            constraint_symbols |= typed_symbols(constraint, self.lists)
        pinned = set().union(*(set(item) for item in pins.values())) if pins else set()
        input_names = [
            name for name in self.inputs if name in needed or name in constraint_symbols or name in pinned
        ]
        rules = [name for name in ordered if name in self.exprs]
        aux_owners = [lowerer for lowerer, _ in self.constraint_lows] + [self.lowerers[name] for name in self.order]
        lines: list[str] = []
        for prefix in copies:
            mapping = {name: prefix + name for name in list(self.inputs) + list(self.exprs) if name not in shared}
            mapping.update({f"{name}__known": f"{prefix}{name}__known" for name in self.exprs})
            for lowerer in aux_owners:
                mapping.update({aux: prefix + aux for aux in lowerer.aux})
            pinned_here = pins.get(prefix, {})
            own_inputs = [name for name in input_names if name not in shared or prefix == copies[0]]
            for name in own_inputs:
                sort = "Bool" if self.types[name] == "Bool" else "Int"
                if name in pinned_here and self.PIN_AS_DEFINITION:
                    # A pinned input is a defined constant, so preprocessing folds it.
                    value = self.smt_value(self.types[name], pinned_here[name])
                    lines.append(f"(define-fun {prefix}{name} () {sort} {value})")
                else:
                    lines.append(f"(declare-const {mapping.get(name, name)} {sort})")
            for name in own_inputs:
                bounds = self.domain_bounds(name)
                if bounds:
                    symbol = mapping.get(name, name)
                    lines.append(f"(assert (<= {render_sexpr(bounds[0])} {symbol}))")
                    lines.append(f"(assert (<= {symbol} {render_sexpr(bounds[1])}))")
            if not self.PIN_AS_DEFINITION:
                for name, value in pinned_here.items():
                    if name in shared and prefix != copies[0]:
                        continue
                    symbol = mapping.get(name, name)
                    lines.append(f"(assert (= {symbol} {self.smt_value(self.types[name], value)}))")
            for lowerer, low in self.constraint_lows:
                for aux in lowerer.aux:
                    lines.append(f"(declare-const {mapping[aux]} Int)")
                for clause in lowerer.clauses:
                    lines += assert_lines(clause, mapping)
                lines += assert_lines(low.val, mapping)
            if prefix == copies[0]:
                for name in self.constants:
                    if name in needed:
                        sort = "Bool" if self.types[name] == "Bool" else "Int"
                        value = self.smt_value(self.types[name], self.const_values[name])
                        lines.append(f"(define-fun {name} () {sort} {value})")
            for name in rules:
                lowerer, low = self.lowerers[name], self.low[name]
                if name in overrides.get(prefix, {}):
                    value = "true" if overrides[prefix][name] else "false"
                    if self.needs[name]:
                        lines.append(f"(define-fun {prefix}{name}__known () Bool true)")
                    lines.append(f"(define-fun {prefix}{name} () Bool {value})")
                    continue
                for aux in lowerer.aux:
                    lines.append(f"(declare-const {mapping[aux]} Int)")
                for clause in lowerer.clauses:
                    lines += assert_lines(clause, mapping)
                sort = "Bool" if low.type == "Bool" else "Int"
                if self.needs[name]:
                    lines.append(
                        f"(define-fun {prefix}{name}__known () Bool {render_sexpr(rename(low.known, mapping))})"
                    )
                lines.append(f"(define-fun {prefix}{name} () {sort} {render_sexpr(rename(low.val, mapping))})")
        return lines

    def _copy_resolver(self, copies: list[str]) -> Callable[[str], Low]:
        def resolve(symbol: str) -> Low:
            if symbol in self.constants:
                return self._resolve(symbol)
            prefix, base = "", symbol
            for candidate in copies:
                if candidate and symbol.startswith(candidate) and symbol[len(candidate):] in self.types:
                    prefix, base = candidate, symbol[len(candidate):]
                    break
            low = self._resolve(base)
            known = low.known if low.known is True else f"{prefix}{base}__known"
            return Low(low.type, prefix + base, lambda env, n=base: env[n], known=known, iv=low.iv)

        return resolve

    def emit_obligation_v2(self, obligation: dict[str, Any]) -> list[dict[str, str]]:
        """One file for a complete goal; a definite/possible pair for a goal that can be unknown."""
        copies = obligation.get("copies") or [""]
        given = obligation.get("given", {})
        if given and copies != [""]:
            raise RulesError(f"{obligation['id']}: `given` and `copies` cannot be combined")
        pins = {"": {name: parse_value(self.types[name], raw, f"{obligation['id']} given {name}") for name, raw in given.items()}}
        unknown_given = sorted(set(given) - set(self.inputs))
        if unknown_given:
            raise RulesError(f"{obligation['id']}: `given` names non-inputs {unknown_given}")
        lowerer = Lowerer(self, "goal", self._copy_resolver(copies))
        goal = lowerer.lower(parse_sexpr(obligation["assert"]))
        lowerer.expect(goal, "Bool", f"the goal of {obligation['id']}")
        roots: set[str] = set()
        for symbol in typed_symbols(parse_sexpr(obligation["assert"]), self.lists):
            for candidate in copies:
                if candidate and symbol.startswith(candidate) and symbol[len(candidate):] in self.types:
                    roots.add(symbol[len(candidate):])
                    break
            else:
                roots.add(symbol)
        roots |= set(given)
        body = self.body_v2(copies, roots, pins)
        goal_lines = [f"(declare-const {aux} Int)" for aux in lowerer.aux]
        goal_lines += [line for clause in lowerer.clauses for line in assert_lines(clause)]
        expected = obligation["expected"]
        if goal.known is True:
            if expected not in ("sat", "unsat"):
                raise RulesError(f"{obligation['id']}: a complete goal is sat or unsat, not {expected!r}")
            modes = [("", expected, goal.val, "")]
        else:
            if expected not in ("sat", "unsat", "unknown"):
                raise RulesError(f"{obligation['id']}: expected must be sat, unsat, or unknown")
            definite_expected = "sat" if expected == "sat" else "unsat"
            possible_expected = "unsat" if expected == "unsat" else "sat"
            modes = [
                (
                    ".definite",
                    definite_expected,
                    ["and", goal.known, goal.val],
                    "Three-valued: this file asserts the goal is DEFINITELY true (known and true). "
                    "sat here is a definite yes.",
                ),
                (
                    ".possible",
                    possible_expected,
                    ["or", ["not", goal.known], goal.val],
                    "Three-valued: this file asserts the goal is POSSIBLY true (unknown or true). "
                    "unsat here is a definite no; definite-unsat with possible-sat is unknown.",
                ),
            ]
        files = []
        for suffix, file_expected, assertion, note in modes:
            lines = self.header_v2(
                obligation["id"] + suffix, file_expected, obligation["question"], obligation["provisions"], note
            )
            lines += body + goal_lines
            lines += assert_lines(assertion)  # one assert per top-level conjunct
            lines.append("(check-sat)")
            files.append(
                {
                    "smt2": f"smt2/{obligation['id']}{suffix}.smt2",
                    "expected": file_expected,
                    "text": "\n".join(lines) + "\n",
                }
            )
        return files

    # -- semantic gates (decided by a witness or by the solver) ---------------

    GATE_POOL_SAMPLES = 64
    GATE_ALTERNATIVES = 24

    def gate_pool(self) -> list[dict[str, Any]]:
        """Lowered input patterns the witness search starts from: the recorded cases, then seeded samples."""
        pool: list[dict[str, Any]] = []
        seen: set[tuple[Any, ...]] = set()

        def add(inputs: dict[str, Any]) -> None:
            key = tuple(inputs[name] for name in self.inputs)
            if key in seen:
                return
            try:
                self._eval_lowered(inputs)
            except RulesError:
                return
            seen.add(key)
            pool.append(inputs)

        for case in self.data.get("cases", []):
            facts = case["facts"]
            if set(facts) == set(self.inputs):
                add({name: parse_value(self.types[name], facts[name], f"case {case['id']}") for name in self.inputs})
        rng = random.Random(f"semantic-gates:{self.data['id']}")
        for _ in range(4 * self.GATE_POOL_SAMPLES):
            if len(pool) >= self.GATE_POOL_SAMPLES + len(self.data.get("cases", [])):
                break
            facts = self.sample_facts(rng)
            add({name: parse_value(self.types[name], facts[name], "sample") for name in self.inputs})
        return pool

    def gate_alternatives(self, name: str, pool: list[dict[str, Any]], current: Any) -> list[Any]:
        """Other values of one input to try, holding the rest of a pattern fixed."""
        if self.types[name] == "Bool":
            return [not current]
        values: list[Any] = []
        bounds = self.domain_bounds(name)
        candidates = [current - 1, current + 1] + ([bounds[0], bounds[1]] if bounds else [])
        candidates += [inputs[name] for inputs in pool]
        for value in candidates:
            if value != current and value not in values:
                values.append(value)
            if len(values) >= self.GATE_ALTERNATIVES:
                break
        return values

    @staticmethod
    def same_value(a: Any, b: Any) -> bool:
        """Equal as three-valued results (unknown equals only unknown)."""
        return (a is UNKNOWN) == (b is UNKNOWN) and (a is UNKNOWN or a == b)

    def differs(self, name: str, a: str, b: str) -> SExpr:
        """SMT: rule `name` has a different three-valued result in copies `a` and `b`."""
        if not self.needs[name]:
            return ["not", ["=", a + name, b + name]]
        ka, kb = f"{a}{name}__known", f"{b}{name}__known"
        return ["or", ["not", ["=", ka, kb]], ["and", ka, kb, ["not", ["=", a + name, b + name]]]]

    def gate_obligation(
        self,
        ident: str,
        expected: str,
        question: str,
        target: str,
        vary: str | None = None,
        toggle: str | None = None,
        witness: tuple[dict[str, Any], dict[str, Any]] | None = None,
    ) -> dict[str, str]:
        """Two copies a_/b_ of the model. With `vary`, every other input is shared; with
        `toggle`, every input is shared and the toggled rule is true in a_ and false in b_.
        With neither, the copies are independent. Asserts that `target` differs.

        With a `witness` (the inputs of a_ and of b_ that evaluate() found), the inputs are
        pinned to it: the file is then `sat` exactly when the SMT definitions agree with
        evaluate() that the value differs there (fast to decide, and still checked)."""
        copies = ["a_", "b_"]
        pins: dict[str, dict[str, Any]] = {}
        if witness:
            question += " Inputs pinned to the witness evaluate() found."
        roots = {target} | ({vary} if vary else set())
        if vary is None and toggle is None:
            shared: set[str] = set()
        else:
            shared = set(self.inputs) - {vary} if vary else set(self.inputs)
        overrides = {"a_": {toggle: True}, "b_": {toggle: False}} if toggle else None
        provision = self.predicates[target]["provision"]
        lines = self.header_v2(ident, expected, question, [provision])
        if witness:
            _, reached = self.closure(roots)
            for constraint in self.constraints:
                reached |= typed_symbols(constraint, self.lists)
            pins = {
                prefix: {name: value for name, value in inputs.items() if name in reached and not (prefix == "b_" and name in shared)}
                for prefix, inputs in (("a_", witness[0]), ("b_", witness[1]))
            }
        lines += self.body_v2(copies, roots, pins, shared=shared, overrides=overrides)
        lines += assert_lines(self.differs(target, "a_", "b_"))
        lines.append("(check-sat)")
        return {"smt2": f"smt2/{ident}.smt2", "expected": expected, "text": "\n".join(lines) + "\n"}

    def semantic_gates(self, solver: "Solver | None" = None) -> dict[str, Any]:
        """Gates that ask whether a value can change, decided by a witness or by the solver.

        - vacuity: a predicate not declared `constant` must take two different values
          (three-valued: unknown counts as a value) on some pair of inputs; one declared
          `constant` must not (its obligation is `unsat`).
        - depends_on: each listed input must be reached and, with every other input held
          fixed, be able to change the predicate (error otherwise).
        - input sensitivity: the same question for each input the expression references
          directly; a negative answer is a warning, or an error when the input has a `role`.
        - exception effect: holding every input fixed, toggling the exception's helper
          must change each predicate it qualifies, for some input.

        A witness is a pair of input patterns that evaluate() shows to differ, which proves
        the value can change. That a value can NOT change is only ever concluded from the
        solver (`unsat` with checked evidence); with no witness and no solver a check is
        undecided, which fails an error-level gate. Every gate's obligation is emitted as
        `smt2/gate-*.smt2` (pinned to the witness when there is one), so the cargo test
        decides each one again.
        """
        problems: list[str] = []
        warnings: list[str] = []
        files: list[dict[str, str]] = []
        records: list[dict[str, Any]] = []
        if not self.v2:
            return {"problems": problems, "warnings": warnings, "files": files, "records": records}
        pool = self.gate_pool()
        envs = [self._eval_lowered(inputs) for inputs in pool]

        def settle(ident: str, question: str, target: str, witness: Any, strict: bool = True, **how: Any) -> str:
            """'sat' (the value can change), 'unsat' (it cannot), or 'undecided: why'.

            Emitted: a strict gate's obligation pinned to its witness, and every obligation the
            solver decided, with the solver's verdict. A warning-level check settled by a
            witness is only recorded (its pinned file would add solve time and gate nothing).
            """
            if witness is not None:
                if strict:
                    files.append(self.gate_obligation(ident, "sat", question, target, witness=witness, **how))
                return "sat"
            if solver is None:
                return "undecided: no witness among the sampled patterns and no solver (set AXEYUM_RULES_CHECK)"
            verdict = solver.decide(self.gate_obligation(ident, "sat", question, target, **how)["text"])
            if verdict in ("sat", "unsat"):
                files.append(self.gate_obligation(ident, verdict, question, target, **how))
            return verdict

        def vary_witness(target: str, name: str) -> tuple[dict[str, Any], dict[str, Any]] | None:
            for inputs, env in zip(pool, envs):
                for value in self.gate_alternatives(name, pool, inputs[name]):
                    changed = {**inputs, name: value}
                    try:
                        other = self._eval_lowered(changed)
                    except RulesError:
                        continue
                    if not self.same_value(env[target], other[target]):
                        return inputs, changed
            return None

        def toggle_witness(target: str, helper: str) -> tuple[dict[str, Any], dict[str, Any]] | None:
            for inputs in pool:
                on = self._eval_lowered(inputs, {helper: True})[target]
                off = self._eval_lowered(inputs, {helper: False})[target]
                if not self.same_value(on, off):
                    return inputs, inputs
            return None

        def record(gate: str, witness: Any, verdict: str, **what: Any) -> None:
            records.append({"gate": gate, **what, "by": "witness" if witness is not None else "solver", "verdict": verdict})

        for name, pred in self.predicates.items():
            constant = pred.get("constant")
            first = next(
                ((pool[0], pool[index]) for index, env in enumerate(envs) if not self.same_value(envs[0][name], env[name])),
                None,
            )
            if constant is not None:
                if not isinstance(constant, str) or not constant.strip():
                    problems.append(f"predicate {name}: `constant` is the reason the value never changes (a string)")
                    continue
                item = self.gate_obligation(
                    f"gate-constant-{name}", "unsat",
                    f"Declared constant ({constant}): no two inputs give {name} different values.", name,
                )
                files.append(item)  # expected unsat; a varying rule fails compilation below
                if first is not None:
                    verdict = "sat"
                elif solver is not None:
                    verdict = solver.decide(item["text"])
                else:
                    verdict = "undecided: no solver"
                if verdict == "sat":
                    problems.append(f"predicate {name} is declared constant but takes different values on two inputs")
                records.append({"gate": "constant", "predicate": name, "reason": constant, "verdict": verdict})
                continue
            verdict = settle(
                f"gate-vacuity-{name}",
                f"Vacuity gate: some two inputs give {name} different values (else it is vacuous).",
                name, first,
            )
            record("vacuity", first, verdict, predicate=name)
            if verdict == "unsat":
                problems.append(
                    f"predicate {name} is vacuous: no input changes its value (solver: unsat); "
                    "fix the rule or declare `constant` with the reason"
                )
            elif verdict != "sat":
                problems.append(f"predicate {name}: vacuity gate {verdict}")
            # Each input the predicate is about (depends_on) or references must be able to matter.
            _, reached = self.closure({name})
            declared = list(pred.get("depends_on", []))
            for item_name in declared:
                if item_name not in self.inputs:
                    problems.append(f"predicate {name}: depends_on names {item_name!r}, which is not a fact or choice")
                elif item_name not in reached:
                    problems.append(
                        f"predicate {name} is blind to {item_name}: it depends_on {item_name} but never reads it"
                    )
            if verdict != "sat":
                continue  # nothing changes it; the vacuity problem says so once
            read = sorted(item for item in reached if item in self.inputs)  # directly or through its rules
            checked = [x for x in declared if x in reached and x in self.inputs] + [x for x in read if x not in declared]
            for item_name in checked:
                role = self.inputs[item_name].get("role")
                why = (
                    "it depends_on it" if item_name in declared
                    else f"role {role!r}" if role
                    else "a choice that cannot matter is unused" if item_name in self.choices
                    else ""
                )
                witness = vary_witness(name, item_name)
                verdict = settle(
                    f"gate-input-{name}-{item_name}",
                    f"Input-sensitivity gate: with every other input held fixed, changing {item_name} changes {name}.",
                    name, witness, strict=bool(why), vary=item_name,
                )
                record("input", witness, verdict, predicate=name, input=item_name)
                if verdict == "sat":
                    continue
                if verdict == "unsat":
                    message = f"predicate {name} reads {item_name}, but no change to {item_name} alone changes its value"
                else:
                    message = f"predicate {name}: sensitivity to {item_name} {verdict}"
                (problems if why else warnings).append(message + (f" ({why})" if why else ""))
        for exception in self.exceptions:
            helper = exception["helper"]
            for target in exception.get("qualifies", []):
                if target not in self.predicates:
                    continue  # reported by the structural gate
                question = (
                    f"Exception gate: holding every input fixed, toggling {helper} (exception "
                    f"{exception['name']}) changes {target}."
                )
                ident = f"gate-exception-{exception['name']}-{target}"
                if helper in self.inputs:
                    witness = vary_witness(target, helper)
                    verdict = settle(ident, question, target, witness, vary=helper)
                else:
                    witness = toggle_witness(target, helper)
                    verdict = settle(ident, question, target, witness, toggle=helper)
                record("exception", witness, verdict, exception=exception["name"], predicate=target)
                if verdict == "unsat":
                    problems.append(
                        f"exception {exception['name']} has no effect on {target}: toggling {helper} never "
                        "changes its value"
                    )
                elif verdict != "sat":
                    problems.append(f"exception {exception['name']} on {target}: effect {verdict}")
        return {"problems": problems, "warnings": warnings, "files": files, "records": records}

    # -- differential corpus (evaluate() versus the emitted SMT) --------------

    def sample_facts(self, rng: random.Random) -> dict[str, Any]:
        """A random fact pattern that leans on the boundaries the model's literals state."""
        day_offsets = {0, 1}
        money_points: set[int] = {0}
        percents: set[Fraction] = set()
        duration_points: dict[str, set[int]] = {}
        for lowerer in self.lowerers.values():
            for kind, unit, value in lowerer.literals:
                if kind == "period" and isinstance(value, Fraction):
                    n = int(value)
                    days = {"days": n, "weeks": 7 * n, "months": 30 * n, "years": 365 * n}.get(unit)
                    if days is not None:
                        day_offsets |= {days - 1, days, days + 1}
                    for target in FIXED_UNITS:
                        if unit in FIXED_UNITS and FIXED_UNITS[unit] % FIXED_UNITS[target] == 0:
                            point = n * FIXED_UNITS[unit] // FIXED_UNITS[target]
                            duration_points.setdefault(target, set()).update({point - 1, point, point + 1})
                elif kind == "money_usd":
                    cents = int(value * 100)
                    money_points |= {cents - 1, cents, cents + 1}
                elif kind == "percent":
                    percents.add(value)
        facts: dict[str, Any] = {}
        internal: dict[str, int] = {}
        for name in self.inputs:
            type_ = self.types[name]
            bounds = self.domain_bounds(name)
            if type_ == "Bool":
                facts[name] = rng.random() < 0.5
                continue
            if type_ == "Date":
                lo, hi = bounds or (parse_date("2000-01-01", name), parse_date("2040-12-31", name))
                others = [internal[n] for n in internal if self.types[n] == "Date"]
                roll = rng.random()
                if others and roll < 0.45:
                    value = rng.choice(others) + rng.choice([-1, 1]) * rng.choice(sorted(day_offsets))
                elif roll < 0.7:
                    year = rng.randint(day_to_date(lo).year, day_to_date(hi).year)
                    month, dom = rng.choice([(2, 28), (2, 29), (9, 30), (10, 1), (12, 14), (12, 15), (12, 16), (1, 31), (3, 31)])
                    value = calendar_date(year, month, dom)
                else:
                    value = rng.randint(lo, hi)
                value = min(max(value, lo), hi)
                internal[name] = value
                facts[name] = render_value(type_, value)
                continue
            if type_ == "Money":
                lo, hi = bounds or (0, 100_000_000)
                others = [internal[n] for n in internal if self.types[n] == "Money"]
                roll = rng.random()
                if others and percents and roll < 0.35:
                    base = rng.choice(others)
                    value = round_fraction(base * rng.choice(sorted(percents)) / 100, "floor") + rng.choice([-1, 0, 0, 1])
                elif roll < 0.6:
                    value = rng.choice(sorted(money_points))
                elif roll < 0.8:
                    value = rng.randint(0, 2000) * 100_000 // 1000 * 1000  # round amounts
                else:
                    value = rng.randint(lo, hi)
                value = min(max(value, lo), hi)
                internal[name] = value
                facts[name] = render_value(type_, value)
                continue
            unit = duration_unit(type_)
            if unit is not None:
                points = sorted(duration_points.get(unit, {0, 1}))
                lo, hi = bounds or (0, max(points) * 2 + 10)
                value = rng.choice(points) if rng.random() < 0.6 else rng.randint(lo, hi)
                value = min(max(value, lo), hi)
                internal[name] = value
                facts[name] = render_value(type_, value)
                continue
            lo, hi = bounds or ((1990, 2040) if type_ == "Year" else (0, 20))
            facts[name] = rng.randint(lo, hi)
            internal[name] = facts[name]
        return facts

    def emit_differential(self) -> tuple[list[dict[str, str]], dict[str, Any]]:
        spec = self.data["differential"]
        rng = random.Random(spec["seed"])
        rows: list[dict[str, Any]] = []
        attempts = 0
        while len(rows) < spec["samples"]:
            attempts += 1
            if attempts > 200 * spec["samples"]:
                raise RulesError("differential sampler cannot satisfy the model constraints")
            facts = self.sample_facts(rng)
            try:
                self.evaluate(facts)
            except RulesError:
                continue
            rows.append(facts)
        per_file = spec.get("per_file", 8)
        files: list[dict[str, str]] = []
        names = list(self.order)
        for start in range(0, len(rows), per_file):
            chunk = rows[start:start + per_file]
            index = start // per_file + 1
            copies = [f"s{start + offset}_" for offset in range(len(chunk))]
            pins: dict[str, dict[str, Any]] = {}
            agreements: list[SExpr] = []
            for prefix, facts in zip(copies, chunk):
                env = self.evaluate(facts)
                pins[prefix] = {name: env[name] for name in self.inputs}
                terms: list[SExpr] = []
                for name in names:
                    value = env[name]
                    known = f"{prefix}{name}__known"
                    if value is UNKNOWN:
                        terms.append(["not", known])
                        continue
                    if self.types[name] == "Bool":
                        term: SExpr = prefix + name if value else ["not", prefix + name]
                    else:
                        term = ["=", prefix + name, value]
                    terms.append(["and", known, term] if self.needs[name] else term)
                agreements.append(["and", *terms])
            body = self.body_v2(copies, set(names), pins)
            question = (
                f"Differential samples {start}..{start + len(chunk) - 1} (seed {spec['seed']}): the facts are "
                "pinned to the sampled pattern and every rule's value to what evaluate() computed."
            )
            provisions = sorted({self.predicates[name]["provision"] for name in self.predicates})
            for kind, expected, extra in (
                ("consistent", "sat", []),
                ("agree", "unsat", [f"(assert {render_sexpr(['or', *[['not', a] for a in agreements]])})"]),
            ):
                note = (
                    "consistent: the pinned facts admit a model of every definition (so agree is not vacuous)."
                    if kind == "consistent"
                    else "agree: no model of the definitions differs from evaluate() on any rule, known flag included."
                )
                lines = self.header_v2(f"differential-{index:02d}-{kind}", expected, question, provisions, note)
                lines += body + extra
                lines.append("(check-sat)")
                files.append(
                    {
                        "smt2": f"smt2/differential-{index:02d}-{kind}.smt2",
                        "expected": expected,
                        "text": "\n".join(lines) + "\n",
                    }
                )
        record = {"seed": spec["seed"], "samples": len(rows), "files": [item["smt2"] for item in files], "rows": rows}
        return files, record


class Solver:
    """Axeyum's `rules_check` example binary, deciding one SMT-LIB file with checked evidence."""

    def __init__(self, binary: Path, timeout: float = 600.0) -> None:
        self.binary = binary
        self.timeout = timeout
        self.calls = 0

    def decide(self, text: str) -> str:
        """'sat', 'unsat', or 'undecided: ...' (unknown, timeout, or unchecked evidence)."""
        import subprocess  # noqa: PLC0415
        import tempfile  # noqa: PLC0415

        self.calls += 1
        # The binary fails a file whose first line records a different result, so the
        # expectation is stripped: the verdict, not the exit status, is the answer.
        body = "; gate obligation\n" + text.split("\n", 1)[1]
        with tempfile.TemporaryDirectory(prefix="rules-ir-gate-") as tmp:
            path = Path(tmp) / "gate.smt2"
            path.write_text(body, encoding="utf-8")
            try:
                run = subprocess.run(
                    [str(self.binary), str(path)], capture_output=True, text=True, timeout=self.timeout, check=False
                )
            except subprocess.TimeoutExpired:
                return f"undecided: solver timeout after {self.timeout:.0f} s"
        match = re.search(r"^gate\.smt2: (\w+) .*rechecked=(\w+)", run.stdout, re.M)
        if match is None:
            return f"undecided: solver output not understood ({(run.stderr or run.stdout).strip()[:200]})"
        verdict, rechecked = match.groups()
        if verdict in ("sat", "unsat") and rechecked == "true":
            return verdict
        return f"undecided: solver said {verdict} (rechecked={rechecked})"


def find_solver() -> Solver | None:
    """`AXEYUM_RULES_CHECK`, else a built `rules_check` example under CARGO_TARGET_DIR or ./target."""
    import os  # noqa: PLC0415

    timeout = float(os.environ.get("AXEYUM_RULES_CHECK_TIMEOUT", "600"))
    explicit = os.environ.get("AXEYUM_RULES_CHECK")
    if explicit is not None:
        return Solver(Path(explicit), timeout) if explicit and Path(explicit).is_file() else None
    targets = [Path(os.environ["CARGO_TARGET_DIR"])] if os.environ.get("CARGO_TARGET_DIR") else []
    targets.append(ROOT / "target")
    for target in targets:
        for profile in ("release", "debug"):
            binary = target / profile / "examples" / "rules_check"
            if binary.is_file():
                return Solver(binary, timeout)
    return None


def has_case_split(expr: SExpr) -> bool:
    if isinstance(expr, list):
        return expr[0] in ("ite", "max") or any(has_case_split(item) for item in expr[1:])
    return False


def lift_int(expr: SExpr, target: str, path: list[SExpr]) -> tuple[list[str], list[SExpr]]:
    """Define the Int constant `target` by clauses instead of an Int-valued term.

    `(ite c a b)` becomes `c => target = a` and `not c => target = b` (with the
    enclosing path conditions), and `(max t1 ... tn)` becomes fresh constants
    `target__k = tk` with `target >= target__k` for every k and
    `target = target__1 or ... or target = target__n`. The path conditions
    partition each case split, so the clauses define `target` totally and
    uniquely; the obligation stays Boolean structure over linear atoms, the
    fragment Axeyum's checked lazy-arithmetic refutation covers.
    """

    def guarded(clause: SExpr) -> SExpr:
        if not path:
            return clause
        condition = path[0] if len(path) == 1 else ["and", *path]
        return ["=>", condition, clause]

    if isinstance(expr, list) and expr[0] == "ite":
        then_decls, then_clauses = lift_int(expr[2], target, path + [expr[1]])
        else_decls, else_clauses = lift_int(expr[3], target, path + [["not", expr[1]]])
        return then_decls + else_decls, then_clauses + else_clauses
    if isinstance(expr, list) and expr[0] == "max":
        decls: list[str] = []
        clauses: list[SExpr] = []
        parts = []
        for index, arg in enumerate(expr[1:], start=1):
            part = f"{target}__{index}"
            parts.append(part)
            decls.append(part)
            sub_decls, sub_clauses = lift_int(arg, part, path)
            decls.extend(sub_decls)
            clauses.extend(sub_clauses)
            clauses.append(guarded([">=", target, part]))
        clauses.append(guarded(["or", *[["=", target, part] for part in parts]]))
        return decls, clauses
    if has_case_split(expr):
        raise RulesError(f"case split nested inside an Int term is not supported: {render_sexpr(expr)}")
    return [], [guarded(["=", target, expr])]


def wrap(text: str, width: int) -> list[str]:
    words = text.split()
    lines: list[str] = []
    current = ""
    for word in words:
        if current and len(current) + 1 + len(word) > width:
            lines.append(current)
            current = word
        else:
            current = f"{current} {word}".strip()
    if current:
        lines.append(current)
    return lines


AUTO = "auto"


def compile_rules(rules: Rules, solver: Solver | None | str = AUTO) -> tuple[dict[str, str], dict[str, Any]]:
    """Gates, then every generated file. v2 runs the semantic gates with `solver`
    (default: `find_solver()`; None means witnesses only, so an undecided gate fails)."""
    trace = rules.trace()
    if trace["problems"]:
        raise RulesError("traceability check failed:\n  " + "\n  ".join(trace["problems"]))
    if rules.v2:
        gates = rules.semantic_gates(find_solver() if solver == AUTO else solver)
        if gates["problems"]:
            raise RulesError("semantic gate failed:\n  " + "\n  ".join(gates["problems"]))
        return compile_rules_v2(rules, trace, gates)
    outputs: dict[str, str] = {}
    obligations = []
    for obligation in rules.data["obligations"]:
        rel = f"smt2/{obligation['id']}.smt2"
        outputs[rel] = rules.emit_obligation(obligation)
        record = {
            "id": obligation["id"],
            "expected": obligation["expected"],
            "smt2": rel,
            "provisions": obligation["provisions"],
        }
        witness = obligation.get("witness")
        if witness is not None:
            env = rules.evaluate(witness)
            goal = parse_sexpr(obligation["assert"])
            if not eval_sexpr(goal, env):
                raise RulesError(f"{obligation['id']}: recorded witness does not satisfy the goal")
            record["witness"] = witness
            record["witness_outputs"] = {
                name: env[name] for name in obligation.get("report", []) if name in env
            }
        obligations.append(record)
    compiled = {
        "schema": "axeyum.rules-ir.compiled/v1",
        "generated_by": "python3 scripts/rules_ir.py",
        "rules": str(rules.path.relative_to(ROOT)),
        "lifted": rules.data["lifted"],
        "source_sha256": rules.lifted["source"]["sha256"],
        "counts": {
            "facts": len(rules.facts),
            "predicates": len(rules.predicates),
            "implementations": len(rules.implementations),
            "anchored_quotes": trace["anchored"],
            "literal_checks": trace["literal_checks"],
            "dependency_edges": len(trace["edges"]),
            "cross_provision_edges": sum(
                1 for edge in trace["edges"] if edge["justification"] != "structure"
            ),
            "references_checked": len(trace["references"]),
            "obligations": len(obligations),
        },
        "dependency_edges": trace["edges"],
        "references": trace["references"],
        "obligations": obligations,
    }
    outputs["compiled.json"] = json.dumps(compiled, indent=2, ensure_ascii=False) + "\n"
    if "source_extract" in rules.data:
        outputs["source.md"] = render_source(rules)
    return outputs, compiled


def check_cases(rules: Rules) -> list[dict[str, Any]]:
    """Recorded fact patterns with their required outputs; a mismatch fails compilation."""
    results = []
    for case in rules.data.get("cases", []):
        env = rules.evaluate(case["facts"])
        outputs = {}
        for name, raw in case["expect"].items():
            if name not in rules.types:
                raise RulesError(f"case {case['id']}: unknown output {name}")
            actual = env[name]
            expected = UNKNOWN if raw == "unknown" else parse_value(rules.types[name], raw, f"case {case['id']} {name}")
            if (actual is UNKNOWN) != (expected is UNKNOWN) or (actual is not UNKNOWN and actual != expected):
                raise RulesError(
                    f"case {case['id']}: {name} = {render_value(rules.types[name], actual)!r}, "
                    f"expected {render_value(rules.types[name], expected)!r}"
                )
            outputs[name] = render_value(rules.types[name], actual)
        results.append({"id": case["id"], "outputs": outputs})
    return results


def compile_rules_v2(
    rules: Rules, trace: dict[str, Any], gates: dict[str, Any]
) -> tuple[dict[str, str], dict[str, Any]]:
    outputs: dict[str, str] = {item["smt2"]: item["text"] for item in gates["files"]}
    obligations = []
    for obligation in rules.data["obligations"]:
        files = rules.emit_obligation_v2(obligation)
        for item in files:
            outputs[item["smt2"]] = item["text"]
        record: dict[str, Any] = {
            "id": obligation["id"],
            "expected": obligation["expected"],
            "files": [{"smt2": item["smt2"], "expected": item["expected"]} for item in files],
            "provisions": obligation["provisions"],
        }
        witness = obligation.get("witness")
        if witness is not None:
            env = rules.evaluate(witness)
            if rules.eval_expr(obligation["assert"], witness, "goal") is not True:
                raise RulesError(f"{obligation['id']}: recorded witness does not make the goal definitely true")
            record["witness"] = witness
            record["witness_outputs"] = {
                name: render_value(rules.types[name], env[name]) for name in obligation.get("report", [])
            }
        obligations.append(record)
    cases = check_cases(rules)
    differential = None
    if "differential" in rules.data:
        files, differential = rules.emit_differential()
        for item in files:
            outputs[item["smt2"]] = item["text"]
    smt_files = sorted(outputs)
    compiled = {
        "schema": "axeyum.rules-ir.compiled/v2",
        "generated_by": "python3 scripts/rules_ir.py",
        "rules": rules.display_path(),
        "lifted": rules.data["lifted"],
        **({"quantities": {"path": rules.data["quantities"], "source": rules.sidecar["source"]}} if rules.sidecar else {}),
        "source_sha256": rules.lifted["source"]["sha256"],
        "counts": {
            "facts": len(rules.facts),
            "choices": len(rules.choices),
            "predicates": len(rules.predicates),
            "implementations": len(rules.implementations),
            "anchored_quotes": trace["anchored"],
            "literal_checks": trace["literal_checks"],
            "dependency_edges": len(trace["edges"]),
            "cross_provision_edges": sum(1 for edge in trace["edges"] if edge["justification"] != "structure"),
            "references_checked": len(trace["references"]),
            "obligations": len(obligations),
            "smt2_files": len(smt_files),
            "cases": len(cases),
            "sidecar_quantities": len(rules.sidecar["entries"]) if rules.sidecar else 0,
            "sidecar_only_literals": sum(1 for record in trace["literal_provenance"] if record["sidecar_only"]),
            **trace["structural"],
            "gate_obligations": len(gates["files"]),
            "gate_warnings": len(gates["warnings"]),
        },
        "rules_summary": [
            {
                "name": name,
                "sort": rules.types[name],
                "needs": sorted(rules.needs[name]),
                **({"partial": rules.predicates.get(name, {})["partial"]["mode"]} if rules.predicates.get(name, {}).get("partial") else {}),
                **{
                    key: rules.predicates[name][key]
                    for key in ("deadline_met", "time_limited", "constant", "depends_on")
                    if key in rules.predicates.get(name, {})
                },
            }
            for name in rules.order
        ],
        "dependency_edges": trace["edges"],
        "references": trace["references"],
        "literal_provenance": trace["literal_provenance"],
        "obligations": obligations,
        "cases": cases,
        "semantic_gates": gates["records"],
        "gate_warnings": gates["warnings"],
    }
    if differential is not None:
        compiled["differential"] = differential
    outputs["compiled.json"] = json.dumps(compiled, indent=2, ensure_ascii=False) + "\n"
    return outputs, compiled


def render_source(rules: Rules) -> str:
    """Render the modeled provisions verbatim from the lifted section."""
    lifted = rules.lifted
    lines = [
        f"# {lifted['section']['citation']}: {lifted['section']['heading']} (excerpt)",
        "",
        f"Generated by `python3 scripts/rules_ir.py {rules.path.relative_to(ROOT)}` from",
        f"[`{rules.data['lifted']}`](../../../../{rules.data['lifted']}); do not edit.",
        "",
        f"Text: {lifted['source']['edition']}, current through",
        f"{lifted['source']['current_through']}, published by the {lifted['source']['publisher']}.",
        "The U.S. Code is a work of the United States Government and is not subject to",
        "copyright. Footnote markers are removed; the editorial footnotes follow the",
        "provision they annotate. This is the statute text the rule model cites, not",
        "legal advice.",
        "",
    ]
    for extract in rules.data["source_extract"]:
        lines.append(f'<a id="{extract["anchor"]}"></a>')
        lines.append("")
        lines.append(f"## {extract['label']}")
        lines.append("")
        if extract.get("note"):
            lines.append(extract["note"])
            lines.append("")
        for root in extract["provisions"]:
            root_id = rules.pid(root)
            root_depth = root_id.count("/")
            for node in lifted["provisions"]:
                if node["id"] != root_id and not node["id"].startswith(root_id + "/"):
                    continue
                indent = "  " * (node["id"].count("/") - root_depth)
                text = node["text"] or "(enumerated below)"
                lines.append(f"{indent}- **({node['enumerator']})** {text}")
                for note in node["footnotes"]:
                    lines.append(f"{indent}  - *Editorial note:* {note}")
            node = rules.provisions[root_id]
            if node.get("continuation"):
                lines.append(f"- {node['continuation']}")
        lines.append("")
    return "\n".join(lines).rstrip() + "\n"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("rules", type=Path)
    parser.add_argument("--check", action="store_true", help="fail if generated files are stale")
    args = parser.parse_args()
    try:
        rules = Rules(args.rules.resolve())
        outputs, compiled = compile_rules(rules)
    except RulesError as error:
        print(f"error: {error}", file=sys.stderr)
        return 1
    for warning in compiled.get("gate_warnings", []):
        print(f"warning: {warning}", file=sys.stderr)
    stale = []
    for rel, text in outputs.items():
        path = rules.dir / rel
        if args.check:
            if not path.exists() or path.read_text(encoding="utf-8") != text:
                stale.append(rel)
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
    if stale:
        print(f"error: stale generated files: {', '.join(stale)}", file=sys.stderr)
        return 1
    counts = compiled["counts"]
    print(
        f"compiled {rules.data['id']}: {counts['predicates']} predicates, "
        f"{counts['anchored_quotes']} anchors verified, {counts['literal_checks']} literals matched, "
        f"{counts['cross_provision_edges']} cross-provision dependencies justified, "
        f"{counts['references_checked']} statute references accounted for, "
        f"{counts['obligations']} obligations"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
