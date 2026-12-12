"""Exercise compact scopes against explicit semantic controls on an installed wheel."""

import hashlib
import json
from pathlib import Path

import axeyum


def cases():
    limit = 2**32 - 1
    for outer in (1, limit):
        for inner in (1, limit - 1, limit):
            setup = (
                "(set-logic QF_ALIA)(declare-const a (Array Int Int))"
                f"(push {outer})(push {inner})(pop {inner})"
                "(assert (= a ((as const (Array Int Int)) 0)))"
            )
            for close, expected in (("", "unsat"), (f"(pop {outer})", "sat")):
                # Without the definition, a constant-one array is a witness.
                yield (
                    "array",
                    setup + close + "(assert (not (= (select a 5) 0)))(check-sat)",
                    expected,
                )
    for binding, term in (
        ("(define-const p Bool false)", "p"),
        ("(define-fun p () Bool false)", "p"),
        ("(define-fun p ((x Bool)) Bool (not x))", "(p true)"),
        ("(assert (! false :named p))", "p"),
        ("(assert (or true (! false :named p)))", "p"),
    ):
        for close in ("(pop 1)", "(reset-assertions)"):
            for value in (None, "true", "false"):
                option = "" if value is None else f"(set-option :global-declarations {value})"
                src = f"{option}(set-logic QF_UF)(push 1){binding}{close}(assert {term})(check-sat)"
                yield "definition", src, "unsat" if value == "true" else "parse-error"


def observe(src):
    try:
        replies = axeyum.smt.session(src, timeout_ms=3000)
    except axeyum.SmtLibParseError:
        return "parse-error"
    return ",".join(r.status if r.kind == "check-sat" else r.kind for r in replies)


def main():
    trials = []
    for family, src, expected in cases():
        outcomes = [observe(src) for _ in range(2)]
        trials.append(
            {
                "family": family,
                "source": src,
                "expected": expected,
                "outcomes": outcomes,
                "matched": outcomes == [expected, expected],
            }
        )
    if len({row["source"] for row in trials}) != 42:
        raise ValueError("missing or duplicate scope trial")
    failures = sum(not row["matched"] for row in trials)
    print(
        json.dumps(
            {
                "extension_sha256": hashlib.sha256(
                    Path(axeyum._native.__file__).read_bytes()
                ).hexdigest(),
                "timeout_ms": 3000,
                "failures": failures,
                "training_approved": False,
                "trials": trials,
            },
            sort_keys=True,
            indent=2,
        )
    )
    return int(failures != 0)


if __name__ == "__main__":
    raise SystemExit(main())
