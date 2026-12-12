#!/usr/bin/env python3
"""Probe whether session models and name resolution respect declaration lifetime."""

import hashlib
import json
from pathlib import Path

import axeyum


def observe(source):
    try:
        replies = axeyum.smt.session(source, timeout_ms=3000)
    except axeyum.SmtLibParseError as exc:
        return {"error": str(exc)}
    return {
        "statuses": [r.status for r in replies if r.kind == "check-sat"],
        "models": [r.text for r in replies if r.kind == "model"],
        "other": [r.kind for r in replies if r.kind not in {"check-sat", "model"}],
    }


def matches(run, expected_error, expected_binding):
    if expected_error:
        return "error" in run and "retired" in run["error"]
    return (
        run.get("statuses") == ["sat"]
        and not run["other"]
        and len(run["models"]) == 1
        and ("retired" in run["models"][0]) == expected_binding
    )


def main():
    trials = []
    for decl, use in (
        ("(declare-const retired Bool)", "retired"),
        ("(declare-fun retired (Bool) Bool)", "(retired true)"),
    ):
        for close in ("(pop 1)", "(reset-assertions)"):
            for mode in ("default", "true", "false"):
                option = "" if mode == "default" else f"(set-option :global-declarations {mode})"
                setup = f"{option}(set-logic QF_UF)(push 1){decl}{close}"
                for use_retired in (False, True):
                    assertion = f"(assert {use})" if use_retired else ""
                    source = setup + assertion + "(check-sat)(get-model)"
                    expected_error = use_retired and mode != "true"
                    runs = [observe(source) for _ in range(2)]

                    trials.append(
                        {
                            "source": source,
                            "mode": mode,
                            "expected_error": expected_error,
                            "expected_binding": mode == "true",
                            "runs": runs,
                            "matched": all(
                                matches(run, expected_error, mode == "true") for run in runs
                            ),
                        }
                    )
    digest = hashlib.sha256(Path(axeyum._native.__file__).read_bytes()).hexdigest()
    print(
        json.dumps(
            {"extension_sha256": digest, "training_approved": False, "trials": trials}, indent=2
        )
    )


if __name__ == "__main__":
    main()
