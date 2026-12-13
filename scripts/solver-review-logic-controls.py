"""Replay nonempty SAT/UNSAT controls for gaps in the SMT-LIB catalog census.

Run at the repository root with a release Axeyum wheel on PYTHONPATH.
The receipt records point observations. It does not grade whole logics.
"""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

import axeyum

DIRECTORY = Path("bench-results/solver-review-c/joint/small-array-source-replay")


def parser_status(source, timeout):
    try:
        axeyum.smt.parse(source, timeout_ms=timeout)
        return "accepted"
    except axeyum.SmtLibParseError:
        return "parse-error"


def solver_observation(source, timeout):
    try:
        result = axeyum.smt.solve(source, timeout_ms=timeout)
    except axeyum.SmtLibParseError:
        return "parse-error", None, None, False
    replay = result.replay() if result.status == "sat" and result.replay_available else None
    exported = result.status == "unsat" and bool(
        axeyum.smt.get_proof(source, timeout_ms=timeout)
    )
    return result.status, result.reason_kind, replay, exported


def session_observation(source, timeout):
    try:
        responses = axeyum.smt.session(source, timeout_ms=timeout)
    except axeyum.SmtLibParseError:
        return "parse-error", None
    if len(responses) != 1 or responses[0].kind != "check-sat":
        return tuple((response.kind, response.status) for response in responses)
    response = responses[0]
    return response.status, response.reason_kind


def main():
    catalog = json.loads((DIRECTORY / "smtlib-catalog-census.json").read_text())
    receipt = json.loads((DIRECTORY / "smtlib-logic-gap-controls.json").read_text())
    cases = receipt["cases"]
    logics = set(catalog["official_definitions_without_tracked_declaration"])
    logics.update(catalog["official_definitions_without_pinned_population"])
    expected = Counter((logic, status) for logic in logics for status in ("sat", "unsat"))
    if Counter((case["logic"], case["expected"]) for case in cases) != expected:
        raise SystemExit("catalog control membership differs from the census gaps")

    changes = []
    session_changes = []
    for case in cases:
        source = case["source"]
        if not source.startswith(f'(set-logic {case["logic"]})\n'):
            raise SystemExit(f'{case["logic"]}: unexpected declaration in control')
        if sha256(source.encode()).hexdigest() != case["source_sha256"]:
            raise SystemExit(f'{case["logic"]}: changed control source')
        timeout = receipt["timeout_ms_per_entry_point"]
        observed = (parser_status(source, timeout), *solver_observation(source, timeout))
        baseline = (case["parser"], case["solver"], case.get("reason"),
                    case.get("model_replay"), bool(case.get("alethe_sha256")))
        if observed != baseline:
            changes.append((case["logic"], case["expected"], baseline, observed))

        session = session_observation(source, timeout)
        if session != baseline[1:3]:
            session_changes.append((case["logic"], case["expected"], baseline[1:3], session))

    for logic, status, before, after in session_changes:
        print(f"session {logic} {status}: expected {before!r}, observed {after!r}")
    for logic, status, before, after in changes:
        print(f"{logic} {status}: {before!r} -> {after!r}")
    print(f"{len(logics)} logics, {len(cases)} nonempty controls, {len(changes)} changes")
    print(f"{len(cases)} session controls, {len(session_changes)} changes")
    return int(bool(changes or session_changes))


if __name__ == "__main__":
    raise SystemExit(main())
