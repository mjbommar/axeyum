#!/usr/bin/env python3
"""Execute and replay one machine-selected authoritative Autogenesis operation.

The frontier chooses the fact; the operation registry chooses the executable,
input artifact, budget, and expected evidence label. Callers supply none of
those fields. The normalized receipt binds the clean Git commit, frontier,
registry, fact, input bytes, and independently rechecked evidence observation.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
import pathlib
import re
import stat
import subprocess
import sys
import tempfile
from collections.abc import Callable
from typing import Any


ROOT = pathlib.Path(__file__).resolve().parents[1]
FRONTIER_SCRIPT = ROOT / "scripts/fact-frontier.py"
REGISTRY_SCRIPT = ROOT / "scripts/validate-autogenesis-operations.py"
INDUCTION_PROPOSER = ROOT / "scripts/autogenesis-induction-proposer.py"
APPLY_PROPOSER = ROOT / "scripts/autogenesis-apply-proposer.py"
APPLY_TRANSACTION_SCRIPT = ROOT / "scripts/apply-autogenesis-fact-transaction.py"
READINESS_SCRIPT = ROOT / "scripts/create-autogenesis-readiness-delta.py"
STATEMENT_REFLEXIVITY_CHECKER = (
    ROOT / "scripts/check-autogenesis-statement-reflexivity.py"
)
CHECKED_THEOREM_RECEIPT_CHECKER = (
    ROOT / "scripts/check-autogenesis-nat-fib-checked-theorem-receipt.py"
)
DEPENDENCY_THEOREM_RECEIPT_CHECKER = (
    ROOT / "scripts/check-autogenesis-nat-fib-coprime-premise-plan.py"
)
# `axeyum-lean-import/modeq-family-multi-target-v1` has no authoritative
# dispatch case below (see `run_registered`) -- the content-addressed receipt
# schema for a multi-target driver is still undesigned (ADR-0470 scoped v1 to
# one input artifact binding to exactly one fact, and multi-target operations
# arrived later without a follow-up ADR). These two checker modules are each
# operation's own independent re-derivation and are reused, never duplicated,
# by `dry_run_multi_target` below to prove the remaining path is reachable.
MODEQ_FAMILY_CHECKERS = {
    "authoritative-mathlib-modeq-family-v1": (
        ROOT / "scripts/check-autogenesis-modeq-family.py"
    ),
    "authoritative-mathlib-nat-modeq-family-v1": (
        ROOT / "scripts/check-autogenesis-nat-modeq-family.py"
    ),
}
IMPORTED_CANDIDATE_FAMILY_CHECKER = (
    ROOT / "scripts/check-autogenesis-nat-modeq-remainder-operation.py"
)
COMMIT_RE = re.compile(r"^[0-9a-f]{40}$")
# NAMED groups, and `trusted=` is OPTIONAL. The CLI grew a `trusted=` field
# between `certified=` and `recheck=` (the ledger a decision arrives with was
# invisible from a sweep). This regex was anchored at BOTH ends and required
# `certified=` to be immediately followed by `recheck=`, so ANY placement of a
# new field broke it -- appending after `ms=` would have hit the `$` just the
# same. Optional rather than required, so a transcript recorded before the field
# existed still parses; named rather than positional, so the next field cannot
# silently renumber `arena` into `ms`.
EVIDENCE_RE = re.compile(
    r"^;\s*evidence\s+kind=(?P<kind>\S+)\s+certified=(?P<certified>[01])\s+"
    r"(?:trusted=(?P<trusted>\S+)\s+)?"
    r"recheck=(?P<recheck>\S+)\s+arena=(?P<arena>\S+)\s+ms=(?P<ms>[0-9]+)\s*$",
    re.MULTILINE,
)


class ExecutionError(RuntimeError):
    """Selection, execution, or receipt replay was not exact and admissible."""


def load_module(name: str, path: pathlib.Path):
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise ExecutionError(f"cannot load {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def canonical_json(value: Any) -> str:
    return json.dumps(value, sort_keys=True, separators=(",", ":"))


def digest(value: Any) -> str:
    return hashlib.sha256(canonical_json(value).encode()).hexdigest()


def byte_digest(value: bytes) -> str:
    return hashlib.sha256(value).hexdigest()


def statement_reflexivity_contract(
    operation: dict[str, Any], fact: dict[str, Any]
) -> tuple[dict[str, Any], dict[str, Any]]:
    executor = operation["executor"]
    adapter = json.loads((ROOT / executor["statement_adapter_manifest"]).read_text())
    reflexivity = json.loads((ROOT / executor["reflexivity_manifest"]).read_text())
    evidence = reflexivity.get("operation") or {}
    statement = (fact.get("formal") or {}).get("statement")
    if (
        adapter.get("source_fact_id") != fact.get("id")
        or reflexivity.get("source_fact_id") != fact.get("id")
        or reflexivity.get("statement_adapter")
        != executor["statement_adapter_manifest"]
        or not isinstance(statement, str)
        or byte_digest(statement.encode()) != adapter.get("source_statement_sha256")
        or evidence.get("target_definition") != executor["target_definition"]
        or evidence.get("max_binders") != executor["max_binders"]
        or evidence.get("max_constructed_nodes")
        != executor["max_constructed_nodes"]
    ):
        raise ExecutionError("statement-reflexivity source contract is inconsistent")
    return adapter, reflexivity


def expected_statement_reflexivity_observation(
    operation: dict[str, Any], fact: dict[str, Any]
) -> dict[str, Any]:
    adapter, reflexivity = statement_reflexivity_contract(operation, fact)
    evidence = reflexivity["operation"]
    return {
        "verdict": "proved",
        "evidence_label": operation["executor"]["expected_evidence_label"],
        "goal_sha256": evidence["goal_sha256"],
        "proof_sha256": evidence["proof_sha256"],
        "target_content_sha256": evidence["target_content_sha256"],
        "external_artifact_sha256": adapter["external_artifact"]["sha256"],
        "binders": evidence["binders"],
        "constructed_nodes": evidence["constructed_nodes"],
        "max_binders": evidence["max_binders"],
        "max_constructed_nodes": evidence["max_constructed_nodes"],
        "admitted_declarations": evidence["admitted_declarations"],
        "axiom_footprint": [],
        "retained_answer_dependencies": [],
        "target_dependency": False,
        "ledger_writes": 0,
    }


def checked_theorem_receipt_contract(
    operation: dict[str, Any], fact: dict[str, Any]
) -> tuple[dict[str, Any], dict[str, Any]]:
    executor = operation["executor"]
    checker = load_module(
        "checked_theorem_receipt_checker_for_execution",
        CHECKED_THEOREM_RECEIPT_CHECKER,
    )
    try:
        manifest = checker.validate()
    except checker.FibReceiptError as error:
        raise ExecutionError(f"checked-theorem receipt failed: {error}") from error
    if ROOT / executor["receipt_manifest"] != checker.MANIFEST:
        raise ExecutionError("checked-theorem receipt manifest path changed")
    archive = manifest["observation_archive"]
    observation = json.loads(
        (pathlib.Path(archive["root"]) / archive["file"]).read_text()
    )
    receipt = observation["semantic_theorem_receipt"]
    authority = receipt["authority"]
    if (
        manifest["result"]["fact_id"] != fact.get("id")
        or authority["fact_id"] != fact.get("id")
        or authority["target_definition"] != executor["target_definition"]
        or receipt["receipt_sha256"] != executor["receipt_sha256"]
    ):
        raise ExecutionError("checked-theorem receipt source contract is inconsistent")
    return manifest, observation


def expected_checked_theorem_receipt_observation(
    operation: dict[str, Any], fact: dict[str, Any]
) -> dict[str, Any]:
    manifest, observation = checked_theorem_receipt_contract(operation, fact)
    receipt = observation["semantic_theorem_receipt"]
    authority = receipt["authority"]
    theorem = receipt["theorem"]
    assurance = observation["assurance"]
    return {
        "verdict": "proved",
        "evidence_label": operation["executor"]["expected_evidence_label"],
        "receipt_sha256": receipt["receipt_sha256"],
        "observation_sha256": observation["observation_sha256"],
        "source_artifact_sha256": authority["source_artifact_sha256"],
        "goal_sha256": theorem["type_sha256"],
        "proof_sha256": theorem["proof_sha256"],
        "target_content_sha256": theorem["content_sha256"],
        "fresh_imports": assurance["fresh_imports"],
        "fixed_plan_reconstructions": assurance["fixed_plan_reconstructions"],
        "search_invocations": assurance["search_invocations"],
        "target_theorem_submissions": assurance["target_theorem_submissions"],
        "axiom_footprint": receipt["axiom_footprint"],
        "retained_answer_dependencies": receipt["diagnostic_dependencies"][
            "direct_theorems"
        ],
        "ledger_writes": manifest["result"]["ledger_writes"],
    }


def run_checked_theorem_receipt_registered(
    operation: dict[str, Any],
) -> dict[str, Any]:
    frontier_module = load_module(
        "frontier_for_checked_theorem_receipt_execution", FRONTIER_SCRIPT
    )
    fact = frontier_module.load().get(operation["executor"]["input_fact_id"])
    if not isinstance(fact, dict):
        raise ExecutionError("checked-theorem receipt input fact is absent")
    return expected_checked_theorem_receipt_observation(operation, fact)


def dependency_theorem_receipt_contract(
    operation: dict[str, Any], fact: dict[str, Any]
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Replay the exact dependency-bound receipt and return its sealed observation."""
    executor = operation["executor"]
    checker = load_module(
        "dependency_theorem_receipt_checker_for_execution",
        DEPENDENCY_THEOREM_RECEIPT_CHECKER,
    )
    try:
        manifest = checker.validate()
    except checker.PlanError as error:
        raise ExecutionError(f"dependency-theorem receipt failed: {error}") from error
    if ROOT / executor["receipt_manifest"] != checker.MANIFEST:
        raise ExecutionError("dependency-theorem receipt manifest path changed")
    tracked = manifest["fibonacci_semantic_receipt"]
    pack_manifest_path = pathlib.Path(tracked["manifest"])
    pack_manifest = json.loads(pack_manifest_path.read_text())
    archived_path = pack_manifest_path.parent / pack_manifest["result"]["path"]
    archived = json.loads(archived_path.read_text())
    exact = archived["dvd_gcd_frontier"]["exact_target"]
    receipt = exact["semantic_theorem_receipt"]
    authority = receipt["authority"]
    dependencies = receipt["dependencies"]
    if (
        manifest["target"]["fact_id"] != fact.get("id")
        or authority["fact_id"] != fact.get("id")
        or authority["target_definition"] != executor["target_definition"]
        or receipt["receipt_sha256"] != executor["receipt_sha256"]
        or manifest["fibonacci_receipt_authority"]["dependency_set_sha256"]
        != executor["dependency_set_sha256"]
        or tracked["transitive_dependency_set_sha256"]
        != executor["transitive_dependency_set_sha256"]
        or dependencies["direct_theorems"]
        != authority["expected_direct_theorem_dependencies"]
        or not dependencies["direct_theorems"]
    ):
        raise ExecutionError(
            "dependency-theorem receipt source contract is inconsistent"
        )
    return manifest, archived


def expected_dependency_theorem_receipt_observation(
    operation: dict[str, Any], fact: dict[str, Any]
) -> dict[str, Any]:
    manifest, archived = dependency_theorem_receipt_contract(operation, fact)
    exact = archived["dvd_gcd_frontier"]["exact_target"]
    receipt = exact["semantic_theorem_receipt"]
    authority = receipt["authority"]
    theorem = receipt["theorem"]
    dependencies = receipt["dependencies"]
    assurance = exact["assurance"]
    tracked = manifest["fibonacci_semantic_receipt"]
    return {
        "verdict": "proved",
        "evidence_label": operation["executor"]["expected_evidence_label"],
        "receipt_sha256": receipt["receipt_sha256"],
        "receipt_observation_sha256": tracked["result_sha256"],
        "source_artifact_sha256": authority["source_artifact_sha256"],
        "candidate_observation_sha256": authority[
            "candidate_observation_sha256"
        ],
        "goal_sha256": theorem["type_sha256"],
        "proof_sha256": theorem["proof_sha256"],
        "target_content_sha256": theorem["content_sha256"],
        "fresh_full_reconstructions": assurance["fresh_full_reconstructions"],
        "target_theorem_submissions": assurance["target_theorem_submissions"],
        "search_invocations": assurance["proof_search_invocations"],
        "axiom_footprint": receipt["axiom_footprint"],
        "retained_answer_dependencies": dependencies["direct_theorems"],
        "dependency_set_sha256": operation["executor"][
            "dependency_set_sha256"
        ],
        "transitive_theorem_dependencies": len(
            dependencies["transitive_theorems"]
        ),
        "transitive_dependency_set_sha256": operation["executor"][
            "transitive_dependency_set_sha256"
        ],
        "ledger_writes": archived["ledger_writes"],
    }


def run_dependency_theorem_receipt_registered(
    operation: dict[str, Any],
) -> dict[str, Any]:
    frontier_module = load_module(
        "frontier_for_dependency_theorem_receipt_execution", FRONTIER_SCRIPT
    )
    fact = frontier_module.load().get(operation["executor"]["input_fact_id"])
    if not isinstance(fact, dict):
        raise ExecutionError("dependency-theorem receipt input fact is absent")
    return expected_dependency_theorem_receipt_observation(operation, fact)


def sealed_kernel_capsule_contract(
    operation: dict[str, Any], fact: dict[str, Any]
) -> dict[str, Any]:
    """Replay the immutable capsule checker and bind it to the registered fact."""
    executor = operation["executor"]
    checker_path = ROOT / operation["checker"]["implementation"]
    checker = load_module(
        "sealed_kernel_capsule_checker_for_execution", checker_path
    )
    try:
        checked = checker.validate()
    except checker.CapsuleError as error:
        raise ExecutionError(f"sealed kernel capsule failed: {error}") from error
    authority = checked["authority"]
    if (
        authority["fact_id"] != fact.get("id")
        or authority["result_manifest"] != executor["result_manifest"]
        or authority["capsule_path"] != executor["capsule_path"]
        or authority["capsule_sha256"] != executor["capsule_sha256"]
        or authority["target_theorem"] != executor["target_theorem"]
        or authority["goal_sha256"] != executor["goal_sha256"]
        or authority["declaration_sha256"] != executor["declaration_sha256"]
        or checked["receipt_sha256"] != executor["receipt_sha256"]
    ):
        raise ExecutionError("sealed kernel capsule source contract is inconsistent")
    return checked


def expected_sealed_kernel_capsule_observation(
    operation: dict[str, Any], fact: dict[str, Any]
) -> dict[str, Any]:
    checked = sealed_kernel_capsule_contract(operation, fact)
    authority = checked["authority"]
    return {
        "verdict": "proved",
        "evidence_label": operation["executor"]["expected_evidence_label"],
        "receipt_sha256": checked["receipt_sha256"],
        "result_manifest_sha256": authority["result_manifest_sha256"],
        "capsule_sha256": authority["capsule_sha256"],
        "goal_sha256": authority["goal_sha256"],
        "declaration_sha256": authority["declaration_sha256"],
        "fresh_imports": authority["fresh_imports"],
        "fixed_plan_reconstructions": authority["fixed_plan_reconstructions"],
        "search_invocations": authority["search_invocations"],
        "target_theorem_submissions": authority["target_theorem_submissions"],
        "axiom_footprint": authority["axiom_footprint"],
        "retained_answer_dependencies": authority["direct_theorem_dependencies"],
        "ledger_writes": authority["ledger_writes"],
    }


def run_sealed_kernel_capsule_registered(
    operation: dict[str, Any],
) -> dict[str, Any]:
    frontier_module = load_module(
        "frontier_for_sealed_kernel_capsule_execution", FRONTIER_SCRIPT
    )
    fact = frontier_module.load().get(operation["executor"]["input_fact_id"])
    if not isinstance(fact, dict):
        raise ExecutionError("sealed kernel capsule input fact is absent")
    return expected_sealed_kernel_capsule_observation(operation, fact)


def run_statement_reflexivity_registered(
    operation: dict[str, Any],
) -> dict[str, Any]:
    executor = operation["executor"]
    frontier_module = load_module(
        "frontier_for_statement_reflexivity_execution", FRONTIER_SCRIPT
    )
    fact = frontier_module.load().get(executor["input_fact_id"])
    if not isinstance(fact, dict):
        raise ExecutionError("statement-reflexivity input fact is absent")
    adapter, reflexivity = statement_reflexivity_contract(operation, fact)
    external = adapter["external_artifact"]
    artifact = pathlib.Path(external["path"])
    if not artifact.is_file():
        raise ExecutionError("registered statement artifact is unavailable")
    payload = artifact.read_bytes()
    if (
        len(payload) != external["bytes"]
        or byte_digest(payload) != external["sha256"]
        or len(payload.splitlines()) != external["records"]
        or stat.S_IMODE(artifact.stat().st_mode) != int(external["mode"], 8)
    ):
        raise ExecutionError("registered statement artifact identity changed")
    command = [
        "cargo",
        "run",
        "-q",
        "-p",
        "axeyum-lean-import",
        "--example",
        "statement_reflexivity_operation",
        "--",
        str(artifact),
        executor["target_definition"],
    ]
    try:
        completed = subprocess.run(
            command,
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=executor["timeout_seconds"],
        )
    except subprocess.TimeoutExpired as error:
        raise ExecutionError(
            "statement-reflexivity operation exceeded its timeout"
        ) from error
    if completed.returncode != 0:
        diagnostic = completed.stderr.strip().splitlines()
        suffix = diagnostic[-1] if diagnostic else "no diagnostic"
        raise ExecutionError(
            f"statement-reflexivity executor exited {completed.returncode}: {suffix}"
        )
    checker = load_module(
        "statement_reflexivity_checker_for_execution",
        STATEMENT_REFLEXIVITY_CHECKER,
    )
    try:
        receipt = checker.parse_receipt(completed.stdout.rstrip("\n"))
        checker.validate_receipt(reflexivity, receipt)
    except checker.ReflexivityError as error:
        raise ExecutionError(f"statement-reflexivity receipt failed: {error}") from error
    expected_keys = {
        "target",
        "goal_sha256",
        "proof_sha256",
        "target_content_sha256",
        "binders",
        "constructed_nodes",
        "max_binders",
        "max_nodes",
        "declarations",
        "axioms",
        "theorem_dependencies",
        "target_dependency",
        "ledger_writes",
        "goal",
        "proof",
    }
    if set(receipt) != expected_keys:
        raise ExecutionError("statement-reflexivity receipt fields differ from v1")
    observation = expected_statement_reflexivity_observation(operation, fact)
    observed_counts = {
        "binders": receipt["binders"],
        "constructed_nodes": receipt["constructed_nodes"],
        "max_binders": receipt["max_binders"],
        "max_constructed_nodes": receipt["max_nodes"],
        "admitted_declarations": receipt["declarations"],
        "axioms": receipt["axioms"],
        "theorem_dependencies": receipt["theorem_dependencies"],
        "target_dependency": receipt["target_dependency"],
        "ledger_writes": receipt["ledger_writes"],
    }
    expected_counts = {
        "binders": str(observation["binders"]),
        "constructed_nodes": str(observation["constructed_nodes"]),
        "max_binders": str(observation["max_binders"]),
        "max_constructed_nodes": str(observation["max_constructed_nodes"]),
        "admitted_declarations": str(observation["admitted_declarations"]),
        "axioms": "0",
        "theorem_dependencies": "0",
        "target_dependency": "false",
        "ledger_writes": "0",
    }
    if observed_counts != expected_counts:
        raise ExecutionError("statement-reflexivity assurance counters changed")
    return observation


def verify_content_addressed(value: dict[str, Any], field: str, label: str) -> str:
    claimed = value.get(field)
    unsigned = dict(value)
    unsigned.pop(field, None)
    if not isinstance(claimed, str) or digest(unsigned) != claimed:
        raise ExecutionError(f"{label} digest is missing or invalid")
    return claimed


def clean_commit() -> str:
    status = subprocess.run(
        ["git", "status", "--porcelain", "--untracked-files=all"],
        cwd=ROOT,
        check=True,
        capture_output=True,
        text=True,
    ).stdout
    if status:
        raise ExecutionError("authoritative execution requires a clean checkout")
    commit = subprocess.run(
        ["git", "rev-parse", "HEAD"],
        cwd=ROOT,
        check=True,
        capture_output=True,
        text=True,
    ).stdout.strip()
    if not COMMIT_RE.fullmatch(commit):
        raise ExecutionError("checkout HEAD is not a full Git commit identity")
    return commit


def selected_inputs(
    frontier: dict[str, Any],
    facts: dict[str, dict[str, Any]] | None = None,
) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any]]:
    frontier_module = load_module("autogenesis_frontier_for_execution", FRONTIER_SCRIPT)
    registry_module = load_module("autogenesis_registry_for_execution", REGISTRY_SCRIPT)
    if facts is None:
        facts = frontier_module.load()
    try:
        frontier_module.verify_machine_frontier(frontier, facts)
        registry = registry_module.load_registry(
            ROOT / "artifacts/autogenesis/operations.json", ROOT
        )
    except (frontier_module.FrontierError, registry_module.RegistryError) as error:
        raise ExecutionError(f"frontier or operation registry is invalid: {error}") from error

    selected = (frontier.get("selection") or {}).get("selected_fact_id")
    admissible = (frontier.get("selection") or {}).get("admissible_fact_ids")
    # This used to require `admissible == [selected]` -- the frontier's WHOLE
    # admissible set had to be a singleton. That was a correct proxy for "this
    # run resolves to one fact, unambiguously" only as long as every
    # authoritative operation named exactly one fact in `applicability`, which
    # was true when this check was written (ADR-0470, 2026-08-18) and is no
    # longer true: a multi-target operation (e.g.
    # `authoritative-mathlib-nat-modeq-family-v1`) makes every ready fact it
    # names independently admissible, so `admissible` can have >1 member by
    # design. `fact-frontier.py` still resolves that to exactly ONE
    # `selected_fact_id` deterministically (lexicographically-first
    # admissible fact id -- see `build_machine_frontier`), so the property
    # this check exists to enforce -- one fact, unambiguously, per execution
    # run -- is `selected in admissible`, not `len(admissible) == 1`.
    if (
        not isinstance(selected, str)
        or not isinstance(admissible, list)
        or selected not in admissible
    ):
        raise ExecutionError("executor requires the selected fact to be admissible")
    fact = facts.get(selected)
    if not isinstance(fact, dict):
        raise ExecutionError("selected fact is absent from the authoritative ledger")
    matches = [
        operation
        for operation in registry["operations"]
        if operation["scope"] == "authoritative"
        and selected in operation["applicability"]["fact_ids"]
        and fact["formal"]["language"]
        in operation["applicability"]["formal_languages"]
        and fact["formal"]["fragment"] in operation["applicability"]["fragments"]
    ]
    if len(matches) != 1:
        raise ExecutionError(
            f"selected fact has {len(matches)} exact authoritative operations; expected one"
        )
    operation = matches[0]
    entry = next(
        (row for row in frontier["entries"] if row.get("fact_id") == selected), None
    )
    if not isinstance(entry, dict) or entry.get("registered_operation_ids") != [
        operation["id"]
    ]:
        raise ExecutionError("frontier selection does not bind the exact operation")
    return fact, operation, registry


def resolve_multi_target(operation: dict[str, Any], fact_id: str) -> dict[str, Any]:
    """Pick the ONE target within a multi-target operation that names `fact_id`.

    A multi-target operation's `executor.targets` lists several facts, each
    with its own statement adapter and modeq manifest -- exactly the "typed
    statement-to-input derivation" ADR-0470 required before a multi-fact
    operation could exist. This is the missing piece that consumes it: given
    the ONE fact `selected_inputs()` chose, find the ONE target that binds it.
    """
    executor = operation["executor"]
    targets = executor.get("targets")
    if not isinstance(targets, list):
        raise ExecutionError("multi-target operation has no targets list")
    matches = [target for target in targets if target.get("fact_id") == fact_id]
    if len(matches) != 1:
        raise ExecutionError(
            f"multi-target operation names {len(matches)} targets for "
            f"{fact_id!r}; expected exactly one"
        )
    return matches[0]


def dry_run_multi_target(
    operation: dict[str, Any], fact: dict[str, Any]
) -> dict[str, Any]:
    """Independently replay ONE target of a multi-target operation and report
    what it would admit, without emitting a content-addressed execution
    receipt or writing anything.

    This exists because `run_registered`/`build_receipt` have no dispatch
    case for `axeyum-lean-import/modeq-family-multi-target-v1`: the
    content-addressed receipt schema for a multi-target driver (what
    `input_identity`/`request_input`/`expected_observation` mean when an
    operation names several facts) is still undesigned, and inventing it here
    would be exactly the kind of silent architectural decision CLAUDE.md's
    Session Protocol reserves for an ADR. What this function DOES settle:
    whether the executor -- now that `selected_inputs()` accepts a frontier
    where more than one fact of a family is simultaneously admissible -- can
    still identify and independently re-derive exactly one fact's proof, with
    its siblings left untouched. It reuses each operation's own checker
    module (`MODEQ_FAMILY_CHECKERS`) rather than re-implementing the replay,
    so this can never disagree with the checker gate about what a valid
    target looks like.
    """
    checker_path = MODEQ_FAMILY_CHECKERS.get(operation["id"])
    if checker_path is None:
        raise ExecutionError(
            f"no dry-run checker registered for operation {operation['id']!r}"
        )
    target = resolve_multi_target(operation, fact["id"])
    family_module = load_module("modeq_family_for_dry_run", checker_path)
    # `check_target` raises `family_module.FamilyError` on any disagreement
    # between the committed manifests and a fresh replay; let that propagate
    # as-is rather than swallowing it, since a checker that cannot fail is
    # worse than no checker.
    family_module.check_target(target, operation["executor"]["max_binders"])
    modeq = family_module.load(ROOT / target["modeq_manifest"])
    op = modeq.get("operation") or {}
    return {
        "would_admit_fact_id": fact["id"],
        "operation_id": operation["id"],
        "target_definition": target["target_definition"],
        "goal_sha256": op.get("goal_sha256"),
        "proof_sha256": op.get("proof_sha256"),
        "admitted_declarations": op.get("admitted_declarations"),
        "binders_used": op.get("binders_used"),
        "axioms": op.get("axioms"),
        "theorem_dependencies": op.get("theorem_dependencies"),
        # Other facts this SAME multi-target operation names -- not
        # necessarily still `open`/admissible (one may already be settled,
        # as `F:ml430-nat-modeq-refl-...` is here); this reports what the
        # operation covers, not each sibling's current ledger status.
        "other_target_fact_ids": sorted(
            other["fact_id"]
            for other in operation["executor"]["targets"]
            if other["fact_id"] != fact["id"]
        ),
    }


def modeq_family_checker_module(operation: dict[str, Any]):
    """Load the ONE reviewed checker module this operation id is bound to.

    Never re-implemented: `MODEQ_FAMILY_CHECKERS` is the single source of
    truth `dry_run_multi_target` already uses, so an authoritative execution
    and a dry run can never disagree about which checker gate applies.
    """
    checker_path = MODEQ_FAMILY_CHECKERS.get(operation["id"])
    if checker_path is None:
        raise ExecutionError(
            f"no modeq-family checker registered for operation {operation['id']!r}"
        )
    return load_module("modeq_family_for_execution", checker_path)


def modeq_family_target_contract(
    operation: dict[str, Any], fact: dict[str, Any]
) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any]]:
    """Resolve the ONE target row that names `fact` and load its adapter and
    candidate manifests, re-checking the same structural contract
    `check_target` and the registry validator already enforce.

    This performs NO subprocess call and re-derives nothing through the
    kernel -- it only re-reads content already committed to the tree. The
    independent, fresh re-derivation happens exactly once, inside
    `run_modeq_family_multi_target_registered`, via the reused checker
    module's own `check_target`. Calling this function again from
    `build_receipt` is deliberate, cheap redundancy: the same pattern
    `statement_reflexivity_contract` and `checked_theorem_receipt_contract`
    already use to let the request builder and the observation builder each
    independently arrive at the same content-addressed values.
    """
    executor = operation["executor"]
    target = resolve_multi_target(operation, fact["id"])
    adapter = json.loads((ROOT / target["statement_adapter_manifest"]).read_text())
    modeq = json.loads((ROOT / target["modeq_manifest"]).read_text())
    op = modeq.get("operation") or {}
    statement = (fact.get("formal") or {}).get("statement")
    if (
        adapter.get("source_fact_id") != fact["id"]
        or modeq.get("source_fact_id") != fact["id"]
        or modeq.get("statement_adapter") != target["statement_adapter_manifest"]
        or op.get("target_definition") != target["target_definition"]
        or op.get("max_binders") != executor["max_binders"]
        or op.get("axioms") != 0
        or op.get("theorem_dependencies") != 0
        or op.get("target_dependency") is not False
        or not isinstance(statement, str)
        or byte_digest(statement.encode()) != adapter.get("source_statement_sha256")
    ):
        raise ExecutionError("modeq-family target contract is inconsistent")
    return target, adapter, modeq


def expected_modeq_family_target_observation(
    operation: dict[str, Any], fact: dict[str, Any]
) -> dict[str, Any]:
    target, _adapter, modeq = modeq_family_target_contract(operation, fact)
    op = modeq["operation"]
    return {
        "verdict": "proved",
        "evidence_label": operation["executor"]["expected_evidence_label"],
        "target_definition": target["target_definition"],
        "goal_sha256": op["goal_sha256"],
        "proof_sha256": op["proof_sha256"],
        "target_content_sha256": op["target_content_sha256"],
        "binders_used": op["binders_used"],
        "max_binders": op["max_binders"],
        "admitted_declarations": op["admitted_declarations"],
        "axiom_footprint": [],
        "retained_answer_dependencies": [],
        "target_dependency": False,
        "ledger_writes": 0,
    }


def run_modeq_family_multi_target_registered(
    operation: dict[str, Any], fact: dict[str, Any] | None
) -> dict[str, Any]:
    """Independently re-derive the ONE target the selected fact resolves to
    and return its receipt-worthy observation. This is the piece
    `dry_run_multi_target`'s docstring named as undesigned: unlike a dry run,
    a successful call here is exactly what `build_receipt` requires before a
    content-addressed execution receipt may be built.

    `family_module.check_target` is the ONLY place a subprocess runs -- it
    replays the target through the real kernel checker binary and raises on
    any disagreement with the committed candidate manifest, so a receipt can
    never be built for a target that was not freshly, independently
    rechecked.
    """
    if fact is None:
        raise ExecutionError(
            "modeq-family multi-target operation requires the selected fact"
        )
    target = resolve_multi_target(operation, fact["id"])
    family_module = modeq_family_checker_module(operation)
    try:
        family_module.check_target(target, operation["executor"]["max_binders"])
    except family_module.FamilyError as error:
        raise ExecutionError(f"modeq-family target replay failed: {error}") from error
    return expected_modeq_family_target_observation(operation, fact)


def imported_candidate_family_target_contract(
    operation: dict[str, Any], fact: dict[str, Any]
) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any], dict[str, Any]]:
    """Resolve one receipt-backed imported-candidate target without replaying it."""
    executor = operation["executor"]
    target = resolve_multi_target(operation, fact["id"])
    checker = load_module(
        "imported_candidate_family_for_execution",
        IMPORTED_CANDIDATE_FAMILY_CHECKER,
    )
    if ROOT / executor["receipt_manifest"] != checker.MANIFEST:
        raise ExecutionError("imported-candidate receipt manifest path changed")
    try:
        outcome, target_input, candidate_input = checker.target_contract(fact["id"])
    except checker.RemainderOperationError as error:
        raise ExecutionError(f"imported-candidate target contract failed: {error}") from error
    if (
        target["target_definition"] != outcome["target_definition"]
        or executor["max_binders"] != 2
        or byte_digest(fact["formal"]["statement"].encode())
        != outcome["formal_statement_sha256"]
        or outcome["axiom_footprint"] != []
        or outcome["theorem_dependencies"] != 1
        or outcome["target_dependency"] is not False
    ):
        raise ExecutionError("imported-candidate target contract is inconsistent")
    return target, outcome, target_input, candidate_input


def expected_imported_candidate_family_observation(
    operation: dict[str, Any], fact: dict[str, Any]
) -> dict[str, Any]:
    target, outcome, _target_input, _candidate_input = (
        imported_candidate_family_target_contract(operation, fact)
    )
    return {
        "verdict": "proved",
        "evidence_label": operation["executor"]["expected_evidence_label"],
        "target_definition": target["target_definition"],
        "goal_sha256": outcome["goal_sha256"],
        "proof_sha256": outcome["proof_sha256"],
        "target_content_sha256": outcome["target_content_sha256"],
        "binders_used": outcome["binders_used"],
        "max_binders": operation["executor"]["max_binders"],
        "application_depth": outcome["application_depth"],
        "terms_considered": outcome["terms_considered"],
        "admitted_declarations": outcome["admitted_declarations"],
        "axiom_footprint": [],
        "retained_answer_dependencies": outcome["theorem_dependency_names"],
        "target_dependency": False,
        "ledger_writes": 0,
    }


def run_imported_candidate_family_registered(
    operation: dict[str, Any], fact: dict[str, Any] | None
) -> dict[str, Any]:
    if fact is None:
        raise ExecutionError("imported-candidate family requires the selected fact")
    target = resolve_multi_target(operation, fact["id"])
    checker = load_module(
        "imported_candidate_family_replay_for_execution",
        IMPORTED_CANDIDATE_FAMILY_CHECKER,
    )
    try:
        checker.check_target(target, operation["executor"]["max_binders"])
    except checker.RemainderOperationError as error:
        raise ExecutionError(f"imported-candidate target replay failed: {error}") from error
    return expected_imported_candidate_family_observation(operation, fact)


def parse_observation(stdout: str) -> dict[str, Any]:
    # Match physical lines separately. A multiline regex with whitespace
    # separators can splice two partial reports into one accepted observation.
    lines = [line.strip() for line in stdout.splitlines() if line.strip()]
    reports = [line for line in lines if re.match(r"^;\s*evidence\b", line)]
    if len(reports) != 1:
        raise ExecutionError(
            f"executor expected exactly one evidence line, observed {len(reports)}"
        )
    match = EVIDENCE_RE.fullmatch(reports[0])
    if match is None:
        raise ExecutionError("malformed evidence line")
    trusted = match.group("trusted")
    if trusted not in (None, "0"):
        count, _, labels = trusted.partition(":")
        steps = labels.split(",")
        if count != str(len(steps)) or not all(
            re.fullmatch(r"[a-z0-9-]+[+]?", step) for step in steps
        ):
            raise ExecutionError("malformed trusted step list")
    # Progress and trace comments are optional. No other response may
    # precede the final verdict, including a second copy of that verdict.
    responses = [line for line in lines if not line.startswith(";")]
    kind = match.group("kind")
    if kind.startswith("unsat-"):
        expected = "unsat"
    elif kind == "sat-model":
        expected = "sat"
    elif kind == "unknown":
        expected = "unknown"
    else:
        raise ExecutionError("unrecognized evidence family")
    if responses != [expected] or lines[-1] != expected:
        raise ExecutionError("expected one final verdict consistent with evidence")
    # The observation dict is DELIBERATELY unchanged by the new field: it is
    # digested into a receipt, so a new key here would restate every committed
    # receipt's hash. The regex tolerates `trusted=`; the receipt does not learn
    # about it.
    return {
        "verdict": lines[-1],
        "evidence_label": match.group("kind"),
        "certified": match.group("certified") == "1",
        "recheck": match.group("recheck"),
        "arena": match.group("arena"),
    }


def run_smt_registered(operation: dict[str, Any]) -> dict[str, Any]:
    executor = operation["executor"]
    if executor["driver"] != "axeyum-bench/smtcomp-evidence-v1":
        raise ExecutionError(f"unsupported execution driver {executor['driver']!r}")
    artifact = executor["input_artifact"]
    if os.environ.get("AXEYUM_SMTCOMP_CLI"):
        raise ExecutionError(
            "authoritative execution forbids the AXEYUM_SMTCOMP_CLI override"
        )
    command = [
        "cargo",
        "run",
        "--release",
        "-q",
        "-p",
        "axeyum-bench",
        "--example",
        "smtcomp_cli",
        "--",
        "--evidence",
        artifact,
    ]
    try:
        completed = subprocess.run(
            command,
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=executor["timeout_seconds"],
        )
    except subprocess.TimeoutExpired as error:
        raise ExecutionError(
            f"registered operation exceeded {executor['timeout_seconds']} seconds"
        ) from error
    if completed.returncode != 0:
        diagnostic = completed.stderr.strip().splitlines()
        suffix = diagnostic[-1] if diagnostic else "no diagnostic"
        raise ExecutionError(
            f"registered executor exited {completed.returncode}: {suffix}"
        )
    return parse_observation(completed.stdout)


def formal_type(fact: dict[str, Any]) -> str:
    statement = (fact.get("formal") or {}).get("statement")
    if not isinstance(statement, str) or " : " not in statement:
        raise ExecutionError("kernel operation fact has no theorem type")
    return statement.split(" : ", 1)[1]


def theorem_candidate(fact_sha256: str, role: str) -> str:
    if not re.fullmatch(r"[0-9a-f]{64}", fact_sha256):
        raise ExecutionError("candidate source fact digest is invalid")
    return f"Autogenesis.Authoritative.E{fact_sha256[:16]}.{role}"


def induction_catalog(
    fact: dict[str, Any], candidate: str, denied_theorems: list[str]
) -> dict[str, Any]:
    arity = len((fact.get("formal") or {}).get("free_symbols") or [])
    if arity < 1:
        raise ExecutionError("kernel executor target has no formal binder")
    catalog: dict[str, Any] = {
        "schema_version": 1,
        "kind": "axeyum-authoritative-kernel-goal-catalog",
        "phase": "pre_b",
        "proof_bodies_included": False,
        "denied_theorems": denied_theorems,
        "target": {
            "name": candidate,
            "arity": arity,
            "canonical_type": formal_type(fact),
            "source_fact_id": fact["id"],
        },
    }
    catalog["catalog_sha256"] = digest(catalog)
    return catalog


def load_episode_trigger(
    *,
    bundle: pathlib.Path,
    frontier: dict[str, Any],
    facts: dict[str, dict[str, Any]],
    registry: dict[str, Any],
    operation: dict[str, Any],
) -> dict[str, Any]:
    paths = {
        "frontier_before": bundle / "frontier-before.json",
        "execution": bundle / "execution.json",
        "transaction": bundle / "transaction.json",
        "event": bundle / "admission-event.json",
        "readiness": bundle / "readiness.json",
    }
    missing = sorted(name for name, path in paths.items() if not path.is_file())
    if missing:
        raise ExecutionError(f"episode trigger bundle is missing {missing}")
    try:
        values = {name: json.loads(path.read_text()) for name, path in paths.items()}
    except (OSError, json.JSONDecodeError) as error:
        raise ExecutionError(f"episode trigger bundle is unreadable: {error}") from error
    premise_execution = values["execution"]
    frontier_before = values["frontier_before"]
    transaction = values["transaction"]
    event = values["event"]
    readiness = values["readiness"]
    execution_sha = verify_content_addressed(
        premise_execution, "execution_sha256", "premise execution"
    )
    transaction_sha = verify_content_addressed(
        transaction, "transaction_sha256", "premise transaction"
    )
    event_sha = verify_content_addressed(event, "event_sha256", "premise event")
    readiness_sha = verify_content_addressed(
        readiness, "readiness_delta_sha256", "premise readiness"
    )
    executor = operation["executor"]
    premise_id = executor["premise_fact_id"]
    target_id = executor["input_fact_id"]
    premise_operation_id = executor["premise_operation_id"]
    premise_identity = premise_execution.get("identity")
    transaction_identity = transaction.get("identity")
    readiness_identity = readiness.get("identity")
    if not all(
        isinstance(value, dict)
        for value in (premise_identity, transaction_identity, readiness_identity)
    ):
        raise ExecutionError("episode trigger identities are malformed")
    registry_sha = digest(registry)
    if (
        premise_identity.get("fact_id") != premise_id
        or premise_identity.get("operation_id") != premise_operation_id
        or premise_identity.get("operation_registry_sha256") != registry_sha
        or transaction_identity.get("fact_id") != premise_id
        or transaction_identity.get("execution_sha256") != execution_sha
        or transaction_identity.get("before_fact_sha256")
        != premise_identity.get("fact_sha256")
        or readiness_identity.get("transaction_sha256") != transaction_sha
        or readiness_identity.get("execution_sha256") != execution_sha
        or readiness_identity.get("durable_admission_event_sha256") != event_sha
        or readiness_identity.get("before_frontier_sha256")
        != premise_identity.get("frontier_sha256")
        or readiness_identity.get("after_frontier_sha256")
        != frontier.get("frontier_sha256")
    ):
        raise ExecutionError("episode trigger identity chain is inconsistent")
    apply_module = load_module(
        "apply_for_episode_trigger", APPLY_TRANSACTION_SCRIPT
    )
    if event != apply_module.build_admission_event(transaction):
        raise ExecutionError("episode trigger event does not match its transaction")
    premise_fact = facts.get(premise_id)
    target_fact = facts.get(target_id)
    after_fact = (transaction.get("authoritative_write") or {}).get("after_fact")
    if (
        premise_fact != after_fact
        or digest(premise_fact) != transaction_identity.get("after_fact_sha256")
        or not isinstance(target_fact, dict)
        or premise_id not in target_fact.get("depends_on", [])
    ):
        raise ExecutionError("episode trigger does not establish the target dependency")
    premise_rows = [
        row
        for row in premise_fact.get("evidence", [])
        if isinstance(row.get("checker_operation"), dict)
        and row["checker_operation"].get("id") == premise_operation_id
    ]
    if (
        len(premise_rows) != 1
        or premise_rows[0]["checker_operation"].get("execution_sha256")
        != execution_sha
    ):
        raise ExecutionError("admitted premise does not bind the trigger execution")
    readiness_module = load_module(
        "readiness_for_episode_trigger", READINESS_SCRIPT
    )
    try:
        before_facts, before_registry = readiness_module.repository_inputs_from_execution(
            premise_execution
        )
        expected_readiness = readiness_module.build_authoritative_delta(
            transaction=transaction,
            admission_event=event,
            execution=premise_execution,
            frontier_before=frontier_before,
            frontier_after=frontier,
            before_facts=before_facts,
            facts=facts,
            registry=before_registry,
        )
    except readiness_module.ReadinessError as error:
        raise ExecutionError(f"episode trigger readiness replay failed: {error}") from error
    if readiness != expected_readiness:
        raise ExecutionError("episode trigger readiness is stale or mutated")
    if (
        readiness.get("mode") != "authoritative-ledger"
        or readiness.get("newly_ready") != [target_id]
        or readiness.get("cause")
        != {"event_type": "fact-admitted", "admitted_fact_id": premise_id}
        or readiness.get("authoritative_ledger_writes") != 1
        or readiness.get("fixture_writes") != 0
        or (frontier.get("selection") or {}).get("selected_fact_id") != target_id
    ):
        raise ExecutionError("episode trigger does not uniquely authorize selected A")
    return {
        "premise_fact_id": premise_id,
        "premise_operation_id": premise_operation_id,
        "premise_source_commit": premise_identity["git_commit"],
        "premise_before_fact_sha256": transaction_identity["before_fact_sha256"],
        "premise_after_fact_sha256": transaction_identity["after_fact_sha256"],
        "premise_execution_sha256": execution_sha,
        "premise_transaction_sha256": transaction_sha,
        "premise_admission_event_sha256": event_sha,
        "readiness_delta_sha256": readiness_sha,
        "frontier_after_sha256": frontier["frontier_sha256"],
    }


def episode_state_commit(trigger: dict[str, Any]) -> str:
    """Create a deterministic Git object for the verified post-B/pre-A state.

    The branch, worktree, and real index are untouched. The resulting commit is
    retained by the experiment bundle and gives downstream readiness replay a
    complete ledger pre-state rather than pretending the dirty ledger equals
    its source commit.
    """
    source_commit = trigger.get("premise_source_commit")
    if not isinstance(source_commit, str) or not COMMIT_RE.fullmatch(source_commit):
        raise ExecutionError("episode trigger source commit is invalid")
    head = subprocess.run(
        ["git", "rev-parse", "HEAD"],
        cwd=ROOT,
        check=True,
        capture_output=True,
        text=True,
    ).stdout.strip()
    if head != source_commit:
        raise ExecutionError("episode source HEAD differs from the premise execution")
    premise_path = (
        "artifacts/facts/"
        + trigger["premise_fact_id"].replace("F:", "F-")
        + ".json"
    )
    status = subprocess.run(
        ["git", "status", "--porcelain", "--untracked-files=all"],
        cwd=ROOT,
        check=True,
        capture_output=True,
        text=True,
    ).stdout.splitlines()
    changed_paths = [line[3:] for line in status if len(line) >= 4]
    if changed_paths != [premise_path] or status[0][:2] not in {" M", "M ", "MM"}:
        raise ExecutionError(
            "episode state must differ from source HEAD only at the admitted premise"
        )
    with tempfile.TemporaryDirectory(prefix="axeyum-autogenesis-state-index-") as temporary:
        index = pathlib.Path(temporary) / "index"
        environment = dict(os.environ)
        environment.update(
            {
                "GIT_INDEX_FILE": str(index),
                "GIT_AUTHOR_NAME": "axeyum-autogenesis-state",
                "GIT_AUTHOR_EMAIL": "autogenesis-state@invalid",
                "GIT_AUTHOR_DATE": "2000-01-01T00:00:00Z",
                "GIT_COMMITTER_NAME": "axeyum-autogenesis-state",
                "GIT_COMMITTER_EMAIL": "autogenesis-state@invalid",
                "GIT_COMMITTER_DATE": "2000-01-01T00:00:00Z",
            }
        )
        subprocess.run(
            ["git", "read-tree", head], cwd=ROOT, env=environment, check=True
        )
        subprocess.run(
            ["git", "add", "--", premise_path], cwd=ROOT, env=environment, check=True
        )
        tree = subprocess.run(
            ["git", "write-tree"],
            cwd=ROOT,
            env=environment,
            check=True,
            capture_output=True,
            text=True,
        ).stdout.strip()
        commit = subprocess.run(
            ["git", "commit-tree", tree, "-p", head],
            cwd=ROOT,
            env=environment,
            check=True,
            input=(
                "autogenesis-state: admit "
                + trigger["premise_fact_id"]
                + " via "
                + trigger["premise_admission_event_sha256"]
                + "\n"
            ),
            capture_output=True,
            text=True,
        ).stdout.strip()
    if not COMMIT_RE.fullmatch(commit):
        raise ExecutionError("episode state commit identity is invalid")
    changed = subprocess.run(
        ["git", "diff-tree", "--no-commit-id", "--name-only", "-r", commit],
        cwd=ROOT,
        check=True,
        capture_output=True,
        text=True,
    ).stdout.splitlines()
    retained = subprocess.run(
        ["git", "show", f"{commit}:{premise_path}"],
        cwd=ROOT,
        check=True,
        capture_output=True,
        text=True,
    ).stdout
    if changed != [premise_path] or digest(json.loads(retained)) != trigger.get(
        "premise_after_fact_sha256"
    ):
        raise ExecutionError("episode state commit does not contain the verified premise")
    return commit


def parse_kernel_evidence(raw: str) -> dict[str, str]:
    lines = raw.splitlines()
    if not lines or lines[0] != "AXEYUM_AUTOGENESIS_KERNEL_EVIDENCE_V1":
        raise ExecutionError("kernel executor evidence has the wrong kind")
    fields: dict[str, str] = {}
    for line in lines[1:]:
        key, separator, value = line.partition("\t")
        if not separator or not key or key in fields:
            raise ExecutionError("kernel executor evidence fields are malformed")
        fields[key] = value
    required = {
        "candidate",
        "canonical_type",
        "bundle_sha256",
        "catalog_sha256",
        "attempted",
        "budget",
        "accepted_plan_rank",
        "axiom_footprint",
        "retained_answer_dependencies",
    }
    if set(fields) != required:
        raise ExecutionError("kernel executor evidence fields differ from v1")
    return fields


def run_kernel_registered(operation: dict[str, Any]) -> dict[str, Any]:
    executor = operation["executor"]
    frontier_module = load_module("frontier_for_kernel_execution", FRONTIER_SCRIPT)
    fact = frontier_module.load().get(executor["input_fact_id"])
    if not isinstance(fact, dict):
        raise ExecutionError("kernel executor input fact is absent")
    statement = (fact.get("formal") or {}).get("statement")
    if (
        not isinstance(statement, str)
        or not statement.startswith(f"theorem {executor['target_theorem']} : ")
    ):
        raise ExecutionError("kernel executor target theorem differs from formal.statement")
    target_type = formal_type(fact)
    candidate = theorem_candidate(digest(fact), "premise")
    catalog = induction_catalog(fact, candidate, executor["denied_theorems"])
    proposer = load_module("induction_proposer_for_kernel_execution", INDUCTION_PROPOSER)
    try:
        bundle = proposer.build_bundle(catalog)
        projection = proposer.render_tsv(bundle)
    except (KeyError, TypeError, ValueError) as error:
        raise ExecutionError(f"kernel proposal construction failed: {error}") from error
    with tempfile.TemporaryDirectory(prefix="axeyum-authoritative-kernel-") as temporary:
        temporary_root = pathlib.Path(temporary)
        plans = temporary_root / "plans.tsv"
        evidence = temporary_root / "evidence.tsv"
        plans.write_text(projection)
        if os.environ.get("AXEYUM_AUTOGENESIS_INDUCTION_CHECK"):
            raise ExecutionError(
                "authoritative execution forbids the "
                "AXEYUM_AUTOGENESIS_INDUCTION_CHECK override"
            )
        command = [
            "cargo",
            "run",
            "-q",
            "-p",
            "axeyum-lean-kernel",
            "--example",
            "autogenesis_induction_plan_check",
            "--",
        ]
        command.extend(
            [
                "--plans",
                str(plans),
                "--candidate",
                candidate,
                "--budget",
                str(executor["budget"]),
                "--expect",
                "proved",
                "--bundle-sha256",
                bundle["bundle_sha256"],
                "--catalog-sha256",
                catalog["catalog_sha256"],
                "--evidence-output",
                str(evidence),
            ]
        )
        try:
            completed = subprocess.run(
                command,
                cwd=ROOT,
                capture_output=True,
                text=True,
                timeout=executor["timeout_seconds"],
            )
        except subprocess.TimeoutExpired as error:
            raise ExecutionError("kernel registered operation exceeded its timeout") from error
        if completed.returncode != 0 or not evidence.is_file():
            diagnostic = completed.stderr.strip().splitlines()
            suffix = diagnostic[-1] if diagnostic else "no diagnostic"
            raise ExecutionError(
                f"kernel registered executor exited {completed.returncode}: {suffix}"
            )
        fields = parse_kernel_evidence(evidence.read_text())
    if (
        fields["candidate"] != candidate
        or fields["canonical_type"] != target_type
        or fields["bundle_sha256"] != bundle["bundle_sha256"]
        or fields["catalog_sha256"] != catalog["catalog_sha256"]
        or fields["budget"] != str(executor["budget"])
        or fields["axiom_footprint"] != ""
        or fields["retained_answer_dependencies"] != ""
    ):
        raise ExecutionError("kernel registered evidence differs from the typed request")
    try:
        attempted = int(fields["attempted"])
        accepted_rank = int(fields["accepted_plan_rank"])
    except ValueError as error:
        raise ExecutionError("kernel registered evidence counters are invalid") from error
    return {
        "verdict": "proved",
        "evidence_label": executor["expected_evidence_label"],
        "canonical_type": target_type,
        "axiom_footprint": [],
        "retained_answer_dependencies": [],
        "attempted": attempted,
        "accepted_plan_rank": accepted_rank,
    }


def parse_apply_evidence(raw: str) -> dict[str, str]:
    lines = raw.splitlines()
    if not lines or lines[0] != "AXEYUM_AUTOGENESIS_APPLY_EVIDENCE_V1":
        raise ExecutionError("kernel apply evidence has the wrong kind")
    fields: dict[str, str] = {}
    for line in lines[1:]:
        key, separator, value = line.partition("\t")
        if not separator or not key or key in fields:
            raise ExecutionError("kernel apply evidence fields are malformed")
        fields[key] = value
    required = {
        "candidate",
        "canonical_type",
        "bundle_sha256",
        "catalog_sha256",
        "attempted",
        "budget",
        "accepted_plan_rank",
        "applied_theorem",
        "premise_candidate",
        "premise_attempted",
        "premise_plan_rank",
        "axiom_footprint",
        "retained_answer_dependencies",
    }
    if set(fields) != required:
        raise ExecutionError("kernel apply evidence fields differ from v1")
    return fields


def run_kernel_apply_registered(
    operation: dict[str, Any], trigger: dict[str, Any] | None
) -> dict[str, Any]:
    if trigger is None:
        raise ExecutionError("episode-local apply operation requires a verified B trigger")
    executor = operation["executor"]
    frontier_module = load_module("frontier_for_apply_execution", FRONTIER_SCRIPT)
    facts = frontier_module.load()
    fact = facts.get(executor["input_fact_id"])
    premise_fact = facts.get(executor["premise_fact_id"])
    if not isinstance(fact, dict) or not isinstance(premise_fact, dict):
        raise ExecutionError("apply executor fact or premise is absent")
    statement = (fact.get("formal") or {}).get("statement")
    if (
        not isinstance(statement, str)
        or not statement.startswith(f"theorem {executor['target_theorem']} : ")
    ):
        raise ExecutionError("apply executor target differs from formal.statement")
    if trigger.get("premise_fact_id") != premise_fact["id"]:
        raise ExecutionError("apply trigger names a different premise fact")
    premise_candidate = theorem_candidate(
        trigger["premise_before_fact_sha256"], "premise"
    )
    target_candidate = theorem_candidate(digest(fact), "consequent")
    premise_catalog = induction_catalog(
        premise_fact, premise_candidate, executor["denied_theorems"]
    )
    induction_proposer = load_module(
        "induction_proposer_for_apply_execution", INDUCTION_PROPOSER
    )
    apply_proposer = load_module("apply_proposer_for_execution", APPLY_PROPOSER)
    try:
        premise_bundle = induction_proposer.build_bundle(premise_catalog)
        premise_projection = induction_proposer.render_tsv(premise_bundle)
        apply_catalog: dict[str, Any] = {
            "schema_version": 1,
            "kind": "axeyum-authoritative-kernel-apply-catalog",
            "phase": "post_b",
            "proof_bodies_included": False,
            "denied_theorems": executor["denied_theorems"],
            "trigger": trigger,
            "target": {
                "name": target_candidate,
                "arity": len((fact.get("formal") or {}).get("free_symbols") or []),
                "canonical_type": formal_type(fact),
                "source_fact_id": fact["id"],
            },
            "entries": [
                {
                    "name": premise_candidate,
                    "arity": len(
                        (premise_fact.get("formal") or {}).get("free_symbols") or []
                    ),
                    "canonical_type": formal_type(premise_fact),
                    "origin": "accepted-episode",
                    "source_fact_id": premise_fact["id"],
                }
            ],
        }
        apply_catalog["catalog_sha256"] = digest(apply_catalog)
        apply_bundle = apply_proposer.build_bundle(apply_catalog)
        apply_projection = apply_proposer.render_tsv(apply_bundle)
    except (KeyError, TypeError, ValueError) as error:
        raise ExecutionError(f"kernel apply proposal construction failed: {error}") from error
    if len(apply_bundle["plans"]) != 1:
        raise ExecutionError("exact apply operation did not produce one episode-local plan")
    with tempfile.TemporaryDirectory(prefix="axeyum-authoritative-apply-") as temporary:
        temporary_root = pathlib.Path(temporary)
        premise_plans = temporary_root / "premise-plans.tsv"
        apply_plans = temporary_root / "apply-plans.tsv"
        evidence = temporary_root / "evidence.tsv"
        premise_plans.write_text(premise_projection)
        apply_plans.write_text(apply_projection)
        if os.environ.get("AXEYUM_AUTOGENESIS_APPLY_CHECK"):
            raise ExecutionError(
                "authoritative execution forbids the AXEYUM_AUTOGENESIS_APPLY_CHECK override"
            )
        command = [
            "cargo",
            "run",
            "-q",
            "-p",
            "axeyum-lean-kernel",
            "--example",
            "autogenesis_apply_plan_check",
            "--",
            "--plans",
            str(apply_plans),
            "--phase",
            "post_b",
            "--candidate",
            target_candidate,
            "--premise-candidate",
            premise_candidate,
            "--premise-plans",
            str(premise_plans),
            "--premise-budget",
            str(executor["premise_budget"]),
            "--premise-bundle-sha256",
            premise_bundle["bundle_sha256"],
            "--premise-catalog-sha256",
            premise_catalog["catalog_sha256"],
            "--budget",
            str(executor["budget"]),
            "--expect",
            "proved",
            "--bundle-sha256",
            apply_bundle["bundle_sha256"],
            "--catalog-sha256",
            apply_catalog["catalog_sha256"],
            "--evidence-output",
            str(evidence),
        ]
        try:
            completed = subprocess.run(
                command,
                cwd=ROOT,
                capture_output=True,
                text=True,
                timeout=executor["timeout_seconds"],
            )
        except subprocess.TimeoutExpired as error:
            raise ExecutionError("kernel apply operation exceeded its timeout") from error
        if completed.returncode != 0 or not evidence.is_file():
            diagnostic = completed.stderr.strip().splitlines()
            suffix = diagnostic[-1] if diagnostic else "no diagnostic"
            raise ExecutionError(
                f"kernel apply executor exited {completed.returncode}: {suffix}"
            )
        fields = parse_apply_evidence(evidence.read_text())
    expected_strings = {
        "candidate": target_candidate,
        "canonical_type": formal_type(fact),
        "bundle_sha256": apply_bundle["bundle_sha256"],
        "catalog_sha256": apply_catalog["catalog_sha256"],
        "budget": str(executor["budget"]),
        "applied_theorem": premise_candidate,
        "premise_candidate": premise_candidate,
        "premise_attempted": str(executor["premise_budget"]),
        "premise_plan_rank": str(executor["premise_budget"]),
        "axiom_footprint": "",
        "retained_answer_dependencies": "",
    }
    if any(fields[key] != value for key, value in expected_strings.items()):
        raise ExecutionError("kernel apply evidence differs from the typed request")
    try:
        attempted = int(fields["attempted"])
        accepted_rank = int(fields["accepted_plan_rank"])
    except ValueError as error:
        raise ExecutionError("kernel apply evidence counters are invalid") from error
    if attempted != executor["budget"] or accepted_rank != executor["budget"]:
        raise ExecutionError("kernel apply evidence did not accept the exact registered plan")
    return {
        "verdict": "proved",
        "evidence_label": executor["expected_evidence_label"],
        "canonical_type": formal_type(fact),
        "axiom_footprint": [],
        "retained_answer_dependencies": [],
        "episode_dependency": premise_candidate,
        "attempted": attempted,
        "accepted_plan_rank": accepted_rank,
        "premise_attempted": executor["premise_budget"],
        "premise_plan_rank": executor["premise_budget"],
    }


def run_registered(
    operation: dict[str, Any],
    trigger: dict[str, Any] | None = None,
    fact: dict[str, Any] | None = None,
) -> dict[str, Any]:
    driver = operation["executor"]["driver"]
    if driver == "axeyum-bench/smtcomp-evidence-v1":
        return run_smt_registered(operation)
    if driver == "axeyum-lean-kernel/nat-zero-add-induction-v1":
        return run_kernel_registered(operation)
    if driver == "axeyum-lean-kernel/nat-mul-one-episode-apply-v1":
        return run_kernel_apply_registered(operation, trigger)
    if driver == "axeyum-lean-import/statement-reflexivity-v1":
        if trigger is not None:
            raise ExecutionError("statement-reflexivity operation rejects a trigger")
        return run_statement_reflexivity_registered(operation)
    if driver == "axeyum-lean-import/checked-theorem-receipt-v1":
        if trigger is not None:
            raise ExecutionError("checked-theorem receipt operation rejects a trigger")
        return run_checked_theorem_receipt_registered(operation)
    if driver == "axeyum-lean-import/dependency-theorem-receipt-v1":
        if trigger is not None:
            raise ExecutionError("dependency-theorem receipt operation rejects a trigger")
        return run_dependency_theorem_receipt_registered(operation)
    if driver == "axeyum-lean-import/sealed-kernel-capsule-v1":
        if trigger is not None:
            raise ExecutionError("sealed kernel capsule operation rejects a trigger")
        return run_sealed_kernel_capsule_registered(operation)
    if driver == "axeyum-lean-import/modeq-family-multi-target-v1":
        if trigger is not None:
            raise ExecutionError(
                "modeq-family multi-target operation rejects a trigger"
            )
        return run_modeq_family_multi_target_registered(operation, fact)
    if driver == "axeyum-lean-import/imported-candidate-family-multi-target-v1":
        if trigger is not None:
            raise ExecutionError("imported-candidate family rejects a trigger")
        return run_imported_candidate_family_registered(operation, fact)
    raise ExecutionError(f"unsupported execution driver {driver!r}")


def build_receipt(
    *,
    frontier: dict[str, Any],
    fact: dict[str, Any],
    operation: dict[str, Any],
    registry: dict[str, Any],
    git_commit: str,
    observation: dict[str, Any],
    trigger: dict[str, Any] | None = None,
) -> dict[str, Any]:
    if not COMMIT_RE.fullmatch(git_commit):
        raise ExecutionError("execution commit is not a full Git identity")
    executor = operation["executor"]
    if executor["driver"] == "axeyum-bench/smtcomp-evidence-v1":
        expected_observation = {
            "verdict": "unsat",
            "evidence_label": executor["expected_evidence_label"],
            "certified": True,
            "recheck": "na",
            "arena": "ok",
        }
        input_identity = {
            "input_artifact_sha256": byte_digest(
                (ROOT / executor["input_artifact"]).read_bytes()
            )
        }
        request_input = {"input_artifact": executor["input_artifact"]}
    elif executor["driver"] == "axeyum-lean-kernel/nat-zero-add-induction-v1":
        expected_observation = {
            "verdict": "proved",
            "evidence_label": executor["expected_evidence_label"],
            "canonical_type": formal_type(fact),
            "axiom_footprint": [],
            "retained_answer_dependencies": [],
            "attempted": executor["budget"],
            "accepted_plan_rank": executor["budget"],
        }
        input_identity = {
            "formal_statement_sha256": byte_digest(
                fact["formal"]["statement"].encode()
            )
        }
        request_input = {
            "target_theorem": executor["target_theorem"],
            "denied_theorems": executor["denied_theorems"],
            "budget": executor["budget"],
        }
    elif executor["driver"] == "axeyum-lean-kernel/nat-mul-one-episode-apply-v1":
        if trigger is None:
            raise ExecutionError("episode-local apply receipt requires its B trigger")
        premise_candidate = theorem_candidate(
            trigger["premise_before_fact_sha256"], "premise"
        )
        expected_observation = {
            "verdict": "proved",
            "evidence_label": executor["expected_evidence_label"],
            "canonical_type": formal_type(fact),
            "axiom_footprint": [],
            "retained_answer_dependencies": [],
            "episode_dependency": premise_candidate,
            "attempted": executor["budget"],
            "accepted_plan_rank": executor["budget"],
            "premise_attempted": executor["premise_budget"],
            "premise_plan_rank": executor["premise_budget"],
        }
        input_identity = {
            "formal_statement_sha256": byte_digest(
                fact["formal"]["statement"].encode()
            ),
            "trigger": trigger,
        }
        request_input = {
            "target_theorem": executor["target_theorem"],
            "premise_fact_id": executor["premise_fact_id"],
            "premise_operation_id": executor["premise_operation_id"],
            "denied_theorems": executor["denied_theorems"],
            "premise_budget": executor["premise_budget"],
            "budget": executor["budget"],
        }
    elif executor["driver"] == "axeyum-lean-import/statement-reflexivity-v1":
        adapter, reflexivity = statement_reflexivity_contract(operation, fact)
        expected_observation = expected_statement_reflexivity_observation(
            operation, fact
        )
        input_identity = {
            "formal_statement_sha256": byte_digest(
                fact["formal"]["statement"].encode()
            ),
            "statement_adapter_manifest_sha256": digest(adapter),
            "reflexivity_manifest_sha256": digest(reflexivity),
            "external_artifact_sha256": adapter["external_artifact"]["sha256"],
        }
        request_input = {
            "statement_adapter_manifest": executor["statement_adapter_manifest"],
            "reflexivity_manifest": executor["reflexivity_manifest"],
            "target_definition": executor["target_definition"],
            "max_binders": executor["max_binders"],
            "max_constructed_nodes": executor["max_constructed_nodes"],
        }
    elif executor["driver"] == "axeyum-lean-import/checked-theorem-receipt-v1":
        manifest, archived = checked_theorem_receipt_contract(operation, fact)
        expected_observation = expected_checked_theorem_receipt_observation(
            operation, fact
        )
        input_identity = {
            "formal_statement_sha256": byte_digest(
                fact["formal"]["statement"].encode()
            ),
            "receipt_manifest_sha256": digest(manifest),
            "receipt_sha256": archived["semantic_theorem_receipt"][
                "receipt_sha256"
            ],
            "observation_sha256": archived["observation_sha256"],
            "source_artifact_sha256": archived["source"]["stream_sha256"],
        }
        request_input = {
            "receipt_manifest": executor["receipt_manifest"],
            "target_definition": executor["target_definition"],
            "receipt_sha256": executor["receipt_sha256"],
        }
    elif executor["driver"] == "axeyum-lean-import/dependency-theorem-receipt-v1":
        manifest, archived = dependency_theorem_receipt_contract(operation, fact)
        expected_observation = expected_dependency_theorem_receipt_observation(
            operation, fact
        )
        exact = archived["dvd_gcd_frontier"]["exact_target"]
        dependency_receipt = exact["semantic_theorem_receipt"]
        input_identity = {
            "formal_statement_sha256": byte_digest(
                fact["formal"]["statement"].encode()
            ),
            "receipt_manifest_sha256": digest(manifest),
            "receipt_observation_sha256": manifest["fibonacci_semantic_receipt"][
                "result_sha256"
            ],
            "receipt_sha256": dependency_receipt["receipt_sha256"],
            "source_artifact_sha256": dependency_receipt["authority"][
                "source_artifact_sha256"
            ],
            "candidate_observation_sha256": dependency_receipt["authority"][
                "candidate_observation_sha256"
            ],
            "dependency_set_sha256": executor["dependency_set_sha256"],
            "transitive_dependency_set_sha256": executor[
                "transitive_dependency_set_sha256"
            ],
        }
        request_input = {
            "receipt_manifest": executor["receipt_manifest"],
            "target_definition": executor["target_definition"],
            "receipt_sha256": executor["receipt_sha256"],
            "dependency_set_sha256": executor["dependency_set_sha256"],
            "transitive_dependency_set_sha256": executor[
                "transitive_dependency_set_sha256"
            ],
        }
    elif executor["driver"] == "axeyum-lean-import/sealed-kernel-capsule-v1":
        checked = sealed_kernel_capsule_contract(operation, fact)
        authority = checked["authority"]
        expected_observation = expected_sealed_kernel_capsule_observation(
            operation, fact
        )
        input_identity = {
            "formal_statement_sha256": authority["formal_statement_sha256"],
            "result_manifest_sha256": authority["result_manifest_sha256"],
            "receipt_sha256": checked["receipt_sha256"],
            "capsule_sha256": authority["capsule_sha256"],
        }
        request_input = {
            "result_manifest": executor["result_manifest"],
            "capsule_path": executor["capsule_path"],
            "capsule_sha256": executor["capsule_sha256"],
            "target_theorem": executor["target_theorem"],
            "goal_sha256": executor["goal_sha256"],
            "declaration_sha256": executor["declaration_sha256"],
            "receipt_sha256": executor["receipt_sha256"],
        }
    elif executor["driver"] == "axeyum-lean-import/modeq-family-multi-target-v1":
        target, adapter, modeq = modeq_family_target_contract(operation, fact)
        expected_observation = expected_modeq_family_target_observation(
            operation, fact
        )
        input_identity = {
            "formal_statement_sha256": byte_digest(
                fact["formal"]["statement"].encode()
            ),
            "target_definition": target["target_definition"],
            "statement_adapter_manifest_sha256": digest(adapter),
            "modeq_manifest_sha256": digest(modeq),
            "external_artifact_sha256": adapter["external_artifact"]["sha256"],
        }
        request_input = {
            # `executor["input_fact_id"]` (merged into `request` below) is the
            # operation's single registered anchor fact, not necessarily the
            # one THIS receipt is for -- a multi-target operation can be
            # dispatched against any of its `targets`. `identity.fact_id` is
            # the authoritative binding; this field exists only so a reader
            # scanning `request` is not misled by `input_fact_id` into
            # thinking this receipt concerns the anchor fact.
            "target_fact_id": fact["id"],
            "statement_adapter_manifest": target["statement_adapter_manifest"],
            "modeq_manifest": target["modeq_manifest"],
            "target_definition": target["target_definition"],
            "max_binders": executor["max_binders"],
        }
    elif executor["driver"] == "axeyum-lean-import/imported-candidate-family-multi-target-v1":
        target, outcome, target_input, candidate_input = (
            imported_candidate_family_target_contract(operation, fact)
        )
        manifest = json.loads((ROOT / executor["receipt_manifest"]).read_text())
        expected_observation = expected_imported_candidate_family_observation(
            operation, fact
        )
        input_identity = {
            "formal_statement_sha256": outcome["formal_statement_sha256"],
            "target_definition": target["target_definition"],
            "receipt_manifest_sha256": digest(manifest),
            "target_artifact_sha256": target_input["sha256"],
            "candidate_artifact_sha256": candidate_input["sha256"],
            "retained_dependency_set_sha256": digest(
                outcome["theorem_dependency_names"]
            ),
        }
        request_input = {
            "target_fact_id": fact["id"],
            "receipt_manifest": executor["receipt_manifest"],
            "target_definition": target["target_definition"],
            "max_binders": executor["max_binders"],
        }
    else:
        raise ExecutionError(f"unsupported execution driver {executor['driver']!r}")
    if observation != expected_observation:
        raise ExecutionError(
            "registered operation observation is not the required source-bound "
            f"result: observed={observation!r}"
        )
    identity_base = {
        "git_commit": git_commit,
        "frontier_sha256": frontier["frontier_sha256"],
        "operation_registry_sha256": digest(registry),
        "fact_id": fact["id"],
        "fact_sha256": digest(fact),
        "operation_id": operation["id"],
        **input_identity,
    }
    identity = dict(identity_base)
    identity["execution_id"] = digest(identity_base)
    receipt: dict[str, Any] = {
        "schema_version": 1,
        "kind": "axeyum-autogenesis-operation-execution",
        "identity": identity,
        "request": {
            "driver": executor["driver"],
            "implementation": executor["implementation"],
            "input_fact_id": executor["input_fact_id"],
            **request_input,
            "timeout_seconds": executor["timeout_seconds"],
        },
        "result": {
            "outcome": "proved",
            "epistemic_status": operation["admission"]["epistemic_status"],
            "proof_route": operation["admission"]["proof_route"],
            "evidence_kind": operation["admission"]["evidence_kind"],
            "axiom_footprint_policy": operation["admission"][
                "axiom_footprint_policy"
            ],
            "axiom_footprint": operation["admission"]["axiom_footprint"],
            "observation": observation,
        },
        "acceptance": {
            "source_bound": True,
            "fresh_arena_rechecked": True,
            "caller_authored_command": False,
        },
    }
    receipt["execution_sha256"] = digest(receipt)
    return receipt


def derive(
    frontier_path: pathlib.Path,
    runner: Callable[..., dict[str, Any]] = run_registered,
    trigger_bundle: pathlib.Path | None = None,
) -> dict[str, Any]:
    frontier = json.loads(frontier_path.read_text())
    fact, operation, registry = selected_inputs(frontier)
    driver = operation["executor"]["driver"]
    if driver == "axeyum-lean-kernel/nat-mul-one-episode-apply-v1":
        if trigger_bundle is None:
            raise ExecutionError("selected A operation requires --trigger-bundle")
        frontier_module = load_module("frontier_for_episode_trigger", FRONTIER_SCRIPT)
        trigger = load_episode_trigger(
            bundle=trigger_bundle,
            frontier=frontier,
            facts=frontier_module.load(),
            registry=registry,
            operation=operation,
        )
        commit = episode_state_commit(trigger)
        observation = runner(operation, trigger)
    else:
        if trigger_bundle is not None:
            raise ExecutionError("selected operation does not accept --trigger-bundle")
        trigger = None
        commit = clean_commit()
        observation = runner(operation, fact=fact)
    return build_receipt(
        frontier=frontier,
        fact=fact,
        operation=operation,
        registry=registry,
        git_commit=commit,
        observation=observation,
        trigger=trigger,
    )


def verify_receipt(actual: dict[str, Any], expected: dict[str, Any]) -> None:
    claimed = actual.get("execution_sha256")
    unsigned = dict(actual)
    unsigned.pop("execution_sha256", None)
    if not isinstance(claimed, str) or digest(unsigned) != claimed:
        raise ExecutionError("execution receipt digest is missing or invalid")
    if actual != expected:
        raise ExecutionError("execution receipt is stale or mutated")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--frontier", required=True, type=pathlib.Path)
    parser.add_argument("--trigger-bundle", type=pathlib.Path)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--output", type=pathlib.Path)
    action.add_argument("--verify", type=pathlib.Path)
    action.add_argument(
        "--dry-run-multi-target",
        action="store_true",
        help=(
            "Independently re-derive the ONE selected fact's proof from a "
            "multi-target operation and report what it would admit. Prints "
            "and exits; does not build or verify a content-addressed "
            "execution receipt, and writes nothing."
        ),
    )
    args = parser.parse_args()
    try:
        if args.dry_run_multi_target:
            if args.trigger_bundle is not None:
                raise ExecutionError("--dry-run-multi-target rejects --trigger-bundle")
            frontier = json.loads(args.frontier.resolve().read_text())
            fact, operation, _registry = selected_inputs(frontier)
            plan = dry_run_multi_target(operation, fact)
            print(
                "AUTOGENESIS_OPERATION_EXECUTION_DRY_RUN|"
                f"would_admit={plan['would_admit_fact_id']}|"
                f"operation={plan['operation_id']}|"
                f"target={plan['target_definition']}|"
                f"goal_sha256={plan['goal_sha256']}|"
                f"proof_sha256={plan['proof_sha256']}|"
                f"other_target_fact_ids={','.join(plan['other_target_fact_ids'])}"
            )
            return 0
        expected = derive(
            args.frontier.resolve(),
            trigger_bundle=(
                args.trigger_bundle.resolve() if args.trigger_bundle is not None else None
            ),
        )
        if args.verify is not None:
            verify_receipt(json.loads(args.verify.read_text()), expected)
            print(f"AUTOGENESIS_OPERATION_EXECUTION_OK|{expected['execution_sha256']}")
        else:
            output = args.output.resolve()
            if output.exists():
                raise ExecutionError(f"refusing to overwrite {output}")
            output.parent.mkdir(parents=True, exist_ok=True)
            output.write_text(json.dumps(expected, indent=2, sort_keys=True) + "\n")
            print(
                f"AUTOGENESIS_OPERATION_EXECUTION|{expected['execution_sha256']}|"
                f"fact={expected['identity']['fact_id']}|"
                f"operation={expected['identity']['operation_id']}|{output}"
            )
        return 0
    except (
        OSError,
        subprocess.SubprocessError,
        json.JSONDecodeError,
        KeyError,
        TypeError,
        ExecutionError,
    ) as error:
        print(f"AUTOGENESIS_OPERATION_EXECUTION_ERROR|{error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
