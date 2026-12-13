"""Run a fixed ABBA diagnostic on all tracked regression scripts.

Build the locked release example via Cargo. Raw JSONL goes to stdout even
for a failed diagnostic. Exit nonzero if any worker failed or any block is
invalid. No output of this script is an UNSAT certificate or human feedback.
"""
from collections import argparse
import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import partial
from hashlib import sha256
import json
import os
import platform
from pathlib import Path
import subprocess
import sys

def revision():
    paths = [".cargo", "crates", "Cargo.toml", "Cargo.lock", "rust-toolchain.toml",
             "scripts/solver-review-pairs.py", "corpus/regression"]
    if subprocess.check_output(["git", "status", "--porcelain", "--", *paths]):
        sys.exit("uncommitted build, diagnostic or regression inputs")
    return subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()


def release_example():
    # Respect CARGO_TARGET_DIR and never silently reuse an arbitrary file
    # left under target/release by another worktree or feature set.
    stream = subprocess.check_output([
        "cargo", "build", "--locked", "--release", "-p", "axeyum-bench",
        "--example", "route_pairs", "--message-format=json-render-diagnostics",
    ], text=True)
    binaries = [Path(item["executable"]) for item in map(json.loads, stream.splitlines())
                if item.get("executable") and item.get("target", {}).get("name") == "route_pairs"
                and item["target"]["kind"] == ["example"]]
    if len(binaries) != 1:
        sys.exit("missing or ambiguous route_pairs build artifact")
    return binaries[0]


JOBS = 4
BUDGET = 3000


def digest(path):
    return sha256(Path(path).read_bytes()).hexdigest()


KINDS = {"Timeout", "ResourceLimit", "MemoryLimit", "NodeBudget", "EncodingBudget", "Incomplete", "Other"}
WIRE_KINDS = {"timeout", "resource-limit", "memory-limit", "node-budget", "encoding-budget", "incomplete", "other"}


# Schema 3 names, kept separate by variant (route_trace.rs).
DECLINES = {
    "budget": {
        "timeout", "resource-limit", "memory-limit", "node-budget", "encoding-budget",
        "nia-relaxation-slice-expired", "nia-refinement-round-cap-reached",
        "square-coefficient-guard-exceeded", "int-box-enumeration-cap-exceeded", "other",
    },
    "unsupported": {
        "backend", "ingest-refusal", "ownership-inconsistency",
        "quant-ownership-decline", "quant-ownership-inconsistency",
    },
    "verifier-rejected": {
        "mbqi-candidate-unchecked", "coercion-relax-coupling-failed", "backend",
        "mbqi-quick-replay-failed", "cas-normal-form-disagreement",
        "cas-divisibility-certificate-failed", "cas-ideal-combination-failed",
        "nia-relaxation-replay-failed", "nia-refinement-no-new-lemma",
        "square-witness-replay-failed", "real-relaxation-sat-does-not-transfer",
    },
}
TRIAL_KEYS = set("path sha256 index block timeout_ms attribution verdict reason "
                 "flat_model_replay solve_ns replay_ns decider_verdict trace".split())


def unique_fields(items):
    fields = dict(items)
    if len(fields) != len(items):
        raise ValueError("duplicate JSON field")
    return fields


def nonempty(value):
    return isinstance(value, str) and bool(value.strip())


def audit_attempt(step, expected):
    """Check the tagged union emitted by RouteAttribution::to_json_with_timing."""
    route = step["route"]
    if (not nonempty(route) or any(c in route for c in "\t\r\n")
            or type(step["elapsed_ns"]) is not int or step["elapsed_ns"] < 0):
        raise ValueError("invalid route or timing")
    keys = {"route", "outcome", "elapsed_ns"}
    tag = step["outcome"]
    if tag == "decided":
        keys.add("verdict")
        if expected is None or step["verdict"] != expected:
            raise ValueError("contradictory or residual decision")
    elif tag == "probe":
        keys.add("detail")
    elif tag == "declined":
        keys.add("reason")
        reason = step["reason"]
        if reason == "incomplete":
            keys.update(("kind", "detail"))
            if step.get("kind") not in WIRE_KINDS:
                raise ValueError("invalid decline kind")
        elif reason in {"budget", "verifier-rejected"} or (
                reason == "unsupported" and "name" in step):
            keys.update(("name", "detail"))
            if step.get("name") not in DECLINES[reason]:
                raise ValueError("invalid decline name")
        elif reason not in {"not-applicable", "unsupported"}:
            raise ValueError("unknown decline reason")
    else:
        raise ValueError("invalid attempt outcome")
    if set(step) != keys or any(not nonempty(step[k]) for k in keys & {"detail", "name"}):
        raise ValueError("wrong attempt payload")


WORD_TRIAL_KEYS = TRIAL_KEYS | {"source_word_replay", "source_word_replay_ns"}
PACKED_TRIAL_KEYS = {"source_packed_replay", "source_packed_replay_ns"}
WORKER_OK = {"sat-flat-passed", "sat-source-word-passed", "unsat-unchecked", "unknown"}


def audit(path, source, rows, *, source_words=False, source_packed=False):
    """Return an evidence category only after checking the individual trials."""
    if len(rows) != 4:
        raise ValueError("incomplete block")
    outcomes = set()
    expected_keys = WORD_TRIAL_KEYS if source_words else TRIAL_KEYS
    if source_packed:
        expected_keys = expected_keys | PACKED_TRIAL_KEYS
    for i, row in enumerate(rows):
        enabled = i in (1, 2)
        if (set(row) != expected_keys or any(type(row[k]) is not int for k in ("index", "block", "timeout_ms"))
                or row["index"] != i or row["block"] != 0 or row["timeout_ms"] != BUDGET
                or row["path"] != path or row["sha256"] != source
                or row["attribution"] is not enabled):
            raise ValueError("trial identity mismatch")
        tag, replay = row["verdict"], row["flat_model_replay"]
        if tag not in {"sat", "unsat", "unknown", "error"}:
            raise ValueError("invalid verdict")
        if replay not in {"passed", "rejected", "error", "unavailable"}:
            raise ValueError("invalid replay status")
        if tag != "sat" and replay != "unavailable":
            raise ValueError("unexpected model replay")
        word = row.get("source_word_replay")
        word_ns = row.get("source_word_replay_ns")
        if source_words and tag == "sat" and replay == "unavailable":
            if (word not in {"passed", "rejected", "unavailable"}
                    or type(word_ns) is not int or word_ns < 0):
                raise ValueError("missing source word replay observation")
        elif word is not None or word_ns is not None:
            raise ValueError("source word replay outside the missing-flat SAT path")
        packed = row.get("source_packed_replay")
        packed_ns = row.get("source_packed_replay_ns")
        if source_packed and tag == "sat" and replay != "unavailable":
            if (packed not in {"passed", "rejected", "unavailable"}
                    or type(packed_ns) is not int or packed_ns < 0):
                raise ValueError("missing source packed replay observation")
            if packed == "rejected":
                raise ValueError("source packed replay rejected")
        elif packed is not None or packed_ns is not None:
            raise ValueError("source packed replay outside the packed SAT path")
        reason = row.get("reason")
        if tag == "unknown":
            if (not isinstance(reason, dict) or set(reason) != {"kind", "detail"}
                    or reason.get("kind") not in KINDS
                    or not nonempty(reason.get("detail"))):
                raise ValueError("unknown without a classified reason")
        elif tag == "error" or replay == "error":
            if not nonempty(reason):
                raise ValueError("missing error detail")
        elif reason is not None:
            raise ValueError("unexpected diagnostic on a decision")
        for key in ("solve_ns", "replay_ns"):
            if key == "replay_ns" and replay == "unavailable":
                if row[key] is not None:
                    raise ValueError("spurious replay timing")
            elif type(row[key]) is not int or row[key] < 0:
                raise ValueError("invalid timing")
        trace = row["trace"]
        expected = tag if enabled and tag in ("sat", "unsat") else None
        if row["decider_verdict"] != expected:
            raise ValueError("decider mismatch")
        if enabled:
            if (not isinstance(trace, dict) or type(trace.get("schema_version")) is not int
                    or trace["schema_version"] != 3 or trace.get("partial") is not False
                    or set(trace) - {"schema_version", "partial", "attempts", "features"}
                    or ("features" in trace and not nonempty(trace["features"]))
                    or not isinstance(trace.get("attempts"), list) or not trace["attempts"]):
                raise ValueError("missing or partial trace")
            decided = False
            for step in trace["attempts"]:
                audit_attempt(step, expected)
                decided |= step["outcome"] == "decided"
            if decided != (expected is not None):
                raise ValueError("wire decision mismatch")
        elif trace is not None:
            raise ValueError("trace while disabled")
        outcomes.add((tag, replay, word, packed))
    if len(outcomes) != 1:
        raise ValueError("verdict or replay changed within block")
    tag, replay, word, _packed = outcomes.pop()
    if word is not None:
        return f"sat-source-word-{word}"
    if tag == "sat":
        return f"sat-flat-{replay}"
    return "unsat-unchecked" if tag == "unsat" else tag


WORKER_POLICY = "axeyum-environment-cleared-v1"


def worker_environment():
    # Hold runtime levers fixed without recording potentially sensitive values.
    return {k: v for k, v in os.environ.items() if not k.startswith("AXEYUM_")}


def run(path, *, binary, source_packed=False):
    source = digest(path)
    record = dict(path=path, sha256=source, category="invalid", rows=[], exit=None)
    try:
        command = [binary]
        if source_packed:
            command.append("--source-packed")
        command.extend((path, str(BUDGET)))
        proc = subprocess.run(command, timeout=60, capture_output=True,
                              text=True, env=worker_environment())
        record["exit"] = proc.returncode
        record["rows"] = [json.loads(line, object_pairs_hook=unique_fields) for line in proc.stdout.splitlines()]
        category = audit(path, source, record["rows"], source_words=True, source_packed=source_packed)
        expected = int(category not in WORKER_OK)
        if proc.returncode != expected:
            raise ValueError("unexpected worker exit")
        record["category"] = category
    except (subprocess.TimeoutExpired, KeyError, TypeError, ValueError) as exc:
        record["failure"] = str(exc)
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-packed", action="store_true")
    args = parser.parse_args()
    commit = revision()
    paths = subprocess.check_output(["git", "ls-files", "-z", "corpus/regression/*.smt2"]).decode().split("\0")[:-1]
    if len(paths) != 221 or len(set(paths)) != len(paths):
        sys.exit("regression population changed")
    binary = release_example()
    provenance = dict(source_words=True, worker_policy=WORKER_POLICY, revision=commit, binary_sha256=digest(binary), jobs=JOBS, worker_timeout_s=60,
                      rustc=subprocess.check_output(["rustc", "-Vv"], text=True).strip(),
                      platform=platform.platform(), lock_sha256=digest("Cargo.lock"))
    if args.source_packed:
        provenance["source_packed"] = True
    if revision() != commit:
        sys.exit("revision changed during build")
    counts = Counter()
    with ThreadPoolExecutor(JOBS) as pool:
        for record in pool.map(partial(run, binary=binary, source_packed=args.source_packed), paths):
            counts[record["category"]] += 1
            print(json.dumps({**provenance, **record}, sort_keys=True), flush=True)
    if revision() != commit or digest(binary) != provenance["binary_sha256"]:
        sys.exit("revision or executable changed")
    print(dict(counts), file=sys.stderr)
    return int(bool(set(counts) - WORKER_OK))


if __name__ == "__main__":
    sys.exit(main())
