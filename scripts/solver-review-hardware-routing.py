#!/usr/bin/env python3
"""Execute the registered hardware routing comparison using the locked release CLI."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time


MEMBERSHIP = Path("bench-results/solver-review-c/joint/hardware-routing/membership.json")
EAGER = "sat-bv"
LAZY = "lazy-bv"
ADDRESS_LIMIT = 8 * 1024**3
SOLVE_FLAGS = [
    "--logic", "QF_BV", "--jobs", "1", "--rewrite", "off", "--query-plan", "full",
    "--timeout-ms", "3000", "--node-budget", "200000", "--cnf-var-budget", "2000000",
    "--cnf-clause-budget", "5000000",
]
PROOF_FLAGS = [
    "--prove-unsat", "--certify-end-to-end-unsat", "--end-to-end-deadline-ms", "10000",
    "--end-to-end-process-timeout-ms", "15000",
]


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def run(binary, source, arm, out, env):
    out.mkdir()
    artifact = out / "bench.json"
    rss = out / "rss-kib.txt"
    proof = arm == "eager-proof"
    with tempfile.TemporaryDirectory(prefix="axeyum-hardware-") as tmp:
        directory = Path(tmp)
        (directory / source.name).symlink_to(source)
        command = [
            str(binary), str(directory), "--backend", EAGER if proof else arm,
            "--out", str(artifact), *SOLVE_FLAGS, *(PROOF_FLAGS if proof else []),
        ]
        wrapped = [
            "/usr/bin/time", "-o", str(rss), "-f", "%M",
            "timeout", "--verbose", "--signal=KILL", "15s",
            "prlimit", "--core=0", f"--as={ADDRESS_LIMIT}", "--",
            *command,
        ]
        start = time.monotonic_ns()
        with (out / "stdout.log").open("wb") as stdout, (out / "stderr.log").open("wb") as stderr:
            status = subprocess.run(wrapped, stdout=stdout, stderr=stderr, env=env, check=False)
        elapsed = time.monotonic_ns() - start
    counts = [int(line) for line in rss.read_text().splitlines() if line.isdecimal()]
    watchdog = b"timeout: sending signal KILL" in (out / "stderr.log").read_bytes()
    return dict(arm=arm, command=wrapped, exit_code=status.returncode, watchdog=watchdog,
                wall_ns=elapsed, peak_rss_kib=counts[-1] if counts else None,
                artifact=str(artifact) if artifact.is_file() else None,
                artifact_sha256=digest(artifact) if artifact.is_file() else None)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--membership", type=Path, default=MEMBERSHIP)
    args = parser.parse_args()
    membership = args.membership
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    dirty = subprocess.check_output(["git", "status", "--porcelain", "--", "crates",
                                     "Cargo.toml", "Cargo.lock", ".cargo", "rust-toolchain.toml",
                                     str(membership), str(Path(__file__))])
    if dirty:
        parser.error("expected a clean solver, runner and membership revision")
    build = ["cargo", "build", "--locked", "--release", "-p", "axeyum-bench", "--bin",
             "axeyum-bench", "--message-format=json-render-diagnostics"]
    messages = map(json.loads, subprocess.check_output(build, text=True).splitlines())
    binary, = (Path(item["executable"]).resolve(strict=True) for item in messages
               if item.get("executable") and item.get("target", {}).get("name") == "axeyum-bench"
               and item["target"]["kind"] == ["bin"])
    manifest = json.loads(membership.read_bytes())
    root = Path(manifest["source_root"]).resolve(strict=True)
    members = sorted(manifest["files"], key=lambda member: member["path"])
    if len(members) != 24 or len({member["path"] for member in members}) != 24:
        parser.error("unexpected cohort size or duplicate paths")
    env = {key: value for key, value in os.environ.items() if not key.startswith("AXEYUM_")}
    env["LC_ALL"] = "C"
    out = args.output.resolve()
    out.mkdir()
    provenance = dict(revision=revision, build=build, binary_sha256=digest(binary),
                      membership_sha256=digest(membership), host=os.uname().nodename)
    with (out / "trials.jsonl").open("w") as sink:
        for index, member in enumerate(members):
            source = (root / member["path"]).resolve(strict=True)
            if not source.is_relative_to(root) or digest(source) != member["sha256"]:
                raise ValueError(f"source membership mismatch: {source}")
            first, second = (EAGER, LAZY) if index % 2 == 0 else (LAZY, EAGER)
            for trial, arm in enumerate((first, second, second, first, "eager-proof")):
                result = run(binary, source, arm, out / f"{index:02d}-{trial}", env)
                print(json.dumps({**provenance, **member, "trial": trial, **result}), file=sink,
                      flush=True)
    final_revision = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    if (final_revision != revision or digest(binary) != provenance["binary_sha256"]
            or digest(membership) != provenance["membership_sha256"]):
        raise ValueError("revision, binary or membership changed during the comparison")


if __name__ == "__main__":
    main()
