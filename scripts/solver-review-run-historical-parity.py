"""Capture paired release CLI outcomes using the September parity settings.

Usage: python3 scripts/solver-review-run-historical-parity.py LOGIC RUN_DIRECTORY [--resume]
The run directory holds clean september and december worktrees, their
separate release target directories, and the frozen corpus manifest.
"""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

ARMS = ("september", "december")


def digest(path):
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def verified_prefix(output, sources, revisions, binary_hashes):
    count = 0
    for offset, line in enumerate(output):
        index, position = divmod(offset, 2)
        if index >= len(sources):
            raise SystemExit("retained observations exceed the frozen corpus")
        entry = sources[index]
        arm = (ARMS[::-1] if index % 2 else ARMS)[position]
        row = json.loads(line)
        identity = (index, arm, entry["source"], entry["sha256"], revisions[arm], binary_hashes[arm])
        observed = tuple(row[field] for field in
                         ("index", "arm", "source", "sha256", "revision", "binary_sha256"))
        if identity != observed:
            raise SystemExit(f"retained observation identity differs at row {offset + 1}")
        count = offset + 1
    output.seek(0, os.SEEK_END)
    return count


def main(logic, directory, resume):
    directory = directory.resolve()
    list_name = "list" if logic == "QF_BV" else f"{logic}.list"
    outcome_name = "outcomes.jsonl" if logic == "QF_BV" else f"{logic}.outcomes.jsonl"
    list_path = directory / list_name
    manifest = next(entry for entry in json.loads((directory / "corpus-provenance.json").read_text())
                    if entry["logic"] == logic)
    sources = list_path.read_text().splitlines()
    if digest(list_path) != manifest["list_sha256"] or sources != [
        entry["source"] for entry in manifest["inputs"]
    ]:
        raise SystemExit("list differs from frozen corpus manifest")

    revisions = {
        arm: subprocess.check_output(
            ["git", "-C", directory / arm, "rev-parse", "HEAD"], text=True
        ).strip()
        for arm in ARMS
    }
    binaries = {
        arm: directory / f"{arm}-target/release/examples/smtcomp_cli" for arm in ARMS
    }
    binary_hashes = {arm: digest(binary) for arm, binary in binaries.items()}
    env = {key: value for key, value in os.environ.items() if not key.startswith("AXEYUM_")}
    env["MEM_LIMIT_GB"] = "8"
    env["LC_ALL"] = "C"
    with (
        (directory / outcome_name).open("r+" if resume else "x+", buffering=1) as output,
        tempfile.TemporaryDirectory(dir=directory) as metrics_dir,
    ):
        fcntl.flock(output, fcntl.LOCK_EX | fcntl.LOCK_NB)
        retained = verified_prefix(output, manifest["inputs"], revisions, binary_hashes)
        metrics_path = Path(metrics_dir) / "time"
        for index, entry in enumerate(manifest["inputs"]):
            source = Path(entry["source"])
            source_hash = digest(source)
            if source_hash != entry["sha256"]:
                raise SystemExit(f"source differs from frozen manifest at index {index}")
            order = ARMS[::-1] if index % 2 else ARMS
            for position, arm in enumerate(order):
                if index * 2 + position < retained:
                    continue
                metrics_path.unlink(missing_ok=True)
                command = [
                    "/usr/bin/time", "-q", "-f", "%U %S %M", "-o", metrics_path,
                    "timeout", "29", directory / "september/scripts/mem-run.sh",
                    binaries[arm], source, "--timeout-ms", "24000",
                ]
                start = time.monotonic_ns()
                result = subprocess.run(command, capture_output=True, text=True,
                                        errors="replace", env=env)
                elapsed = time.monotonic_ns() - start
                metrics = metrics_path.read_text().split() if metrics_path.exists() else []
                if len(metrics) != 3:
                    raise SystemExit(f"missing GNU time metrics at index {index} ({arm}); "
                                     "capture can resume from the retained prefix")
                user_cpu, system_cpu, peak_rss = metrics
                verdicts = [
                    line for line in result.stdout.splitlines()
                    if line in {"sat", "unsat", "unknown"}
                ]
                row = dict(index=index, source=str(source), sha256=source_hash, arm=arm,
                           revision=revisions[arm], binary_sha256=binary_hashes[arm],
                           elapsed_ns=elapsed, exit=result.returncode,
                           user_cpu_seconds=float(user_cpu), system_cpu_seconds=float(system_cpu),
                           peak_rss_kib=int(peak_rss),
                           verdict=verdicts[-1] if verdicts else None,
                           stdout=result.stdout, stderr=result.stderr)
                print(json.dumps(row), file=output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("logic")
    parser.add_argument("run_directory", type=Path)
    parser.add_argument("--resume", action="store_true")
    arguments = parser.parse_args()
    main(arguments.logic, arguments.run_directory, arguments.resume)
