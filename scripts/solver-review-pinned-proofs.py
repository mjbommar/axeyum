"""Check source evidence on a frozen diagnostic sample of pinned inputs."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import file_digest, sha256
import json
from pathlib import Path
import runpy
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("membership", type=Path)
    args = parser.parse_args()
    scripts = Path(__file__).parent
    driver = runpy.run_path(str(scripts / "solver-review-evidence.py"))
    trust = runpy.run_path(str(scripts / "solver-review-feedback-evidence.py"))
    revision = driver["PAIRS"]["revision"]
    commit = revision()
    if subprocess.check_output(["git", "status", "--porcelain", "--", __file__, args.membership]):
        raise ValueError("uncommitted diagnostic inputs")
    manifest = args.membership.read_bytes()
    membership = json.loads(manifest)
    if membership["expected_trial_budget_ms"] != 3000:
        raise ValueError("review_evidence uses a 3000 ms budget")
    subjects = membership["subjects"]
    if not subjects or len({row["sha256"] for row in subjects}) != len(subjects):
        raise ValueError("expected a nonempty sample with unique source digests")

    output = subprocess.check_output([
        "cargo", "build", "--locked", "--release", "-p", "axeyum-solver",
        "--features", "full", "--example", "review_evidence",
        "--message-format=json-render-diagnostics",
    ], text=True)
    binary, = (Path(item["executable"]) for item in map(json.loads, output.splitlines())
               if item.get("executable") and item["target"]["name"] == "review_evidence"
               and item["target"]["kind"] == ["example"])
    executable = driver["PAIRS"]["digest"](binary)
    if revision() != commit:
        raise ValueError("revision changed during build")
    trust_ids = trust["registered_trust_ids"](commit)

    def run(subject):
        source = Path(subject["path"]).read_bytes()
        if len(source) != subject["bytes"] or sha256(source).hexdigest() != subject["sha256"]:
            raise ValueError(f"changed input: {subject['path']}")
        report = driver["probe"](binary, "report", source, skip_fragment_scan=True)
        steps = None
        alarm = False
        if report["status"] != "returned":
            classification = "worker-" + report["status"]
            alarm = True
        elif report["kind"] == "sat-model":
            classification = "sat-on-unsat-nomination"
            steps = trust["trust_steps"](report["trust"], trust_ids)
            alarm = True
        elif not driver["acceptable"](report, {"status": "absent"}):
            classification = "replay-control-failed"
            steps = trust["trust_steps"](report["trust"], trust_ids)
            alarm = True
        else:
            steps = trust["trust_steps"](report["trust"], trust_ids)
            classification = report["kind"]
            if report["fresh"] == "Ok(Verified)":
                classification = ("unsat-checked-with-uncertified-trust"
                                  if any(not step["certified"] for step in steps)
                                  else "unsat-checked")
        return dict(**subject, revision=commit, binary_sha256=executable,
                    membership_sha256=sha256(manifest).hexdigest(),
                    solver_timeout_ms=membership["expected_trial_budget_ms"],
                    worker_timeout_s=driver["WATCHDOG"], address_limit=driver["ADDRESS_LIMIT"],
                    jobs=membership["workers"], classification=classification, alarm=alarm,
                    report=report, trust_steps=steps, route_credit=False,
                    human_preferences=0, training_approved=False)

    failed = False
    with ThreadPoolExecutor(membership["workers"]) as pool:
        for result in pool.map(run, subjects):
            print(json.dumps(result, sort_keys=True), flush=True)
            failed |= result["alarm"]
    if revision() != commit or args.membership.read_bytes() != manifest:
        raise ValueError("revision or membership changed during the probe")
    with binary.open("rb") as stream:
        if file_digest(stream, "sha256").hexdigest() != executable:
            raise ValueError("evidence binary changed during the probe")
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
