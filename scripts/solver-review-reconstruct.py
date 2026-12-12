"""Exercise the module emitter on the faithful subjects from review C."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

summary = runpy.run_path(str(Path(__file__).with_name("solver-review-evidence-summary.py")))
driver = summary["driver"]
pairs = driver["PAIRS"]
probe = r"""
use axeyum_solver::{LeanModuleContent, prove_unsat_to_lean_module, smtlib::smtlib_query_assertions};
use std::io::Read;

fn main() {
    let mut text = String::new();
    std::io::stdin().read_to_string(&mut text).unwrap();
    let mut script = axeyum_smtlib::parse_script(&text).unwrap();
    let assertions = smtlib_query_assertions(&script).unwrap();
    assert!(!assertions.is_empty());
    let mut changed = script.arena.clone();
    let truth = changed.bool_const(true);
    assert!(prove_unsat_to_lean_module(&mut changed, &[truth]).is_err());
    match prove_unsat_to_lean_module(&mut script.arena, &assertions) {
        Err(e) => println!("declined\t{e:?}"),
        Ok((fragment, source)) => {
            let content = LeanModuleContent::of_module_source(&source);
            assert_eq!(Some(content), fragment.lean_module_content());
            println!("{fragment:?}\t{content:?}");
            print!("{source}");
        }
    }
}
"""


def build(binary):
    artifacts = subprocess.check_output([
        "cargo", "build", "--locked", "--release", "-p", "axeyum-solver", "--features", "full",
        "--example", "review_evidence", "--message-format=json-render-diagnostics"], text=True)
    args = ["rustc", "--edition=2024", "-O", "-o", binary]
    libs = {item["target"]["name"]: Path(file) for item in map(json.loads, artifacts.splitlines())
            if item.get("reason") == "compiler-artifact" for file in item["filenames"] if file.endswith(".rlib")}
    for name in ("axeyum_solver", "axeyum_smtlib"):
        args.extend(["-L", f"dependency={libs[name].parent}", "--extern", f"{name}={libs[name]}"])
    subprocess.run([*args, "-"], input=probe.encode(), check=True)


def main(root):
    load = runpy.run_path(str(Path(__file__).with_name("solver-review-route-coverage.py")))["validated_blocks"]
    expected = {b["path"]: b["sha256"] for b in load(summary["archive"]) if b["category"] == "unsat-unchecked"}
    reports = summary["read"](root / "unsat.jsonl", expected, False)
    revision = pairs["revision"]()
    with tempfile.TemporaryDirectory() as temp:
        binary = Path(temp) / "emit"
        build(binary)
        digest = pairs["digest"](binary)

        def run(path):
            row = reports[path]
            record = dict(path=path, sha256=row["sha256"], revision=revision, binary_sha256=digest)
            if row["report"]["fragment"] == "source":
                return dict(record, outcome="unfaithful")
            try:
                proc = subprocess.run(["prlimit", "--as=8589934592", "--", binary],
                                      input=Path(path).read_bytes(), capture_output=True,
                                      env=pairs["worker_environment"](), timeout=120)
            except subprocess.TimeoutExpired:
                return dict(record, outcome="timeout")
            if proc.returncode:
                return dict(record, outcome="error", exit=proc.returncode, stderr=proc.stderr.decode()[:512])
            header, body = proc.stdout.split(b"\n", 1)
            fragment, detail = header.decode().split("\t", 1)
            if fragment == "declined":
                return dict(record, outcome=fragment, detail=detail, changed="rejected")
            if not body or detail not in ("StructuralAttestation", "TheoryReconstruction"):
                raise ValueError(path)
            return dict(record, outcome=detail, fragment=fragment, changed="rejected",
                        module_bytes=len(body), module_sha256=sha256(body).hexdigest())

        counts = Counter()
        with ThreadPoolExecutor(2) as pool:
            for record in pool.map(run, reports):
                counts[record["outcome"]] += 1
                print(json.dumps(record), flush=True)
        print(counts, file=sys.stderr)
        return int(bool(counts["error"] or counts["timeout"] or revision != pairs["revision"]()))


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1])))
