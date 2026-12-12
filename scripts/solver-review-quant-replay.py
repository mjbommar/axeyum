"""Probe quantified source evidence and both polarities of the replacement."""
from pathlib import Path
import json
import runpy
import subprocess
import tempfile

base = Path(__file__).parent
controls = runpy.run_path(str(base / "solver-review-quant-controls.py"))
driver = runpy.run_path(str(base / "solver-review-evidence.py"))
pairs = driver["PAIRS"]


def main():
    revision = pairs["revision"]()
    artifacts = subprocess.check_output([
        "cargo", "build", "--locked", "--release", "-p", "axeyum-solver", "--features", "full",
        "--example", "review_evidence", "--message-format=json-render-diagnostics"], text=True)
    records = list(map(json.loads, artifacts.splitlines()))
    original, = [r["executable"] for r in records if r.get("executable") and r["target"]["name"] == "review_evidence"]
    libs = {item["target"]["name"]: Path(file) for item in records
            if item.get("reason") == "compiler-artifact" for file in item["filenames"] if file.endswith(".rlib")}
    probe = Path("crates/axeyum-solver/examples/review_evidence.rs").read_text()
    if probe.count("(assert true)(check-sat)") != 1:
        raise ValueError("replacement probe changed")
    with tempfile.TemporaryDirectory() as tmp:
        negative = Path(tmp) / "negative"
        args = ["rustc", "--edition=2024", "-O", "-o", negative]
        for name in ("axeyum_solver", "axeyum_smtlib", "axeyum_cnf"):
            args.extend(["-L", f"dependency={libs[name].parent}", "--extern", f"{name}={libs[name]}"])
        subprocess.run([*args, "-"], input=probe.replace("(assert true)", "(assert false)").encode(), check=True)
        builds = [pairs["digest"](p) for p in (original, negative)]
        for name, (_, category) in sorted(controls["expected"].items()):
            path = controls["root"] / (name + ".smt2")
            reports = [driver["probe"](p, "report", path.read_bytes()) for p in (original, negative)]
            sat = category == "sat-flat-passed"
            for i, report in enumerate(reports):
                expected = "Ok(Verified)" if sat and i == 0 else "Ok(Failed)"
                if (report["status"] != "returned" or report["fresh"] != "Ok(Verified)"
                        or report["retained"] != "Ok(Verified)" or report["changed"] != expected
                        or (report["kind"] == "sat-model") != sat):
                    raise ValueError(f"failed replay {path}: {report}")
            print(json.dumps(dict(path=str(path), sha256=pairs["digest"](path), revision=revision,
                                  binary_sha256=builds, replace_true=reports[0], replace_false=reports[1])))
    if pairs["revision"]() != revision:
        raise ValueError("changed build")


if __name__ == "__main__":
    main()
