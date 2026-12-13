#!/usr/bin/env python3
"""Materialize the preregistered synthetic QF_BV routing evaluation."""
from hashlib import sha256
import json
from pathlib import Path


ROOT = Path("bench-results/solver-review-c/joint/generated-routing-holdout")
FAMILIES = {
    "add-sub-inverse": ("(bvsub (bvadd x y) y)", "x"),
    "de-morgan": ("(bvnot (bvand x y))", "(bvor (bvnot x) (bvnot y))"),
    "multiplication-distribution": (
        "(bvmul x (bvadd y z))", "(bvadd (bvmul x y) (bvmul x z))"
    ),
    "rotate-inverse": ("((_ rotate_right 3) ((_ rotate_left 3) x))", "x"),
}


def generate():
    files = []
    for family, (left, right) in FAMILIES.items():
        for width in (8, 16, 32):
            for verdict in ("sat", "unsat"):
                # In the SAT arm the identity holds and flipping bit zero
                # forces a difference. The all-zero assignment is a witness.
                compared = f"(bvxor {right} (_ bv1 {width}))" if verdict == "sat" else right
                source = (
                    f"(set-logic QF_BV)\n(set-info :status {verdict})\n"
                    + "".join(f"(declare-const {name} (_ BitVec {width}))\n" for name in "xyz")
                    + f"(assert (distinct {left} {compared}))\n(check-sat)\n"
                ).encode()
                path = Path(family) / f"{width}-{verdict}.smt2"
                dest = ROOT / "inputs" / path
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(source)
                files.append(dict(path=path.as_posix(), sha256=sha256(source).hexdigest(),
                                  bytes=len(source), family=family, expected=verdict))
    assert len({member["sha256"] for member in files}) == 24
    membership = dict(corpus="generated modular word identities", source_root=str(ROOT / "inputs"),
                      files=files)
    (ROOT / "membership.json").write_text(json.dumps(membership, indent=2) + "\n")


if __name__ == "__main__":
    generate()
