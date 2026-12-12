"""Compare two release input_inventory executables on controlled binding depth."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    args = parser.parse_args()
    attempt = runpy.run_path(str(Path(__file__).with_name("solver-review-inputs.py")))["attempt"]
    binaries = [args.before.resolve(), args.after.resolve()]
    hashes = [hashlib.sha256(p.read_bytes()).hexdigest() for p in binaries]
    with tempfile.TemporaryDirectory() as directory:
        for depth in (1000, 2000, 4000, 8000):
            path = Path(directory) / "nested.smt2"
            # Each RHS misses all locals, then resolves to the global.
            text = ("(set-logic QF_UF)(declare-const a Bool)(assert "
                    + "".join(f"(let ((x{i} a)) " for i in range(depth))
                    + f"(and x0 x{depth - 1})" + ")" * depth + ")(check-sat)")
            path.write_text(text)
            source = hashlib.sha256(text.encode()).hexdigest()
            for block in range(3):
                for index, arm in enumerate((0, 1, 1, 0)):
                    row = attempt(binaries[arm], str(path), 12)
                    if (row["parse"] != "typed" or row["parser_checks"] != 1
                            or row["sha256"] != source):
                        raise ValueError(row)
                    print(json.dumps(dict(depth=depth, block=block, index=index, arm=arm,
                                          binary_sha256=hashes[arm], sha256=source,
                                          wall_ns=row["wall_ns"])), flush=True)


if __name__ == "__main__":
    main()
