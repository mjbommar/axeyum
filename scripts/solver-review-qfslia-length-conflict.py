"""Check the source length contradiction in historical str_replace_all62.smt2."""
from hashlib import sha256
from pathlib import Path
import re
import sys

# Each exact asserted implication forces the next concatenation when the
# enclosing Boolean is true. The retained operand links to the next row.
SOURCE_SHA256 = "809a8be8c55eaf12e7ea28565a7e8a64f4fc33a2f82b8aa497eabeee41fc5953"
CHAIN = (
    ("x_36", "x_35", "x_34"),
    ("x_35", "x_32", "x_31"),
    ("x_32", "x_27", "x_26"),
    ("x_26", "x_22", "literal_24"),
    ("x_22", "literal_19", "sigmaStar_n0"),
)


def check(source):
    assertions = {line.strip() for line in source.splitlines()}
    if "(assert (and (= sink x_36) (= sink atk_sink) b_x_36))" not in assertions:
        raise SystemExit("missing sink equality or activation")
    for parent, left, right in CHAIN:
        premise = f"(assert (= b_{parent} (and (= {parent} (str.++ {left} {right}) ) b_{left} b_{right}) ))"
        if premise not in assertions:
            raise SystemExit(f"missing activated concatenation for {parent}")

    literal = re.search(
        r'^\(assert \(and b_literal_19 \(= literal_19 "((?:\\x[0-9a-fA-F]{2})+)"\)\)\)$',
        source, re.MULTILINE,
    )
    if literal is None:
        raise SystemExit("missing fixed hexadecimal literal")
    # Every group contributes at least one code point, both under literal
    # backslash spelling and under the benchmark's byte-escape convention.
    lower_bound = len(literal[1]) // 4
    if "(assert (> 40 (+ (str.len x_18) (str.len sink)) ) )" not in assertions:
        raise SystemExit("missing strict upper bound on the length sum")
    if lower_bound < 40:
        raise SystemExit("literal is too short to prove the length conflict")
    return lower_bound


if __name__ == "__main__":
    raw = Path(sys.argv[1]).read_bytes()
    digest = sha256(raw).hexdigest()
    if digest != SOURCE_SHA256:
        raise SystemExit("unexpected source digest")
    length = check(raw.decode("utf-8"))
    print(f"source_sha256={digest}")
    print(f"len(sink) >= {length}, but len(x_18) + len(sink) < 40")
