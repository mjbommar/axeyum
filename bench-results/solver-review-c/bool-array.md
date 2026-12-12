# Bounded check for issue5925

At `ee75bd092` parse the exact issue5925 input in the 88-source manifest.
The bits in the [table](bool-array.txt) read d, c, b, a(true), a(false)
from left to right. Each row shows the four evaluated assertions in order.
Every total function Bool → Bool occurs once for each scalar assignment.
The first store chain is false at both points. Hence its equality with the
right store forces c false and a(!b) false. With b true the third assertion
then forces d false. The fourth assertion requires d true.

Save the Rust block as `/tmp/c-boolarray.rs`. In a clean release build
directory run the commands below. This checks the original terms using the
Axeyum evaluator, including extensional equality, and compares every bit
against a direct expression. The last line also checks each premise deletion.
This is a fixture-specific enumeration outside the evidence API.

```sh
set -eu
cargo build --locked --release -p axeyum-solver --features full --example review_evidence
deps=target/release/deps
rustc --edition 2024 -O -L dependency="$deps" --extern axeyum_ir=$(echo "$deps"/libaxeyum_ir-*.rlib) --extern axeyum_solver=$(echo "$deps"/libaxeyum_solver-*.rlib) --extern axeyum_smtlib=$(echo "$deps"/libaxeyum_smtlib-*.rlib) /tmp/c-boolarray.rs -o /tmp/c-boolarray
/tmp/c-boolarray corpus/regression/cvc5/qf_abv/*issue5925.smt2 > /tmp/c-boolarray.txt
diff -u bench-results/solver-review-c/bool-array.txt /tmp/c-boolarray.txt
```

```rust
use axeyum_ir::{ArraySortKey, Assignment, GenericArrayValue, Value, eval};
use axeyum_solver::smtlib::smtlib_query_assertions;

fn main() {
    let text = std::fs::read_to_string(std::env::args().nth(1).unwrap()).unwrap();
    let script = axeyum_smtlib::parse_script(&text).unwrap();
    let terms = smtlib_query_assertions(&script).unwrap();
    assert_eq!(terms.len(), 4);
    assert_eq!(script.arena.symbols().count(), 4);
    let mut matches = [0; 5];
    for mask in 0..32 {
        let bit = |n: u32| mask & (1 << n) != 0;
        let table = GenericArrayValue::constant(
            ArraySortKey::Bool,
            ArraySortKey::Bool,
            Value::Bool(bit(0)),
        )
        .store(Value::Bool(true), Value::Bool(bit(1)));
        let mut values = Assignment::new();
        for (symbol, name, _) in script.arena.symbols() {
            values.set(
                symbol,
                match name {
                    "a" => Value::GenericArray(table.clone()),
                    "b" => Value::Bool(bit(2)),
                    "c" => Value::Bool(bit(3)),
                    "d" => Value::Bool(bit(4)),
                    _ => panic!("unexpected declaration"),
                },
            );
        }
        let checks = terms
            .iter()
            .map(|&id| match eval(&script.arena, id, &values).unwrap() {
                Value::Bool(value) => value,
                _ => panic!("non-Boolean assertion"),
            })
            .collect::<Vec<_>>();
        let [a0, a1, b, c, d] = [0, 1, 2, 3, 4].map(bit);
        assert_eq!(
            checks,
            [
                !c && !(if b { a0 } else { a1 }),
                b,
                d == if c { a1 } else { a0 },
                d
            ]
        );
        for (omit, count) in matches.iter_mut().enumerate() {
            *count += usize::from(
                checks
                    .iter()
                    .enumerate()
                    .all(|(i, &pass)| i == omit || pass),
            );
        }
        println!("{mask:05b} {checks:?}");
    }
    println!("models after omitting assertions 0..3, then none: {matches:?}");
    assert_eq!(matches[4], 0);
    assert!(matches[..4].iter().all(|&n| n > 0));
}
```
