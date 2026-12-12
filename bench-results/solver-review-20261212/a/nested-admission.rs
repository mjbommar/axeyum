use axeyum_ir::{ArraySortKey as Key, Sort, TermArena};
use std::{hint::black_box, time::Instant};

fn main() {
    for depth in [1, 64, 1024, 16384] {
        for round in 0..5 {
            let mut arena = TermArena::new();
            let start = Instant::now();
            let mut id = arena.intern_array_sort(Key::Bool, Key::Float { exp: 8, sig: 24 });
            for _ in 1..depth {
                id = arena.intern_array_sort(Key::Array(id), Key::Array(id));
            }
            let intern_ns = start.elapsed().as_nanos();
            let sort = Sort::Array {
                index: Key::Bool,
                element: Key::Array(id),
            };
            let start = Instant::now();
            for _ in 0..100_000 {
                black_box(arena.declare("a", black_box(sort)).unwrap());
            }
            println!(
                "{depth}\t{round}\t{intern_ns}\t{}",
                start.elapsed().as_nanos()
            );
        }
    }
}
