use axeyum_ir::{Sort, TermArena};
use axeyum_solver::{
    CheckResult, SolverConfig, check_auto, check_model, check_qf_lia_online,
    check_qf_lia_online_cdclt, check_qf_lra_online, check_qf_lra_online_cdclt,
    check_with_lia_simplex, check_with_lra,
};
use std::time::{Duration, Instant};
fn main() {
    let cfg = SolverConfig::default().with_timeout(Duration::from_secs(2));
    println!("domain\tscale\tlo\thi\tstrict\tmode\texpected\tactual\treplay\telapsed_ns");
    let mut errors = 0;
    for real in [false, true] {
        for scale in [-3_i128, 2] {
            for lo in -4_i128..=4 {
                for hi in -4_i128..=4 {
                    for strict in 0..4 {
                        let left = strict & 1 != 0;
                        let right = strict & 2 != 0;
                        // A nonzero scale is surjective on the reals. For the
                        // integers every feasible x here lies in [-2,2].
                        let expected = if real {
                            lo < hi || (lo == hi && !left && !right)
                        } else {
                            (-2..=2).any(|x| {
                                (if left {
                                    lo < scale * x
                                } else {
                                    lo <= scale * x
                                }) && (if right {
                                    scale * x < hi
                                } else {
                                    scale * x <= hi
                                })
                            })
                        };
                        let mut arena = TermArena::new();
                        let sym = arena
                            .declare("x", if real { Sort::Real } else { Sort::Int })
                            .unwrap();
                        let x = arena.var(sym);
                        let roots = if real {
                            let a = arena.real_ratio(scale, 1);
                            let y = arena.real_mul(a, x).unwrap();
                            let l = arena.real_ratio(lo, 1);
                            let h = arena.real_ratio(hi, 1);
                            [
                                if left {
                                    arena.real_lt(l, y)
                                } else {
                                    arena.real_le(l, y)
                                }
                                .unwrap(),
                                if right {
                                    arena.real_lt(y, h)
                                } else {
                                    arena.real_le(y, h)
                                }
                                .unwrap(),
                            ]
                        } else {
                            let a = arena.int_const(scale);
                            let y = arena.int_mul(a, x).unwrap();
                            let l = arena.int_const(lo);
                            let h = arena.int_const(hi);
                            [
                                if left {
                                    arena.int_lt(l, y)
                                } else {
                                    arena.int_le(l, y)
                                }
                                .unwrap(),
                                if right {
                                    arena.int_lt(y, h)
                                } else {
                                    arena.int_le(y, h)
                                }
                                .unwrap(),
                            ]
                        };
                        for mode in ["direct", "online", "cdclt", "auto"] {
                            let mut copy = arena.clone();
                            let start = Instant::now();
                            let result = match (real, mode) {
                                (true, "direct") => check_with_lra(&copy, &roots),
                                (false, "direct") => check_with_lia_simplex(&copy, &roots),
                                (true, "online") => check_qf_lra_online(&copy, &roots, &cfg),
                                (false, "online") => check_qf_lia_online(&copy, &roots, &cfg),
                                (true, "cdclt") => check_qf_lra_online_cdclt(&copy, &roots, &cfg),
                                (false, "cdclt") => check_qf_lia_online_cdclt(&copy, &roots, &cfg),
                                _ => check_auto(&mut copy, &roots, &cfg),
                            };
                            let elapsed = start.elapsed().as_nanos();
                            let (actual, replay) = match result {
                                Ok(CheckResult::Sat(model)) => (
                                    "sat".to_string(),
                                    match check_model(&arena, &roots, &model) {
                                        Ok(true) => "passed",
                                        Ok(false) => "failed",
                                        Err(_) => "error",
                                    },
                                ),
                                Ok(CheckResult::Unsat) => ("unsat".to_string(), "-"),
                                Ok(CheckResult::Unknown(reason)) => {
                                    (format!("unknown.{:?}", reason.kind), "-")
                                }
                                Err(e) => (format!("error.{e:?}"), "-"),
                            };
                            if (actual == "sat" && (!expected || replay != "passed"))
                                || (actual == "unsat" && expected)
                                || actual.starts_with("error.")
                            {
                                errors += 1;
                            }
                            println!(
                                "{}\t{scale}\t{lo}\t{hi}\t{strict}\t{mode}\t{}\t{actual}\t{replay}\t{elapsed}",
                                if real { "real" } else { "int" },
                                if expected { "sat" } else { "unsat" }
                            );
                        }
                    }
                }
            }
        }
    }
    assert_eq!(errors, 0);
}
