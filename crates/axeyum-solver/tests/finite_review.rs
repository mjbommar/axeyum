//! Lane A controls. The ignored measurement writes tab-separated rows on stdout.
#![cfg(feature = "full")]

use axeyum_cnf::{
    DEFAULT_PROOF_SAT_CONFLICT_LIMIT, StreamingProofOutcome, VecProofSink,
    solve_with_drat_proof_counted, tseitin_encode, write_drat,
};
use axeyum_ir::{TermArena, TermId, TermStats, Value, eval};
use axeyum_solver::{
    CheckResult, IncrementalBvSolver, SatBvBackend, SolverBackend, SolverConfig, UnsatProof,
    check_auto, check_auto_explained, check_model, solve, solve_lazy_bv_abstraction,
};
use std::time::{Duration, Instant};

const LIMIT: Duration = Duration::from_secs(2);

fn retained(formula: &axeyum_cnf::CnfFormula, sat: bool, keep: bool) {
    use axeyum_cnf::{IncrementalSolveOutcome, NativeIncrementalCdcl};
    let mut engine = NativeIncrementalCdcl::new();
    engine.enable_search_counters();
    engine.set_keep_trail(keep);
    engine.reserve(formula.variable_count());
    for clause in formula.clauses() {
        engine.add_clause(clause.lits());
    }
    for pass in 0..2 {
        let start = Instant::now();
        let result = engine.solve_within(&[], Some(LIMIT), None);
        let elapsed = start.elapsed();
        match result {
            IncrementalSolveOutcome::Sat(values) => {
                assert!(sat && values.satisfies(formula).unwrap());
            }
            IncrementalSolveOutcome::Unsat => assert!(!sat),
            other => panic!("unexpected warm result {other:?}"),
        }
        println!(
            "REUSE\t{keep}\t{pass}\t{}\t{}\t{}\t{}\t{:?}",
            elapsed.as_nanos(),
            engine.last_solve_reused_trail_len(),
            engine.learned_clause_count(),
            engine.last_solve_conflicts(),
            engine.search_counters()
        );
    }
}

fn counted(arena: &TermArena, roots: &[TermId], save: bool) -> bool {
    let start = Instant::now();
    let lower = axeyum_bv::lower_terms(arena, roots).unwrap();
    let bits = lower
        .roots()
        .iter()
        .map(|r| r.bits()[0])
        .collect::<Vec<_>>();
    let encoding = tseitin_encode(lower.aig(), &bits).unwrap();
    let formula = encoding.formula();
    let build = start.elapsed();
    let mut sink = VecProofSink::new();
    let start = Instant::now();
    let (result, counts) = solve_with_drat_proof_counted(
        formula,
        Some(start + LIMIT),
        DEFAULT_PROOF_SAT_CONFLICT_LIMIT,
        &mut sink,
    );
    let search = start.elapsed();
    let start = Instant::now();
    let (sat, lift, evidence) = match result {
        StreamingProofOutcome::Sat(values) => {
            let nodes = encoding
                .aig_node_values_from_assignment(lower.aig(), &values)
                .unwrap();
            let model = lower.assignment_from_aig_values(&nodes).unwrap();
            let lift = start.elapsed();
            for &root in roots {
                assert_eq!(eval(arena, root, &model).unwrap(), Value::Bool(true));
            }
            (true, lift, format!("{:?}", values.values()))
        }
        StreamingProofOutcome::Unsat => {
            let proof = UnsatProof {
                dimacs: formula.to_dimacs(),
                drat: write_drat(sink.steps()),
                lrat: None,
            };
            assert!(proof.recheck_for_bool_terms(arena, roots).unwrap());
            assert!(!proof.recheck_for_bool_terms(arena, &[]).unwrap());
            (false, Duration::ZERO, proof.drat)
        }
        other => panic!("missing baseline decision: {other:?}"),
    };
    let check = start.elapsed().checked_sub(lift).unwrap();
    println!(
        "RAW\t{sat}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
        formula.variable_count(),
        formula.clauses().len(),
        counts.watch_visits,
        counts.decisions,
        counts.propagations,
        counts.conflicts,
        counts.restarts,
        counts.reductions,
        build.as_nanos(),
        search.as_nanos(),
        lift.as_nanos(),
        check.as_nanos()
    );
    for keep in [false, true] {
        retained(formula, sat, keep);
    }
    if save {
        println!(
            "MAP\t{:?}\t{:?}\t{:?}\t{:?}\t{:?}\t{:?}",
            lower.term_bits(),
            lower.symbol_inputs(),
            encoding.variable_bindings(),
            encoding.roots(),
            formula.to_dimacs(),
            evidence
        );
    }
    sat
}

fn check(
    arena: &TermArena,
    roots: &[TermId],
    result: &CheckResult,
    expected: bool,
) -> &'static str {
    match result {
        CheckResult::Sat(model) => {
            assert!(check_model(arena, roots, model).unwrap());
            assert!(expected);
            "sat"
        }
        CheckResult::Unsat => {
            assert!(!expected);
            "unsat"
        }
        CheckResult::Unknown(reason) => panic!("incomplete: {reason:?}"),
    }
}

fn compare(arena: &TermArena, roots: &[TermId], expected: bool, reverse: bool) {
    let cfg = SolverConfig::default().with_timeout(LIMIT);
    let mut modes = [
        "direct",
        "dense",
        "range",
        "inprocess",
        "eager",
        "lazy",
        "auto",
        "trace",
    ];
    if reverse {
        modes.reverse();
    }
    for mode in modes {
        let mut scratch = arena.clone();
        let mut backend = SatBvBackend::new();
        let mut detail = String::new();
        let start = Instant::now();
        let (result, elapsed) = match mode {
            "lazy" => {
                let out = solve_lazy_bv_abstraction(&mut scratch, roots, &cfg).unwrap();
                let elapsed = start.elapsed();
                detail = format!(
                    "ops={} refined={} rounds={}",
                    out.ops_total, out.ops_refined, out.rounds
                );
                (out.result, elapsed)
            }
            "trace" => {
                let (result, trace) = check_auto_explained(&mut scratch, roots, &cfg).unwrap();
                let elapsed = start.elapsed();
                assert!(!trace.is_partial());
                detail = trace.to_json_with_timing();
                (result, elapsed)
            }
            "auto" => (
                check_auto(&mut scratch, roots, &cfg).unwrap(),
                start.elapsed(),
            ),
            "eager" => (solve(&mut scratch, roots, &cfg).unwrap(), start.elapsed()),
            _ => {
                let config = match mode {
                    "dense" => cfg.clone().with_demand_bit_slicing(true),
                    "range" => cfg
                        .clone()
                        .with_range_demand_slicing(axeyum_solver::RangeDemandPolicy::default()),
                    "inprocess" => cfg
                        .clone()
                        .with_cnf_inprocessing(true)
                        .with_prove_unsat(true),
                    _ => cfg.clone(),
                };
                let result = backend.check(arena, roots, &config).unwrap();
                let elapsed = start.elapsed();
                if mode == "inprocess" && matches!(result, CheckResult::Unsat) {
                    let counters = &backend.last_stats().unwrap().backend;
                    assert!(
                        counters.contains(&("unsat_proof_checked_against_original".into(), 1.0))
                    );
                    assert!(
                        !counters
                            .iter()
                            .any(|(key, _)| key == "unsat_proof_checked_against_reduced")
                    );
                }
                if let Some(s) = backend.last_stats() {
                    detail = format!(
                        "translate={} solve={} lift={} {:?}",
                        s.translate.as_nanos(),
                        s.solve.as_nanos(),
                        s.model_lift.as_nanos(),
                        s.backend
                    );
                }
                (result, elapsed)
            }
        };
        let replay = Instant::now();
        let verdict = check(arena, roots, &result, expected);
        let replay = replay.elapsed();
        println!(
            "RUN\t{mode}\t{verdict}\t{}\t{}\t{}\t{detail}",
            elapsed.as_nanos(),
            replay.as_nanos(),
            scratch.len() - arena.len()
        );
    }
    compare_incremental(arena, roots, expected, cfg);
}

fn compare_incremental(arena: &TermArena, roots: &[TermId], expected: bool, cfg: SolverConfig) {
    let mut solver = IncrementalBvSolver::with_config(cfg);
    for &root in roots {
        solver.assert(arena, root).unwrap();
    }
    for step in ["cold", "warm"] {
        let start = Instant::now();
        let result = solver.check(arena).unwrap();
        let elapsed = start.elapsed();
        let replay = Instant::now();
        let verdict = check(arena, roots, &result, expected);
        println!(
            "RUN\t{step}\t{verdict}\t{}\t{}\t0\t{:?}",
            elapsed.as_nanos(),
            replay.elapsed().as_nanos(),
            solver.stats()
        );
    }
}

#[test]
#[ignore = "release diagnostics on the pinned regression population"]
fn regression_matrix() {
    let repo = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut files = Vec::new();
    for dir in ["corpus/regression/qf_bv", "corpus/regression/cvc5/qf_bv"] {
        for entry in repo.join(dir).read_dir().unwrap() {
            let path = entry.unwrap().path();
            if path.extension().is_some_and(|e| e == "smt2") {
                files.push(path);
            }
        }
    }
    files.sort();
    assert_eq!(files.len(), 50);
    for file in files {
        let text = std::fs::read_to_string(&file).unwrap();
        let (script, derived) = match axeyum_smtlib::parse_script(&text) {
            Ok(script) => (script, None),
            Err(axeyum_smtlib::SmtError::Unsupported(op)) if op == "operator `bvite`" => {
                // Diagnostic only. These seven one-bit guards cover the ten
                // inspected cvc5 fixtures. Preserve the original refusal.
                let mut lowered = text;
                for guard in [
                    "c",
                    "c0",
                    "c1",
                    "(bvand (bvnot c0) c1)",
                    "(bvand c0 c1)",
                    "(bvnor c0 c1)",
                    "(bvand c0 (bvnot c1))",
                ] {
                    lowered = lowered.replace(
                        &format!("(bvite {guard} "),
                        &format!("(ite (= {guard} #b1) "),
                    );
                }
                assert!(!lowered.contains("bvite"));
                (
                    axeyum_smtlib::parse_script(&lowered).unwrap(),
                    Some(lowered),
                )
            }
            Err(error) => panic!("{}: {error}", file.display()),
        };
        let roots = &script.assertions;
        assert!(!roots.is_empty());
        let stats = TermStats::compute(&script.arena, roots);
        println!(
            "CASE\t{}\t{}\t{}\t{}",
            file.strip_prefix(&repo).unwrap().display(),
            script.arena.len(),
            stats.dag_nodes,
            stats.tree_nodes
        );
        if let Some(source) = &derived {
            println!("DERIVED\tbvite\t{source:?}");
        }
        let expected = counted(
            &script.arena,
            roots,
            file.starts_with(repo.join("corpus/regression/qf_bv")),
        );
        if derived.is_some() {
            assert!(!expected);
        }
        for reverse in [false, true, true, false] {
            compare(&script.arena, roots, expected, reverse);
        }
    }
}

#[test]
fn multiplication_enumeration_and_scope_recovery() {
    for width in 1..=4 {
        let bound = 1_u128 << width;
        for target in 0..bound {
            let mut arena = TermArena::new();
            let sym = arena.declare("x", axeyum_ir::Sort::BitVec(width)).unwrap();
            let x = arena.var(sym);
            let square = arena.bv_mul(x, x).unwrap();
            let k = arena.bv_const(width, target).unwrap();
            let eq = arena.eq(square, k).unwrap();
            let neg = arena.not(eq).unwrap();
            let sat = (0..bound).any(|n| n * n % bound == target);
            assert_eq!(counted(&arena, &[eq], false), sat);
            compare(&arena, &[eq], sat, false);
            let mut inc = IncrementalBvSolver::new();
            inc.assert(&arena, eq).unwrap();
            inc.push().unwrap();
            inc.assert(&arena, neg).unwrap();
            assert!(matches!(inc.check(&arena).unwrap(), CheckResult::Unsat));
            assert!(inc.pop());
            assert!(matches!(
                inc.check_assuming(&arena, &[neg]).unwrap(),
                CheckResult::Unsat
            ));
            check(&arena, &[eq], &inc.check(&arena).unwrap(), sat);
        }
    }
}

fn scalar_terms(arena: &mut TermArena, width: u32) -> Vec<TermId> {
    let left = arena.bv_var("left", width).unwrap();
    let right = arena.bv_var("right", width).unwrap();
    let zero = arena.bv_const(width, 0).unwrap();
    let first = arena.eq(left, zero).unwrap();
    let second = arena.eq(right, zero).unwrap();
    let mut roots = vec![
        arena.not(first).unwrap(),
        arena.and(first, second).unwrap(),
        arena.or(first, second).unwrap(),
        arena.xor(first, second).unwrap(),
        arena.implies(first, second).unwrap(),
        arena.bv_not(left).unwrap(),
        arena.bv_neg(left).unwrap(),
        arena.ite(first, left, right).unwrap(),
        arena.extract(0, 0, left).unwrap(),
        arena.zero_ext(2, left).unwrap(),
        arena.sign_ext(2, right).unwrap(),
        arena.rotate_left(width + 1, left).unwrap(),
        arena.rotate_right(width + 1, right).unwrap(),
    ];
    for build in [
        TermArena::bv_and,
        TermArena::bv_or,
        TermArena::bv_xor,
        TermArena::bv_nand,
        TermArena::bv_nor,
        TermArena::bv_xnor,
        TermArena::bv_add,
        TermArena::bv_sub,
        TermArena::bv_mul,
        TermArena::bv_udiv,
        TermArena::bv_urem,
        TermArena::bv_sdiv,
        TermArena::bv_srem,
        TermArena::bv_smod,
        TermArena::bv_shl,
        TermArena::bv_lshr,
        TermArena::bv_ashr,
        TermArena::bv_ult,
        TermArena::bv_ule,
        TermArena::bv_ugt,
        TermArena::bv_uge,
        TermArena::bv_slt,
        TermArena::bv_sle,
        TermArena::bv_sgt,
        TermArena::bv_sge,
        TermArena::eq,
        TermArena::bv_comp,
        TermArena::concat,
    ] {
        roots.push(build(arena, left, right).unwrap());
    }
    assert_eq!(roots.len(), 41);
    roots
}

fn inputs(arena: &TermArena, width: u32, left: u128, right: u128) -> axeyum_ir::Assignment {
    let mut assignment = axeyum_ir::Assignment::new();
    for (name, value) in [("left", left), ("right", right)] {
        assignment.set(arena.find_symbol(name).unwrap(), Value::Bv { width, value });
    }
    assignment
}

// Serialize each result bit, including the sign bit. Equality to zero alone
// would miss a writer swapping two distinct nonzero results.
fn observations(arena: &mut TermArena, terms: &[TermId]) -> Vec<TermId> {
    let one = arena.bv_const(1, 1).unwrap();
    let mut roots = Vec::new();
    for &term in terms {
        match arena.sort_of(term) {
            axeyum_ir::Sort::Bool => roots.push(term),
            axeyum_ir::Sort::BitVec(width) => {
                for i in 0..width {
                    let bit = arena.extract(i, i, term).unwrap();
                    roots.push(arena.eq(bit, one).unwrap());
                }
            }
            _ => unreachable!(),
        }
    }
    roots
}

#[test]
fn scalar_cross_layer() {
    use axeyum_bv::{lower_terms, lower_terms_demanded, lower_terms_range_demanded};
    for width in 1..=4 {
        let mut arena = TermArena::new();
        let terms = scalar_terms(&mut arena, width);
        let rewritten = axeyum_rewrite::canonicalize_terms(&mut arena, &terms)
            .unwrap()
            .terms;
        let bits = observations(&mut arena, &terms);
        let text = axeyum_smtlib::write_script(&arena, &bits);
        let parsed = axeyum_smtlib::parse_script(&text).unwrap();
        assert_eq!(parsed.assertions.len(), bits.len());
        let circuits = [
            lower_terms(&arena, &terms).unwrap(),
            lower_terms_demanded(&arena, &terms).unwrap(),
            lower_terms_range_demanded(&arena, &terms, axeyum_solver::RangeDemandPolicy::default())
                .unwrap(),
        ];
        for left in 0..1 << width {
            for right in 0..1 << width {
                let assignment = inputs(&arena, width, left, right);
                let values = |roots: &[TermId]| {
                    roots
                        .iter()
                        .map(|&root| eval(&arena, root, &assignment).unwrap())
                        .collect::<Vec<_>>()
                };
                let expected = values(&terms);
                assert_eq!(values(&rewritten), expected);
                for circuit in &circuits {
                    assert_eq!(circuit.evaluate_roots(&assignment).unwrap(), expected);
                }
                let reparsed = inputs(&parsed.arena, width, left, right);
                for (&root, value) in parsed.assertions.iter().zip(values(&bits)) {
                    assert_eq!(eval(&parsed.arena, root, &reparsed).unwrap(), value);
                }
            }
        }
    }
}

#[test]
fn a_slice_model_must_still_satisfy_dropped_assumptions() {
    use axeyum_query::{Query, QueryReplayFailure, QueryTermRole};
    let mut arena = TermArena::new();
    let active = arena.bool_var("active").unwrap();
    let other = arena.bool_var("other").unwrap();
    let other_id = arena.find_symbol("other").unwrap();
    let mut builder = Query::builder(&arena);
    builder.assert(active).unwrap();
    let id = builder.assume(other).unwrap();
    let query = builder.build();
    let cfg = SolverConfig::default();
    let mut backend = SatBvBackend::new();
    let CheckResult::Sat(model) = backend.check_query(&arena, &query, &cfg).unwrap() else {
        panic!()
    };
    for plan in [
        query.slice_for_targets(&arena, &[active]),
        query.slice_exact_targets(&arena, &[active]),
    ] {
        assert_eq!(plan.solver_terms().collect::<Vec<_>>(), vec![active]);
        assert_ne!(plan.solver_cache_key(), plan.original_cache_key());
        plan.replay_original(&arena, &model.to_assignment())
            .unwrap();
        let mut damaged = model.clone();
        damaged.set(other_id, Value::Bool(false));
        assert!(check_model(&arena, &[active], &damaged).unwrap());
        assert_eq!(
            plan.replay_original(&arena, &damaged.to_assignment()),
            Err(QueryReplayFailure::Unsatisfied {
                role: QueryTermRole::Assumption(id),
                term: other
            })
        );
    }
}
