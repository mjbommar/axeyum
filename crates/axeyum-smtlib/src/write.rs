//! Sharing-preserving SMT-LIB 2 script export.
//!
//! Shared interior nodes (fan-in > 1) are emitted as 0-ary `define-fun`s,
//! so output size is linear in the DAG — never the unfolded tree
//! (query-cost-control hard rule). Children always intern before parents,
//! so ascending `TermId` order is a valid emission order.

use std::collections::{HashMap, HashSet};

use axeyum_ir::{ArraySortKey, FuncId, Op, Sort, SortId, TermArena, TermId, TermNode};

#[path = "write_admission.rs"]
mod admission;
pub use admission::{
    ExportLimit, ExportLimits, write_script_canonical_with_limits, write_script_with_limits,
};
#[path = "write_names.rs"]
mod names;
pub use names::{CanonicalExport, ExportFunction, ExportSort, ExportSymbol};

/// Renders `assertions` as a complete SMT-LIB script
/// (`set-logic` … `check-sat`).
///
/// # Panics
///
/// Panics if any assertion does not belong to `arena`.
pub fn write_script(arena: &TermArena, assertions: &[TermId]) -> String {
    let mut out = String::new();
    write_script_into(arena, assertions, &mut out).expect("String formatting is infallible");
    out
}

/// Writes a complete SMT-LIB script into a caller-owned, fallible output sink.
///
/// A sink can refuse writes before appending bytes. This bounds emitted output,
/// not planning storage, numeric formatting, sort formatting or total work.
/// Callers accepting untrusted arenas need separate admission for those costs.
///
/// # Errors
///
/// Returns the first sink error immediately. On error, the sink can contain a
/// partial script; callers must not report it as a successful export.
///
/// # Panics
///
/// Panics if any assertion does not belong to `arena`.
pub fn write_script_into(
    arena: &TermArena,
    assertions: &[TermId],
    out: &mut impl std::fmt::Write,
) -> std::fmt::Result {
    write_script_in(
        arena,
        assertions,
        out,
        &mut admission::Budget::unlimited(),
        names::Policy::Source,
        &mut None,
    )
}

#[allow(clippy::too_many_lines)]
fn write_script_in(
    arena: &TermArena,
    assertions: &[TermId],
    out: &mut impl std::fmt::Write,
    budget: &mut admission::Budget,
    policy: names::Policy,
    manifest: &mut Option<names::Manifest>,
) -> std::fmt::Result {
    budget.roots(assertions.len())?;
    // Count uses to find shared interior nodes (iterative).
    let mut uses: HashMap<TermId, u32> = HashMap::new();
    let mut stack: Vec<TermId> = assertions.to_vec();
    let mut seen: HashSet<TermId> = HashSet::new();
    let mut symbols: Vec<(String, Sort)> = Vec::new();
    let mut functions: Vec<FuncId> = Vec::new();
    let mut uninterpreted_sorts: HashSet<SortId> = HashSet::new();
    let mut seen_functions: HashSet<FuncId> = HashSet::new();
    while let Some(t) = stack.pop() {
        if seen.contains(&t) {
            continue;
        }
        budget.node(arena, t)?;
        seen.insert(t);
        match arena.node(t) {
            TermNode::Symbol(s) => {
                let (name, sort) = arena.symbol(*s);
                budget.name(name)?;
                collect_uninterpreted_sort(arena, sort, &mut uninterpreted_sorts);
                let exported_name = policy.symbol(arena, *s);
                if let Some(manifest) = manifest {
                    manifest.symbols.push(ExportSymbol {
                        symbol: *s,
                        source_name: name.to_owned(),
                        exported_name: exported_name.clone(),
                    });
                }
                symbols.push((exported_name, sort));
            }
            TermNode::App { op, args } => {
                if let Op::Apply(func) = op
                    && seen_functions.insert(*func)
                {
                    let (name, params, result) = arena.function(*func);
                    budget.name(name)?;
                    budget.roots(params.len())?;
                    budget.sort(arena, result)?;
                    for &sort in params {
                        budget.sort(arena, sort)?;
                        collect_uninterpreted_sort(arena, sort, &mut uninterpreted_sorts);
                    }
                    collect_uninterpreted_sort(arena, result, &mut uninterpreted_sorts);
                    if let Some(manifest) = manifest {
                        manifest.functions.push(ExportFunction {
                            function: *func,
                            source_name: name.to_owned(),
                            exported_name: policy.function(arena, *func),
                        });
                    }
                    functions.push(*func);
                }
                for &a in &**args {
                    budget.edge()?;
                    *uses.entry(a).or_insert(0) += 1;
                    stack.push(a);
                }
            }
            TermNode::BoolConst(_)
            | TermNode::BvConst { .. }
            | TermNode::WideBvConst(_)
            | TermNode::IntConst(_)
            | TermNode::WideIntConst(_)
            | TermNode::RealConst(_) => {}
        }
    }
    budget.naming()?;
    symbols.sort_by(|a, b| a.0.cmp(&b.0));
    functions.sort_by(|a, b| arena.function(*a).0.cmp(arena.function(*b).0));
    let mut used_names: HashSet<String> = symbols.iter().map(|(name, _)| name.clone()).collect();
    // Generated definitions share the term namespace with declared functions.
    used_names.extend(
        functions
            .iter()
            .map(|&function| policy.function(arena, function)),
    );

    if let Some(manifest) = manifest {
        for &sort in &uninterpreted_sorts {
            manifest.sorts.push(ExportSort {
                sort,
                source_name: arena.uninterpreted_sort_name(sort).to_owned(),
                exported_name: policy.sort(arena, sort),
            });
        }
    }
    write_preamble(
        arena,
        &symbols,
        &functions,
        uninterpreted_sorts,
        out,
        policy,
    )?;

    // Emit shared App nodes as defs in ascending id order (children first).
    let mut names: HashMap<TermId, String> = HashMap::new();
    let mut ordered: Vec<TermId> = seen.iter().copied().collect();
    ordered.sort();
    for t in ordered {
        let shared_app =
            uses.get(&t).copied().unwrap_or(0) > 1 && matches!(arena.node(t), TermNode::App { .. });
        if shared_app {
            let name = fresh_def_name(t, &mut used_names);
            let escaped_name = symbol_syntax(&name);
            write!(
                out,
                "(define-fun {escaped_name} () {} ",
                sort_str(arena, arena.sort_of(t), policy)
            )?;
            render_node_in(arena, t, &names, out, budget, policy)?;
            out.write_str(")\n")?;
            names.insert(t, escaped_name);
        }
    }
    for &t in assertions {
        out.write_str("(assert ")?;
        if let Some(name) = names.get(&t) {
            out.write_str(name)?;
        } else {
            render_node_in(arena, t, &names, out, budget, policy)?;
        }
        out.write_str(")\n")?;
    }
    out.write_str("(check-sat)\n")
}

fn write_preamble(
    arena: &TermArena,
    symbols: &[(String, Sort)],
    functions: &[FuncId],
    uninterpreted_sorts: HashSet<SortId>,
    out: &mut impl std::fmt::Write,
    policy: names::Policy,
) -> std::fmt::Result {
    // Assemble the quantifier-free logic name from the features present:
    // `QF_` + `A` (arrays) + `UF` (functions/sorts) + arithmetic core.
    let mut has_arrays = false;
    let mut has_integers = false;
    let mut has_reals = false;
    let mut has_bitvec = false;
    for &sort in symbols.iter().map(|(_, sort)| sort) {
        update_logic_sort_features(
            sort,
            &mut has_arrays,
            &mut has_integers,
            &mut has_reals,
            &mut has_bitvec,
        );
    }
    for &func in functions {
        let (_, params, result) = arena.function(func);
        for &sort in params {
            update_logic_sort_features(
                sort,
                &mut has_arrays,
                &mut has_integers,
                &mut has_reals,
                &mut has_bitvec,
            );
        }
        update_logic_sort_features(
            result,
            &mut has_arrays,
            &mut has_integers,
            &mut has_reals,
            &mut has_bitvec,
        );
    }
    let has_uninterpreted_sorts = !uninterpreted_sorts.is_empty();
    let has_uf = !functions.is_empty() || has_uninterpreted_sorts;
    let logic = if policy == names::Policy::Canonical {
        "ALL".to_owned()
    } else if has_uf && !has_arrays && !has_integers && !has_reals && !has_bitvec {
        "QF_UF".to_owned()
    } else {
        let arithmetic = if has_reals {
            "LRA"
        } else if has_integers {
            "LIA"
        } else {
            "BV"
        };
        format!(
            "QF_{}{}{arithmetic}",
            if has_arrays { "A" } else { "" },
            if has_uf { "UF" } else { "" },
        )
    };
    writeln!(out, "(set-logic {logic})")?;
    let mut sort_ids: Vec<SortId> = uninterpreted_sorts.into_iter().collect();
    sort_ids.sort();
    for id in sort_ids {
        writeln!(
            out,
            "(declare-sort {} 0)",
            symbol_syntax(&policy.sort(arena, id))
        )?;
    }
    for (name, sort) in symbols {
        writeln!(
            out,
            "(declare-const {} {})",
            symbol_syntax(name),
            sort_str(arena, *sort, policy)
        )?;
    }
    for &func in functions {
        let (_, params, result) = arena.function(func);
        write!(
            out,
            "(declare-fun {} (",
            symbol_syntax(&policy.function(arena, func))
        )?;
        for (index, &sort) in params.iter().enumerate() {
            if index > 0 {
                out.write_char(' ')?;
            }
            out.write_str(&sort_str(arena, sort, policy))?;
        }
        writeln!(out, ") {})", sort_str(arena, result, policy))?;
    }
    Ok(())
}

fn update_logic_sort_features(
    sort: Sort,
    has_arrays: &mut bool,
    has_integers: &mut bool,
    has_reals: &mut bool,
    has_bitvec: &mut bool,
) {
    match sort {
        Sort::Array { .. } => {
            *has_arrays = true;
            if let Some((index, element)) = sort.array_sorts() {
                update_logic_sort_features(index, has_arrays, has_integers, has_reals, has_bitvec);
                update_logic_sort_features(
                    element,
                    has_arrays,
                    has_integers,
                    has_reals,
                    has_bitvec,
                );
            }
        }
        Sort::BitVec(_) | Sort::RoundingMode | Sort::Float { .. } => *has_bitvec = true,
        Sort::Int => *has_integers = true,
        Sort::Real => *has_reals = true,
        // A sequence declares no distinct logic feature bit yet (P2.7); decline
        // like the other aggregate/uninterpreted sorts.
        Sort::Bool | Sort::Datatype(_) | Sort::Uninterpreted(_) | Sort::Seq(_) => {}
    }
}

fn fresh_def_name(t: TermId, used_names: &mut HashSet<String>) -> String {
    let base = format!("axy.t{}", t.index());
    if used_names.insert(base.clone()) {
        return base;
    }
    let mut i = 1u32;
    loop {
        let candidate = format!("{base}.{i}");
        if used_names.insert(candidate.clone()) {
            return candidate;
        }
        i += 1;
    }
}

fn symbol_syntax(name: &str) -> String {
    if is_simple_symbol(name) {
        name.to_owned()
    } else if name.len() >= 2
        && name.starts_with('|')
        && name.ends_with('|')
        && !name[1..name.len() - 1].contains('|')
    {
        // Already in quoted form: the reader keeps the pipes for symbols whose
        // inner text would otherwise lex as a literal (`|1633|` vs the numeral
        // `1633`, see `sexpr::needs_quoting`). Re-wrapping would emit `||1633||`.
        name.to_owned()
    } else {
        format!("|{}|", name.replace('|', "\\|"))
    }
}

fn is_simple_symbol(name: &str) -> bool {
    fn is_initial(c: char) -> bool {
        c.is_ascii_alphabetic() || "~!@$%^&*_-+=<>.?/".contains(c)
    }

    fn is_rest(c: char) -> bool {
        is_initial(c) || c.is_ascii_digit()
    }

    const RESERVED: &[&str] = &[
        "!", "_", "as", "Bool", "exists", "false", "forall", "let", "match", "par", "true",
    ];

    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    is_initial(first)
        && chars.all(is_rest)
        && !name.starts_with('#')
        && !name.starts_with(':')
        && !RESERVED.contains(&name)
}

fn collect_uninterpreted_sort(arena: &TermArena, sort: Sort, out: &mut HashSet<SortId>) {
    match sort {
        Sort::Uninterpreted(id) => {
            out.insert(id);
        }
        // The recursion goes THROUGH an interned nested component
        // (`arena.array_key_sort`). Stopping at the top level would drop the
        // `(declare-sort …)` line for a carrier that only appears inside a
        // nested array, and the written script would not re-parse.
        Sort::Array { index, element } => {
            collect_uninterpreted_sort(arena, arena.array_key_sort(index), out);
            collect_uninterpreted_sort(arena, arena.array_key_sort(element), out);
        }
        // Mirror the array recursion: a sequence element may itself be an
        // uninterpreted carrier sort.
        Sort::Seq(element) => {
            collect_uninterpreted_sort(arena, arena.array_key_sort(element), out);
        }
        Sort::Bool
        | Sort::BitVec(_)
        | Sort::Int
        | Sort::Real
        | Sort::RoundingMode
        | Sort::Datatype(_)
        | Sort::Float { .. } => {}
    }
}

/// Renders `sort` in SMT-LIB syntax.
///
/// Two variants have **no** SMT-LIB spelling here and render as placeholders:
/// `Sort::Datatype` prints `(Datatype <id>)` (the declaration name is not
/// reachable from the id alone) and `Sort::Seq` prints `(Seq …)` even for a
/// declared `String` (ADR-0029 packs one into a bit-vector, so by this point the
/// distinction is gone). Neither is re-parseable. A caller emitting a model must
/// therefore decline those sorts rather than print the placeholder — see
/// `axeyum_solver::SmtLibResponse`.
pub fn sort_text(arena: &TermArena, sort: Sort) -> String {
    sort_str(arena, sort, names::Policy::Source)
}

fn sort_str(arena: &TermArena, sort: Sort, policy: names::Policy) -> String {
    match sort {
        Sort::Bool => "Bool".to_owned(),
        Sort::BitVec(w) => format!("(_ BitVec {w})"),
        Sort::Array { index, element } => {
            format!(
                "(Array {} {})",
                array_sort_key_str(arena, index, policy),
                array_sort_key_str(arena, element, policy)
            )
        }
        Sort::Int => "Int".to_owned(),
        Sort::Real => "Real".to_owned(),
        Sort::RoundingMode => "RoundingMode".to_owned(),
        Sort::Datatype(id) => format!("(Datatype {})", id.index()),
        Sort::Uninterpreted(id) => symbol_syntax(&policy.sort(arena, id)),
        Sort::Float { exp, sig } => format!("(_ FloatingPoint {exp} {sig})"),
        Sort::Seq(element) => format!("(Seq {})", array_sort_key_str(arena, element, policy)),
    }
}

fn array_sort_key_str(arena: &TermArena, sort: ArraySortKey, policy: names::Policy) -> String {
    match sort {
        ArraySortKey::Bool => "Bool".to_owned(),
        ArraySortKey::BitVec(w) => format!("(_ BitVec {w})"),
        ArraySortKey::Int => "Int".to_owned(),
        ArraySortKey::Real => "Real".to_owned(),
        ArraySortKey::RoundingMode => "RoundingMode".to_owned(),
        ArraySortKey::Datatype(id) => format!("(Datatype {})", id.index()),
        ArraySortKey::Uninterpreted(id) => symbol_syntax(&policy.sort(arena, id)),
        ArraySortKey::Float { exp, sig } => format!("(_ FloatingPoint {exp} {sig})"),
        // A nested component renders as the array sort it interns, so a script
        // written out of the arena round-trips through `parse_script`.
        ArraySortKey::Array(_) => sort_str(arena, arena.array_key_sort(sort), policy),
    }
}

/// A pending output fragment. Child references are expanded only when visited.
enum RenderPiece {
    Term(TermId),
    Text(&'static str),
}

/// Emits directly to the sink without retaining rendered ancestor strings.
/// The stack holds term references and fixed punctuation, never subtree text.
#[allow(clippy::too_many_lines)]
#[cfg(test)]
fn render_node_into(
    arena: &TermArena,
    root: TermId,
    names: &HashMap<TermId, String>,
    out: &mut impl std::fmt::Write,
) -> std::fmt::Result {
    render_node_in(
        arena,
        root,
        names,
        out,
        &mut admission::Budget::unlimited(),
        names::Policy::Source,
    )
}

#[allow(clippy::too_many_lines)]
fn render_node_in(
    arena: &TermArena,
    root: TermId,
    names: &HashMap<TermId, String>,
    out: &mut impl std::fmt::Write,
    budget: &mut admission::Budget,
    policy: names::Policy,
) -> std::fmt::Result {
    let mut stack = vec![RenderPiece::Term(root)];
    while let Some(piece) = stack.pop() {
        let t = match piece {
            RenderPiece::Term(t) => t,
            RenderPiece::Text(text) => {
                out.write_str(text)?;
                continue;
            }
        };
        if t != root
            && let Some(name) = names.get(&t)
        {
            out.write_str(name)?;
            continue;
        }
        budget.render(arena, t)?;
        match arena.node(t) {
            TermNode::BoolConst(value) => write!(out, "{value}")?,
            TermNode::BvConst { width, value } => write!(out, "(_ bv{value} {width})")?,
            TermNode::WideBvConst(value) => {
                out.write_str("#b")?;
                for index in (0..value.width()).rev() {
                    out.write_char(if value.bit(index) { '1' } else { '0' })?;
                }
            }
            TermNode::IntConst(value) => {
                if *value < 0 {
                    write!(out, "(- {})", value.unsigned_abs())?;
                } else {
                    write!(out, "{value}")?;
                }
            }
            TermNode::WideIntConst(value) => {
                if value.is_negative() {
                    write!(out, "(- {})", value.neg())?;
                } else {
                    write!(out, "{value}")?;
                }
            }
            TermNode::RealConst(value) => {
                let (numerator, denominator) = if value.is_big() {
                    let exact = value.to_big_rational();
                    (exact.numer().to_string(), exact.denom().to_string())
                } else {
                    (
                        value.numerator().to_string(),
                        value.denominator().to_string(),
                    )
                };
                let negative = numerator.starts_with('-');
                let unsigned = numerator.strip_prefix('-').unwrap_or(&numerator);
                if negative {
                    out.write_str("(- ")?;
                }
                if denominator == "1" {
                    write!(out, "{unsigned}.0")?;
                } else {
                    write!(out, "(/ {unsigned}.0 {denominator}.0)")?;
                }
                if negative {
                    out.write_char(')')?;
                }
            }
            TermNode::Symbol(symbol) => {
                out.write_str(&symbol_syntax(&policy.symbol(arena, *symbol)))?;
            }
            TermNode::App { op, args } => {
                if matches!(op, Op::SeqEmpty(_)) {
                    write!(
                        out,
                        "(as seq.empty {})",
                        sort_str(arena, arena.sort_of(t), policy)
                    )?;
                    continue;
                }
                if let Op::Apply(function) = op
                    && args.is_empty()
                {
                    out.write_str(&symbol_syntax(&policy.function(arena, *function)))?;
                    continue;
                }
                if let Op::Forall(var) | Op::Exists(var) = op {
                    let (_, sort) = arena.symbol(*var);
                    let keyword = if matches!(op, Op::Forall(_)) {
                        "forall"
                    } else {
                        "exists"
                    };
                    write!(
                        out,
                        "({keyword} (({} {})) ",
                        symbol_syntax(&policy.symbol(arena, *var)),
                        sort_str(arena, sort, policy)
                    )?;
                    stack.push(RenderPiece::Text(")"));
                    stack.push(RenderPiece::Term(args[0]));
                    continue;
                }
                if let Op::ConstArray { index } = op {
                    let Sort::Array { element, .. } = arena.sort_of(t) else {
                        unreachable!("ConstArray is array-sorted");
                    };
                    write!(
                        out,
                        "((as const (Array {} {})) ",
                        array_sort_key_str(arena, *index, policy),
                        array_sort_key_str(arena, element, policy)
                    )?;
                    stack.push(RenderPiece::Text(")"));
                    stack.push(RenderPiece::Term(args[0]));
                    continue;
                }
                if matches!(op, Op::RoundingModeFromBits) {
                    out.write_str("(ite (= ")?;
                    stack.push(RenderPiece::Text(" #b011) RTN RTZ))))"));
                    stack.push(RenderPiece::Term(args[0]));
                    stack.push(RenderPiece::Text(" #b010) RTP (ite (= "));
                    stack.push(RenderPiece::Term(args[0]));
                    stack.push(RenderPiece::Text(" #b001) RNA (ite (= "));
                    stack.push(RenderPiece::Term(args[0]));
                    stack.push(RenderPiece::Text(" #b000) RNE (ite (= "));
                    stack.push(RenderPiece::Term(args[0]));
                    continue;
                }
                let head = match op {
                    Op::Apply(function) => symbol_syntax(&policy.function(arena, *function)),
                    _ => op_str(*op),
                };
                write!(out, "({head}")?;
                stack.push(RenderPiece::Text(")"));
                for &arg in args.iter().rev() {
                    stack.push(RenderPiece::Term(arg));
                    stack.push(RenderPiece::Text(" "));
                }
            }
        }
    }
    Ok(())
}

fn op_str(op: Op) -> String {
    match op {
        Op::BoolNot => "not".into(),
        Op::BoolAnd => "and".into(),
        Op::BoolOr => "or".into(),
        Op::BoolXor => "xor".into(),
        Op::BoolImplies => "=>".into(),
        Op::BvNot => "bvnot".into(),
        Op::BvAnd => "bvand".into(),
        Op::BvOr => "bvor".into(),
        Op::BvXor => "bvxor".into(),
        Op::BvNand => "bvnand".into(),
        Op::BvNor => "bvnor".into(),
        Op::BvXnor => "bvxnor".into(),
        Op::BvNeg => "bvneg".into(),
        Op::BvAdd => "bvadd".into(),
        Op::BvSub => "bvsub".into(),
        Op::BvMul => "bvmul".into(),
        Op::BvUdiv => "bvudiv".into(),
        Op::BvUrem => "bvurem".into(),
        Op::BvSdiv => "bvsdiv".into(),
        Op::BvSrem => "bvsrem".into(),
        Op::BvSmod => "bvsmod".into(),
        Op::BvShl => "bvshl".into(),
        Op::BvLshr => "bvlshr".into(),
        Op::BvAshr => "bvashr".into(),
        Op::BvUlt => "bvult".into(),
        Op::BvUle => "bvule".into(),
        Op::BvUgt => "bvugt".into(),
        Op::BvUge => "bvuge".into(),
        Op::BvSlt => "bvslt".into(),
        Op::BvSle => "bvsle".into(),
        Op::BvSgt => "bvsgt".into(),
        Op::BvSge => "bvsge".into(),
        Op::Eq => "=".into(),
        Op::Ite => "ite".into(),
        Op::BvComp => "bvcomp".into(),
        Op::Extract { hi, lo } => format!("(_ extract {hi} {lo})"),
        Op::Concat => "concat".into(),
        Op::ZeroExt { by } => format!("(_ zero_extend {by})"),
        Op::SignExt { by } => format!("(_ sign_extend {by})"),
        Op::RotateLeft { by } => format!("(_ rotate_left {by})"),
        Op::RotateRight { by } => format!("(_ rotate_right {by})"),
        Op::Select => "select".into(),
        Op::Store => "store".into(),
        // Rendered via its `(as const (Array …))` head in `render_node`.
        Op::ConstArray { .. } => unreachable!("const arrays render via their `as const` head"),
        Op::IntToReal => "to_real".into(),
        Op::RealToInt => "to_int".into(),
        Op::RealIsInt => "is_int".into(),
        Op::Bv2Nat => "bv2nat".into(),
        Op::Int2Bv { width } => format!("(_ int2bv {width})"),
        // The bit-reinterpret head `((_ to_fp eb sb) bv)` (ADR-0026).
        Op::FpFromBits { exp, sig } => format!("(_ to_fp {exp} {sig})"),
        Op::RoundingModeFromBits => {
            unreachable!("rounding-mode codes render via a five-way ite")
        }
        // Applications are rendered via the function name in `render_node`.
        Op::Apply(_) => unreachable!("Op::Apply is rendered via its function name"),
        Op::IntNeg | Op::IntSub | Op::RealNeg | Op::RealSub => "-".into(),
        Op::IntAdd | Op::RealAdd => "+".into(),
        Op::IntMul | Op::RealMul => "*".into(),
        Op::RealDiv => "/".into(),
        Op::IntDiv => "div".into(),
        Op::IntMod => "mod".into(),
        Op::IntAbs => "abs".into(),
        Op::IntPow2 => "int.pow2".into(),
        Op::IntLt | Op::RealLt => "<".into(),
        Op::IntLe | Op::RealLe => "<=".into(),
        Op::IntGt | Op::RealGt => ">".into(),
        Op::IntGe | Op::RealGe => ">=".into(),
        // Quantifiers render via their binder form in `render_node`.
        Op::Forall(_) | Op::Exists(_) => {
            unreachable!("quantifiers are rendered via their binder form")
        }
        Op::DtConstruct { constructor, .. } => format!("construct/{}", constructor.index()),
        Op::DtSelect { constructor, index } => format!("select/{}/{index}", constructor.index()),
        Op::DtTest(constructor) => format!("is/{}", constructor.index()),
        // Sequences (ADR-0051, P2.7). These first-class `Op::Seq*` variants are
        // produced only by the `axeyum-ir` arena builders (`seq_len`/`seq_concat`/
        // …); the bounded string/sequence SMT-LIB encoder (ADR-0029) lowers
        // `str.*`/`seq.*` to BV ops and never constructs these nodes. So the
        // general `seq.*` names are the faithful rendering of the first-class ops
        // (rather than the `str.*` aliases). `seq.empty` is a nullary constant
        // whose fully-qualified `(as seq.empty (Seq ...))` form needs the element
        // sort; this operator-name view renders the bare symbol.
        Op::SeqLen => "seq.len".into(),
        Op::SeqEmpty(_) => "seq.empty".into(),
        Op::SeqUnit => "seq.unit".into(),
        Op::SeqConcat => "seq.++".into(),
    }
}

#[cfg(test)]
mod streaming_tests {
    use super::*;

    struct LimitedSink {
        bytes: usize,
        calls: usize,
        limit: usize,
    }
    impl std::fmt::Write for LimitedSink {
        fn write_str(&mut self, text: &str) -> std::fmt::Result {
            if text.len() > self.limit.saturating_sub(self.bytes) {
                return Err(std::fmt::Error);
            }
            self.bytes += text.len();
            self.calls += 1;
            Ok(())
        }
    }

    #[test]
    fn complete_script_propagates_output_refusal_at_every_byte_boundary() {
        let source = crate::parse_script(
            "(declare-sort U 0) (declare-const u U) \
             (declare-const x (_ BitVec 8)) \
             (declare-const a (Array (_ BitVec 8) (_ BitVec 8))) \
             (declare-fun f ((_ BitVec 8)) (_ BitVec 8)) \
             (declare-fun g (U) Bool) \
             (assert (= (f (bvadd x #x01)) (select a (bvadd x #x01)))) \
             (assert (g u)) (check-sat)",
        )
        .unwrap();
        let expected = write_script(&source.arena, &source.assertions);
        assert!(expected.contains("(declare-sort U 0)"));
        assert!(expected.contains("(define-fun axy.t"));
        let mut streamed = String::new();
        write_script_into(&source.arena, &source.assertions, &mut streamed).unwrap();
        assert_eq!(streamed, expected);
        let parsed = crate::parse_script(&streamed).unwrap();
        assert_eq!(parsed.assertions.len(), 2);
        for limit in 0..=expected.len() + 1 {
            let mut sink = LimitedSink {
                bytes: 0,
                calls: 0,
                limit,
            };
            let result = write_script_into(&source.arena, &source.assertions, &mut sink);
            assert_eq!(result.is_ok(), limit >= expected.len(), "limit={limit}");
            assert!(sink.bytes <= limit);
            if result.is_ok() {
                assert_eq!(sink.bytes, expected.len());
            }
        }
    }

    #[test]
    fn streaming_deep_unshared_terms_emit_linear_tokens_and_stop_on_refusal() {
        const DEPTH: usize = 8192;
        let mut arena = TermArena::new();
        let mut term = arena.bool_const(true);
        for _ in 0..DEPTH {
            term = arena.not(term).unwrap();
        }
        let names = HashMap::new();
        let mut full = LimitedSink {
            bytes: 0,
            calls: 0,
            limit: usize::MAX,
        };
        render_node_into(&arena, term, &names, &mut full).unwrap();
        assert_eq!(full.bytes, DEPTH * 6 + 4);
        assert!(full.calls <= DEPTH * 6 + 1, "{} sink calls", full.calls);
        let mut refused = LimitedSink {
            bytes: 0,
            calls: 0,
            limit: 17,
        };
        assert!(render_node_into(&arena, term, &names, &mut refused).is_err());
        assert!(refused.bytes <= refused.limit);
        assert!(refused.calls < 20);
    }
}
