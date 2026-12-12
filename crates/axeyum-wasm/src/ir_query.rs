//! Request-owned native query planning and original-assignment replay.
use super::*;
use axeyum_ir::TermNode;
use axeyum_query::{DropReason, Query, QueryPlan, QueryReplayFailure, QueryTermRole, ROOT_SCOPE};
use std::collections::BTreeMap;

#[path = "ir_query_algebraic.rs"]
mod algebraic;
#[path = "ir_query_export.rs"]
mod export;
#[path = "ir_query_function.rs"]
pub(super) mod function;
#[path = "ir_query_solve.rs"]
mod solve;

const MAX_SCOPES: usize = 256;
const MAX_LABEL_BYTES: usize = 65_536;
const MAX_QUERY_WORK: u64 = 100_000_000;

#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Source {
    nodes: Vec<Node>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    construction_limits: Option<ConstructionLimits>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    functions: Vec<function::Declaration>,
    #[serde(default)]
    scopes: Vec<Scope>,
    #[serde(default)]
    assertions: Vec<Entry>,
    #[serde(default)]
    assumptions: Vec<Entry>,
}
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Scope {
    parent: usize,
    #[serde(default)]
    label: Option<String>,
}
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Entry {
    node: usize,
    #[serde(default)]
    scope: usize,
    #[serde(default)]
    label: Option<String>,
}
#[derive(Default, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum Policy {
    #[default]
    Full,
    Support {
        targets: Vec<usize>,
    },
    Exact {
        targets: Vec<usize>,
    },
}
impl Policy {
    fn targets(&self) -> &[usize] {
        match self {
            Self::Full => &[],
            Self::Support { targets } | Self::Exact { targets } => targets,
        }
    }
}
#[derive(Clone, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub(in crate::ir) enum Literal {
    Array {
        index: function::ScalarSort,
        element: function::ScalarSort,
        default: Box<Literal>,
        entries: Vec<arrays::Row>,
    },
    Sequence {
        element: function::ScalarSort,
        elements: Vec<Literal>,
    },
    String {
        code_points: Vec<u32>,
    },
    Bool {
        value: bool,
    },
    BitVector {
        bits: String,
    },
    Integer {
        value: String,
    },
    Real {
        numerator: String,
        denominator: String,
    },
    AlgebraicReal {
        polynomial: Vec<String>,
        lower: Fraction,
        upper: Fraction,
    },
}
impl Literal {
    pub(in crate::ir) fn node(&self) -> Option<Node> {
        Some(match self {
            Self::Sequence { element, elements } => Node::Sequence {
                element: element.clone(),
                elements: elements.clone(),
            },
            Self::String { code_points } => Node::String {
                code_points: code_points.clone(),
            },
            Self::Bool { value } => Node::Bool { value: *value },
            Self::BitVector { bits } => Node::BitVector { bits: bits.clone() },
            Self::Integer { value } => Node::Integer {
                value: value.clone(),
            },
            Self::Real {
                numerator,
                denominator,
            } => Node::Real {
                numerator: numerator.clone(),
                denominator: denominator.clone(),
            },
            Self::AlgebraicReal { .. } | Self::Array { .. } => return None,
        })
    }
    fn matches(&self, variable: &Node) -> bool {
        match (self, variable) {
            (
                Self::Array { index, element, .. },
                Node::ArrayVariable {
                    index: i,
                    element: e,
                    ..
                },
            ) => arrays::sort(index, element).ok() == arrays::sort(i, e).ok(),
            (
                Self::Sequence { element, .. },
                Node::SequenceVariable {
                    element: expected, ..
                },
            ) => element.native().ok() == expected.native().ok(),
            (Self::String { .. }, Node::StringVariable { .. }) => true,
            (Self::Bool { .. }, Node::BoolVariable { .. })
            | (Self::Integer { .. }, Node::IntegerVariable { .. })
            | (Self::Real { .. } | Self::AlgebraicReal { .. }, Node::RealVariable { .. }) => true,
            (Self::BitVector { bits }, Node::FloatVariable { exp, sig, .. }) => exp
                .checked_add(*sig)
                .is_some_and(|width| bits.len() == width as usize),
            (Self::BitVector { bits }, Node::RoundingModeVariable { .. }) => bits.len() == 3,
            (Self::BitVector { bits }, Node::BitVectorVariable { width, .. }) => {
                bits.len() == *width as usize
            }
            _ => false,
        }
    }
}
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(in crate::ir) struct Fraction {
    numerator: String,
    denominator: String,
}
impl Fraction {
    fn node(&self) -> Node {
        Node::Real {
            numerator: self.numerator.clone(),
            denominator: self.denominator.clone(),
        }
    }
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct DivisionChoice {
    numerator: Fraction,
    quotient: Fraction,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Binding {
    node: usize,
    value: Literal,
}
#[derive(Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
enum Request {
    Capabilities,
    ApplyFunction {
        interpretation: function::Interpretation,
        arguments: Vec<Literal>,
    },
    Solve {
        source: Source,
        #[serde(default)]
        plan: Policy,
        #[serde(default)]
        limits: solve::Options,
        #[serde(default)]
        expected_source_sha256: Option<String>,
    },
    ExportSmtlib {
        source: Source,
        #[serde(default)]
        limits: export::Options,
        #[serde(default)]
        expected_source_sha256: Option<String>,
    },
    Plan {
        source: Source,
        #[serde(default)]
        plan: Policy,
    },
    Replay {
        source: Source,
        #[serde(default)]
        plan: Policy,
        #[serde(default)]
        bindings: Vec<Binding>,
        #[serde(default)]
        functions: Vec<function::Binding>,
        #[serde(default)]
        real_div_zero: Vec<DivisionChoice>,
        #[serde(default)]
        expected_source_sha256: Option<String>,
    },
}
fn variable_name(node: &Node) -> Option<&str> {
    match node {
        Node::ArrayVariable { name, .. }
        | Node::SequenceVariable { name, .. }
        | Node::StringVariable { name }
        | Node::FloatVariable { name, .. }
        | Node::RoundingModeVariable { name }
        | Node::BoolVariable { name }
        | Node::IntegerVariable { name }
        | Node::RealVariable { name }
        | Node::BitVectorVariable { name, .. } => Some(name),
        _ => None,
    }
}
fn roots(source: &Source) -> Vec<usize> {
    source
        .assertions
        .iter()
        .chain(&source.assumptions)
        .map(|entry| entry.node)
        .collect()
}
fn label(value: &Option<String>, total: &mut usize) -> Result<(), Failure> {
    if let Some(value) = value {
        if value.len() > 256 {
            return Err(input("query labels require at most256 UTF-8 bytes"));
        }
        *total += value.len();
        if *total > MAX_LABEL_BYTES {
            return Err(Failure::Resource("query_label_byte_limit"));
        }
    }
    Ok(())
}
fn metadata(
    source: &Source,
    policy: &Policy,
    bindings: &[Binding],
    divisions: &[DivisionChoice],
) -> Result<(), Failure> {
    if source
        .nodes
        .len()
        .saturating_add(bindings.iter().fold(0_usize, |n, b| {
            n.saturating_add(arrays::literal_nodes(&b.value))
        }))
        .saturating_add(divisions.len().saturating_mul(2))
        > MAX_NODES
    {
        return Err(Failure::Resource("ir_node_limit"));
    }
    if source.scopes.len() + 1 > MAX_SCOPES {
        return Err(Failure::Resource("query_scope_limit"));
    }
    if source
        .assertions
        .len()
        .saturating_add(source.assumptions.len())
        > MAX_NODES
        || policy.targets().len() > MAX_NODES
    {
        return Err(Failure::Resource("query_entry_limit"));
    }
    let mut depths = vec![0_u32];
    let mut bytes = 0;
    for scope in &source.scopes {
        let depth = depths
            .get(scope.parent)
            .ok_or_else(|| input("scope parents must name an earlier request scope"))?
            + 1;
        if depth > MAX_DEPTH {
            return Err(Failure::Resource("query_scope_depth_limit"));
        }
        depths.push(depth);
        label(&scope.label, &mut bytes)?;
    }
    for entry in source.assertions.iter().chain(&source.assumptions) {
        if entry.node >= source.nodes.len() {
            return Err(input("query terms must name source nodes"));
        }
        if entry.scope >= depths.len() {
            return Err(input("query entries must name request scopes"));
        }
        label(&entry.label, &mut bytes)?;
    }
    if policy
        .targets()
        .iter()
        .any(|index| *index >= source.nodes.len())
    {
        return Err(input("query targets must name source nodes"));
    }
    Ok(())
}
fn ledger(shapes: &[Shape], limits: ConstructionLimits) -> Result<Ledger, Failure> {
    let mut ledger = Ledger::default();
    for shape in shapes {
        ledger.reserve_in(shape, limits)?;
    }
    Ok(ledger)
}
fn traversal_cost(
    nodes: &[Node],
    shapes: &[Shape],
    roots: &[usize],
    evaluation: bool,
    deferred: Option<&[bool]>,
) -> Result<u64, Failure> {
    let mut total = 0_u64;
    for root in roots {
        let mut seen = vec![false; nodes.len()];
        let mut stack = vec![*root];
        while let Some(index) = stack.pop() {
            if seen[index] {
                continue;
            }
            seen[index] = true;
            let shape = shapes[index];
            let count = u64::from(shape.allocations.max(1));
            // Deferred algebraic arithmetic is charged by the native evaluator;
            // count only its traversal here, never a fictitious rational bound.
            let cost = if evaluation && deferred.is_some_and(|flags| flags[index]) {
                128
            } else if evaluation {
                (u64::from(shape.width).pow(2) + 1) * count
            } else {
                (u64::from(shape.width) + 128) * count
                    + variable_name(&nodes[index]).map_or(0, |n| n.len() as u64)
            };
            total = total.saturating_add(cost);
            if total > MAX_QUERY_WORK {
                return Err(Failure::Resource("query_work_limit"));
            }
            stack.extend(nodes[index].references());
        }
    }
    Ok(total)
}
fn assigned_shapes(
    source: &Source,
    bindings: &BTreeMap<String, Option<Node>>,
    roots: &[usize],
    division_bound: Option<RealBound>,
    original_shapes: &[Shape],
    functions: &[bool],
) -> Result<(Vec<Shape>, Vec<bool>), Failure> {
    let mut live = vec![false; source.nodes.len()];
    let mut stack = roots.to_vec();
    while let Some(index) = stack.pop() {
        if live[index] {
            continue;
        }
        live[index] = true;
        stack.extend(source.nodes[index].references());
    }
    let dummy = Shape {
        width: 1,
        precision: 1,
        depth: 1,
        closed: false,
        allocations: 0,
        real: None,
        sequence_length: None,
        generic_sequence: false,
        array_entries: None,
        retained_bits: 0,
    };
    let mut shapes = vec![dummy; source.nodes.len()];
    let mut deferred = vec![false; source.nodes.len()];
    let mut budget = Ledger::default();
    for (index, node) in source.nodes.iter().enumerate() {
        if !live[index] {
            continue;
        }
        let binding = variable_name(node).and_then(|name| bindings.get(name));
        let dynamic = matches!(node, Node::Apply { .. } | Node::FpToReal { .. })
            || matches!(binding, Some(None))
            || node
                .references()
                .iter()
                .any(|reference| deferred[*reference]);
        let mut shape = if dynamic {
            let mut shape = original_shapes[index];
            shape.closed = if let Node::Apply { function, .. } = node {
                functions.get(*function).copied().unwrap_or(false)
                    && node
                        .references()
                        .iter()
                        .all(|reference| shapes[*reference].closed)
            } else if variable_name(node).is_some() {
                binding.is_some()
            } else {
                node.references()
                    .iter()
                    .all(|reference| shapes[*reference].closed)
            };
            shape
        } else {
            binding
                .and_then(Option::as_ref)
                .unwrap_or(node)
                .shape(&shapes[..index])?
        };
        deferred[index] = dynamic;
        if !dynamic
            && shape.closed
            && let Node::Binary {
                kind: Binary::RealDiv,
                rhs,
                ..
            } = node
        {
            let denominator = variable_name(&source.nodes[*rhs])
                .and_then(|name| bindings.get(name))
                .and_then(Option::as_ref)
                .unwrap_or(&source.nodes[*rhs]);
            let nonzero_literal = matches!(denominator,Node::Real{numerator,..} if numerator.strip_prefix('-').unwrap_or(numerator).bytes().any(|b|b!=b'0'));
            if !nonzero_literal && let Some(choice) = division_bound {
                let normal = shape
                    .real
                    .ok_or_else(|| input("missing native rational result bound"))?;
                let bounds = RealBound {
                    numerator: normal.numerator.max(choice.numerator),
                    denominator: normal.denominator.max(choice.denominator),
                };
                shape.precision = bounds.total()?;
                shape.width = shape.width.max(shape.precision);
                shape.real = Some(bounds);
            }
        }
        if !dynamic {
            budget.reserve_in(&shape, source.construction_limits.unwrap_or_default())?;
        }
        shapes[index] = shape;
    }
    Ok((shapes, deferred))
}
fn entry(source: &Source, role: QueryTermRole) -> Result<(&Entry, &'static str, usize), Failure> {
    let (entries, kind, index) = match role {
        QueryTermRole::Assertion(id) => (&source.assertions, "assertion", id.index()),
        QueryTermRole::Assumption(id) => (&source.assumptions, "assumption", id.index()),
    };
    Ok((
        entries
            .get(index)
            .ok_or_else(|| input("native query provenance outside source"))?,
        kind,
        index,
    ))
}
fn term_json(
    source: &Source,
    terms: &[TermId],
    role: QueryTermRole,
    term: TermId,
) -> Result<Value, Failure> {
    let (entry, kind, index) = entry(source, role)?;
    if terms[entry.node] != term {
        return Err(input(
            "native planner changed a source term without a projection",
        ));
    }
    Ok(
        json!({"role":kind,"index":index,"node":entry.node,"scope":entry.scope,"label":entry.label.as_deref(),"native_index":term.index()}),
    )
}
fn key_json(key: &axeyum_query::StructuralCacheKey) -> Value {
    json!({"digest":key.hex(),"algorithm":"fnv1a64","assertions":key.assertions.to_string(),"assumptions":key.assumptions.to_string(),"dag_nodes":key.dag_nodes.to_string(),"tree_nodes":key.tree_nodes.to_string()})
}
fn plan_json(
    source: &Source,
    dag: &OwnedDag,
    query: &Query,
    plan: &QueryPlan,
) -> Result<Value, Failure> {
    let kept = plan
        .planned_terms()
        .iter()
        .map(|entry| term_json(source, &dag.terms, entry.role, entry.term))
        .collect::<Result<Vec<_>, _>>()?;
    let dropped = plan
        .dropped_terms()
        .iter()
        .map(|entry| {
            let mut value = term_json(source, &dag.terms, entry.role, entry.term)?;
            value["reason"] = json!(match entry.reason {
                DropReason::DisjointSupport => "disjoint_support",
                DropReason::NotTarget => "not_target",
            });
            Ok(value)
        })
        .collect::<Result<Vec<_>, Failure>>()?;
    let scopes = query.scopes().iter().enumerate().map(|(index,scope)|json!({"index":index,"parent":scope.parent.map(|p|p.index()),"label":scope.label.as_deref()})).collect::<Vec<_>>();
    let support = plan
        .target_support()
        .iter()
        .map(|symbol| {
            let (name, sort) = dag.arena.symbol(*symbol);
            Ok(json!({"name":name,"sort":sort_json(sort)?,"native_index":symbol.index()}))
        })
        .collect::<Result<Vec<_>, Failure>>()?;
    Ok(
        json!({"original_terms":query.solver_term_count(),"planned_terms":kept,"dropped_terms":dropped,"is_sliced":plan.is_sliced(),"scopes":scopes,"target_support":support,"original_key":key_json(plan.original_cache_key()),"submitted_key":key_json(plan.solver_cache_key())}),
    )
}
fn execute(
    source: Source,
    policy: Policy,
    bindings: Option<Vec<Binding>>,
    divisions: Vec<DivisionChoice>,
    expected: Option<String>,
    search: Option<solve::Options>,
    functions: Vec<function::Binding>,
) -> Result<Value, Failure> {
    let mut allowance = axeyum_ir::poly_big::admitted::Budget::new(
        axeyum_ir::poly_big::admitted::Limits::default(),
    );
    execute_in(
        source,
        policy,
        bindings,
        divisions,
        expected,
        search,
        functions,
        &mut allowance,
    )
}
#[allow(clippy::too_many_arguments)]
fn execute_in(
    source: Source,
    policy: Policy,
    bindings: Option<Vec<Binding>>,
    divisions: Vec<DivisionChoice>,
    expected: Option<String>,
    search: Option<solve::Options>,
    functions: Vec<function::Binding>,
    allowance: &mut axeyum_ir::poly_big::admitted::Budget,
) -> Result<Value, Failure> {
    execute_in_mode(
        source, policy, bindings, divisions, expected, search, functions, allowance, None,
    )
}
#[allow(clippy::too_many_arguments)]
fn execute_in_mode(
    mut source: Source,
    policy: Policy,
    bindings: Option<Vec<Binding>>,
    divisions: Vec<DivisionChoice>,
    expected: Option<String>,
    search: Option<solve::Options>,
    functions: Vec<function::Binding>,
    allowance: &mut axeyum_ir::poly_big::admitted::Budget,
    export: Option<export::Options>,
) -> Result<Value, Failure> {
    if let Some(limits) = export {
        limits.validate()?;
    }
    function::retain_source_declarations(&mut source.functions);
    if let Some(options) = &search {
        options.validate()?;
    }
    let construction_limits = source.construction_limits.unwrap_or_default();
    construction_limits.validate()?;
    let binding_slice = bindings.as_deref().unwrap_or(&[]);
    metadata(&source, &policy, binding_slice, &divisions)?;
    let encoded = serde_json::to_vec(&source).map_err(|e| input(&e.to_string()))?;
    if encoded.len() > MAX_BYTES {
        return Err(Failure::Resource("query_source_byte_limit"));
    }
    let digest = crate::byte_digest(&encoded);
    if let Some(expected) = expected
        && (expected.len() != 64
            || !expected
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
            || expected != digest)
    {
        return Err(input("query source digest mismatch"));
    }
    function::append_completions(&source.nodes, &mut source.functions)?;
    let mut nodes = source.nodes.clone();
    let mut binding_positions = Vec::with_capacity(binding_slice.len());
    for binding in binding_slice {
        binding_positions.push(binding.value.node().map(|node| {
            let index = nodes.len();
            nodes.push(node);
            index
        }));
    }
    let division_start = nodes.len();
    for choice in &divisions {
        nodes.push(choice.numerator.node());
        nodes.push(choice.quotient.node());
    }
    let mut arena = TermArena::new();
    let declared_functions = function::declare(&source.functions, &mut arena, allowance)?;
    let imported_functions =
        function::import_bindings(&functions, &declared_functions, &arena, allowance)?;
    let complete_functions = declared_functions
        .iter()
        .map(|id| imported_functions.iter().any(|(bound, _)| bound == id))
        .collect::<Vec<_>>();
    let function_sorts = declared_functions
        .iter()
        .map(|id| arena.function(*id).2)
        .collect::<Vec<_>>();
    let shapes = admit_with_limits(&nodes, &function_sorts, construction_limits)?;
    let reservation = ledger(&shapes, construction_limits)?;
    let original_roots = roots(&source);
    let mut bound_values = BTreeMap::new();
    for binding in binding_slice {
        let variable = source
            .nodes
            .get(binding.node)
            .ok_or_else(|| input("binding must name a source variable node"))?;
        let name = variable_name(variable)
            .ok_or_else(|| input("binding must name a source variable node"))?;
        if !binding.value.matches(variable) {
            return Err(input("binding value sort differs from the source variable"));
        }
        if bound_values
            .insert(name.to_owned(), binding.value.node())
            .is_some()
        {
            return Err(input("duplicate assignment for a source symbol"));
        }
    }
    let planning = traversal_cost(&source.nodes, &shapes, &original_roots, false, None)?
        .saturating_add(traversal_cost(
            &source.nodes,
            &shapes,
            policy.targets(),
            false,
            None,
        )?)
        .saturating_mul(16)
        .saturating_add((source.scopes.len() + original_roots.len()) as u64 * 128);
    let mut work = reservation.work.saturating_add(planning);
    let mut division_bound: Option<RealBound> = None;
    for index in 0..divisions.len() {
        let bound = shapes[division_start + 2 * index + 1]
            .real
            .ok_or_else(|| input("invalid division-choice bound"))?;
        division_bound = Some(division_bound.map_or(bound, |old| RealBound {
            numerator: old.numerator.max(bound.numerator),
            denominator: old.denominator.max(bound.denominator),
        }));
    }
    let assigned = if bindings.is_some() {
        Some(assigned_shapes(
            &source,
            &bound_values,
            &original_roots,
            division_bound,
            &shapes[..source.nodes.len()],
            &complete_functions,
        )?)
    } else {
        None
    };
    if let Some(assigned) = &assigned
        && original_roots.iter().all(|index| assigned.0[*index].closed)
    {
        work = work.saturating_add(traversal_cost(
            &source.nodes,
            &assigned.0,
            &original_roots,
            true,
            Some(&assigned.1),
        )?);
    }
    if work > construction_limits.work {
        return Err(Failure::Resource("query_work_limit"));
    }
    let mut terms = Vec::with_capacity(nodes.len());
    for node in nodes.iter().cloned() {
        terms.push(node.native_with_functions(&mut arena, &terms, &declared_functions)?);
    }
    let dag = OwnedDag {
        arena,
        terms,
        shapes,
    };
    let mut builder = Query::builder(&dag.arena);
    let mut scopes = vec![ROOT_SCOPE];
    for scope in &source.scopes {
        scopes.push(
            builder
                .scope(scopes[scope.parent], scope.label.clone())
                .map_err(|e| input(&e.to_string()))?,
        );
    }
    for item in &source.assertions {
        builder
            .assert_in(scopes[item.scope], dag.terms[item.node], item.label.clone())
            .map_err(|e| input(&e.to_string()))?;
    }
    for item in &source.assumptions {
        builder
            .assume_in(scopes[item.scope], dag.terms[item.node], item.label.clone())
            .map_err(|e| input(&e.to_string()))?;
    }
    let query = builder.build();
    let targets = policy
        .targets()
        .iter()
        .map(|index| dag.terms[*index])
        .collect::<Vec<_>>();
    let plan = match policy {
        Policy::Full => query.plan_full(&dag.arena),
        Policy::Support { .. } => query.slice_for_targets(&dag.arena, &targets),
        Policy::Exact { .. } => query.slice_exact_targets(&dag.arena, &targets),
    };
    let mut result = json!({"status":"ok","source_sha256":digest,"plan":plan_json(&source,&dag,&query,&plan)?,"native_nodes":dag.arena.len(),"work_estimate":work.to_string(),"deferred_algebraic_nodes":assigned.as_ref().map_or(0,|(_,flags)|flags.iter().filter(|flag|**flag).count()),"assurance":"native_query_planning"});
    result["function_declarations"] = json!(
        declared_functions
            .iter()
            .map(|id| id.index())
            .collect::<Vec<_>>()
    );
    result["native_functions"] = json!(dag.arena.functions().count());
    result["function_signatures"] = function::descriptions(&declared_functions, &dag.arena)?;
    if let Some(options) = export {
        return export::run(&source, &dag, &plan, result, options);
    }
    if let Some(options) = search {
        return solve::run(source, policy, dag, query, plan, result, options, allowance);
    }
    let Some(bindings) = bindings else {
        return Ok(result);
    };
    result["assurance"] = json!("native_original_query_assignment_replay");
    if original_roots
        .iter()
        .any(|index| !assigned.as_ref().expect("replay shapes").0[*index].closed)
    {
        result["status"] = json!("unknown");
        result["reason"] = json!("unassigned_query_dependency");
        return Ok(result);
    }
    let mut assignment = Assignment::new();
    for (id, value) in imported_functions {
        assignment.set_function(id, value);
    }
    let empty = Assignment::new();
    for (index, binding) in bindings.iter().enumerate() {
        let TermNode::Symbol(symbol) = dag.arena.node(dag.terms[binding.node]) else {
            return Err(input("binding target is not a native symbol"));
        };
        let value = if let Some(value) = arrays::parse(&binding.value, allowance)? {
            value
        } else if let Some(value) = algebraic::parse(&binding.value, allowance)? {
            value
        } else {
            let position =
                binding_positions[index].ok_or_else(|| input("missing scalar binding position"))?;
            axeyum_ir::eval_scalar_admitted(&dag.arena, dag.terms[position], &empty, allowance)
                .map_err(replay_error)?
        };
        let sort = dag.arena.sort_of(dag.terms[binding.node]);
        let value = if matches!(sort, Sort::Float { .. } | Sort::RoundingMode) {
            value
                .scalar_at_sort_admitted(sort, allowance)
                .map_err(replay_error)?
        } else {
            if let Sort::Seq(key) = sort {
                sequences::validate_value(&value, key, allowance)?;
            } else if value.sort() != sort {
                return Err(input("native binding sort mismatch"));
            }
            value
        };
        assignment.set(*symbol, value);
    }
    let mut division_keys = std::collections::BTreeSet::new();
    for (index, _) in divisions.iter().enumerate() {
        let position = division_start + 2 * index;
        let NativeValue::Real(numerator) =
            axeyum_ir::eval_scalar_admitted(&dag.arena, dag.terms[position], &empty, allowance)
                .map_err(replay_error)?
        else {
            return Err(input("invalid native division-choice numerator"));
        };
        let NativeValue::Real(quotient) =
            axeyum_ir::eval_scalar_admitted(&dag.arena, dag.terms[position + 1], &empty, allowance)
                .map_err(replay_error)?
        else {
            return Err(input("invalid native division-choice quotient"));
        };
        if !division_keys.insert(numerator) {
            return Err(input("duplicate normalized division-choice key"));
        }
        assignment.set_real_div_zero(numerator, quotient);
    }
    match plan.replay_original_admitted(&dag.arena, &assignment, allowance) {
        Ok(()) => {
            result["status"] = json!("verified");
            result["original_terms_checked"] = json!(query.solver_term_count());
        }
        Err(failure) => {
            let (role, term, reason, status) = match &failure {
                QueryReplayFailure::Unsatisfied { role, term } => {
                    (*role, *term, "unsatisfied_original_term", "rejected")
                }
                QueryReplayFailure::Evaluation { role, term, .. } => {
                    (*role, *term, "native_evaluation_declined", "unknown")
                }
                QueryReplayFailure::NonBoolean { role, term, .. } => {
                    (*role, *term, "native_query_invariant", "error")
                }
            };
            result["status"] = json!(status);
            result["reason"] = json!(reason);
            result["failure"] = term_json(&source, &dag.terms, role, term)?;
            result["detail"] = json!(failure.to_string());
        }
    }
    let usage = allowance.usage();
    result["evaluation_admission"] = json!({"work":usage.work.to_string(),"nominal_bytes":usage.bytes.to_string(),"coefficient_slots":usage.coefficients.to_string(),"refinements":usage.refinements.to_string(),"semantics":"cumulative logical allowance; not a heap or wall-clock bound"});
    Ok(result)
}
fn evaluation_limits_json() -> Value {
    let caps = axeyum_ir::poly_big::admitted::Limits::default();
    json!({"component_bits":caps.component_bits.to_string(),"work":caps.work.to_string(),"nominal_bytes":caps.bytes.to_string(),"coefficient_slots":caps.coefficients.to_string(),"degree":caps.degree,"matrix_dimension":caps.matrix_dimension,"refinements":caps.refinements.to_string()})
}
pub(in crate::ir) fn replay_error(error: IrError) -> Failure {
    match error {
        IrError::AdmissionLimited(_) => Failure::Resource("query_evaluation_admission_limit"),
        other => other.into(),
    }
}
/// Construct and plan native queries, search, and replay original assignments.
/// SAT models require admitted original replay; no kernel theorem is admitted.
#[wasm_bindgen]
#[must_use]
pub fn query_json(request: &str) -> String {
    let mut result = if request.len() > MAX_BYTES {
        Failure::Resource("ir_input_byte_limit").json()
    } else {
        let parsed = serde_json::from_str::<Request>(request).map_err(|e| input(&e.to_string()));
        let value = parsed.and_then(|r|match r {
            Request::Capabilities=>Ok(json!({"status":"ok","construction_limits":ConstructionLimits::capabilities(),"methods":["plan","replay","solve","apply_function","export_smtlib"],"export_limits":export::Options::capabilities(),"export_semantics":"complete original query; scopes are provenance; canonical declaration names with source identity maps; serialization only, no solver verdict or proof","plans":["full","support","exact"],"empty_target_policy":"full plan; support without target symbols also uses a full plan","term_schema":"axeyum.ir.v1","binding_kinds":["bool","bit_vector","integer","real","algebraic_real","string","sequence","array"],"function_binding_targets":["function","function_name"],"function_signature_kinds":["bool","bit_vector","integer","real","float","rounding_mode"],"references":"source node indices and request-local scope creation indices","scope_semantics":"provenance; every assertion and assumption is active","source_digest":"SHA256 of canonical serialized source object","evaluation_limits":evaluation_limits_json(),"algebraic_semantics":"exact low-first integer polynomial and strict rational interval; independent unique-root checking; computed analysis, no kernel proof","assignment_semantics":"explicit typed variable/function bindings and rational division-by-zero interpretations; complete original dependencies required","search_limits":{"timeout_ms_max":60000,"conflicts_max":1000000,"native_nodes_max":MAX_NATIVE_NODES,"cnf_variables_max":262144,"cnf_clauses_max":1000000,"projected_value_bits_max":MAX_WIDTH,"projected_total_bits_max":MAX_BITS,"result_bytes_max":4194304},"search_semantics":"native dispatch for admitted query nodes; SAT requires admitted original model replay; UNSAT is a native solver verdict without exported proof","limits":{"request_bytes":MAX_BYTES,"term_and_binding_nodes":MAX_NODES,"scopes":MAX_SCOPES,"label_bytes":MAX_LABEL_BYTES,"work_estimate":MAX_QUERY_WORK}})),
            Request::ApplyFunction{interpretation,arguments}=>function::apply(interpretation,arguments),
            Request::Solve{source,plan,limits,expected_source_sha256}=>execute(source,plan,None,vec![],expected_source_sha256,Some(limits),vec![]),
            Request::ExportSmtlib{source,limits,expected_source_sha256}=>export::execute(source,limits,expected_source_sha256),
            Request::Plan{source,plan}=>execute(source,plan,None,vec![],None,None,vec![]),
            Request::Replay{source,plan,bindings,functions,real_div_zero,expected_source_sha256}=>execute(source,plan,Some(bindings),real_div_zero,expected_source_sha256,None,functions),
        });
        value.unwrap_or_else(Failure::json)
    };
    result["schema"] = json!("axeyum.query.v1");
    result["kernel_admitted"] = json!(false);
    if request.len() <= MAX_BYTES {
        result["input_sha256"] = json!(crate::byte_digest(request.as_bytes()));
    }
    result.to_string()
}

#[cfg(test)]
mod tests {
    use super::*;
    fn call(value: Value) -> Value {
        serde_json::from_str(&query_json(&value.to_string())).unwrap()
    }
    fn bool_source() -> Value {
        json!({"nodes":[{"op":"bool_variable","name":"p"},{"op":"bool_variable","name":"q"}],"assertions":[{"node":0},{"node":1}]})
    }
    fn boolean(node: usize, value: bool) -> Value {
        json!({"node":node,"value":{"kind":"bool","value":value}})
    }
    fn division_source() -> Value {
        json!({"nodes":[{"op":"real","numerator":"1","denominator":"2"},{"op":"real","numerator":"0","denominator":"1"},{"op":"binary","kind":"real_div","lhs":0,"rhs":1},{"op":"real","numerator":"7","denominator":"1"},{"op":"binary","kind":"eq","lhs":2,"rhs":3}],"assertions":[{"node":4}]})
    }
    fn division_choice(numerator: &str, denominator: &str, quotient: &str) -> Value {
        json!({"numerator":{"numerator":numerator,"denominator":denominator},"quotient":{"numerator":quotient,"denominator":"1"}})
    }
    #[test]
    fn native_plans_preserve_roles_scopes_and_keys() {
        let source = json!({"nodes":[{"op":"bool_variable","name":"p"},{"op":"bool_variable","name":"q"},{"op":"bool","value":true}],"scopes":[{"parent":0,"label":"branch"}],"assertions":[{"node":0,"scope":1,"label":"p"},{"node":1}],"assumptions":[{"node":2,"scope":1}]});
        let result =
            call(json!({"op":"plan","source":source,"plan":{"kind":"support","targets":[0]}}));
        assert_eq!(result["status"], "ok");
        assert_eq!(result["plan"]["original_terms"], 3);
        assert_eq!(result["plan"]["planned_terms"].as_array().unwrap().len(), 2);
        assert_eq!(result["plan"]["dropped_terms"][0]["node"], 1);
        assert_eq!(
            result["plan"]["dropped_terms"][0]["reason"],
            "disjoint_support"
        );
        assert_eq!(result["plan"]["planned_terms"][1]["role"], "assumption");
        assert_eq!(result["plan"]["scopes"][1]["parent"], 0);
        assert_eq!(result["plan"]["target_support"][0]["name"], "p");
        let mut relabeled = source.clone();
        relabeled["assertions"][0]["label"] = json!("renamed");
        let other = call(json!({"op":"plan","source":relabeled}));
        assert_eq!(
            result["plan"]["original_key"],
            other["plan"]["original_key"]
        );
        assert_ne!(result["source_sha256"], other["source_sha256"]);
    }
    #[test]
    fn original_replay_retains_the_callers_numeric_allowance() {
        let source: Source = serde_json::from_value(
            json!({"nodes":[{"op":"bool","value":true}],"assertions":[{"node":0}]}),
        )
        .unwrap();
        let mut denied =
            axeyum_ir::poly_big::admitted::Budget::new(axeyum_ir::poly_big::admitted::Limits {
                work: 0,
                ..Default::default()
            });
        let result = execute_in(
            source.clone(),
            Policy::Full,
            Some(vec![]),
            vec![],
            None,
            None,
            vec![],
            &mut denied,
        )
        .unwrap();
        assert_eq!(result["status"], "unknown");
        assert_eq!(result["reason"], "native_evaluation_declined");
        let mut positive = axeyum_ir::poly_big::admitted::Budget::new(Default::default());
        assert_eq!(
            execute_in(
                source,
                Policy::Full,
                Some(vec![]),
                vec![],
                None,
                None,
                vec![],
                &mut positive
            )
            .unwrap()["status"],
            "verified"
        );
        assert!(positive.usage().work > 0);
    }
    #[test]
    fn fp_and_rounding_variables_replay_with_owning_sort_completion() {
        let source = json!({"nodes":[
            {"op":"float_variable","name":"f","exp":2,"sig":3},
            {"op":"bit_vector","bits":"01101"},
            {"op":"float_from_bits","arg":1,"exp":2,"sig":3},
            {"op":"binary","kind":"eq","lhs":0,"rhs":2},
            {"op":"rounding_mode_variable","name":"r"},
            {"op":"bit_vector","bits":"100"},
            {"op":"rounding_mode_from_bits","arg":5},
            {"op":"binary","kind":"eq","lhs":4,"rhs":6}
        ],"assertions":[{"node":3},{"node":7}]});
        let bindings = json!([
            {"node":0,"value":{"kind":"bit_vector","bits":"11111"}},
            {"node":4,"value":{"kind":"bit_vector","bits":"111"}}
        ]);
        let result = call(json!({"op":"replay","source":source.clone(),"bindings":bindings}));
        assert_eq!(result["status"], "verified", "{result}");
        assert_eq!(result["original_terms_checked"], 2);
        let wrong = call(json!({"op":"replay","source":source,"bindings":[
            {"node":0,"value":{"kind":"bit_vector","bits":"00000"}},
            {"node":4,"value":{"kind":"bit_vector","bits":"111"}}
        ]}));
        assert_ne!(wrong["status"], "verified", "{wrong}");
    }
    #[test]
    fn literal_assignments_replay_all_admitted_scalar_sorts() {
        let source = json!({"nodes":[
            {"op":"bool_variable","name":"p"},{"op":"bit_vector_variable","name":"x","width":8},
            {"op":"bit_vector","bits":"00101010"},{"op":"binary","kind":"eq","lhs":1,"rhs":2},
            {"op":"integer_variable","name":"i"},{"op":"integer","value":"-7"},{"op":"binary","kind":"eq","lhs":4,"rhs":5},
            {"op":"real_variable","name":"r"},{"op":"real","numerator":"1","denominator":"3"},{"op":"binary","kind":"eq","lhs":7,"rhs":8},
            {"op":"real_variable","name":"a"},{"op":"binary","kind":"real_mul","lhs":10,"rhs":10},{"op":"real","numerator":"2","denominator":"1"},{"op":"binary","kind":"eq","lhs":11,"rhs":12},
            {"op":"string_variable","name":"text"},{"op":"string","code_points":[0,55296,196607]},
            {"op":"binary","kind":"eq","lhs":14,"rhs":15},
            {"op":"sequence_variable","name":"xs","element":{"kind":"bool"}},
            {"op":"sequence","element":{"kind":"bool"},"elements":[{"kind":"bool","value":true}]},
            {"op":"binary","kind":"eq","lhs":17,"rhs":18},
            {"op":"array_variable","name":"map","index":{"kind":"bool"},"element":{"kind":"bool"}},
            {"op":"const_array","index":{"kind":"bool"},"value":0},
            {"op":"binary","kind":"eq","lhs":20,"rhs":21}
        ],"assertions":[{"node":0},{"node":3},{"node":6},{"node":9},{"node":13},{"node":16},{"node":19},{"node":22}]});
        let bindings = json!([boolean(0,true),
            {"node":1,"value":{"kind":"bit_vector","bits":"00101010"}},
            {"node":4,"value":{"kind":"integer","value":"-7"}},
            {"node":7,"value":{"kind":"real","numerator":"2","denominator":"6"}},
            {"node":10,"value":{"kind":"algebraic_real","polynomial":["-2","0","1"],"lower":{"numerator":"1","denominator":"1"},"upper":{"numerator":"2","denominator":"1"}}},
            {"node":14,"value":{"kind":"string","code_points":[0,55296,196607]}},
            {"node":17,"value":{"kind":"sequence","element":{"kind":"bool"},"elements":[{"kind":"bool","value":true}]}},
            {"node":20,"value":{"kind":"array","index":{"kind":"bool"},"element":{"kind":"bool"},"default":{"kind":"bool","value":true},"entries":[]}}
        ]);
        let capabilities = call(json!({"op":"capabilities"}));
        let covered = bindings
            .as_array()
            .unwrap()
            .iter()
            .map(|b| b["value"]["kind"].as_str().unwrap())
            .collect::<std::collections::BTreeSet<_>>();
        let advertised = capabilities["binding_kinds"]
            .as_array()
            .unwrap()
            .iter()
            .map(|k| k.as_str().unwrap())
            .collect::<std::collections::BTreeSet<_>>();
        assert_eq!(covered, advertised);
        let result = call(json!({"op":"replay","source":source,"bindings":bindings}));
        assert_eq!(result["status"], "verified");
        assert_eq!(result["original_terms_checked"], 8);
        assert!(
            result["evaluation_admission"]["work"]
                .as_str()
                .unwrap()
                .parse::<u64>()
                .unwrap()
                > 0
        );
        assert!(
            result["evaluation_admission"]["nominal_bytes"]
                .as_str()
                .unwrap()
                .parse::<u64>()
                .unwrap()
                > 0
        );
        assert_eq!(capabilities["evaluation_limits"]["work"], "100000000");
        assert_eq!(
            result["assurance"],
            "native_original_query_assignment_replay"
        );
        assert_eq!(result["kernel_admitted"], false);
        let interpreted = call(
            json!({"op":"replay","source":division_source(),"real_div_zero":[division_choice("1","2","7")]}),
        );
        assert_eq!(interpreted["status"], "verified");
    }
    #[test]
    fn algebraic_and_scalar_bindings_keep_division_positions_exact() {
        let source = json!({"nodes":[
            {"op":"real_variable","name":"a"},{"op":"real_variable","name":"r"},
            {"op":"real","numerator":"2","denominator":"1"},{"op":"binary","kind":"real_mul","lhs":0,"rhs":0},{"op":"binary","kind":"eq","lhs":3,"rhs":2},
            {"op":"real","numerator":"1","denominator":"1"},{"op":"real","numerator":"0","denominator":"1"},{"op":"binary","kind":"real_div","lhs":5,"rhs":6},
            {"op":"real","numerator":"7","denominator":"1"},{"op":"binary","kind":"eq","lhs":7,"rhs":8},
            {"op":"real","numerator":"1","denominator":"3"},{"op":"binary","kind":"eq","lhs":1,"rhs":10}
        ],"assertions":[{"node":4},{"node":9},{"node":11}]});
        let bindings = json!([
            {"node":0,"value":{"kind":"algebraic_real","polynomial":["-2","0","1"],"lower":{"numerator":"1","denominator":"1"},"upper":{"numerator":"2","denominator":"1"}}},
            {"node":1,"value":{"kind":"real","numerator":"1","denominator":"3"}}
        ]);
        let result = call(
            json!({"op":"replay","source":source,"bindings":bindings,"real_div_zero":[division_choice("1","1","7")]}),
        );
        assert_eq!(result["status"], "verified", "{result}");
        assert_eq!(result["original_terms_checked"], 3);
        assert!(result["deferred_algebraic_nodes"].as_u64().unwrap() > 0);
    }
    #[test]
    fn original_replay_rejects_sliced_only_assignments() {
        let source = json!({"nodes":[{"op":"bool","value":false},{"op":"bool","value":true}],"assertions":[{"node":0}]});
        let full = call(json!({"op":"solve","source":source,"plan":{"kind":"exact","targets":[]}}));
        assert_eq!(full["status"], "unsat", "{full}");
        assert_eq!(full["plan"]["is_sliced"], false);
        let searched =
            call(json!({"op":"solve","source":source,"plan":{"kind":"exact","targets":[1]}}));
        assert_eq!(
            searched["plan"]["planned_terms"].as_array().unwrap().len(),
            0
        );
        assert_eq!(searched["plan"]["dropped_terms"][0]["node"], 0);
        assert_eq!(searched["status"], "unknown", "{searched}");
        assert_eq!(searched["reason"], "projected_original_model_not_verified");
        assert_eq!(searched["model_replay"]["status"], "rejected");
        assert!(searched.get("model").is_none());
        assert_eq!(
            call(json!({"op":"replay","source":division_source()}))["status"],
            "rejected"
        );
        let result = call(
            json!({"op":"replay","source":bool_source(),"plan":{"kind":"exact","targets":[0]},"bindings":[boolean(0,true),boolean(1,false)]}),
        );
        assert_eq!(result["status"], "rejected");
        assert_eq!(result["failure"]["role"], "assertion");
        assert_eq!(result["failure"]["index"], 1);
        let mut source = bool_source();
        source["assertions"] = json!([{"node":0}]);
        source["assumptions"] = json!([{"node":1}]);
        let result = call(
            json!({"op":"replay","source":source,"plan":{"kind":"exact","targets":[0]},"bindings":[boolean(0,true),boolean(1,false)]}),
        );
        assert_eq!(result["status"], "rejected");
        assert_eq!(result["failure"]["role"], "assumption");
        let result = call(
            json!({"op":"replay","source":{"nodes":[{"op":"bool","value":false}],"assertions":[{"node":0}]},"plan":{"kind":"exact","targets":[]}}),
        );
        assert_eq!(result["status"], "rejected");
    }
    #[test]
    fn assignment_identity_types_and_unassigned_dependencies_are_checked() {
        assert_eq!(
            call(
                json!({"op":"replay","source":division_source(),"real_div_zero":[division_choice("1","2","7"),division_choice("2","4","8")]})
            )["status"],
            "error"
        );
        assert_eq!(
            call(json!({"op":"replay","source":bool_source(),"bindings":[boolean(0,true)]}))["reason"],
            "unassigned_query_dependency"
        );
        let alias = json!({"nodes":[{"op":"bool_variable","name":"p"},{"op":"bool_variable","name":"p"}],"assertions":[{"node":0}]});
        assert_eq!(
            call(
                json!({"op":"replay","source":alias,"bindings":[boolean(0,true),boolean(1,false)]})
            )["status"],
            "error"
        );
        assert_eq!(
            call(
                json!({"op":"replay","source":bool_source(),"bindings":[{"node":0,"value":{"kind":"integer","value":"1"}}]})
            )["status"],
            "error"
        );
        assert_eq!(
            call(
                json!({"op":"replay","source":{"nodes":[{"op":"bool","value":true}],"assertions":[{"node":0}]},"bindings":[boolean(0,true)]})
            )["status"],
            "error"
        );
        assert_eq!(
            call(
                json!({"op":"plan","source":{"nodes":[{"op":"integer","value":"1"}],"assertions":[{"node":0}]}})
            )["status"],
            "error"
        );
        assert_eq!(
            call(
                json!({"op":"replay","source":{"nodes":[{"op":"bool","value":true}],"assertions":[{"node":0}]}})
            )["status"],
            "verified"
        );
    }
    #[test]
    fn replay_admission_follows_assigned_values_and_live_roots() {
        let mut interpreted = division_source();
        interpreted["nodes"].as_array_mut().unwrap().extend([
            json!({"op":"unary","kind":"real_to_int","arg":2}),
            json!({"op":"binary","kind":"int_mul","lhs":5,"rhs":5}),
            json!({"op":"binary","kind":"int_ge","lhs":6,"rhs":5}),
        ]);
        interpreted["assertions"] = json!([{"node":7}]);
        assert_eq!(
            call(
                json!({"op":"replay","source":interpreted,"real_div_zero":[division_choice("1","2",&"9".repeat(600))]})
            )["reason"],
            "ir_width_limit"
        );
        let mut nodes = vec![json!({"op":"integer_variable","name":"x"})];
        for index in 0..6 {
            nodes.push(json!({"op":"binary","kind":"int_mul","lhs":index,"rhs":index}));
        }
        nodes.push(json!({"op":"integer","value":"0"}));
        nodes.push(json!({"op":"binary","kind":"int_ge","lhs":6,"rhs":7}));
        nodes.push(json!({"op":"bool","value":true}));
        let binding = json!({"node":0,"value":{"kind":"integer","value":"340282366920938463463374607431768211457"}});
        let result = call(
            json!({"op":"replay","source":{"nodes":nodes,"assertions":[{"node":8}]},"bindings":[binding]}),
        );
        assert_eq!(result["reason"], "ir_width_limit");
        let result = call(
            json!({"op":"replay","source":{"nodes":nodes,"assertions":[{"node":9}]},"bindings":[binding]}),
        );
        assert_eq!(result["status"], "verified");
    }
    #[test]
    fn source_binding_and_metadata_limits_precede_native_work() {
        let source = json!({"nodes":[{"op":"bool","value":true}],"assertions":[{"node":0}]});
        let plan = call(json!({"op":"plan","source":source}));
        assert_eq!(
            call(
                json!({"op":"replay","source":source,"expected_source_sha256":plan["source_sha256"]})
            )["status"],
            "verified"
        );
        let mut changed = source.clone();
        changed["nodes"][0]["value"] = json!(false);
        assert_eq!(
            call(
                json!({"op":"replay","source":changed,"expected_source_sha256":plan["source_sha256"]})
            )["status"],
            "error"
        );
        for extra in [
            json!({"scopes":[{"parent":1}]}),
            json!({"assertions":[{"node":0,"scope":1}]}),
            json!({"assertions":[{"node":1}]}),
            json!({"assertions":[{"node":0,"label":"x".repeat(257)}]}),
        ] {
            let mut input = source.clone();
            for (key, value) in extra.as_object().unwrap() {
                input[key] = value.clone();
            }
            assert_eq!(call(json!({"op":"plan","source":input}))["status"], "error");
        }
        let scopes = vec![json!({"parent":0}); MAX_SCOPES];
        assert_eq!(
            call(json!({"op":"plan","source":{"nodes":[],"scopes":scopes}}))["reason"],
            "query_scope_limit"
        );
        let entries = vec![json!({"node":1}); MAX_NODES];
        assert_eq!(
            call(
                json!({"op":"plan","source":{"nodes":[{"op":"bit_vector","bits":"1".repeat(4096)},{"op":"binary","kind":"eq","lhs":0,"rhs":0}],"assertions":entries}})
            )["reason"],
            "query_work_limit"
        );
        let oversized: Value =
            serde_json::from_str(&query_json(&" ".repeat(MAX_BYTES + 1))).unwrap();
        assert_eq!(oversized["reason"], "ir_input_byte_limit");
        assert!(oversized.get("input_sha256").is_none());
    }
    #[test]
    fn promoted_rational_planning_uses_native_value_keys() {
        let source = json!({"nodes":[{"op":"real","numerator":"170141183460469231731687303715884105728","denominator":"1"},{"op":"real","numerator":"0","denominator":"1"},{"op":"binary","kind":"real_gt","lhs":0,"rhs":1}],"assertions":[{"node":2}]});
        let first = call(json!({"op":"plan","source":source}));
        assert_eq!(first["status"], "ok");
        let mut equivalent = source.clone();
        equivalent["nodes"][0]["numerator"] = json!("340282366920938463463374607431768211456");
        equivalent["nodes"][0]["denominator"] = json!("2");
        let second = call(json!({"op":"plan","source":equivalent}));
        assert_eq!(
            first["plan"]["original_key"],
            second["plan"]["original_key"]
        );
        assert_ne!(first["source_sha256"], second["source_sha256"]);
    }
}
