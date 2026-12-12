//! Logical pre-allocation and rendering accounts for native SMT-LIB export.
use super::{Op, Sort, TermArena, TermId, TermNode, write_script_in};

/// Explicit logical allowances for native export; not heap or elapsed-time caps.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExportLimits {
    /// Reachable term nodes.
    pub nodes: u64,
    /// Term argument edges, including repeated arguments.
    pub edges: u64,
    /// Maximum magnitude bits in one numeric component.
    pub numeric_bits: u64,
    /// Cumulative admitted source-name bytes.
    pub name_bytes: u64,
    /// Cumulative expanded sort components.
    pub sort_components: u64,
    /// Logical traversal, formatting and naming work.
    pub work: u64,
    /// Cumulative logical temporary and output storage reservations.
    pub storage: u64,
    /// Maximum appended script bytes.
    pub output_bytes: u64,
}
impl Default for ExportLimits {
    fn default() -> Self {
        Self {
            nodes: 131_072,
            edges: 1_048_576,
            numeric_bits: 1_048_576,
            name_bytes: 1_048_576,
            sort_components: 1_048_576,
            work: 10_000_000_000,
            storage: 268_435_456,
            output_bytes: 4_194_304,
        }
    }
}

/// The specific logical export allowance that was exhausted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExportLimit {
    /// Reachable term population.
    Nodes,
    /// Term argument edges.
    Edges,
    /// Numeric precision.
    NumericBits,
    /// Source-name storage.
    NameBytes,
    /// Expanded sort population or supported recursive sort depth.
    SortComponents,
    /// Logical work.
    Work,
    /// Logical storage or address space.
    Storage,
    /// Appended output bytes.
    OutputBytes,
}
impl std::fmt::Display for ExportLimit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "SMT-LIB export allowance exhausted: {self:?}")
    }
}
impl std::error::Error for ExportLimit {}

pub(super) struct Budget {
    remaining: Option<ExportLimits>,
    pub(super) failure: Option<ExportLimit>,
    nodes: u64,
}
impl Budget {
    pub(super) const fn unlimited() -> Self {
        Self {
            remaining: None,
            failure: None,
            nodes: 0,
        }
    }
    fn limited(limits: ExportLimits) -> Self {
        Self {
            remaining: Some(limits),
            failure: None,
            nodes: 0,
        }
    }
    fn charge(&mut self, resource: ExportLimit, amount: u64) -> std::fmt::Result {
        let Some(remaining) = &mut self.remaining else {
            return Ok(());
        };
        let counter = match resource {
            ExportLimit::Nodes => &mut remaining.nodes,
            ExportLimit::Edges => &mut remaining.edges,
            ExportLimit::NameBytes => &mut remaining.name_bytes,
            ExportLimit::SortComponents => &mut remaining.sort_components,
            ExportLimit::Work => &mut remaining.work,
            ExportLimit::Storage => &mut remaining.storage,
            ExportLimit::NumericBits | ExportLimit::OutputBytes => {
                unreachable!("not cumulative counters")
            }
        };
        if amount > *counter {
            self.failure = Some(resource);
            return Err(std::fmt::Error);
        }
        *counter -= amount;
        Ok(())
    }
    pub(super) fn storage(&mut self, bytes: u64) -> std::fmt::Result {
        self.charge(ExportLimit::Storage, bytes)
    }
    pub(super) fn work(&mut self, units: u64) -> std::fmt::Result {
        self.charge(ExportLimit::Work, units)
    }
    pub(super) fn roots(&mut self, count: usize) -> std::fmt::Result {
        let count = u64::try_from(count).map_err(|_| {
            self.failure = Some(ExportLimit::Storage);
            std::fmt::Error
        })?;
        self.storage(count.saturating_mul(32))?;
        self.work(count)
    }
    pub(super) fn edge(&mut self) -> std::fmt::Result {
        self.charge(ExportLimit::Edges, 1)?;
        self.storage(64)?;
        self.work(1)
    }
    pub(super) fn node(&mut self, arena: &TermArena, term: TermId) -> std::fmt::Result {
        if self.remaining.is_none() {
            return Ok(());
        }
        self.charge(ExportLimit::Nodes, 1)?;
        self.nodes += 1;
        self.storage(512)?;
        self.work(1)?;
        self.sort(arena, arena.sort_of(term))?;
        match arena.node(term) {
            TermNode::RealConst(value) => {
                let (num, den) = value.component_bits();
                self.precision(num)?;
                self.precision(den)?;
            }
            TermNode::IntConst(value) => {
                self.precision(u64::from(128 - value.unsigned_abs().leading_zeros()))?;
            }
            TermNode::BvConst { width, .. } => self.precision(u64::from(*width))?,
            TermNode::WideIntConst(value) => self.precision(value.bits())?,
            TermNode::WideBvConst(value) => self.precision(u64::from(value.width()))?,
            TermNode::App {
                op: Op::Forall(var) | Op::Exists(var),
                ..
            } => {
                let (name, sort) = arena.symbol(*var);
                self.name(name)?;
                self.sort(arena, sort)?;
            }
            _ => {}
        }
        Ok(())
    }
    pub(super) fn name(&mut self, name: &str) -> std::fmt::Result {
        let bytes = name.len() as u64;
        self.charge(ExportLimit::NameBytes, bytes)?;
        self.storage(bytes.saturating_mul(8))?;
        self.work(bytes)
    }
    pub(super) fn sort(&mut self, arena: &TermArena, sort: Sort) -> std::fmt::Result {
        if self.remaining.is_none() {
            return Ok(());
        }
        let mut stack = vec![(sort, 0_u32)];
        while let Some((sort, depth)) = stack.pop() {
            if depth > 128 {
                self.failure = Some(ExportLimit::SortComponents);
                return Err(std::fmt::Error);
            }
            self.charge(ExportLimit::SortComponents, 1)?;
            self.storage(128)?;
            self.work(1)?;
            match sort {
                Sort::Array { index, element } => {
                    stack.push((arena.array_key_sort(index), depth + 1));
                    stack.push((arena.array_key_sort(element), depth + 1));
                }
                Sort::Seq(element) => stack.push((arena.array_key_sort(element), depth + 1)),
                Sort::Uninterpreted(id) => self.name(arena.uninterpreted_sort_name(id))?,
                _ => {}
            }
        }
        Ok(())
    }
    fn precision(&mut self, bits: u64) -> std::fmt::Result {
        if self
            .remaining
            .is_some_and(|limits| bits > limits.numeric_bits)
        {
            self.failure = Some(ExportLimit::NumericBits);
            return Err(std::fmt::Error);
        }
        Ok(())
    }
    pub(super) fn naming(&mut self) -> std::fmt::Result {
        // Includes conservative repeated fresh-name collision probing and sorting.
        self.work(
            self.nodes
                .saturating_mul(self.nodes)
                .saturating_add(self.nodes),
        )
    }
    pub(super) fn render(&mut self, arena: &TermArena, term: TermId) -> std::fmt::Result {
        if self.remaining.is_none() {
            return Ok(());
        }
        self.work(1)?;
        let bits = match arena.node(term) {
            TermNode::RealConst(value) => {
                let (num, den) = value.component_bits();
                num.saturating_add(den)
            }
            TermNode::WideIntConst(value) => value.bits(),
            TermNode::WideBvConst(value) => u64::from(value.width()),
            _ => 0,
        };
        // Charge before any arbitrary-precision clone or decimal conversion.
        self.work(bits.saturating_mul(bits).saturating_add(bits))?;
        self.storage(bits.saturating_add(7).saturating_div(8).saturating_mul(32))
    }
}

struct Output {
    text: String,
    remaining: u64,
    failure: Option<ExportLimit>,
}
impl std::fmt::Write for Output {
    fn write_str(&mut self, text: &str) -> std::fmt::Result {
        let bytes = text.len() as u64;
        if bytes > self.remaining {
            self.failure = Some(ExportLimit::OutputBytes);
            return Err(std::fmt::Error);
        }
        self.text.try_reserve(text.len()).map_err(|_| {
            self.failure = Some(ExportLimit::Storage);
            std::fmt::Error
        })?;
        self.text.push_str(text);
        self.remaining -= bytes;
        Ok(())
    }
}

/// Exports with explicit logical planning/formatting allowances and an output cap.
///
/// Exhaustion returns its allowance, never a successful partial script. These
/// accounts are conservative logical reservations, not allocator or time bounds.
/// Sort nesting beyond 128 is declined before the legacy recursive formatter.
/// Semantic support is exactly that of the native writer; admission does not
/// establish universal round-trip support or check a proof.
///
/// # Errors
/// Returns the exhausted allowance; allocation refusal is `Storage`.
///
/// # Panics
/// Panics if an assertion does not belong to `arena`.
pub fn write_script_with_limits(
    arena: &TermArena,
    assertions: &[TermId],
    limits: ExportLimits,
) -> Result<String, ExportLimit> {
    export_in(
        arena,
        assertions,
        limits,
        super::names::Policy::Source,
        &mut None,
    )
}

/// Exports with disjoint identity-derived declaration names and an identity receipt.
/// Uses the ALL logic header rather than guessing a fragment from declarations.
/// The resource and semantic limitations of `write_script_with_limits` apply.
///
/// # Errors
/// Returns the exhausted resource allowance without partial script or receipt.
///
/// # Panics
/// Panics if an assertion does not belong to `arena`.
pub fn write_script_canonical_with_limits(
    arena: &TermArena,
    assertions: &[TermId],
    limits: ExportLimits,
) -> Result<super::CanonicalExport, ExportLimit> {
    let mut manifest = Some(super::names::Manifest::default());
    let script = export_in(
        arena,
        assertions,
        limits,
        super::names::Policy::Canonical,
        &mut manifest,
    )?;
    let mut manifest = manifest.expect("canonical manifest was supplied");
    manifest.symbols.sort_by_key(|entry| entry.symbol);
    manifest.functions.sort_by_key(|entry| entry.function);
    manifest.sorts.sort_by_key(|entry| entry.sort);
    Ok(super::CanonicalExport {
        script,
        symbols: manifest.symbols,
        functions: manifest.functions,
        sorts: manifest.sorts,
    })
}

fn export_in(
    arena: &TermArena,
    assertions: &[TermId],
    limits: ExportLimits,
    policy: super::names::Policy,
    manifest: &mut Option<super::names::Manifest>,
) -> Result<String, ExportLimit> {
    if limits.storage > isize::MAX as u64 || limits.output_bytes > isize::MAX as u64 {
        return Err(ExportLimit::Storage);
    }
    if limits.work == u64::MAX {
        return Err(ExportLimit::Work);
    }
    if limits.edges > u64::from(u32::MAX) {
        return Err(ExportLimit::Edges);
    }
    let mut budget = Budget::limited(limits);
    // Reserve output capacity growth logically before any planning allocation.
    budget
        .storage(limits.output_bytes.saturating_mul(2))
        .map_err(|_| ExportLimit::Storage)?;
    budget
        .work(limits.output_bytes.saturating_mul(4))
        .map_err(|_| ExportLimit::Work)?;
    let mut out = Output {
        text: String::new(),
        remaining: limits.output_bytes,
        failure: None,
    };
    write_script_in(arena, assertions, &mut out, &mut budget, policy, manifest).map_err(|_| {
        budget
            .failure
            .or(out.failure)
            .unwrap_or(ExportLimit::OutputBytes)
    })?;
    Ok(out.text)
}

#[cfg(test)]
mod tests {
    use super::super::write_script;
    use super::*;
    use axeyum_ir::ArraySortKey;

    #[test]
    fn admitted_export_matches_native_text_and_declines_each_population_limit() {
        let source = crate::parse_script(
            "(declare-const x (_ BitVec 8)) \
             (declare-fun f ((_ BitVec 8)) (_ BitVec 8)) \
             (assert (= (f (bvadd x #x01)) (bvadd x #x01)))",
        )
        .unwrap();
        let expected = write_script(&source.arena, &source.assertions);
        assert_eq!(
            write_script_with_limits(&source.arena, &source.assertions, ExportLimits::default())
                .unwrap(),
            expected
        );
        for (limits, reason) in [
            (
                ExportLimits {
                    nodes: 0,
                    ..ExportLimits::default()
                },
                ExportLimit::Nodes,
            ),
            (
                ExportLimits {
                    edges: 0,
                    ..ExportLimits::default()
                },
                ExportLimit::Edges,
            ),
            (
                ExportLimits {
                    name_bytes: 0,
                    ..ExportLimits::default()
                },
                ExportLimit::NameBytes,
            ),
            (
                ExportLimits {
                    numeric_bits: 0,
                    ..ExportLimits::default()
                },
                ExportLimit::NumericBits,
            ),
            (
                ExportLimits {
                    sort_components: 0,
                    ..ExportLimits::default()
                },
                ExportLimit::SortComponents,
            ),
            (
                ExportLimits {
                    storage: 0,
                    ..ExportLimits::default()
                },
                ExportLimit::Storage,
            ),
            (
                ExportLimits {
                    work: 0,
                    ..ExportLimits::default()
                },
                ExportLimit::Work,
            ),
            (
                ExportLimits {
                    output_bytes: 0,
                    ..ExportLimits::default()
                },
                ExportLimit::OutputBytes,
            ),
        ] {
            assert_eq!(
                write_script_with_limits(&source.arena, &source.assertions, limits),
                Err(reason)
            );
        }
        for output_bytes in [expected.len() as u64 - 1, expected.len() as u64] {
            let result = write_script_with_limits(
                &source.arena,
                &source.assertions,
                ExportLimits {
                    output_bytes,
                    ..ExportLimits::default()
                },
            );
            if output_bytes < expected.len() as u64 {
                assert_eq!(result, Err(ExportLimit::OutputBytes));
            } else {
                assert_eq!(result.unwrap(), expected);
            }
        }
    }

    #[test]
    fn numeric_conversion_work_is_charged_before_promoted_materialization() {
        let source = crate::parse_script(
            "(declare-const x Real) \
             (assert (= x 170141183460469231731687303715884105728.0))",
        )
        .unwrap();
        let expected = write_script(&source.arena, &source.assertions);
        let limits = ExportLimits {
            output_bytes: expected.len() as u64,
            ..ExportLimits::default()
        };
        assert_eq!(
            write_script_with_limits(&source.arena, &source.assertions, limits).unwrap(),
            expected
        );
        assert_eq!(
            write_script_with_limits(
                &source.arena,
                &source.assertions,
                ExportLimits {
                    numeric_bits: 127,
                    ..limits
                }
            ),
            Err(ExportLimit::NumericBits)
        );
        // Planning and the output reservation fit; exact decimal conversion does not.
        assert_eq!(
            write_script_with_limits(
                &source.arena,
                &source.assertions,
                ExportLimits {
                    work: limits.output_bytes * 4 + 1000,
                    ..limits
                }
            ),
            Err(ExportLimit::Work)
        );
    }

    #[test]
    fn unused_arena_terms_do_not_consume_reachable_export_limits() {
        let mut arena = TermArena::new();
        for index in 0..1000 {
            arena.bv_var(&format!("unused{index}"), 8).unwrap();
        }
        let root = arena.bool_const(true);
        let limits = ExportLimits {
            nodes: 1,
            edges: 0,
            name_bytes: 0,
            numeric_bits: 0,
            sort_components: 1,
            ..ExportLimits::default()
        };
        assert_eq!(
            write_script_with_limits(&arena, &[root], limits).unwrap(),
            write_script(&arena, &[root])
        );
    }
    #[test]
    fn overdeep_sort_declines_before_recursive_native_formatting() {
        let mut arena = TermArena::new();
        let mut key = ArraySortKey::Bool;
        for _ in 0..160 {
            key = ArraySortKey::Array(arena.intern_array_sort(ArraySortKey::Bool, key));
        }
        let symbol = arena
            .declare(
                "nested",
                Sort::Array {
                    index: ArraySortKey::Bool,
                    element: key,
                },
            )
            .unwrap();
        let array = arena.var(symbol);
        let assertion = arena.eq(array, array).unwrap();
        assert_eq!(
            write_script_with_limits(&arena, &[assertion], ExportLimits::default()),
            Err(ExportLimit::SortComponents)
        );
    }
}
