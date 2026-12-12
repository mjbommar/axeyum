//! The term arena: interned storage plus typed, sort-checked builders.

use std::collections::BTreeMap;

use crate::error::IrError;
use crate::fast_map::FastMap;
use crate::sort::{ArraySortId, ArraySortKey, MAX_BV_WIDTH, Sort, SortId, mask};
use crate::term::{ConstructorId, DatatypeId, FuncId, Op, SymbolId, TermId, TermNode};

#[derive(Debug, Clone)]
struct InternedArraySort {
    index: ArraySortKey,
    element: ArraySortKey,
    valid: bool,
}

/// Append-only arena owning symbols and hash-consed terms.
///
/// Structurally equal terms intern to the same [`TermId`]; IDs are assigned
/// densely in insertion order, so identical construction sequences yield
/// identical IDs (determinism rule). Term handles carry no lifetimes; using
/// a `TermId` from a different arena is a contract violation caught only by
/// bounds checks.
///
/// `Clone` produces an identical arena — same symbols, functions, and
/// hash-consed nodes at the same dense IDs — so every `TermId`/`SymbolId` from
/// the original remains valid in the clone (and vice versa). This is the
/// intended way to obtain a disposable scratch arena for additive, in-place
/// transformations (e.g. the lazy bit-blasting abstraction, which declares
/// fresh symbols) without mutating a caller's `&TermArena`. Clones are deep;
/// use deliberately, not in hot loops.
#[derive(Debug, Default, Clone)]
pub struct TermArena {
    symbols: Vec<(String, Sort)>,
    symbol_lookup: FastMap<String, SymbolId>,
    /// Name → id map for symbols minted by internal reductions
    /// ([`TermArena::declare_internal`]). Deliberately **disjoint** from
    /// `symbol_lookup`: the same name string may appear in both maps as two
    /// distinct [`SymbolId`]s (one user, one internal). This split is a
    /// soundness firewall — see [`TermArena::declare_internal`].
    internal_lookup: FastMap<String, SymbolId>,
    functions: Vec<FuncDecl>,
    function_lookup: FastMap<String, FuncId>,
    /// Disjoint namespace for total functions introduced by reductions (for
    /// example SMT-LIB-underspecified FP conversions).
    internal_function_lookup: FastMap<String, FuncId>,
    uninterpreted_sorts: Vec<String>,
    uninterpreted_sort_lookup: FastMap<String, SortId>,
    nodes: Vec<TermNode>,
    sorts: Vec<Sort>,
    intern: FastMap<TermNode, TermId>,
    datatypes: Vec<DatatypeInfo>,
    constructors: Vec<ConstructorInfo>,
    /// User-supplied instantiation triggers (SMT-LIB `:pattern`) for quantifier
    /// terms, as **alternative multi-patterns**: the outer `Vec` is a list of
    /// alternatives (any one of which may fire), each inner `Vec` a
    /// multi-pattern whose terms must *all* match for that alternative to fire.
    ///
    /// This is a **hint channel and nothing else**. A trigger annotation does
    /// not change what a quantifier denotes — `(! B :pattern (p))` and `B` are
    /// the same formula — so nothing that computes meaning may read this map:
    /// [`crate::eval`] ignores it, the interner does not key on it, and two
    /// quantifiers that differ only in their triggers are still one term. It
    /// exists so an instantiation loop can be told *which ground terms to
    /// try*, never *why an instance is justified*; the justification is always
    /// `∀x.B ⊨ B[x := t]`, which holds for every ground `t` and is therefore
    /// independent of how `t` was chosen.
    ///
    /// A `BTreeMap` rather than a `HashMap` because consumers iterate it and
    /// output order is a public promise.
    quantifier_patterns: BTreeMap<TermId, Vec<Vec<TermId>>>,
    /// Interned array sorts, addressed by [`ArraySortId`] (ADR-1955 option B).
    ///
    /// Only **nested** components need an entry: `ArraySortKey::Array(id)`
    /// resolves here to the `(index, element)` pair of the inner array. A
    /// `Vec` plus a lookup map rather than a set, because the id is a dense
    /// index and iteration order is a public promise.
    // Cache component validity at insertion so admission over a shared nested
    // sort remains constant time.
    array_sorts: Vec<InternedArraySort>,
    array_sort_lookup: FastMap<(ArraySortKey, ArraySortKey), ArraySortId>,
}

/// Declaration of an uninterpreted function: a name, parameter sorts, and a
/// result sort.
#[derive(Debug, Clone, PartialEq, Eq)]
struct FuncDecl {
    name: String,
    params: Vec<Sort>,
    result: Sort,
}

/// A declared datatype: its name and the constructors that build it (ADR-0022).
#[derive(Debug, Clone, PartialEq, Eq)]
struct DatatypeInfo {
    name: String,
    active: bool,
    constructors: Vec<ConstructorId>,
}

/// A datatype constructor: its name, the datatype it builds, and its named,
/// sorted fields (a field sort may be the datatype itself, for recursion).
#[derive(Debug, Clone, PartialEq, Eq)]
struct ConstructorInfo {
    name: String,
    datatype: DatatypeId,
    fields: Vec<(String, Sort)>,
}

impl TermArena {
    /// Creates an empty arena.
    pub fn new() -> Self {
        Self::default()
    }

    /// Number of interned terms.
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Returns the term handle at a dense arena index, if it exists.
    ///
    /// This is primarily a diagnostic escape hatch for surfaces that report
    /// stable term indices. It does not validate anything beyond arena bounds:
    /// the returned handle is valid only for this arena, like every [`TermId`].
    pub fn term_by_index(&self, index: usize) -> Option<TermId> {
        if index < self.nodes.len() {
            Some(TermId(u32::try_from(index).ok()?))
        } else {
            None
        }
    }

    /// Returns `true` if no terms have been interned.
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// The structural node of `t`.
    ///
    /// # Panics
    ///
    /// Panics if `t` does not belong to this arena.
    pub fn node(&self, t: TermId) -> &TermNode {
        &self.nodes[t.index()]
    }

    /// The sort of `t`.
    ///
    /// # Panics
    ///
    /// Panics if `t` does not belong to this arena.
    pub fn sort_of(&self, t: TermId) -> Sort {
        self.sorts[t.index()]
    }

    /// Looks up a **user-declared** symbol by name.
    ///
    /// Never returns a symbol minted by [`TermArena::declare_internal`]: the
    /// user and internal namespaces are disjoint (soundness firewall). Use
    /// [`TermArena::find_internal_symbol`] to look up an internal helper.
    pub fn find_symbol(&self, name: &str) -> Option<SymbolId> {
        self.symbol_lookup.get(name).copied()
    }

    /// Unbinds a user symbol from name lookup while retaining its ID and
    /// declaration for existing terms. A subsequent declaration of this name
    /// receives a fresh ID. Returns whether this ID was the active binding.
    ///
    /// # Panics
    ///
    /// Panics if the ID does not belong to this arena.
    pub fn unbind_symbol(&mut self, symbol: SymbolId) -> bool {
        let name = &self.symbols[symbol.index()].0;
        if self.symbol_lookup.get(name) != Some(&symbol) {
            return false;
        }
        self.symbol_lookup.remove(name);
        true
    }

    /// Looks up an **internal helper** symbol by name (one previously minted by
    /// [`TermArena::declare_internal`]). Never returns a user-declared symbol.
    pub fn find_internal_symbol(&self, name: &str) -> Option<SymbolId> {
        self.internal_lookup.get(name).copied()
    }

    /// The name and sort of a declared symbol.
    ///
    /// # Panics
    ///
    /// Panics if `s` does not belong to this arena.
    pub fn symbol(&self, s: SymbolId) -> (&str, Sort) {
        let (name, sort) = &self.symbols[s.index()];
        (name, *sort)
    }

    /// Iterates over all declared symbols in declaration order.
    ///
    /// # Panics
    ///
    /// Panics on arena corruption (symbol count exceeding `u32`).
    pub fn symbols(&self) -> impl Iterator<Item = (SymbolId, &str, Sort)> {
        self.symbols.iter().enumerate().map(|(i, (name, sort))| {
            (
                SymbolId(u32::try_from(i).expect("symbol count fits u32")),
                name.as_str(),
                *sort,
            )
        })
    }

    /// Looks up a declared uninterpreted function by name.
    pub fn find_function(&self, name: &str) -> Option<FuncId> {
        self.function_lookup.get(name).copied()
    }

    /// Unbinds a user function from name lookup while retaining its ID and
    /// declaration for existing terms. A subsequent declaration of this name
    /// receives a fresh ID. Returns whether this ID was the active binding.
    ///
    /// # Panics
    ///
    /// Panics if the ID does not belong to this arena.
    pub fn unbind_function(&mut self, func: FuncId) -> bool {
        let name = &self.functions[func.index()].name;
        if self.function_lookup.get(name) != Some(&func) {
            return false;
        }
        self.function_lookup.remove(name);
        true
    }

    /// Looks up a reduction-internal function without consulting user names.
    pub fn find_internal_function(&self, name: &str) -> Option<FuncId> {
        self.internal_function_lookup.get(name).copied()
    }

    /// The name, parameter sorts, and result sort of a declared function.
    ///
    /// # Panics
    ///
    /// Panics if `func` does not belong to this arena.
    pub fn function(&self, func: FuncId) -> (&str, &[Sort], Sort) {
        let decl = &self.functions[func.index()];
        (&decl.name, &decl.params, decl.result)
    }

    /// Iterates over all declared functions in declaration order.
    ///
    /// # Panics
    ///
    /// Panics on arena corruption (function count exceeding `u32`).
    pub fn functions(&self) -> impl Iterator<Item = (FuncId, &str, &[Sort], Sort)> {
        self.functions.iter().enumerate().map(|(i, decl)| {
            (
                FuncId(u32::try_from(i).expect("function count fits u32")),
                decl.name.as_str(),
                decl.params.as_slice(),
                decl.result,
            )
        })
    }

    /// Declares an arity-0 uninterpreted sort by name, or returns the existing
    /// id if it was already declared.
    ///
    /// # Panics
    ///
    /// Panics on arena corruption (sort count exceeding `u32`).
    pub fn declare_uninterpreted_sort(&mut self, name: &str) -> SortId {
        if let Some(&existing) = self.uninterpreted_sort_lookup.get(name) {
            return existing;
        }
        let id = SortId(
            u32::try_from(self.uninterpreted_sorts.len())
                .expect("uninterpreted sort count fits u32"),
        );
        self.uninterpreted_sorts.push(name.to_owned());
        self.uninterpreted_sort_lookup.insert(name.to_owned(), id);
        id
    }

    /// Looks up a declared uninterpreted sort by name.
    ///
    /// # Panics
    ///
    /// Panics only if more than `u32::MAX` uninterpreted sorts have been declared.
    pub fn find_uninterpreted_sort(&self, name: &str) -> Option<SortId> {
        self.uninterpreted_sort_lookup.get(name).copied()
    }

    /// Retires the active name while preserving all terms that refer to its ID.
    ///
    /// # Panics
    ///
    /// Panics if the ID is out of bounds in this arena.
    pub fn unbind_uninterpreted_sort(&mut self, id: SortId) -> bool {
        let name = &self.uninterpreted_sorts[id.index()];
        if self.uninterpreted_sort_lookup.get(name) != Some(&id) {
            return false;
        }
        self.uninterpreted_sort_lookup.remove(name);
        true
    }

    /// The declared name of an uninterpreted sort.
    ///
    /// # Panics
    ///
    /// Panics if `id` does not belong to this arena.
    pub fn uninterpreted_sort_name(&self, id: SortId) -> &str {
        &self.uninterpreted_sorts[id.index()]
    }

    /// Iterates declared uninterpreted sorts in declaration order.
    ///
    /// # Panics
    ///
    /// Panics only if more than `u32::MAX` uninterpreted sorts have been declared.
    pub fn uninterpreted_sort_ids(&self) -> impl ExactSizeIterator<Item = SortId> + '_ {
        (0..self.uninterpreted_sorts.len())
            .map(|i| SortId(u32::try_from(i).expect("uninterpreted sort index fits u32")))
    }

    fn intern_node(&mut self, node: TermNode, sort: Sort) -> TermId {
        if let Some(&id) = self.intern.get(&node) {
            return id;
        }
        let id = TermId(u32::try_from(self.nodes.len()).expect("term count fits u32"));
        self.nodes.push(node.clone());
        self.sorts.push(sort);
        self.intern.insert(node, id);
        id
    }

    // ----- declarations -------------------------------------------------

    /// Declares a symbol, or returns the existing one if `name` was already
    /// declared with the same sort.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SymbolSortConflict`] if `name` exists with a
    /// different sort, or [`IrError::InvalidWidth`] for a bad BV sort.
    ///
    /// # Panics
    ///
    /// Panics on arena corruption (symbol count exceeding `u32`).
    pub fn declare(&mut self, name: &str, sort: Sort) -> Result<SymbolId, IrError> {
        check_sort(self, sort)?;
        if let Some(&existing) = self.symbol_lookup.get(name) {
            let (_, existing_sort) = self.symbols[existing.index()];
            if existing_sort == sort {
                return Ok(existing);
            }
            return Err(IrError::SymbolSortConflict {
                name: name.to_owned(),
                existing: existing_sort,
                requested: sort,
            });
        }
        let id = SymbolId(u32::try_from(self.symbols.len()).expect("symbol count fits u32"));
        self.symbols.push((name.to_owned(), sort));
        self.symbol_lookup.insert(name.to_owned(), id);
        Ok(id)
    }

    /// Declares an **internal helper** symbol — a fresh placeholder minted by a
    /// reduction (e.g. an `fp.min`/`fp.max` opposite-sign-zero sign bit, an
    /// FP→int unspecified-conversion value, a word-equation channel), *not* by
    /// user input — in a namespace disjoint from [`TermArena::declare`].
    ///
    /// # Soundness firewall (the no-aliasing invariant)
    ///
    /// Internal reductions key these helpers by a *predictable* name (often a
    /// function of operand ids, so identical applications deliberately **share**
    /// one helper — e.g. `(= (fp.min x y) (fp.min x y))` must hold). Interning by
    /// name is therefore intended *within* the internal namespace, but must never
    /// cross into user territory: a crafted `declare-fun` whose name collides with
    /// a helper (`.`, `!`, letters are all legal SMT-LIB symbol chars) would
    /// otherwise alias the helper and pin an SMT-LIB-*unspecified* result, forging
    /// a wrong verdict (the `af6c8bf` ±0 wrong-`unsat` class).
    ///
    /// This method resolves and mints **only** against `internal_lookup`, and
    /// [`TermArena::declare`] resolves and mints **only** against `symbol_lookup`.
    /// Hence, for every name `n`:
    ///
    /// - `declare_internal` never returns a user symbol, and
    /// - `declare` never returns an internal symbol,
    ///
    /// so a user-declared symbol can never alias an internal helper and vice
    /// versa — even when both carry the same name string (they become two
    /// distinct [`SymbolId`]s). Sharing across identical internal applications is
    /// preserved because `declare_internal` still reuses by name within its own
    /// namespace.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SymbolSortConflict`] if `name` exists **as an internal
    /// symbol** with a different sort, or [`IrError::InvalidWidth`] for a bad BV
    /// sort. A user symbol of the same name never conflicts (disjoint namespaces).
    ///
    /// # Panics
    ///
    /// Panics on arena corruption (symbol count exceeding `u32`).
    pub fn declare_internal(&mut self, name: &str, sort: Sort) -> Result<SymbolId, IrError> {
        check_sort(self, sort)?;
        if let Some(&existing) = self.internal_lookup.get(name) {
            let (_, existing_sort) = self.symbols[existing.index()];
            if existing_sort == sort {
                return Ok(existing);
            }
            return Err(IrError::SymbolSortConflict {
                name: name.to_owned(),
                existing: existing_sort,
                requested: sort,
            });
        }
        let id = SymbolId(u32::try_from(self.symbols.len()).expect("symbol count fits u32"));
        self.symbols.push((name.to_owned(), sort));
        self.internal_lookup.insert(name.to_owned(), id);
        Ok(id)
    }

    /// Declares an internal bit-vector helper symbol and returns its variable
    /// term. See [`TermArena::declare_internal`] for the no-aliasing invariant.
    ///
    /// # Errors
    ///
    /// See [`TermArena::declare_internal`].
    pub fn bv_var_internal(&mut self, name: &str, width: u32) -> Result<TermId, IrError> {
        let s = self.declare_internal(name, Sort::BitVec(width))?;
        Ok(self.var(s))
    }

    /// The variable term referring to a declared symbol.
    ///
    /// # Panics
    ///
    /// Panics if `s` does not belong to this arena.
    pub fn var(&mut self, s: SymbolId) -> TermId {
        let sort = self.symbols[s.index()].1;
        self.intern_node(TermNode::Symbol(s), sort)
    }

    /// Declares a bit-vector symbol and returns its variable term.
    ///
    /// # Errors
    ///
    /// See [`TermArena::declare`].
    pub fn bv_var(&mut self, name: &str, width: u32) -> Result<TermId, IrError> {
        let s = self.declare(name, Sort::BitVec(width))?;
        Ok(self.var(s))
    }

    /// Declares a Boolean symbol and returns its variable term.
    ///
    /// # Errors
    ///
    /// See [`TermArena::declare`].
    pub fn bool_var(&mut self, name: &str) -> Result<TermId, IrError> {
        let s = self.declare(name, Sort::Bool)?;
        Ok(self.var(s))
    }

    // ----- constants ----------------------------------------------------

    /// A Boolean constant.
    pub fn bool_const(&mut self, b: bool) -> TermId {
        self.intern_node(TermNode::BoolConst(b), Sort::Bool)
    }

    /// A bit-vector constant.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::InvalidWidth`] for widths outside
    /// `1..=MAX_BV_WIDTH`, or [`IrError::ValueOutOfRange`] if `value` does
    /// not fit in `width` bits.
    pub fn bv_const(&mut self, width: u32, value: u128) -> Result<TermId, IrError> {
        check_width(width)?;
        // Widths > 128 use the wide representation (the `u128` `value` supplies the
        // low 128 bits; callers needing larger literals use `wide_bv_const`).
        if width > 128 {
            return Ok(self.wide_bv_const(crate::wide::WideUint::from_u128(value, width)));
        }
        if value & !mask(width) != 0 {
            return Err(IrError::ValueOutOfRange { width, value });
        }
        Ok(self.intern_node(TermNode::BvConst { width, value }, Sort::BitVec(width)))
    }

    /// A bit-vector constant of width `> 128`, carried as limbs (wide-BV). The
    /// `≤ 128` case must use [`TermArena::bv_const`]; this is the wider path used
    /// by the bit-vector lowering for large intermediates.
    pub fn wide_bv_const(&mut self, value: crate::wide::WideUint) -> TermId {
        let width = value.width();
        self.intern_node(TermNode::WideBvConst(value), Sort::BitVec(width))
    }

    // ----- sort-check helpers -------------------------------------------

    fn expect_bool(&self, t: TermId) -> Result<(), IrError> {
        match self.sort_of(t) {
            Sort::Bool => Ok(()),
            found @ (Sort::BitVec(_)
            | Sort::Array { .. }
            | Sort::Int
            | Sort::Real
            | Sort::RoundingMode
            | Sort::Datatype(_)
            | Sort::Uninterpreted(_)
            | Sort::Float { .. }
            | Sort::Seq(_)) => Err(IrError::SortMismatch {
                expected: "Bool",
                found,
            }),
        }
    }

    fn expect_bv(&self, t: TermId) -> Result<u32, IrError> {
        match self.sort_of(t) {
            Sort::BitVec(w) => Ok(w),
            // A floating-point value shares the bit-vector representation
            // (ADR-0026), so bit-vector operations accept it as its `exp + sig`
            // bits (this is how the FP formula builders operate on FP terms).
            Sort::Float { exp, sig } => check_float_width(exp, sig),
            found @ (Sort::Bool
            | Sort::Array { .. }
            | Sort::Int
            | Sort::Real
            | Sort::RoundingMode
            | Sort::Datatype(_)
            | Sort::Uninterpreted(_)
            | Sort::Seq(_)) => Err(IrError::SortMismatch {
                expected: "BitVec",
                found,
            }),
        }
    }

    fn expect_same_bv(&self, a: TermId, b: TermId) -> Result<u32, IrError> {
        let wa = self.expect_bv(a)?;
        let wb = self.expect_bv(b)?;
        if wa == wb {
            Ok(wa)
        } else {
            Err(IrError::SortsDiffer(Sort::BitVec(wa), Sort::BitVec(wb)))
        }
    }

    fn app(&mut self, op: Op, args: &[TermId], sort: Sort) -> TermId {
        self.intern_node(
            TermNode::App {
                op,
                args: args.into(),
            },
            sort,
        )
    }

    /// Rebuild an `App` term with `new_args`, preserving its operator and sort.
    ///
    /// Intended for structural rewrites that replace children with subterms of the
    /// **same sort** (e.g. denotation-preserving lowering); the result sort is taken
    /// from `term` unchanged, so the caller must keep arg sorts compatible. A
    /// non-`App` term (symbol/const/…) is returned unchanged. If `new_args` equals the
    /// original children the interner returns `term` itself.
    #[must_use]
    pub fn rebuild_with_args(&mut self, term: TermId, new_args: &[TermId]) -> TermId {
        match self.node(term) {
            TermNode::App { op, .. } => {
                let op = *op;
                let sort = self.sort_of(term);
                self.app(op, new_args, sort)
            }
            _ => term,
        }
    }

    // ----- interned array sorts (ADR-1955 option B, ADR-1965) -----------

    /// Interns the array sort `(Array index element)` and returns its id.
    ///
    /// Interning is by value, so the same components always give the same id
    /// and [`ArraySortKey`] keeps `Eq + Hash` over structural identity — which
    /// the hash-consing key [`TermNode`] requires. Malformed components remain
    /// representable here for structural inspection. Typed builders reject
    /// an ID whose components fail sort validation.
    ///
    /// # Panics
    ///
    /// Panics on arena corruption (array-sort count exceeding `u32`).
    pub fn intern_array_sort(&mut self, index: ArraySortKey, element: ArraySortKey) -> ArraySortId {
        if let Some(id) = self.array_sort_lookup.get(&(index, element)) {
            return *id;
        }
        let id =
            ArraySortId(u32::try_from(self.array_sorts.len()).expect("array sort count fits u32"));
        let valid = check_array_key(self, index).is_ok() && check_array_key(self, element).is_ok();
        self.array_sorts.push(InternedArraySort {
            index,
            element,
            valid,
        });
        self.array_sort_lookup.insert((index, element), id);
        id
    }

    /// Converts a sort into an array component key, interning a **nested**
    /// array component rather than refusing it.
    ///
    /// This is the arena-aware counterpart of [`ArraySortKey::from_sort`], and
    /// the only way a nested component is ever built. Returns `None` for a
    /// sequence sort, which is still flat-only.
    pub fn array_sort_key(&mut self, sort: Sort) -> Option<ArraySortKey> {
        if let Sort::Array { index, element } = sort {
            // The checked conversion refuses malformed component keys.
            check_array_key(self, index).ok()?;
            check_array_key(self, element).ok()?;
            return Some(ArraySortKey::Array(self.intern_array_sort(index, element)));
        }
        let key = ArraySortKey::from_sort(sort)?;
        check_array_key(self, key).ok()?;
        Some(key)
    }

    /// The `(index, element)` components of an interned array sort.
    ///
    /// # Panics
    ///
    /// Panics if `id` does not belong to this arena.
    pub fn array_sort_components(&self, id: ArraySortId) -> (ArraySortKey, ArraySortKey) {
        let entry = &self.array_sorts[id.index()];
        (entry.index, entry.element)
    }

    /// Expands an array component key into its ordinary sort, following a
    /// nested component through the interning table.
    ///
    /// The arena-free [`ArraySortKey::to_sort`] returns `None` for a nested
    /// component; this is the version for a caller that can handle one.
    ///
    /// # Panics
    ///
    /// Panics if a nested id does not belong to this arena.
    pub fn array_key_sort(&self, key: ArraySortKey) -> Sort {
        match key {
            ArraySortKey::Array(id) => {
                let (index, element) = self.array_sort_components(id);
                Sort::Array { index, element }
            }
            other => other
                .to_sort()
                .expect("a non-array component key always expands"),
        }
    }

    /// The `(index, element)` sorts of an array sort, following nesting.
    ///
    /// [`Sort::array_sorts`] returns `None` for an array with a nested
    /// component so that arena-free routes refuse by construction; this is the
    /// version a nesting-aware route uses.
    pub fn array_component_sorts(&self, sort: Sort) -> Option<(Sort, Sort)> {
        match sort {
            Sort::Array { index, element } => {
                Some((self.array_key_sort(index), self.array_key_sort(element)))
            }
            _ => None,
        }
    }

    /// The number of interned array sorts (their ids are `0..num_array_sorts`).
    pub fn num_array_sorts(&self) -> usize {
        self.array_sorts.len()
    }

    /// Whether this sort mentions a nested array component at any depth.
    ///
    /// The recursion is the named hazard of ADR-1955: a feature scan that stops
    /// at the top level under-reports nesting and mis-routes the query.
    pub fn sort_has_nested_array(&self, sort: Sort) -> bool {
        match sort {
            Sort::Array { index, element } => {
                self.key_has_nested_array(index) || self.key_has_nested_array(element)
            }
            Sort::Seq(element) => self.key_has_nested_array(element),
            _ => false,
        }
    }

    /// Whether this array component is, or contains, a nested array.
    ///
    /// # Panics
    ///
    /// Panics if a nested id does not belong to this arena.
    pub fn key_has_nested_array(&self, key: ArraySortKey) -> bool {
        key.is_nested_array()
    }

    // ----- datatypes (ADR-0022) -----------------------------------------

    /// Declares a datatype with no constructors yet, returning its id. Add
    /// constructors with [`Self::add_constructor`]; a constructor field may use
    /// `Sort::Datatype(id)` of this same id, so recursive datatypes are built by
    /// declaring first, then adding constructors.
    ///
    /// # Panics
    ///
    /// Panics on arena corruption (datatype count exceeding `u32`).
    pub fn declare_datatype(&mut self, name: &str) -> DatatypeId {
        let id = DatatypeId(u32::try_from(self.datatypes.len()).expect("datatype count fits u32"));
        self.datatypes.push(DatatypeInfo {
            name: name.to_owned(),
            active: true,
            constructors: Vec::new(),
        });
        id
    }

    /// Adds a constructor (name + named, sorted fields) to a declared datatype,
    /// returning its id.
    ///
    /// # Panics
    ///
    /// Panics if `datatype` does not belong to this arena.
    pub fn add_constructor(
        &mut self,
        datatype: DatatypeId,
        name: &str,
        fields: &[(String, Sort)],
    ) -> ConstructorId {
        let id = ConstructorId(
            u32::try_from(self.constructors.len()).expect("constructor count fits u32"),
        );
        self.constructors.push(ConstructorInfo {
            name: name.to_owned(),
            datatype,
            fields: fields.to_vec(),
        });
        self.datatypes[datatype.index()].constructors.push(id);
        id
    }

    /// The number of declared datatypes (their ids are `0..num_datatypes`).
    pub fn num_datatypes(&self) -> usize {
        self.datatypes.len()
    }

    /// Iterates the ids of all declared datatypes, in declaration order.
    ///
    /// # Panics
    ///
    /// Panics only if more than `u32::MAX` datatypes have been declared.
    pub fn datatype_ids(&self) -> impl Iterator<Item = DatatypeId> + '_ {
        (0..self.datatypes.len())
            .map(|i| DatatypeId(u32::try_from(i).expect("datatype index fits u32")))
    }

    /// Retire the datatype and its constructor names from lookup.
    /// Existing terms and historical declaration IDs remain valid.
    ///
    /// # Panics
    ///
    /// Panics if the ID is out of bounds in this arena.
    pub fn unbind_datatype(&mut self, id: DatatypeId) {
        self.datatypes[id.index()].active = false;
    }

    /// Datatypes still available for name resolution.
    pub fn active_datatype_ids(&self) -> impl Iterator<Item = DatatypeId> + '_ {
        self.datatype_ids()
            .filter(|id| self.datatypes[id.index()].active)
    }

    /// Looks up a declared datatype by name (e.g. for resolving a sort name in a
    /// front-end), or `None` if no datatype has that name.
    ///
    /// # Panics
    ///
    /// Panics only if more than `u32::MAX` datatypes have been declared.
    pub fn find_datatype(&self, name: &str) -> Option<DatatypeId> {
        self.datatypes
            .iter()
            .position(|d| d.active && d.name == name)
            .map(|i| DatatypeId(u32::try_from(i).expect("datatype index fits u32")))
    }

    /// Looks up a constructor by name across all datatypes (constructor names are
    /// globally unique in SMT-LIB), or `None`.
    ///
    /// # Panics
    ///
    /// Panics only if more than `u32::MAX` constructors have been declared.
    pub fn find_constructor(&self, name: &str) -> Option<ConstructorId> {
        self.constructors
            .iter()
            .position(|c| self.datatypes[c.datatype.index()].active && c.name == name)
            .map(|i| ConstructorId(u32::try_from(i).expect("constructor index fits u32")))
    }

    /// The datatype's name.
    ///
    /// # Panics
    ///
    /// Panics if `id` does not belong to this arena.
    pub fn datatype_name(&self, id: DatatypeId) -> &str {
        &self.datatypes[id.index()].name
    }

    /// The constructor ids of a datatype, in declaration order.
    ///
    /// # Panics
    ///
    /// Panics if `id` does not belong to this arena.
    pub fn datatype_constructors(&self, id: DatatypeId) -> &[ConstructorId] {
        &self.datatypes[id.index()].constructors
    }

    /// The datatype a constructor builds.
    ///
    /// # Panics
    ///
    /// Panics if `ctor` does not belong to this arena.
    pub fn constructor_datatype(&self, ctor: ConstructorId) -> DatatypeId {
        self.constructors[ctor.index()].datatype
    }

    /// A constructor's name.
    pub fn constructor_name(&self, ctor: ConstructorId) -> &str {
        &self.constructors[ctor.index()].name
    }

    /// A constructor's `(field name, sort)` list.
    pub fn constructor_fields(&self, ctor: ConstructorId) -> &[(String, Sort)] {
        &self.constructors[ctor.index()].fields
    }

    /// Builds `constructor(args...)`, a value of the constructor's datatype.
    ///
    /// # Errors
    ///
    /// [`IrError::ArityMismatch`] if the wrong number of fields is supplied, or
    /// [`IrError::SortMismatch`] if a field argument has the wrong sort.
    pub fn construct(&mut self, ctor: ConstructorId, args: &[TermId]) -> Result<TermId, IrError> {
        let info = &self.constructors[ctor.index()];
        if args.len() != info.fields.len() {
            return Err(IrError::ArityMismatch {
                expected: info.fields.len(),
                found: args.len(),
            });
        }
        let datatype = info.datatype;
        let field_sorts: Vec<Sort> = info.fields.iter().map(|(_, sort)| *sort).collect();
        for (&arg, expected) in args.iter().zip(&field_sorts) {
            let found = self.sort_of(arg);
            if found != *expected {
                return Err(IrError::SortsDiffer(*expected, found));
            }
        }
        Ok(self.app(
            Op::DtConstruct {
                constructor: ctor,
                datatype,
            },
            args,
            Sort::Datatype(datatype),
        ))
    }

    /// Builds the selector for field `index` of `constructor` applied to `value`.
    ///
    /// # Errors
    ///
    /// [`IrError::SortMismatch`] if `value` is not of the constructor's datatype,
    /// or [`IrError::ArityMismatch`] if `index` is out of range.
    pub fn dt_select(
        &mut self,
        ctor: ConstructorId,
        index: u32,
        value: TermId,
    ) -> Result<TermId, IrError> {
        let info = &self.constructors[ctor.index()];
        let datatype = info.datatype;
        let field_count = info.fields.len();
        let result_sort = info
            .fields
            .get(index as usize)
            .map(|(_, sort)| *sort)
            .ok_or(IrError::ArityMismatch {
                expected: field_count,
                found: index as usize + 1,
            })?;
        let found = self.sort_of(value);
        if found != Sort::Datatype(datatype) {
            return Err(IrError::SortMismatch {
                expected: "datatype value",
                found,
            });
        }
        Ok(self.app(
            Op::DtSelect {
                constructor: ctor,
                index,
            },
            &[value],
            result_sort,
        ))
    }

    /// Builds the tester `is-constructor(value)` (result `Bool`).
    ///
    /// # Errors
    ///
    /// [`IrError::SortMismatch`] if `value` is not of the constructor's datatype.
    pub fn dt_test(&mut self, ctor: ConstructorId, value: TermId) -> Result<TermId, IrError> {
        let datatype = self.constructors[ctor.index()].datatype;
        let found = self.sort_of(value);
        if found != Sort::Datatype(datatype) {
            return Err(IrError::SortMismatch {
                expected: "datatype value",
                found,
            });
        }
        Ok(self.app(Op::DtTest(ctor), &[value], Sort::Bool))
    }

    // ----- Boolean operators --------------------------------------------

    /// Boolean negation.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless `a` is `Bool`.
    pub fn not(&mut self, a: TermId) -> Result<TermId, IrError> {
        self.expect_bool(a)?;
        Ok(self.app(Op::BoolNot, &[a], Sort::Bool))
    }

    /// Boolean conjunction.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless both operands are `Bool`.
    pub fn and(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.expect_bool(a)?;
        self.expect_bool(b)?;
        Ok(self.app(Op::BoolAnd, &[a, b], Sort::Bool))
    }

    /// Boolean disjunction.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless both operands are `Bool`.
    pub fn or(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.expect_bool(a)?;
        self.expect_bool(b)?;
        Ok(self.app(Op::BoolOr, &[a, b], Sort::Bool))
    }

    /// Boolean exclusive or.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless both operands are `Bool`.
    pub fn xor(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.expect_bool(a)?;
        self.expect_bool(b)?;
        Ok(self.app(Op::BoolXor, &[a, b], Sort::Bool))
    }

    // ----- bit-vector operators -----------------------------------------

    /// Bitwise negation.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless `a` is a bit-vector.
    pub fn bv_not(&mut self, a: TermId) -> Result<TermId, IrError> {
        let w = self.expect_bv(a)?;
        Ok(self.app(Op::BvNot, &[a], Sort::BitVec(w)))
    }

    /// Bitwise and.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] / [`IrError::SortsDiffer`] unless
    /// both operands are bit-vectors of the same width.
    pub fn bv_and(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        let w = self.expect_same_bv(a, b)?;
        Ok(self.app(Op::BvAnd, &[a, b], Sort::BitVec(w)))
    }

    /// Bitwise or.
    ///
    /// # Errors
    ///
    /// Same conditions as [`TermArena::bv_and`].
    pub fn bv_or(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        let w = self.expect_same_bv(a, b)?;
        Ok(self.app(Op::BvOr, &[a, b], Sort::BitVec(w)))
    }

    /// Bitwise xor.
    ///
    /// # Errors
    ///
    /// Same conditions as [`TermArena::bv_and`].
    pub fn bv_xor(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        let w = self.expect_same_bv(a, b)?;
        Ok(self.app(Op::BvXor, &[a, b], Sort::BitVec(w)))
    }

    /// Wrapping addition modulo `2^width`.
    ///
    /// # Errors
    ///
    /// Same conditions as [`TermArena::bv_and`].
    pub fn bv_add(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        let w = self.expect_same_bv(a, b)?;
        Ok(self.app(Op::BvAdd, &[a, b], Sort::BitVec(w)))
    }

    /// Unsigned less-than; the result is `Bool`.
    ///
    /// # Errors
    ///
    /// Same conditions as [`TermArena::bv_and`].
    pub fn bv_ult(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.expect_same_bv(a, b)?;
        Ok(self.app(Op::BvUlt, &[a, b], Sort::Bool))
    }

    /// Equality over any shared sort; the result is `Bool`.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortsDiffer`] if the operand sorts differ.
    pub fn eq(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        let sa = self.sort_of(a);
        let sb = self.sort_of(b);
        if sa != sb {
            return Err(IrError::SortsDiffer(sa, sb));
        }
        Ok(self.app(Op::Eq, &[a, b], Sort::Bool))
    }

    /// If-then-else with a `Bool` condition and same-sort branches.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless `c` is `Bool`, or
    /// [`IrError::SortsDiffer`] if the branch sorts differ.
    pub fn ite(&mut self, c: TermId, t: TermId, e: TermId) -> Result<TermId, IrError> {
        self.expect_bool(c)?;
        let st = self.sort_of(t);
        let se = self.sort_of(e);
        if st != se {
            return Err(IrError::SortsDiffer(st, se));
        }
        Ok(self.app(Op::Ite, &[c, t, e], st))
    }

    /// Bit slice `[hi:lo]` (inclusive); result width is `hi - lo + 1`.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless `a` is a bit-vector, or
    /// [`IrError::ExtractOutOfRange`] unless `lo <= hi < width`.
    pub fn extract(&mut self, hi: u32, lo: u32, a: TermId) -> Result<TermId, IrError> {
        let w = self.expect_bv(a)?;
        if hi < lo || hi >= w {
            return Err(IrError::ExtractOutOfRange { hi, lo, width: w });
        }
        let out = hi - lo + 1;
        Ok(self.app(Op::Extract { hi, lo }, &[a], Sort::BitVec(out)))
    }

    /// Concatenation; `a` becomes the high bits.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless both operands are
    /// bit-vectors, or [`IrError::ConcatTooWide`] if the result exceeds
    /// [`MAX_BV_WIDTH`] (ADR-0003).
    pub fn concat(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        let wa = self.expect_bv(a)?;
        let wb = self.expect_bv(b)?;
        let out = checked_output_width(wa, wb)?;
        Ok(self.app(Op::Concat, &[a, b], Sort::BitVec(out)))
    }

    /// `(_ repeat count) a`: concatenate `a` with itself `count` times (the high
    /// copy first; `count` ≥ 1). A derived form over [`Self::concat`], so it needs
    /// no new operator and lowers/evaluates through the existing `concat`.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] if `a` is not a bit-vector,
    /// [`IrError::InvalidWidth`] if `count` is 0, or [`IrError::ConcatTooWide`] if
    /// the `count·width` result exceeds [`MAX_BV_WIDTH`].
    pub fn bv_repeat(&mut self, count: u32, a: TermId) -> Result<TermId, IrError> {
        let _ = self.expect_bv(a)?;
        if count == 0 {
            return Err(IrError::InvalidWidth(0));
        }
        let mut acc = a;
        for _ in 1..count {
            acc = self.concat(acc, a)?;
        }
        Ok(acc)
    }
}

impl TermArena {
    fn bv_bin(&mut self, op: Op, a: TermId, b: TermId) -> Result<TermId, IrError> {
        let w = self.expect_same_bv(a, b)?;
        Ok(self.app(op, &[a, b], Sort::BitVec(w)))
    }

    fn bv_cmp(&mut self, op: Op, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.expect_same_bv(a, b)?;
        Ok(self.app(op, &[a, b], Sort::Bool))
    }

    /// Boolean implication.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless both operands are `Bool`.
    pub fn implies(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.expect_bool(a)?;
        self.expect_bool(b)?;
        Ok(self.app(Op::BoolImplies, &[a, b], Sort::Bool))
    }

    /// Bitwise nand.
    ///
    /// # Errors
    ///
    /// Same conditions as [`TermArena::bv_and`].
    pub fn bv_nand(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.bv_bin(Op::BvNand, a, b)
    }

    /// Bitwise nor.
    ///
    /// # Errors
    ///
    /// Same conditions as [`TermArena::bv_and`].
    pub fn bv_nor(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.bv_bin(Op::BvNor, a, b)
    }

    /// Bitwise xnor.
    ///
    /// # Errors
    ///
    /// Same conditions as [`TermArena::bv_and`].
    pub fn bv_xnor(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.bv_bin(Op::BvXnor, a, b)
    }

    /// Two's-complement negation, wrapping.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless `a` is a bit-vector.
    pub fn bv_neg(&mut self, a: TermId) -> Result<TermId, IrError> {
        let w = self.expect_bv(a)?;
        Ok(self.app(Op::BvNeg, &[a], Sort::BitVec(w)))
    }

    /// Subtraction modulo `2^width`.
    ///
    /// # Errors
    ///
    /// Same conditions as [`TermArena::bv_and`].
    pub fn bv_sub(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.bv_bin(Op::BvSub, a, b)
    }

    /// Multiplication modulo `2^width`.
    ///
    /// # Errors
    ///
    /// Same conditions as [`TermArena::bv_and`].
    pub fn bv_mul(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.bv_bin(Op::BvMul, a, b)
    }

    /// Unsigned division (total: division by zero yields all-ones).
    ///
    /// # Errors
    ///
    /// Same conditions as [`TermArena::bv_and`].
    pub fn bv_udiv(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.bv_bin(Op::BvUdiv, a, b)
    }

    /// Unsigned remainder (total: remainder by zero yields the dividend).
    ///
    /// # Errors
    ///
    /// Same conditions as [`TermArena::bv_and`].
    pub fn bv_urem(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.bv_bin(Op::BvUrem, a, b)
    }

    /// Signed division (truncating; total per the SMT-LIB expansion).
    ///
    /// # Errors
    ///
    /// Same conditions as [`TermArena::bv_and`].
    pub fn bv_sdiv(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.bv_bin(Op::BvSdiv, a, b)
    }

    /// Signed remainder, sign follows the dividend (total).
    ///
    /// # Errors
    ///
    /// Same conditions as [`TermArena::bv_and`].
    pub fn bv_srem(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.bv_bin(Op::BvSrem, a, b)
    }

    /// Signed modulo, sign follows the divisor (total).
    ///
    /// # Errors
    ///
    /// Same conditions as [`TermArena::bv_and`].
    pub fn bv_smod(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.bv_bin(Op::BvSmod, a, b)
    }

    /// Logical shift left by the numeric value of `b`.
    ///
    /// # Errors
    ///
    /// Same conditions as [`TermArena::bv_and`].
    pub fn bv_shl(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.bv_bin(Op::BvShl, a, b)
    }

    /// Logical shift right by the numeric value of `b`.
    ///
    /// # Errors
    ///
    /// Same conditions as [`TermArena::bv_and`].
    pub fn bv_lshr(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.bv_bin(Op::BvLshr, a, b)
    }

    /// Arithmetic shift right by the numeric value of `b`.
    ///
    /// # Errors
    ///
    /// Same conditions as [`TermArena::bv_and`].
    pub fn bv_ashr(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.bv_bin(Op::BvAshr, a, b)
    }

    /// Unsigned less-or-equal.
    ///
    /// # Errors
    ///
    /// Same conditions as [`TermArena::bv_and`].
    pub fn bv_ule(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.bv_cmp(Op::BvUle, a, b)
    }

    /// Unsigned greater-than.
    ///
    /// # Errors
    ///
    /// Same conditions as [`TermArena::bv_and`].
    pub fn bv_ugt(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.bv_cmp(Op::BvUgt, a, b)
    }

    /// Unsigned greater-or-equal.
    ///
    /// # Errors
    ///
    /// Same conditions as [`TermArena::bv_and`].
    pub fn bv_uge(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.bv_cmp(Op::BvUge, a, b)
    }

    /// Signed less-than.
    ///
    /// # Errors
    ///
    /// Same conditions as [`TermArena::bv_and`].
    pub fn bv_slt(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.bv_cmp(Op::BvSlt, a, b)
    }

    /// Signed less-or-equal.
    ///
    /// # Errors
    ///
    /// Same conditions as [`TermArena::bv_and`].
    pub fn bv_sle(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.bv_cmp(Op::BvSle, a, b)
    }

    /// Signed greater-than.
    ///
    /// # Errors
    ///
    /// Same conditions as [`TermArena::bv_and`].
    pub fn bv_sgt(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.bv_cmp(Op::BvSgt, a, b)
    }

    /// Signed greater-or-equal.
    ///
    /// # Errors
    ///
    /// Same conditions as [`TermArena::bv_and`].
    pub fn bv_sge(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.bv_cmp(Op::BvSge, a, b)
    }

    /// Equality as a bit: `BV(1)` one if equal, zero otherwise.
    ///
    /// # Errors
    ///
    /// Same conditions as [`TermArena::bv_and`].
    pub fn bv_comp(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.expect_same_bv(a, b)?;
        Ok(self.app(Op::BvComp, &[a, b], Sort::BitVec(1)))
    }

    /// `bvuaddo` — unsigned addition overflow: the `(w+1)`-bit sum carries out.
    ///
    /// # Errors
    ///
    /// Returns [`IrError`] from the builders (e.g. operands of differing width).
    pub fn bv_uaddo(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        let w = self.expect_same_bv(a, b)?;
        let ae = self.zero_ext(1, a)?;
        let be = self.zero_ext(1, b)?;
        let s = self.bv_add(ae, be)?;
        let carry = self.extract(w, w, s)?;
        let one1 = self.bv_const(1, 1)?;
        self.eq(carry, one1)
    }

    /// `bvsaddo` — signed addition overflow: operands share a sign but the sum's
    /// sign differs.
    ///
    /// # Errors
    ///
    /// Returns [`IrError`] from the builders.
    pub fn bv_saddo(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        let w = self.expect_same_bv(a, b)?;
        let sa = self.extract(w - 1, w - 1, a)?;
        let sb = self.extract(w - 1, w - 1, b)?;
        let s = self.bv_add(a, b)?;
        let ss = self.extract(w - 1, w - 1, s)?;
        let same = self.eq(sa, sb)?;
        let ss_eq_sa = self.eq(ss, sa)?;
        let differs = self.not(ss_eq_sa)?;
        self.and(same, differs)
    }

    /// `bvusubo` — unsigned subtraction overflow (borrow): `a < b` unsigned.
    ///
    /// # Errors
    ///
    /// Returns [`IrError`] from the builders.
    pub fn bv_usubo(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.expect_same_bv(a, b)?;
        self.bv_ult(a, b)
    }

    /// `bvssubo` — signed subtraction overflow: operands differ in sign and the
    /// difference's sign differs from `a`.
    ///
    /// # Errors
    ///
    /// Returns [`IrError`] from the builders.
    pub fn bv_ssubo(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        let w = self.expect_same_bv(a, b)?;
        let sa = self.extract(w - 1, w - 1, a)?;
        let sb = self.extract(w - 1, w - 1, b)?;
        let s = self.bv_sub(a, b)?;
        let ss = self.extract(w - 1, w - 1, s)?;
        let sa_eq_sb = self.eq(sa, sb)?;
        let signs_differ = self.not(sa_eq_sb)?;
        let ss_eq_sa = self.eq(ss, sa)?;
        let res_differs = self.not(ss_eq_sa)?;
        self.and(signs_differ, res_differs)
    }

    /// `bvnego` — negation overflow: `a` is the signed minimum (`−2^(w−1)`).
    ///
    /// The signed-minimum constant is built with [`crate::wide::WideUint`] above
    /// 128 bits, exactly as [`TermArena::bv_umulo`] builds its all-ones constant.
    /// `1u128 << (w - 1)` is **not** a usable spelling here: legal widths run to
    /// [`MAX_BV_WIDTH`] (65536), and Rust masks a shift amount mod 128, so `w =
    /// 129` produced `1` in release — a silently wrong term, not a panic — while
    /// debug panicked. Fixed 2026-08-21.
    ///
    /// # Errors
    ///
    /// Returns [`IrError`] from the builders.
    pub fn bv_nego(&mut self, a: TermId) -> Result<TermId, IrError> {
        let w = self.expect_bv(a)?;
        let min = if w > 128 {
            self.wide_bv_const(crate::wide::WideUint::from_u128(1, w).shl(w - 1))
        } else {
            self.bv_const(w, 1u128 << (w - 1))?
        };
        self.eq(a, min)
    }

    /// `bvumulo` — unsigned multiplication overflow.
    ///
    /// Encoded at the original word width as `a > (max / b)`, using SMT-LIB's
    /// total `bvudiv` convention (`max / 0 = max`) to make the zero-multiplier
    /// case false without a separate guard. This is equivalent to testing
    /// whether the high `w` bits of the `2w`-bit product are nonzero, while
    /// avoiding a doubled-width multiplier for wide machine words.
    ///
    /// # Errors
    ///
    /// Returns [`IrError`] from the builders.
    pub fn bv_umulo(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        let w = self.expect_same_bv(a, b)?;
        let max = if w > 128 {
            self.wide_bv_const(crate::wide::WideUint::ones(w))
        } else {
            self.bv_const(w, mask(w))?
        };
        let threshold = self.bv_udiv(max, b)?;
        self.bv_ugt(a, threshold)
    }

    /// `bvsmulo` — signed multiplication overflow: the `2w`-bit signed product
    /// does not fit in `w` bits (its low `w` bits, sign-extended, differ from it).
    ///
    /// # Errors
    ///
    /// Returns [`IrError`] from the builders (incl. [`IrError::ConcatTooWide`] if
    /// `2w` exceeds [`MAX_BV_WIDTH`]).
    pub fn bv_smulo(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        let w = self.expect_same_bv(a, b)?;
        let ae = self.sign_ext(w, a)?;
        let be = self.sign_ext(w, b)?;
        let p = self.bv_mul(ae, be)?;
        let lo = self.extract(w - 1, 0, p)?;
        let lo_ext = self.sign_ext(w, lo)?;
        let fits = self.eq(p, lo_ext)?;
        self.not(fits)
    }

    /// Zero extension by `by` bits.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless `a` is a bit-vector, or
    /// [`IrError::ConcatTooWide`] if the result exceeds [`MAX_BV_WIDTH`].
    pub fn zero_ext(&mut self, by: u32, a: TermId) -> Result<TermId, IrError> {
        let w = self.expect_bv(a)?;
        let out = checked_output_width(w, by)?;
        Ok(self.app(Op::ZeroExt { by }, &[a], Sort::BitVec(out)))
    }

    /// Sign extension by `by` bits.
    ///
    /// # Errors
    ///
    /// Same conditions as [`TermArena::zero_ext`].
    pub fn sign_ext(&mut self, by: u32, a: TermId) -> Result<TermId, IrError> {
        let w = self.expect_bv(a)?;
        let out = checked_output_width(w, by)?;
        Ok(self.app(Op::SignExt { by }, &[a], Sort::BitVec(out)))
    }

    /// Coerces a bit-vector to `width` using unsigned machine-word semantics.
    ///
    /// A narrower operand is zero-extended in the high bits; a wider operand is
    /// truncated to its low `width` bits; an already-matching operand is returned
    /// unchanged. This is an explicit convenience for lifters and other embedders:
    /// ordinary binary builders remain strictly sorted and never coerce operands
    /// implicitly.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless `a` is a bit-vector,
    /// [`IrError::InvalidWidth`] unless `width` is in `1..=MAX_BV_WIDTH`, or
    /// [`IrError::ConcatTooWide`] if zero extension would exceed the width cap.
    pub fn coerce_to(&mut self, a: TermId, width: u32) -> Result<TermId, IrError> {
        check_width(width)?;
        let source_width = self.expect_bv(a)?;
        match source_width.cmp(&width) {
            core::cmp::Ordering::Less => self.zero_ext(width - source_width, a),
            core::cmp::Ordering::Equal => Ok(a),
            core::cmp::Ordering::Greater => self.extract(width - 1, 0, a),
        }
    }

    /// Rotate left by a constant; the amount is normalized modulo width at
    /// build time so equivalent rotations intern to the same term.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless `a` is a bit-vector.
    pub fn rotate_left(&mut self, by: u32, a: TermId) -> Result<TermId, IrError> {
        let w = self.expect_bv(a)?;
        Ok(self.app(Op::RotateLeft { by: by % w }, &[a], Sort::BitVec(w)))
    }

    /// Rotate right by a constant; the amount is normalized modulo width at
    /// build time so equivalent rotations intern to the same term.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless `a` is a bit-vector.
    pub fn rotate_right(&mut self, by: u32, a: TermId) -> Result<TermId, IrError> {
        let w = self.expect_bv(a)?;
        Ok(self.app(Op::RotateRight { by: by % w }, &[a], Sort::BitVec(w)))
    }

    // ----- arrays (ADR-0010) --------------------------------------------

    /// Declares a bit-vector array symbol `Array(index -> element)` and returns
    /// its variable term.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::InvalidWidth`] for an index or element width outside
    /// `1..=MAX_BV_WIDTH`, or [`IrError::SymbolSortConflict`] on a name reuse
    /// with a different sort.
    pub fn array_var(&mut self, name: &str, index: u32, element: u32) -> Result<TermId, IrError> {
        check_width(index)?;
        check_width(element)?;
        let symbol = self.declare(
            name,
            Sort::Array {
                index: ArraySortKey::BitVec(index),
                element: ArraySortKey::BitVec(element),
            },
        )?;
        Ok(self.var(symbol))
    }

    /// Declares an array symbol with arbitrary non-array index and element
    /// sorts, returning its variable term.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::InvalidWidth`] for bad bit-vector widths,
    /// [`IrError::SortMismatch`] if either component is itself an array sort, or
    /// [`IrError::SymbolSortConflict`] on a name reuse with a different sort.
    pub fn array_var_with_sorts(
        &mut self,
        name: &str,
        index: Sort,
        element: Sort,
    ) -> Result<TermId, IrError> {
        let index = ArraySortKey::from_sort(index).ok_or(IrError::SortMismatch {
            expected: "non-array array index sort",
            found: index,
        })?;
        let element = ArraySortKey::from_sort(element).ok_or(IrError::SortMismatch {
            expected: "non-array array element sort",
            found: element,
        })?;
        let symbol = self.declare(name, Sort::Array { index, element })?;
        Ok(self.var(symbol))
    }

    /// Array read `select(array, idx)`; the result has the element sort.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless `array` is an array and `idx`
    /// is a bit-vector, or [`IrError::SortsDiffer`] if `idx`'s width does not
    /// match the array index width.
    pub fn select(&mut self, array: TermId, idx: TermId) -> Result<TermId, IrError> {
        let (index_sort, element_sort) = self.expect_array(array)?;
        let idx_sort = self.sort_of(idx);
        if idx_sort != index_sort {
            return Err(IrError::SortsDiffer(idx_sort, index_sort));
        }
        Ok(self.app(Op::Select, &[array, idx], element_sort))
    }

    /// Array write `store(array, idx, element)`; the result has the array sort.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless `array` is an array and `idx`,
    /// `element` are bit-vectors, or [`IrError::SortsDiffer`] if the widths do
    /// not match the array sort.
    pub fn store(
        &mut self,
        array: TermId,
        idx: TermId,
        element: TermId,
    ) -> Result<TermId, IrError> {
        let array_sort = self.sort_of(array);
        let (index_sort, element_sort) = self.expect_array(array)?;
        let idx_sort = self.sort_of(idx);
        if idx_sort != index_sort {
            return Err(IrError::SortsDiffer(idx_sort, index_sort));
        }
        let elem_sort = self.sort_of(element);
        if elem_sort != element_sort {
            return Err(IrError::SortsDiffer(elem_sort, element_sort));
        }
        Ok(self.app(Op::Store, &[array, idx, element], array_sort))
    }

    /// Constant array `((as const (Array (_ BitVec index) (_ BitVec e))) value)`:
    /// every index maps to `value`. The element width is taken from `value`.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::InvalidWidth`] for a bad index width, or
    /// [`IrError::SortMismatch`] unless `value` is a bit-vector.
    pub fn const_array(&mut self, index: u32, value: TermId) -> Result<TermId, IrError> {
        check_width(index)?;
        let element_width = self.expect_bv(value)?;
        Ok(self.app(
            Op::ConstArray {
                index: ArraySortKey::BitVec(index),
            },
            &[value],
            Sort::Array {
                index: ArraySortKey::BitVec(index),
                element: ArraySortKey::BitVec(element_width),
            },
        ))
    }

    /// Constant array `((as const (Array I E)) value)` for a non-array index
    /// sort `I`; the element sort is taken from `value`.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] if `index` or `value`'s sort is an
    /// array sort, or [`IrError::InvalidWidth`] for bad bit-vector widths.
    pub fn const_array_with_index_sort(
        &mut self,
        index: Sort,
        value: TermId,
    ) -> Result<TermId, IrError> {
        let index = ArraySortKey::from_sort(index).ok_or(IrError::SortMismatch {
            expected: "non-array array index sort",
            found: index,
        })?;
        check_array_key(self, index)?;
        let element_sort = self.sort_of(value);
        let element = ArraySortKey::from_sort(element_sort).ok_or(IrError::SortMismatch {
            expected: "non-array array element sort",
            found: element_sort,
        })?;
        Ok(self.app(
            Op::ConstArray { index },
            &[value],
            Sort::Array { index, element },
        ))
    }

    /// `bv2nat`: the unsigned integer value of a bit-vector (result sort `Int`).
    ///
    /// The ground evaluator is exact for widths up to 127 (values `<= i128::MAX`);
    /// a `>= 128`-bit value exceeding `i128::MAX` is reported as
    /// [`IrError::ArithmeticOverflow`] at evaluation rather than wrapped.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless `x` is a bit-vector.
    pub fn bv2nat(&mut self, x: TermId) -> Result<TermId, IrError> {
        self.expect_bv(x)?;
        Ok(self.app(Op::Bv2Nat, &[x], Sort::Int))
    }

    /// `(_ int2bv width)`: the bit-vector of `width` bits equal to the operand
    /// integer reduced mod `2^width`.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::InvalidWidth`] for a bad width, or
    /// [`IrError::SortMismatch`] unless `x` is an integer.
    pub fn int2bv(&mut self, width: u32, x: TermId) -> Result<TermId, IrError> {
        check_width(width)?;
        self.expect_int(x)?;
        Ok(self.app(Op::Int2Bv { width }, &[x], Sort::BitVec(width)))
    }

    /// Reinterprets a `BitVec(exp + sig)` value as a floating-point value of
    /// format `(exp, sig)` — a pure bit reinterpret (identity on bits) that
    /// stamps the floating-point sort onto a value built by the bit-vector FP
    /// formula builders (ADR-0026). The operand may itself already be a `Float`
    /// (also `exp + sig` bits).
    ///
    /// # Errors
    ///
    /// Returns [`IrError::InvalidWidth`] for a bad width, or
    /// [`IrError::SortMismatch`] unless the operand is `exp + sig` bits wide.
    pub fn fp_from_bits(&mut self, x: TermId, exp: u32, sig: u32) -> Result<TermId, IrError> {
        let width = check_float_width(exp, sig)?;
        let w = self.expect_bv(x)?;
        if w != width {
            return Err(IrError::SortMismatch {
                expected: "BitVec matching the float format width",
                found: self.sort_of(x),
            });
        }
        Ok(self.app(Op::FpFromBits { exp, sig }, &[x], Sort::Float { exp, sig }))
    }

    /// Reinterprets a three-bit code as the five-element SMT-LIB
    /// `RoundingMode` sort.  The lowering/evaluator canonicalize unused codes.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless `x` has sort `BitVec(3)`.
    pub fn rounding_mode_from_bits(&mut self, x: TermId) -> Result<TermId, IrError> {
        let found = self.sort_of(x);
        if found != Sort::BitVec(3) {
            return Err(IrError::SortMismatch {
                expected: "BitVec(3)",
                found,
            });
        }
        Ok(self.app(Op::RoundingModeFromBits, &[x], Sort::RoundingMode))
    }

    // ----- sequences (ADR-0051, P2.7) -----------------------------------

    /// `str.len`: the length of a sequence, as an `Int`.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless `x` is a sequence.
    pub fn seq_len(&mut self, x: TermId) -> Result<TermId, IrError> {
        match self.sort_of(x) {
            Sort::Seq(_) => Ok(self.app(Op::SeqLen, &[x], Sort::Int)),
            found => Err(IrError::SortMismatch {
                expected: "Seq",
                found,
            }),
        }
    }

    /// `seq.empty`: the empty sequence over element key `element` (a nullary
    /// constant); result sort `Seq(element)`.
    pub fn seq_empty(&mut self, element: ArraySortKey) -> TermId {
        self.app(Op::SeqEmpty(element), &[], Sort::Seq(element))
    }

    /// `seq.unit`: the one-element sequence `[x]`, of sort `Seq(E)` where `E` is
    /// `x`'s (scalar) sort.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::Unsupported`] if `x`'s sort is not a scalar element
    /// sort (a nested sequence or array element is deferred, exactly as nested
    /// arrays are).
    pub fn seq_unit(&mut self, x: TermId) -> Result<TermId, IrError> {
        let element = ArraySortKey::from_sort(self.sort_of(x)).ok_or(IrError::Unsupported(
            "seq.unit over a nested sequence/array element",
        ))?;
        Ok(self.app(Op::SeqUnit, &[x], Sort::Seq(element)))
    }

    /// `str.++`: concatenation of two sequences of the same sort; the result has
    /// that same `Seq` sort.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless both operands are sequences, or
    /// [`IrError::SortsDiffer`] if their element sorts differ.
    pub fn seq_concat(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        let sa = self.sort_of(a);
        let sb = self.sort_of(b);
        if !matches!(sa, Sort::Seq(_)) {
            return Err(IrError::SortMismatch {
                expected: "Seq",
                found: sa,
            });
        }
        if !matches!(sb, Sort::Seq(_)) {
            return Err(IrError::SortMismatch {
                expected: "Seq",
                found: sb,
            });
        }
        if sa != sb {
            return Err(IrError::SortsDiffer(sa, sb));
        }
        Ok(self.app(Op::SeqConcat, &[a, b], sa))
    }

    fn expect_array(&self, t: TermId) -> Result<(Sort, Sort), IrError> {
        match self.sort_of(t) {
            Sort::Array { index, element } => {
                Ok((self.array_key_sort(index), self.array_key_sort(element)))
            }
            found @ (Sort::Bool
            | Sort::BitVec(_)
            | Sort::Int
            | Sort::Real
            | Sort::RoundingMode
            | Sort::Datatype(_)
            | Sort::Uninterpreted(_)
            | Sort::Float { .. }
            | Sort::Seq(_)) => Err(IrError::SortMismatch {
                expected: "Array",
                found,
            }),
        }
    }

    // ----- uninterpreted functions (ADR-0013) ---------------------------

    /// Declares an uninterpreted function with the given parameter and result
    /// sorts, or returns the existing one if `name` was already declared with
    /// the identical signature.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] for a sequence parameter or result
    /// (datatypes are admitted — ADR-1920), [`IrError::InvalidWidth`] for a bad
    /// bit-vector/array-component width, or
    /// [`IrError::FunctionSignatureConflict`] if `name` exists with a different
    /// signature.
    ///
    /// # Panics
    ///
    /// Panics on arena corruption (function count exceeding `u32`).
    pub fn declare_fun(
        &mut self,
        name: &str,
        params: &[Sort],
        result: Sort,
    ) -> Result<FuncId, IrError> {
        for &sort in params {
            check_uf_sort(self, sort)?;
        }
        check_uf_sort(self, result)?;
        if let Some(&existing) = self.function_lookup.get(name) {
            let decl = &self.functions[existing.index()];
            if decl.params == params && decl.result == result {
                return Ok(existing);
            }
            return Err(IrError::FunctionSignatureConflict {
                name: name.to_owned(),
            });
        }
        let id = FuncId(u32::try_from(self.functions.len()).expect("function count fits u32"));
        self.functions.push(FuncDecl {
            name: name.to_owned(),
            params: params.to_vec(),
            result,
        });
        self.function_lookup.insert(name.to_owned(), id);
        Ok(id)
    }

    /// Declares a reduction-internal uninterpreted function in a namespace
    /// disjoint from user declarations.  Repeated declarations of the same
    /// internal name/signature share one [`FuncId`], preserving congruence.
    ///
    /// # Errors
    ///
    /// Returns an error for unsupported parameter/result sorts or when an
    /// existing internal name has a different signature.
    ///
    /// # Panics
    ///
    /// Panics on arena corruption (function count exceeding `u32`).
    pub fn declare_internal_fun(
        &mut self,
        name: &str,
        params: &[Sort],
        result: Sort,
    ) -> Result<FuncId, IrError> {
        for &sort in params {
            check_uf_sort(self, sort)?;
        }
        check_uf_sort(self, result)?;
        if let Some(&existing) = self.internal_function_lookup.get(name) {
            let decl = &self.functions[existing.index()];
            if decl.params == params && decl.result == result {
                return Ok(existing);
            }
            return Err(IrError::FunctionSignatureConflict {
                name: name.to_owned(),
            });
        }
        let id = FuncId(u32::try_from(self.functions.len()).expect("function count fits u32"));
        self.functions.push(FuncDecl {
            name: name.to_owned(),
            params: params.to_vec(),
            result,
        });
        self.internal_function_lookup.insert(name.to_owned(), id);
        Ok(id)
    }

    /// Application `func(args)` of a declared uninterpreted function; the result
    /// has the function's declared result sort.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::ArityMismatch`] if `args` has the wrong length, or
    /// [`IrError::SortsDiffer`] if an argument's sort does not match the
    /// corresponding parameter sort.
    ///
    /// # Panics
    ///
    /// Panics if `func` does not belong to this arena.
    pub fn apply(&mut self, func: FuncId, args: &[TermId]) -> Result<TermId, IrError> {
        let (params, result) = {
            let decl = &self.functions[func.index()];
            (decl.params.clone(), decl.result)
        };
        if args.len() != params.len() {
            return Err(IrError::ArityMismatch {
                expected: params.len(),
                found: args.len(),
            });
        }
        for (&arg, &param) in args.iter().zip(&params) {
            let actual = self.sort_of(arg);
            if actual != param {
                return Err(IrError::SortsDiffer(actual, param));
            }
        }
        Ok(self.app(Op::Apply(func), args, result))
    }

    // ----- linear integer arithmetic (ADR-0014) -------------------------

    /// An integer constant.
    pub fn int_const(&mut self, value: i128) -> TermId {
        self.intern_node(TermNode::IntConst(value), Sort::Int)
    }

    /// An integer constant of arbitrary magnitude (ADR-1702 slice 2).
    ///
    /// **Demotes**: a value that fits `i128` becomes a [`TermNode::IntConst`],
    /// so `int_const_big(BigInt::from(5))` and `int_const(5)` return the *same*
    /// `TermId`. That is what keeps each integer to one interned node, the way
    /// [`TermArena::bv_const`] promotes to `WideBvConst` above 128 bits. Build
    /// every wide integer literal through here and never intern a
    /// `TermNode::WideIntConst` directly.
    pub fn int_const_big(&mut self, value: crate::int_wide::WideInt) -> TermId {
        match value.checked_i128() {
            Some(narrow) => self.int_const(narrow),
            None => self.intern_node(TermNode::WideIntConst(value), Sort::Int),
        }
    }

    /// Declares an integer symbol and returns its variable term.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SymbolSortConflict`] on a name reuse with a different
    /// sort.
    pub fn int_var(&mut self, name: &str) -> Result<TermId, IrError> {
        let s = self.declare(name, Sort::Int)?;
        Ok(self.var(s))
    }

    fn expect_int(&self, t: TermId) -> Result<(), IrError> {
        match self.sort_of(t) {
            Sort::Int => Ok(()),
            found @ (Sort::Bool
            | Sort::BitVec(_)
            | Sort::Array { .. }
            | Sort::Real
            | Sort::RoundingMode
            | Sort::Datatype(_)
            | Sort::Uninterpreted(_)
            | Sort::Float { .. }
            | Sort::Seq(_)) => Err(IrError::SortMismatch {
                expected: "Int",
                found,
            }),
        }
    }

    fn int_bin(&mut self, op: Op, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.expect_int(a)?;
        self.expect_int(b)?;
        Ok(self.app(op, &[a, b], Sort::Int))
    }

    fn int_cmp(&mut self, op: Op, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.expect_int(a)?;
        self.expect_int(b)?;
        Ok(self.app(op, &[a, b], Sort::Bool))
    }

    /// Integer negation.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless `a` is an integer.
    pub fn int_neg(&mut self, a: TermId) -> Result<TermId, IrError> {
        self.expect_int(a)?;
        Ok(self.app(Op::IntNeg, &[a], Sort::Int))
    }

    /// Integer addition.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless both operands are integers.
    pub fn int_add(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.int_bin(Op::IntAdd, a, b)
    }

    /// Integer subtraction.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless both operands are integers.
    pub fn int_sub(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.int_bin(Op::IntSub, a, b)
    }

    /// Integer multiplication (linear use is a fragment property, not enforced
    /// at build time).
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless both operands are integers.
    pub fn int_mul(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.int_bin(Op::IntMul, a, b)
    }

    /// Integer Euclidean division (SMT-LIB `div`): `0 ≤ (mod a b) < |b|` for
    /// `b ≠ 0`, with the in-tree convention `div a 0 = 0`.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless both operands are integers.
    pub fn int_div(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.int_bin(Op::IntDiv, a, b)
    }

    /// Integer Euclidean modulo (SMT-LIB `mod`): always in `0..|b|` for `b ≠ 0`,
    /// with the convention `mod a 0 = a`.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless both operands are integers.
    pub fn int_mod(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.int_bin(Op::IntMod, a, b)
    }

    /// Integer absolute value (SMT-LIB `abs`).
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless `a` is an integer.
    pub fn int_abs(&mut self, a: TermId) -> Result<TermId, IrError> {
        self.expect_int(a)?;
        Ok(self.app(Op::IntAbs, &[a], Sort::Int))
    }

    /// `int.pow2` — the cvc5 total integer power-of-two: `2^a` for `a ≥ 0` and the
    /// defined value `0` for `a < 0` (see [`Op::IntPow2`]). Result sort `Int`.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless `a` is an integer.
    pub fn int_pow2(&mut self, a: TermId) -> Result<TermId, IrError> {
        self.expect_int(a)?;
        Ok(self.app(Op::IntPow2, &[a], Sort::Int))
    }

    /// SMT-LIB `(_ divisible n) x` — true iff `n` divides `x`. Sugar for
    /// `mod x n = 0` (result sort `Bool`); reuses the Euclidean [`Op::IntMod`].
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless `x` is an integer.
    pub fn int_divisible(&mut self, x: TermId, n: i128) -> Result<TermId, IrError> {
        let n_c = self.int_const(n);
        let m = self.int_mod(x, n_c)?;
        let zero = self.int_const(0);
        self.eq(m, zero)
    }

    /// Integer less-than (result sort `Bool`).
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless both operands are integers.
    pub fn int_lt(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.int_cmp(Op::IntLt, a, b)
    }

    /// Integer less-or-equal (result sort `Bool`).
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless both operands are integers.
    pub fn int_le(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.int_cmp(Op::IntLe, a, b)
    }

    /// Integer greater-than (result sort `Bool`).
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless both operands are integers.
    pub fn int_gt(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.int_cmp(Op::IntGt, a, b)
    }

    /// Integer greater-or-equal (result sort `Bool`).
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless both operands are integers.
    pub fn int_ge(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.int_cmp(Op::IntGe, a, b)
    }

    // ----- linear real arithmetic (ADR-0015) ----------------------------

    /// A real constant from an exact rational.
    pub fn real_const(&mut self, value: crate::rational::Rational) -> TermId {
        self.intern_node(TermNode::RealConst(value), Sort::Real)
    }

    /// A real constant `num/den`.
    ///
    /// # Panics
    ///
    /// Panics if `den` is zero (see [`crate::Rational::new`]).
    pub fn real_ratio(&mut self, num: i128, den: i128) -> TermId {
        self.real_const(crate::rational::Rational::new(num, den))
    }

    /// Declares a real symbol and returns its variable term.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SymbolSortConflict`] on a name reuse with a different
    /// sort.
    pub fn real_var(&mut self, name: &str) -> Result<TermId, IrError> {
        let s = self.declare(name, Sort::Real)?;
        Ok(self.var(s))
    }

    fn expect_real(&self, t: TermId) -> Result<(), IrError> {
        match self.sort_of(t) {
            Sort::Real => Ok(()),
            found @ (Sort::Bool
            | Sort::BitVec(_)
            | Sort::Array { .. }
            | Sort::Int
            | Sort::RoundingMode
            | Sort::Datatype(_)
            | Sort::Uninterpreted(_)
            | Sort::Float { .. }
            | Sort::Seq(_)) => Err(IrError::SortMismatch {
                expected: "Real",
                found,
            }),
        }
    }

    fn real_bin(&mut self, op: Op, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.expect_real(a)?;
        self.expect_real(b)?;
        Ok(self.app(op, &[a, b], Sort::Real))
    }

    fn real_cmp(&mut self, op: Op, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.expect_real(a)?;
        self.expect_real(b)?;
        Ok(self.app(op, &[a, b], Sort::Bool))
    }

    /// Real negation.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless `a` is a real.
    pub fn real_neg(&mut self, a: TermId) -> Result<TermId, IrError> {
        self.expect_real(a)?;
        Ok(self.app(Op::RealNeg, &[a], Sort::Real))
    }

    /// Real addition.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless both operands are reals.
    pub fn real_add(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.real_bin(Op::RealAdd, a, b)
    }

    /// Real subtraction.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless both operands are reals.
    pub fn real_sub(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.real_bin(Op::RealSub, a, b)
    }

    /// Real multiplication (linear use is a fragment property, not enforced at
    /// build time).
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless both operands are reals.
    pub fn real_mul(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.real_bin(Op::RealMul, a, b)
    }

    /// Real division (`/`). Total; the evaluator uses `x / 0 = 0`.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless both operands are reals.
    pub fn real_div(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.real_bin(Op::RealDiv, a, b)
    }

    /// `to_real`: the real equal to integer `a` (exact `Int → Real` embedding).
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless `a` is an integer.
    pub fn int_to_real(&mut self, a: TermId) -> Result<TermId, IrError> {
        self.expect_int(a)?;
        Ok(self.app(Op::IntToReal, &[a], Sort::Real))
    }

    /// `to_int`: the floor of real `a`, as an integer.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless `a` is a real.
    pub fn real_to_int(&mut self, a: TermId) -> Result<TermId, IrError> {
        self.expect_real(a)?;
        Ok(self.app(Op::RealToInt, &[a], Sort::Int))
    }

    /// `is_int`: whether real `a` is an integer (result sort `Bool`).
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless `a` is a real.
    pub fn real_is_int(&mut self, a: TermId) -> Result<TermId, IrError> {
        self.expect_real(a)?;
        Ok(self.app(Op::RealIsInt, &[a], Sort::Bool))
    }

    /// Real less-than (result sort `Bool`).
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless both operands are reals.
    pub fn real_lt(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.real_cmp(Op::RealLt, a, b)
    }

    /// Real less-or-equal (result sort `Bool`).
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless both operands are reals.
    pub fn real_le(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.real_cmp(Op::RealLe, a, b)
    }

    /// Real greater-than (result sort `Bool`).
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless both operands are reals.
    pub fn real_gt(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.real_cmp(Op::RealGt, a, b)
    }

    /// Real greater-or-equal (result sort `Bool`).
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless both operands are reals.
    pub fn real_ge(&mut self, a: TermId, b: TermId) -> Result<TermId, IrError> {
        self.real_cmp(Op::RealGe, a, b)
    }

    // ----- quantifiers (ADR-0016) ---------------------------------------

    /// Universal quantifier `forall var. body`, binding the declared symbol
    /// `var` over the `Bool` `body`.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless `body` is `Bool`.
    ///
    /// # Panics
    ///
    /// Panics if `var` does not belong to this arena.
    pub fn forall(&mut self, var: SymbolId, body: TermId) -> Result<TermId, IrError> {
        self.expect_bool(body)?;
        let _ = self.symbols[var.index()];
        Ok(self.app(Op::Forall(var), &[body], Sort::Bool))
    }

    /// Records user-supplied instantiation triggers for the quantifier term
    /// `quantifier` (SMT-LIB `:pattern`), replacing any previous record.
    ///
    /// `groups` is a list of **alternatives**; each alternative is a
    /// multi-pattern whose terms must all match together. An empty `groups`,
    /// or one containing an empty alternative, records nothing — "no usable
    /// annotation" and "no annotation" are deliberately the same state, so a
    /// consumer that falls back to its own trigger selection cannot be made
    /// *less* complete by an annotation it could not use.
    ///
    /// See the field documentation for why this cannot affect denotation.
    ///
    /// # Panics
    ///
    /// Panics unless `quantifier` is a `forall`/`exists` node. Triggers are
    /// meaningful only for a binder, and silently accepting one for a
    /// non-binder would produce a map entry no consumer can ever act on.
    pub fn set_quantifier_patterns(&mut self, quantifier: TermId, groups: Vec<Vec<TermId>>) {
        assert!(
            matches!(
                self.node(quantifier),
                TermNode::App {
                    op: Op::Forall(_) | Op::Exists(_),
                    ..
                }
            ),
            "quantifier patterns are only meaningful on a forall/exists node"
        );
        let groups: Vec<Vec<TermId>> = groups.into_iter().filter(|g| !g.is_empty()).collect();
        if groups.is_empty() {
            self.quantifier_patterns.remove(&quantifier);
        } else {
            self.quantifier_patterns.insert(quantifier, groups);
        }
    }

    /// The user-supplied trigger alternatives recorded for `quantifier`, or
    /// `None` when the quantifier carried no usable `:pattern` annotation.
    #[must_use]
    pub fn quantifier_patterns(&self, quantifier: TermId) -> Option<&[Vec<TermId>]> {
        self.quantifier_patterns.get(&quantifier).map(Vec::as_slice)
    }

    /// Every quantifier term carrying a recorded trigger annotation, in term
    /// order. Used by diagnostics and by transformations that need to carry
    /// annotations across a rewrite.
    pub fn annotated_quantifiers(&self) -> impl Iterator<Item = (TermId, &[Vec<TermId>])> {
        self.quantifier_patterns
            .iter()
            .map(|(&term, groups)| (term, groups.as_slice()))
    }

    /// Existential quantifier `exists var. body`, binding the declared symbol
    /// `var` over the `Bool` `body`.
    ///
    /// # Errors
    ///
    /// Returns [`IrError::SortMismatch`] unless `body` is `Bool`.
    ///
    /// # Panics
    ///
    /// Panics if `var` does not belong to this arena.
    pub fn exists(&mut self, var: SymbolId, body: TermId) -> Result<TermId, IrError> {
        self.expect_bool(body)?;
        let _ = self.symbols[var.index()];
        Ok(self.app(Op::Exists(var), &[body], Sort::Bool))
    }
}

fn check_width(width: u32) -> Result<(), IrError> {
    if width == 0 || width > MAX_BV_WIDTH {
        return Err(IrError::InvalidWidth(width));
    }
    Ok(())
}

fn check_float_width(exp: u32, sig: u32) -> Result<u32, IrError> {
    if exp < 2 || sig < 2 {
        return Err(IrError::SortMismatch {
            expected: "Float with exponent and significand widths of at least two",
            found: Sort::Float { exp, sig },
        });
    }
    let width = exp.saturating_add(sig);
    check_width(width)?;
    Ok(width)
}

fn check_array_key(arena: &TermArena, sort: ArraySortKey) -> Result<(), IrError> {
    match sort {
        ArraySortKey::BitVec(w) => check_width(w),
        ArraySortKey::Float { exp, sig } => check_float_width(exp, sig).map(|_| ()),
        ArraySortKey::Bool
        | ArraySortKey::Int
        | ArraySortKey::Real
        | ArraySortKey::RoundingMode
        | ArraySortKey::Datatype(_)
        | ArraySortKey::Uninterpreted(_) => Ok(()),
        ArraySortKey::Array(id) => match arena.array_sorts.get(id.index()) {
            Some(entry) if entry.valid => Ok(()),
            Some(entry) => Err(IrError::SortMismatch {
                expected: "well-formed nested array sort",
                found: Sort::Array {
                    index: entry.index,
                    element: entry.element,
                },
            }),
            None => Err(IrError::Unsupported("unregistered nested array sort")),
        },
    }
}

fn check_sort(arena: &TermArena, sort: Sort) -> Result<(), IrError> {
    match sort {
        Sort::BitVec(w) => check_width(w),
        Sort::Float { exp, sig } => check_float_width(exp, sig).map(|_| ()),
        Sort::Array { index, element } => {
            check_array_key(arena, index)?;
            check_array_key(arena, element)
        }
        Sort::Bool
        | Sort::Int
        | Sort::Real
        | Sort::RoundingMode
        | Sort::Datatype(_)
        | Sort::Uninterpreted(_) => Ok(()),
        // Deferred (P2.7): validate the element key like an array component; no
        // sequence capability is added by this slice.
        Sort::Seq(element) => check_array_key(arena, element),
    }
}

/// Validates a function-signature sort: only finite scalar sorts
/// (`Bool`/`BitVec`) are allowed. Arrays and integers are rejected (functions
/// over integers are not in the bit-blasted fragment yet, ADR-0014).
fn check_scalar_width(sort: Sort) -> Result<(), IrError> {
    match sort {
        Sort::Bool | Sort::RoundingMode => Ok(()),
        Sort::BitVec(w) => check_width(w),
        // A floating-point sort is a finite scalar of `exp + sig` bits.
        Sort::Float { exp, sig } => check_float_width(exp, sig).map(|_| ()),
        found @ (Sort::Array { .. }
        | Sort::Int
        | Sort::Real
        | Sort::Datatype(_)
        | Sort::Uninterpreted(_)
        | Sort::Seq(_)) => Err(IrError::SortMismatch {
            expected: "Bool or BitVec",
            found,
        }),
    }
}

/// Sort admissibility for an uninterpreted-function parameter or result. Wider than
/// [`check_scalar_width`]: in addition to the finite scalars (`Bool`/`BitVec`/
/// `Float`) it admits arithmetic sorts, declared carrier sorts, first-class
/// array sorts, and datatype sorts. Mixed AUFLIA uses array-valued arguments;
/// canonical AUFBV also supports finite-scalar array-valued results (ADR-0084).
///
/// Datatype parameters are admitted as of ADR-1920. The IR is a *typing* gate,
/// not a capability gate: rejecting the declaration made four SMT-LIB divisions
/// (UFDT, UFDTLIRA, AUFDTLIRA, UFDTNIRA — 27,785 files) unparseable, including
/// files whose datatype content never reaches an operator we cannot handle. The
/// capability gate lives where it can be precise, in
/// `axeyum_solver::datatype_native`, which fails closed with
/// `SolverError::Unsupported` for every datatype shape outside its fragment.
/// Sequence sorts stay rejected here: no lane has measured them.
fn check_uf_sort(arena: &TermArena, sort: Sort) -> Result<(), IrError> {
    match sort {
        Sort::Int | Sort::Real | Sort::Uninterpreted(_) | Sort::Datatype(_) => Ok(()),
        Sort::Bool | Sort::BitVec(_) | Sort::RoundingMode | Sort::Float { .. } => {
            check_scalar_width(sort)
        }
        Sort::Array { .. } => check_sort(arena, sort),
        found @ Sort::Seq(_) => Err(IrError::SortMismatch {
            expected: "Bool, BitVec, Float, Int, Real, array, datatype, or uninterpreted sort",
            found,
        }),
    }
}

fn checked_output_width(base: u32, extra: u32) -> Result<u32, IrError> {
    let out = base.saturating_add(extra);
    if out > MAX_BV_WIDTH {
        return Err(IrError::ConcatTooWide(out));
    }
    Ok(out)
}
