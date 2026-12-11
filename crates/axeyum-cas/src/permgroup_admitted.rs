//! Shared primitive admission and the deterministic Schreier–Sims producer.
use super::{
    BTreeMap, BTreeSet, BsgsBuild, OrderCertificate, Permutation, PermutationGroup, SignedWord,
    Word, decode, encode, invert_code,
};

/// Per-request group work and cumulative allocation/word-volume admission.
/// Counts are conservative logical units, not allocator bytes or wall-clock time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GroupLimits {
    /// Maximum permutation degree.
    pub max_degree: u64,
    /// Nominal point/word/collection visits across operations.
    pub max_work: u64,
    /// Cumulative admitted permutation/key image slots, including temporaries.
    pub max_images: u64,
    /// Cumulative handled/copied word codes and index-vector slots.
    pub max_word_codes: u64,
    /// Cumulative collection entries and vector headers.
    pub max_nodes: u64,
}
impl Default for GroupLimits {
    fn default() -> Self {
        Self {
            max_degree: 4096,
            max_work: 100_000_000,
            max_images: 20_000_000,
            max_word_codes: 8_000_000,
            max_nodes: 2_000_000,
        }
    }
}
/// Cumulative admitted work. Dropping temporary data does not refund counts.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct GroupUsage {
    /// Nominal visits.
    pub work: u64,
    /// Image slots.
    pub images: u64,
    /// Word/index slots handled.
    pub word_codes: u64,
    /// Collection entries/vector headers.
    pub nodes: u64,
}
/// The admission dimension that was exhausted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GroupLimit {
    /// Degree profile.
    Degree,
    /// Nominal work.
    Work,
    /// Image volume.
    Images,
    /// Word/index volume.
    WordCodes,
    /// Collection volume.
    Nodes,
    /// Target contiguous-vector addressing, including capacity headroom.
    AddressSpace,
}
/// Native group-construction refusal or invalid input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GroupBuildError {
    /// Resource admission refused further work.
    Limit(GroupLimit),
    /// Generator degrees differ from the declared action.
    DegreeMismatch,
    /// The order product does not fit in u128.
    OrderOverflow,
    /// The requested point is outside the action.
    PointOutOfRange,
}
impl From<GroupLimit> for GroupBuildError {
    fn from(value: GroupLimit) -> Self {
        Self::Limit(value)
    }
}
/// Order checking distinguishes resource refusal from mathematical rejection.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GroupCheckError {
    /// Resource admission refused checking.
    Limit(GroupLimit),
    /// An independently checked obligation failed.
    Invalid(super::OrderCertificateFailure),
}
impl From<GroupLimit> for GroupCheckError {
    fn from(value: GroupLimit) -> Self {
        Self::Limit(value)
    }
}
impl From<super::OrderCertificateFailure> for GroupCheckError {
    fn from(value: super::OrderCertificateFailure) -> Self {
        Self::Invalid(value)
    }
}

/// A cumulative budget shared by construction, checking and queries.
#[derive(Clone, Debug)]
pub struct GroupBudget {
    limits: Option<GroupLimits>,
    usage: GroupUsage,
}
impl GroupBudget {
    /// Start a bounded request. Existing caller-owned inputs are not heap quotas.
    #[must_use]
    pub fn new(limits: GroupLimits) -> Self {
        Self {
            limits: Some(limits),
            usage: GroupUsage::default(),
        }
    }
    /// Work admitted so far, including work before an eventual refusal.
    #[must_use]
    pub fn usage(&self) -> GroupUsage {
        self.usage
    }
    pub(super) fn unbounded() -> Self {
        Self {
            limits: None,
            usage: GroupUsage::default(),
        }
    }
    pub(super) fn degree(&self, degree: usize) -> Result<(), GroupLimit> {
        if self.limits.is_some_and(|l| degree as u64 > l.max_degree) {
            return Err(GroupLimit::Degree);
        }
        if degree > isize::MAX as usize / (2 * size_of::<usize>()) {
            return Err(GroupLimit::AddressSpace);
        }
        Ok(())
    }
    pub(super) fn action_point(&self, degree: usize, point: usize) -> Result<(), GroupBuildError> {
        self.degree(degree)?;
        if point >= degree {
            return Err(GroupBuildError::PointOutOfRange);
        }
        Ok(())
    }
    pub(super) fn charge(
        &mut self,
        work: u64,
        images: u64,
        words: u64,
        nodes: u64,
    ) -> Result<(), GroupLimit> {
        let next = GroupUsage {
            work: self.usage.work.checked_add(work).ok_or(GroupLimit::Work)?,
            images: self
                .usage
                .images
                .checked_add(images)
                .ok_or(GroupLimit::Images)?,
            word_codes: self
                .usage
                .word_codes
                .checked_add(words)
                .ok_or(GroupLimit::WordCodes)?,
            nodes: self
                .usage
                .nodes
                .checked_add(nodes)
                .ok_or(GroupLimit::Nodes)?,
        };
        if let Some(l) = self.limits {
            if next.work > l.max_work {
                return Err(GroupLimit::Work);
            }
            if next.images > l.max_images {
                return Err(GroupLimit::Images);
            }
            if next.word_codes > l.max_word_codes {
                return Err(GroupLimit::WordCodes);
            }
            if next.nodes > l.max_nodes {
                return Err(GroupLimit::Nodes);
            }
        }
        if !storage_addressable(next.images, next.word_codes, next.nodes) {
            return Err(GroupLimit::AddressSpace);
        }
        self.usage = next;
        Ok(())
    }
    /// Admit upstream permutation buffers and collection headers in the same
    /// counters used by the downstream group engine.
    pub(crate) fn external_storage(&mut self, images: u64, nodes: u64) -> Result<(), GroupLimit> {
        self.charge(0, images, 0, nodes)
    }
    pub(crate) fn external_degree_limit(&self) -> u64 {
        self.limits.map_or(u64::MAX, |limits| limits.max_degree)
    }
    pub(crate) fn external_degree(&self, degree: usize) -> Result<(), GroupLimit> {
        self.degree(degree)
    }
    /// Share work admission with upstream native adapters, without exposing
    /// permutation-specific allocation primitives outside this module.
    pub(crate) fn external_work(&mut self, work: u64) -> Result<(), GroupLimit> {
        self.charge(work, 0, 0, 0)
    }
    pub(super) fn tick(&mut self, n: usize) -> Result<(), GroupLimit> {
        self.charge(n.max(1) as u64, 0, 0, 0)
    }
    pub(super) fn slots(&mut self, n: usize) -> Result<(), GroupLimit> {
        self.charge(n as u64, 0, n as u64, 0)
    }
    pub(super) fn nodes(&mut self, n: usize) -> Result<(), GroupLimit> {
        self.charge(n as u64, 0, 0, n as u64)
    }
    pub(super) fn identity(&mut self, n: usize) -> Result<Permutation, GroupLimit> {
        self.charge(n.max(1) as u64, n as u64, 0, 1)?;
        Ok(Permutation::identity(n))
    }
    pub(super) fn clone_perm(&mut self, p: &Permutation) -> Result<Permutation, GroupLimit> {
        self.charge(p.len().max(1) as u64, p.len() as u64, 0, 1)?;
        Ok(p.clone())
    }
    pub(super) fn inverse(&mut self, p: &Permutation) -> Result<Permutation, GroupLimit> {
        self.charge(p.len().max(1) as u64, p.len() as u64, 0, 1)?;
        Ok(p.inverse())
    }
    pub(super) fn compose(
        &mut self,
        a: &Permutation,
        b: &Permutation,
    ) -> Result<Permutation, GroupLimit> {
        self.charge(a.len().max(1) as u64, a.len() as u64, 0, 1)?;
        Ok(a.compose(b)
            .expect("degree-consistent native group primitives"))
    }
    pub(super) fn identity_test(&mut self, p: &Permutation, n: usize) -> Result<bool, GroupLimit> {
        self.tick(n)?;
        Ok(p.len() == n && (0..n).all(|i| p.apply(i) == Some(i)))
    }
    pub(super) fn fixes(&mut self, p: &Permutation, prefix: &[usize]) -> Result<bool, GroupLimit> {
        self.tick(prefix.len())?;
        Ok(prefix.iter().all(|&i| p.apply(i) == Some(i)))
    }
    pub(super) fn product(
        &mut self,
        gens: &[Permutation],
        word: &[usize],
        n: usize,
    ) -> Result<Option<Permutation>, GroupLimit> {
        self.slots(word.len())?;
        let mut acc = self.identity(n)?;
        for &i in word.iter().rev() {
            let Some(g) = gens.get(i).filter(|g| g.len() == n) else {
                return Ok(None);
            };
            acc = self.compose(g, &acc)?;
        }
        Ok(Some(acc))
    }
    pub(super) fn signed_product(
        &mut self,
        gens: &[Permutation],
        word: &[i64],
        n: usize,
    ) -> Result<Option<Permutation>, GroupLimit> {
        self.slots(word.len())?;
        let mut acc = self.identity(n)?;
        for &code in word.iter().rev() {
            let Some((i, inverse)) = decode(code) else {
                return Ok(None);
            };
            let Some(g) = gens.get(i).filter(|g| g.len() == n) else {
                return Ok(None);
            };
            let g = if inverse {
                self.inverse(g)?
            } else {
                self.clone_perm(g)?
            };
            acc = self.compose(&g, &acc)?;
        }
        Ok(Some(acc))
    }
    pub(super) fn orbit(
        &mut self,
        seed: usize,
        indices: &[usize],
        gens: &[Permutation],
        n: usize,
    ) -> Result<BTreeMap<usize, Word>, GroupLimit> {
        self.nodes(3)?;
        let mut found = BTreeMap::from([(seed, Vec::new())]);
        let mut frontier = BTreeSet::from([seed]);
        while !frontier.is_empty() {
            let mut next = BTreeSet::new();
            for &x in &frontier {
                self.tick(1)?;
                for &i in indices {
                    self.tick(1)?;
                    let g = &gens[i];
                    debug_assert_eq!(g.len(), n);
                    let p = g.apply(x).expect("orbit seed is within the action");
                    if !found.contains_key(&p) {
                        let word_x = &found[&x];
                        self.slots(word_x.len().checked_add(1).ok_or(GroupLimit::WordCodes)?)?;
                        self.nodes(3)?;
                        let mut word = vec![i];
                        word.extend_from_slice(word_x);
                        found.insert(p, word);
                        next.insert(p);
                    }
                }
            }
            frontier = next;
        }
        Ok(found)
    }
    fn schreier_word(
        &mut self,
        words: &[SignedWord],
        wp: &[usize],
        gi: usize,
        wx: &[usize],
        correction: &[usize],
    ) -> Result<SignedWord, GroupLimit> {
        self.tick(
            wp.len()
                .saturating_add(wx.len())
                .saturating_add(correction.len())
                .saturating_add(1),
        )?;
        self.nodes(1)?;
        let prefix = wp
            .iter()
            .rev()
            .flat_map(|&i| words[i].iter().rev().map(|&c| invert_code(c)));
        let middle = words[gi].iter().copied();
        let suffix = wx.iter().flat_map(|&i| words[i].iter().copied());
        let mut result = Vec::new();
        let correction = correction
            .iter()
            .rev()
            .flat_map(|&i| words[i].iter().rev().map(|&c| invert_code(c)));
        for code in correction.chain(prefix).chain(middle).chain(suffix) {
            self.slots(1)?;
            if result.last().copied() == Some(invert_code(code)) {
                result.pop();
            } else {
                result.push(code);
            }
        }
        Ok(result)
    }
}
fn storage_addressable(images: u64, words: u64, nodes: u64) -> bool {
    images <= isize::MAX as u64 / (2 * size_of::<usize>() as u64)
        && words <= isize::MAX as u64 / (2 * size_of::<i64>().max(size_of::<usize>()) as u64)
        && nodes
            <= isize::MAX as u64
                / (2 * size_of::<BTreeMap<usize, Word>>()
                    .max(size_of::<Permutation>())
                    .max(size_of::<Vec<usize>>()) as u64)
}

struct Representative {
    value: Permutation,
    inverse: Permutation,
}
fn representatives(
    orbits: &[BTreeMap<usize, Word>],
    gens: &[Permutation],
    n: usize,
    budget: &mut GroupBudget,
) -> Result<Vec<BTreeMap<usize, Representative>>, GroupLimit> {
    budget.nodes(orbits.len())?;
    let mut levels = Vec::new();
    for orbit in orbits {
        budget.nodes(orbit.len())?;
        let mut level = BTreeMap::new();
        for (&point, word) in orbit {
            let value = budget.product(gens, word, n)?.expect("native orbit word");
            let inverse = budget.inverse(&value)?;
            level.insert(point, Representative { value, inverse });
        }
        levels.push(level);
    }
    Ok(levels)
}
fn sift(
    mut permutation: Permutation,
    base: &[usize],
    representatives: &[BTreeMap<usize, Representative>],
    orbits: &[BTreeMap<usize, Word>],
    from: usize,
    n: usize,
    budget: &mut GroupBudget,
) -> Result<Option<(Permutation, Word)>, GroupLimit> {
    if budget.identity_test(&permutation, n)? {
        return Ok(None);
    }
    budget.nodes(1)?;
    let mut correction = Vec::new();
    for i in from..base.len() {
        budget.tick(1)?;
        let image = permutation.apply(base[i]).expect("valid native base");
        let Some(rep) = representatives[i].get(&image) else {
            return Ok(Some((permutation, correction)));
        };
        let word = &orbits[i][&image];
        budget.slots(word.len())?;
        correction.extend_from_slice(word);
        permutation = budget.compose(&rep.inverse, &permutation)?;
        if budget.identity_test(&permutation, n)? {
            return Ok(None);
        }
    }
    Ok(Some((permutation, correction)))
}

// Stable indexing avoids repeated linear permutation scans. Comparisons and
// index shifts are admitted before each operation.
fn generator_position(
    gens: &[Permutation],
    candidate: &Permutation,
    sorted: &[usize],
    budget: &mut GroupBudget,
) -> Result<Result<usize, usize>, GroupLimit> {
    let (mut lo, mut hi) = (0, sorted.len());
    while lo < hi {
        budget.tick(1)?;
        let mid = lo + (hi - lo) / 2;
        let current = &gens[sorted[mid]];
        let mut ordering = std::cmp::Ordering::Equal;
        for point in 0..candidate.len() {
            budget.tick(1)?;
            ordering = current.apply(point).cmp(&candidate.apply(point));
            if ordering != std::cmp::Ordering::Equal {
                break;
            }
        }
        match ordering {
            std::cmp::Ordering::Less => lo = mid + 1,
            std::cmp::Ordering::Greater => hi = mid,
            std::cmp::Ordering::Equal => return Ok(Ok(mid)),
        }
    }
    Ok(Err(lo))
}

pub(super) fn build(
    gens: &[Permutation],
    n: usize,
    budget: &mut GroupBudget,
) -> Result<BsgsBuild, GroupLimit> {
    budget.nodes(gens.len())?;
    let mut sgs = Vec::new();
    let mut sorted = Vec::new();
    let mut words = Vec::new();
    for (i, g) in gens.iter().enumerate() {
        sgs.push(budget.clone_perm(g)?);
        budget.slots(1)?;
        budget.nodes(1)?;
        words.push(vec![encode(i, false)]);
        if let Err(position) = generator_position(&sgs, &sgs[i], &sorted, budget)? {
            budget.slots(sorted.len() - position + 1)?;
            sorted.insert(position, i);
        }
    }
    let mut base = Vec::new();
    loop {
        budget.tick(1)?;
        loop {
            let mut to_add = None;
            for g in &sgs {
                if !budget.identity_test(g, n)? && budget.fixes(g, &base)? {
                    budget.tick(n)?;
                    if let Some(pt) = (0..n).find(|&pt| g.apply(pt) != Some(pt)) {
                        budget.tick(base.len())?;
                        if !base.contains(&pt) {
                            to_add = Some(pt);
                            break;
                        }
                    }
                }
            }
            if let Some(pt) = to_add {
                budget.slots(1)?;
                base.push(pt);
            } else {
                break;
            }
        }
        budget.nodes(base.len())?;
        let mut level_indices = Vec::new();
        for i in 0..base.len() {
            let mut indices = Vec::new();
            for (k, g) in sgs.iter().enumerate() {
                if budget.fixes(g, &base[..i])? {
                    budget.slots(1)?;
                    indices.push(k);
                }
            }
            level_indices.push(indices);
        }
        budget.nodes(base.len())?;
        let mut orbits = Vec::new();
        for i in 0..base.len() {
            orbits.push(budget.orbit(base[i], &level_indices[i], &sgs, n)?);
        }
        let representatives = representatives(&orbits, &sgs, n, budget)?;
        let mut changed = false;
        'levels: for i in 0..base.len() {
            for (&x, wx) in &orbits[i] {
                let tx = &representatives[i][&x].value;
                for &gi in &level_indices[i] {
                    budget.tick(1)?;
                    let p = sgs[gi].apply(x).expect("valid orbit point");
                    let wp = &orbits[i][&p];
                    let sx = budget.compose(&sgs[gi], tx)?;
                    let sg = budget.compose(&representatives[i][&p].inverse, &sx)?;
                    let Some((sg, correction)) =
                        sift(sg, &base, &representatives, &orbits, i + 1, n, budget)?
                    else {
                        continue;
                    };
                    let Err(position) = generator_position(&sgs, &sg, &sorted, budget)? else {
                        continue;
                    };
                    let word = budget.schreier_word(&words, wp, gi, wx, &correction)?;
                    budget.nodes(1)?;
                    budget.slots(sorted.len() - position + 1)?;
                    sorted.insert(position, sgs.len());
                    sgs.push(sg);
                    words.push(word);
                    changed = true;
                    break 'levels;
                }
            }
        }
        if !changed {
            return Ok(BsgsBuild {
                base,
                strong_generators: sgs,
                strong_generator_words: words,
                level_orbits: orbits,
            });
        }
    }
}

impl PermutationGroup {
    /// Deterministic construction with cumulative admission before temporary growth.
    /// The returned order is a claim until its certificate independently verifies.
    ///
    /// # Errors
    /// Degree mismatch, resource refusal, or u128 order overflow.
    pub fn from_generators_admitted(
        gens: Vec<Permutation>,
        degree: usize,
        budget: &mut GroupBudget,
    ) -> Result<Self, GroupBuildError> {
        budget.degree(degree)?;
        budget.nodes(gens.len())?;
        for g in &gens {
            budget.tick(1)?;
            if g.len() != degree {
                return Err(GroupBuildError::DegreeMismatch);
            }
        }
        let b = build(&gens, degree, budget)?;
        let mut order = 1_u128;
        for orbit in &b.level_orbits {
            budget.tick(1)?;
            order = order
                .checked_mul(orbit.len() as u128)
                .ok_or(GroupBuildError::OrderOverflow)?;
        }
        let mut originals = Vec::new();
        for g in &gens {
            originals.push(budget.clone_perm(g)?);
        }
        let order_certificate = OrderCertificate {
            degree,
            original_generators: originals,
            base: b.base,
            strong_generators: b.strong_generators,
            strong_generator_words: b.strong_generator_words,
            transversals: b.level_orbits,
            claimed_order: order,
        };
        Ok(Self {
            degree,
            generators: gens,
            order_certificate,
        })
    }
}

/// Membership checking relative to an independently verified order certificate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MembershipCheckError {
    /// Resource admission refused checking.
    Limit(GroupLimit),
    /// The relative membership obligation failed.
    Invalid(super::MembershipFailure),
}
impl From<GroupLimit> for MembershipCheckError {
    fn from(v: GroupLimit) -> Self {
        Self::Limit(v)
    }
}
impl From<super::MembershipFailure> for MembershipCheckError {
    fn from(v: super::MembershipFailure) -> Self {
        Self::Invalid(v)
    }
}
/// Orbit/stabilizer checking refusal or mathematical rejection.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OrbitCheckError {
    /// Resource admission refused checking.
    Limit(GroupLimit),
    /// An orbit/stabilizer obligation failed.
    Invalid(super::OrbitStabilizerFailure),
}
impl From<GroupLimit> for OrbitCheckError {
    fn from(v: GroupLimit) -> Self {
        Self::Limit(v)
    }
}
impl From<super::OrbitStabilizerFailure> for OrbitCheckError {
    fn from(v: super::OrbitStabilizerFailure) -> Self {
        Self::Invalid(v)
    }
}

pub(super) fn trace(
    p: &Permutation,
    base: &[usize],
    orbits: &[BTreeMap<usize, Word>],
    gens: &[Permutation],
    n: usize,
    budget: &mut GroupBudget,
) -> Result<super::SiftOutcome, GroupLimit> {
    let mut current = budget.clone_perm(p)?;
    let mut factorization = Vec::new();
    budget.nodes(1)?;
    for i in 0..base.len() {
        budget.tick(1)?;
        let x = current.apply(base[i]).expect("valid native base");
        let Some(word) = orbits[i].get(&x) else {
            return Ok(super::SiftOutcome::Failure {
                level: i,
                prefix_factorization: factorization,
                residual_point: x,
            });
        };
        budget.slots(word.len())?;
        factorization.extend_from_slice(word);
        let t = budget
            .product(gens, word, n)?
            .expect("valid native transversal");
        let inv = budget.inverse(&t)?;
        current = budget.compose(&inv, &current)?;
    }
    Ok(if budget.identity_test(&current, n)? {
        super::SiftOutcome::Success { factorization }
    } else {
        super::SiftOutcome::Failure {
            level: base.len(),
            prefix_factorization: factorization,
            residual_point: usize::MAX,
        }
    })
}

impl GroupBudget {
    pub(super) fn clone_order(
        &mut self,
        c: &OrderCertificate,
    ) -> Result<OrderCertificate, GroupLimit> {
        self.nodes(
            c.original_generators
                .len()
                .saturating_add(c.strong_generators.len())
                .saturating_add(c.base.len())
                .saturating_add(c.strong_generator_words.len())
                .saturating_add(c.transversals.len()),
        )?;
        for p in c.original_generators.iter().chain(&c.strong_generators) {
            self.charge(p.len().max(1) as u64, p.len() as u64, 0, 0)?;
        }
        self.slots(c.base.len())?;
        for w in &c.strong_generator_words {
            self.slots(w.len())?;
        }
        for t in &c.transversals {
            self.nodes(t.len())?;
            for w in t.values() {
                self.slots(w.len())?;
            }
        }
        Ok(c.clone())
    }
}
impl PermutationGroup {
    /// Produce a relative membership receipt with temporary work admitted.
    /// Verify the group's order certificate first, then independently verify
    /// this receipt with `MembershipCertificate::verify_admitted`.
    ///
    /// # Errors
    /// Returns the exhausted resource dimension without a mathematical claim.
    pub fn contains_admitted(
        &self,
        p: &Permutation,
        budget: &mut GroupBudget,
    ) -> Result<super::MembershipCertificate, GroupLimit> {
        use super::MembershipCertificate as C;
        budget.degree(self.degree)?;
        budget.tick(1)?;
        if p.len() != self.degree {
            return Ok(C::DegreeMismatch {
                subject_degree: p.len(),
                group_degree: self.degree,
            });
        }
        let c = &self.order_certificate;
        let result = trace(
            p,
            &c.base,
            &c.transversals,
            &c.strong_generators,
            self.degree,
            budget,
        )?;
        let subject = budget.clone_perm(p)?;
        Ok(match result {
            super::SiftOutcome::Success { factorization } => C::Member {
                subject,
                factorization,
            },
            super::SiftOutcome::Failure {
                level,
                prefix_factorization,
                residual_point,
            } => C::NonMember {
                subject,
                level,
                prefix_factorization,
                residual_point,
            },
        })
    }
    /// Compute an orbit with admitted word/collection growth.
    ///
    /// # Errors
    /// Out-of-range point or resource refusal.
    pub fn orbit_admitted(
        &self,
        point: usize,
        budget: &mut GroupBudget,
    ) -> Result<BTreeSet<usize>, GroupBuildError> {
        super::orbit_closure_admitted(&self.generators, self.degree, point, budget)
    }
    /// Construct the point stabilizer through admitted Schreier generators.
    ///
    /// # Errors
    /// Out-of-range point, resource refusal or subgroup order overflow.
    ///
    /// # Panics
    /// Only if private, construction-maintained group invariants are violated.
    pub fn stabilizer_admitted(
        &self,
        point: usize,
        budget: &mut GroupBudget,
    ) -> Result<Self, GroupBuildError> {
        budget.action_point(self.degree, point)?;
        budget.slots(self.generators.len())?;
        let indices: Vec<usize> = (0..self.generators.len()).collect();
        let orbit = budget.orbit(point, &indices, &self.generators, self.degree)?;
        let mut gens = Vec::new();
        for (&x, wx) in &orbit {
            let tx = budget
                .product(&self.generators, wx, self.degree)?
                .expect("native orbit word");
            for g in &self.generators {
                budget.tick(1)?;
                let p = g.apply(x).expect("native orbit point");
                let tp = budget
                    .product(&self.generators, &orbit[&p], self.degree)?
                    .expect("native orbit word");
                let sx = budget.compose(g, &tx)?;
                let inv = budget.inverse(&tp)?;
                gens.push(budget.compose(&inv, &sx)?);
            }
        }
        Self::from_generators_admitted(gens, self.degree, budget)
    }
    /// Produce a point stabilizer and independently replayable relation receipt.
    ///
    /// # Errors
    /// Out-of-range point, resource refusal or subgroup order overflow.
    pub fn orbit_stabilizer_admitted(
        &self,
        point: usize,
        budget: &mut GroupBudget,
    ) -> Result<(Self, super::OrbitStabilizerCertificate), GroupBuildError> {
        let stabilizer = self.stabilizer_admitted(point, budget)?;
        let orbit = self.orbit_admitted(point, budget)?;
        let certificate = super::OrbitStabilizerCertificate {
            point,
            orbit,
            group_order: budget.clone_order(&self.order_certificate)?,
            stabilizer_order: budget.clone_order(&stabilizer.order_certificate)?,
        };
        Ok((stabilizer, certificate))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn generators(n: usize) -> Vec<Permutation> {
        if n < 2 {
            return vec![];
        }
        vec![
            Permutation::from_cycles(&[(0..n).collect()], n).unwrap(),
            Permutation::from_cycles(&[vec![0, 1]], n).unwrap(),
        ]
    }
    #[test]
    fn valid_groups_and_queries_preserve_native_results() {
        for n in [0, 1, 3, 4, 8] {
            let mut budget = GroupBudget::new(GroupLimits::default());
            let g = PermutationGroup::from_generators_admitted(generators(n), n, &mut budget)
                .unwrap_or_else(|e| panic!("degree {n}: {e:?}; usage {:?}", budget.usage()));
            let expected = (1..=n as u128).product::<u128>();
            assert_eq!(g.order(), expected);
            g.order_certificate().verify_admitted(&mut budget).unwrap();
            if n == 8 {
                eprintln!("S8 build plus independent replay: {:?}", budget.usage());
            }
            g.order_certificate().verify().unwrap();
            let p = Permutation::identity(n);
            let member = g.contains_admitted(&p, &mut budget).unwrap();
            member
                .verify_admitted(g.order_certificate(), &mut budget)
                .unwrap();
            assert!(matches!(
                member,
                super::super::MembershipCertificate::Member { .. }
            ));
            if n > 0 && n <= 4 {
                let orbit = g.orbit_admitted(0, &mut budget).unwrap();
                assert_eq!(Some(orbit), g.orbit(0));
                let (h, c) = g.orbit_stabilizer_admitted(0, &mut budget).unwrap();
                assert_eq!(h.order() * (c.orbit.len() as u128), g.order());
                c.verify_admitted(&mut budget).unwrap();
                c.verify().unwrap();
            }
            assert!(budget.usage().work > 0);
        }
        let n = 3;
        let mut budget = GroupBudget::new(GroupLimits::default());
        let g = PermutationGroup::from_generators_admitted(
            vec![Permutation::from_cycles(&[vec![0, 1, 2]], n).unwrap()],
            n,
            &mut budget,
        )
        .unwrap();
        g.order_certificate().verify_admitted(&mut budget).unwrap();
        let subject = Permutation::from_cycles(&[vec![0, 1]], n).unwrap();
        let receipt = g.contains_admitted(&subject, &mut budget).unwrap();
        assert!(matches!(
            receipt,
            super::super::MembershipCertificate::NonMember { .. }
        ));
        receipt
            .verify_admitted(g.order_certificate(), &mut budget)
            .unwrap();
    }
    #[test]
    fn degree_admission_precedes_target_allocation() {
        let mut b = GroupBudget::new(GroupLimits {
            max_degree: 2,
            ..GroupLimits::default()
        });
        assert_eq!(
            PermutationGroup::from_generators_admitted(generators(3), 3, &mut b).unwrap_err(),
            GroupBuildError::Limit(GroupLimit::Degree)
        );
        assert_eq!(b.usage(), GroupUsage::default());
        assert_eq!(
            GroupBudget::unbounded().degree(usize::MAX),
            Err(GroupLimit::AddressSpace)
        );
    }
    #[test]
    fn work_admission_is_cumulative_and_checks_complete_chain_phase() {
        let mut b = GroupBudget::new(GroupLimits {
            max_work: 0,
            ..GroupLimits::default()
        });
        assert_eq!(
            PermutationGroup::from_generators_admitted(generators(3), 3, &mut b).unwrap_err(),
            GroupBuildError::Limit(GroupLimit::Work)
        );
        let g = PermutationGroup::from_generators(generators(3), 3).unwrap();
        let c = g.order_certificate();
        let mut local = GroupBudget::new(GroupLimits::default());
        c.verify_local_admitted(&mut local).unwrap();
        let limit = local.usage().work + c.base.len() as u64;
        let mut low = GroupBudget::new(GroupLimits {
            max_work: limit,
            ..GroupLimits::default()
        });
        assert_eq!(
            c.verify_admitted(&mut low),
            Err(GroupCheckError::Limit(GroupLimit::Work))
        );
        let before = low.usage();
        assert!(low.charge(limit, 0, 0, 0).is_err());
        assert_eq!(low.usage(), before);
        assert!(c.verify_admitted(&mut low).is_err());
        c.verify_admitted(&mut GroupBudget::new(GroupLimits::default()))
            .unwrap();
    }
    #[test]
    fn image_admission_is_atomic_before_copying() {
        let mut b = GroupBudget::new(GroupLimits {
            max_images: 0,
            ..GroupLimits::default()
        });
        let before = b.usage();
        assert_eq!(b.charge(1, 1, 0, 0), Err(GroupLimit::Images));
        assert_eq!(b.usage(), before);
        assert_eq!(
            PermutationGroup::from_generators_admitted(generators(3), 3, &mut b).unwrap_err(),
            GroupBuildError::Limit(GroupLimit::Images)
        );
    }
    #[test]
    fn word_admission_is_atomic_before_expansion() {
        let mut b = GroupBudget::new(GroupLimits {
            max_word_codes: 0,
            ..GroupLimits::default()
        });
        let before = b.usage();
        assert_eq!(b.charge(1, 0, 1, 0), Err(GroupLimit::WordCodes));
        assert_eq!(b.usage(), before);
        assert_eq!(
            PermutationGroup::from_generators_admitted(generators(3), 3, &mut b).unwrap_err(),
            GroupBuildError::Limit(GroupLimit::WordCodes)
        );
    }
    #[test]
    fn node_admission_is_atomic_before_growth() {
        let mut b = GroupBudget::new(GroupLimits {
            max_nodes: 0,
            ..GroupLimits::default()
        });
        let before = b.usage();
        assert_eq!(b.charge(1, 0, 0, 1), Err(GroupLimit::Nodes));
        assert_eq!(b.usage(), before);
        assert_eq!(
            PermutationGroup::from_generators_admitted(generators(3), 3, &mut b).unwrap_err(),
            GroupBuildError::Limit(GroupLimit::Nodes)
        );
    }
    #[test]
    fn target_storage_headroom_is_independent_of_profile() {
        assert!(storage_addressable(0, 0, 0));
        assert!(!storage_addressable(u64::MAX, 0, 0));
        assert!(!storage_addressable(0, u64::MAX, 0));
        assert!(!storage_addressable(0, 0, u64::MAX));
        assert_eq!(
            GroupBudget::unbounded().charge(0, u64::MAX, 0, 0),
            Err(GroupLimit::AddressSpace)
        );
    }
    #[test]
    fn signed_codes_are_total_scalar_round_trips() {
        for code in [0, -1, 1, -2, i64::MAX, i64::MIN] {
            assert_eq!(invert_code(invert_code(code)), code);
        }
        for index in [0, 1, 17] {
            for inverse in [false, true] {
                assert_eq!(decode(encode(index, inverse)), Some((index, inverse)));
                assert_eq!(
                    decode(invert_code(encode(index, inverse))),
                    Some((index, !inverse))
                );
            }
        }
        if let Ok(index) = usize::try_from(i64::MAX) {
            assert_eq!(decode(encode(index, true)), Some((index, true)));
        }
    }
    #[test]
    fn reduced_origin_words_preserve_native_group_products() {
        let g = PermutationGroup::from_generators(generators(3), 3).unwrap();
        let c = g.order_certificate();
        let mut b = GroupBudget::new(GroupLimits::default());
        let cancelled = b
            .schreier_word(&c.strong_generator_words, &[0], 0, &[], &[])
            .unwrap();
        assert!(cancelled.is_empty());
        let representative = c.transversals[0].values().last().unwrap();
        assert!(!representative.is_empty());
        let word = b
            .schreier_word(
                &c.strong_generator_words,
                representative,
                0,
                representative,
                representative,
            )
            .unwrap();
        let actual = b
            .signed_product(&c.original_generators, &word, 3)
            .unwrap()
            .unwrap();
        let t = b
            .product(&c.strong_generators, representative, 3)
            .unwrap()
            .unwrap();
        let expected = t
            .inverse()
            .compose(&t.inverse())
            .unwrap()
            .compose(&c.strong_generators[0])
            .unwrap()
            .compose(&t)
            .unwrap();
        assert_eq!(actual, expected);
    }
    #[test]
    fn generator_index_matches_permutation_equality() {
        let g = PermutationGroup::from_generators(generators(3), 3).unwrap();
        let gens = &g.order_certificate().strong_generators;
        let mut sorted = Vec::new();
        let mut b = GroupBudget::new(GroupLimits::default());
        for (i, p) in gens.iter().enumerate() {
            if let Err(position) = generator_position(gens, p, &sorted, &mut b).unwrap() {
                sorted.insert(position, i);
            }
        }
        for p in gens {
            let position = generator_position(gens, p, &sorted, &mut b)
                .unwrap()
                .unwrap();
            assert_eq!(gens[sorted[position]], *p);
        }
        let subgroup =
            PermutationGroup::from_generators(vec![generators(3)[0].clone()], 3).unwrap();
        let transposition = &generators(3)[1];
        assert!(
            generator_position(subgroup.generators(), transposition, &[0], &mut b)
                .unwrap()
                .is_err()
        );
    }
    #[test]
    fn invalid_action_and_point_inputs_decline_without_receipts() {
        let mut b = GroupBudget::new(GroupLimits::default());
        assert_eq!(
            PermutationGroup::from_generators_admitted(generators(3), 4, &mut b).unwrap_err(),
            GroupBuildError::DegreeMismatch
        );
        let g = PermutationGroup::from_generators(generators(3), 3).unwrap();
        assert_eq!(
            g.orbit_admitted(3, &mut b),
            Err(GroupBuildError::PointOutOfRange)
        );
        assert_eq!(
            g.stabilizer_admitted(3, &mut b).unwrap_err(),
            GroupBuildError::PointOutOfRange
        );
    }
}
