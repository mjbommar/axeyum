//! Deterministic Todd–Coxeter enumeration with cumulative work/storage admission.
use super::{PresentationAdmissionError as Error, Relator};
use crate::permgroup::{GroupBudget, GroupLimit, decode};
use std::collections::VecDeque;

pub(super) fn columns(
    num_generators: usize,
    relators: &[Relator],
    budget: &mut GroupBudget,
) -> Result<Vec<Vec<usize>>, Error> {
    num_generators.checked_mul(2).ok_or(Error::ColumnOverflow)?;
    budget.nodes(relators.len().checked_add(1).ok_or(GroupLimit::Nodes)?)?;
    let mut result = Vec::with_capacity(relators.len());
    for relation in relators {
        budget.slots(relation.len())?;
        let mut converted = Vec::with_capacity(relation.len());
        for &code in relation {
            budget.tick(1)?;
            let (index, inverse) = decode(code).ok_or(Error::InvalidRelation)?;
            if index >= num_generators {
                return Err(Error::InvalidRelation);
            }
            converted.push(
                index
                    .checked_mul(2)
                    .and_then(|n| n.checked_add(usize::from(inverse)))
                    .ok_or(Error::ColumnOverflow)?,
            );
        }
        result.push(converted);
    }
    Ok(result)
}
enum Scan {
    Closed,
    Coincidence(usize, usize),
}
enum Gap {
    Closed,
    Added,
    Bound,
}
struct Engine<'a> {
    table: Vec<Vec<Option<usize>>>,
    redirect: Vec<usize>,
    alive: Vec<bool>,
    num_cols: usize,
    bound: usize,
    budget: &'a mut GroupBudget,
}
impl<'a> Engine<'a> {
    fn new(num_cols: usize, bound: usize, budget: &'a mut GroupBudget) -> Result<Self, Error> {
        budget.nodes(3)?;
        let mut engine = Self {
            table: Vec::new(),
            redirect: Vec::new(),
            alive: Vec::new(),
            num_cols,
            bound,
            budget,
        };
        engine.new_row()?.ok_or(Error::CosetLimit)?;
        Ok(engine)
    }
    fn new_row(&mut self) -> Result<Option<usize>, Error> {
        self.budget.tick(1)?;
        if self.table.len() >= self.bound {
            return Ok(None);
        }
        // Optional usize cells can occupy two index-sized units. Charge that
        // headroom plus the redirect before allocating any part of this row.
        let words = self
            .num_cols
            .checked_mul(2)
            .and_then(|n| n.checked_add(1))
            .ok_or(GroupLimit::WordCodes)?;
        self.budget.slots(words)?;
        self.budget.nodes(2)?;
        let id = self.table.len();
        self.table.push(vec![None; self.num_cols]);
        self.redirect.push(id);
        self.alive.push(true);
        Ok(Some(id))
    }
    fn root(&mut self, mut point: usize) -> Result<usize, Error> {
        loop {
            self.budget.tick(1)?;
            if self.redirect[point] == point {
                return Ok(point);
            }
            self.redirect[point] = self.redirect[self.redirect[point]];
            point = self.redirect[point];
        }
    }
    fn resolve(&mut self, point: usize, column: usize) -> Result<Option<usize>, Error> {
        let point = self.root(point)?;
        self.budget.tick(1)?;
        match self.table[point][column] {
            Some(next) => Ok(Some(self.root(next)?)),
            None => Ok(None),
        }
    }
    fn scan(&mut self, start: usize, columns: &[usize]) -> Result<Option<Scan>, Error> {
        let (mut p1, mut p2) = (self.root(start)?, self.root(start)?);
        let (mut i1, mut i2) = (0, columns.len());
        loop {
            self.budget.tick(1)?;
            if i1 == i2 {
                return Ok(Some(if p1 == p2 {
                    Scan::Closed
                } else {
                    Scan::Coincidence(p1, p2)
                }));
            }
            if let Some(next) = self.resolve(p1, columns[i1])? {
                p1 = next;
                i1 += 1;
                continue;
            }
            if let Some(previous) = self.resolve(p2, columns[i2 - 1] ^ 1)? {
                p2 = previous;
                i2 -= 1;
                continue;
            }
            let Some(new_id) = self.new_row()? else {
                return Ok(None);
            };
            let col = columns[i1];
            self.table[p1][col] = Some(new_id);
            self.table[new_id][col ^ 1] = Some(p1);
            p1 = new_id;
            i1 += 1;
        }
    }
    fn enqueue(
        &mut self,
        pending: &mut VecDeque<(usize, usize)>,
        pair: (usize, usize),
    ) -> Result<(), Error> {
        self.budget.nodes(1)?;
        self.budget.slots(2)?;
        pending.push_back(pair);
        Ok(())
    }
    fn merge(&mut self, first: usize, second: usize) -> Result<(), Error> {
        self.budget.nodes(1)?;
        let mut pending = VecDeque::new();
        self.enqueue(&mut pending, (first, second))?;
        while let Some((a, b)) = pending.pop_front() {
            self.budget.tick(1)?;
            let (ra, rb) = (self.root(a)?, self.root(b)?);
            if ra == rb {
                continue;
            }
            let (keep, remove) = if ra < rb { (ra, rb) } else { (rb, ra) };
            self.redirect[remove] = keep;
            self.alive[remove] = false;
            for col in 0..self.num_cols {
                self.budget.tick(1)?;
                let Some(x) = self.table[remove][col] else {
                    continue;
                };
                let x = self.root(x)?;
                if let Some(y) = self.table[keep][col] {
                    let y = self.root(y)?;
                    if x != y {
                        self.enqueue(&mut pending, (x, y))?;
                    }
                } else {
                    self.table[keep][col] = Some(x);
                    self.table[x][col ^ 1] = Some(keep);
                }
            }
        }
        Ok(())
    }
    fn close_gap(&mut self) -> Result<Gap, Error> {
        for coset in 0..self.table.len() {
            self.budget.tick(1)?;
            if !self.alive[coset] || self.root(coset)? != coset {
                continue;
            }
            for col in 0..self.num_cols {
                self.budget.tick(1)?;
                if self.resolve(coset, col)?.is_none() {
                    let Some(new_id) = self.new_row()? else {
                        return Ok(Gap::Bound);
                    };
                    self.table[coset][col] = Some(new_id);
                    self.table[new_id][col ^ 1] = Some(coset);
                    return Ok(Gap::Added);
                }
            }
        }
        Ok(Gap::Closed)
    }
    fn compact(&mut self) -> Result<Vec<Vec<usize>>, Error> {
        self.budget.nodes(2)?;
        self.budget.slots(self.table.len())?;
        let mut live = Vec::with_capacity(self.table.len());
        for id in 0..self.table.len() {
            self.budget.tick(1)?;
            if self.alive[id] && self.root(id)? == id {
                live.push(id);
            }
        }
        self.budget.slots(self.table.len())?;
        let mut new_index = vec![usize::MAX; self.table.len()];
        for (index, &old) in live.iter().enumerate() {
            self.budget.tick(1)?;
            new_index[old] = index;
        }
        self.budget
            .nodes(live.len().checked_add(1).ok_or(GroupLimit::Nodes)?)?;
        let mut result = Vec::with_capacity(live.len());
        for &old in &live {
            self.budget.slots(self.num_cols)?;
            let mut row = Vec::with_capacity(self.num_cols);
            for col in 0..self.num_cols {
                let target = self.resolve(old, col)?.ok_or(Error::ConstructionFailed)?;
                if new_index[target] == usize::MAX {
                    return Err(Error::ConstructionFailed);
                }
                row.push(new_index[target]);
            }
            result.push(row);
        }
        Ok(result)
    }
    fn run(mut self, relations: &[Vec<usize>]) -> Result<Option<Vec<Vec<usize>>>, Error> {
        loop {
            self.budget.tick(1)?;
            let before = self.table.len();
            let mut coset = 0;
            while coset < self.table.len() {
                self.budget.tick(1)?;
                if self.alive[coset] && self.root(coset)? == coset {
                    for relation in relations {
                        match self.scan(coset, relation)? {
                            None => return Ok(None),
                            Some(Scan::Closed) => {}
                            Some(Scan::Coincidence(a, b)) => self.merge(a, b)?,
                        }
                    }
                }
                coset += 1;
            }
            if self.table.len() != before {
                continue;
            }
            match self.close_gap()? {
                Gap::Bound => return Ok(None),
                Gap::Added => {}
                Gap::Closed => break,
            }
        }
        Ok(Some(self.compact()?))
    }
}
pub(super) fn enumerate(
    num_generators: usize,
    relators: &[Relator],
    bound: usize,
    budget: &mut GroupBudget,
) -> Result<Option<Vec<Vec<usize>>>, Error> {
    let num_cols = num_generators.checked_mul(2).ok_or(Error::ColumnOverflow)?;
    let relations = columns(num_generators, relators, budget)?;
    budget.tick(1)?;
    if bound == 0 {
        return Ok(None);
    }
    Engine::new(num_cols, bound, budget)?.run(&relations)
}
#[cfg(test)]
pub(super) fn first_row_usage(budget: &mut GroupBudget) -> Result<(), Error> {
    let _engine = Engine::new(2, 1, budget)?;
    Ok(())
}
