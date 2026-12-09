//! Shared source-bound proof recording admission for WASM CNF producers.
use axeyum_cnf::{
    CnfFormula, CnfLit, DratSink, DratStep, ProofSinkError, clause_storage_addressable,
    variable_storage_addressable,
};
fn proof_addressable(steps: usize, clauses: u64, literals: u64) -> bool {
    steps <= isize::MAX as usize / (2 * std::mem::size_of::<DratStep>())
        && clause_storage_addressable(clauses, literals)
}
pub(super) struct ProofBuffer {
    steps: Vec<DratStep>,
    literals: usize,
    bytes: u64,
    max_steps: usize,
    max_literals: usize,
    max_bytes: u64,
    base_clauses: u64,
    base_literals: u64,
    failure: Option<&'static str>,
}
impl ProofBuffer {
    pub(super) fn new(
        f: &CnfFormula,
        max_steps: u32,
        max_literals: u32,
        max_bytes: u32,
    ) -> Result<Self, &'static str> {
        if !variable_storage_addressable(f.variable_count() as u64) {
            return Err("variable_address_space_limit");
        }
        let base_clauses = f.clauses().len() as u64;
        let base_literals = f
            .clauses()
            .iter()
            .try_fold(0_u64, |n, c| n.checked_add(c.lits().len() as u64))
            .ok_or("clause_storage_address_space_limit")?;
        if !clause_storage_addressable(base_clauses, base_literals) {
            return Err("clause_storage_address_space_limit");
        }
        Ok(Self {
            steps: Vec::new(),
            literals: 0,
            bytes: 0,
            max_steps: max_steps as usize,
            max_literals: max_literals as usize,
            max_bytes: u64::from(max_bytes),
            base_clauses,
            base_literals,
            failure: None,
        })
    }
    pub(super) fn steps(&self) -> &[DratStep] {
        &self.steps
    }
    pub(super) fn failure_reason(&self) -> &'static str {
        self.failure.unwrap_or("proof_recording_limit")
    }
    fn record(&mut self, lits: &[CnfLit], delete: bool) -> Result<(), ProofSinkError> {
        let count = self.literals.checked_add(lits.len());
        let bytes = (lits.len() as u64)
            .checked_mul(12)
            .and_then(|n| n.checked_add(4))
            .and_then(|n| n.checked_add(self.bytes));
        let addressable = self.steps.len().checked_add(1).and_then(|steps| {
            let clauses = self.base_clauses.checked_add(steps as u64)?;
            let literals = self.base_literals.checked_add(count? as u64)?;
            Some(proof_addressable(steps, clauses, literals))
        });
        if self.steps.len() >= self.max_steps
            || count.is_none_or(|n| n > self.max_literals)
            || bytes.is_none_or(|n| n > self.max_bytes)
            || addressable != Some(true)
        {
            self.failure = Some(if self.steps.len() >= self.max_steps {
                "proof_step_limit"
            } else if count.is_none_or(|n| n > self.max_literals) {
                "proof_literal_limit"
            } else if bytes.is_none_or(|n| n > self.max_bytes) {
                "proof_byte_limit"
            } else {
                "proof_address_space_limit"
            });
            return Err(ProofSinkError::new(
                std::io::ErrorKind::Other,
                self.failure_reason(),
            ));
        }
        self.failure = None;
        self.literals = count.unwrap();
        self.bytes = bytes.unwrap();
        self.steps.push(if delete {
            DratStep::Delete(lits.to_vec())
        } else {
            DratStep::Add(lits.to_vec())
        });
        Ok(())
    }
}
impl DratSink for ProofBuffer {
    fn add_clause(&mut self, lits: &[CnfLit]) -> Result<(), ProofSinkError> {
        self.record(lits, false)
    }
    fn delete_clause(&mut self, lits: &[CnfLit]) -> Result<(), ProofSinkError> {
        self.record(lits, true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn source() -> (CnfFormula, Vec<CnfLit>) {
        let lits = vec![CnfLit::positive(axeyum_cnf::CnfVar::new(0).unwrap())];
        let mut f = CnfFormula::new(1);
        f.add_clause(axeyum_cnf::CnfClause::new(lits.clone()))
            .unwrap();
        (f, lits)
    }
    #[test]
    fn step_admission_precedes_recording() {
        let (f, lits) = source();
        let mut low = ProofBuffer::new(&f, 0, 10, 1000).unwrap();
        assert!(low.add_clause(&lits).is_err());
        assert_eq!(low.failure_reason(), "proof_step_limit");
        assert!(low.steps().is_empty());
        let mut high = ProofBuffer::new(&f, 1, 10, 1000).unwrap();
        assert!(high.add_clause(&lits).is_ok());
        assert_eq!(high.steps().len(), 1);
    }
    #[test]
    fn literal_admission_precedes_recording() {
        let (f, lits) = source();
        let mut low = ProofBuffer::new(&f, 10, 0, 1000).unwrap();
        assert!(low.add_clause(&lits).is_err());
        assert_eq!(low.failure_reason(), "proof_literal_limit");
        assert!(low.steps().is_empty());
        let mut high = ProofBuffer::new(&f, 10, 1, 1000).unwrap();
        assert!(high.add_clause(&lits).is_ok());
        assert_eq!(high.literals, 1);
    }
    #[test]
    fn byte_admission_precedes_recording() {
        let (f, lits) = source();
        let mut low = ProofBuffer::new(&f, 10, 10, 15).unwrap();
        assert!(low.add_clause(&lits).is_err());
        assert_eq!(low.failure_reason(), "proof_byte_limit");
        assert!(low.steps().is_empty());
        let mut high = ProofBuffer::new(&f, 10, 10, 16).unwrap();
        assert!(high.add_clause(&lits).is_ok());
        assert_eq!(high.bytes, 16);
    }
    #[test]
    fn target_and_existing_source_admission_precede_recording() {
        assert!(ProofBuffer::new(&CnfFormula::new(usize::MAX), 10, 10, 1000).is_err());
        assert!(!proof_addressable(usize::MAX, 0, 0));
        assert!(!proof_addressable(1, u64::MAX, 0));
        assert!(!proof_addressable(1, 0, u64::MAX));
        assert!(proof_addressable(0, 0, 0));
        let (f, lits) = source();
        let mut b = ProofBuffer::new(&f, 10, 10, 1000).unwrap();
        assert_eq!((b.base_clauses, b.base_literals), (1, 1));
        b.base_literals = u64::MAX;
        assert!(b.add_clause(&lits).is_err());
        assert_eq!(b.failure_reason(), "proof_address_space_limit");
        assert!(b.steps().is_empty());
    }
}
