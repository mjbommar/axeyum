//! Admitted decimal output conversion for exact numeric values.
use super::{Arithmetic, Budget, Error};
use axeyum_arith::big::{BigInt, BigRational};

impl Budget {
    /// Format an exact integer after admitting conversion work and output storage.
    ///
    /// # Errors
    /// Returns a typed cumulative resource refusal before allocating the string.
    pub fn format_integer_decimal(&mut self, value: &BigInt) -> Result<String, Error> {
        Arithmetic::admitted(self).value(value.bits(), 1, true)?;
        Ok(value.to_string())
    }

    /// Format low-degree-first coefficients, admitting the vector before growth.
    ///
    /// # Errors
    /// Returns degree, addressability, slot or scalar resource refusal.
    pub fn format_polynomial_decimal(
        &mut self,
        coefficients: &[BigInt],
    ) -> Result<Vec<String>, Error> {
        if coefficients.is_empty() {
            return Err(Error::Arithmetic);
        }
        if coefficients.len() - 1 > self.limits.degree {
            return Err(Error::Degree);
        }
        Arithmetic::admitted(self).dimensions::<String>(coefficients.len(), true)?;
        coefficients
            .iter()
            .map(|coefficient| self.format_integer_decimal(coefficient))
            .collect()
    }

    /// Format borrowed exact rational components without narrowing or pool copies.
    ///
    /// # Errors
    /// Returns scalar or cumulative resource refusal before each output allocation.
    pub fn format_rational_decimal(
        &mut self,
        value: &BigRational,
    ) -> Result<(String, String), Error> {
        Ok((
            self.format_integer_decimal(value.numer())?,
            self.format_integer_decimal(value.denom())?,
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::poly_big::admitted::Limits;
    #[test]
    fn decimal_projection_roundtrips_promoted_exact_components() {
        let mut budget = Budget::new(Limits::default());
        let promoted = (BigInt::from(1) << 200_usize) + BigInt::from(1);
        let value = BigRational::new(promoted.clone(), BigInt::from(7));
        let (numerator, denominator) = budget.format_rational_decimal(&value).unwrap();
        assert_eq!(
            budget
                .parse_rational_decimal(&numerator, &denominator)
                .unwrap(),
            value
        );
        let polynomial = vec![promoted, BigInt::from(0), BigInt::from(-1)];
        let output = budget.format_polynomial_decimal(&polynomial).unwrap();
        assert_eq!(
            budget.parse_polynomial_decimal(&output).unwrap(),
            polynomial
        );
    }

    #[test]
    fn decimal_projection_reserves_before_strings_and_vectors() {
        let value = BigInt::from(17);
        let mut precision = Budget::new(Limits {
            component_bits: 4,
            ..Limits::default()
        });
        assert_eq!(
            precision.format_integer_decimal(&value),
            Err(Error::Precision)
        );
        assert_eq!(precision.usage(), super::super::Usage::default());
        let mut storage = Budget::new(Limits {
            bytes: 0,
            ..Limits::default()
        });
        assert_eq!(storage.format_integer_decimal(&value), Err(Error::Storage));
        let mut slots = Budget::new(Limits {
            coefficients: 0,
            ..Limits::default()
        });
        assert_eq!(
            slots.format_polynomial_decimal(std::slice::from_ref(&value)),
            Err(Error::Coefficients)
        );
        assert!(
            Budget::new(Limits::default())
                .format_polynomial_decimal(&[value])
                .is_ok()
        );
    }
}
