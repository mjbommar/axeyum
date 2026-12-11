//! Decimal boundary conversion using the same request allowance as root analysis.
use super::{Arithmetic, Budget, Error};
use axeyum_arith::big::{BigInt, BigRational, Zero};

impl Budget {
    /// Parse an optional minus sign followed by ASCII decimal digits.
    /// Admission precedes the digit scan and arbitrary-precision allocation.
    /// Four bits per digit is a conservative input bound, including leading zeros.
    ///
    /// # Errors
    /// Returns resource refusal or `Error::Arithmetic` for invalid decimal syntax.
    pub fn parse_integer_decimal(&mut self, text: &str) -> Result<BigInt, Error> {
        let digits = text.strip_prefix('-').unwrap_or(text);
        let length = u64::try_from(digits.len()).map_err(|_| Error::AddressSpace)?;
        let bits = length.checked_mul(4).ok_or(Error::Precision)?;
        let mut arithmetic = Arithmetic::admitted(self);
        arithmetic.value(bits, 1, true)?;
        if digits.is_empty() || !digits.bytes().all(|byte| byte.is_ascii_digit()) {
            return Err(Error::Arithmetic);
        }
        text.parse().map_err(|_| Error::Arithmetic)
    }

    /// Parse low-degree-first integer coefficients under cumulative admission.
    /// Raw input length is bounded before allocation, including trailing zeros.
    ///
    /// # Errors
    /// Returns degree, addressability, scalar or cumulative resource refusal.
    pub fn parse_polynomial_decimal<S: AsRef<str>>(
        &mut self,
        coefficients: &[S],
    ) -> Result<Vec<BigInt>, Error> {
        if coefficients.is_empty() {
            return Err(Error::Arithmetic);
        }
        if coefficients.len() - 1 > self.limits.degree {
            return Err(Error::Degree);
        }
        Arithmetic::admitted(self).dimensions::<BigInt>(coefficients.len(), true)?;
        coefficients
            .iter()
            .map(|coefficient| self.parse_integer_decimal(coefficient.as_ref()))
            .collect()
    }

    /// Parse and normalize an exact rational, admitting normalization first.
    /// No shared machine-rational pool entry is created by this conversion.
    ///
    /// # Errors
    /// Returns scalar/resource refusal or `Error::Arithmetic` for denominator zero.
    pub fn parse_rational_decimal(
        &mut self,
        numerator: &str,
        denominator: &str,
    ) -> Result<BigRational, Error> {
        let numerator = self.parse_integer_decimal(numerator)?;
        let denominator = self.parse_integer_decimal(denominator)?;
        if denominator.is_zero() {
            return Err(Error::Arithmetic);
        }
        Arithmetic::admitted(self).value(numerator.bits(), denominator.bits(), true)?;
        Ok(BigRational::new(numerator, denominator))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::poly_big::admitted::Limits;

    #[test]
    fn exact_decimal_values_and_rational_normalization() {
        let mut budget = Budget::new(Limits::default());
        assert_eq!(
            budget.parse_integer_decimal("-00017").unwrap(),
            BigInt::from(-17)
        );
        assert_eq!(
            budget.parse_polynomial_decimal(&["-2", "0", "1"]).unwrap(),
            vec![BigInt::from(-2), BigInt::from(0), BigInt::from(1)]
        );
        assert_eq!(
            budget.parse_rational_decimal("-2", "-4").unwrap(),
            BigRational::new(BigInt::from(1), BigInt::from(2))
        );
        for text in ["", "-", "+1", "1.0", " 1"] {
            assert_eq!(budget.parse_integer_decimal(text), Err(Error::Arithmetic));
        }
        assert_eq!(
            budget.parse_rational_decimal("1", "0"),
            Err(Error::Arithmetic)
        );
    }

    #[test]
    fn decimal_resources_precede_conversion_and_are_cumulative() {
        let mut precision = Budget::new(Limits {
            component_bits: 3,
            ..Limits::default()
        });
        assert_eq!(precision.parse_integer_decimal("1"), Err(Error::Precision));
        assert_eq!(precision.usage(), super::super::Usage::default());
        let mut positive = Budget::new(Limits::default());
        positive.parse_integer_decimal("123").unwrap();
        let mut cumulative = Budget::new(Limits {
            work: positive.usage().work,
            ..Limits::default()
        });
        assert_eq!(
            cumulative.parse_integer_decimal("123").unwrap(),
            BigInt::from(123)
        );
        assert_eq!(cumulative.parse_integer_decimal("123"), Err(Error::Work));
        let mut storage = Budget::new(Limits {
            bytes: 0,
            ..Limits::default()
        });
        assert_eq!(storage.parse_integer_decimal("1"), Err(Error::Storage));
    }

    #[test]
    fn polynomial_dimension_and_slots_precede_vector_growth() {
        let mut degree = Budget::new(Limits {
            degree: 1,
            ..Limits::default()
        });
        assert_eq!(
            degree.parse_polynomial_decimal(&["-2", "0", "1"]),
            Err(Error::Degree)
        );
        assert_eq!(degree.usage(), super::super::Usage::default());
        let mut slots = Budget::new(Limits {
            coefficients: 2,
            ..Limits::default()
        });
        assert_eq!(
            slots.parse_polynomial_decimal(&["-2", "0", "1"]),
            Err(Error::Coefficients)
        );
        assert_eq!(slots.usage(), super::super::Usage::default());
        assert!(
            Budget::new(Limits {
                degree: 2,
                coefficients: 3,
                ..Limits::default()
            })
            .parse_polynomial_decimal(&["-2", "0", "1"])
            .is_ok()
        );
    }
}
