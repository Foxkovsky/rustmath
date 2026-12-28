//! Metered scalar operations with a separate definedness mask.
use super::{CertError, Form, Meter, Op, OrderingCell, P, Q, Result, Scalar, SignDomain, restrict};

impl Scalar {
    pub(in crate::real) fn new(p: P, line: &dyn SignDomain) -> Self {
        Self {
            p,
            q: vec![Q::one()],
            valid: vec![true; line.len()],
            form: Form::Plain,
        }
    }
    pub(in crate::real) fn duplicate(&self, m: &mut Meter<'_>) -> Result<Self> {
        m.pay(self.valid.len(), self.valid.len())?;
        Self::charge_copy(&self.p, m)?;
        Self::charge_copy(&self.q, m)?;
        Ok(self.clone())
    }

    pub(in crate::real) fn numerator_copy(&self, m: &mut Meter<'_>) -> Result<P> {
        Self::charge_copy(&self.p, m)?;
        Ok(self.p.clone())
    }

    fn charge_copy(p: &[Q], m: &mut Meter<'_>) -> Result<()> {
        m.coefficients(p.len())?;
        for q in p {
            let bytes = usize::try_from(q.width().div_ceil(8)).unwrap_or(usize::MAX);
            m.pay(1, bytes.saturating_mul(2))?;
        }
        Ok(())
    }

    pub(in crate::real) fn checked(p: P, q: P, valid: Vec<bool>) -> Self {
        if q.is_empty() || valid.iter().all(|v| !*v) {
            return Self {
                p: vec![],
                q: vec![Q::one()],
                valid: vec![false; valid.len()],
                form: Form::Plain,
            };
        }
        Self {
            p,
            q,
            valid,
            form: Form::Plain,
        }
    }

    /// Differentiate the unreduced pair. All original undefined points
    /// remain excluded, even when both polynomials share a factor.
    pub(in crate::real) fn derivative(self, m: &mut Meter<'_>) -> Result<Self> {
        self.plain()?;
        let numerator = m.quotient_numerator(&self.p, &self.q)?;
        let denominator = m.product(&self.q, &self.q)?;
        Ok(Self::checked(numerator, denominator, self.valid))
    }

    pub(in crate::real) fn at_point(self) -> Result<Option<(P, P)>> {
        self.plain()?;
        match self.valid.as_slice() {
            [true] => Ok(Some((self.p, self.q))),
            [false] => Ok(None),
            _ => Err(CertError::InvalidTargetArity),
        }
    }

    pub(in crate::real) fn plain(&self) -> Result<()> {
        if self.form != Form::Plain {
            return Err(CertError::UnsupportedOperator);
        }
        Ok(())
    }

    pub(in crate::real) fn constant(&self, m: &mut Meter<'_>) -> Result<Q> {
        self.plain()?;
        if self.valid.iter().any(|v| !*v) || self.p.len() > 1 || self.q.len() != 1 {
            return Err(CertError::UnsupportedOperator);
        }
        self.p
            .first()
            .cloned()
            .unwrap_or_else(Q::zero)
            .checked_div(&self.q[0], m.bits())
    }

    pub(in crate::real) fn unary(&self, op: Op, m: &mut Meter<'_>) -> Result<Self> {
        self.plain()?;
        let mut result = self.duplicate(m)?;
        match op {
            Op::Negate => result.p.iter_mut().for_each(|x| *x = x.neg()),
            Op::Sqrt => result.form = Form::Sqrt,
            Op::Abs => result.form = Form::Abs,
            _ => return Err(CertError::UnsupportedOperator),
        }
        Ok(result)
    }

    pub(in crate::real) fn pow(
        &self,
        exponent: &Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        let exponent = exponent.constant(m)?.canonical();
        if exponent == "1/2" {
            return self.unary(Op::Sqrt, m);
        }
        let n = exponent
            .parse::<i64>()
            .map_err(|_| CertError::UnsupportedOperator)?;
        let mut valid = self.valid.clone();
        let n = match self.form {
            Form::Sqrt if n % 2 == 0 => {
                // Check the unsquared radical on every cell, including
                // the boundary and any poles inherited from its operand.
                m.pay(line.len(), line.len())?;
                for (v, sign) in valid.iter_mut().zip(self.signs(line, m)?) {
                    *v = sign.is_some();
                }
                n / 2
            }
            Form::Abs if n % 2 == 0 => n,
            Form::Plain => n,
            _ => return Err(CertError::UnsupportedOperator),
        };
        let magnitude =
            u32::try_from(n.unsigned_abs()).map_err(|_| CertError::BudgetExceeded("exponent"))?;
        if n <= 0 {
            restrict(&mut valid, &line.signs(&self.p, m)?);
        }
        let (p, q) = if n < 0 {
            (&self.q, &self.p)
        } else {
            (&self.p, &self.q)
        };
        Ok(Self::checked(
            m.power(p, magnitude)?,
            m.power(q, magnitude)?,
            valid,
        ))
    }

    pub(in crate::real) fn binary(
        &self,
        op: Op,
        r: &Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        self.plain()?;
        r.plain()?;
        let mut valid = self
            .valid
            .iter()
            .zip(&r.valid)
            .map(|(x, y)| *x && *y)
            .collect::<Vec<_>>();
        let (p, q) = match op {
            // Shared denominators occur frequently after substitution.
            // Retain both masks even when the numerators cancel.
            Op::Add | Op::Subtract if self.q == r.q => {
                let p = m.combine(&self.p, &r.p, op == Op::Subtract)?;
                Self::charge_copy(&self.q, m)?;
                (p, self.q.clone())
            }
            Op::Add | Op::Subtract => {
                let a = m.product(&self.p, &r.q)?;
                let b = m.product(&r.p, &self.q)?;
                (
                    m.combine(&a, &b, op == Op::Subtract)?,
                    m.product(&self.q, &r.q)?,
                )
            }
            Op::Multiply => (m.product(&self.p, &r.p)?, m.product(&self.q, &r.q)?),
            Op::Divide => {
                restrict(&mut valid, &line.signs(&r.p, m)?);
                if self.q == r.q {
                    // Both operands still contribute their original domain.
                    (self.numerator_copy(m)?, r.numerator_copy(m)?)
                } else {
                    (m.product(&self.p, &r.q)?, m.product(&self.q, &r.p)?)
                }
            }
            _ => return Err(CertError::UnsupportedOperator),
        };
        Ok(Self::checked(p, q, valid))
    }

    fn squared(&self, m: &mut Meter<'_>) -> Result<P> {
        let second = if self.form == Form::Sqrt {
            &self.q
        } else {
            &self.p
        };
        m.product(&self.p, second)
    }

    pub(in crate::real) fn signs(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        let p = line.signs(&self.p, m)?;
        let q = line.signs(&self.q, m)?;
        Ok((0..line.len())
            .map(|i| {
                if !self.valid[i] || q[i] == 0 {
                    return None;
                }
                let sign = p[i] * q[i];
                match self.form {
                    Form::Plain => Some(sign),
                    Form::Sqrt => (sign >= 0).then_some(sign),
                    Form::Abs => Some(sign.abs()),
                }
            })
            .collect())
    }

    pub(in crate::real) fn compare(
        &self,
        r: &Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<OrderingCell>> {
        m.pay(line.len(), line.len().saturating_mul(16))?;
        let both_plain = self.form == Form::Plain && r.form == Form::Plain;
        // A value undefined everywhere may carry a canonical zero
        // placeholder. Its difference with the other side has no sign
        // to prove. Still report each side's own domain below.
        let cmp = if self.valid.iter().zip(&r.valid).any(|(x, y)| *x && *y) {
            let (left, right) = if both_plain {
                (m.product(&self.p, &r.q)?, m.product(&r.p, &self.q)?)
            } else {
                let l = self.squared(m)?;
                let h = r.squared(m)?;
                let a = m.product(&r.q, &r.q)?;
                let b = m.product(&self.q, &self.q)?;
                (m.product(&l, &a)?, m.product(&h, &b)?)
            };
            line.signs(&m.combine(&left, &right, true)?, m)?
        } else {
            vec![0; line.len()]
        };
        if both_plain {
            let a = line.signs(&self.q, m)?;
            let b = line.signs(&r.q, m)?;
            return Ok((0..line.len())
                .map(|i| OrderingCell {
                    left: self.valid[i] && a[i] != 0,
                    right: r.valid[i] && b[i] != 0,
                    difference: cmp[i] * a[i] * b[i],
                })
                .collect());
        }
        let lhs = self.signs(line, m)?;
        let rhs = r.signs(line, m)?;
        Ok((0..line.len())
            .map(|i| {
                let difference = match (lhs[i], rhs[i]) {
                    (Some(a), Some(b)) if a == b => a * cmp[i],
                    (Some(a), Some(b)) => (a - b).signum(),
                    _ => 0,
                };
                OrderingCell {
                    left: lhs[i].is_some(),
                    right: rhs[i].is_some(),
                    difference,
                }
            })
            .collect())
    }
}
