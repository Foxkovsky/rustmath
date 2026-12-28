//! Metered scalar operations with a separate definedness mask.
use super::{CertError, Form, Meter, Op, OrderingCell, P, Q, Result, Scalar, SignDomain, restrict};

impl Scalar {
    pub(in crate::real) fn new(p: P, line: &dyn SignDomain) -> Self {
        Self {
            p,
            q: vec![Q::one()],
            valid: vec![true; line.len()],
            form: Form::PLAIN,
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

    pub(super) fn charge_copy(p: &[Q], m: &mut Meter<'_>) -> Result<()> {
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
                form: Form::PLAIN,
            };
        }
        Self {
            p,
            q,
            valid,
            form: Form::PLAIN,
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
        if self.form != Form::PLAIN {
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
        let mut result = self.duplicate(m)?;
        match op {
            Op::Negate if self.form == Form::PLAIN => {
                result.p.iter_mut().for_each(|x| *x = x.neg())
            }
            Op::Negate => result.form = self.form.neg(),
            Op::Abs => result.form = self.form.abs(),
            _ => return Err(CertError::UnsupportedOperator),
        }
        Ok(result)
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

    pub(in crate::real) fn compare(
        &self,
        r: &Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<OrderingCell>> {
        m.pay(line.len(), line.len().saturating_mul(16))?;
        if self.form != Form::PLAIN || r.form != Form::PLAIN {
            return self.compare_powers(r, line, m);
        }
        let cmp = if self.valid.iter().zip(&r.valid).any(|(x, y)| *x && *y) {
            let left = m.product(&self.p, &r.q)?;
            let right = m.product(&r.p, &self.q)?;
            line.signs(&m.combine(&left, &right, true)?, m)?
        } else {
            vec![0; line.len()]
        };
        let a = line.signs(&self.q, m)?;
        let b = line.signs(&r.q, m)?;
        Ok((0..line.len())
            .map(|i| OrderingCell {
                left: self.valid[i] && a[i] != 0,
                right: r.valid[i] && b[i] != 0,
                difference: cmp[i] * a[i] * b[i],
            })
            .collect())
    }
}
