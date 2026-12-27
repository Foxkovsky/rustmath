//! Metered access to the existing checker arithmetic. In particular every
//! polynomial product checks degree and work *before* convolution.

use super::{Meter, Result};
use crate::{CertError, ExactRat as Q, poly_q};

pub(super) type P = Vec<Q>;

pub(super) fn rational(text: &str, m: &mut Meter<'_>) -> Result<Q> {
    m.pay(text.len(), text.len().saturating_mul(4))?;
    if text.len() as u64 > m.bits().saturating_add(4) {
        return Err(CertError::BudgetExceeded("coefficient"));
    }
    let (a, d) = text.split_once('/').unwrap_or((text, "1"));
    let q = Q::from_decimal_pair(a, d, m.bits())?;
    if q.canonical() != text {
        return Err(CertError::NonCanonicalRational);
    }
    Ok(q)
}

pub(super) fn decimal(text: &str, m: &mut Meter<'_>) -> Result<Q> {
    m.pay(text.len(), text.len().saturating_mul(8))?;
    if text.len() as u64 > m.bits().saturating_add(3) {
        return Err(CertError::BudgetExceeded("literal"));
    }
    let (whole, frac) = text.split_once('.').unwrap_or((text, ""));
    if whole.is_empty()
        || (whole.starts_with('0') && whole.len() > 1)
        || text.ends_with('.')
        || frac.ends_with('0')
        || !whole
            .bytes()
            .chain(frac.bytes())
            .all(|c| c.is_ascii_digit())
    {
        return Err(CertError::NonCanonicalRational);
    }
    if frac.is_empty() {
        return rational(whole, m);
    }
    let digits = format!("{whole}{frac}");
    let n = digits.trim_start_matches('0');
    let numerator = rational(n, m)?;
    let denominator = rational(&format!("1{}", "0".repeat(frac.len())), m)?;
    numerator.checked_div(&denominator, m.bits())
}

pub(super) fn polynomial(xs: &[String], m: &mut Meter<'_>) -> Result<P> {
    m.coefficients(xs.len())?;
    if xs.last().is_none_or(|s| s != "1") {
        return Err(CertError::NonCanonicalWitness);
    }
    xs.iter().map(|x| rational(x, m)).collect()
}

pub(super) fn constant(q: Q) -> P {
    if q.is_zero() { vec![] } else { vec![q] }
}

impl Meter<'_> {
    pub(super) fn coefficients(&mut self, n: usize) -> Result<()> {
        if n > self.limit.arithmetic.max_degree.saturating_add(1) {
            return Err(CertError::BudgetExceeded("polynomial_degree"));
        }
        self.pay(n, n.saturating_mul(size_of::<Q>()))
    }

    pub(super) fn eval(&mut self, p: &[Q], q: &Q) -> Result<i8> {
        self.pay(p.len().saturating_mul(2), 0)?;
        Ok(poly_q::poly_eval(p, q, self.bits())?.sign_i8())
    }

    pub(super) fn derivative(&mut self, p: &[Q]) -> Result<P> {
        self.coefficients(p.len())?;
        poly_q::poly_deriv(p, self.bits())
    }

    pub(super) fn combine(&mut self, a: &[Q], b: &[Q], minus: bool) -> Result<P> {
        self.coefficients(a.len().max(b.len()))?;
        if minus {
            poly_q::poly_sub(a, b, self.bits())
        } else {
            poly_q::poly_add(a, b, self.bits())
        }
    }

    pub(super) fn product(&mut self, a: &[Q], b: &[Q]) -> Result<P> {
        if a.is_empty() || b.is_empty() {
            return Ok(vec![]);
        }
        self.coefficients(a.len().saturating_add(b.len() - 1))?;
        self.pay(a.len().saturating_mul(b.len()), 0)?;
        poly_q::poly_mul(a, b, &self.limit.arithmetic)
    }

    pub(super) fn power(&mut self, p: &[Q], mut n: u32) -> Result<P> {
        if n > self.limit.arithmetic.max_exponent {
            return Err(CertError::BudgetExceeded("exponent"));
        }
        self.coefficients(p.len())?;
        let mut acc = vec![Q::one()];
        let mut term = p.to_vec();
        while n > 0 {
            if n & 1 != 0 {
                acc = self.product(&acc, &term)?;
            }
            n >>= 1;
            if n != 0 {
                term = self.product(&term, &term)?;
            }
        }
        Ok(acc)
    }

    /// Divide by successively cancelling leading coefficients. Degrees
    /// strictly decrease. All arithmetic goes through ExactRat.
    pub(super) fn divide(&mut self, a: &[Q], b: &[Q]) -> Result<(P, P)> {
        let d = b
            .last()
            .filter(|x| !x.is_zero())
            .ok_or(CertError::NonCanonicalWitness)?;
        self.coefficients(a.len())?;
        let mut r = a.to_vec();
        let size = a.len().saturating_sub(b.len() - 1);
        self.coefficients(size)?;
        let mut q = vec![Q::zero(); size];
        while r.len() >= b.len() {
            let shift = r.len() - b.len();
            self.pay(b.len().saturating_mul(2), 0)?;
            let k = r
                .last()
                .ok_or(CertError::NonCanonicalWitness)?
                .checked_div(d, self.bits())?;
            for (slot, c) in r[shift..].iter_mut().zip(b) {
                *slot = slot.checked_sub(&c.checked_mul(&k, self.bits())?, self.bits())?;
            }
            q[shift] = k;
            r = poly_q::trim_zeros(r);
        }
        Ok((poly_q::trim_zeros(q), r))
    }

    pub(super) fn divides(&mut self, p: &[Q], divisor: &[Q]) -> Result<()> {
        if self.divide(p, divisor)?.1.is_empty() {
            Ok(())
        } else {
            Err(CertError::CompletenessUnproved)
        }
    }

    pub(super) fn square_free(&mut self, p: &[Q]) -> Result<P> {
        self.coefficients(p.len())?;
        let mut a = p.to_vec();
        let mut d = poly_q::poly_deriv(p, self.bits())?;
        while !d.is_empty() {
            let r = self.divide(&a, &d)?.1;
            a = d;
            d = r;
        }
        self.divide(p, &a).map(|(q, _)| q)
    }
}

/// Count distinct roots of a square-free polynomial on the whole real line.
/// Sign variation at infinity depends only on the leading term.
pub(super) fn root_count(p: &[Q], m: &mut Meter<'_>) -> Result<usize> {
    m.coefficients(p.len())?;
    let (mut a, mut d) = (p.to_vec(), poly_q::poly_deriv(p, m.bits())?);
    let mut left = 0usize;
    let mut right = 0usize;
    let mut prev = (0, 0);
    loop {
        let high = a.last().ok_or(CertError::NonCanonicalWitness)?.sign_i8();
        let low = if a.len() % 2 == 0 { -high } else { high };
        left += usize::from(low * prev.0 < 0);
        right += usize::from(high * prev.1 < 0);
        prev = (low, high);
        if d.is_empty() {
            if a.len() != 1 {
                return Err(CertError::NonCanonicalWitness);
            }
            return left
                .checked_sub(right)
                .ok_or(CertError::NonCanonicalWitness);
        }
        let r = m.divide(&a, &d)?.1;
        a = d;
        d = if let Some(c) = r.last() {
            let k = Q::one().neg().checked_div(&c.abs(), m.bits())?;
            m.coefficients(r.len())?;
            poly_q::poly_scale(&k, &r, m.bits())?
        } else {
            vec![]
        };
    }
}
