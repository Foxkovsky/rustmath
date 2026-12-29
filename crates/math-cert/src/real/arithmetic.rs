//! Metered access to the existing checker arithmetic. In particular every
//! polynomial product checks degree and work *before* convolution.

use super::{Meter, Result};
use crate::{CertError, ExactRat as Q, poly_q};

pub(super) type P = Vec<Q>;

pub(super) use crate::program::{decimal, rational};

pub(super) fn coefficients(xs: &[String], m: &mut Meter<'_>) -> Result<P> {
    m.coefficients(xs.len())?;
    if xs.last().is_some_and(|s| s == "0") {
        return Err(CertError::NonCanonicalWitness);
    }
    xs.iter().map(|q| rational(q, m)).collect()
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
        Ok(self.value_at(p, q)?.sign_i8())
    }

    pub(super) fn value_at(&mut self, p: &[Q], q: &Q) -> Result<Q> {
        self.pay(p.len().saturating_mul(2), 0)?;
        poly_q::poly_eval(p, q, self.bits())
    }

    pub(super) fn derivative(&mut self, p: &[Q]) -> Result<P> {
        self.coefficients(p.len())?;
        poly_q::poly_deriv(p, self.bits())
    }

    pub(super) fn quotient_numerator(&mut self, p: &[Q], q: &[Q]) -> Result<P> {
        let dp = self.derivative(p)?;
        let dq = self.derivative(q)?;
        let left = self.product(&dp, q)?;
        let right = self.product(p, &dq)?;
        self.combine(&left, &right, true)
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
        let derivative = self.derivative(p)?;
        let gcd = self.gcd(p.to_vec(), derivative)?;
        self.divide(p, &gcd).map(|(q, _)| q)
    }

    pub(super) fn gcd(&mut self, mut a: P, mut d: P) -> Result<P> {
        while !d.is_empty() {
            let r = self.divide(&a, &d)?.1;
            a = d;
            d = r;
        }
        Ok(a)
    }
}

#[derive(Clone, Copy)]
pub(super) enum Interval<'a> {
    Real,
    Positive,
    Open(&'a Q, &'a Q),
}

/// Count distinct roots of a square-free cover.
pub(super) fn root_count(p: &[Q], interval: Interval<'_>, m: &mut Meter<'_>) -> Result<usize> {
    usize::try_from(tarski(p, None, interval, m)?).map_err(|_| CertError::NonCanonicalWitness)
}

/// Signed sum of h over the roots of p. With no h, count roots and
/// require gcd(p,p') = 1. Open interval bounds must not be roots of p.
/// Subtracting a multiple of p from p' h preserves the Cauchy index.
/// The two endpoint variations omit zeros independently.
pub(super) fn tarski(
    p: &[Q],
    h: Option<&[Q]>,
    interval: Interval<'_>,
    m: &mut Meter<'_>,
) -> Result<isize> {
    m.coefficients(p.len())?;
    let (mut a, mut d) = (p.to_vec(), m.derivative(p)?);
    if let Some(h) = h {
        let r = m.divide(h, p)?.1;
        let product = m.product(&d, &r)?;
        d = m.divide(&product, p)?.1;
    }
    let mut total = 0isize;
    let mut prev = [0, 0];
    loop {
        let high = a.last().ok_or(CertError::NonCanonicalWitness)?.sign_i8();
        let pair = match interval {
            Interval::Open(lo, hi) => [m.eval(&a, lo)?, m.eval(&a, hi)?],
            Interval::Real => [
                if a.len().is_multiple_of(2) {
                    -high
                } else {
                    high
                },
                high,
            ],
            // At 0+ the first nonzero coefficient fixes the sign, including
            // when zero itself is a root. No finite Cauchy bound is needed.
            Interval::Positive => [a.iter().find(|q| !q.is_zero()).map_or(0, Q::sign_i8), high],
        };
        for ((last, sign), weight) in prev.iter_mut().zip(pair).zip([1, -1]) {
            if *last * sign < 0 {
                total += weight;
            }
            if sign != 0 {
                *last = sign;
            }
        }
        if d.is_empty() {
            if h.is_none() && a.len() != 1 {
                return Err(CertError::NonCanonicalWitness);
            }
            return Ok(total);
        }
        let r = m.divide(&a, &d)?.1;
        a = d;
        // Only positive rescaling preserves variations.
        d = if let Some(c) = r.last() {
            let k = Q::one().neg().checked_div(&c.abs(), m.bits())?;
            m.coefficients(r.len())?;
            poly_q::poly_scale(&k, &r, m.bits())?
        } else {
            vec![]
        };
    }
}

/// Reduce only after recording the original denominator and all source masks.
pub(super) fn reduce(p: &[Q], q: &[Q], m: &mut Meter<'_>) -> Result<(P, P)> {
    reduce_with_gcd(p, q, m).map(|(n, d, _)| (n, d))
}

pub(super) fn reduce_with_gcd(p: &[Q], q: &[Q], m: &mut Meter<'_>) -> Result<(P, P, P)> {
    m.coefficients(p.len())?;
    m.coefficients(q.len())?;
    let g = m.gcd(p.to_vec(), q.to_vec())?;
    let (a, r) = m.divide(p, &g)?;
    let (d, s) = m.divide(q, &g)?;
    if !r.is_empty() || !s.is_empty() {
        return Err(CertError::CompletenessUnproved);
    }
    let scale = Q::one().checked_div(d.last().ok_or(CertError::NonCanonicalWitness)?, m.bits())?;
    m.coefficients(a.len())?;
    m.coefficients(d.len())?;
    Ok((
        poly_q::poly_scale(&scale, &a, m.bits())?,
        poly_q::poly_scale(&scale, &d, m.bits())?,
        g,
    ))
}
