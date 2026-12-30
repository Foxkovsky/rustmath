//! Exact arithmetic and alignment of positive quadratic irrational bases.
use super::super::{CertError, Meter, Q, Result, SignDomain};
use malachite_base::num::arithmetic::traits::Gcd;

pub(super) fn reduced_q(num: i64, den: i64, bits: u64) -> Result<Q> {
    let g = i64::try_from(num.unsigned_abs().gcd(den.unsigned_abs())).unwrap_or(1);
    Q::from_pair(num / g, den / g, bits)
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::real) struct QuadBase {
    pub(in crate::real::expression) a: Q,
    pub(in crate::real::expression) b: Q,
    pub(in crate::real::expression) d: i64,
}

impl QuadBase {
    pub(super) fn sign_q(a: &Q, b: &Q, d: i64, bits: u64) -> Result<i8> {
        let (sa, sb) = (a.sign_i8(), b.sign_i8());
        if sb == 0 {
            return Ok(sa);
        }
        if sa == 0 || sa == sb {
            return Ok(sb);
        }
        let dq = Q::from_pair(d, 1, bits)?;
        let lhs = a.checked_mul(a, bits)?;
        let rhs = b.checked_mul(b, bits)?.checked_mul(&dq, bits)?;
        Ok(if lhs > rhs { sa } else { sb })
    }

    pub(super) fn mul_elem(
        (a1, b1): (&Q, &Q),
        (a2, b2): (&Q, &Q),
        d: i64,
        bits: u64,
    ) -> Result<(Q, Q)> {
        let dq = Q::from_pair(d, 1, bits)?;
        let na = a1
            .checked_mul(a2, bits)?
            .checked_add(&b1.checked_mul(b2, bits)?.checked_mul(&dq, bits)?, bits)?;
        let nb = a1
            .checked_mul(b2, bits)?
            .checked_add(&b1.checked_mul(a2, bits)?, bits)?;
        Ok((na, nb))
    }

    fn quotient(numerator: (&Q, &Q), divisor: &Self, bits: u64) -> Result<Self> {
        let Self { a, b, d } = divisor;
        let dq = Q::from_pair(*d, 1, bits)?;
        let norm = a
            .checked_mul(a, bits)?
            .checked_sub(&b.checked_mul(b, bits)?.checked_mul(&dq, bits)?, bits)?;
        if norm.is_zero() {
            return Err(CertError::NonCanonicalWitness);
        }
        let (u, v) = Self::mul_elem(numerator, (a, &b.neg()), *d, bits)?;
        Ok(Self {
            a: u.checked_div(&norm, bits)?,
            b: v.checked_div(&norm, bits)?,
            d: *d,
        })
    }

    pub(super) fn inv(&self, bits: u64) -> Result<Self> {
        Self::quotient((&Q::one(), &Q::zero()), self, bits)
    }

    pub(in crate::real::expression) fn pow_int(&self, k: i64, m: &mut Meter<'_>) -> Result<(Q, Q)> {
        let bits = m.bits();
        if k == 0 {
            return Ok((Q::one(), Q::zero()));
        }
        m.pay(1, 32)?;
        let base = if k < 0 { self.inv(bits)? } else { self.clone() };
        let mut acc = (base.a.clone(), base.b.clone());
        for _ in 1..k.unsigned_abs() {
            m.pay(4, 32)?;
            acc = Self::mul_elem((&acc.0, &acc.1), (&base.a, &base.b), self.d, bits)?;
        }
        Ok(acc)
    }

    pub(in crate::real::expression) fn align_bases(
        &self,
        other: &Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<(Self, i64, i64)>> {
        if self.d != other.d {
            return Ok(None);
        }
        if self == other {
            return Ok(Some((self.clone(), 1, 1)));
        }
        // A claimed p/q dictates every division. Reversing the steps from
        // equal residuals at (1,1) proves both powers of the same generator.
        let bits = m.bits();
        'scale: for ratio in line.scales() {
            m.pay(1, 0)?;
            let (p, q) = ratio.exponent()?;
            let q = i64::from(q);
            if p <= 0 || p == q {
                continue;
            }
            let (mut i, mut j) = (p, q);
            let (mut x, mut y) = (self.clone(), other.clone());
            while i != j {
                if i < j {
                    core::mem::swap(&mut i, &mut j);
                    core::mem::swap(&mut x, &mut y);
                }
                m.pay(16, 96)?;
                x = Self::quotient((&x.a, &x.b), &y, bits)?;
                i -= j;
                if Self::sign_q(&x.a.checked_sub(&Q::one(), bits)?, &x.b, self.d, bits)? <= 0 {
                    continue 'scale;
                }
            }
            if i == 1 && x == y {
                return Ok(Some((x, p, q)));
            }
        }
        Ok(None)
    }

    pub(super) fn eval_poly(&self, poly: &[Q], x: (&Q, &Q), m: &mut Meter<'_>) -> Result<(Q, Q)> {
        let bits = m.bits();
        let mut acc = (Q::zero(), Q::zero());
        for c in poly.iter().rev() {
            m.pay(4, 32)?;
            acc = Self::mul_elem((&acc.0, &acc.1), x, self.d, bits)?;
            acc.0 = acc.0.checked_add(c, bits)?;
        }
        Ok(acc)
    }
}
