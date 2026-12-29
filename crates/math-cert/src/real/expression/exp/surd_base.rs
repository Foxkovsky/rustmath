//! Exact arithmetic and alignment of positive quadratic irrational bases.
use super::super::{CertError, Meter, Q, Result};
use malachite_base::num::arithmetic::traits::Gcd;

pub(super) fn reduced_q(num: i64, den: i64, bits: u64) -> Result<Q> {
    let g = i64::try_from(num.unsigned_abs().gcd(den.unsigned_abs())).unwrap_or(1);
    Q::from_pair(num / g, den / g, bits)
}

const MAX_SURD_RADICAND: i64 = 10_000;
const MAX_ALIGN_P: i64 = 4;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::real) struct QuadBase {
    pub(in crate::real::expression) a: Q,
    pub(in crate::real::expression) b: Q,
    pub(in crate::real::expression) d: i64,
}

pub(super) fn square_free_radicand(r: &Q, bits: u64) -> Result<Option<(Q, i64)>> {
    if r.sign_i8() <= 0 {
        return Ok(None);
    }
    let Ok((num, den)) = r.exponent() else {
        return Ok(None);
    };
    let Some(prod) = num.checked_mul(i64::from(den)) else {
        return Ok(None);
    };
    if prod <= 0 || prod > 1_000_000 {
        return Ok(None);
    }
    let (mut sq, mut rem, mut f) = (1i64, prod, 2i64);
    while f * f <= rem {
        while rem % (f * f) == 0 {
            rem /= f * f;
            sq *= f;
        }
        f += if f == 2 { 1 } else { 2 };
    }
    if rem > MAX_SURD_RADICAND {
        return Ok(None);
    }
    Ok(Some((reduced_q(sq, i64::from(den), bits)?, rem)))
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

    pub(super) fn div_elem(
        (a1, b1): (&Q, &Q),
        (a2, b2): (&Q, &Q),
        d: i64,
        bits: u64,
    ) -> Result<Option<(Q, Q)>> {
        let dq = Q::from_pair(d, 1, bits)?;
        let norm = a2
            .checked_mul(a2, bits)?
            .checked_sub(&b2.checked_mul(b2, bits)?.checked_mul(&dq, bits)?, bits)?;
        if norm.is_zero() {
            return Ok(None);
        }
        let (na, nb) = Self::mul_elem((a1, b1), (a2, &b2.neg()), d, bits)?;
        Ok(Some((
            na.checked_div(&norm, bits)?,
            nb.checked_div(&norm, bits)?,
        )))
    }

    pub(super) fn inv(&self, bits: u64) -> Result<Self> {
        let Some((a, b)) =
            Self::div_elem((&Q::one(), &Q::zero()), (&self.a, &self.b), self.d, bits)?
        else {
            return Err(CertError::NonCanonicalWitness);
        };
        Ok(Self { a, b, d: self.d })
    }

    pub(in crate::real::expression) fn pow_int(&self, k: i64, m: &mut Meter<'_>) -> Result<(Q, Q)> {
        let bits = m.bits();
        if k == 0 {
            return Ok((Q::one(), Q::zero()));
        }
        let base = if k < 0 { self.inv(bits)? } else { self.clone() };
        let mut acc = (Q::one(), Q::zero());
        for _ in 0..k.unsigned_abs() {
            m.pay(4, 32)?;
            acc = Self::mul_elem((&acc.0, &acc.1), (&base.a, &base.b), self.d, bits)?;
        }
        Ok(acc)
    }

    pub(super) fn try_sqrt(&self, bits: u64) -> Result<Option<Self>> {
        let dq = Q::from_pair(self.d, 1, bits)?;
        let norm = self.a.checked_mul(&self.a, bits)?.checked_sub(
            &self.b.checked_mul(&self.b, bits)?.checked_mul(&dq, bits)?,
            bits,
        )?;
        if norm.sign_i8() <= 0 {
            return Ok(None);
        }
        let Some(r) = norm.root_magnitude(2) else {
            return Ok(None);
        };
        let half = Q::from_pair(1, 2, bits)?;
        let two = Q::from_pair(2, 1, bits)?;
        for cand_u2 in [
            self.a.checked_add(&r, bits)?.checked_mul(&half, bits)?,
            self.a.checked_sub(&r, bits)?.checked_mul(&half, bits)?,
        ] {
            if cand_u2.sign_i8() <= 0 {
                continue;
            }
            let Some(u) = cand_u2.root_magnitude(2) else {
                continue;
            };
            let v = self.b.checked_div(&u.checked_mul(&two, bits)?, bits)?;
            let (sa, sb) = Self::mul_elem((&u, &v), (&u, &v), self.d, bits)?;
            if sa == self.a && sb == self.b && Self::sign_q(&u, &v, self.d, bits)? > 0 {
                return Ok(Some(Self {
                    a: u,
                    b: v,
                    d: self.d,
                }));
            }
        }
        Ok(None)
    }

    /// Canonicalizes positive quadratic surd `B` to primitive `B_0 > 1` with `B = B_0^{exp_mult}`
    /// (inverting when `0 < B < 1` and taking exact square roots in `Q(sqrt(d))` up to twice).
    pub(in crate::real::expression) fn canonicalize(
        self,
        bits: u64,
    ) -> Result<Option<(Self, i64)>> {
        if self.d <= 1
            || self.a.is_zero()
            || self.b.is_zero()
            || Self::sign_q(&self.a, &self.b, self.d, bits)? <= 0
        {
            return Ok(None);
        }
        let a_m1 = self.a.checked_sub(&Q::one(), bits)?;
        let (mut base, mut mult) = match Self::sign_q(&a_m1, &self.b, self.d, bits)? {
            1 => (self, 1i64),
            -1 => (self.inv(bits)?, -1i64),
            _ => return Ok(None),
        };
        for _ in 0..2 {
            let Some(root) = base.try_sqrt(bits)? else {
                break;
            };
            base = root;
            mult *= 2;
        }
        Ok(Some((base, mult)))
    }

    fn try_bezout_23(b1: &Self, b2: &Self, m: &mut Meter<'_>) -> Result<Option<Self>> {
        if b1.pow_int(3, m)? != b2.pow_int(2, m)? {
            return Ok(None);
        }
        let bits = m.bits();
        let inv = b1.inv(bits)?;
        let (a0, b0) = Self::mul_elem((&inv.a, &inv.b), (&b2.a, &b2.b), b1.d, bits)?;
        let cand = Self {
            a: a0,
            b: b0,
            d: b1.d,
        };
        Ok((cand.pow_int(2, m)? == (b1.a.clone(), b1.b.clone())
            && cand.pow_int(3, m)? == (b2.a.clone(), b2.b.clone()))
            .then_some(cand))
    }

    pub(in crate::real::expression) fn align_bases(
        &self,
        other: &Self,
        m: &mut Meter<'_>,
    ) -> Result<Option<(Self, i64, i64)>> {
        if self.d != other.d {
            return Ok(None);
        }
        if self == other {
            return Ok(Some((self.clone(), 1, 1)));
        }
        for p in 2..=MAX_ALIGN_P {
            if self.pow_int(p, m)? == (other.a.clone(), other.b.clone()) {
                return Ok(Some((self.clone(), 1, p)));
            }
            if other.pow_int(p, m)? == (self.a.clone(), self.b.clone()) {
                return Ok(Some((other.clone(), p, 1)));
            }
        }
        if let Some(c) = Self::try_bezout_23(self, other, m)? {
            return Ok(Some((c, 2, 3)));
        }
        if let Some(c) = Self::try_bezout_23(other, self, m)? {
            return Ok(Some((c, 3, 2)));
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
