//! Exact quadratic irrational base `B = a + b*sqrt(d) > 1` (`d > 1` square-free,
//! `a != 0, b != 0`), Bezout base alignment, positive-root factoring with square-free
//! Sturm, and verified rational interval sampling in `math-cert`.
use super::super::super::arithmetic::P;
use super::super::same_base::has_positive_roots;
use super::super::{CertError, Meter, Q, Result};
use super::poly::{divide_root, strip_zero_roots};
use malachite_base::num::arithmetic::traits::Gcd;

pub(super) fn reduced_q(num: i64, den: i64, bits: u64) -> Result<Q> {
    let g = i64::try_from(num.unsigned_abs().gcd(den.unsigned_abs())).unwrap_or(1);
    Q::from_pair(num / g, den / g, bits)
}

pub(super) const MAX_SURD_POW: i64 = 6;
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

    pub(super) fn eval_poly_q(poly: &[Q], q: &Q, bits: u64) -> Result<Q> {
        let mut acc = Q::zero();
        for c in poly.iter().rev() {
            acc = acc.checked_mul(q, bits)?.checked_add(c, bits)?;
        }
        Ok(acc)
    }

    pub(super) fn sample_between(
        lo: Option<(&Q, &Q)>,
        hi: Option<(&Q, &Q)>,
        d: i64,
        m: &mut Meter<'_>,
    ) -> Result<Option<Q>> {
        let bits = m.bits();
        let two = Q::from_pair(2, 1, bits)?;
        let half = Q::from_pair(1, 2, bits)?;
        match (lo, hi) {
            (None, None) => Ok(Some(Q::one())),
            (None, Some((ha, hb))) => {
                let mut q = Q::one();
                for _ in 0..64 {
                    m.pay(2, 16)?;
                    if Self::sign_q(&ha.checked_sub(&q, bits)?, hb, d, bits)? > 0 {
                        return Ok(Some(q));
                    }
                    q = q.checked_mul(&half, bits)?;
                }
                Ok(None)
            }
            (Some((la, lb)), None) => {
                let mut q = Q::one();
                for _ in 0..64 {
                    m.pay(2, 16)?;
                    if Self::sign_q(&la.checked_sub(&q, bits)?, lb, d, bits)? < 0 {
                        return Ok(Some(q));
                    }
                    q = q.checked_mul(&two, bits)?;
                }
                Ok(None)
            }
            (Some(lo_v), Some(hi_v)) => bisect_between(lo_v, hi_v, d, m),
        }
    }
}

fn bisect_between(
    (la, lb): (&Q, &Q),
    (ha, hb): (&Q, &Q),
    d: i64,
    m: &mut Meter<'_>,
) -> Result<Option<Q>> {
    let bits = m.bits();
    let two = Q::from_pair(2, 1, bits)?;
    let half = Q::from_pair(1, 2, bits)?;
    let mut l = Q::zero();
    let mut r = Q::one();
    for _ in 0..64 {
        m.pay(2, 16)?;
        if QuadBase::sign_q(&ha.checked_sub(&r, bits)?, hb, d, bits)? > 0 {
            r = r.checked_mul(&two, bits)?;
        } else {
            break;
        }
    }
    if QuadBase::sign_q(&ha.checked_sub(&r, bits)?, hb, d, bits)? > 0 {
        return Ok(None);
    }
    for _ in 0..96 {
        m.pay(4, 32)?;
        let mid = l.checked_add(&r, bits)?.checked_mul(&half, bits)?;
        if QuadBase::sign_q(&la.checked_sub(&mid, bits)?, lb, d, bits)? >= 0 {
            l = mid;
        } else if QuadBase::sign_q(&ha.checked_sub(&mid, bits)?, hb, d, bits)? <= 0 {
            r = mid;
        } else {
            return Ok(Some(mid));
        }
    }
    Ok(None)
}

pub(super) type SurdFactor = (Vec<(i64, usize)>, i8);

fn try_divide_min_poly(
    rem: &mut P,
    (k, ak, bk): &(i64, Q, Q),
    pows: &[(i64, Q, Q)],
    d: i64,
    roots: &mut Vec<(i64, usize)>,
    m: &mut Meter<'_>,
) -> Result<()> {
    let k = *k;
    let bits = m.bits();
    let dq = Q::from_pair(d, 1, bits)?;
    let norm = ak
        .checked_mul(ak, bits)?
        .checked_sub(&bk.checked_mul(bk, bits)?.checked_mul(&dq, bits)?, bits)?;
    let neg_2a = ak.checked_mul(&Q::from_pair(-2, 1, bits)?, bits)?;
    let min_poly = vec![norm, neg_2a, Q::one()];
    let (q_try, r_try) = m.divide(rem, &min_poly)?;
    if !r_try.is_empty() {
        return Ok(());
    }
    let conj_b = bk.neg();
    let conj_k = if QuadBase::sign_q(ak, &conj_b, d, bits)? <= 0 {
        None
    } else {
        let Some(&(ck, _, _)) = pows
            .iter()
            .find(|&&(j, ref aj, ref bj)| j != k && aj == ak && bj == &conj_b)
        else {
            return Ok(());
        };
        Some(ck)
    };
    let mut mult = 1usize;
    *rem = q_try;
    while rem.len() > 2 {
        let (q2, r2) = m.divide(rem, &min_poly)?;
        if !r2.is_empty() {
            break;
        }
        *rem = q2;
        mult += 1;
    }
    roots.push((k, mult));
    if let Some(ck) = conj_k {
        roots.push((ck, mult));
    }
    Ok(())
}

pub(super) fn factor_surd_poly(
    p: &[Q],
    base: &QuadBase,
    m: &mut Meter<'_>,
) -> Result<Option<SurdFactor>> {
    if p.is_empty() {
        return Ok(None);
    }
    let (_, mut rem) = strip_zero_roots(p);
    if rem.len() <= 1 {
        return Ok(Some((Vec::new(), rem.first().map_or(0, Q::sign_i8))));
    }
    let mut roots = Vec::new();
    let (next, m0) = divide_root(rem, &Q::one(), m)?;
    rem = next;
    if m0 > 0 {
        roots.push((0, m0));
    }
    let mut pows = Vec::new();
    for k in -MAX_SURD_POW..=MAX_SURD_POW {
        if k != 0
            && let Ok((ak, bk)) = base.pow_int(k, m)
        {
            pows.push((k, ak, bk));
        }
    }
    for entry in &pows {
        if rem.len() <= 1 {
            break;
        }
        if !entry.2.is_zero() {
            try_divide_min_poly(&mut rem, entry, &pows, base.d, &mut roots, m)?;
        }
    }
    if rem.len() > 1 {
        let sf = m.square_free(&rem)?;
        if has_positive_roots(&sf, m)? {
            return Ok(None);
        }
    }
    roots.sort_by_key(|&(k, _)| k);
    let rem_sign = m.eval(&rem, &Q::one())?;
    if rem_sign == 0 {
        return Err(CertError::NonCanonicalWitness);
    }
    Ok(Some((roots, rem_sign)))
}
