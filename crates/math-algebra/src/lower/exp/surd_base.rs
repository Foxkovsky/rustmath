//! Exact quadratic irrational base `B = a + b*sqrt(d) > 1` (`d > 1` square-free,
//! `a != 0, b != 0`), Bezout base alignment, and positive-root factoring with
//! square-free Sturm in `math-algebra`.
use super::super::same_base::positive_root_count;
use super::super::{Budget, Poly, Q, Result};
use super::poly::{divide_root, strip_zero_roots};

pub(super) const MAX_SURD_POW: i64 = 6;
const MAX_SURD_RADICAND: i64 = 10_000;
const MAX_ALIGN_P: i64 = 4;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::lower) struct QuadBase {
    pub(in crate::lower) a: Q,
    pub(in crate::lower) b: Q,
    pub(in crate::lower) d: i64,
}

pub(super) fn q_sign(q: &Q) -> i8 {
    match q.sign() {
        std::cmp::Ordering::Less => -1,
        std::cmp::Ordering::Equal => 0,
        std::cmp::Ordering::Greater => 1,
    }
}

pub(super) fn square_free_radicand(r: &Q) -> Result<Option<(Q, i64)>> {
    if !r.sign().is_gt() {
        return Ok(None);
    }
    let Some((num, den)) = r.exponent() else {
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
    Ok(Some((Q::ratio(sq, i64::from(den))?, rem)))
}

impl QuadBase {
    pub(super) fn sign_q(a: &Q, b: &Q, d: i64, br: &mut Budget) -> Result<i8> {
        let (sa, sb) = (q_sign(a), q_sign(b));
        if sb == 0 {
            return Ok(sa);
        }
        if sa == 0 || sa == sb {
            return Ok(sb);
        }
        let dq = Q::from(d);
        let lhs = a.mul(a, br)?;
        let rhs = b.mul(b, br)?.mul(&dq, br)?;
        Ok(if lhs > rhs { sa } else { sb })
    }

    pub(super) fn mul_elem(
        (a1, b1): (&Q, &Q),
        (a2, b2): (&Q, &Q),
        d: i64,
        br: &mut Budget,
    ) -> Result<(Q, Q)> {
        let dq = Q::from(d);
        let na = a1.mul(a2, br)?.add(&b1.mul(b2, br)?.mul(&dq, br)?, br)?;
        let nb = a1.mul(b2, br)?.add(&b1.mul(a2, br)?, br)?;
        Ok((na, nb))
    }

    pub(super) fn div_elem(
        (a1, b1): (&Q, &Q),
        (a2, b2): (&Q, &Q),
        d: i64,
        br: &mut Budget,
    ) -> Result<Option<(Q, Q)>> {
        let dq = Q::from(d);
        let norm = a2.mul(a2, br)?.sub(&b2.mul(b2, br)?.mul(&dq, br)?, br)?;
        if norm.is_zero() {
            return Ok(None);
        }
        let (na, nb) = Self::mul_elem((a1, b1), (a2, &b2.neg()), d, br)?;
        Ok(Some((na.div(&norm, br)?, nb.div(&norm, br)?)))
    }

    pub(super) fn inv(&self, br: &mut Budget) -> Result<Option<Self>> {
        let Some((a, b)) = Self::div_elem((&Q::one(), &Q::zero()), (&self.a, &self.b), self.d, br)?
        else {
            return Ok(None);
        };
        Ok(Some(Self { a, b, d: self.d }))
    }

    pub(in crate::lower) fn pow_int(&self, k: i64, br: &mut Budget) -> Result<Option<(Q, Q)>> {
        if k == 0 {
            return Ok(Some((Q::one(), Q::zero())));
        }
        let base = if k < 0 {
            let Some(inv) = self.inv(br)? else {
                return Ok(None);
            };
            inv
        } else {
            self.clone()
        };
        let mut acc = (Q::one(), Q::zero());
        for _ in 0..k.unsigned_abs() {
            br.work(4)?;
            acc = Self::mul_elem((&acc.0, &acc.1), (&base.a, &base.b), self.d, br)?;
        }
        Ok(Some(acc))
    }

    pub(super) fn try_sqrt(&self, br: &mut Budget) -> Result<Option<Self>> {
        let norm = self
            .a
            .mul(&self.a, br)?
            .sub(&self.b.mul(&self.b, br)?.mul(&Q::from(self.d), br)?, br)?;
        if !norm.sign().is_gt() {
            return Ok(None);
        }
        let Some(r) = norm.exact_root(2, br)? else {
            return Ok(None);
        };
        let half = Q::ratio(1, 2)?;
        let two = Q::from(2);
        for cand_u2 in [
            self.a.add(&r, br)?.mul(&half, br)?,
            self.a.sub(&r, br)?.mul(&half, br)?,
        ] {
            if !cand_u2.sign().is_gt() {
                continue;
            }
            let Some(u) = cand_u2.exact_root(2, br)? else {
                continue;
            };
            let v = self.b.div(&u.mul(&two, br)?, br)?;
            let (sa, sb) = Self::mul_elem((&u, &v), (&u, &v), self.d, br)?;
            if sa == self.a && sb == self.b && Self::sign_q(&u, &v, self.d, br)? > 0 {
                return Ok(Some(Self {
                    a: u,
                    b: v,
                    d: self.d,
                }));
            }
        }
        Ok(None)
    }

    pub(in crate::lower) fn canonicalize(self, br: &mut Budget) -> Result<Option<(Self, i64)>> {
        if self.d <= 1
            || self.a.is_zero()
            || self.b.is_zero()
            || Self::sign_q(&self.a, &self.b, self.d, br)? <= 0
        {
            return Ok(None);
        }
        let a_m1 = self.a.sub(&Q::one(), br)?;
        let (mut base, mut mult) = match Self::sign_q(&a_m1, &self.b, self.d, br)? {
            1 => (self, 1i64),
            -1 => {
                let Some(inv) = self.inv(br)? else {
                    return Ok(None);
                };
                (inv, -1i64)
            }
            _ => return Ok(None),
        };
        for _ in 0..2 {
            let Some(root) = base.try_sqrt(br)? else {
                break;
            };
            base = root;
            mult *= 2;
        }
        Ok(Some((base, mult)))
    }

    fn try_bezout_23(b1: &Self, b2: &Self, br: &mut Budget) -> Result<Option<Self>> {
        if b1.pow_int(3, br)? != b2.pow_int(2, br)? {
            return Ok(None);
        }
        let Some(inv) = b1.inv(br)? else {
            return Ok(None);
        };
        let (a0, b0) = Self::mul_elem((&inv.a, &inv.b), (&b2.a, &b2.b), b1.d, br)?;
        let cand = Self {
            a: a0,
            b: b0,
            d: b1.d,
        };
        Ok((cand.pow_int(2, br)? == Some((b1.a.clone(), b1.b.clone()))
            && cand.pow_int(3, br)? == Some((b2.a.clone(), b2.b.clone())))
        .then_some(cand))
    }

    pub(in crate::lower) fn align_bases(
        &self,
        other: &Self,
        br: &mut Budget,
    ) -> Result<Option<(Self, i64, i64)>> {
        if self.d != other.d {
            return Ok(None);
        }
        if self == other {
            return Ok(Some((self.clone(), 1, 1)));
        }
        for p in 2..=MAX_ALIGN_P {
            if self.pow_int(p, br)? == Some((other.a.clone(), other.b.clone())) {
                return Ok(Some((self.clone(), 1, p)));
            }
            if other.pow_int(p, br)? == Some((self.a.clone(), self.b.clone())) {
                return Ok(Some((other.clone(), p, 1)));
            }
        }
        if let Some(c) = Self::try_bezout_23(self, other, br)? {
            return Ok(Some((c, 2, 3)));
        }
        if let Some(c) = Self::try_bezout_23(other, self, br)? {
            return Ok(Some((c, 3, 2)));
        }
        Ok(None)
    }
}

pub(super) type SurdFactor = (Vec<(i64, usize)>, i8);

fn try_divide_min_poly(
    rem: &mut Poly,
    (k, ak, bk): &(i64, Q, Q),
    pows: &[(i64, Q, Q)],
    d: i64,
    roots: &mut Vec<(i64, usize)>,
    b: &mut Budget,
) -> Result<()> {
    let k = *k;
    let dq = Q::from(d);
    let norm = ak.mul(ak, b)?.sub(&bk.mul(bk, b)?.mul(&dq, b)?, b)?;
    let neg_2a = ak.mul(&Q::from(-2), b)?;
    let min_poly = Poly::from_coefficients(vec![norm, neg_2a, Q::one()]);
    let (q_try, r_try) = rem.div_rem(&min_poly, b)?;
    if !r_try.is_zero() {
        return Ok(());
    }
    let conj_b = bk.neg();
    let conj_k = if QuadBase::sign_q(ak, &conj_b, d, b)? <= 0 {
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
    while rem.degree().unwrap_or(0) >= 2 {
        let (q2, r2) = rem.div_rem(&min_poly, b)?;
        if !r2.is_zero() {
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
    p: &Poly,
    base: &QuadBase,
    b: &mut Budget,
) -> Result<Option<SurdFactor>> {
    if p.is_zero() {
        return Ok(None);
    }
    let (_, mut rem) = strip_zero_roots(p);
    if rem.is_constant() {
        return Ok(Some((Vec::new(), q_sign(&rem.coefficient(0)))));
    }
    let mut roots = Vec::new();
    let (next, m0) = divide_root(rem, &Q::one(), b)?;
    rem = next;
    if m0 > 0 {
        roots.push((0, m0));
    }
    let mut pows = Vec::new();
    for k in -MAX_SURD_POW..=MAX_SURD_POW {
        if k != 0
            && let Some((ak, bk)) = base.pow_int(k, b)?
        {
            pows.push((k, ak, bk));
        }
    }
    for entry in &pows {
        if rem.is_constant() {
            break;
        }
        if !entry.2.is_zero() {
            try_divide_min_poly(&mut rem, entry, &pows, base.d, &mut roots, b)?;
        }
    }
    if !rem.is_constant() {
        let sf = rem.square_free(b)?;
        if positive_root_count(&sf, b)? > 0 {
            return Ok(None);
        }
    }
    roots.sort_by_key(|&(k, _)| k);
    let rem_sign = q_sign(&rem.eval(&Q::one(), b)?);
    Ok((rem_sign != 0).then_some((roots, rem_sign)))
}
