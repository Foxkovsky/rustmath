//! Plain rational function embedding into `SameBase` in `math-cert`.
use super::super::super::arithmetic::{P, reduce};
use super::super::{Meter, Q, Result, Scalar};
use super::branch::{Branch, BranchOut, poly_deg};
use super::{MAX_DEGREE, SameBase, align::Aligned, eliminate};
use crate::poly_q;

fn poly_decompose(p: &[Q], h: &[Q], m: &mut Meter<'_>) -> Result<Option<P>> {
    if p.len() <= 1 {
        return Ok(Some(p.to_vec()));
    }
    let mut cur = p.to_vec();
    let mut cs = Vec::new();
    while !cur.is_empty() {
        let (q, r) = m.divide(&cur, h)?;
        if r.len() > 1 {
            return Ok(None);
        }
        cs.push(r.first().cloned().unwrap_or_else(Q::zero));
        cur = q;
    }
    Ok(Some(poly_q::trim_zeros(cs)))
}

fn stretch_signed(p: &[Q], k: usize, sign: i8, m: &mut Meter<'_>) -> Result<P> {
    if p.is_empty() {
        return Ok(vec![]);
    }
    let len = poly_deg(p).saturating_mul(k) + 1;
    m.coefficients(len)?;
    let mut cs = vec![Q::zero(); len];
    for (i, c) in p.iter().enumerate() {
        if !c.is_zero() {
            cs[i * k] = if sign < 0 && i % 2 == 1 {
                c.neg()
            } else {
                c.clone()
            };
        }
    }
    Ok(cs)
}

fn sub_mobius_branch(
    num_f: &[Q],
    den_f: &[Q],
    px: &[Q],
    qx: &[Q],
    k: u32,
    sign: i8,
    m: &mut Meter<'_>,
) -> Result<BranchOut> {
    let dn = poly_deg(num_f);
    let dd = poly_deg(den_f);
    if dn.max(dd).saturating_mul(k as usize) > MAX_DEGREE {
        return Ok(BranchOut::TooComplex);
    }
    let py = stretch_signed(px, k as usize, sign, m)?;
    let qy = stretch_signed(qx, k as usize, sign, m)?;
    let num = eliminate::homogeneous_sub(num_f, &py, &qy, m)?;
    let den = eliminate::homogeneous_sub(den_f, &py, &qy, m)?;
    let (num, den) = if dn > dd {
        let pow = m.power(&qy, (dn - dd) as u32)?;
        (num, m.product(&den, &pow)?)
    } else if dd > dn {
        let pow = m.power(&qy, (dd - dn) as u32)?;
        (m.product(&num, &pow)?, den)
    } else {
        (num, den)
    };
    Branch::normalize(num, den, Vec::new(), m)
}

fn coeff(p: &[Q], i: usize) -> Q {
    p.get(i).cloned().unwrap_or_else(Q::zero)
}

impl SameBase {
    fn embed_mobius(
        &self,
        num_f: &[Q],
        den_f: &[Q],
        valid: Vec<bool>,
        m: &mut Meter<'_>,
    ) -> Result<Option<Aligned>> {
        let (a0, a1) = (coeff(&self.base_num, 0), coeff(&self.base_num, 1));
        let (d0, d1) = (coeff(&self.base_den, 0), coeff(&self.base_den, 1));
        let px = poly_q::trim_zeros(vec![a0.neg(), d0]);
        let qx = poly_q::trim_zeros(vec![a1.clone(), d1.neg()]);
        let pos = if self.pos.is_some() {
            match sub_mobius_branch(num_f, den_f, &px, &qx, self.index, 1, m)? {
                BranchOut::Ok(v) => Some(v),
                BranchOut::Undefined => None,
                BranchOut::TooComplex => return Ok(None),
            }
        } else {
            None
        };
        let neg = if self.neg.is_some() {
            match sub_mobius_branch(num_f, den_f, &px, &qx, self.index, -1, m)? {
                BranchOut::Ok(v) => Some(v),
                BranchOut::Undefined => None,
                BranchOut::TooComplex => return Ok(None),
            }
        } else {
            None
        };
        let zero = if a1.is_zero() {
            None
        } else {
            let x0 = a0.neg().checked_div(&a1, m.bits())?;
            let dv = m.value_at(den_f, &x0)?;
            if dv.is_zero() {
                None
            } else {
                Some(m.value_at(num_f, &x0)?.checked_div(&dv, m.bits())?)
            }
        };
        Ok(Some((self.index, pos, neg, zero, valid)))
    }

    fn embed_poly(
        &self,
        num_f: &[Q],
        den_f: &[Q],
        valid: Vec<bool>,
        m: &mut Meter<'_>,
    ) -> Result<Option<Aligned>> {
        let (Some(tn), Some(td)) = (
            poly_decompose(num_f, &self.base_num, m)?,
            poly_decompose(den_f, &self.base_num, m)?,
        ) else {
            return Ok(None);
        };
        if poly_deg(&tn)
            .max(poly_deg(&td))
            .saturating_mul(self.index as usize)
            > MAX_DEGREE
        {
            return Ok(None);
        }
        let k = self.index as usize;
        let pos = match Branch::normalize(
            stretch_signed(&tn, k, 1, m)?,
            stretch_signed(&td, k, 1, m)?,
            Vec::new(),
            m,
        )? {
            BranchOut::Ok(v) => Some(v),
            BranchOut::Undefined => None,
            BranchOut::TooComplex => return Ok(None),
        };
        let neg = match Branch::normalize(
            stretch_signed(&tn, k, -1, m)?,
            stretch_signed(&td, k, -1, m)?,
            Vec::new(),
            m,
        )? {
            BranchOut::Ok(v) => Some(v),
            BranchOut::Undefined => None,
            BranchOut::TooComplex => return Ok(None),
        };
        let d0 = coeff(&td, 0);
        let zero = (!d0.is_zero())
            .then(|| coeff(&tn, 0).checked_div(&d0, m.bits()))
            .transpose()?;
        Ok(Some((self.index, pos, neg, zero, valid)))
    }

    pub(super) fn embed_plain(
        &self,
        s: &Scalar,
        valid: Vec<bool>,
        m: &mut Meter<'_>,
    ) -> Result<Option<Aligned>> {
        if s.q.is_empty() {
            return Ok(Some((self.index, None, None, None, valid)));
        }
        let (num_f, den_f) = if s.p.is_empty() {
            (vec![], vec![Q::one()])
        } else {
            reduce(&s.p, &s.q, m)?
        };
        if num_f.len() <= 1 && den_f.len() == 1 {
            let c = num_f
                .first()
                .cloned()
                .unwrap_or_else(Q::zero)
                .checked_div(&den_f[0], m.bits())?;
            let br = Branch::constant(c.clone());
            return Ok(Some((
                self.index,
                Some(br.clone()),
                Some(br),
                Some(c),
                valid,
            )));
        }
        let (deg_a, deg_d) = (poly_deg(&self.base_num), poly_deg(&self.base_den));
        if deg_a.max(deg_d) == 1 {
            return self.embed_mobius(&num_f, &den_f, valid, m);
        }
        if deg_d == 0 && self.base_den == [Q::one()] && deg_a >= 2 {
            return self.embed_poly(&num_f, &den_f, valid, m);
        }
        Ok(None)
    }
}
