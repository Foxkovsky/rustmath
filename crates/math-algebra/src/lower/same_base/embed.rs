//! Plain rational function embedding (constant, Mobius inverse, polynomial composition)
//! into a `SameBase` representation.
use super::super::{Budget, Fraction, Poly, Q, Result};
use super::{Branch, BranchOut, MAX_DEGREE, SameBase, eliminate};

fn poly_decompose(p: &Poly, h: &Poly, b: &mut Budget) -> Result<Option<Poly>> {
    if p.is_constant() {
        return Ok(Some(p.clone()));
    }
    let mut cur = p.clone();
    let mut cs = Vec::new();
    while !cur.is_zero() {
        let (q, r) = cur.div_rem(h, b)?;
        if !r.is_constant() {
            return Ok(None);
        }
        cs.push(r.coefficient(0));
        cur = q;
    }
    Ok(Some(Poly::from_coefficients(cs)))
}

fn stretch_signed(p: &Poly, k: usize, sign: i8, b: &mut Budget) -> Result<Poly> {
    let len = p.degree().unwrap_or(0).saturating_mul(k) + 1;
    b.work(len as u64)?;
    let mut cs = vec![Q::zero(); len];
    for (i, c) in p.coefficients().iter().enumerate() {
        if !c.is_zero() {
            cs[i * k] = if sign < 0 && i % 2 == 1 {
                c.neg()
            } else {
                c.clone()
            };
        }
    }
    Ok(Poly::from_coefficients(cs))
}

fn sub_mobius_branch(
    f: &Fraction,
    px: &Poly,
    qx: &Poly,
    k: u32,
    sign: i8,
    b: &mut Budget,
) -> Result<BranchOut> {
    let dn = f.numerator().degree().unwrap_or(0);
    let dd = f.denominator().degree().unwrap_or(0);
    if dn.max(dd).saturating_mul(k as usize) > MAX_DEGREE {
        return Ok(BranchOut::TooComplex);
    }
    let py = stretch_signed(px, k as usize, sign, b)?;
    let qy = stretch_signed(qx, k as usize, sign, b)?;
    let num = eliminate::homogeneous_sub(f.numerator(), &py, &qy, b)?;
    let den = eliminate::homogeneous_sub(f.denominator(), &py, &qy, b)?;
    let (num, den) = if dn > dd {
        (num, den.mul(&qy.pow((dn - dd) as u64, b)?, b)?)
    } else if dd > dn {
        (num.mul(&qy.pow((dd - dn) as u64, b)?, b)?, den)
    } else {
        (num, den)
    };
    let mut guards = Vec::new();
    for g in f.guards() {
        if g.degree().unwrap_or(0).saturating_mul(k as usize) > MAX_DEGREE {
            return Ok(BranchOut::TooComplex);
        }
        let gu = eliminate::homogeneous_sub(g, &py, &qy, b)?;
        if !Branch::push_guard(&mut guards, &gu, b)? {
            return Ok(BranchOut::Undefined);
        }
    }
    Branch::normalize(num, den, guards, b)
}

pub(super) type Embedded = (Option<Branch>, Option<Branch>, Option<Q>);

impl SameBase {
    fn embed_mobius(&self, f: &Fraction, b: &mut Budget) -> Result<Option<Embedded>> {
        let (a, d) = (self.base.numerator(), self.base.denominator());
        let (a0, a1) = (a.coefficient(0), a.coefficient(1));
        let (d0, d1) = (d.coefficient(0), d.coefficient(1));
        let px = Poly::from_coefficients(vec![a0.neg(), d0]);
        let qx = Poly::from_coefficients(vec![a1.clone(), d1.neg()]);
        let pos = if self.pos.is_some() {
            match sub_mobius_branch(f, &px, &qx, self.index, 1, b)? {
                BranchOut::Ok(v) => Some(v),
                BranchOut::Undefined => None,
                BranchOut::TooComplex => return Ok(None),
            }
        } else {
            None
        };
        let neg = if self.neg.is_some() {
            match sub_mobius_branch(f, &px, &qx, self.index, -1, b)? {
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
            f.value(&a0.neg().div(&a1, b)?, b)?
        };
        Ok(Some((pos, neg, zero)))
    }

    fn embed_poly(&self, f: &Fraction, b: &mut Budget) -> Result<Option<Embedded>> {
        let a = self.base.numerator();
        let (Some(tn), Some(td)) = (
            poly_decompose(f.numerator(), a, b)?,
            poly_decompose(f.denominator(), a, b)?,
        ) else {
            return Ok(None);
        };
        let max_d = tn.degree().unwrap_or(0).max(td.degree().unwrap_or(0));
        if max_d.saturating_mul(self.index as usize) > MAX_DEGREE {
            return Ok(None);
        }
        let k = self.index as usize;
        let pos = match Branch::normalize(
            stretch_signed(&tn, k, 1, b)?,
            stretch_signed(&td, k, 1, b)?,
            Vec::new(),
            b,
        )? {
            BranchOut::Ok(v) => Some(v),
            BranchOut::Undefined => None,
            BranchOut::TooComplex => return Ok(None),
        };
        let neg = match Branch::normalize(
            stretch_signed(&tn, k, -1, b)?,
            stretch_signed(&td, k, -1, b)?,
            Vec::new(),
            b,
        )? {
            BranchOut::Ok(v) => Some(v),
            BranchOut::Undefined => None,
            BranchOut::TooComplex => return Ok(None),
        };
        let d0 = td.coefficient(0);
        let zero = (!d0.is_zero())
            .then(|| tn.coefficient(0).div(&d0, b))
            .transpose()?;
        Ok(Some((pos, neg, zero)))
    }

    pub(super) fn embed_plain(&self, f: &Fraction, b: &mut Budget) -> Result<Option<Embedded>> {
        if f.nowhere() {
            return Ok(Some((None, None, None)));
        }
        if let Some(c) = f.as_scalar(b)? {
            let br = Branch::constant(c.clone());
            return Ok(Some((Some(br.clone()), Some(br), Some(c))));
        }
        let (a, d) = (self.base.numerator(), self.base.denominator());
        let (deg_a, deg_d) = (a.degree().unwrap_or(0), d.degree().unwrap_or(0));
        if deg_a.max(deg_d) == 1 {
            return self.embed_mobius(f, b);
        }
        if deg_d == 0 && d.is_one() && deg_a >= 2 {
            return self.embed_poly(f, b);
        }
        Ok(None)
    }
}
