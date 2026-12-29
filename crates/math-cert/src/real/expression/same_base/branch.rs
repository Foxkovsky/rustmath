//! Reduced rational branch in `u = |H(x)|^(1/k)` with explicit cancelled guards.
use super::super::super::arithmetic::{P, constant};
use super::super::{CertError, Meter, Op, Q, Result, Scalar};
use super::{MAX_DEGREE, eliminate};
use crate::poly_q;

#[derive(Debug)]
pub(super) enum BranchOut {
    Ok(Branch),
    Undefined,
    TooComplex,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::real::expression) struct Branch {
    pub(in crate::real::expression) num: P,
    pub(in crate::real::expression) den: P,
    pub(in crate::real::expression) guards: Vec<P>,
}

impl Branch {
    pub(super) fn constant(c: Q) -> Self {
        Self {
            num: constant(c),
            den: vec![Q::one()],
            guards: Vec::new(),
        }
    }

    pub(super) fn monomial(coeff: Q, exp: i32, m: &mut Meter<'_>) -> Result<Option<Self>> {
        let deg = usize::try_from(exp.unsigned_abs()).unwrap_or(usize::MAX);
        if deg > MAX_DEGREE {
            return Ok(None);
        }
        m.coefficients(deg + 1)?;
        let u_pow = unit_monomial(deg);
        if exp >= 0 {
            let num = poly_q::poly_scale(&coeff, &u_pow, m.bits())?;
            Ok(Some(Self {
                num,
                den: vec![Q::one()],
                guards: Vec::new(),
            }))
        } else {
            Ok(Some(Self {
                num: constant(coeff),
                den: u_pow,
                guards: Vec::new(),
            }))
        }
    }

    pub(super) fn duplicate(&self, m: &mut Meter<'_>) -> Result<Self> {
        Scalar::charge_copy(&self.num, m)?;
        Scalar::charge_copy(&self.den, m)?;
        for g in &self.guards {
            Scalar::charge_copy(g, m)?;
        }
        Ok(self.clone())
    }

    pub(super) fn rescale(&self, factor: u32, m: &mut Meter<'_>) -> Result<Option<Self>> {
        if factor == 1 {
            return Ok(Some(self.duplicate(m)?));
        }
        let f = factor as usize;
        if poly_deg(&self.num)
            .max(poly_deg(&self.den))
            .saturating_mul(f)
            > MAX_DEGREE
        {
            return Ok(None);
        }
        let mut guards = Vec::with_capacity(self.guards.len());
        for g in &self.guards {
            if poly_deg(g).saturating_mul(f) > MAX_DEGREE {
                return Ok(None);
            }
            guards.push(stretch_poly(g, f, m)?);
        }
        Ok(Some(Self {
            num: stretch_poly(&self.num, f, m)?,
            den: stretch_poly(&self.den, f, m)?,
            guards,
        }))
    }

    pub(in crate::real::expression) fn push_guard(
        guards: &mut Vec<P>,
        p: &[Q],
        m: &mut Meter<'_>,
    ) -> Result<bool> {
        if p.is_empty() {
            return Ok(false);
        }
        let s = eliminate::strip_zero_roots(p);
        if s.len() <= 1 {
            return Ok(true);
        }
        let sf = monic(&m.square_free(&s)?, m)?;
        if !guards.contains(&sf) {
            m.pay(1, 64)?;
            guards.push(sf);
        }
        Ok(true)
    }

    pub(super) fn normalize(
        num: P,
        den: P,
        mut guards: Vec<P>,
        m: &mut Meter<'_>,
    ) -> Result<BranchOut> {
        if den.is_empty() {
            return Ok(BranchOut::Undefined);
        }
        if num.is_empty() {
            if !Self::push_guard(&mut guards, &den, m)? {
                return Ok(BranchOut::Undefined);
            }
            return Ok(BranchOut::Ok(Self {
                num: vec![],
                den: vec![Q::one()],
                guards,
            }));
        }
        let g = m.gcd(num.clone(), den.clone())?;
        let (num, den) = if g.len() <= 1 {
            (num, den)
        } else {
            if !Self::push_guard(&mut guards, &g, m)? {
                return Ok(BranchOut::Undefined);
            }
            (m.divide(&num, &g)?.0, m.divide(&den, &g)?.0)
        };
        let lead = den.last().ok_or(CertError::NonCanonicalWitness)?;
        let inv = Q::one().checked_div(lead, m.bits())?;
        let num = poly_q::poly_scale(&inv, &num, m.bits())?;
        let den = poly_q::poly_scale(&inv, &den, m.bits())?;
        if poly_deg(&num) > MAX_DEGREE || poly_deg(&den) > MAX_DEGREE {
            return Ok(BranchOut::TooComplex);
        }
        Ok(BranchOut::Ok(Self { num, den, guards }))
    }

    pub(super) fn combine(self, op: Op, rhs: Self, m: &mut Meter<'_>) -> Result<BranchOut> {
        let mut guards = self.guards;
        for g in rhs.guards {
            if !Self::push_guard(&mut guards, &g, m)? {
                return Ok(BranchOut::Undefined);
            }
        }
        let (dn1, dd1) = (poly_deg(&self.num), poly_deg(&self.den));
        let (dn2, dd2) = (poly_deg(&rhs.num), poly_deg(&rhs.den));
        let cap = MAX_DEGREE.saturating_mul(2);
        let (num, den) = match op {
            Op::Add | Op::Subtract => {
                if (dn1 + dd2).max(dn2 + dd1) > cap || dd1 + dd2 > cap {
                    return Ok(BranchOut::TooComplex);
                }
                let a = m.product(&self.num, &rhs.den)?;
                let b = m.product(&rhs.num, &self.den)?;
                (
                    m.combine(&a, &b, op == Op::Subtract)?,
                    m.product(&self.den, &rhs.den)?,
                )
            }
            Op::Multiply => {
                if dn1 + dn2 > cap || dd1 + dd2 > cap {
                    return Ok(BranchOut::TooComplex);
                }
                (
                    m.product(&self.num, &rhs.num)?,
                    m.product(&self.den, &rhs.den)?,
                )
            }
            Op::Divide => {
                if !Self::push_guard(&mut guards, &rhs.den, m)?
                    || !Self::push_guard(&mut guards, &rhs.num, m)?
                {
                    return Ok(BranchOut::Undefined);
                }
                if dn1 + dd2 > cap || dd1 + dn2 > cap {
                    return Ok(BranchOut::TooComplex);
                }
                (
                    m.product(&self.num, &rhs.den)?,
                    m.product(&self.den, &rhs.num)?,
                )
            }
            _ => return Err(CertError::UnsupportedOperator),
        };
        Self::normalize(num, den, guards, m)
    }

    pub(super) fn negate(mut self) -> Self {
        self.num.iter_mut().for_each(|c| *c = c.neg());
        self
    }

    pub(in crate::real::expression) fn as_monomial(&self) -> Option<(Q, i32)> {
        let (nc, ne) = poly_as_monomial(&self.num)?;
        let (dc, de) = poly_as_monomial(&self.den)?;
        (dc == Q::one()).then_some((nc, ne - de))
    }
}

pub(in crate::real::expression) fn poly_deg(p: &[Q]) -> usize {
    p.len().saturating_sub(1)
}

pub(in crate::real::expression) fn unit_monomial(deg: usize) -> P {
    let mut cs = vec![Q::zero(); deg + 1];
    cs[deg] = Q::one();
    cs
}

pub(in crate::real::expression) fn monic(p: &[Q], m: &mut Meter<'_>) -> Result<P> {
    let Some(lead) = p.last() else {
        return Ok(vec![]);
    };
    let inv = Q::one().checked_div(lead, m.bits())?;
    poly_q::poly_scale(&inv, p, m.bits())
}

fn poly_as_monomial(p: &[Q]) -> Option<(Q, i32)> {
    let last = p.len().checked_sub(1)?;
    p[..last]
        .iter()
        .all(Q::is_zero)
        .then(|| Some((p[last].clone(), i32::try_from(last).ok()?)))?
}

pub(super) fn stretch_poly(p: &[Q], factor: usize, m: &mut Meter<'_>) -> Result<P> {
    if p.is_empty() || factor == 1 {
        return Ok(p.to_vec());
    }
    let len = poly_deg(p).saturating_mul(factor) + 1;
    m.coefficients(len)?;
    let mut cs = vec![Q::zero(); len];
    for (i, c) in p.iter().enumerate() {
        if !c.is_zero() {
            cs[i * factor] = c.clone();
        }
    }
    Ok(cs)
}
