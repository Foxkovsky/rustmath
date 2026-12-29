//! Rational functions of fractional powers of a single rational base `H(x)`.
//!
//! Tracks exact `H > 0` (`pos`), `H < 0` (`neg`), and `H = 0` (`zero`) branches
//! separately with `u = |H(x)|^(1/k) > 0`, keeping cancelled domain guards
//! explicit so holes and even-root restrictions are never lost.
use super::{Budget, Cover, Error, Form, Fraction, Poly, Q, Result, tower};
use math_kernel::op;

mod align;
mod eliminate;
mod embed;
mod power;

pub(super) use eliminate::{positive_root_count, real_root_count};

pub(super) const MAX_INDEX: u32 = 16;
pub(super) const MAX_DEGREE: usize = 16;

#[derive(Debug)]
pub(super) enum BranchOut {
    Ok(Branch),
    Undefined,
    TooComplex,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Branch {
    pub(super) num: Poly,
    pub(super) den: Poly,
    pub(in crate::lower) guards: Vec<Poly>,
}

impl Branch {
    pub(super) fn constant(c: Q) -> Self {
        Self {
            num: Poly::constant(c),
            den: Poly::one(),
            guards: Vec::new(),
        }
    }

    pub(super) fn monomial(coeff: Q, exp: i32, b: &mut Budget) -> Result<Self> {
        let deg = usize::try_from(exp.unsigned_abs()).unwrap_or(usize::MAX);
        if deg > MAX_DEGREE {
            return Err(Error::Unsupported("same-base degree exceeds limit"));
        }
        b.work(deg as u64 + 1)?;
        let u_pow = unit_monomial(deg);
        if exp >= 0 {
            Ok(Self {
                num: u_pow.scale(&coeff, b)?,
                den: Poly::one(),
                guards: Vec::new(),
            })
        } else {
            Ok(Self {
                num: Poly::constant(coeff),
                den: u_pow,
                guards: Vec::new(),
            })
        }
    }

    pub(super) fn duplicate(&self, b: &mut Budget) -> Result<Self> {
        b.work(1 + self.guards.len() as u64)?;
        b.reserve(128 + self.guards.len() * 64)?;
        Ok(self.clone())
    }

    pub(super) fn rescale(&self, factor: u32, b: &mut Budget) -> Result<Option<Self>> {
        if factor == 1 {
            return Ok(Some(self.duplicate(b)?));
        }
        let f = factor as usize;
        let max_d = self
            .num
            .degree()
            .unwrap_or(0)
            .max(self.den.degree().unwrap_or(0));
        if max_d.saturating_mul(f) > MAX_DEGREE {
            return Ok(None);
        }
        let mut guards = Vec::with_capacity(self.guards.len());
        for g in &self.guards {
            if g.degree().unwrap_or(0).saturating_mul(f) > MAX_DEGREE {
                return Ok(None);
            }
            guards.push(stretch_poly(g, f, b)?);
        }
        Ok(Some(Self {
            num: stretch_poly(&self.num, f, b)?,
            den: stretch_poly(&self.den, f, b)?,
            guards,
        }))
    }

    pub(super) fn push_guard(guards: &mut Vec<Poly>, p: &Poly, b: &mut Budget) -> Result<bool> {
        if p.is_zero() {
            return Ok(false);
        }
        let s = eliminate::strip_zero_roots(p);
        if s.is_constant() {
            return Ok(true);
        }
        let sf = s.square_free(b)?;
        if !guards.contains(&sf) {
            b.reserve(96)?;
            guards.push(sf);
        }
        Ok(true)
    }

    pub(super) fn normalize(
        num: Poly,
        den: Poly,
        mut guards: Vec<Poly>,
        b: &mut Budget,
    ) -> Result<BranchOut> {
        if den.is_zero() {
            return Ok(BranchOut::Undefined);
        }
        if num.is_zero() {
            if !Self::push_guard(&mut guards, &den, b)? {
                return Ok(BranchOut::Undefined);
            }
            return Ok(BranchOut::Ok(Self {
                num: Poly::zero(),
                den: Poly::one(),
                guards,
            }));
        }
        let g = num.gcd(&den, b)?;
        let (num, den) = if g.is_constant() {
            (num, den)
        } else {
            if !Self::push_guard(&mut guards, &g, b)? {
                return Ok(BranchOut::Undefined);
            }
            (num.exact_div(&g, b)?, den.exact_div(&g, b)?)
        };
        let Some(lead) = den.leading().cloned() else {
            return Ok(BranchOut::Undefined);
        };
        let inv = Q::one().div(&lead, b)?;
        let num = num.scale(&inv, b)?;
        let den = den.scale(&inv, b)?;
        if num.degree().unwrap_or(0) > MAX_DEGREE || den.degree().unwrap_or(0) > MAX_DEGREE {
            return Ok(BranchOut::TooComplex);
        }
        Ok(BranchOut::Ok(Self { num, den, guards }))
    }

    pub(super) fn combine(self, op: &str, rhs: Self, b: &mut Budget) -> Result<BranchOut> {
        let mut guards = self.guards;
        for g in rhs.guards {
            if !Self::push_guard(&mut guards, &g, b)? {
                return Ok(BranchOut::Undefined);
            }
        }
        let (dn1, dd1) = (
            self.num.degree().unwrap_or(0),
            self.den.degree().unwrap_or(0),
        );
        let (dn2, dd2) = (rhs.num.degree().unwrap_or(0), rhs.den.degree().unwrap_or(0));
        let cap = MAX_DEGREE.saturating_mul(2);
        let (num, den) = match op {
            op::ADD | op::SUB => {
                if (dn1 + dd2).max(dn2 + dd1) > cap || dd1 + dd2 > cap {
                    return Ok(BranchOut::TooComplex);
                }
                let lhs = self.num.mul(&rhs.den, b)?;
                let r = rhs.num.mul(&self.den, b)?;
                (
                    if op == op::ADD {
                        lhs.add(&r, b)?
                    } else {
                        lhs.sub(&r, b)?
                    },
                    self.den.mul(&rhs.den, b)?,
                )
            }
            op::MUL => {
                if dn1 + dn2 > cap || dd1 + dd2 > cap {
                    return Ok(BranchOut::TooComplex);
                }
                (self.num.mul(&rhs.num, b)?, self.den.mul(&rhs.den, b)?)
            }
            op::DIV => {
                if !Self::push_guard(&mut guards, &rhs.den, b)?
                    || !Self::push_guard(&mut guards, &rhs.num, b)?
                {
                    return Ok(BranchOut::Undefined);
                }
                if dn1 + dd2 > cap || dd1 + dn2 > cap {
                    return Ok(BranchOut::TooComplex);
                }
                (self.num.mul(&rhs.den, b)?, self.den.mul(&rhs.num, b)?)
            }
            _ => return Err(Error::Unsupported("unsupported same-base operator")),
        };
        Self::normalize(num, den, guards, b)
    }

    fn negate(mut self, b: &mut Budget) -> Result<Self> {
        self.num = self.num.neg(b)?;
        Ok(self)
    }

    pub(in crate::lower) fn as_monomial(&self) -> Option<(Q, i32)> {
        let (nc, ne) = poly_as_monomial(&self.num)?;
        let (dc, de) = poly_as_monomial(&self.den)?;
        dc.is_one().then_some((nc, ne - de))
    }
}

pub(super) fn unit_monomial(deg: usize) -> Poly {
    let mut cs = vec![Q::zero(); deg + 1];
    cs[deg] = Q::one();
    Poly::from_coefficients(cs)
}

fn poly_as_monomial(p: &Poly) -> Option<(Q, i32)> {
    let cs = p.coefficients();
    let last = cs.len().checked_sub(1)?;
    cs[..last]
        .iter()
        .all(Q::is_zero)
        .then(|| Some((cs[last].clone(), i32::try_from(last).ok()?)))?
}

pub(super) fn stretch_poly(p: &Poly, factor: usize, b: &mut Budget) -> Result<Poly> {
    if p.is_zero() || factor == 1 {
        return Ok(p.clone());
    }
    let len = p.degree().unwrap_or(0).saturating_mul(factor) + 1;
    b.work(len as u64)?;
    b.reserve(len.saturating_mul(size_of::<Q>()))?;
    let mut cs = vec![Q::zero(); len];
    for (i, c) in p.coefficients().iter().enumerate() {
        if !c.is_zero() {
            cs[i * factor] = c.clone();
        }
    }
    Ok(Poly::from_coefficients(cs))
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct SameBase {
    pub(super) base: Fraction,
    pub(super) index: u32,
    pub(super) pos: Option<Branch>,
    pub(super) neg: Option<Branch>,
    pub(super) zero: Option<Q>,
}

impl SameBase {
    pub(super) fn duplicate(&self, b: &mut Budget) -> Result<Self> {
        Ok(Self {
            base: self.base.duplicate(b)?,
            index: self.index,
            pos: self.pos.as_ref().map(|x| x.duplicate(b)).transpose()?,
            neg: self.neg.as_ref().map(|x| x.duplicate(b)).transpose()?,
            zero: self.zero.clone(),
        })
    }

    pub(super) fn cuts(&self, cover: &mut Cover, b: &mut Budget) -> Result<()> {
        eliminate::cuts(self, true, cover, b)
    }

    pub(super) fn domain_cuts(&self, cover: &mut Cover, b: &mut Budget) -> Result<()> {
        eliminate::cuts(self, false, cover, b)
    }

    pub(super) fn negate(mut self, b: &mut Budget) -> Result<Self> {
        self.pos = self.pos.map(|x| x.negate(b)).transpose()?;
        self.neg = self.neg.map(|x| x.negate(b)).transpose()?;
        self.zero = self.zero.map(|z| z.neg());
        Ok(self)
    }

    pub(super) fn abs(mut self, b: &mut Budget) -> Result<Option<Self>> {
        for slot in [&mut self.pos, &mut self.neg] {
            let Some(br) = slot else { continue };
            let sn = eliminate::strip_zero_roots(&br.num);
            let sd = eliminate::strip_zero_roots(&br.den);
            if (!sn.is_constant() && eliminate::positive_root_count(&sn.square_free(b)?, b)? > 0)
                || (!sd.is_constant()
                    && eliminate::positive_root_count(&sd.square_free(b)?, b)? > 0)
            {
                return Ok(None);
            }
            if !sn.is_zero() && sn.coefficient(0).sign().is_lt() != sd.coefficient(0).sign().is_lt()
            {
                br.num = br.num.neg(b)?;
            }
        }
        self.zero = self.zero.map(|z| z.abs());
        Ok(Some(self))
    }

    pub(super) fn from_value(form: Form, f: &Fraction, b: &mut Budget) -> Result<Option<Self>> {
        if f.nowhere()
            || f.numerator().is_zero()
            || usize::try_from(form.a).unwrap_or(usize::MAX) > MAX_DEGREE
        {
            return Ok(None);
        }
        let (base, index, pos_sign, neg_sign) =
            if let Some((h0, m, sign)) = power::extract_base_root(f, form.b, b)? {
                let ps = if sign > 0 {
                    form.signs[1]
                } else {
                    form.signs[0]
                };
                let ns = if (sign > 0) == m.is_multiple_of(2) {
                    form.signs[1]
                } else {
                    form.signs[0]
                };
                (h0, form.b / m, ps, ns)
            } else {
                (f.duplicate(b)?, form.b, form.signs[1], form.signs[0])
            };
        if index > MAX_INDEX {
            return Ok(None);
        }
        let exp = i32::try_from(form.a).unwrap_or(i32::MAX);
        let one = Q::one();
        let pos = align::branch_from_signed(pos_sign, &one, exp, b)?;
        let neg = align::branch_from_signed(neg_sign, &one, exp, b)?;
        let zero = (!base.numerator().is_constant()).then(Q::zero);
        Ok(Some(Self {
            base,
            index,
            pos,
            neg,
            zero,
        }))
    }

    pub(super) fn power(mut self, p: i64, q: u32, b: &mut Budget) -> Result<Option<Self>> {
        if p == 0 {
            for slot in [&mut self.pos, &mut self.neg] {
                if let Some(br) = slot.take() {
                    let mut guards = br.guards;
                    if Branch::push_guard(&mut guards, &br.den, b)?
                        && Branch::push_guard(&mut guards, &br.num, b)?
                    {
                        *slot = Some(Branch {
                            num: Poly::one(),
                            den: Poly::one(),
                            guards,
                        });
                    }
                }
            }
            self.zero = self.zero.filter(|z| !z.is_zero()).map(|_| Q::one());
            return Ok(Some(self));
        }
        if q == 1 {
            return self.int_power(p, b);
        }
        self.frac_power(p, q, b)
    }

    fn int_power(mut self, p: i64, b: &mut Budget) -> Result<Option<Self>> {
        let n = p.unsigned_abs();
        for slot in [&mut self.pos, &mut self.neg] {
            if let Some(br) = slot.take() {
                let mut guards = br.guards;
                let (base_num, base_den) = if p < 0 {
                    if !Branch::push_guard(&mut guards, &br.den, b)?
                        || !Branch::push_guard(&mut guards, &br.num, b)?
                    {
                        continue;
                    }
                    (br.den, br.num)
                } else {
                    (br.num, br.den)
                };
                let dn = base_num.degree().unwrap_or(0).saturating_mul(n as usize);
                let dd = base_den.degree().unwrap_or(0).saturating_mul(n as usize);
                if dn > MAX_DEGREE || dd > MAX_DEGREE {
                    return Ok(None);
                }
                match Branch::normalize(base_num.pow(n, b)?, base_den.pow(n, b)?, guards, b)? {
                    BranchOut::Ok(v) => *slot = Some(v),
                    BranchOut::Undefined => *slot = None,
                    BranchOut::TooComplex => return Ok(None),
                }
            }
        }
        self.zero = match self.zero {
            Some(z) if !(z.is_zero() && p <= 0) => Some(z.pow(p, b)?),
            _ => None,
        };
        Ok(Some(self))
    }

    pub(super) fn to_quadratic(
        &self,
        cover: &mut Cover,
        b: &mut Budget,
    ) -> Result<Option<tower::Quotient>> {
        if self.index < 2 || !self.index.is_power_of_two() {
            return Ok(None);
        }
        let (branch, mode) = match (&self.pos, &self.neg) {
            (Some(p), None) => (p, 1i8),
            (None, Some(n)) => (n, -1i8),
            (Some(p), Some(n)) if p == n => (p, 0i8),
            _ => return Ok(None),
        };
        if let Some(z0) = &self.zero {
            let d0 = branch.den.coefficient(0);
            if d0.is_zero() || branch.num.coefficient(0).div(&d0, b)? != *z0 {
                return Ok(None);
            }
        }
        cover.domain(&self.base, b)?;
        cover.add(self.base.numerator(), b)?;
        let g = tower::Quotient::from_base_root(&self.base, self.index, mode, cover, b)?;
        let out = g.eval_rational(&branch.num, &branch.den, &branch.guards, cover, b)?;
        Ok(Some(out))
    }
}
