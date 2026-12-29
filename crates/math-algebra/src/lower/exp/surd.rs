//! Checked exponentials `N(t) / D(t)` in `t = B^{exp(x)} > 0` for constant
//! positive quadratic irrational base `B = a + b*sqrt(d) > 1` in `math-algebra`.
use super::super::{Budget, Cover, Error, Item, Poly, Q, Result};
use super::alg::{
    affine_relation, alg_binary, alg_domain_cuts, alg_scale, const_alg, copy_alg, is_exp_operand,
    plain_const_value, strict_const,
};
use super::poly::{
    MAX_ALIGN_SCALE, MAX_EXP_DEG, gcd_compress, poly_bits_ok, push_guard, rat_poly_int_power,
    strip_zero_roots, subst_monomial, unit_monomial,
};
use super::surd_base::{QuadBase, factor_surd_poly};
use super::surd_extract::{BaseExtract, eval_poly_at_quad, extract_base, extract_const_in_field};
use super::{Exp, Factored};
use malachite::base::num::arithmetic::traits::Gcd;
use math_kernel::op;

#[derive(Debug)]
pub(in crate::lower) struct SurdExp {
    pub(super) base: QuadBase,
    pub(super) exp: Box<Item>,
    pub(super) num: Poly,
    pub(super) den: Poly,
    pub(super) guards: Vec<Poly>,
    pub(super) invalid: bool,
}

fn combine_poly_frac(
    name: &str,
    a: &SurdExp,
    d: &SurdExp,
    guards: &mut Vec<Poly>,
    b: &mut Budget,
) -> Result<Option<(Poly, Poly)>> {
    let (num, den) = match name {
        op::ADD => (
            a.num.mul(&d.den, b)?.add(&d.num.mul(&a.den, b)?, b)?,
            a.den.mul(&d.den, b)?,
        ),
        op::SUB => (
            a.num.mul(&d.den, b)?.sub(&d.num.mul(&a.den, b)?, b)?,
            a.den.mul(&d.den, b)?,
        ),
        op::MUL => (a.num.mul(&d.num, b)?, a.den.mul(&d.den, b)?),
        op::DIV => {
            if !push_guard(guards, &d.den, b)? {
                return Ok(None);
            }
            (a.num.mul(&d.den, b)?, a.den.mul(&d.num, b)?)
        }
        _ => return Err(Error::Unsupported("unsupported surd exponential op")),
    };
    if num.degree().unwrap_or(0) > MAX_EXP_DEG || den.degree().unwrap_or(0) > MAX_EXP_DEG {
        return Err(Error::Unsupported("surd exponential degree limit"));
    }
    Ok(Some((num, den)))
}

impl SurdExp {
    pub(in crate::lower) fn duplicate(&self, b: &mut Budget) -> Result<Self> {
        b.reserve(size_of::<Self>())?;
        Ok(Self {
            base: self.base.clone(),
            exp: Box::new(copy_alg(&self.exp, b)?),
            num: self.num.clone(),
            den: self.den.clone(),
            guards: self.guards.clone(),
            invalid: self.invalid,
        })
    }

    pub(in crate::lower) fn negate(mut self, b: &mut Budget) -> Result<Self> {
        self.num = self.num.neg(b)?;
        Ok(self)
    }

    pub(super) fn try_from_power(
        cover: &mut Cover,
        base: &Item,
        exponent: &Item,
        b: &mut Budget,
    ) -> Result<Option<Item>> {
        if !is_exp_operand(exponent) {
            return Ok(None);
        }
        let Some(ext) = extract_base(base, b)? else {
            return Ok(None);
        };
        match ext {
            BaseExtract::RatRoot(r, root_den) => {
                let scaled = alg_scale(cover, exponent, &Q::ratio(1, i64::from(root_den))?, b)?;
                Ok(Some(Exp::from_const_base(cover, &r, &scaled, b)?))
            }
            BaseExtract::Surd(raw_base, s_num, s_den) => {
                let Some((canon_base, mult)) = raw_base.canonicalize(b)? else {
                    return Ok(None);
                };
                let scale_q = Q::ratio(s_num * mult, i64::from(s_den))?;
                let scaled = if scale_q.is_one() {
                    copy_alg(exponent, b)?
                } else {
                    alg_scale(cover, exponent, &scale_q, b)?
                };
                Ok(Some(Item::SurdExp(Box::new(Self {
                    base: canon_base,
                    exp: Box::new(scaled),
                    num: Poly::variable(),
                    den: Poly::one(),
                    guards: Vec::new(),
                    invalid: false,
                }))))
            }
        }
    }

    pub(super) fn normalize(mut self, cover: &mut Cover, b: &mut Budget) -> Result<Self> {
        if self.invalid || self.den.is_zero() || self.guards.iter().any(Poly::is_zero) {
            self.invalid = true;
            return Ok(self);
        }
        if self.num.is_zero() {
            if !push_guard(&mut self.guards, &self.den, b)? {
                self.invalid = true;
            }
            self.den = Poly::one();
            return Ok(self);
        }
        let common = self.num.gcd(&self.den, b)?;
        if !common.is_constant() && !push_guard(&mut self.guards, &common, b)? {
            self.invalid = true;
            return Ok(self);
        }
        self.num = self.num.exact_div(&common, b)?;
        self.den = self.den.exact_div(&common, b)?;
        let (a, pn) = strip_zero_roots(&self.num);
        let (d, pd) = strip_zero_roots(&self.den);
        let k = a.min(d);
        if k > 0 {
            self.num = if a > k {
                pn.mul(&unit_monomial(a - k), b)?
            } else {
                pn
            };
            self.den = if d > k {
                pd.mul(&unit_monomial(d - k), b)?
            } else {
                pd
            };
        }
        let (g, n, dp, gs) = gcd_compress(&self.num, &self.den, &self.guards, b)?;
        if g > 1 {
            self.num = n;
            self.den = dp;
            self.guards = gs;
            *self.exp = alg_scale(cover, &self.exp, &Q::from(i64::from(g)), b)?;
        }
        let lead = self.den.leading().ok_or(Error::DivisionByZero)?.clone();
        let inv = Q::one().div(&lead, b)?;
        self.num = self.num.scale(&inv, b)?;
        self.den = self.den.scale(&inv, b)?;
        if !poly_bits_ok(&self.num) || !poly_bits_ok(&self.den) {
            return Err(Error::Unsupported("surd exponential degree or bit budget"));
        }
        Ok(self)
    }

    fn is_unit_monomial(&self) -> bool {
        self.guards.is_empty() && self.den.is_one() && self.num == Poly::variable()
    }

    pub(super) fn power_item(
        &self,
        cover: &mut Cover,
        exponent: &Item,
        b: &mut Budget,
    ) -> Result<Self> {
        if let Some(c) = strict_const(exponent, b)? {
            if c.is_zero() {
                let mut out = self.duplicate(b)?;
                if out.num.is_zero()
                    || !push_guard(&mut out.guards, &out.num, b)?
                    || !push_guard(&mut out.guards, &out.den, b)?
                {
                    out.invalid = true;
                }
                out.num = Poly::one();
                out.den = Poly::one();
                return out.normalize(cover, b);
            }
            let (p, q) = c
                .exponent()
                .ok_or(Error::Unsupported("surd exponent out of range"))?;
            if q == 1 {
                return self.int_power(cover, p, b);
            }
            if self.is_unit_monomial() && q <= MAX_ALIGN_SCALE {
                let mut out = self.duplicate(b)?;
                *out.exp = alg_scale(cover, &out.exp, &c, b)?;
                return Ok(out);
            }
            return Err(Error::Unsupported("fractional power of surd exponential"));
        }
        if self.is_unit_monomial() && is_exp_operand(exponent) {
            let mut out = self.duplicate(b)?;
            let prod = alg_binary(cover, op::MUL, &out.exp, exponent, b)?;
            if !is_exp_operand(&prod) {
                return Err(Error::Unsupported(
                    "surd exponential nesting depth exceeded",
                ));
            }
            *out.exp = prod;
            return Ok(out);
        }
        Err(Error::Unsupported("unsupported surd exponential power"))
    }

    fn int_power(&self, cover: &mut Cover, k: i64, b: &mut Budget) -> Result<Self> {
        let mut out = self.duplicate(b)?;
        if !rat_poly_int_power(&mut out.num, &mut out.den, &mut out.guards, k, b)? {
            out.invalid = true;
            return Ok(out);
        }
        out.normalize(cover, b)
    }

    fn apply_power_subst(&mut self, power: i32, b: &mut Budget) -> Result<bool> {
        let (Some((rn, sn)), Some((rd, sd))) = (
            subst_monomial(&self.num, &Q::one(), power, b)?,
            subst_monomial(&self.den, &Q::one(), power, b)?,
        ) else {
            return Ok(false);
        };
        let mut gs = Vec::with_capacity(self.guards.len());
        for g in &self.guards {
            let Some((gp, _)) = subst_monomial(g, &Q::one(), power, b)? else {
                return Ok(false);
            };
            gs.push(gp);
        }
        let diff = sn - sd;
        self.num = if diff > 0 {
            rn.mul(&unit_monomial(diff as usize), b)?
        } else {
            rn
        };
        self.den = if diff < 0 {
            rd.mul(&unit_monomial((-diff) as usize), b)?
        } else {
            rd
        };
        self.guards = gs;
        Ok(true)
    }

    fn align_pair(
        lhs: &mut Self,
        rhs: &mut Self,
        cover: &mut Cover,
        b: &mut Budget,
    ) -> Result<bool> {
        let Some((b0, k1, k2)) = lhs.base.align_bases(&rhs.base, b)? else {
            return Ok(false);
        };
        let Some((alpha, beta)) = affine_relation(cover, &lhs.exp, &rhs.exp, b)? else {
            return Ok(false);
        };
        if !beta.is_zero() {
            return Ok(false);
        }
        let Some((u, v)) = alpha.exponent() else {
            return Ok(false);
        };
        if u == 0 || v == 0 || v > MAX_ALIGN_SCALE || u.unsigned_abs() > u64::from(MAX_ALIGN_SCALE)
        {
            return Ok(false);
        }
        let (Some(e1_raw), Some(e2_raw)) = (k1.checked_mul(i64::from(v)), k2.checked_mul(u)) else {
            return Ok(false);
        };
        let g_i64 = i64::try_from(e1_raw.unsigned_abs().gcd(e2_raw.unsigned_abs())).unwrap_or(1);
        let (e1, e2) = (e1_raw / g_i64, e2_raw / g_i64);
        if e1.unsigned_abs() > u64::from(MAX_ALIGN_SCALE)
            || e2.unsigned_abs() > u64::from(MAX_ALIGN_SCALE)
        {
            return Ok(false);
        }
        alg_domain_cuts(cover, &lhs.exp, b)?;
        alg_domain_cuts(cover, &rhs.exp, b)?;
        if (e1 != 1 && !lhs.apply_power_subst(e1 as i32, b)?)
            || (e2 != 1 && !rhs.apply_power_subst(e2 as i32, b)?)
        {
            return Ok(false);
        }
        let exp_scale = Q::ratio(g_i64, i64::from(v))?;
        let common_exp = if exp_scale.is_one() {
            copy_alg(&lhs.exp, b)?
        } else {
            alg_scale(cover, &lhs.exp, &exp_scale, b)?
        };
        lhs.base = b0.clone();
        rhs.base = b0;
        *lhs.exp = copy_alg(&common_exp, b)?;
        *rhs.exp = common_exp;
        Ok(true)
    }

    fn unpack_pair(
        cover: &mut Cover,
        lhs: &Item,
        rhs: &Item,
        b: &mut Budget,
    ) -> Result<Option<(Self, Self)>> {
        Ok(match (lhs, rhs) {
            (Item::SurdExp(l), Item::SurdExp(r)) => Some((l.duplicate(b)?, r.duplicate(b)?)),
            (Item::SurdExp(l), other) => {
                alg_domain_cuts(cover, other, b)?;
                let Some(c) = plain_const_value(other, b)? else {
                    return Ok(None);
                };
                Some((l.duplicate(b)?, l.constant_like(c, b)?))
            }
            (other, Item::SurdExp(r)) => {
                alg_domain_cuts(cover, other, b)?;
                let Some(c) = plain_const_value(other, b)? else {
                    return Ok(None);
                };
                Some((r.constant_like(c, b)?, r.duplicate(b)?))
            }
            _ => None,
        })
    }

    pub(in crate::lower) fn combine(
        cover: &mut Cover,
        name: &str,
        lhs: &Item,
        rhs: &Item,
        b: &mut Budget,
    ) -> Result<Item> {
        let Some((mut a, mut d)) = Self::unpack_pair(cover, lhs, rhs, b)? else {
            if matches!(name, op::MUL | op::DIV) {
                return Ok(Item::Factored(Box::new(Factored::combine(
                    name, lhs, rhs, b,
                )?)));
            }
            return Err(Error::Unsupported("incompatible surd exponential operands"));
        };
        if !Self::align_pair(&mut a, &mut d, cover, b)? {
            if matches!(name, op::MUL | op::DIV) {
                return Ok(Item::Factored(Box::new(Factored::combine(
                    name, lhs, rhs, b,
                )?)));
            }
            return Err(Error::Unsupported("incompatible surd exponential operands"));
        }
        let mut guards = a.guards.clone();
        for g in &d.guards {
            if !push_guard(&mut guards, g, b)? {
                a.invalid = true;
                return Ok(Item::SurdExp(Box::new(a)));
            }
        }
        let Some((num, den)) = combine_poly_frac(name, &a, &d, &mut guards, b)? else {
            a.invalid = true;
            return Ok(Item::SurdExp(Box::new(a)));
        };
        let out = Self {
            base: a.base,
            exp: a.exp,
            num,
            den,
            guards,
            invalid: a.invalid || d.invalid,
        }
        .normalize(cover, b)?;
        Ok(Item::SurdExp(Box::new(out)))
    }

    fn constant_like(&self, c: Q, b: &mut Budget) -> Result<Self> {
        Ok(Self {
            base: self.base.clone(),
            exp: Box::new(copy_alg(&self.exp, b)?),
            num: Poly::constant(c),
            den: Poly::one(),
            guards: Vec::new(),
            invalid: false,
        })
    }

    pub(in crate::lower) fn domain_cuts(&self, cover: &mut Cover, b: &mut Budget) -> Result<()> {
        cover.needs_sign_domain = true;
        alg_domain_cuts(cover, &self.exp, b)?;
        if self.invalid {
            return Ok(());
        }
        for p in std::iter::once(&self.den).chain(&self.guards) {
            let Some((roots, _)) = factor_surd_poly(p, &self.base, b)? else {
                return Err(Error::Unsupported("surd exponential hole not algebraic"));
            };
            for (m, _) in roots {
                cover.compare(&self.exp, &const_alg(Q::from(m)), b)?;
            }
        }
        Ok(())
    }

    pub(in crate::lower) fn cuts(&self, cover: &mut Cover, b: &mut Budget) -> Result<()> {
        self.domain_cuts(cover, b)?;
        if self.invalid || self.num.is_zero() {
            return Ok(());
        }
        let Some((roots, _)) = factor_surd_poly(&self.num, &self.base, b)? else {
            return Err(Error::Unsupported("surd exponential root not algebraic"));
        };
        for (m, _) in roots {
            cover.compare(&self.exp, &const_alg(Q::from(m)), b)?;
        }
        Ok(())
    }

    fn compare_quad_const(
        &self,
        cover: &mut Cover,
        c_a: &Q,
        c_b: &Q,
        b: &mut Budget,
    ) -> Result<()> {
        self.domain_cuts(cover, b)?;
        if self.invalid {
            return Ok(());
        }
        let a_poly = self.num.sub(&self.den.scale(c_a, b)?, b)?;
        let c_poly = self.den.scale(&c_b.neg(), b)?;
        if 2 * a_poly
            .degree()
            .unwrap_or(0)
            .max(c_poly.degree().unwrap_or(0))
            > MAX_EXP_DEG
        {
            return Err(Error::Unsupported("surd exponential norm degree limit"));
        }
        let norm = a_poly
            .mul(&a_poly, b)?
            .sub(&c_poly.mul(&c_poly, b)?.scale(&Q::from(self.base.d), b)?, b)?;
        let Some((roots, _)) = factor_surd_poly(&norm, &self.base, b)? else {
            return Err(Error::Unsupported("surd exponential root not algebraic"));
        };
        let dq = Q::from(self.base.d);
        for (m, _) in roots {
            let Some((ax, bx)) = self.base.pow_int(m, b)? else {
                continue;
            };
            let (va, vb) = eval_poly_at_quad(a_poly.coefficients(), (&ax, &bx), self.base.d, b)?;
            let (ca, cb) = eval_poly_at_quad(c_poly.coefficients(), (&ax, &bx), self.base.d, b)?;
            let tot_a = va.add(&cb.mul(&dq, b)?, b)?;
            let tot_b = vb.add(&ca, b)?;
            if tot_a.is_zero() && tot_b.is_zero() {
                cover.compare(&self.exp, &const_alg(Q::from(m)), b)?;
            }
        }
        Ok(())
    }

    pub(in crate::lower) fn compare(
        cover: &mut Cover,
        lhs: &Item,
        rhs: &Item,
        b: &mut Budget,
    ) -> Result<()> {
        if let Item::SurdExp(s) = lhs
            && let Some((ca, cb, d)) = extract_const_in_field(rhs, b)?
            && d == s.base.d
        {
            return s.compare_quad_const(cover, &ca, &cb, b);
        }
        if let Item::SurdExp(s) = rhs
            && let Some((ca, cb, d)) = extract_const_in_field(lhs, b)?
            && d == s.base.d
        {
            return s.compare_quad_const(cover, &ca, &cb, b);
        }
        let diff = Self::combine(cover, op::SUB, lhs, rhs, b)?;
        match diff {
            Item::SurdExp(s) => s.cuts(cover, b),
            _ => Err(Error::Unsupported("unexpected surd exponential compare")),
        }
    }
}
