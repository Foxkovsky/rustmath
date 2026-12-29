//! Core `LogRat` representation, base canonicalization, powers, cuts, and
//! commensurable `a^{c_0 + k*log_r(N/D)}` collapse in `math-algebra`.
use super::super::exp::alg::{
    alg_binary, alg_constant_value, alg_domain_cuts, alg_scale, const_alg, copy_alg, is_algebraic,
    is_log_operand,
};
use super::super::exp::factored_add::scalar_const_power;
use super::super::exp::poly::{primitive_base, rat_pow_checked};
use super::super::{Budget, Cover, Error, Form, Fraction, Item, Poly, Q, Result};
use super::poly::{
    MAX_LOG_DEG, MAX_LOG_MERGE_EXP, factor_log_poly, poly_bits_ok, push_guard, subst_affine,
};
use malachite::base::num::arithmetic::traits::Gcd;
use math_kernel::op;

#[derive(Debug)]
pub(in crate::lower) enum LogBase {
    Natural,
    Prim(Q),
    Alg(Box<Item>),
}

impl LogBase {
    pub(super) fn duplicate(&self, b: &mut Budget) -> Result<Self> {
        match self {
            Self::Natural => Ok(Self::Natural),
            Self::Prim(r) => Ok(Self::Prim(r.clone())),
            Self::Alg(x) => Ok(Self::Alg(Box::new(copy_alg(x, b)?))),
        }
    }

    pub(super) fn same(&self, other: &Self, cover: &mut Cover, b: &mut Budget) -> Result<bool> {
        match (self, other) {
            (Self::Natural, Self::Natural) => Ok(true),
            (Self::Prim(a), Self::Prim(d)) => Ok(a == d),
            (Self::Alg(a), Self::Alg(d)) => {
                let Ok(diff) = alg_binary(cover, op::SUB, a, d, b) else {
                    return Ok(false);
                };
                Ok(alg_constant_value(&diff, b)?.is_some_and(|c| c.is_zero()))
            }
            _ => Ok(false),
        }
    }
}

#[derive(Debug)]
pub(in crate::lower) struct LogRat {
    pub(in crate::lower) base: LogBase,
    pub(in crate::lower) arg_num: Box<Item>,
    pub(in crate::lower) arg_den: Box<Item>,
    pub(in crate::lower) num: Poly,
    pub(in crate::lower) den: Poly,
    pub(super) guards: Vec<Poly>,
    pub(in crate::lower) invalid: bool,
}

pub(in crate::lower) enum ConstBaseKind {
    Invalid,
    One,
    PrimPower(Q, i64, u32),
    Other,
}

pub(in crate::lower) fn classify_const_base(item: &Item, b: &mut Budget) -> Result<ConstBaseKind> {
    let Some((sign, rad, num, den)) = scalar_const_power(item, b)? else {
        return Ok(ConstBaseKind::Other);
    };
    if sign <= 0 {
        return Ok(ConstBaseKind::Invalid);
    }
    if rad.is_one() || num == 0 {
        return Ok(ConstBaseKind::One);
    }
    let Some((prim, k)) = primitive_base(&rad, b)? else {
        return Ok(ConstBaseKind::Other);
    };
    let Some(p) = k.checked_mul(i64::from(num)) else {
        return Ok(ConstBaseKind::Other);
    };
    let g = p.unsigned_abs().gcd(u64::from(den));
    let g_i64 = i64::try_from(g).unwrap_or(1);
    let g_u32 = u32::try_from(g).unwrap_or(1);
    Ok(ConstBaseKind::PrimPower(prim, p / g_i64, den / g_u32))
}

pub(super) fn alg_int_pow(cover: &mut Cover, x: &Item, exp: u32, b: &mut Budget) -> Result<Item> {
    if exp == 0 {
        return Ok(const_alg(Q::one()));
    }
    if exp == 1 {
        return copy_alg(x, b);
    }
    cover.power(x, &const_alg(Q::from(i64::from(exp))), b)
}

fn one_alg() -> Item {
    const_alg(Q::one())
}

impl LogRat {
    pub(super) fn duplicate(&self, b: &mut Budget) -> Result<Self> {
        b.reserve(size_of::<Self>())?;
        Ok(Self {
            base: self.base.duplicate(b)?,
            arg_num: Box::new(copy_alg(&self.arg_num, b)?),
            arg_den: Box::new(copy_alg(&self.arg_den, b)?),
            num: self.num.clone(),
            den: self.den.clone(),
            guards: self.guards.clone(),
            invalid: self.invalid,
        })
    }

    pub(super) fn invalid_atom() -> Self {
        Self {
            base: LogBase::Natural,
            arg_num: Box::new(one_alg()),
            arg_den: Box::new(one_alg()),
            num: Poly::zero(),
            den: Poly::one(),
            guards: Vec::new(),
            invalid: true,
        }
    }

    pub(super) fn read_item(
        cover: &mut Cover,
        arg: &Item,
        base: Option<&Item>,
        b: &mut Budget,
    ) -> Result<Item> {
        if !is_log_operand(arg) || base.is_some_and(|x| !is_log_operand(x)) {
            return Err(Error::Unsupported("logarithms require algebraic operands"));
        }
        cover.needs_sign_domain = true;
        cover.compare(arg, &const_alg(Q::zero()), b)?;
        if let Some(base_item) = base {
            cover.compare(base_item, &const_alg(Q::zero()), b)?;
            cover.compare(base_item, &one_alg(), b)?;
            alg_domain_cuts(cover, base_item, b)?;
        }
        alg_domain_cuts(cover, arg, b)?;

        let Some(base_item) = base else {
            if matches!(classify_const_base(arg, b)?, ConstBaseKind::One) {
                return cover.require(&const_alg(Q::zero()), &[arg], b);
            }
            return Ok(Item::Log(Box::new(super::Log::Rat(Self {
                base: LogBase::Natural,
                arg_num: Box::new(copy_alg(arg, b)?),
                arg_den: Box::new(one_alg()),
                num: Poly::variable(),
                den: Poly::one(),
                guards: Vec::new(),
                invalid: false,
            }))));
        };

        let base_kind = classify_const_base(base_item, b)?;
        let arg_kind = classify_const_base(arg, b)?;
        Self::read_with_base(cover, arg, base_item, &base_kind, &arg_kind, b)
    }

    fn atom(base: LogBase, arg_num: Item, num: Poly, den: Poly, guards: Vec<Poly>) -> Item {
        Item::Log(Box::new(super::Log::Rat(Self {
            base,
            arg_num: Box::new(arg_num),
            arg_den: Box::new(one_alg()),
            num,
            den,
            guards,
            invalid: false,
        })))
    }

    fn read_with_base(
        cover: &mut Cover,
        arg: &Item,
        base_item: &Item,
        base_kind: &ConstBaseKind,
        arg_kind: &ConstBaseKind,
        b: &mut Budget,
    ) -> Result<Item> {
        if matches!(base_kind, ConstBaseKind::Other)
            && let Ok(diff) = alg_binary(cover, op::SUB, arg, base_item, b)
            && alg_constant_value(&diff, b)?.is_some_and(|c| c.is_zero())
        {
            return cover.require(&one_alg(), &[arg, base_item], b);
        }
        match (base_kind, arg_kind) {
            (ConstBaseKind::Invalid | ConstBaseKind::One, _) | (_, ConstBaseKind::Invalid) => {
                Ok(Item::Log(Box::new(super::Log::Rat(Self::invalid_atom()))))
            }
            (ConstBaseKind::PrimPower(..) | ConstBaseKind::Other, ConstBaseKind::One) => {
                cover.require(&const_alg(Q::zero()), &[arg, base_item], b)
            }
            (ConstBaseKind::PrimPower(rb, pb, qb), ConstBaseKind::PrimPower(ru, pu, qu))
                if rb == ru =>
            {
                let num = pu
                    .checked_mul(i64::from(*qb))
                    .ok_or(Error::Unsupported("log constant overflow"))?;
                let den = pb
                    .checked_mul(i64::from(*qu))
                    .ok_or(Error::Unsupported("log constant overflow"))?;
                let c = Item::Value(Form::PLAIN, Fraction::constant(Q::ratio(num, den)?));
                cover.require(&c, &[arg, base_item], b)
            }
            (ConstBaseKind::PrimPower(r, pb, qb), _) => {
                if let Some(res) =
                    super::try_collapse_exp_arg(cover, arg, base_item, r, *pb, *qb, b)?
                {
                    return Ok(res);
                }
                let scale = Q::ratio(i64::from(*qb), *pb)?;
                Ok(Self::atom(
                    LogBase::Prim(r.clone()),
                    copy_alg(arg, b)?,
                    Poly::from_coefficients(vec![Q::zero(), scale]),
                    Poly::one(),
                    Vec::new(),
                ))
            }
            (ConstBaseKind::Other, ConstBaseKind::PrimPower(r, pu, qu)) => Ok(Self::atom(
                LogBase::Prim(r.clone()),
                copy_alg(base_item, b)?,
                Poly::constant(Q::ratio(*pu, i64::from(*qu))?),
                Poly::variable(),
                vec![Poly::variable()],
            )),
            _ => Ok(Self::atom(
                LogBase::Alg(Box::new(copy_alg(base_item, b)?)),
                copy_alg(arg, b)?,
                Poly::variable(),
                Poly::one(),
                Vec::new(),
            )),
        }
    }

    pub(super) fn constant_like(&self, c: Q, b: &mut Budget) -> Result<Self> {
        Ok(Self {
            base: self.base.duplicate(b)?,
            arg_num: Box::new(copy_alg(&self.arg_num, b)?),
            arg_den: Box::new(copy_alg(&self.arg_den, b)?),
            num: Poly::constant(c),
            den: Poly::one(),
            guards: Vec::new(),
            invalid: false,
        })
    }

    pub(super) fn normalize(mut self, b: &mut Budget) -> Result<Self> {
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
        let g = self.num.gcd(&self.den, b)?;
        if !g.is_constant() && !push_guard(&mut self.guards, &g, b)? {
            self.invalid = true;
            return Ok(self);
        }
        self.num = self.num.exact_div(&g, b)?;
        self.den = self.den.exact_div(&g, b)?;
        let lead = self.den.leading().ok_or(Error::DivisionByZero)?.clone();
        let inv = Q::one().div(&lead, b)?;
        self.num = self.num.scale(&inv, b)?;
        self.den = self.den.scale(&inv, b)?;
        if !poly_bits_ok(&self.num) || !poly_bits_ok(&self.den) {
            return Err(Error::Unsupported("logarithmic rational degree/bit budget"));
        }
        Ok(self)
    }

    pub(super) fn negate(mut self, b: &mut Budget) -> Result<Self> {
        self.num = self.num.neg(b)?;
        Ok(self)
    }

    pub(super) fn int_power(mut self, k: i64, b: &mut Budget) -> Result<Self> {
        if self.invalid {
            return Ok(self);
        }
        if k == 0 {
            if self.num.is_zero()
                || !push_guard(&mut self.guards, &self.num, b)?
                || !push_guard(&mut self.guards, &self.den, b)?
            {
                self.invalid = true;
                return Ok(self);
            }
            self.num = Poly::one();
            self.den = Poly::one();
            return Ok(self);
        }
        let mag = usize::try_from(k.unsigned_abs()).unwrap_or(usize::MAX);
        let max_d = self
            .num
            .degree()
            .unwrap_or(0)
            .max(self.den.degree().unwrap_or(0));
        if max_d.saturating_mul(mag) > MAX_LOG_DEG {
            return Err(Error::Unsupported("logarithmic power degree limit"));
        }
        if k < 0 {
            if self.num.is_zero()
                || !push_guard(&mut self.guards, &self.num, b)?
                || !push_guard(&mut self.guards, &self.den, b)?
            {
                self.invalid = true;
                return Ok(self);
            }
            std::mem::swap(&mut self.num, &mut self.den);
        }
        self.num = self.num.pow(mag as u64, b)?;
        self.den = self.den.pow(mag as u64, b)?;
        self.normalize(b)
    }

    pub(super) fn linear_parts(&self) -> Option<(Q, Q)> {
        if self.den.is_one() && self.guards.is_empty() && self.num.degree().unwrap_or(0) <= 1 {
            Some((self.num.coefficient(1), self.num.coefficient(0)))
        } else {
            None
        }
    }

    pub(super) fn apply_affine_subst(
        &mut self,
        p: i64,
        k: i64,
        q: u32,
        b: &mut Budget,
    ) -> Result<bool> {
        let Some(num) = subst_affine(&self.num, p, k, q, b)? else {
            return Ok(false);
        };
        let Some(den) = subst_affine(&self.den, p, k, q, b)? else {
            return Ok(false);
        };
        let mut guards = Vec::with_capacity(self.guards.len());
        for g in &self.guards {
            let Some(sg) = subst_affine(g, p, k, q, b)? else {
                return Ok(false);
            };
            if !push_guard(&mut guards, &sg, b)? {
                return Ok(false);
            }
        }
        self.num = num;
        self.den = den;
        self.guards = guards;
        Ok(true)
    }

    /// Collapses `a^{c_0 + k * log_r(N/D)} = r^{(p_a/q_a) c_0} * (N/D)^{(p_a/q_a) k}`
    /// when `a = r^{p_a/q_a}` shares primitive base `r` with a linear `LogRat`.
    pub(in crate::lower) fn try_exp_collapse(
        &self,
        cover: &mut Cover,
        base_item: &Item,
        r_a: &Q,
        p_a: i64,
        q_a: u32,
        b: &mut Budget,
    ) -> Result<Option<Item>> {
        if self.invalid {
            return Ok(None);
        }
        let LogBase::Prim(r_l) = &self.base else {
            return Ok(None);
        };
        if r_l != r_a {
            return Ok(None);
        }
        let Some((k, c0)) = self.linear_parts() else {
            return Ok(None);
        };
        let scale_a = Q::ratio(p_a, i64::from(q_a))?;
        let eff_k = k.mul(&scale_a, b)?;
        let eff_c = c0.mul(&scale_a, b)?;
        let (Some((en, ed)), Some((sn, sd))) = (eff_k.exponent(), eff_c.exponent()) else {
            return Ok(None);
        };
        let Some(lcm_d) = (u64::from(ed) / u64::from(ed.gcd(sd))).checked_mul(u64::from(sd)) else {
            return Ok(None);
        };
        let nested = !is_algebraic(&self.arg_num) || !is_algebraic(&self.arg_den);
        if (nested && (ed > 1 || sd > 1))
            || en.unsigned_abs() > MAX_LOG_MERGE_EXP as u64
            || ed > MAX_LOG_MERGE_EXP as u32
            || sn.unsigned_abs() > MAX_LOG_MERGE_EXP as u64
            || sd > 8
            || lcm_d > MAX_LOG_MERGE_EXP as u64
        {
            return Ok(None);
        }
        let Some(r_sn) = rat_pow_checked(r_a, sn, b)? else {
            return Ok(None);
        };
        let coeff_item = if sd == 1 {
            const_alg(r_sn)
        } else {
            cover.raise(&const_alg(r_sn), &Q::ratio(1, i64::from(sd))?, b)?
        };
        alg_domain_cuts(cover, base_item, b)?;
        cover.needs_sign_domain = true;
        if en == 0 {
            return Ok(Some(coeff_item));
        }
        let u = alg_binary(cover, op::DIV, &self.arg_num, &self.arg_den, b)?;
        let u_pow = cover.power(&u, &const_alg(eff_k), b)?;
        let prod = alg_binary(cover, op::MUL, &coeff_item, &u_pow, b)?;
        Ok(Some(prod))
    }

    fn emit_poly_cuts(&self, cover: &mut Cover, poly: &Poly, b: &mut Budget) -> Result<()> {
        if poly.is_constant() {
            return Ok(());
        }
        let Some((roots, _)) = factor_log_poly(poly, b)? else {
            return Err(Error::Unsupported(
                "logarithmic polynomial has non-rational or out-of-budget roots",
            ));
        };
        for ((p, q), _) in roots {
            self.emit_root_cut(cover, p, q, b)?;
        }
        Ok(())
    }

    fn emit_root_cut(&self, cover: &mut Cover, p: i64, q: u32, b: &mut Budget) -> Result<()> {
        let lhs = alg_int_pow(cover, &self.arg_num, q, b)?;
        let den_q = alg_int_pow(cover, &self.arg_den, q, b)?;
        if p == 0 {
            return cover.compare(&lhs, &den_q, b);
        }
        match &self.base {
            LogBase::Natural => Err(Error::Unsupported("transcendental natural log level")),
            LogBase::Prim(r) => {
                let Some(c) = rat_pow_checked(r, p, b)? else {
                    return Err(Error::Unsupported("logarithmic level bit budget"));
                };
                let rhs = alg_scale(cover, &den_q, &c, b)?;
                cover.compare(&lhs, &rhs, b)
            }
            LogBase::Alg(base_item) => {
                if p.unsigned_abs() > MAX_LOG_MERGE_EXP as u64 {
                    return Err(Error::Unsupported("variable-base log level limit"));
                }
                let bp = alg_int_pow(cover, base_item, p.unsigned_abs() as u32, b)?;
                if p > 0 {
                    let rhs = alg_binary(cover, op::MUL, &den_q, &bp, b)?;
                    cover.compare(&lhs, &rhs, b)
                } else {
                    let l_scaled = alg_binary(cover, op::MUL, &lhs, &bp, b)?;
                    cover.compare(&l_scaled, &den_q, b)
                }
            }
        }
    }

    pub(super) fn domain_cuts(&self, cover: &mut Cover, b: &mut Budget) -> Result<()> {
        cover.needs_sign_domain = true;
        if self.invalid {
            return Ok(());
        }
        for g in &self.guards {
            self.emit_poly_cuts(cover, g, b)?;
        }
        self.emit_poly_cuts(cover, &self.den, b)
    }

    pub(super) fn cuts(&self, cover: &mut Cover, b: &mut Budget) -> Result<()> {
        self.domain_cuts(cover, b)?;
        if !self.invalid && !self.num.is_zero() {
            self.emit_poly_cuts(cover, &self.num, b)?;
        }
        Ok(())
    }
}
