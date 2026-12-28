//! Same-base logarithmic rational functions `P(l) / Q(l)` and `|P(l) / Q(l)|`
//! in a single atom `l = log_B(A(x))`, preserving cancelled denominator guards.
use super::super::{Cover, Error, Item, Poly, Q, Result};
use super::LEVEL;
use super::align::{
    MAX_DEGREE, compose_poly, express_atom_in_template, extract_rational_roots, has_real_root,
    push_guard, ratio_opt, same_item,
};
use super::product::{LinearTerm, LogProduct, emit_log_level_cut};
use math_kernel::{Budget, op};

#[derive(Debug)]
pub(super) struct LogRational {
    pub(super) base: Option<Item>,
    pub(super) arg: Item,
    pub(super) num: Poly,
    pub(super) den: Poly,
    pub(super) guards: Vec<Poly>,
    pub(super) abs: bool,
    pub(super) undefined: bool,
}

impl LogRational {
    pub(super) fn duplicate(&self, b: &mut Budget) -> Result<Self> {
        b.reserve(size_of::<Self>() + self.guards.len().saturating_mul(64))?;
        Ok(Self {
            base: self.base.as_ref().map(|x| x.scalar_copy(b)).transpose()?,
            arg: self.arg.scalar_copy(b)?,
            num: self.num.clone(),
            den: self.den.clone(),
            guards: self.guards.clone(),
            abs: self.abs,
            undefined: self.undefined,
        })
    }

    pub(super) fn atom(base: Option<Item>, arg: Item, b: &mut Budget) -> Result<Self> {
        b.reserve(size_of::<Self>())?;
        Ok(Self {
            base,
            arg,
            num: Poly::variable(),
            den: Poly::one(),
            guards: Vec::new(),
            abs: false,
            undefined: false,
        })
    }

    pub(super) fn constant_like(&self, c: Q, b: &mut Budget) -> Result<Self> {
        b.reserve(size_of::<Self>())?;
        Ok(Self {
            base: self.base.as_ref().map(|x| x.scalar_copy(b)).transpose()?,
            arg: self.arg.scalar_copy(b)?,
            num: Poly::constant(c),
            den: Poly::one(),
            guards: Vec::new(),
            abs: false,
            undefined: false,
        })
    }

    pub(super) fn negate(mut self, b: &mut Budget) -> Result<Self> {
        if self.abs {
            return Err(LEVEL);
        }
        self.num = self.num.neg(b)?;
        Ok(self)
    }

    pub(super) fn apply_abs(mut self) -> Self {
        self.abs = true;
        self
    }

    fn normalize(&mut self, b: &mut Budget) -> Result<()> {
        if self.undefined || self.den.is_zero() {
            self.undefined = true;
            self.num = Poly::zero();
            self.den = Poly::one();
            return Ok(());
        }
        if self.num.is_zero() {
            if !push_guard(&mut self.guards, &self.den, b)? {
                self.undefined = true;
            }
            self.den = Poly::one();
            return Ok(());
        }
        let g = self.num.gcd(&self.den, b)?;
        if !g.is_constant() {
            if !push_guard(&mut self.guards, &g, b)? {
                self.undefined = true;
                return Ok(());
            }
            self.num = self.num.exact_div(&g, b)?;
            self.den = self.den.exact_div(&g, b)?;
        }
        if let Some(lead) = self.den.leading().cloned() {
            let inv = Q::one().div(&lead, b)?;
            self.num = self.num.scale(&inv, b)?;
            self.den = self.den.scale(&inv, b)?;
        }
        if self.num.degree().unwrap_or(0) > MAX_DEGREE
            || self.den.degree().unwrap_or(0) > MAX_DEGREE
        {
            return Err(Error::Unsupported(
                "logarithmic rational degree exceeds limit",
            ));
        }
        Ok(())
    }

    pub(super) fn align_rational(&self, other: &Self, b: &mut Budget) -> Result<Option<Self>> {
        if same_item(&self.arg, &other.arg)
            && ratio_opt(self.base.as_ref(), other.base.as_ref(), b)?.is_some_and(|k| k.is_one())
        {
            return other.duplicate(b).map(Some);
        }
        let Some((sub_n, sub_d)) = express_atom_in_template(
            &other.arg,
            other.base.as_ref(),
            &self.arg,
            self.base.as_ref(),
            b,
        )?
        else {
            return Ok(None);
        };
        let mut out = Self {
            base: self.base.as_ref().map(|x| x.scalar_copy(b)).transpose()?,
            arg: self.arg.scalar_copy(b)?,
            num: Poly::zero(),
            den: Poly::one(),
            guards: Vec::new(),
            abs: other.abs,
            undefined: other.undefined,
        };
        if !push_guard(&mut out.guards, &sub_d, b)? {
            out.undefined = true;
            return Ok(Some(out));
        }
        let (nn, nd) = compose_poly(&other.num, &sub_n, &sub_d, b)?;
        let (dn, dd) = compose_poly(&other.den, &sub_n, &sub_d, b)?;
        out.num = nn.mul(&dd, b)?;
        out.den = nd.mul(&dn, b)?;
        for g in &other.guards {
            let (gn, _) = compose_poly(g, &sub_n, &sub_d, b)?;
            if !push_guard(&mut out.guards, &gn, b)? {
                out.undefined = true;
            }
        }
        out.normalize(b)?;
        Ok(Some(out))
    }

    pub(super) fn align_product(&self, prod: &LogProduct, b: &mut Budget) -> Result<Option<Self>> {
        if prod.alg.is_some()
            || (prod.top.len() != prod.bottom.len()
                && !(self.base.is_none() && prod.bottom.is_empty()))
        {
            return Ok(None);
        }
        let mut out = self.constant_like(prod.scale.clone(), b)?;
        for i in 0..prod.top.len() {
            let Some((an, ad)) = express_atom_in_template(
                &prod.top[i],
                prod.bottom.get(i),
                &self.arg,
                self.base.as_ref(),
                b,
            )?
            else {
                return Ok(None);
            };
            if !push_guard(&mut out.guards, &ad, b)? {
                out.undefined = true;
            }
            out.num = out.num.mul(&an, b)?;
            out.den = out.den.mul(&ad, b)?;
        }
        out.normalize(b)?;
        Ok(Some(out))
    }

    pub(super) fn binary(name: &str, l: &Self, r: &Self, b: &mut Budget) -> Result<Self> {
        if l.abs || r.abs {
            return Err(LEVEL);
        }
        let mut guards = l.guards.clone();
        let mut undefined = l.undefined || r.undefined;
        for g in &r.guards {
            if !push_guard(&mut guards, g, b)? {
                undefined = true;
            }
        }
        let (num, den) = match name {
            op::ADD => (
                l.num.mul(&r.den, b)?.add(&r.num.mul(&l.den, b)?, b)?,
                l.den.mul(&r.den, b)?,
            ),
            op::SUB => (
                l.num.mul(&r.den, b)?.sub(&r.num.mul(&l.den, b)?, b)?,
                l.den.mul(&r.den, b)?,
            ),
            op::MUL => (l.num.mul(&r.num, b)?, l.den.mul(&r.den, b)?),
            op::DIV => {
                if !push_guard(&mut guards, &r.den, b)? || !push_guard(&mut guards, &r.num, b)? {
                    undefined = true;
                }
                (l.num.mul(&r.den, b)?, l.den.mul(&r.num, b)?)
            }
            _ => return Err(LEVEL),
        };
        let mut out = Self {
            base: l.base.as_ref().map(|x| x.scalar_copy(b)).transpose()?,
            arg: l.arg.scalar_copy(b)?,
            num,
            den,
            guards,
            abs: false,
            undefined,
        };
        out.normalize(b)?;
        Ok(out)
    }

    pub(super) fn pow_int(mut self, n: i64, b: &mut Budget) -> Result<Self> {
        if n == 0 {
            if !push_guard(&mut self.guards, &self.num, b)?
                || !push_guard(&mut self.guards, &self.den, b)?
            {
                self.undefined = true;
            }
            self.num = Poly::one();
            self.den = Poly::one();
            self.abs = false;
            return Ok(self);
        }
        let mag = n.unsigned_abs();
        if mag as usize > MAX_DEGREE {
            return Err(Error::Unsupported("logarithmic power exceeds degree limit"));
        }
        if n < 0 && !push_guard(&mut self.guards, &self.num, b)? {
            self.undefined = true;
        }
        let (bn, bd) = if n < 0 {
            (self.den, self.num)
        } else {
            (self.num, self.den)
        };
        if bn.degree().unwrap_or(0).saturating_mul(mag as usize) > MAX_DEGREE
            || bd.degree().unwrap_or(0).saturating_mul(mag as usize) > MAX_DEGREE
        {
            return Err(Error::Unsupported("logarithmic power exceeds degree limit"));
        }
        self.num = bn.pow(mag, b)?;
        self.den = bd.pow(mag, b)?;
        if n % 2 == 0 {
            self.abs = false;
        }
        self.normalize(b)?;
        Ok(self)
    }

    pub(super) fn as_linear_term(&self, b: &mut Budget) -> Result<Option<LinearTerm>> {
        if self.abs || self.undefined || !self.guards.is_empty() || !self.den.is_one() {
            return Ok(None);
        }
        if self.num.degree() != Some(1) {
            return Ok(None);
        }
        Ok(Some(LinearTerm {
            scale: self.num.coefficient(1),
            base: self.base.as_ref().map(|x| x.scalar_copy(b)).transpose()?,
            arg: self.arg.scalar_copy(b)?,
            shift: self.num.coefficient(0),
        }))
    }

    pub(super) fn domain_cuts(&self, cover: &mut Cover, b: &mut Budget) -> Result<()> {
        cover.needs_sign_domain = true;
        cover.compare(&self.arg, &Item::number(0), b)?;
        cover.compare(&self.arg, &Item::number(1), b)?;
        if let Some(base) = &self.base {
            cover.compare(base, &Item::number(0), b)?;
            cover.compare(base, &Item::number(1), b)?;
        }
        for g in self.guards.iter().chain(std::iter::once(&self.den)) {
            self.emit_poly_cuts(g, cover, b)?;
        }
        Ok(())
    }

    fn emit_poly_cuts(&self, poly: &Poly, cover: &mut Cover, b: &mut Budget) -> Result<()> {
        for (r, _) in extract_rational_roots(poly, b)? {
            if r.is_zero() {
                cover.compare(&self.arg, &Item::number(1), b)?;
            } else if let Some(base) = &self.base {
                let inv = Q::one().div(&r, b)?;
                emit_log_level_cut(&self.arg, base, &inv, cover, b)?;
            } else {
                return Err(Error::Unsupported(
                    "natural logarithm requires a zero rational level",
                ));
            }
        }
        Ok(())
    }

    pub(super) fn compare_cuts(
        a: &Self,
        d: &Self,
        cover: &mut Cover,
        b: &mut Budget,
    ) -> Result<()> {
        a.domain_cuts(cover, b)?;
        d.domain_cuts(cover, b)?;
        if a.undefined || d.undefined {
            return Ok(());
        }
        let plain_l = Self {
            abs: false,
            ..a.duplicate(b)?
        };
        let plain_r = Self {
            abs: false,
            ..d.duplicate(b)?
        };
        match (a.abs, d.abs) {
            (false, false) => {
                let diff = Self::binary(op::SUB, &plain_l, &plain_r, b)?;
                diff.emit_poly_cuts(&diff.num, cover, b)
            }
            (true, true) => {
                let diff = Self::binary(op::SUB, &plain_l, &plain_r, b)?;
                let sum = Self::binary(op::ADD, &plain_l, &plain_r, b)?;
                diff.emit_poly_cuts(&diff.num, cover, b)?;
                sum.emit_poly_cuts(&sum.num, cover, b)
            }
            (true, false) => compare_abs_plain(&plain_l, &plain_r, cover, b),
            (false, true) => compare_abs_plain(&plain_r, &plain_l, cover, b),
        }
    }
}

fn compare_abs_plain(
    abs_side: &LogRational,
    plain_side: &LogRational,
    cover: &mut Cover,
    b: &mut Budget,
) -> Result<()> {
    plain_side.emit_poly_cuts(&plain_side.num, cover, b)?;
    if !plain_side.num.is_zero()
        && !has_real_root(&plain_side.num, b)?
        && !has_real_root(&plain_side.den, b)?
    {
        let ns = plain_side.num.leading().map_or(0, |c| c.sign() as i8);
        let ds = plain_side.den.leading().map_or(0, |c| c.sign() as i8);
        if ns * ds < 0 {
            return Ok(());
        }
    }
    if plain_side.num.is_zero() || has_real_root(&plain_side.num, b)? {
        abs_side.emit_poly_cuts(&abs_side.num, cover, b)?;
    }
    let diff = LogRational::binary(op::SUB, abs_side, plain_side, b)?;
    let sum = LogRational::binary(op::ADD, abs_side, plain_side, b)?;
    diff.emit_poly_cuts(&diff.num, cover, b)?;
    sum.emit_poly_cuts(&sum.num, cover, b)
}
