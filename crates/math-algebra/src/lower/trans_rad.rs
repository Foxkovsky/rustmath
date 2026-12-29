//! Checked `Abs`, `Sqrt`, and dyadic powers over `LogRat` and `Exp` in `math-algebra`,
//! reusing `tower::Quotient` via `cuts_with` / `root_with` / `subst_affine`.
use super::exp::Exp;
use super::exp::alg::{
    alg_binary, alg_constant_value, alg_domain_cuts, alg_scale, const_alg, copy_alg,
};
use super::exp::poly::{factor_exp_poly, primitive_base};
use super::logarithm::poly::factor_log_poly;
use super::logarithm::{LogBase, LogRat};
use super::tower::Quotient;
use super::{Budget, Cover, Error, Item, Poly, Q, Result};
use math_kernel::op;

#[derive(Debug)]
pub(in crate::lower) enum TransCoord {
    Log {
        base: LogBase,
        arg_num: Box<Item>,
        arg_den: Box<Item>,
    },
    Exp {
        scale_base: Q,
        scale_exp: Box<Item>,
        ratio_base: Q,
        ratio_exp: Box<Item>,
    },
}

pub(super) fn same_item(cover: &mut Cover, a: &Item, d: &Item, b: &mut Budget) -> Result<bool> {
    let Ok(diff) = alg_binary(cover, op::SUB, a, d, b) else {
        return Ok(false);
    };
    Ok(alg_constant_value(&diff, b)?.is_some_and(|c| c.is_zero()))
}

pub(super) fn canonical_scale(
    cover: &mut Cover,
    base: Q,
    exp: Item,
    b: &mut Budget,
) -> Result<(Q, Item)> {
    if base.is_one() || alg_constant_value(&exp, b)?.is_some_and(|c| c.is_zero()) {
        return Ok((Q::one(), const_alg(Q::zero())));
    }
    if let Some((r, k)) = primitive_base(&base, b)?
        && (r != base || k != 1)
    {
        return Ok((r, alg_scale(cover, &exp, &Q::from(k), b)?));
    }
    Ok((base, exp))
}

impl TransCoord {
    pub(super) fn duplicate(&self, b: &mut Budget) -> Result<Self> {
        match self {
            Self::Log {
                base,
                arg_num,
                arg_den,
            } => Ok(Self::Log {
                base: base.duplicate(b)?,
                arg_num: Box::new(copy_alg(arg_num, b)?),
                arg_den: Box::new(copy_alg(arg_den, b)?),
            }),
            Self::Exp {
                scale_base,
                scale_exp,
                ratio_base,
                ratio_exp,
            } => Ok(Self::Exp {
                scale_base: scale_base.clone(),
                scale_exp: Box::new(copy_alg(scale_exp, b)?),
                ratio_base: ratio_base.clone(),
                ratio_exp: Box::new(copy_alg(ratio_exp, b)?),
            }),
        }
    }

    pub(super) fn same(&self, cover: &mut Cover, other: &Self, b: &mut Budget) -> Result<bool> {
        match (self, other) {
            (
                Self::Log {
                    base: b1,
                    arg_num: n1,
                    arg_den: d1,
                },
                Self::Log {
                    base: b2,
                    arg_num: n2,
                    arg_den: d2,
                },
            ) => Ok(b1.same(b2, cover, b)?
                && same_item(cover, n1, n2, b)?
                && same_item(cover, d1, d2, b)?),
            (
                Self::Exp {
                    scale_base: sb1,
                    scale_exp: se1,
                    ratio_base: rb1,
                    ratio_exp: re1,
                },
                Self::Exp {
                    scale_base: sb2,
                    scale_exp: se2,
                    ratio_base: rb2,
                    ratio_exp: re2,
                },
            ) => Ok(sb1 == sb2
                && rb1 == rb2
                && same_item(cover, se1, se2, b)?
                && same_item(cover, re1, re2, b)?),
            _ => Ok(false),
        }
    }

    pub(super) fn emit_poly_cuts(
        &self,
        cover: &mut Cover,
        poly: &Poly,
        b: &mut Budget,
    ) -> Result<()> {
        if poly.is_zero() || poly.is_constant() {
            return Ok(());
        }
        match self {
            Self::Log {
                base,
                arg_num,
                arg_den,
            } => {
                let Some((roots, _)) = factor_log_poly(poly, b)? else {
                    return Err(Error::Unsupported(
                        "logarithmic radical polynomial has non-rational roots",
                    ));
                };
                for ((p, q), _) in roots {
                    cover.level(Q::ratio(p, i64::from(q))?, b)?;
                    LogRat::emit_root_cut_on(cover, base, arg_num, arg_den, p, q, b)?;
                }
                Ok(())
            }
            Self::Exp {
                ratio_base,
                ratio_exp,
                ..
            } => {
                if ratio_base.is_one() {
                    return Ok(());
                }
                let Some((roots, _)) = factor_exp_poly(poly, ratio_base, b)? else {
                    return Err(Error::Unsupported(
                        "exponential radical polynomial has non-algebraic roots",
                    ));
                };
                for (m, _) in roots {
                    cover.level(Q::from(m), b)?;
                    cover.compare(ratio_exp, &const_alg(Q::from(m)), b)?;
                }
                Ok(())
            }
        }
    }

    pub(super) fn domain_cuts(&self, cover: &mut Cover, b: &mut Budget) -> Result<()> {
        cover.needs_sign_domain = true;
        match self {
            Self::Log {
                base,
                arg_num,
                arg_den,
            } => {
                if let LogBase::Alg(b_item) = base {
                    alg_domain_cuts(cover, b_item, b)?;
                    cover.compare(b_item, &const_alg(Q::zero()), b)?;
                    cover.compare(b_item, &const_alg(Q::one()), b)?;
                }
                alg_domain_cuts(cover, arg_num, b)?;
                alg_domain_cuts(cover, arg_den, b)?;
                cover.compare(arg_num, &const_alg(Q::zero()), b)?;
                cover.compare(arg_den, &const_alg(Q::zero()), b)
            }
            Self::Exp {
                scale_exp,
                ratio_exp,
                ..
            } => {
                alg_domain_cuts(cover, scale_exp, b)?;
                alg_domain_cuts(cover, ratio_exp, b)
            }
        }
    }
}

#[derive(Debug)]
pub(in crate::lower) struct TransRad {
    pub(super) coord: TransCoord,
    pub(super) rad: Quotient,
}

impl TransRad {
    pub(in crate::lower) fn duplicate(&self, b: &mut Budget) -> Result<Self> {
        b.reserve(size_of::<Self>())?;
        Ok(Self {
            coord: self.coord.duplicate(b)?,
            rad: self.rad.duplicate(b)?,
        })
    }

    pub(in crate::lower) fn domain_cuts(&self, cover: &mut Cover, b: &mut Budget) -> Result<()> {
        self.coord.domain_cuts(cover, b)?;
        self.rad
            .den_cuts_with(&mut |p, b| self.coord.emit_poly_cuts(cover, p, b), b)
    }

    pub(in crate::lower) fn cuts(&self, cover: &mut Cover, b: &mut Budget) -> Result<()> {
        self.coord.domain_cuts(cover, b)?;
        self.rad
            .den_cuts_with(&mut |p, b| self.coord.emit_poly_cuts(cover, p, b), b)?;
        self.rad
            .cuts_with(&mut |p, b| self.coord.emit_poly_cuts(cover, p, b), b)
    }

    pub(in crate::lower) fn from_log_unary(
        cover: &mut Cover,
        lr: &LogRat,
        abs: bool,
        b: &mut Budget,
    ) -> Result<Self> {
        lr.domain_cuts(cover, b)?;
        let coord = TransCoord::Log {
            base: lr.base.duplicate(b)?,
            arg_num: Box::new(copy_alg(&lr.arg_num, b)?),
            arg_den: Box::new(copy_alg(&lr.arg_den, b)?),
        };
        let mut rad = Quotient::from_polys(lr.num.clone(), lr.den.clone(), b)?;
        rad = rad.root_with(abs, &mut |p, b| coord.emit_poly_cuts(cover, p, b), b)?;
        let out = Self { coord, rad };
        out.domain_cuts(cover, b)?;
        Ok(out)
    }

    pub(in crate::lower) fn from_log_power(
        cover: &mut Cover,
        lr: &LogRat,
        p: i64,
        q: u32,
        b: &mut Budget,
    ) -> Result<Self> {
        lr.domain_cuts(cover, b)?;
        let coord = TransCoord::Log {
            base: lr.base.duplicate(b)?,
            arg_num: Box::new(copy_alg(&lr.arg_num, b)?),
            arg_den: Box::new(copy_alg(&lr.arg_den, b)?),
        };
        let rad = Quotient::from_polys(lr.num.clone(), lr.den.clone(), b)?;
        Self { coord, rad }.power(cover, p, q, b)
    }

    pub(in crate::lower) fn from_exp_unary(
        cover: &mut Cover,
        e: &Exp,
        abs: bool,
        b: &mut Budget,
    ) -> Result<Self> {
        e.domain_cuts(cover, b)?;
        let raw_exp = if abs || e.scale_base.is_one() {
            copy_alg(&e.scale_exp, b)?
        } else {
            alg_scale(cover, &e.scale_exp, &Q::ratio(1, 2)?, b)?
        };
        let (scale_base, scale_exp) = canonical_scale(cover, e.scale_base.clone(), raw_exp, b)?;
        let coord = TransCoord::Exp {
            scale_base,
            scale_exp: Box::new(scale_exp),
            ratio_base: e.ratio_base.clone(),
            ratio_exp: Box::new(copy_alg(&e.ratio_exp, b)?),
        };
        let mut rad = Quotient::from_polys(e.num.clone(), e.den.clone(), b)?;
        rad = rad.root_with(abs, &mut |p, b| coord.emit_poly_cuts(cover, p, b), b)?;
        let out = Self { coord, rad };
        out.domain_cuts(cover, b)?;
        Ok(out)
    }

    pub(in crate::lower) fn unary(
        &self,
        cover: &mut Cover,
        op_name: &str,
        b: &mut Budget,
    ) -> Result<Self> {
        let mut out = self.duplicate(b)?;
        match op_name {
            op::NEG => {
                out.rad = out.rad.negative(b)?;
                Ok(out)
            }
            op::ABS | op::SQRT => {
                let abs = op_name == op::ABS;
                if !abs {
                    out.scale_exp_by(cover, 1, 2, b)?;
                }
                let coord = &out.coord;
                out.rad =
                    out.rad
                        .root_with(abs, &mut |p, b| coord.emit_poly_cuts(cover, p, b), b)?;
                out.domain_cuts(cover, b)?;
                Ok(out)
            }
            _ => Err(Error::Unsupported("unsupported trans-radical unary")),
        }
    }

    pub(in crate::lower) fn power(
        &self,
        cover: &mut Cover,
        p: i64,
        q: u32,
        b: &mut Budget,
    ) -> Result<Self> {
        if !q.is_power_of_two() || q > 4 || p.unsigned_abs() > 8 {
            return Err(Error::Unsupported("trans-radical power exponent limit"));
        }
        let mut out = self.duplicate(b)?;
        let coord = &out.coord;
        out.rad =
            out.rad
                .power_with(p, q, &mut |poly, b| coord.emit_poly_cuts(cover, poly, b), b)?;
        out.scale_exp_by(cover, p, i64::from(q), b)?;
        out.domain_cuts(cover, b)?;
        Ok(out)
    }

    fn scale_exp_by(&mut self, cover: &mut Cover, p: i64, q: i64, b: &mut Budget) -> Result<()> {
        if let TransCoord::Exp {
            scale_base,
            scale_exp,
            ..
        } = &mut self.coord
            && !scale_base.is_one()
        {
            if p == 0 {
                *scale_base = Q::one();
                **scale_exp = const_alg(Q::zero());
                return Ok(());
            }
            let ratio = Q::ratio(p, q)?;
            let ne = alg_scale(cover, scale_exp, &ratio, b)?;
            let (nb, nse) = canonical_scale(cover, scale_base.clone(), ne, b)?;
            *scale_base = nb;
            **scale_exp = nse;
        }
        Ok(())
    }
}

pub(in crate::lower) fn try_power(
    cover: &mut Cover,
    a: &Item,
    exponent: &Item,
    b: &mut Budget,
) -> Result<Option<Item>> {
    use super::exp::alg::plain_const_value;
    use super::logarithm::Log;
    if let Item::TransRad(tr) = a {
        let (p, q) = plain_const_value(exponent, b)?
            .and_then(|r| r.exponent())
            .ok_or(Error::Unsupported(
                "trans-radical power needs rational exponent",
            ))?;
        alg_domain_cuts(cover, exponent, b)?;
        return Ok(Some(Item::TransRad(Box::new(tr.power(cover, p, q, b)?))));
    }
    if let Item::Log(l) = a {
        let (p, q) = plain_const_value(exponent, b)?
            .and_then(|r| r.exponent())
            .ok_or(Error::Unsupported(
                "logarithmic power needs rational exponent",
            ))?;
        alg_domain_cuts(cover, exponent, b)?;
        if q == 1 {
            return Ok(Some(Item::Log(Box::new(l.int_power(p, b)?))));
        }
        let Log::Rat(lr) = l.as_ref() else {
            return Err(Error::Unsupported(
                "logarithmic power requires rational log",
            ));
        };
        return Ok(Some(Item::TransRad(Box::new(TransRad::from_log_power(
            cover, lr, p, q, b,
        )?))));
    }
    Ok(None)
}

pub(in crate::lower) fn try_call(
    cover: &mut Cover,
    name: &str,
    args: &[&Item],
    b: &mut Budget,
) -> Result<Option<Item>> {
    use super::logarithm::Log;
    let out = match (name, args) {
        (op::NEG | op::ABS | op::SQRT, [Item::TransRad(tr)]) => {
            Item::TransRad(Box::new(tr.unary(cover, name, b)?))
        }
        (op::IN, [Item::TransRad(tr), Item::Reals]) => {
            tr.domain_cuts(cover, b)?;
            Item::Predicate
        }
        (op::ABS | op::SQRT, [Item::Log(l)]) => {
            let Log::Rat(lr) = l.as_ref() else {
                return Err(Error::Unsupported("unsupported log radical"));
            };
            Item::TransRad(Box::new(TransRad::from_log_unary(
                cover,
                lr,
                name == op::ABS,
                b,
            )?))
        }
        (op::ABS, [Item::Exp(e)]) => {
            Item::TransRad(Box::new(TransRad::from_exp_unary(cover, e, true, b)?))
        }
        (op::SQRT, [Item::Exp(e)]) if !e.is_monomial() => {
            Item::TransRad(Box::new(TransRad::from_exp_unary(cover, e, false, b)?))
        }
        (op::ADD | op::SUB | op::MUL | op::DIV, [a, d])
            if matches!(a, Item::TransRad(_)) || matches!(d, Item::TransRad(_)) =>
        {
            TransRad::combine(cover, name, a, d, b)?
        }
        _ => return Ok(None),
    };
    Ok(Some(out))
}
