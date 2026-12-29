//! Binary combination, scale alignment, and comparison for `TransRad` in `math-algebra`.
use super::exp::Factored;
use super::exp::alg::{
    alg_binary, alg_constant_value, alg_domain_cuts, alg_scale, const_alg, copy_alg,
    plain_const_value,
};
use super::exp::poly::{exact_log_int, rat_pow_checked};
use super::logarithm::{Log, LogRat};
use super::tower::Quotient;
use super::trans_rad::{TransCoord, TransRad, canonical_scale, same_item};
use super::{Budget, Cover, Error, Item, Poly, Q, Result};
use math_kernel::op;

fn match_exp_scale_shift(
    cover: &mut Cover,
    target: (&Q, &Item, &Q, &Item),
    other: (&Q, &Item),
    b: &mut Budget,
) -> Result<Option<(Q, i64)>> {
    let (sb1, se1, rb, re) = target;
    let (sb2, se2) = other;
    if sb1 == sb2 {
        if sb1.is_one() {
            return Ok(Some((Q::one(), 0)));
        }
        if let Ok(diff) = alg_binary(cover, op::SUB, se2, se1, b)
            && let Some(c) = alg_constant_value(&diff, b)?
            && let Some(shift) = c.integer()
            && shift.unsigned_abs() <= 16
            && let Some(q) = rat_pow_checked(sb1, shift, b)?
        {
            return Ok(Some((q, 0)));
        }
    }
    if rb.is_one() {
        return Ok(None);
    }
    if same_item(cover, se1, re, b)? && same_item(cover, se2, re, b)? {
        let ratio_b = sb2.div(sb1, b)?;
        if let Some(k) = exact_log_int(&ratio_b, rb, b)?
            && k.unsigned_abs() <= 4
        {
            return Ok(Some((Q::one(), k)));
        }
    }
    Ok(None)
}

fn combine_exp_scales(
    cover: &mut Cover,
    is_div: bool,
    lhs: (&Q, &Item),
    rhs: (&Q, &Item),
    b: &mut Budget,
) -> Result<Option<(Q, Item)>> {
    let (sb1, se1) = lhs;
    let (sb2, se2) = rhs;
    if sb1.is_one() && sb2.is_one() {
        return Ok(Some((Q::one(), const_alg(Q::zero()))));
    }
    if sb1.is_one() {
        let exp = if is_div {
            let Ok(ne) = alg_scale(cover, se2, &Q::from(-1), b) else {
                return Ok(None);
            };
            ne
        } else {
            copy_alg(se2, b)?
        };
        return Ok(Some(canonical_scale(cover, sb2.clone(), exp, b)?));
    }
    if sb2.is_one() {
        return Ok(Some(canonical_scale(
            cover,
            sb1.clone(),
            copy_alg(se1, b)?,
            b,
        )?));
    }
    if sb1 != sb2 {
        return Ok(None);
    }
    let op_name = if is_div { op::SUB } else { op::ADD };
    let Ok(exp) = alg_binary(cover, op_name, se1, se2, b) else {
        return Ok(None);
    };
    Ok(Some(canonical_scale(cover, sb1.clone(), exp, b)?))
}

impl TransRad {
    fn scale_rad_by_monomial(
        &self,
        rad: Quotient,
        q: &Q,
        k: i64,
        cover: &mut Cover,
        b: &mut Budget,
    ) -> Result<Quotient> {
        let mag = k.unsigned_abs() as usize;
        let (num, den) = if k >= 0 {
            let mut n = vec![Q::zero(); mag + 1];
            n[mag] = q.clone();
            (Poly::from_coefficients(n), Poly::one())
        } else {
            let mut d = vec![Q::zero(); mag + 1];
            d[mag] = Q::one();
            (Poly::constant(q.clone()), Poly::from_coefficients(d))
        };
        let factor = Quotient::from_polys(num, den, b)?;
        rad.combine_quotient_with(
            op::MUL,
            factor,
            &mut |p, b| self.coord.emit_poly_cuts(cover, p, b),
            b,
        )
    }

    fn lift_add_sub(&self, cover: &mut Cover, item: &Item, b: &mut Budget) -> Result<Option<Self>> {
        if let Item::TransRad(tr) = item {
            if self.coord.same(cover, &tr.coord, b)? {
                return Ok(Some(tr.duplicate(b)?));
            }
            if let (
                TransCoord::Log {
                    base: b1,
                    arg_num: n1,
                    arg_den: d1,
                },
                TransCoord::Log {
                    base: b2,
                    arg_num: n2,
                    arg_den: d2,
                },
            ) = (&self.coord, &tr.coord)
                && b1.same(b2, cover, b)?
                && let Some((p, k, q)) = LogRat::align_raw_args(cover, b1, (n2, d2), (n1, d1), b)?
            {
                let mut moved = tr.duplicate(b)?;
                if moved.rad.subst_affine(p, k, q, b)? {
                    moved.coord = self.coord.duplicate(b)?;
                    return Ok(Some(moved));
                }
            }
            return Ok(None);
        }
        if let Some(c) = plain_const_value(item, b)? {
            if !c.is_zero()
                && matches!(&self.coord, TransCoord::Exp { scale_base, .. } if !scale_base.is_one())
            {
                return Ok(None);
            }
            alg_domain_cuts(cover, item, b)?;
            let rad = Quotient::from_polys(Poly::constant(c), Poly::one(), b)?;
            return Ok(Some(Self {
                coord: self.coord.duplicate(b)?,
                rad,
            }));
        }
        if let (
            TransCoord::Log {
                base,
                arg_num,
                arg_den,
            },
            Item::Log(lg),
        ) = (&self.coord, item)
            && let Log::Rat(lr) = lg.as_ref()
            && let Some(aligned) = lr.align_to_coord(cover, base, arg_num, arg_den, b)?
        {
            aligned.domain_cuts(cover, b)?;
            let rad = Quotient::from_polys(aligned.num, aligned.den, b)?;
            return Ok(Some(Self {
                coord: self.coord.duplicate(b)?,
                rad,
            }));
        }
        self.lift_exp_add_sub(cover, item, b)
    }

    fn lift_exp_add_sub(
        &self,
        cover: &mut Cover,
        item: &Item,
        b: &mut Budget,
    ) -> Result<Option<Self>> {
        let (
            TransCoord::Exp {
                scale_base,
                scale_exp,
                ratio_base,
                ratio_exp,
            },
            Item::Exp(e),
        ) = (&self.coord, item)
        else {
            return Ok(None);
        };
        let (eb, ee) = canonical_scale(cover, e.scale_base.clone(), copy_alg(&e.scale_exp, b)?, b)?;
        let ratio_ok = e.ratio_base.is_one()
            || (e.ratio_base == *ratio_base && same_item(cover, &e.ratio_exp, ratio_exp, b)?);
        let Some((q, k)) = ratio_ok
            .then(|| {
                match_exp_scale_shift(
                    cover,
                    (scale_base, scale_exp, ratio_base, ratio_exp),
                    (&eb, &ee),
                    b,
                )
            })
            .transpose()?
            .flatten()
        else {
            return Ok(None);
        };
        e.domain_cuts(cover, b)?;
        let mut rad = Quotient::from_polys(e.num.clone(), e.den.clone(), b)?;
        if !q.is_one() || k != 0 {
            rad = self.scale_rad_by_monomial(rad, &q, k, cover, b)?;
        }
        Ok(Some(Self {
            coord: self.coord.duplicate(b)?,
            rad,
        }))
    }

    fn apply_binary_aligned(
        cover: &mut Cover,
        op_name: &str,
        la: Self,
        rb: Self,
        out_coord: TransCoord,
        b: &mut Budget,
    ) -> Result<Item> {
        let rad = la.rad.combine_quotient_with(
            op_name,
            rb.rad,
            &mut |p, b| la.coord.emit_poly_cuts(cover, p, b),
            b,
        )?;
        let out = Self {
            coord: out_coord,
            rad,
        };
        out.domain_cuts(cover, b)?;
        Ok(Item::TransRad(Box::new(out)))
    }

    fn mul_div_left(
        cover: &mut Cover,
        a: &Self,
        is_div: bool,
        d: &Item,
        b: &mut Budget,
    ) -> Result<Option<(Self, Self, TransCoord)>> {
        if let Some(c) = plain_const_value(d, b)? {
            alg_domain_cuts(cover, d, b)?;
            let rb = Self {
                coord: a.coord.duplicate(b)?,
                rad: Quotient::from_polys(Poly::constant(c), Poly::one(), b)?,
            };
            return Ok(Some((a.duplicate(b)?, rb, a.coord.duplicate(b)?)));
        }
        if let Item::TransRad(b_tr) = d
            && let (
                TransCoord::Exp {
                    scale_base: sb1,
                    scale_exp: se1,
                    ratio_base: rb1,
                    ratio_exp: re1,
                },
                TransCoord::Exp {
                    scale_base: sb2,
                    scale_exp: se2,
                    ratio_base: rb2,
                    ratio_exp: re2,
                },
            ) = (&a.coord, &b_tr.coord)
            && rb1 == rb2
            && same_item(cover, re1, re2, b)?
            && let Some((nsb, nse)) = combine_exp_scales(cover, is_div, (sb1, se1), (sb2, se2), b)?
        {
            let out_coord = TransCoord::Exp {
                scale_base: nsb,
                scale_exp: Box::new(nse),
                ratio_base: rb1.clone(),
                ratio_exp: Box::new(copy_alg(re1, b)?),
            };
            return Ok(Some((a.duplicate(b)?, b_tr.duplicate(b)?, out_coord)));
        }
        if matches!(&a.coord, TransCoord::Log { .. })
            && let Some(rb) = a.lift_add_sub(cover, d, b)?
        {
            return Ok(Some((a.duplicate(b)?, rb, a.coord.duplicate(b)?)));
        }
        Ok(None)
    }

    fn mul_div_right(
        cover: &mut Cover,
        a: &Item,
        is_div: bool,
        d: &Self,
        b: &mut Budget,
    ) -> Result<Option<(Self, Self, TransCoord)>> {
        if let Some(c) = plain_const_value(a, b)? {
            alg_domain_cuts(cover, a, b)?;
            let la = Self {
                coord: d.coord.duplicate(b)?,
                rad: Quotient::from_polys(Poly::constant(c), Poly::one(), b)?,
            };
            let mut out_coord = d.coord.duplicate(b)?;
            if is_div
                && let TransCoord::Exp {
                    scale_base,
                    scale_exp,
                    ..
                } = &mut out_coord
                && !scale_base.is_one()
            {
                let Ok(ne) = alg_scale(cover, scale_exp, &Q::from(-1), b) else {
                    return Ok(None);
                };
                **scale_exp = ne;
            }
            return Ok(Some((la, d.duplicate(b)?, out_coord)));
        }
        if matches!(&d.coord, TransCoord::Log { .. })
            && let Some(la) = d.lift_add_sub(cover, a, b)?
        {
            return Ok(Some((la, d.duplicate(b)?, d.coord.duplicate(b)?)));
        }
        Ok(None)
    }

    pub(in crate::lower) fn combine(
        cover: &mut Cover,
        op_name: &str,
        lhs: &Item,
        rhs: &Item,
        b: &mut Budget,
    ) -> Result<Item> {
        if matches!(op_name, op::MUL | op::DIV) {
            let is_div = op_name == op::DIV;
            let hit = match (lhs, rhs) {
                (Item::TransRad(a), d) => Self::mul_div_left(cover, a, is_div, d, b)?,
                (a, Item::TransRad(d)) => Self::mul_div_right(cover, a, is_div, d, b)?,
                _ => None,
            };
            if let Some((la, rb, out_coord)) = hit {
                return Self::apply_binary_aligned(cover, op_name, la, rb, out_coord, b);
            }
            return Ok(Item::Factored(Box::new(Factored::combine(
                op_name, lhs, rhs, b,
            )?)));
        }
        let pair = match (lhs, rhs) {
            (Item::TransRad(a), d) => match a.lift_add_sub(cover, d, b)? {
                Some(rb) => Some((a.duplicate(b)?, rb, a.coord.duplicate(b)?)),
                None => None,
            },
            (a, Item::TransRad(d)) => match d.lift_add_sub(cover, a, b)? {
                Some(la) => Some((la, d.duplicate(b)?, d.coord.duplicate(b)?)),
                None => None,
            },
            _ => None,
        };
        if let Some((la, rb, out_coord)) = pair {
            return Self::apply_binary_aligned(cover, op_name, la, rb, out_coord, b);
        }
        Err(Error::Unsupported("incompatible trans-radical operands"))
    }

    pub(in crate::lower) fn try_compare(
        cover: &mut Cover,
        a: &Item,
        d: &Item,
        b: &mut Budget,
    ) -> Result<Option<()>> {
        let (tr, other) = match (a, d) {
            (Item::TransRad(tr), other) => (tr.as_ref(), other),
            (other, Item::TransRad(tr)) => (tr.as_ref(), other),
            _ => return Ok(None),
        };
        let Some(rhs) = tr.lift_add_sub(cover, other, b)? else {
            return Ok(None);
        };
        tr.domain_cuts(cover, b)?;
        rhs.domain_cuts(cover, b)?;
        let diff = tr.rad.duplicate(b)?.combine_quotient_with(
            op::SUB,
            rhs.rad,
            &mut |p, b| tr.coord.emit_poly_cuts(cover, p, b),
            b,
        )?;
        diff.cuts_with(&mut |p, b| tr.coord.emit_poly_cuts(cover, p, b), b)?;
        Ok(Some(()))
    }
}
