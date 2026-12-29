//! Binary combination, scale alignment, and comparison for `TransRad` in `math-cert`.
use super::exp::Factored;
use super::exp::alg::{
    alg_binary, alg_constant_value, alg_scale, const_alg, copy_alg, intersect_valid,
    plain_const_with_mask,
};
use super::exp::poly::{exact_log_int, rat_pow_checked};
use super::logarithm::{Log, LogRat};
use super::radical::Radical;
use super::trans_rad::{TransCoord, TransDomain, TransRad, canonical_scale, same_value};
use super::{CertError, Meter, Op, OrderingCell, Q, Result, SignDomain, Value};

fn match_exp_scale_shift(
    target: (&Q, &Value, &Q, &Value),
    other: (&Q, &Value),
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<(Q, i64)>> {
    let (sb1, se1, rb, re) = target;
    let (sb2, se2) = other;
    if sb1 == sb2 {
        if *sb1 == Q::one() {
            return Ok(Some((Q::one(), 0)));
        }
        if let Ok(diff) = alg_binary(Op::Subtract, se2, se1, line, m)
            && let Some(c) = alg_constant_value(&diff, line, m)?
            && let Ok((shift, 1)) = c.exponent()
            && shift.unsigned_abs() <= 16
            && let Some(q) = rat_pow_checked(sb1, shift, m)?
        {
            return Ok(Some((q, 0)));
        }
    }
    if *rb == Q::one() {
        return Ok(None);
    }
    if same_value(se1, re, line, m)? && same_value(se2, re, line, m)? {
        let ratio_b = sb2.checked_div(sb1, m.bits())?;
        if let Some(k) = exact_log_int(&ratio_b, rb, m)?
            && k.unsigned_abs() <= 4
        {
            return Ok(Some((Q::one(), k)));
        }
    }
    Ok(None)
}

fn combine_exp_scales(
    is_div: bool,
    lhs: (&Q, &Value),
    rhs: (&Q, &Value),
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<(Q, Value)>> {
    let (sb1, se1) = lhs;
    let (sb2, se2) = rhs;
    if *sb1 == Q::one() && *sb2 == Q::one() {
        return Ok(Some((Q::one(), const_alg(Q::zero(), line))));
    }
    if *sb1 == Q::one() {
        let exp = if is_div {
            let neg1 = Q::from_pair(-1, 1, m.bits())?;
            let Ok(ne) = alg_scale(se2, &neg1, line, m) else {
                return Ok(None);
            };
            ne
        } else {
            copy_alg(se2, m)?
        };
        return Ok(Some(canonical_scale(sb2.clone(), exp, line, m)?));
    }
    if *sb2 == Q::one() {
        return Ok(Some(canonical_scale(
            sb1.clone(),
            copy_alg(se1, m)?,
            line,
            m,
        )?));
    }
    if sb1 != sb2 {
        return Ok(None);
    }
    let op = if is_div { Op::Subtract } else { Op::Add };
    let Ok(exp) = alg_binary(op, se1, se2, line, m) else {
        return Ok(None);
    };
    Ok(Some(canonical_scale(sb1.clone(), exp, line, m)?))
}

impl TransRad {
    fn scale_rad_by_monomial(
        &self,
        rad: &mut Radical,
        q: &Q,
        k: i64,
        valid: &[bool],
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<()> {
        let mag = k.unsigned_abs() as usize;
        let (num, den) = if k >= 0 {
            let mut n = vec![Q::zero(); mag + 1];
            n[mag] = q.clone();
            (n, vec![Q::one()])
        } else {
            let mut d = vec![Q::zero(); mag + 1];
            d[mag] = Q::one();
            (vec![q.clone()], d)
        };
        let factor =
            Self::from_plain_on(self.coord.duplicate(m)?, num, den, valid.to_vec(), line, m)?;
        let td = TransDomain {
            coord: &self.coord,
            valid,
            line,
        };
        rad.binary(Op::Multiply, factor.rad, &td, m)
    }

    fn lift_trans_rad(
        &self,
        tr: &Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<Self>> {
        if self.coord.same(&tr.coord, line, m)? {
            return Ok(Some(tr.duplicate(m)?));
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
            && b1.same(b2, line, m)?
            && let Some((p, k, q)) = LogRat::align_raw_args(b1, (n2, d2), (n1, d1), line, m)?
        {
            let mut moved = tr.duplicate(m)?;
            if moved.rad.subst_affine(p, k, q, m)? {
                moved.coord = self.coord.duplicate(m)?;
                return Ok(Some(moved));
            }
        }
        Ok(None)
    }

    fn lift_add_sub(
        &self,
        v: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<Self>> {
        if let Value::TransRad(tr) = v {
            return self.lift_trans_rad(tr, line, m);
        }
        if let Some((c, mask)) = plain_const_with_mask(v, line, m)? {
            if !c.is_zero()
                && matches!(&self.coord, TransCoord::Exp { scale_base, .. } if *scale_base != Q::one())
            {
                return Ok(None);
            }
            let num = if c.is_zero() { vec![] } else { vec![c] };
            return Ok(Some(Self::from_plain_on(
                self.coord.duplicate(m)?,
                num,
                vec![Q::one()],
                mask,
                line,
                m,
            )?));
        }
        if let (
            TransCoord::Log {
                base,
                arg_num,
                arg_den,
            },
            Value::Log(lg),
        ) = (&self.coord, v)
            && let Log::Rat(lr) = lg.as_ref()
            && let Some(aligned) = lr.align_to_coord(base, arg_num, arg_den, line, m)?
        {
            let mask = aligned.defined_mask(line, m)?;
            return Ok(Some(Self::from_plain_on(
                self.coord.duplicate(m)?,
                aligned.num,
                aligned.den,
                mask,
                line,
                m,
            )?));
        }
        self.lift_exp_add_sub(v, line, m)
    }

    fn lift_exp_add_sub(
        &self,
        v: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<Self>> {
        let (
            TransCoord::Exp {
                scale_base,
                scale_exp,
                ratio_base,
                ratio_exp,
            },
            Value::Exp(e),
        ) = (&self.coord, v)
        else {
            return Ok(None);
        };
        let (eb, ee) = canonical_scale(e.scale_base.clone(), copy_alg(&e.scale_exp, m)?, line, m)?;
        let ratio_ok = e.ratio_base == Q::one()
            || (e.ratio_base == *ratio_base && same_value(&e.ratio_exp, ratio_exp, line, m)?);
        let Some((q, k)) = ratio_ok
            .then(|| {
                match_exp_scale_shift(
                    (scale_base, scale_exp, ratio_base, ratio_exp),
                    (&eb, &ee),
                    line,
                    m,
                )
            })
            .transpose()?
            .flatten()
        else {
            return Ok(None);
        };
        let mask = e.defined_mask(line, m)?;
        let mut lifted = Self::from_plain_on(
            self.coord.duplicate(m)?,
            e.num.clone(),
            e.den.clone(),
            mask.clone(),
            line,
            m,
        )?;
        if q != Q::one() || k != 0 {
            self.scale_rad_by_monomial(&mut lifted.rad, &q, k, &mask, line, m)?;
            lifted.sync_valid();
        }
        Ok(Some(lifted))
    }

    fn apply_binary_aligned(
        op: Op,
        mut la: Self,
        mut rb: Self,
        out_coord: TransCoord,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Value> {
        let valid_both = intersect_valid(&la.valid, &rb.valid, m)?;
        la.valid = valid_both.clone();
        la.rad.mask_all(&la.valid);
        if !la.valid.iter().any(|&ok| ok) {
            la.coord = out_coord;
            return Ok(Value::TransRad(Box::new(la)));
        }
        rb.valid = valid_both;
        rb.rad.mask_all(&rb.valid);
        let td = TransDomain {
            coord: &la.coord,
            valid: &la.valid,
            line,
        };
        la.rad.binary(op, rb.rad, &td, m)?;
        la.coord = out_coord;
        la.sync_valid();
        Ok(Value::TransRad(Box::new(la)))
    }

    fn mul_div_left(
        a: &Self,
        is_div: bool,
        b: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<(Self, Self, TransCoord)>> {
        if let Some((c, mask)) = plain_const_with_mask(b, line, m)? {
            let num = if c.is_zero() { vec![] } else { vec![c] };
            let rb =
                Self::from_plain_on(a.coord.duplicate(m)?, num, vec![Q::one()], mask, line, m)?;
            return Ok(Some((a.duplicate(m)?, rb, a.coord.duplicate(m)?)));
        }
        if let Value::TransRad(b_tr) = b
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
            && same_value(re1, re2, line, m)?
            && let Some((nsb, nse)) = combine_exp_scales(is_div, (sb1, se1), (sb2, se2), line, m)?
        {
            let out_coord = TransCoord::Exp {
                scale_base: nsb,
                scale_exp: Box::new(nse),
                ratio_base: rb1.clone(),
                ratio_exp: Box::new(copy_alg(re1, m)?),
            };
            return Ok(Some((a.duplicate(m)?, b_tr.duplicate(m)?, out_coord)));
        }
        if matches!(&a.coord, TransCoord::Log { .. })
            && let Some(rb) = a.lift_add_sub(b, line, m)?
        {
            return Ok(Some((a.duplicate(m)?, rb, a.coord.duplicate(m)?)));
        }
        Ok(None)
    }

    fn mul_div_right(
        a: &Value,
        is_div: bool,
        b: &Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<(Self, Self, TransCoord)>> {
        if let Some((c, mask)) = plain_const_with_mask(a, line, m)? {
            let num = if c.is_zero() { vec![] } else { vec![c] };
            let la =
                Self::from_plain_on(b.coord.duplicate(m)?, num, vec![Q::one()], mask, line, m)?;
            let mut out_coord = b.coord.duplicate(m)?;
            if is_div
                && let TransCoord::Exp {
                    scale_base,
                    scale_exp,
                    ..
                } = &mut out_coord
                && *scale_base != Q::one()
            {
                let neg1 = Q::from_pair(-1, 1, m.bits())?;
                let Ok(ne) = alg_scale(scale_exp, &neg1, line, m) else {
                    return Ok(None);
                };
                **scale_exp = ne;
            }
            return Ok(Some((la, b.duplicate(m)?, out_coord)));
        }
        if matches!(&b.coord, TransCoord::Log { .. })
            && let Some(la) = b.lift_add_sub(a, line, m)?
        {
            return Ok(Some((la, b.duplicate(m)?, b.coord.duplicate(m)?)));
        }
        Ok(None)
    }

    pub(in crate::real::expression) fn combine(
        op: Op,
        lhs: &Value,
        rhs: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Value> {
        if matches!(op, Op::Multiply | Op::Divide) {
            let is_div = op == Op::Divide;
            let hit = match (lhs, rhs) {
                (Value::TransRad(a), b) => Self::mul_div_left(a, is_div, b, line, m)?,
                (a, Value::TransRad(b)) => Self::mul_div_right(a, is_div, b, line, m)?,
                _ => None,
            };
            if let Some((la, rb, out_coord)) = hit {
                return Self::apply_binary_aligned(op, la, rb, out_coord, line, m);
            }
            return Ok(Value::Factored(Box::new(Factored::combine(
                op, lhs, rhs, line, m,
            )?)));
        }
        let pair = match (lhs, rhs) {
            (Value::TransRad(a), b) => a
                .lift_add_sub(b, line, m)?
                .map(|rb| Ok((a.duplicate(m)?, rb, a.coord.duplicate(m)?))),
            (a, Value::TransRad(b)) => b
                .lift_add_sub(a, line, m)?
                .map(|la| Ok((la, b.duplicate(m)?, b.coord.duplicate(m)?))),
            _ => None,
        }
        .transpose()?;
        if let Some((la, rb, out_coord)) = pair {
            return Self::apply_binary_aligned(op, la, rb, out_coord, line, m);
        }
        Err(CertError::UnsupportedOperator)
    }

    pub(in crate::real::expression) fn try_compare(
        a: &Value,
        b: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<Vec<OrderingCell>>> {
        let (tr, other, swapped) = match (a, b) {
            (Value::TransRad(tr), other) => (tr.as_ref(), other, false),
            (other, Value::TransRad(tr)) => (tr.as_ref(), other, true),
            _ => return Ok(None),
        };
        let Some(rhs) = tr.lift_add_sub(other, line, m)? else {
            return Ok(None);
        };
        let mut cells = tr.compare_aligned(&rhs, line, m)?;
        if swapped {
            for c in &mut cells {
                std::mem::swap(&mut c.left, &mut c.right);
                c.difference = -c.difference;
            }
        }
        Ok(Some(cells))
    }

    fn compare_aligned(
        &self,
        other: &Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<OrderingCell>> {
        let mut out: Vec<OrderingCell> = self
            .valid
            .iter()
            .zip(&other.valid)
            .map(|(&left, &right)| OrderingCell {
                left,
                right,
                difference: 0,
            })
            .collect();
        let valid_both = intersect_valid(&self.valid, &other.valid, m)?;
        if !valid_both.iter().any(|&ok| ok) {
            return Ok(out);
        }
        let td = TransDomain {
            coord: &self.coord,
            valid: &valid_both,
            line,
        };
        let mut a = self.rad.duplicate(m)?;
        let mut b = other.rad.duplicate(m)?;
        a.mask_all(&valid_both);
        b.mask_all(&valid_both);
        a.binary(Op::Subtract, b, &td, m)?;
        for (cell, diff) in out.iter_mut().zip(a.signed(&td, m)?) {
            if cell.left && cell.right {
                cell.difference = diff;
            }
        }
        Ok(out)
    }
}
