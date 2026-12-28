//! Exact algebraic alignment of logarithmic atoms (`log_{B2}(A2)` expressed in
//! terms of `l = log_{B1}(A1)`), polynomial composition, and rational root splitting.
use super::super::{Error, Form, Item, Partition, Poly, Q, Result};
use super::{LEVEL, ratio};
use math_kernel::Budget;

pub(super) const MAX_DEGREE: usize = 16;
const MAX_ARG_POWER: u64 = 8;

pub(super) fn same_item(a: &Item, d: &Item) -> bool {
    match (a, d) {
        (Item::Value(k1, f1), Item::Value(k2, f2)) => k1 == k2 && f1 == f2,
        (Item::SameBase(x), Item::SameBase(y)) => x == y,
        (Item::Quadratic(x), Item::Quadratic(y)) => x == y,
        _ => false,
    }
}

pub(super) fn ratio_opt(a: Option<&Item>, d: Option<&Item>, b: &mut Budget) -> Result<Option<Q>> {
    match (a, d) {
        (None, None) => Ok(Some(Q::one())),
        (Some(x), Some(y)) => x.log_factor(y, b),
        _ => Ok(None),
    }
}

fn poly_const_ratio(lhs: &Poly, rhs: &Poly, b: &mut Budget) -> Result<Option<Q>> {
    if lhs.is_zero() || rhs.is_zero() || lhs.degree() != rhs.degree() {
        return Ok(None);
    }
    let (Some(la), Some(ld)) = (lhs.leading(), rhs.leading()) else {
        return Ok(None);
    };
    let c = la.div(ld, b)?;
    Ok((lhs == &rhs.scale(&c, b)?).then_some(c))
}

/// Check if `x == c * y^m` for positive rational `c` and nonzero integer `m`.
fn power_relation(x: &Item, y: &Item, b: &mut Budget) -> Result<Option<(Q, i32)>> {
    if same_item(x, y) {
        return Ok(Some((Q::one(), 1)));
    }
    let (Item::Value(Form::PLAIN, fx), Item::Value(Form::PLAIN, fy)) = (x, y) else {
        return Ok(None);
    };
    if fy.as_scalar(b)?.is_some() {
        return Ok(None);
    }
    for m in 1..=MAX_ARG_POWER {
        b.work(1)?;
        let yp_n = fy.numerator().pow(m, b)?;
        let yp_d = fy.denominator().pow(m, b)?;
        if let Some(c) = poly_const_ratio(
            &fx.numerator().mul(&yp_d, b)?,
            &yp_n.mul(fx.denominator(), b)?,
            b,
        )? && c.sign().is_gt()
        {
            return Ok(Some((c, m as i32)));
        }
        if let Some(c) = poly_const_ratio(
            &fx.numerator().mul(&yp_n, b)?,
            &yp_d.mul(fx.denominator(), b)?,
            b,
        )? && c.sign().is_gt()
        {
            return Ok(Some((c, -(m as i32))));
        }
    }
    Ok(None)
}

fn const_log(c: &Q, base: Option<&Item>, b: &mut Budget) -> Result<Option<Q>> {
    if c.is_one() {
        return Ok(Some(Q::zero()));
    }
    let Some(base_item) = base else {
        return Ok(None);
    };
    let Some(bv) = base_item.plain_const(b)? else {
        return Ok(None);
    };
    ratio(c.clone(), bv, b)
}

/// Express `log_{base}(arg)` as `(num(l), den(l))` in `l = log_{tpl_base}(tpl_arg)`.
pub(super) fn express_atom_in_template(
    arg: &Item,
    base: Option<&Item>,
    tpl_arg: &Item,
    tpl_base: Option<&Item>,
    b: &mut Budget,
) -> Result<Option<(Poly, Poly)>> {
    if let Some(kb) = ratio_opt(base, tpl_base, b)? {
        if let Some((c, m)) = power_relation(arg, tpl_arg, b)?
            && let Some(s) = const_log(&c, tpl_base, b)?
        {
            let slope = Q::from(i64::from(m)).div(&kb, b)?;
            let shift = s.div(&kb, b)?;
            return Ok(Some((
                Poly::from_coefficients(vec![shift, slope]),
                Poly::one(),
            )));
        }
        if let Some((c, m)) = power_relation(tpl_arg, arg, b)?
            && let Some(s) = const_log(&c, tpl_base, b)?
        {
            let denom = Q::from(i64::from(m)).mul(&kb, b)?;
            let slope = Q::one().div(&denom, b)?;
            let shift = s.neg().div(&denom, b)?;
            return Ok(Some((
                Poly::from_coefficients(vec![shift, slope]),
                Poly::one(),
            )));
        }
    }
    if let (Some(b_cur), Some(b_tpl)) = (base, tpl_base)
        && let Some(ka) = arg.log_factor(b_tpl, b)?
    {
        if let Some((c, m)) = power_relation(b_cur, tpl_arg, b)?
            && let Some(s) = const_log(&c, Some(b_tpl), b)?
        {
            let den = Poly::from_coefficients(vec![s, Q::from(i64::from(m))]);
            return Ok(Some((Poly::constant(ka), den)));
        }
        if let Some((c, m)) = power_relation(tpl_arg, b_cur, b)?
            && let Some(s) = const_log(&c, Some(b_tpl), b)?
        {
            let num = Poly::constant(ka.mul(&Q::from(i64::from(m)), b)?);
            let den = Poly::from_coefficients(vec![s.neg(), Q::one()]);
            return Ok(Some((num, den)));
        }
    }
    Ok(None)
}

pub(super) fn push_guard(guards: &mut Vec<Poly>, p: &Poly, b: &mut Budget) -> Result<bool> {
    if p.is_zero() {
        return Ok(false);
    }
    if p.is_constant() {
        return Ok(true);
    }
    let sf = p.square_free(b)?;
    if !guards.contains(&sf) {
        b.reserve(96)?;
        guards.push(sf);
    }
    Ok(true)
}

pub(super) fn has_real_root(p: &Poly, b: &mut Budget) -> Result<bool> {
    if p.is_constant() {
        return Ok(false);
    }
    Ok(!Partition::isolate([p], b)?.roots.is_empty())
}

pub(super) fn extract_rational_roots(p: &Poly, b: &mut Budget) -> Result<Vec<(Q, usize)>> {
    if p.is_zero() || p.is_constant() {
        return Ok(Vec::new());
    }
    let factors = p.split_rational(b)?;
    if has_real_root(&factors.cofactor, b)? {
        return Err(Error::Unsupported(
            "logarithmic polynomial has an irrational real root",
        ));
    }
    Ok(factors.roots)
}

pub(super) fn compose_poly(
    p: &Poly,
    sub_n: &Poly,
    sub_d: &Poly,
    b: &mut Budget,
) -> Result<(Poly, Poly)> {
    let Some(deg) = p.degree() else {
        return Ok((Poly::zero(), Poly::one()));
    };
    if deg > MAX_DEGREE {
        return Err(LEVEL);
    }
    let mut num = Poly::zero();
    for (i, c) in p.coefficients().iter().enumerate() {
        if c.is_zero() {
            continue;
        }
        let pn = sub_n.pow(i as u64, b)?;
        let pd = sub_d.pow((deg - i) as u64, b)?;
        num = num.add(&pn.mul(&pd, b)?.scale(c, b)?, b)?;
    }
    let den = sub_d.pow(deg as u64, b)?;
    Ok((num, den))
}
