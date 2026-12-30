//! Constant quadratic surd extraction from `Item` (`Value(Form)` / `Quadratic`)
//! in `math-algebra`, including two-radical sums and denestable nested square roots.
use super::super::same_base::SameBase;
use super::super::{Budget, Cover, Form, Item, Q, Result};
use super::surd_base::{QuadBase, q_sign, square_free_radicand};
use crate::{Error, QuadraticHint};

pub(in crate::lower) enum BaseExtract {
    Surd(QuadBase, i64, u32),
    RatRoot(Q, u32),
}

type ConstQuadParts = (
    Vec<(Vec<(u8, Q)>, Vec<(u8, Q)>)>,
    Vec<(u8, Q)>,
    Vec<(u8, Q)>,
);

fn const_sum(s: &super::super::tower::Sum) -> Option<Vec<(u8, Q)>> {
    let mut out = Vec::with_capacity(s.0.len());
    for (&mask, poly) in &s.0 {
        if !poly.is_constant() {
            return None;
        }
        out.push((mask, poly.coefficient(0)));
    }
    Some(out)
}

fn quad_const_parts(q: &super::super::tower::Quotient) -> Option<ConstQuadParts> {
    let mut gens = Vec::with_capacity(q.squares.len());
    for g in &q.squares {
        gens.push((const_sum(&g.square)?, const_sum(&g.denominator)?));
    }
    Some((gens, const_sum(&q.num)?, const_sum(&q.den)?))
}

fn eval_terms_in_quad(
    terms: &[(u8, Q)],
    g0: (&Q, &Q),
    g1: Option<(&Q, &Q)>,
    d: i64,
    b: &mut Budget,
) -> Result<Option<(Q, Q)>> {
    let mut acc = (Q::zero(), Q::zero());
    for (mask, c) in terms {
        let mut term = (c.clone(), Q::zero());
        if mask & 1 != 0 {
            term = QuadBase::mul_elem((&term.0, &term.1), g0, d, b)?;
        }
        if mask & 2 != 0 {
            let Some(gv1) = g1 else { return Ok(None) };
            term = QuadBase::mul_elem((&term.0, &term.1), gv1, d, b)?;
        }
        if *mask >= 4 {
            return Ok(None);
        }
        acc.0 = acc.0.add(&term.0, b)?;
        acc.1 = acc.1.add(&term.1, b)?;
    }
    Ok(Some(acc))
}

fn coeff_at(terms: &[(u8, Q)], mask: u8) -> Option<&Q> {
    terms.iter().find(|(m, _)| *m == mask).map(|(_, q)| q)
}

fn extract_value_in_field(
    form: Form,
    f: &super::super::Fraction,
    b: &mut Budget,
) -> Result<Option<(Q, Q, i64)>> {
    if form == Form::PLAIN
        || f.guards().next().is_some()
        || f.nowhere()
        || form.b != 2
        || form.a == 0
        || form.a > 4
        || !f.numerator().is_constant()
        || !f.denominator().is_constant()
    {
        return Ok(None);
    }
    let den = f.denominator().coefficient(0);
    if den.is_zero() {
        return Ok(None);
    }
    let r = f.numerator().coefficient(0).div(&den, b)?;
    if !r.sign().is_gt() || form.signs[1] == 0 {
        return Ok(None);
    }
    let Some((fac, d)) = square_free_radicand(&r)? else {
        return Ok(None);
    };
    if d <= 1 {
        return Ok(None);
    }
    let base = QuadBase {
        a: Q::zero(),
        b: fac,
        d,
    };
    let Some((mut qa, mut qb)) = base.pow_int(i64::from(form.a), b)? else {
        return Ok(None);
    };
    if form.signs[1] < 0 {
        qa = qa.neg();
        qb = qb.neg();
    }
    Ok((!qb.is_zero()).then_some((qa, qb, d)))
}

fn extract_quad_in_field(
    (gens_raw, num_t, den_t): &ConstQuadParts,
    b: &mut Budget,
) -> Result<Option<(Q, Q, i64)>> {
    if gens_raw.is_empty() || gens_raw.len() > 2 {
        return Ok(None);
    }
    let mut gens = Vec::with_capacity(gens_raw.len());
    for (sq_t, dn_t) in gens_raw {
        if sq_t.len() != 1 || sq_t[0].0 != 0 || dn_t.len() != 1 || dn_t[0].0 != 0 {
            return Ok(None);
        }
        let sb = q_sign(&dn_t[0].1);
        if sb == 0 {
            return Ok(None);
        }
        let Some((f, d)) = square_free_radicand(&sq_t[0].1)? else {
            return Ok(None);
        };
        gens.push((if sb < 0 { f.neg() } else { f }, d));
    }
    let (d0, d1) = (gens[0].1, gens.get(1).map_or(1, |g| g.1));
    if d0 > 1 && d1 > 1 && d0 != d1 {
        return Ok(None);
    }
    let d = d0.max(d1);
    if d <= 1 {
        return Ok(None);
    }
    let to_pair = |(c, dj): &(Q, i64)| {
        if *dj == 1 {
            (c.clone(), Q::zero())
        } else {
            (Q::zero(), c.clone())
        }
    };
    let g0 = to_pair(&gens[0]);
    let g1 = gens.get(1).map(to_pair);
    let Some(num) = eval_terms_in_quad(
        num_t,
        (&g0.0, &g0.1),
        g1.as_ref().map(|(x, y)| (x, y)),
        d,
        b,
    )?
    else {
        return Ok(None);
    };
    let Some(den) = eval_terms_in_quad(
        den_t,
        (&g0.0, &g0.1),
        g1.as_ref().map(|(x, y)| (x, y)),
        d,
        b,
    )?
    else {
        return Ok(None);
    };
    let Some((qa, qb)) = QuadBase::div_elem((&num.0, &num.1), (&den.0, &den.1), d, b)? else {
        return Ok(None);
    };
    Ok((!qb.is_zero()).then_some((qa, qb, d)))
}

pub(super) fn eval_poly_at_quad(poly: &[Q], x: (&Q, &Q), d: i64, b: &mut Budget) -> Result<(Q, Q)> {
    let mut acc = (Q::zero(), Q::zero());
    for c in poly.iter().rev() {
        b.work(4)?;
        acc = QuadBase::mul_elem((&acc.0, &acc.1), x, d, b)?;
        acc.0 = acc.0.add(c, b)?;
    }
    Ok(acc)
}

fn extract_same_base_in_field(sb: &SameBase, b: &mut Budget) -> Result<Option<(Q, Q, i64)>> {
    if sb.index != 2 {
        return Ok(None);
    }
    let Some(br) = sb.pos.as_ref() else {
        return Ok(None);
    };
    if !br.guards.is_empty() || br.den.is_zero() {
        return Ok(None);
    }
    let Some(r) = sb.base.as_scalar(b)? else {
        return Ok(None);
    };
    let Some((f, d)) = square_free_radicand(&r)? else {
        return Ok(None);
    };
    if d <= 1 {
        return Ok(None);
    }
    let num = eval_poly_at_quad(br.num.coefficients(), (&Q::zero(), &f), d, b)?;
    let den = eval_poly_at_quad(br.den.coefficients(), (&Q::zero(), &f), d, b)?;
    let Some((qa, qb)) = QuadBase::div_elem((&num.0, &num.1), (&den.0, &den.1), d, b)? else {
        return Ok(None);
    };
    Ok((!qb.is_zero()).then_some((qa, qb, d)))
}

fn field_value(item: &Item, b: &mut Budget) -> Result<Option<(Q, Q, i64)>> {
    match item {
        Item::Value(form, f) => extract_value_in_field(*form, f, b),
        Item::SameBase(sb) => extract_same_base_in_field(sb, b),
        Item::Quadratic(q) => match quad_const_parts(q) {
            Some(parts) => extract_quad_in_field(&parts, b),
            None => Ok(None),
        },
        _ => Ok(None),
    }
}

fn extract_two_rad_base(
    (gens_raw, num_t, den_t): &ConstQuadParts,
    c0: &Q,
    d0: i64,
    b: &mut Budget,
) -> Result<Option<BaseExtract>> {
    let (sq1_t, dn1_t) = &gens_raw[1];
    if sq1_t.len() != 1
        || sq1_t[0].0 != 0
        || dn1_t.len() != 1
        || dn1_t[0].0 != 0
        || den_t.len() != 1
        || den_t[0].0 != 0
        || num_t.len() != 2
    {
        return Ok(None);
    }
    let (Some(p1), Some(p2)) = (coeff_at(num_t, 1), coeff_at(num_t, 2)) else {
        return Ok(None);
    };
    let sb1 = q_sign(&dn1_t[0].1);
    let q0 = &den_t[0].1;
    if sb1 == 0 || q0.is_zero() {
        return Ok(None);
    }
    let Some((f1, d1)) = square_free_radicand(&sq1_t[0].1)? else {
        return Ok(None);
    };
    if d1 <= 1 || d1 == d0 {
        return Ok(None);
    }
    let c1 = if sb1 < 0 { f1.neg() } else { f1 };
    let u = p1.mul(c0, b)?.div(q0, b)?;
    let v = p2.mul(&c1, b)?.div(q0, b)?;
    let u2d0 = u.mul(&u, b)?.mul(&Q::from(d0), b)?;
    let v2d1 = v.mul(&v, b)?.mul(&Q::from(d1), b)?;
    let pos = match (q_sign(&u), q_sign(&v)) {
        (1, 1) => true,
        (1, -1) => u2d0 > v2d1,
        (-1, 1) => v2d1 > u2d0,
        _ => false,
    };
    if !pos {
        return Ok(None);
    }
    let Some((fp, dp)) = square_free_radicand(&Q::from(d0).mul(&Q::from(d1), b)?)? else {
        return Ok(None);
    };
    if dp <= 1 {
        return Ok(None);
    }
    let a_sq = u2d0.add(&v2d1, b)?;
    let b_sq = Q::from(2).mul(&u, b)?.mul(&v, b)?.mul(&fp, b)?;
    Ok(Some(BaseExtract::Surd(
        QuadBase {
            a: a_sq,
            b: b_sq,
            d: dp,
        },
        1,
        2,
    )))
}

fn extract_nested_base(
    (gens_raw, num_t, den_t): &ConstQuadParts,
    c0: &Q,
    d0: i64,
    b: &mut Budget,
) -> Result<Option<BaseExtract>> {
    if num_t.len() != 1 {
        return Ok(None);
    }
    let Some(p2) = coeff_at(num_t, 2) else {
        return Ok(None);
    };
    let (sq1_t, dn1_t) = &gens_raw[1];
    let g0 = (Q::zero(), c0.clone());
    let Some((sq_a, sq_b)) = eval_terms_in_quad(sq1_t, (&g0.0, &g0.1), None, d0, b)? else {
        return Ok(None);
    };
    let Some((sc_a, sc_b)) = eval_terms_in_quad(dn1_t, (&g0.0, &g0.1), None, d0, b)? else {
        return Ok(None);
    };
    let Some((da, db)) = eval_terms_in_quad(den_t, (&g0.0, &g0.1), None, d0, b)? else {
        return Ok(None);
    };
    let sb1 = QuadBase::sign_q(&sc_a, &sc_b, d0, b)?;
    let sd = QuadBase::sign_q(&da, &db, d0, b)?;
    if sb1 == 0
        || sd == 0
        || q_sign(p2) * sb1 * sd <= 0
        || QuadBase::sign_q(&sq_a, &sq_b, d0, b)? <= 0
    {
        return Ok(None);
    }
    let p2_sq = p2.mul(p2, b)?;
    let num_sq = (sq_a.mul(&p2_sq, b)?, sq_b.mul(&p2_sq, b)?);
    let den_sq = QuadBase::mul_elem((&da, &db), (&da, &db), d0, b)?;
    let Some((a_sq, b_sq)) =
        QuadBase::div_elem((&num_sq.0, &num_sq.1), (&den_sq.0, &den_sq.1), d0, b)?
    else {
        return Ok(None);
    };
    if b_sq.is_zero() {
        return Ok(Some(BaseExtract::RatRoot(a_sq, 2)));
    }
    if a_sq.is_zero() {
        return Ok(Some(BaseExtract::RatRoot(
            b_sq.mul(&b_sq, b)?.mul(&Q::from(d0), b)?,
            4,
        )));
    }
    let cand = QuadBase {
        a: a_sq,
        b: b_sq,
        d: d0,
    };
    if let Some(denested) = cand.try_sqrt(b)? {
        return Ok(Some(BaseExtract::Surd(denested, 1, 1)));
    }
    Ok(Some(BaseExtract::Surd(cand, 1, 2)))
}

fn discover_base(item: &Item, b: &mut Budget) -> Result<Option<BaseExtract>> {
    if let Some((a, qb, d)) = field_value(item, b)? {
        if QuadBase::sign_q(&a, &qb, d, b)? <= 0 {
            return Ok(None);
        }
        if a.is_zero() {
            return Ok(Some(BaseExtract::RatRoot(
                qb.mul(&qb, b)?.mul(&Q::from(d), b)?,
                2,
            )));
        }
        return Ok(Some(BaseExtract::Surd(QuadBase { a, b: qb, d }, 1, 1)));
    }
    let Item::Quadratic(q) = item else {
        return Ok(None);
    };
    let Some(parts) = quad_const_parts(q) else {
        return Ok(None);
    };
    if parts.0.len() != 2 {
        return Ok(None);
    }
    let (sq0_t, dn0_t) = &parts.0[0];
    if sq0_t.len() != 1 || sq0_t[0].0 != 0 || dn0_t.len() != 1 || dn0_t[0].0 != 0 {
        return Ok(None);
    }
    let sb0 = q_sign(&dn0_t[0].1);
    if sb0 == 0 {
        return Ok(None);
    }
    let Some((f0, d0)) = square_free_radicand(&sq0_t[0].1)? else {
        return Ok(None);
    };
    if d0 <= 1 {
        return Ok(None);
    }
    let c0 = if sb0 < 0 { f0.neg() } else { f0 };
    if let Some(hit) = extract_two_rad_base(&parts, &c0, d0, b)? {
        return Ok(Some(hit));
    }
    extract_nested_base(&parts, &c0, d0, b)
}

fn propose(
    cover: &mut Cover,
    a: &Q,
    c: &Q,
    d: i64,
    power: Option<(i64, u32)>,
    b: &mut Budget,
) -> Result<()> {
    b.work(1)?;
    b.reserve(size_of::<QuadraticHint>() + a.bits() + c.bits())?;
    cover.quadratics.insert(QuadraticHint {
        a: a.clone(),
        b: c.clone(),
        d,
        power,
    });
    if cover.quadratics.len() > 32 {
        return Err(Error::Unsupported("quadratic evidence limit"));
    }
    Ok(())
}

pub(in crate::lower) fn extract_const_in_field(
    cover: &mut Cover,
    item: &Item,
    b: &mut Budget,
) -> Result<Option<(Q, Q, i64)>> {
    let value = field_value(item, b)?;
    if let Some((a, c, d)) = &value {
        propose(cover, a, c, *d, None, b)?;
    }
    Ok(value)
}

pub(in crate::lower) fn extract_base(
    cover: &mut Cover,
    item: &Item,
    b: &mut Budget,
) -> Result<Option<BaseExtract>> {
    let Some(found) = discover_base(item, b)? else {
        return Ok(None);
    };
    Ok(Some(match found {
        BaseExtract::RatRoot(r, q) => {
            propose(cover, &r, &Q::zero(), 1, Some((1, q)), b)?;
            BaseExtract::RatRoot(r, q)
        }
        BaseExtract::Surd(raw, p, mut q) => {
            let Some((base, mult)) = raw.canonicalize(b)? else {
                return Ok(None);
            };
            let mut p = p * mult;
            while q % 2 == 0 && p % 2 == 0 {
                p /= 2;
                q /= 2;
            }
            propose(cover, &base.a, &base.b, base.d, Some((p, q)), b)?;
            BaseExtract::Surd(base, p, q)
        }
    }))
}
