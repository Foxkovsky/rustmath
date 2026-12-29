//! Constant quadratic surd extraction from `Value` (`Scalar(Form)` / `Radical`)
//! in `math-cert`, including two-radical sums and denestable nested square roots.
use super::super::super::arithmetic::{P, reduce};
use super::super::radical::Radical;
use super::super::same_base::SameBase;
use super::super::{Form, Meter, Q, Result, Value};
use super::surd_base::{QuadBase, square_free_radicand};

pub(in crate::real::expression) enum BaseExtract {
    Surd(QuadBase, i64, u32),
    RatRoot(Q, u32),
}

fn const_poly(p: &[Q]) -> Option<Q> {
    match p {
        [] => Some(Q::zero()),
        [c] => Some(c.clone()),
        _ => None,
    }
}

fn const_branch(xs: &[i8]) -> Option<i8> {
    let &first = xs.first()?;
    (first != 0 && xs.iter().all(|&v| v == first)).then_some(first)
}

fn eval_elem_in_quad(
    el: &[P],
    g0: (&Q, &Q),
    g1: Option<(&Q, &Q)>,
    d: i64,
    bits: u64,
) -> Result<Option<(Q, Q)>> {
    let mut acc = (Q::zero(), Q::zero());
    for (mask, poly) in el.iter().enumerate() {
        if poly.is_empty() {
            continue;
        }
        let Some(c) = const_poly(poly) else {
            return Ok(None);
        };
        let mut term = (c, Q::zero());
        if mask & 1 != 0 {
            term = QuadBase::mul_elem((&term.0, &term.1), g0, d, bits)?;
        }
        if mask & 2 != 0 {
            let Some(gv1) = g1 else { return Ok(None) };
            term = QuadBase::mul_elem((&term.0, &term.1), gv1, d, bits)?;
        }
        if mask >= 4 {
            return Ok(None);
        }
        acc.0 = acc.0.checked_add(&term.0, bits)?;
        acc.1 = acc.1.checked_add(&term.1, bits)?;
    }
    Ok(Some(acc))
}

fn extract_scalar_in_field(
    s: &super::super::Scalar,
    m: &mut Meter<'_>,
) -> Result<Option<(Q, Q, i64)>> {
    let bits = m.bits();
    if s.form == Form::PLAIN
        || !s.valid.iter().all(|&ok| ok)
        || s.form.den != 2
        || s.form.num == 0
        || s.form.num > 4
    {
        return Ok(None);
    }
    let (Some(p0), Some(q0)) = (const_poly(&s.p), const_poly(&s.q)) else {
        return Ok(None);
    };
    if q0.is_zero() {
        return Ok(None);
    }
    let r = p0.checked_div(&q0, bits)?;
    let Some(sign) = (r.sign_i8() > 0).then_some(s.form.above).flatten() else {
        return Ok(None);
    };
    let Some((f, d)) = square_free_radicand(&r, bits)? else {
        return Ok(None);
    };
    if d <= 1 {
        return Ok(None);
    }
    let base = QuadBase {
        a: Q::zero(),
        b: f,
        d,
    };
    let (mut a, mut b) = base.pow_int(i64::from(s.form.num), m)?;
    if sign < 0 {
        a = a.neg();
        b = b.neg();
    }
    Ok((!b.is_zero()).then_some((a, b, d)))
}

fn collect_const_gens(r: &Radical, bits: u64) -> Result<Option<Vec<(Q, i64)>>> {
    let mut gens = Vec::with_capacity(r.levels.len());
    for l in &r.levels {
        if l.zero_possible || l.square.len() != 1 || l.scale.len() != 1 {
            return Ok(None);
        }
        let (Some(sq), Some(sc_q), Some(sb)) = (
            const_poly(&l.square[0]),
            const_poly(&l.scale[0]),
            const_branch(&l.branch),
        ) else {
            return Ok(None);
        };
        if sc_q.sign_i8() != sb {
            return Ok(None);
        }
        let Some((f, d)) = square_free_radicand(&sq, bits)? else {
            return Ok(None);
        };
        gens.push((if sb < 0 { f.neg() } else { f }, d));
    }
    Ok(Some(gens))
}

fn extract_radical_in_field(r: &Radical, bits: u64) -> Result<Option<(Q, Q, i64)>> {
    if const_branch(&r.scale).is_none() || r.levels.is_empty() || r.levels.len() > 2 {
        return Ok(None);
    }
    let Some(gens) = collect_const_gens(r, bits)? else {
        return Ok(None);
    };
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
    let Some(num) = eval_elem_in_quad(
        &r.p,
        (&g0.0, &g0.1),
        g1.as_ref().map(|(x, y)| (x, y)),
        d,
        bits,
    )?
    else {
        return Ok(None);
    };
    let Some(den) = eval_elem_in_quad(
        &r.q,
        (&g0.0, &g0.1),
        g1.as_ref().map(|(x, y)| (x, y)),
        d,
        bits,
    )?
    else {
        return Ok(None);
    };
    let Some((a, b)) = QuadBase::div_elem((&num.0, &num.1), (&den.0, &den.1), d, bits)? else {
        return Ok(None);
    };
    Ok((!b.is_zero()).then_some((a, b, d)))
}

fn extract_same_base_in_field(sb: &SameBase, m: &mut Meter<'_>) -> Result<Option<(Q, Q, i64)>> {
    if sb.index != 2
        || !sb.valid.iter().all(|&ok| ok)
        || sb.base_num.is_empty()
        || sb.base_den.is_empty()
    {
        return Ok(None);
    }
    let Some(br) = sb.pos.as_ref() else {
        return Ok(None);
    };
    if !br.guards.is_empty() || br.den.is_empty() {
        return Ok(None);
    }
    let (p, q) = reduce(&sb.base_num, &sb.base_den, m)?;
    if p.len() != 1 || q.len() != 1 {
        return Ok(None);
    }
    let bits = m.bits();
    let r = p[0].checked_div(&q[0], bits)?;
    let Some((f, d)) = square_free_radicand(&r, bits)? else {
        return Ok(None);
    };
    if d <= 1 {
        return Ok(None);
    }
    let field = QuadBase {
        a: Q::zero(),
        b: f.clone(),
        d,
    };
    let num = field.eval_poly(&br.num, (&Q::zero(), &f), m)?;
    let den = field.eval_poly(&br.den, (&Q::zero(), &f), m)?;
    let Some((a, b)) = QuadBase::div_elem((&num.0, &num.1), (&den.0, &den.1), d, bits)? else {
        return Ok(None);
    };
    Ok((!b.is_zero()).then_some((a, b, d)))
}

pub(in crate::real::expression) fn extract_const_in_field(
    v: &Value,
    m: &mut Meter<'_>,
) -> Result<Option<(Q, Q, i64)>> {
    match v {
        Value::Scalar(s) => extract_scalar_in_field(s, m),
        Value::SameBase(sb) => extract_same_base_in_field(sb, m),
        Value::Radical(r) => extract_radical_in_field(r, m.bits()),
        _ => Ok(None),
    }
}

fn extract_two_rad_base(
    r: &Radical,
    c0: &Q,
    d0: i64,
    sb1: i8,
    bits: u64,
) -> Result<Option<BaseExtract>> {
    let l1 = &r.levels[1];
    if l1.square.len() != 1 || l1.scale.len() != 1 || r.q.len() != 1 || r.p.len() < 3 {
        return Ok(None);
    }
    if !r.p[0].is_empty() || r.p.get(3).is_some_and(|p| !p.is_empty()) || r.p.len() > 4 {
        return Ok(None);
    }
    let (Some(sq1), Some(sc1), Some(q0), Some(p1), Some(p2)) = (
        const_poly(&l1.square[0]),
        const_poly(&l1.scale[0]),
        const_poly(&r.q[0]),
        const_poly(&r.p[1]),
        const_poly(&r.p[2]),
    ) else {
        return Ok(None);
    };
    if sc1.sign_i8() != sb1 || q0.is_zero() {
        return Ok(None);
    }
    let Some((f1, d1)) = square_free_radicand(&sq1, bits)? else {
        return Ok(None);
    };
    if d1 <= 1 || d1 == d0 {
        return Ok(None);
    }
    let c1 = if sb1 < 0 { f1.neg() } else { f1 };
    let u = p1.checked_mul(c0, bits)?.checked_div(&q0, bits)?;
    let v = p2.checked_mul(&c1, bits)?.checked_div(&q0, bits)?;
    square_two_rad_if_pos(&u, d0, &v, d1, bits)
}

fn square_two_rad_if_pos(u: &Q, d0: i64, v: &Q, d1: i64, bits: u64) -> Result<Option<BaseExtract>> {
    let (d0q, d1q) = (Q::from_pair(d0, 1, bits)?, Q::from_pair(d1, 1, bits)?);
    let u2d0 = u.checked_mul(u, bits)?.checked_mul(&d0q, bits)?;
    let v2d1 = v.checked_mul(v, bits)?.checked_mul(&d1q, bits)?;
    let pos = match (u.sign_i8(), v.sign_i8()) {
        (1, 1) => true,
        (1, -1) => u2d0 > v2d1,
        (-1, 1) => v2d1 > u2d0,
        _ => false,
    };
    if !pos {
        return Ok(None);
    }
    let Some((fp, dp)) = square_free_radicand(&d0q.checked_mul(&d1q, bits)?, bits)? else {
        return Ok(None);
    };
    if dp <= 1 {
        return Ok(None);
    }
    let a_sq = u2d0.checked_add(&v2d1, bits)?;
    let b_sq = Q::from_pair(2, 1, bits)?
        .checked_mul(u, bits)?
        .checked_mul(v, bits)?
        .checked_mul(&fp, bits)?;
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
    r: &Radical,
    c0: &Q,
    d0: i64,
    sb1: i8,
    bits: u64,
) -> Result<Option<BaseExtract>> {
    let l1 = &r.levels[1];
    if l1.square.len() > 2 || r.p.len() != 3 || !r.p[0].is_empty() || !r.p[1].is_empty() {
        return Ok(None);
    }
    let Some(p2) = const_poly(&r.p[2]) else {
        return Ok(None);
    };
    if p2.is_zero() {
        return Ok(None);
    }
    let g0 = (Q::zero(), c0.clone());
    let Some((sq_a, sq_b)) = eval_elem_in_quad(&l1.square, (&g0.0, &g0.1), None, d0, bits)? else {
        return Ok(None);
    };
    let Some((sc_a, sc_b)) = eval_elem_in_quad(&l1.scale, (&g0.0, &g0.1), None, d0, bits)? else {
        return Ok(None);
    };
    let Some((da, db)) = eval_elem_in_quad(&r.q, (&g0.0, &g0.1), None, d0, bits)? else {
        return Ok(None);
    };
    if QuadBase::sign_q(&sc_a, &sc_b, d0, bits)? != sb1 {
        return Ok(None);
    }
    let sd = QuadBase::sign_q(&da, &db, d0, bits)?;
    if sd == 0 || p2.sign_i8() * sb1 * sd <= 0 || QuadBase::sign_q(&sq_a, &sq_b, d0, bits)? <= 0 {
        return Ok(None);
    }
    let p2_sq = p2.checked_mul(&p2, bits)?;
    let num_sq = (
        sq_a.checked_mul(&p2_sq, bits)?,
        sq_b.checked_mul(&p2_sq, bits)?,
    );
    let den_sq = QuadBase::mul_elem((&da, &db), (&da, &db), d0, bits)?;
    let Some((a_sq, b_sq)) =
        QuadBase::div_elem((&num_sq.0, &num_sq.1), (&den_sq.0, &den_sq.1), d0, bits)?
    else {
        return Ok(None);
    };
    classify_nested_square(a_sq, b_sq, d0, bits)
}

fn classify_nested_square(a_sq: Q, b_sq: Q, d0: i64, bits: u64) -> Result<Option<BaseExtract>> {
    if b_sq.is_zero() {
        return Ok(Some(BaseExtract::RatRoot(a_sq, 2)));
    }
    if a_sq.is_zero() {
        let dq = Q::from_pair(d0, 1, bits)?;
        return Ok(Some(BaseExtract::RatRoot(
            b_sq.checked_mul(&b_sq, bits)?.checked_mul(&dq, bits)?,
            4,
        )));
    }
    let cand = QuadBase {
        a: a_sq,
        b: b_sq,
        d: d0,
    };
    if let Some(denested) = cand.try_sqrt(bits)? {
        return Ok(Some(BaseExtract::Surd(denested, 1, 1)));
    }
    Ok(Some(BaseExtract::Surd(cand, 1, 2)))
}

pub(in crate::real::expression) fn extract_base(
    v: &Value,
    m: &mut Meter<'_>,
) -> Result<Option<BaseExtract>> {
    let bits = m.bits();
    if let Some((a, b, d)) = extract_const_in_field(v, m)? {
        if QuadBase::sign_q(&a, &b, d, bits)? <= 0 {
            return Ok(None);
        }
        if a.is_zero() {
            let dq = Q::from_pair(d, 1, bits)?;
            return Ok(Some(BaseExtract::RatRoot(
                b.checked_mul(&b, bits)?.checked_mul(&dq, bits)?,
                2,
            )));
        }
        return Ok(Some(BaseExtract::Surd(QuadBase { a, b, d }, 1, 1)));
    }
    let Value::Radical(r) = v else {
        return Ok(None);
    };
    if r.levels.len() != 2 || const_branch(&r.scale).is_none() {
        return Ok(None);
    }
    let (l0, l1) = (&r.levels[0], &r.levels[1]);
    if l0.zero_possible || l1.zero_possible || l0.square.len() != 1 || l0.scale.len() != 1 {
        return Ok(None);
    }
    let (Some(sq0), Some(sc0), Some(sb0), Some(sb1)) = (
        const_poly(&l0.square[0]),
        const_poly(&l0.scale[0]),
        const_branch(&l0.branch),
        const_branch(&l1.branch),
    ) else {
        return Ok(None);
    };
    if sc0.sign_i8() != sb0 {
        return Ok(None);
    }
    let Some((f0, d0)) = square_free_radicand(&sq0, bits)? else {
        return Ok(None);
    };
    if d0 <= 1 {
        return Ok(None);
    }
    let c0 = if sb0 < 0 { f0.neg() } else { f0 };
    if let Some(hit) = extract_two_rad_base(r, &c0, d0, sb1, bits)? {
        return Ok(Some(hit));
    }
    extract_nested_base(r, &c0, d0, sb1, bits)
}
