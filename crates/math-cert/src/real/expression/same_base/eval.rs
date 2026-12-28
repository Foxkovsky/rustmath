//! Positive root isolation and exact cell-wise sign evaluation for `SameBase`.
use super::super::super::arithmetic::{P, tarski};
use super::super::{CertError, Meter, Q, Result, SignDomain};
use super::eliminate::{eliminate_power, homogeneous_sub, strip_zero_roots};
use crate::poly_q;

#[derive(Clone, Debug)]
enum RootBox {
    Exact(Q),
    Open(Q, Q),
}

impl RootBox {
    fn lo(&self) -> &Q {
        match self {
            Self::Exact(q) | Self::Open(q, _) => q,
        }
    }
    fn hi(&self) -> &Q {
        match self {
            Self::Exact(q) | Self::Open(_, q) => q,
        }
    }
    fn pow_bounds(&self, k: u32, m: &mut Meter<'_>) -> Result<(Q, Q)> {
        let bits = m.bits();
        match self {
            Self::Exact(q) => {
                let v = q.checked_pow(k, bits)?;
                Ok((v.clone(), v))
            }
            Self::Open(a, b) => Ok((a.checked_pow(k, bits)?, b.checked_pow(k, bits)?)),
        }
    }
}

pub(in crate::real::expression) fn cauchy_bound(p: &[Q], m: &mut Meter<'_>) -> Result<Q> {
    let lead = p
        .last()
        .filter(|c| !c.is_zero())
        .ok_or(CertError::NonCanonicalWitness)?
        .abs();
    let bits = m.bits();
    let mut max_ratio = Q::zero();
    for c in &p[..p.len() - 1] {
        let ratio = c.abs().checked_div(&lead, bits)?;
        if ratio > max_ratio {
            max_ratio = ratio;
        }
    }
    max_ratio.checked_add(&Q::one(), bits)
}

fn midpoint(a: &Q, b: &Q, m: &mut Meter<'_>) -> Result<Q> {
    let two = Q::from_pair(2, 1, m.bits())?;
    a.checked_add(b, m.bits())?.checked_div(&two, m.bits())
}

fn bisect_open(box_i: &mut RootBox, p: &[Q], m: &mut Meter<'_>) -> Result<()> {
    let RootBox::Open(a, b) = box_i else {
        return Ok(());
    };
    let mid = midpoint(a, b, m)?;
    let sm = m.eval(p, &mid)?;
    if sm == 0 {
        *box_i = RootBox::Exact(mid);
        return Ok(());
    }
    if m.eval(p, a)? * sm < 0 {
        *b = mid;
    } else {
        *a = mid;
    }
    Ok(())
}

fn isolate_positive_roots(p: &[Q], m: &mut Meter<'_>) -> Result<Vec<RootBox>> {
    if p.len() <= 1 {
        return Ok(Vec::new());
    }
    let lo = Q::zero();
    let hi = cauchy_bound(p, m)?;
    let total = tarski(p, None, Some((&lo, &hi)), m)?;
    if total <= 0 {
        return Ok(Vec::new());
    }
    let mut roots = Vec::with_capacity(total as usize);
    let mut stack = vec![(p.to_vec(), lo, hi, total)];
    while let Some((cur_p, a, b, count)) = stack.pop() {
        m.pay(1, 0)?;
        if count == 1 {
            roots.push(RootBox::Open(a, b));
            continue;
        }
        let mid = midpoint(&a, &b, m)?;
        let sm = m.eval(&cur_p, &mid)?;
        if sm == 0 {
            roots.push(RootBox::Exact(mid.clone()));
            let def = m.divide(&cur_p, &[mid.neg(), Q::one()])?.0;
            let left_c = if def.len() > 1 {
                tarski(&def, None, Some((&a, &mid)), m)?
            } else {
                0
            };
            let right_c = count - 1 - left_c;
            if right_c > 0 {
                stack.push((def.clone(), mid.clone(), b, right_c));
            }
            if left_c > 0 {
                stack.push((def, a, mid, left_c));
            }
        } else {
            let left_c = tarski(&cur_p, None, Some((&a, &mid)), m)?;
            let right_c = count - left_c;
            if right_c > 0 {
                stack.push((cur_p.clone(), mid.clone(), b, right_c));
            }
            if left_c > 0 {
                stack.push((cur_p, a, mid, left_c));
            }
        }
    }
    roots.sort_by(|x, y| x.lo().cmp(y.lo()));
    for i in 0..roots.len().saturating_sub(1) {
        while roots[i].hi() >= roots[i + 1].lo() {
            m.pay(1, 0)?;
            if matches!(roots[i], RootBox::Open(..)) {
                bisect_open(&mut roots[i], p, m)?;
            }
            if roots[i].hi() >= roots[i + 1].lo() && matches!(roots[i + 1], RootBox::Open(..)) {
                bisect_open(&mut roots[i + 1], p, m)?;
            }
        }
    }
    Ok(roots)
}

pub(in crate::real::expression) fn has_positive_roots(p: &[Q], m: &mut Meter<'_>) -> Result<bool> {
    let s = strip_zero_roots(p);
    if s.len() <= 1 {
        return Ok(false);
    }
    let sf = m.square_free(&s)?;
    let lo = Q::zero();
    let hi = cauchy_bound(&sf, m)?;
    Ok(tarski(&sf, None, Some((&lo, &hi)), m)? > 0)
}

fn sqfree_factors(p: &[Q], m: &mut Meter<'_>) -> Result<(i8, Vec<(P, u32)>)> {
    let s = strip_zero_roots(p);
    if s.is_empty() {
        return Ok((0, Vec::new()));
    }
    let lead_sign = s.last().map_or(0, Q::sign_i8);
    if s.len() == 1 {
        return Ok((lead_sign, Vec::new()));
    }
    let mut factors = Vec::new();
    let mut cur = s;
    let mut mult = 1u32;
    while cur.len() > 1 {
        let deriv = m.derivative(&cur)?;
        let g = m.gcd(cur.clone(), deriv)?;
        let w = m.divide(&cur, &g)?.0;
        if w.len() > 1 {
            let next_g = if g.len() > 1 {
                let dg = m.derivative(&g)?;
                let gg = m.gcd(g.clone(), dg)?;
                m.divide(&g, &gg)?.0
            } else {
                vec![Q::one()]
            };
            let exact = m.divide(&w, &next_g)?.0;
            if exact.len() > 1 {
                let lead = exact.last().ok_or(CertError::NonCanonicalWitness)?.clone();
                let inv = Q::one().checked_div(&lead, m.bits())?;
                factors.push((poly_q::poly_scale(&inv, &exact, m.bits())?, mult));
            }
        }
        cur = g;
        mult += 1;
    }
    Ok((lead_sign, factors))
}

fn preclassify(
    f: &[Q],
    k: u32,
    f_roots: &mut [RootBox],
    m_roots: &[RootBox],
    m: &mut Meter<'_>,
) -> Result<(Vec<i8>, Vec<Q>)> {
    let mut mapped = Vec::with_capacity(f_roots.len());
    for root in f_roots.iter_mut() {
        loop {
            m.pay(1, 0)?;
            let (lo_k, hi_k) = root.pow_bounds(k, m)?;
            let mut hit = None;
            let mut count = 0usize;
            for (idx, j_box) in m_roots.iter().enumerate() {
                if lo_k <= *j_box.hi() && hi_k >= *j_box.lo() {
                    hit = Some(idx);
                    count += 1;
                }
            }
            if count == 1 {
                mapped.push(hit.ok_or(CertError::NonCanonicalWitness)?);
                break;
            }
            if matches!(root, RootBox::Exact(_)) {
                return Err(CertError::NonCanonicalWitness);
            }
            bisect_open(root, f, m)?;
        }
    }
    if !mapped.windows(2).all(|w| w[0] < w[1]) || mapped.last().is_some_and(|&i| i >= m_roots.len())
    {
        return Err(CertError::CompletenessUnproved);
    }
    let s0 = f[0].sign_i8();
    let mut outcomes = Vec::with_capacity(m_roots.len());
    let mut passed = 0usize;
    for l in 0..m_roots.len() {
        if mapped.get(passed) == Some(&l) {
            outcomes.push(0);
            passed += 1;
        } else {
            outcomes.push(if passed.is_multiple_of(2) { s0 } else { -s0 });
        }
    }
    let mut seps = Vec::with_capacity(m_roots.len().saturating_sub(1));
    for i in 0..m_roots.len().saturating_sub(1) {
        seps.push(midpoint(m_roots[i].hi(), m_roots[i + 1].lo(), m)?);
    }
    Ok((outcomes, seps))
}

fn sign_const(
    f: &[Q],
    k: u32,
    y_const: &Q,
    f_roots: &mut [RootBox],
    m: &mut Meter<'_>,
) -> Result<i8> {
    let m_y = eliminate_power(f, k, m)?;
    if m.eval(&m_y, y_const)? == 0 {
        let m_roots = isolate_positive_roots(&m_y, m)?;
        let (outcomes, _) = preclassify(f, k, f_roots, &m_roots, m)?;
        for (idx, j_box) in m_roots.iter().enumerate() {
            if y_const >= j_box.lo() && y_const <= j_box.hi() {
                return Ok(outcomes[idx]);
            }
        }
        return Err(CertError::CompletenessUnproved);
    }
    let mut passed = 0usize;
    let s0 = f[0].sign_i8();
    for root in f_roots.iter_mut() {
        loop {
            m.pay(1, 0)?;
            let (lo_k, hi_k) = root.pow_bounds(k, m)?;
            if *y_const < lo_k {
                return Ok(if passed.is_multiple_of(2) { s0 } else { -s0 });
            }
            if *y_const > hi_k {
                passed += 1;
                break;
            }
            bisect_open(root, f, m)?;
        }
    }
    Ok(if passed.is_multiple_of(2) { s0 } else { -s0 })
}

struct FactorCtx<'a> {
    f: &'a [Q],
    k: u32,
    s0: i8,
    signed_num: &'a [Q],
    base_den: &'a [Q],
    d_signs: &'a [i8],
    line: &'a dyn SignDomain,
}

fn eval_zero_cell(
    i: usize,
    ctx: &FactorCtx<'_>,
    zero_table: Option<&(Vec<i8>, Vec<Q>)>,
    m: &mut Meter<'_>,
) -> Result<i8> {
    let (outcomes, seps) = zero_table.ok_or(CertError::CompletenessUnproved)?;
    if outcomes.is_empty() {
        return Err(CertError::CompletenessUnproved);
    }
    let mut lo = 0usize;
    let mut hi = outcomes.len() - 1;
    while lo < hi {
        let mid = (lo + hi) / 2;
        let cmp = ctx.line.compare_rational_at(
            i,
            ctx.signed_num,
            ctx.base_den,
            ctx.d_signs[i],
            &seps[mid],
            m,
        )?;
        if cmp == 0 {
            return Err(CertError::CompletenessUnproved);
        }
        if cmp < 0 {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    outcomes
        .get(lo)
        .copied()
        .ok_or(CertError::CompletenessUnproved)
}

fn eval_nonzero_cell(
    i: usize,
    ctx: &FactorCtx<'_>,
    f_roots: &mut [RootBox],
    bounds: &mut [(Q, Q)],
    m: &mut Meter<'_>,
) -> Result<i8> {
    let mut passed = 0usize;
    for j in 0..f_roots.len() {
        loop {
            m.pay(1, 0)?;
            let (lo_k, hi_k) = &bounds[j];
            if ctx.line.compare_rational_at(
                i,
                ctx.signed_num,
                ctx.base_den,
                ctx.d_signs[i],
                lo_k,
                m,
            )? < 0
            {
                return Ok(if passed.is_multiple_of(2) {
                    ctx.s0
                } else {
                    -ctx.s0
                });
            }
            if ctx.line.compare_rational_at(
                i,
                ctx.signed_num,
                ctx.base_den,
                ctx.d_signs[i],
                hi_k,
                m,
            )? > 0
            {
                passed += 1;
                break;
            }
            if matches!(f_roots[j], RootBox::Exact(_)) {
                return Err(CertError::CompletenessUnproved);
            }
            bisect_open(&mut f_roots[j], ctx.f, m)?;
            bounds[j] = f_roots[j].pow_bounds(ctx.k, m)?;
        }
    }
    Ok(if passed.is_multiple_of(2) {
        ctx.s0
    } else {
        -ctx.s0
    })
}

fn fill_active(active: &[bool], val: i8) -> Vec<i8> {
    active.iter().map(|&ok| if ok { val } else { 0 }).collect()
}

#[allow(clippy::too_many_arguments)]
fn eval_sqfree_factor(
    f: &[Q],
    k: u32,
    signed_num: &[Q],
    base_den: &[Q],
    active: &[bool],
    d_signs: &[i8],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Vec<i8>> {
    if !active.iter().any(|&v| v) {
        return Ok(vec![0i8; line.len()]);
    }
    let s0 = f
        .first()
        .filter(|c| !c.is_zero())
        .ok_or(CertError::NonCanonicalWitness)?
        .sign_i8();
    let mut f_roots = isolate_positive_roots(f, m)?;
    if f_roots.is_empty() {
        return Ok(fill_active(active, s0));
    }
    if signed_num.len() == 1 && base_den.len() == 1 {
        let y_const = signed_num[0].checked_div(&base_den[0], m.bits())?;
        return Ok(fill_active(
            active,
            sign_const(f, k, &y_const, &mut f_roots, m)?,
        ));
    }
    let m_y = eliminate_power(f, k, m)?;
    let m_signs = line.signs(&homogeneous_sub(&m_y, signed_num, base_den, m)?, m)?;
    let zero_table = if active.iter().zip(&m_signs).any(|(&ok, &s)| ok && s == 0) {
        Some(preclassify(
            f,
            k,
            &mut f_roots,
            &isolate_positive_roots(&m_y, m)?,
            m,
        )?)
    } else {
        None
    };
    let mut bounds = f_roots
        .iter()
        .map(|r| r.pow_bounds(k, m))
        .collect::<Result<Vec<_>>>()?;
    let ctx = FactorCtx {
        f,
        k,
        s0,
        signed_num,
        base_den,
        d_signs,
        line,
    };
    let mut out = vec![0i8; line.len()];
    for (i, slot) in out.iter_mut().enumerate() {
        if active[i] {
            *slot = if m_signs[i] == 0 {
                eval_zero_cell(i, &ctx, zero_table.as_ref(), m)?
            } else {
                eval_nonzero_cell(i, &ctx, &mut f_roots, &mut bounds, m)?
            };
        }
    }
    Ok(out)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn eval_poly_signs(
    p: &[Q],
    k: u32,
    signed_num: &[Q],
    base_den: &[Q],
    active: &[bool],
    d_signs: &[i8],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Vec<i8>> {
    let n = line.len();
    let (lead_sign, factors) = sqfree_factors(p, m)?;
    let mut acc = vec![0i8; n];
    for (slot, &ok) in acc.iter_mut().zip(active) {
        if ok {
            *slot = lead_sign;
        }
    }
    if lead_sign == 0 || factors.is_empty() {
        return Ok(acc);
    }
    for (factor, mult) in factors {
        let f_signs =
            eval_sqfree_factor(&factor, k, signed_num, base_den, active, d_signs, line, m)?;
        for i in 0..n {
            if !active[i] || acc[i] == 0 {
                continue;
            }
            if f_signs[i] == 0 {
                acc[i] = 0;
            } else if mult % 2 == 1 {
                acc[i] *= f_signs[i];
            }
        }
    }
    Ok(acc)
}
