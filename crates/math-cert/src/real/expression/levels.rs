//! Common sign rule for polynomial functions of real logs and positive powers.
//! Witness levels are coordinates, never assertions about the roots.
use super::super::arithmetic::{Interval, rational, root_count, tarski};
use super::{CertError, Meter, Q, Result, SignDomain, Value, exp::alg::const_alg};

pub(in crate::real) fn coordinates(
    texts: &[String],
    max: u64,
    m: &mut Meter<'_>,
) -> Result<Vec<Q>> {
    m.pay(texts.len(), texts.len().saturating_mul(size_of::<Q>()))?;
    let mut levels = Vec::with_capacity(texts.len());
    for text in texts {
        let q = rational(text, m)?;
        let (num, den) = q.exponent()?;
        if num == 0
            || num.unsigned_abs() > max
            || den > 16
            || levels.last().is_some_and(|p| p >= &q)
        {
            return Err(CertError::NonCanonicalWitness);
        }
        levels.push(q);
    }
    Ok(levels)
}

// Order of vanishing and the sign immediately to the right. To the
// left, odd order reverses the sign. Non-roots have order zero.
pub(super) fn local_sign(poly: &[Q], z: &Q, m: &mut Meter<'_>) -> Result<(usize, i8)> {
    let mut derivative = None;
    for order in 0..poly.len() {
        let p = derivative.as_deref().unwrap_or(poly);
        let sign = m.eval(p, z)?;
        if sign != 0 {
            return Ok((order, sign));
        }
        derivative = Some(m.derivative(p)?);
    }
    Err(CertError::CompletenessUnproved)
}

pub(super) fn compare_exponent(
    exp: &Value,
    q: &Q,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Vec<Option<i8>>> {
    m.pay(line.len(), line.len().saturating_mul(2))?;
    let cells = exp.compare(&const_alg(q.clone(), line), line, m)?;
    Ok(cells
        .into_iter()
        .map(|c| (c.left && c.right).then_some(c.difference))
        .collect())
}

pub(super) fn count(p: &[Q], positive: bool, m: &mut Meter<'_>) -> Result<usize> {
    m.pay(p.len(), 0)?;
    let skip = if positive {
        p.iter().take_while(|v| v.is_zero()).count()
    } else {
        0
    };
    match &p[skip..] {
        [] => Err(CertError::CompletenessUnproved),
        [_] => Ok(0),
        [b, a] => Ok(usize::from(!positive || b.sign_i8() != a.sign_i8())),
        roots => root_count(
            &m.square_free(roots)?,
            if positive {
                Interval::Positive
            } else {
                Interval::Real
            },
            m,
        ),
    }
}

/// At a root of A²−dC² the selected branch A+sqrt(d) C vanishes iff
/// h=A*C <= 0. The indicator of h>0 is (sign(h) + sign(h²))/2.
/// This also retains roots common to A and C, where both signs vanish.
pub(super) fn selected_count(norm: &[Q], h: &[Q], m: &mut Meter<'_>) -> Result<usize> {
    let sf = m.square_free(norm)?;
    let n = tarski(&sf, None, Interval::Positive, m)?;
    let squared = m.product(h, h)?;
    let conjugates = tarski(&sf, Some(h), Interval::Positive, m)?
        + tarski(&sf, Some(&squared), Interval::Positive, m)?;
    usize::try_from(n - conjugates / 2).map_err(|_| CertError::CompletenessUnproved)
}

/// Each coordinate map is strictly increasing, so distinct levels give
/// distinct hits. From +infinity the sign changes only at odd orders.
pub(super) fn signs(
    mut remaining: usize,
    leading: i8,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
    mut hit: impl FnMut(&Q, &mut Meter<'_>) -> Result<Option<usize>>,
    mut compare: impl FnMut(&Q, &mut Meter<'_>) -> Result<Vec<Option<i8>>>,
) -> Result<Vec<Option<i8>>> {
    if leading == 0 {
        return Err(CertError::CompletenessUnproved);
    }
    m.pay(line.len(), line.len().saturating_mul(2))?;
    let mut values = vec![Some(leading); line.len()];
    // The origin is intrinsic: it represents 0 for logarithms and 1 for powers.
    for q in std::iter::once(&Q::zero()).chain(line.levels()) {
        if remaining == 0 {
            break;
        }
        m.pay(1, 0)?;
        let Some(order) = hit(q, m)? else { continue };
        if order == 0 {
            continue;
        }
        remaining -= 1;
        let signs = compare(q, m)?;
        if signs.len() != values.len() {
            return Err(CertError::CompletenessUnproved);
        }
        for (slot, sign) in values.iter_mut().zip(signs) {
            *slot = slot
                .zip(sign)
                .map(|(a, b)| a * if order.is_multiple_of(2) { b.abs() } else { b });
        }
    }
    if remaining != 0 {
        return Err(CertError::CompletenessUnproved);
    }
    Ok(values)
}
