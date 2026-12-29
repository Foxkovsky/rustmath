//! Dense recursive arithmetic for the quadratic sign test. At level i,
//! the low and high halves are A and B in A+Bz_i. Only the identity
//! z_i² = G_i is used. G_i is an expression in earlier levels.
use super::{CertError, Meter, P, Q, Result, Scalar, SignDomain};

pub(super) type Element = Vec<P>;
pub(super) const HEIGHT: usize = 6;
pub(super) const DEPTH: CertError = CertError::BudgetExceeded("quadratic_depth");

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Level {
    pub(super) square: Element,
    pub(super) scale: Element,
    pub(super) branch: Vec<i8>,
    pub(super) zero_possible: bool,
}

fn allocate(n: usize, m: &mut Meter<'_>) -> Result<Element> {
    if n > 1 << HEIGHT {
        return Err(DEPTH);
    }
    m.pay(n + 1, n * size_of::<P>())?;
    Ok(vec![vec![]; n])
}

fn trim(mut z: Element) -> Element {
    while z.last().is_some_and(Vec::is_empty) {
        z.pop();
    }
    z
}

pub(super) fn subst_affine(
    el: &mut Element,
    p: i64,
    k: i64,
    q: u32,
    m: &mut Meter<'_>,
) -> Result<bool> {
    for poly in el.iter_mut() {
        let Some(next) = super::logarithm::subst_affine(poly, p, k, q, m)? else {
            return Ok(false);
        };
        *poly = next;
    }
    while el.last().is_some_and(Vec::is_empty) {
        el.pop();
    }
    Ok(true)
}

pub(super) fn copy(a: &[P], m: &mut Meter<'_>) -> Result<Element> {
    m.pay(a.len(), size_of_val(a))?;
    for p in a {
        Scalar::charge_copy(p, m)?;
    }
    Ok(a.to_vec())
}

/// Rename the generators of a second operand into an already checked
/// tower. Each subset must map injectively, even for dependent radicals.
pub(super) fn rename(a: Element, map: &[usize], m: &mut Meter<'_>) -> Result<Element> {
    if a.len() < 2 {
        return Ok(a);
    }
    let mut out = allocate(1 << map.iter().max().map_or(0, |t| t + 1), m)?;
    for (mask, p) in a.into_iter().enumerate() {
        if p.is_empty() {
            continue;
        }
        let mut dest = 0usize;
        for (i, &j) in map.iter().enumerate() {
            if mask & (1 << i) != 0 {
                dest |= 1 << j;
            }
        }
        if dest.count_ones() != mask.count_ones() || !out[dest].is_empty() {
            return Err(CertError::NonCanonicalWitness);
        }
        out[dest] = p;
    }
    Ok(trim(out))
}

pub(super) fn generator(k: usize, m: &mut Meter<'_>) -> Result<Element> {
    if k >= HEIGHT {
        return Err(DEPTH);
    }
    let mut z = allocate((1 << k) + 1, m)?;
    z[1 << k] = vec![Q::one()];
    Ok(z)
}

pub(super) fn sum(a: &[P], b: &[P], minus: bool, m: &mut Meter<'_>) -> Result<Element> {
    let mut z = allocate(a.len().max(b.len()), m)?;
    for (i, p) in z.iter_mut().enumerate() {
        let x = a.get(i).map_or(&[][..], Vec::as_slice);
        let y = b.get(i).map_or(&[][..], Vec::as_slice);
        *p = m.combine(x, y, minus)?;
    }
    Ok(trim(z))
}

pub(super) fn product(a: &[P], b: &[P], layers: &[Level], m: &mut Meter<'_>) -> Result<Element> {
    m.pay(1, 0)?;
    if a.is_empty() || b.is_empty() {
        return Ok(vec![]);
    }
    let n = a.len().max(b.len());
    if n == 1 {
        return Ok(trim(vec![m.product(&a[0], &b[0])?]));
    }
    let top = (n - 1).ilog2() as usize;
    let layer = layers.get(top).ok_or(DEPTH)?;
    let prior = &layers[..top];
    let span = 1 << top;
    let (u, v) = a.split_at(span.min(a.len()));
    let (w, t) = b.split_at(span.min(b.len()));
    let low = product(u, w, prior, m)?;
    let vt = product(v, t, prior, m)?;
    let extra = product(&vt, &layer.square, prior, m)?;
    let lo = sum(&low, &extra, false, m)?;
    let ut = product(u, t, prior, m)?;
    let vw = product(v, w, prior, m)?;
    let hi = sum(&ut, &vw, false, m)?;
    if hi.is_empty() {
        return Ok(lo);
    }
    let mut out = allocate(span + hi.len(), m)?;
    for (p, q) in out.iter_mut().zip(lo) {
        *p = q;
    }
    for (p, q) in out[span..].iter_mut().zip(hi) {
        *p = q;
    }
    Ok(out)
}

pub(super) fn power(
    mut base: Element,
    mut n: u32,
    layers: &[Level],
    m: &mut Meter<'_>,
) -> Result<Element> {
    if n > m.limit.arithmetic.max_exponent {
        return Err(CertError::BudgetExceeded("exponent"));
    }
    let mut out = vec![vec![Q::one()]];
    while n != 0 {
        if n % 2 == 1 {
            out = product(&out, &base, layers, m)?;
        }
        n /= 2;
        if n != 0 {
            base = product(&base, &base, layers, m)?;
        }
    }
    Ok(out)
}

pub(super) fn signs(
    a: &[P],
    layers: &[Level],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Vec<i8>> {
    if a.len() <= 1 {
        return line.signs(a.first().map_or(&[], Vec::as_slice), m);
    }
    let top = (a.len() - 1).ilog2() as usize;
    let layer = layers.get(top).ok_or(DEPTH)?;
    let prior = &layers[..top];
    let (u, v) = a.split_at(1 << top);
    let mut left = signs(u, prior, line, m)?;
    let mut right = signs(v, prior, line, m)?;
    let mut conflict = false;
    m.pay(line.len(), 0)?;
    for ((&s, t), z) in left.iter().zip(&mut right).zip(&layer.branch) {
        *t *= *z;
        conflict |= s * (*t) < 0;
    }
    if conflict {
        let uu = product(u, u, prior, m)?;
        let vv = product(v, v, prior, m)?;
        let gvv = product(&vv, &layer.square, prior, m)?;
        let delta = sum(&uu, &gvv, true, m)?;
        let cmp = signs(&delta, prior, line, m)?;
        for ((s, &t), c) in left.iter_mut().zip(&right).zip(cmp) {
            if *s * t < 0 {
                *s *= c;
            } else if *s == 0 {
                if t != 0 && layer.zero_possible {
                    return Err(CertError::CompletenessUnproved);
                }
                *s = t;
            }
        }
    } else {
        for (s, t) in left.iter_mut().zip(right) {
            if *s == 0 {
                if t != 0 && layer.zero_possible {
                    return Err(CertError::CompletenessUnproved);
                }
                *s = t;
            }
        }
    }
    Ok(left)
}
