//! Dense polynomials over a quadratic field, in order of increasing degree.
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

fn poly_trim(mut p: Vec<QuadSurd>) -> Vec<QuadSurd> {
    while p.last().is_some_and(QuadSurd::is_zero) {
        p.pop();
    }
    p
}

pub(crate) fn poly_add(a: &[QuadSurd], b: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    let n = a.len().max(b.len());
    let z = QuadSurd::from_rat(&Rat::zero());
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        out.push(
            a.get(i)
                .unwrap_or(&z)
                .checked_add(b.get(i).unwrap_or(&z))
                .ok()?,
        );
    }
    Some(poly_trim(out))
}

pub(crate) fn poly_sub(a: &[QuadSurd], b: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    let n = a.len().max(b.len());
    let z = QuadSurd::from_rat(&Rat::zero());
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        out.push(
            a.get(i)
                .unwrap_or(&z)
                .checked_sub(b.get(i).unwrap_or(&z))
                .ok()?,
        );
    }
    Some(poly_trim(out))
}

pub(crate) fn poly_scale(a: &[QuadSurd], k: &Rat) -> Option<Vec<QuadSurd>> {
    let ks = QuadSurd::from_rat(k);
    let mut out = Vec::with_capacity(a.len());
    for c in a {
        out.push(c.checked_mul(&ks).ok()?);
    }
    Some(poly_trim(out))
}

pub(crate) fn poly_mul(a: &[QuadSurd], b: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    if a.is_empty() || b.is_empty() {
        return Some(Vec::new());
    }
    let deg = (a.len() - 1) + (b.len() - 1);
    if deg > 6 {
        return None;
    }
    let mut out = vec![QuadSurd::from_rat(&Rat::zero()); deg + 1];
    for (i, ca) in a.iter().enumerate() {
        for (j, cb) in b.iter().enumerate() {
            let prod = ca.checked_mul(cb).ok()?;
            out[i + j] = out[i + j].checked_add(&prod).ok()?;
        }
    }
    Some(poly_trim(out))
}
