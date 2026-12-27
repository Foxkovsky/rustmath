//! Exact signs over a common real quadratic coefficient field.
use crate::canon::surd::QuadSurd;
use core::cmp::Ordering;

pub(crate) fn sign_one_sqrt(a: &QuadSurd, b: &QuadSurd, r: &QuadSurd) -> Option<Ordering> {
    let rs = r.sign_real().ok()?;
    if rs == Ordering::Less {
        return None;
    }
    if b.is_zero() || rs == Ordering::Equal {
        return a.sign_real().ok();
    }
    let sa = a.sign_real().ok()?;
    let sb = b.sign_real().ok()?;
    if sa == Ordering::Equal || sa == sb {
        return Some(sb);
    }
    let a2 = a.checked_mul(a).ok()?;
    let b2r = b.checked_mul(b).ok()?.checked_mul(r).ok()?;
    let diff = a2.checked_sub(&b2r).ok()?.sign_real().ok()?;
    Some(match diff {
        Ordering::Equal => Ordering::Equal,
        Ordering::Greater => sa,
        Ordering::Less => sb,
    })
}

pub(crate) fn sign_two_sqrts(
    y: &QuadSurd,
    d1: &QuadSurd,
    z: &QuadSurd,
    d2: &QuadSurd,
) -> Option<Ordering> {
    let s1 = d1.sign_real().ok()?;
    let s2 = d2.sign_real().ok()?;
    if s1 == Ordering::Less || s2 == Ordering::Less {
        return None;
    }
    let sy = if s1 == Ordering::Equal {
        Ordering::Equal
    } else {
        y.sign_real().ok()?
    };
    let sz = if s2 == Ordering::Equal {
        Ordering::Equal
    } else {
        z.sign_real().ok()?
    };
    if sy == Ordering::Equal {
        return Some(sz);
    }
    if sz == Ordering::Equal || sy == sz {
        return Some(sy);
    }
    let lhs = y.checked_mul(y).ok()?.checked_mul(d1).ok()?;
    let rhs = z.checked_mul(z).ok()?.checked_mul(d2).ok()?;
    let cmp = lhs.checked_sub(&rhs).ok()?.sign_real().ok()?;
    Some(match cmp {
        Ordering::Equal => Ordering::Equal,
        Ordering::Greater => sy,
        Ordering::Less => sz,
    })
}
