//! Exact integer and rational witnesses for the real line. All intermediate
//! arithmetic uses the same bit budget as the expressions it comes from.
use crate::canon::surd::QuadSurd as Q;
use crate::num::{Int, Rat};
use core::cmp::Ordering::{Equal, Greater, Less};

/// For v = (n + m sqrt(d))/q, q positive integral, it suffices to
/// compute floor(m sqrt(d)) before the final Euclidean division.
/// A negative irrational radical rounds down one further than -isqrt.
pub(crate) fn floor_surd(v: &Q) -> Option<Int> {
    let q = v.a().denom();
    let mut n = v.a().numer();
    if !v.b().is_zero() {
        let m = v.b().checked_mul(&Rat::from_int(q.clone())).ok()?;
        let square = m.numer().checked_pow(2).ok()?.checked_mul(v.d()).ok()?;
        let mut k = square.checked_floor_sqrt().ok()?;
        if m.is_negative() {
            if k.checked_pow(2).ok()? != square {
                k = k.checked_add(&Int::one()).ok()?;
            }
            k = k.neg_val();
        }
        n = n
            .checked_add(&k.checked_div_euclid(&m.denom()).ok()?)
            .ok()?;
    }
    n.checked_div_euclid(&q).ok()
}

pub(crate) fn ceil_surd(v: &Q) -> Option<Int> {
    let floor = floor_surd(v)?;
    match v
        .cmp_real(&Q::from_rat(&Rat::from_int(floor.clone())))
        .ok()?
    {
        Equal => Some(floor),
        Less => None,
        Greater => floor.checked_add(&Int::one()).ok(),
    }
}

/// A midpoint of surds need not be rational. A dyadic bisection of
/// integer outer bounds never discards an irrational part of the midpoint.
pub(crate) fn rational_between(lo: &Q, hi: &Q) -> Option<Rat> {
    if lo.cmp_real(hi).ok()? != Less {
        return None;
    }
    let two = Rat::from_i64(2);
    if lo.b().is_zero() && hi.b().is_zero() {
        return lo.a().checked_add(hi.a()).ok()?.checked_div(&two).ok();
    }
    let mut l = Rat::from_int(floor_surd(lo)?);
    let mut h = Rat::from_int(floor_surd(hi)?.checked_add(&Int::one()).ok()?);
    for _ in 0..128 {
        let mid = l.checked_add(&h).ok()?.checked_div(&two).ok()?;
        let v = Q::from_rat(&mid);
        match (v.cmp_real(lo).ok()?, v.cmp_real(hi).ok()?) {
            (Greater, Less) => return Some(mid),
            (Less | Equal, _) => l = mid,
            (_, Greater | Equal) => h = mid,
        }
    }
    None
}

pub(crate) fn between(lo: &Q, hi: &Q) -> Option<Q> {
    Some(Q::from_rat(&rational_between(lo, hi)?))
}

pub(crate) fn outer_below(x: &Q) -> Option<Q> {
    Some(Q::from_rat(&Rat::from_int(
        floor_surd(x)?.checked_sub(&Int::one()).ok()?,
    )))
}
pub(crate) fn outer_above(x: &Q) -> Option<Q> {
    Some(Q::from_rat(&Rat::from_int(
        floor_surd(x)?.checked_add(&Int::one()).ok()?,
    )))
}

pub(crate) fn open_cells(cuts: &[Q]) -> Option<Vec<Q>> {
    let Some(first) = cuts.first() else {
        return Some(vec![Q::from_rat(&Rat::zero())]);
    };
    let mut out = Vec::with_capacity(cuts.len() + 1);
    out.push(outer_below(first)?);
    for w in cuts.windows(2) {
        out.push(between(&w[0], &w[1])?);
    }
    out.push(outer_above(cuts.last()?)?);
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn large_positive_and_negative_roots_round_in_opposite_directions() -> Result<(), &'static str>
    {
        let r = Q::from_sqrt_int(&Int::from_i64(2)).map_err(|_| "sqrt")?;
        let n = Rat::from_i64(1_000_000);
        for (k, expect) in [(n.clone(), 1414213), (n.neg_val(), -1414214)] {
            let value = r.checked_mul(&Q::from_rat(&k)).map_err(|_| "scale")?;
            assert_eq!(floor_surd(&value), Some(Int::from_i64(expect)));
            assert_eq!(ceil_surd(&value), Some(Int::from_i64(expect + 1)));
        }
        Ok(())
    }
    #[test]
    fn two_cuts_in_the_same_field_still_receive_a_rational_sample() -> Result<(), &'static str> {
        let r = Q::from_sqrt_int(&Int::from_i64(2)).map_err(|_| "sqrt")?;
        let next = r
            .checked_add(&Q::from_rat(&Rat::from_i64(1)))
            .map_err(|_| "add")?;
        let v = between(&r, &next).ok_or("missing witness")?;
        assert!(v.b().is_zero());
        assert_eq!(v.cmp_real(&r).ok(), Some(Greater));
        assert_eq!(v.cmp_real(&next).ok(), Some(Less));
        assert!(between(&r, &r).is_none());
        Ok(())
    }
}
