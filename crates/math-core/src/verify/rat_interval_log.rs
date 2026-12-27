//! Outward rational bounds for natural and general logarithms.
use crate::num::Rat;

/// Monotonicity transfers the two endpoint enclosures to the interval.
pub(super) fn interval_ln(lo: &Rat, hi: &Rat) -> Option<(Rat, Rat)> {
    if !lo.is_positive() || lo > hi {
        return None;
    }
    if lo == hi
        && let Some(bounds) = narrow_ln(lo)
    {
        return Some(bounds);
    }
    // Keep 1-1/x <= ln(x) <= x-1 as a fallback for large fractions.
    let lower = match narrow_ln(lo) {
        Some(pair) => pair.0,
        None => Rat::one().checked_sub(&lo.checked_recip().ok()?).ok()?,
    };
    let upper = match narrow_ln(hi) {
        Some(pair) => pair.1,
        None => hi.checked_sub(&Rat::one()).ok()?,
    };
    Some((lower, upper))
}

fn narrow_ln(x: &Rat) -> Option<(Rat, Rat)> {
    // Do not multiply the size of already large interval endpoints in nested logs.
    if x.numer().bit_len().max(x.denom().bit_len()) > 96 {
        return None;
    }
    if x < &Rat::one() {
        let (lo, hi) = narrow_ln(&x.checked_recip().ok()?)?;
        return Some((hi.neg_val(), lo.neg_val()));
    }
    let two = Rat::from_i64(2);
    let mut shift = i32::try_from(x.numer().bit_len().checked_sub(x.denom().bit_len())?).ok()?;
    let mut y = x.checked_div(&two.checked_pow(shift).ok()?).ok()?;
    if y < Rat::one() {
        y = y.checked_mul(&two).ok()?;
        shift -= 1;
    }
    let (a, b) = small_ln(&y)?;
    if shift == 0 {
        return Some((a, b));
    }
    let k = Rat::from_i64(i64::from(shift));
    let (l, h) = small_ln(&two)?;
    Some((
        a.checked_add(&l.checked_mul(&k).ok()?).ok()?,
        b.checked_add(&h.checked_mul(&k).ok()?).ok()?,
    ))
}

// For 1 <= x <= 2 and t=(x-1)/(x+1), 0 <= t <= 1/3.
// ln(x) = 2(t + t^3/3 + ...). After t^7/7 every denominator is >= 9,
// so the remaining terms sum to at most 2 t^9 / (9 (1-t^2)).
fn small_ln(x: &Rat) -> Option<(Rat, Rat)> {
    let t = x
        .checked_sub(&Rat::one())
        .ok()?
        .checked_div(&x.checked_add(&Rat::one()).ok()?)
        .ok()?;
    let square = t.checked_mul(&t).ok()?;
    let mut term = t.checked_mul(&Rat::from_i64(2)).ok()?;
    let mut sum = Rat::zero();
    for odd in [1, 3, 5, 7] {
        sum = sum
            .checked_add(&term.checked_div(&Rat::from_i64(odd)).ok()?)
            .ok()?;
        term = term.checked_mul(&square).ok()?;
    }
    let tail = term
        .checked_div(
            &Rat::one()
                .checked_sub(&square)
                .ok()?
                .checked_mul(&Rat::from_i64(9))
                .ok()?,
        )
        .ok()?;
    let hi = sum.checked_add(&tail).ok()?;
    Some((sum, hi))
}

pub(super) fn interval_log(a_lo: &Rat, a_hi: &Rat, b_lo: &Rat, b_hi: &Rat) -> Option<(Rat, Rat)> {
    let (ln_a_lo, ln_a_hi) = interval_ln(a_lo, a_hi)?;
    let (ln_b_lo, ln_b_hi) = interval_ln(b_lo, b_hi)?;
    if !ln_b_lo.is_positive() && !ln_b_hi.is_negative() {
        return None;
    }
    let quotients = [
        ln_a_lo.checked_div(&ln_b_lo).ok()?,
        ln_a_lo.checked_div(&ln_b_hi).ok()?,
        ln_a_hi.checked_div(&ln_b_lo).ok()?,
        ln_a_hi.checked_div(&ln_b_hi).ok()?,
    ];
    Some((
        quotients.iter().min()?.clone(),
        quotients.iter().max()?.clone(),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn monotone_bounds_straddle_one_and_reverse_at_reciprocals() {
        assert_eq!(interval_ln(&Rat::zero(), &Rat::one()), None);
        assert_eq!(
            interval_ln(&Rat::one(), &Rat::one()),
            Some((Rat::zero(), Rat::zero()))
        );
        let mut last = Rat::zero();
        for n in 2..=128 {
            let x = Rat::from_i64(n);
            let Some((lo, hi)) = interval_ln(&x, &x) else {
                unreachable!()
            };
            assert!(last < lo && lo <= hi);
            let Ok(r) = x.checked_recip() else {
                unreachable!()
            };
            assert_eq!(interval_ln(&r, &r), Some((hi.neg_val(), lo.neg_val())));
            last = hi;
        }
    }
}
