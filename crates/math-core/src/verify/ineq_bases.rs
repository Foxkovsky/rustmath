//! Independently check all changes of domain and monotonicity on the real axis.
use super::{Equal, Greater, Less, Ordering, P, Q, Rat, scan};
use crate::poly::unipoly::sign::bases::Comparison as C;

// For x>0, b^(2x)-b^x is strictly increasing from zero.
fn crossing(b: &Rat, h: i32) -> Option<Q> {
    if b <= &Rat::one() {
        return None;
    }
    let target = b.checked_pow(h).ok()?;
    for k in 1..=16 {
        let diff = b
            .checked_pow(2 * k)
            .ok()?
            .checked_sub(&b.checked_pow(k).ok()?)
            .ok()?;
        if diff == target {
            return Some(Q::from_rat(&Rat::from_i64(i64::from(k))));
        }
    }
    None
}

pub(super) fn critical(c: &C) -> Option<Vec<Q>> {
    let mut list = vec![];
    let mut add = |p: &P, k: Rat| -> Option<()> {
        let f = p.checked_sub(&P::constant(k)).ok()?;
        if !f.is_zero() {
            list.extend(scan::roots_of(&f)?);
        }
        Some(())
    };
    match c {
        C::Log(a, b, k) => {
            add(a, Rat::zero())?;
            add(b, Rat::zero())?;
            add(b, Rat::one())?;
            if *k > 1
                && a.degree() == Some(0)
                && let Some(root) = exact_positive_rat_root(&a.coeff(0), *k)
            {
                add(b, root)?;
            } else {
                let power = (0..*k).try_fold(P::one(), |acc, _| acc.checked_mul(b).ok())?;
                add(&power.checked_sub(a).ok()?, Rat::zero())?;
            }
        }
        C::Power(b, d) => {
            add(b, Rat::zero())?;
            add(b, Rat::one())?;
            add(d, Rat::zero())?;
        }
        C::LogPower(a, _) => {
            add(a, Rat::zero())?;
            add(a, Rat::one())?;
        }
        C::Reciprocal(a, b, k) => {
            add(a, Rat::zero())?;
            for exponent in [-k, 0, *k] {
                add(a, b.checked_pow(exponent).ok()?)?;
            }
        }
        C::Shifted(b, h) => return Some(vec![Q::from_rat(&Rat::zero()), crossing(b, *h)?]),
    }
    scan::sorted_critical(list)
}

pub(super) fn value(c: &C, x: &Q) -> Option<Option<Ordering>> {
    let at = |p: &P| p.eval_surd(x).ok();
    let one = Q::from_rat(&Rat::one());
    let orient = |s: Ordering, v: Ordering| if v == Less { s.reverse() } else { s };
    Some(match c {
        C::Log(a, b, k) => {
            let (a, b) = (at(a)?, at(b)?);
            if a.sign_real().ok()? != Greater || b.sign_real().ok()? != Greater || b == one {
                return Some(None);
            }
            Some(orient(
                a.cmp_real(&b.checked_pow(*k).ok()?).ok()?,
                b.cmp_real(&one).ok()?,
            ))
        }
        C::Power(b, d) => {
            let b = at(b)?;
            if b.sign_real().ok()? != Greater {
                return Some(None);
            }
            Some(if b == one {
                Equal
            } else {
                orient(at(d)?.sign_real().ok()?, b.cmp_real(&one).ok()?)
            })
        }
        C::LogPower(a, b) => {
            let a = at(a)?;
            if a.sign_real().ok()? != Greater {
                return Some(None);
            }
            Some(orient(a.cmp_real(&one).ok()?, b.cmp(&Rat::one())))
        }
        C::Reciprocal(a, b, k) => {
            let a = at(a)?;
            if a.sign_real().ok()? != Greater || a == one {
                return Some(None);
            }
            // t-k²/t is increasing separately on each side of zero.
            let root = b
                .checked_pow(if a.cmp_real(&one).ok()? == Less {
                    -k
                } else {
                    *k
                })
                .ok()?;
            Some(a.cmp_real(&Q::from_rat(&root)).ok()?)
        }
        C::Shifted(b, h) => {
            if x.sign_real().ok()? != Greater {
                return Some(None);
            }
            Some(crossing(b, *h)?.cmp_real(x).ok()?)
        }
    })
}

fn exact_positive_rat_root(value: &Rat, k: u32) -> Option<Rat> {
    if !value.is_positive() || k <= 1 {
        return None;
    }
    let exp_i32 = i32::try_from(k).ok()?;
    let n = exact_u64_root(value.numer().to_i64()?.try_into().ok()?, k)?;
    let d = exact_u64_root(value.denom().to_i64()?.try_into().ok()?, k)?;
    let root = Rat::new(crate::num::Int::from_u64(n), crate::num::Int::from_u64(d)).ok()?;
    (root.checked_pow(exp_i32).ok().as_ref() == Some(value)).then_some(root)
}

fn exact_u64_root(value: u64, exp: u32) -> Option<u64> {
    let mut lo = 1u64;
    let mut hi = value.min(1_000_000);
    while lo <= hi {
        let mid = lo + (hi - lo) / 2;
        match mid.checked_pow(exp) {
            Some(p) if p == value => return Some(mid),
            Some(p) if p < value => lo = mid + 1,
            _ => hi = mid.checked_sub(1)?,
        }
    }
    None
}
