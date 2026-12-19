//! Critical polynomials in x; keep undefined cells separate from negative signs.
use super::{Equal, Greater, Ordering, P, Rat, product};
use crate::poly::unipoly::sign::bases::Comparison as C;

pub(super) fn boundaries(c: &C) -> Option<Vec<P>> {
    let offset = |p: &P, k: Rat| p.checked_sub(&P::constant(k)).ok();
    Some(match c {
        C::Log(a, b, k) => {
            let mut power = P::one();
            for _ in 0..*k {
                power = power.checked_mul(b).ok()?
            }
            vec![
                a.clone(),
                b.clone(),
                offset(b, Rat::one())?,
                a.checked_sub(&power).ok()?,
            ]
        }
        C::Power(b, d) => vec![b.clone(), d.clone(), offset(b, Rat::one())?],
        C::LogPower(a, _) => vec![a.clone(), offset(a, Rat::one())?],
        C::Reciprocal(a, b, k) => vec![
            a.clone(),
            offset(a, Rat::one())?,
            offset(a, b.checked_pow(-k).ok()?)?,
            offset(a, b.checked_pow(*k).ok()?)?,
        ],
        C::Shifted(b, h) => {
            let target = b.checked_pow(*h).ok()?;
            let k = (1..=16).find(|&k| {
                b.checked_pow(k)
                    .and_then(|v| v.checked_mul(&v.checked_sub(&Rat::one())?))
                    .ok()
                    .as_ref()
                    == Some(&target)
            })?;
            let x = P::from_coeffs(vec![Rat::zero(), Rat::one()]).ok()?;
            vec![x.clone(), offset(&x, Rat::from_i64(i64::from(k)))?]
        }
    })
}

pub(super) fn sign(c: &C, s: impl Fn(usize) -> Option<Ordering>) -> Option<Option<Ordering>> {
    if s(0)? != Greater {
        return Some(None);
    }
    Some(match c {
        C::Log(..) if s(1)? != Greater || s(2)? == Equal => None,
        C::Log(..) => Some(product(s(2)?, s(3)?)),
        C::Power(..) => Some(product(s(1)?, s(2)?)),
        C::LogPower(_, b) => Some(product(s(1)?, b.cmp(&Rat::one()))),
        C::Reciprocal(..) if s(1)? == Equal => None,
        C::Reciprocal(..) => Some(product(s(1)?, product(s(2)?, s(3)?))),
        C::Shifted(..) => Some(s(1)?.reverse()),
    })
}
