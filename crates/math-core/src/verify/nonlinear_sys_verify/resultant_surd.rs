//! Independent real-root counts on a specialized fiber. All coefficients
//! lie in the same ordered quadratic field, even when roots lie outside it.
use crate::canon::surd::QuadSurd as Q;
use crate::num::Rat;
use crate::poly::MAX_POLY_DEGREE;
use crate::poly::bivariate::BiPoly;

pub(super) type Row = BiPoly<MAX_POLY_DEGREE>;

pub(super) fn count(rows: &[Row; 2], poles: &[Row], x: &Q) -> Option<usize> {
    let mut h = gcd(rows[0].eval_param(x)?, rows[1].eval_param(x)?)?;
    for pole in poles {
        let d = pole.eval_param(x)?;
        if d.is_empty() {
            return Some(0);
        }
        if h.is_empty() {
            continue;
        }
        // Strip every power of a forbidden factor. A root can have
        // higher multiplicity in the equations than in its guard.
        while h.len() > 1 {
            let common = gcd(h.clone(), d.clone())?;
            if common.len() == 1 {
                break;
            }
            let (q, r) = divide(h, &common)?;
            if !r.is_empty() {
                return None;
            }
            h = q;
        }
    }
    sturm(h)
}

fn trim(mut p: Vec<Q>) -> Vec<Q> {
    while p.last().is_some_and(Q::is_zero) {
        p.pop();
    }
    p
}

fn divide(mut a: Vec<Q>, b: &[Q]) -> Option<(Vec<Q>, Vec<Q>)> {
    let lead = b.last()?;
    let mut q = vec![Q::from_rat(&Rat::zero()); (a.len() + 1).saturating_sub(b.len())];
    while let Some(k) = a.len().checked_sub(b.len()) {
        q[k] = a.last()?.checked_div(lead).ok()?;
        for (c, d) in a[k..].iter_mut().zip(b) {
            *c = c.checked_sub(&q[k].checked_mul(d).ok()?).ok()?;
        }
        if !a.last()?.is_zero() {
            return None;
        }
        a = trim(a);
    }
    Some((q, a))
}

fn gcd(mut a: Vec<Q>, mut b: Vec<Q>) -> Option<Vec<Q>> {
    while !b.is_empty() {
        let rem = divide(a, &b)?.1;
        a = b;
        b = rem;
    }
    Some(a)
}

// The difference of variations at the two infinities receives a
// contribution only when consecutive degrees have opposite parity.
// A common factor of h and h' multiplies all signs at an endpoint by
// the same sign, so repeated roots count once.
fn sturm(mut a: Vec<Q>) -> Option<usize> {
    let mut sign = a.last()?.sign_real().ok()?;
    let mut b = a
        .iter()
        .enumerate()
        .skip(1)
        .map(|(i, c)| {
            let k = Q::from_rat(&Rat::from_i64(i64::try_from(i).ok()?));
            c.checked_mul(&k).ok()
        })
        .collect::<Option<Vec<_>>>()?;
    let mut n = 0i32;
    while let Some(lead) = b.last() {
        let next = lead.sign_real().ok()?;
        if a.len() % 2 != b.len() % 2 {
            n += if sign == next { 1 } else { -1 };
        }
        sign = next;
        let mut r = divide(a, &b)?.1;
        for c in &mut r {
            *c = Q::from_rat(&Rat::zero()).checked_sub(c).ok()?;
        }
        a = b;
        b = r;
    }
    usize::try_from(n).ok()
}
