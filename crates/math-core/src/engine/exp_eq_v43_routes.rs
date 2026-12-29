//! Monotone no-solution check and scaled-power extraction for `exp_eq_v43`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, SymbolId};
use crate::num::Rat;

use super::super::exp_eq_v43_helpers::{PvPoly, flatten_mul};
use super::super::exp_subst_common::{eval_const_rat, vec_to_const_rat};

pub(super) fn monotone_pv_empty(poly: &PvPoly) -> bool {
    let Some(ts): Option<Vec<(Rat, Rat)>> = (poly.len() == 3)
        .then(|| {
            poly.iter()
                .map(|(k, c)| Some((vec_to_const_rat(k)?, c.clone())))
                .collect()
        })
        .flatten()
    else {
        return false;
    };
    (0..3).any(|i| {
        let ((b0, c0), rest) = (
            &ts[i],
            ts.iter()
                .enumerate()
                .filter(|(j, _)| *j != i)
                .map(|(_, x)| x)
                .collect::<Vec<_>>(),
        );
        let [(b1, c1), (b2, c2)] = rest.as_slice() else {
            return false;
        };
        let (Ok(k1), Ok(k2), Ok(r1), Ok(r2)) = (
            c1.neg_val().checked_div(c0),
            c2.neg_val().checked_div(c0),
            b1.checked_div(b0),
            b2.checked_div(b0),
        ) else {
            return false;
        };
        ((r1 >= Rat::one() && r2 <= Rat::one()) || (r1 <= Rat::one() && r2 >= Rat::one()))
            && (-6..=6i32).any(|d| {
                r1.checked_pow(d)
                    .ok()
                    .and_then(|p| k1.checked_mul(&p).ok())
                    .is_some_and(|v| v >= Rat::one())
                    && r2
                        .checked_pow(d)
                        .ok()
                        .and_then(|p| k2.checked_mul(&p).ok())
                        .is_some_and(|v| v >= Rat::one())
            })
    })
}

pub(super) fn extract_scaled_pow<'a>(
    term: &'a Expr,
    scale: Rat,
    var: &SymbolId,
) -> Option<(Rat, Option<(&'a Expr, &'a Expr)>)> {
    let mut fs = Vec::new();
    flatten_mul(term, &mut fs);
    let (mut coeff, mut pow) = (scale, None);
    for f in fs {
        if let Some(r) = eval_const_rat(f) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if let Expr::Pow(b, e) = f
            && e.free_symbols().contains(var)
            && pow.is_none()
        {
            pow = Some((b.as_ref(), e.as_ref()));
        } else {
            return None;
        }
    }
    Some((coeff, pow))
}
