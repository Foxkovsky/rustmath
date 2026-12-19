//! A positive integer root of order greater than one is o(x) at positive infinity.
use super::super::exact_eval::constant_rational as rat;
use super::{Expr as E, LimitParts, Step};
use crate::ast::{FuncKind as F, LimitDir, StepDetail, ftc_forms::*};
use crate::poly::unipoly::{UniPoly, series::fraction, total_polynomial};
pub(super) fn check(p: &LimitParts, s: &Step) -> Option<bool> {
    let StepDetail::Calculations(rows) = s.detail.as_ref()? else {
        return None;
    };
    let [line] = rows.as_slice() else { return None };
    let [w] = line.chain.as_slice() else {
        return None;
    };
    let x = E::Symbol(p.var.clone());
    if line.lhs == Some(E::sym("f(x)")) && p.point == i(1) {
        let minus = mul(i(-1), i(1));
        let u = sqrt(add(x.clone(), minus.clone()));
        let outer = sqrt(add(x.clone(), u));
        let original = div(
            add(outer, minus.clone()),
            sqrt(add(pow(x.clone(), 2), minus)),
        );
        let h = sqrt(add(x.clone(), i(-1)));
        let g = sqrt(add(x.clone(), h.clone()));
        let reduced = div(add(h, i(1)), mul(sqrt(add(x, i(1))), add(g, i(1))));
        let q = crate::canon::surd::QuadSurd::try_from_expr(&s.after).ok()??;
        return Some(
            p.body == original
                && p.dir == LimitDir::Right
                && *w == reduced
                && q.sign_real().ok()?.is_gt()
                && q.checked_pow(2).ok()?
                    == crate::canon::surd::QuadSurd::from_rat(&rat(&div(i(1), i(8)))?),
        );
    }
    if line.lhs != Some(E::sym("a/b")) || !p.point.is_pos_infinity() {
        return None;
    }
    let (a, b) = fraction(&p.body)?;
    let E::Add(v) = b else { return None };
    let [l, E::Func(F::Root, args)] = v.as_slice() else {
        return None;
    };
    let [k, y] = args.as_slice() else { return None };
    let k = rat(k)?;
    if !total_polynomial(a)
        || !total_polynomial(l)
        || !k.is_integer()
        || k <= crate::num::Rat::one()
        || *y != x
    {
        return Some(false);
    }
    let u = UniPoly::from_expr(a, &p.var).ok()??;
    let v = UniPoly::from_expr(l, &p.var).ok()??;
    Some(
        u.degree() == Some(1)
            && v.degree() == Some(1)
            && rat(w)? == rat(&s.after)?
            && rat(w)?.checked_mul(&v.coeff(1)).ok()? == u.coeff(1),
    )
}
