//! Independent TCB verifier for S1, S3, S5 (`angle_vec`, `prod_cond`, `eval_where`).
//! Strict TCB isolation: independent verification primitives only.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Answer, Confidence, Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::common::{v_cmp, v_const_eq, v_const_rat, v_func_args, v_rat_expr};

pub(super) fn check_setops_expr(problem: &Expr, claimed: &Expr) -> Option<Confidence> {
    if !claimed.free_symbols().is_empty() {
        return None;
    }
    let ok = verify_angle_vec(problem, claimed)
        || verify_prod_convex_exp(problem, claimed)
        || super::setops_ew_v::verify_eval_where_ap(problem, claimed)
        || super::setops_ew_v::verify_eval_where_vec_inter(problem, claimed);
    ok.then_some(Confidence::Proved)
}

pub(super) fn check_setops_iv(problem: &Expr, answer: &Answer) -> Option<Confidence> {
    let Answer::IntervalSet { intervals, .. } = answer else {
        return None;
    };
    super::setops_ew_v::verify_eval_where_quad_range(problem, intervals)
        .then_some(Confidence::Proved)
}

fn verify_angle_vec(problem: &Expr, claimed: &Expr) -> bool {
    let Some(cos_q) = v_angle_vec_cos(problem) else {
        return false;
    };
    let expected = Expr::func(FuncKind::Acos, vec![cos_q.to_expr()]);
    v_const_eq(claimed, &expected)
        || (v_const_eq(&cos_q.to_expr(), &Expr::int(1)) && v_const_eq(claimed, &Expr::int(0)))
        || (v_const_eq(&cos_q.to_expr(), &Expr::int(-1))
            && v_const_eq(claimed, &Expr::Const(MathConst::Pi)))
        || (v_const_eq(&cos_q.to_expr(), &Expr::int(0))
            && Rat::new(Int::from_i64(1), Int::from_i64(2))
                .ok()
                .is_some_and(|h| {
                    v_const_eq(
                        claimed,
                        &Expr::mul(vec![v_rat_expr(&h), Expr::Const(MathConst::Pi)]),
                    )
                }))
}

fn v_angle_vec_cos(problem: &Expr) -> Option<QuadSurd> {
    let [u_e, v_e] = v_func_args(problem, "angle_vec", 2)? else {
        return None;
    };
    let (u, v) = (v_rat_tuple(u_e)?, v_rat_tuple(v_e)?);
    if u.len() < 2 || u.len() != v.len() {
        return None;
    }
    let (mut dot, mut nu2, mut nv2) = (Rat::zero(), Rat::zero(), Rat::zero());
    for (ui, vi) in u.iter().zip(&v) {
        dot = dot.checked_add(&ui.checked_mul(vi).ok()?).ok()?;
        nu2 = nu2.checked_add(&ui.checked_mul(ui).ok()?).ok()?;
        nv2 = nv2.checked_add(&vi.checked_mul(vi).ok()?).ok()?;
    }
    if !nu2.is_positive() || !nv2.is_positive() {
        return None;
    }
    let denom = QuadSurd::from_sqrt_rat(&nu2.checked_mul(&nv2).ok()?).ok()?;
    QuadSurd::from_rat(&dot).checked_div(&denom).ok()
}

pub(super) fn v_rat_tuple(e: &Expr) -> Option<Vec<Rat>> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = e
    else {
        return None;
    };
    (name.as_str() == "tuple_expr")
        .then(|| args.iter().map(v_const_rat).collect::<Option<Vec<_>>>())?
}

fn verify_prod_convex_exp(problem: &Expr, claimed: &Expr) -> bool {
    let Some([sb, body]) = v_func_args(problem, "prod_cond", 2) else {
        return false;
    };
    let Expr::Symbol(x) = body else { return false };
    let Some([dom, eq]) = v_func_args(sb, "set_builder", 2) else {
        return false;
    };
    let Some([xi, sr]) = v_func_args(dom, "set_in", 2) else {
        return false;
    };
    if !matches!(xi, Expr::Symbol(s) if s == x) || v_func_args(sr, "set_R", 1).is_none() {
        return false;
    }
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return false;
    };
    let Some((a, b, c, px)) = v_parse_cexp(l, r, x) else {
        return false;
    };
    if v_cmp(&a, &Expr::int(0)) != Some(Ordering::Greater)
        || v_cmp(&b, &Expr::int(0)) != Some(Ordering::Greater)
        || v_cmp(&c, &Expr::int(0)) != Some(Ordering::Greater)
        || v_const_eq(&a, &b)
    {
        return false;
    }
    let ls = Expr::add(vec![Expr::pow(a, Expr::int(2)), Expr::pow(b, Expr::int(2))]);
    let rs = Expr::mul(vec![Expr::int(2), Expr::pow(c, Expr::int(2))]);
    if !v_const_eq(&ls, &rs) {
        return false;
    }
    let Ok(p2) = px.checked_sub(&UniPoly::constant(Rat::from_i64(2))) else {
        return false;
    };
    let (Some(r0), Some(r2)) = (v_qprod(&px), v_qprod(&p2)) else {
        return false;
    };
    let Ok(prod) = r0.checked_mul(&r2) else {
        return false;
    };
    v_const_eq(claimed, &v_rat_expr(&prod))
}

fn v_parse_cexp(l: &Expr, r: &Expr, x: &SymbolId) -> Option<(Expr, Expr, Expr, UniPoly)> {
    for (s, sm) in [(l, r), (r, l)] {
        let Expr::Mul(xs) = s else { continue };
        let (mut c, mut pw) = (Rat::one(), None);
        let mut ok = true;
        for it in xs {
            if let Some(rv) = v_const_rat(it) {
                c = c.checked_mul(&rv).ok()?;
            } else if pw.is_none()
                && let Expr::Pow(b, ex) = it
            {
                pw = Some((b.as_ref().clone(), ex.as_ref().clone()));
            } else {
                ok = false;
                break;
            }
        }
        if !ok || c != Rat::from_i64(2) {
            continue;
        }
        let (cb, ce) = pw?;
        let Expr::Add(ts) = sm else { continue };
        if ts.len() != 2 {
            continue;
        }
        let (Expr::Pow(ab, ae), Expr::Pow(bb, be)) = (&ts[0], &ts[1]) else {
            continue;
        };
        if !ab.free_symbols().is_empty()
            || !bb.free_symbols().is_empty()
            || !cb.free_symbols().is_empty()
        {
            continue;
        }
        let (pc, pa, pb) = (
            UniPoly::from_expr(&ce, x).ok()??,
            UniPoly::from_expr(ae, x).ok()??,
            UniPoly::from_expr(be, x).ok()??,
        );
        if pc == pa && pc == pb && pc.degree() == Some(2) {
            return Some((ab.as_ref().clone(), bb.as_ref().clone(), cb, pc));
        }
    }
    None
}

fn v_qprod(p: &UniPoly) -> Option<Rat> {
    if p.degree() != Some(2) {
        return None;
    }
    let (a, b, c) = (p.coeff(2), p.coeff(1), p.coeff(0));
    let d = b
        .checked_mul(&b)
        .ok()?
        .checked_sub(
            &Rat::from_i64(4)
                .checked_mul(&a)
                .ok()?
                .checked_mul(&c)
                .ok()?,
        )
        .ok()?;
    if d.is_positive() {
        c.checked_div(&a).ok()
    } else if d.is_zero() {
        b.neg_val()
            .checked_div(&a.checked_mul(&Rat::from_i64(2)).ok()?)
            .ok()
    } else {
        None
    }
}
