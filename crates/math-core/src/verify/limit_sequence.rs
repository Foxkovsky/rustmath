//! A nonzero polynomial has only finitely many integer zeros, so the tail is defined.
use super::super::{complex_poly_equiv::tends_to_zero, complex_verify_core::split};
use super::{Answer, Confidence, Ctx, Expr, LimitParts, Step};
use crate::ast::ftc_forms::{i, mul};
use crate::ast::{DivergenceKind, MathConst as C, StepDetail};

fn unit_wave(e: &Expr, n: &Expr) -> Option<bool> {
    let Expr::Mul(parts) = e else { return None };
    let [a, Expr::Pow(b, phase)] = parts.as_slice() else {
        return None;
    };
    let (one, d) = crate::poly::unipoly::series::fraction(a)?;
    if *one != i(1) || d != n || **b != Expr::Const(C::E) {
        return None;
    }
    fn parity(e: &Expr, n: &Expr) -> Option<bool> {
        match e {
            Expr::Const(C::I) => Some(true),
            Expr::Const(C::Pi) | Expr::Rat(_) | Expr::Int(_) => Some(false),
            Expr::Mul(v) => v.iter().try_fold(false, |a, x| Some(a ^ parity(x, n)?)),
            _ if e == n || super::super::exact_eval::constant_rational(e).is_some() => Some(false),
            _ => None,
        }
    }
    parity(phase, n)
}

pub(super) fn check(ctx: &Ctx<'_>, step: &Step, p: &LimitParts) -> Option<Confidence> {
    if !p.point.is_pos_infinity() || p.body.node_count() > 128 {
        return None;
    }
    let n = Expr::Symbol(p.var.clone());
    let StepDetail::Calculations(rows) = step.detail.as_ref()? else {
        return None;
    };
    let [row] = rows.as_slice() else { return None };
    let [w] = row.chain.as_slice() else {
        return None;
    };
    let valid = match ctx.answer? {
        Answer::Diverges {
            kind: DivergenceKind::DoesNotExist,
        } => {
            let Expr::Pow(base, k) = &p.body else {
                return None;
            };
            let z = split(base)?;
            let q =
                z.re.checked_mul(&z.re)
                    .ok()?
                    .checked_add(&z.im.checked_mul(&z.im).ok()?)
                    .ok()?;
            step.before == step.after
                && row.lhs == Some(Expr::sym("|r|²"))
                && **k == n
                && q.checked_sub(&split(&i(1))?.re)
                    .ok()?
                    .sign_real()
                    .ok()?
                    .is_gt()
                && *w == q.to_expr()
        }
        Answer::Expr(v) if *v == step.after => {
            if unit_wave(&p.body, &n) == Some(true) {
                row.lhs == Some(Expr::sym("|a_n|")) && *v == i(0) && *w == Expr::pow(n, i(-1))
            } else {
                split(v)?;
                let rem = Expr::add(vec![p.body.clone(), mul(i(-1), v.clone())]);
                row.lhs == Some(Expr::sym("L")) && *w == *v && tends_to_zero(&rem, &p.var)?
            }
        }
        _ => false,
    };
    valid.then_some(Confidence::Proved)
}
