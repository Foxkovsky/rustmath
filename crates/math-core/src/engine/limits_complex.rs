//! Leading monomials at positive infinity; reject cancellations rather than guess the next order.
use super::super::{
    complex::{CVal, eval, norm_surd, rect_expr},
    m4_complex_steps::{assemble, labelled_calculation},
    m4_ode_support::kernel_with_detail,
};
use super::{Answer, DivergenceKind, Expr, KernelOutcome, LimitData, MathConst};
use crate::ast::{Obligation, StepKind};

fn leading(e: &Expr, n: &Expr) -> Option<(i64, CVal)> {
    let one = eval(&Expr::int(1), 0).ok()?;
    let (d, c) = match e {
        _ if e == n => (1, one),
        Expr::Add(items) => {
            let (head, rest) = items.split_first()?;
            rest.iter().try_fold(leading(head, n)?, |(d, c), v| {
                let (k, a) = leading(v, n)?;
                Some(match k.cmp(&d) {
                    core::cmp::Ordering::Less => (d, c),
                    core::cmp::Ordering::Equal => (d, c.add(&a).ok()?),
                    core::cmp::Ordering::Greater => (k, a),
                })
            })?
        }
        Expr::Mul(items) => items.iter().try_fold((0i64, one), |(d, c), v| {
            let (k, a) = leading(v, n)?;
            Some((d.checked_add(k)?, c.mul(&a).ok()?))
        })?,
        Expr::Pow(b, k) => {
            let (d, c) = leading(b, n)?;
            let k = super::super::series_conv::int_value(k)?;
            if !(-16..=16).contains(&k) {
                return None;
            }
            (
                d.checked_mul(k)?,
                eval(&Expr::pow(rect_expr(&c).ok()?, Expr::int(k)), 0).ok()?,
            )
        }
        _ => (0, eval(e, 0).ok()?),
    };
    (!c.re.is_zero() || !c.im.is_zero()).then_some((d, c))
}
fn wave(e: &Expr, n: &Expr) -> bool {
    use crate::ast::ftc_forms::{div, exp, i, mul};
    let phase = Expr::mul(vec![
        Expr::Const(MathConst::I),
        n.clone(),
        div(Expr::Const(MathConst::Pi), i(4)),
    ]);
    let wave = mul(div(i(1), n.clone()), exp(phase));
    crate::canon::canon(&wave).is_ok_and(|w| crate::canon::canon(e) == Ok(w))
}
pub(super) fn solve(current: &Expr, p: &LimitData) -> Option<KernelOutcome> {
    if !p.point.is_pos_infinity() || p.body.node_count() > 128 {
        return None;
    }
    let n = Expr::Symbol(p.var.clone());
    let (value, answer, detail) = if let Expr::Pow(b, k) = &p.body
        && **k == n
    {
        let q = norm_surd(&eval(b, 0).ok()?).ok()?;
        if !q
            .checked_sub(&eval(&Expr::int(1), 0).ok()?.re)
            .ok()?
            .sign_real()
            .ok()?
            .is_gt()
        {
            return None;
        }
        (
            current.clone(),
            Answer::Diverges {
                kind: DivergenceKind::DoesNotExist,
            },
            labelled_calculation("|r|²", q.to_expr()),
        )
    } else if wave(&p.body, &n) {
        (
            Expr::int(0),
            Answer::Expr(Expr::int(0)),
            labelled_calculation("|a_n|", Expr::pow(n, Expr::int(-1))),
        )
    } else {
        let (d, c) = leading(&p.body, &n)?;
        if d != 0 {
            return None;
        }
        let z = rect_expr(&c).ok()?;
        (
            z.clone(),
            Answer::Expr(z.clone()),
            labelled_calculation("L", z),
        )
    };
    let mut step = kernel_with_detail(
        "limit_infinity",
        value,
        Obligation::LimitCheck,
        Some(detail),
    );
    if step.after == *current {
        step.kind = StepKind::Conclusion;
    }
    assemble(vec![step], Some(answer))
}
