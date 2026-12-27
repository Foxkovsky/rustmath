//! Numeric windows for sampled intervals.

#![forbid(unsafe_code)]

use crate::ast::{Constraint, Expr, FuncKind, RelOp, SymbolId};

use super::util::{tcb_eval_const, tcb_eval_var, tcb_guards};

/// Finite bounding box `[lo, hi]` derived strictly from domain/system bounds.
#[derive(Clone, Debug)]
pub(super) struct TcbBox {
    pub(super) lo: f64,
    pub(super) hi: f64,
}

/// Independently extracts a finite bounding box `[lo, hi]` from intrinsic guards and
/// system inequality bounds (`linear`, `downward quadratic`, or `|a*x + b| <= c`).
pub(super) fn tcb_extract_box(problem: &Expr, var: &SymbolId) -> Option<TcbBox> {
    let guards = tcb_guards(problem);
    let (mut lo, mut hi): (Option<f64>, Option<f64>) = (None, None);
    for g in &guards {
        let e = match g {
            Constraint::NonNegative(e) | Constraint::Positive(e) => e,
            _ => continue,
        };
        if let Some((bl, bh)) = quad_or_lin_bounds_f64(e, var) {
            if let Some(v) = bl {
                lo = Some(lo.map_or(v, |p| p.max(v)));
            }
            if let Some(v) = bh {
                hi = Some(hi.map_or(v, |p| p.min(v)));
            }
        }
    }
    if let Expr::System(items) = problem {
        for item in items {
            if let Some((bl, bh)) = rel_bounds_f64(item, var) {
                if let Some(v) = bl {
                    lo = Some(lo.map_or(v, |p| p.max(v)));
                }
                if let Some(v) = bh {
                    hi = Some(hi.map_or(v, |p| p.min(v)));
                }
            }
        }
    }
    let (lv, hv) = (lo?, hi?);
    (hv - lv <= 200.0).then_some(TcbBox { lo: lv, hi: hv })
}

fn rel_bounds_f64(rel: &Expr, var: &SymbolId) -> Option<(Option<f64>, Option<f64>)> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    if matches!(op, RelOp::Lt | RelOp::Le)
        && let Expr::Func(FuncKind::Abs, a) = l.as_ref()
        && a.len() == 1
        && r.free_symbols().is_empty()
    {
        let rv = tcb_eval_const(r)?;
        let (f0, f1, f2) = (
            tcb_eval_var(&a[0], var, 0.0)?,
            tcb_eval_var(&a[0], var, 1.0)?,
            tcb_eval_var(&a[0], var, 2.0)?,
        );
        let m = f1 - f0;
        if m.abs() > 1e-9 && ((f2 - f1) - m).abs() < 1e-8 {
            let (x1, x2) = ((rv - f0) / m, (-rv - f0) / m);
            return Some((Some(x1.min(x2)), Some(x1.max(x2))));
        }
    }
    let expr = match op {
        RelOp::Ge | RelOp::Gt => Expr::add(vec![
            l.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
        ]),
        RelOp::Le | RelOp::Lt => Expr::add(vec![
            r.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), l.as_ref().clone()]),
        ]),
        _ => return None,
    };
    quad_or_lin_bounds_f64(&expr, var)
}

fn quad_or_lin_bounds_f64(expr: &Expr, var: &SymbolId) -> Option<(Option<f64>, Option<f64>)> {
    if !is_poly_in_var(expr, var) {
        return None;
    }
    let (y0, y1, ym1, y2) = (
        tcb_eval_var(expr, var, 0.0)?,
        tcb_eval_var(expr, var, 1.0)?,
        tcb_eval_var(expr, var, -1.0)?,
        tcb_eval_var(expr, var, 2.0)?,
    );
    let (a, b, c) = (0.5 * (y1 + ym1) - y0, 0.5 * (y1 - ym1), y0);
    if ((4.0 * a + 2.0 * b + c) - y2).abs() > 1e-7 {
        return None;
    }
    if a.abs() < 1e-10 {
        if b.abs() < 1e-10 {
            return None;
        }
        let r = -c / b;
        return Some(if b > 0.0 {
            (Some(r), None)
        } else {
            (None, Some(r))
        });
    }
    if a > 0.0 {
        return None;
    }
    let disc = b * b - 4.0 * a * c;
    if disc < -1e-9 {
        return Some((Some(1.0), Some(-1.0)));
    }
    let sd = disc.max(0.0).sqrt();
    let (r1, r2) = ((-b - sd) / (2.0 * a), (-b + sd) / (2.0 * a));
    Some((Some(r1.min(r2)), Some(r1.max(r2))))
}

fn is_poly_in_var(e: &Expr, var: &SymbolId) -> bool {
    if !e.free_symbols().contains(var) {
        return true;
    }
    match e {
        Expr::Symbol(s) => s == var,
        Expr::Add(xs) | Expr::Mul(xs) => xs.iter().all(|x| is_poly_in_var(x, var)),
        Expr::Pow(b, ex) => {
            is_poly_in_var(b, var)
                && matches!(ex.as_ref(), Expr::Int(v) if v.to_i64().is_some_and(|k| (0..=2).contains(&k)))
        }
        _ => false,
    }
}
