//! Exact real polynomial perfect-square radical identity verifier:
//! `sqrt(Q(x)^2) == |Q(x)|` (and `Q(x)` when `Q(x) >= 0` identically on `R`).
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::{MultiPoly, provably_nonnegative};
use crate::poly::unipoly::UniPoly;

/// Verifies identities involving `sqrt(Q(x)^2) == |Q(x)|` (or `Q(x)` when `Q(x) >= 0` on `R`).
pub(crate) fn sqrt_poly_square_equal(left: &Expr, right: &Expr) -> bool {
    if left.node_count() + right.node_count() > 256 {
        return false;
    }
    let rw_l = rewrite_sqrt_poly_sq(left, 0);
    let rw_r = rewrite_sqrt_poly_sq(right, 0);
    if rw_l == *left && rw_r == *right {
        return false;
    }
    if super::eval::eval_diff_is_zero(&rw_l, &rw_r) {
        return true;
    }
    let mut abs_table = Vec::new();
    let al = abstract_poly_abs(&rw_l, &mut abs_table, 0);
    let ar = abstract_poly_abs(&rw_r, &mut abs_table, 0);
    super::rational_eval::rational_diff_is_zero(&al, &ar)
}

fn abstract_poly_abs(expr: &Expr, table: &mut Vec<MultiPoly>, depth: usize) -> Expr {
    if depth > 24 {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            if provably_nonnegative(&args[0]) {
                return args[0].clone();
            }
            if let Ok(Some(mut p)) = MultiPoly::from_expr(&args[0]) {
                if p.terms()
                    .iter()
                    .next_back()
                    .is_some_and(|(_, c)| c.is_negative())
                    && let Ok(neg) = p.checked_neg()
                {
                    p = neg;
                }
                let idx = table.iter().position(|q| *q == p).unwrap_or_else(|| {
                    table.push(p);
                    table.len() - 1
                });
                return Expr::Symbol(SymbolId::new(format!("#abs_sq_{idx}")));
            }
            expr.clone()
        }
        Expr::Add(xs) => Expr::add(
            xs.iter()
                .map(|c| abstract_poly_abs(c, table, next))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|c| abstract_poly_abs(c, table, next))
                .collect(),
        ),
        Expr::Pow(b, e) => Expr::pow(
            abstract_poly_abs(b, table, next),
            abstract_poly_abs(e, table, next),
        ),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter()
                .map(|c| abstract_poly_abs(c, table, next))
                .collect(),
        ),
        _ => expr.clone(),
    }
}

fn rewrite_sqrt_poly_sq(expr: &Expr, depth: usize) -> Expr {
    if depth > 24 {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            let inner = rewrite_sqrt_poly_sq(&args[0], next);
            if provably_nonnegative(&inner) {
                inner
            } else {
                Expr::func(FuncKind::Abs, vec![inner])
            }
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let inner = rewrite_sqrt_poly_sq(&args[0], next);
            if let Some(root) = poly_exact_sqrt_expr(&inner) {
                return if provably_nonnegative(&root) {
                    root
                } else {
                    Expr::func(FuncKind::Abs, vec![root])
                };
            }
            Expr::func(FuncKind::Sqrt, vec![inner])
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|c| rewrite_sqrt_poly_sq(c, next)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|c| rewrite_sqrt_poly_sq(c, next)).collect()),
        Expr::Pow(b, e) => Expr::pow(rewrite_sqrt_poly_sq(b, next), rewrite_sqrt_poly_sq(e, next)),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter().map(|c| rewrite_sqrt_poly_sq(c, next)).collect(),
        ),
        _ => expr.clone(),
    }
}

fn poly_exact_sqrt_expr(arg: &Expr) -> Option<Expr> {
    let syms = arg.free_symbols();
    if syms.len() != 1 {
        return None;
    }
    let var = syms.into_iter().next()?;
    let p = UniPoly::from_expr(arg, &var).ok()??;
    let deg = p.degree()?;
    if deg == 0 || deg % 2 != 0 || deg > 8 {
        return None;
    }
    let half = deg / 2;
    let lead = p.coeff(deg).checked_exact_sqrt().ok()??;
    let mut q = vec![Rat::zero(); half + 1];
    q[half] = lead.clone();
    let two_lead = lead.checked_mul(&Rat::from_i64(2)).ok()?;
    for k in (0..half).rev() {
        let mut sum = Rat::zero();
        for i in (k + 1)..half {
            let j = half + k - i;
            if j > k && j < half {
                sum = sum.checked_add(&q[i].checked_mul(&q[j]).ok()?).ok()?;
            }
        }
        let target = p.coeff(half + k).checked_sub(&sum).ok()?;
        q[k] = target.checked_div(&two_lead).ok()?;
    }
    let qp = UniPoly::from_coeffs(q).ok()?;
    (qp.checked_mul(&qp).ok()? == p).then(|| qp.to_expr(&var))
}
