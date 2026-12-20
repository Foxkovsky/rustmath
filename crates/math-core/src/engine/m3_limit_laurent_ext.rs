//! Extended exact Laurent limit helpers: exponential poles and log-difference rewrites.

#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, LimitDir, SymbolId};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::num::Rat;

use super::limits_helpers::LimitValue;
use super::m3_limit_laurent::{Laurent, eval_laurent_at};

/// Evaluates `base(x)^exp(x)` when `base -> c > 0 (c != 1)` and `exp` has a pole.
pub(super) fn exp_pole_limit(
    base: &Expr,
    exp: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
) -> Option<LimitValue> {
    let f = eval_laurent_at(base, var, point)?;
    if f.exact_zero || f.shift != 0 {
        return None;
    }
    let c = f.coeffs.first()?;
    if !c.is_positive() || c.is_one() {
        return None;
    }
    let g = eval_laurent_at(exp, var, point)?;
    if g.exact_zero || g.shift >= 0 {
        return None;
    }
    let lead_pos = g.coeffs.first()?.is_positive();
    let odd = g.shift.unsigned_abs() % 2 == 1;
    let at_inf = point.is_pos_infinity() || point.is_neg_infinity();
    let eff_dir = if at_inf { LimitDir::Right } else { dir };

    let g_pos_inf = match eff_dir {
        LimitDir::Right => lead_pos,
        LimitDir::Left => lead_pos != odd,
        LimitDir::Both if odd => return Some(LimitValue::DoesNotExist),
        LimitDir::Both => lead_pos,
    };
    let c_gt_one = *c > Rat::one();
    Some(if c_gt_one == g_pos_inf {
        LimitValue::PosInfinity
    } else {
        LimitValue::Finite(Expr::int(0))
    })
}

/// Rewrites `m*ln(A) - n*ln(B)` into `ln(A^m / B^n)` when `A, B > 0` near `point`.
pub(super) fn combine_log_diff(
    expr: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
) -> Option<Expr> {
    let rewritten = rewrite_log_diff(expr, var, point, dir, 0);
    if rewritten == *expr {
        return None;
    }
    canon(&rewritten).ok()
}

fn rewrite_log_diff(
    expr: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
    depth: usize,
) -> Expr {
    if depth > 24 {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Add(items) => {
            let mapped: Vec<Expr> = items
                .iter()
                .map(|i| rewrite_log_diff(i, var, point, dir, next))
                .collect();
            combine_add_logs(&mapped, var, point, dir).unwrap_or_else(|| Expr::add(mapped))
        }
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|i| rewrite_log_diff(i, var, point, dir, next))
                .collect(),
        ),
        Expr::Pow(b, e) => Expr::pow(
            rewrite_log_diff(b, var, point, dir, next),
            rewrite_log_diff(e, var, point, dir, next),
        ),
        other => other.clone(),
    }
}

fn combine_add_logs(items: &[Expr], var: &SymbolId, point: &Expr, dir: LimitDir) -> Option<Expr> {
    let mut pos_logs: Vec<(i64, Expr)> = Vec::new();
    let mut neg_logs: Vec<(i64, Expr)> = Vec::new();
    let mut rest = Vec::new();
    for item in items {
        if let Some((coeff, arg)) = parse_int_ln_term(item)
            && positive_near_point(&arg, var, point, dir)
        {
            if coeff > 0 {
                pos_logs.push((coeff, arg));
            } else {
                neg_logs.push((-coeff, arg));
            }
        } else {
            rest.push(item.clone());
        }
    }
    if pos_logs.is_empty() || neg_logs.is_empty() {
        return None;
    }
    let mut factors = Vec::with_capacity(pos_logs.len() + neg_logs.len());
    for (k, arg) in pos_logs {
        factors.push(pow_small(arg, k));
    }
    for (k, arg) in neg_logs {
        factors.push(pow_small(arg, -k));
    }
    let combined_arg = if factors.len() == 1 {
        factors.remove(0)
    } else {
        Expr::mul(factors)
    };
    rest.push(Expr::ln(combined_arg));
    Some(if rest.len() == 1 {
        rest.remove(0)
    } else {
        Expr::add(rest)
    })
}

fn parse_int_ln_term(expr: &Expr) -> Option<(i64, Expr)> {
    match expr {
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => Some((1, args[0].clone())),
        Expr::Mul(items) if items.len() == 2 => {
            let parse_pair = |c: &Expr, l: &Expr| -> Option<(i64, Expr)> {
                let r = as_rat(c).filter(Rat::is_integer)?;
                let k = r.numer().to_i64()?;
                if k == 0 || k.abs() > 4 {
                    return None;
                }
                let Expr::Func(FuncKind::Ln, args) = l else {
                    return None;
                };
                (args.len() == 1).then(|| (k, args[0].clone()))
            };
            parse_pair(&items[0], &items[1]).or_else(|| parse_pair(&items[1], &items[0]))
        }
        _ => None,
    }
}

fn pow_small(base: Expr, exp: i64) -> Expr {
    if exp == 1 {
        base
    } else {
        Expr::pow(base, Expr::int(exp))
    }
}

fn positive_near_point(expr: &Expr, var: &SymbolId, point: &Expr, dir: LimitDir) -> bool {
    let Some(series) = eval_laurent_at(expr, var, point) else {
        return false;
    };
    positive_laurent(&series, point, dir)
}

fn positive_laurent(series: &Laurent, point: &Expr, dir: LimitDir) -> bool {
    let Some(lead) = series.coeffs.first() else {
        return false;
    };
    if series.exact_zero || lead.is_zero() {
        return false;
    }
    if point.is_pos_infinity() || point.is_neg_infinity() {
        // Both +inf (x = 1/t) and -inf (x = -1/t) approach t -> 0^+.
        return lead.is_positive();
    }
    if series.shift == 0 {
        return lead.is_positive();
    }
    let odd = series.shift.unsigned_abs() % 2 == 1;
    match dir {
        LimitDir::Right => lead.is_positive(),
        LimitDir::Left => lead.is_positive() != odd,
        LimitDir::Both => !odd && lead.is_positive(),
    }
}
