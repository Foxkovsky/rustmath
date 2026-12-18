//! Exact limits of the root and successive-term ratio on a certified positive tail.
use super::domain_check::substitute_expr;
use super::m4_support::{int_value, rat_value};
use super::numeric_eval::rat_expr;
use super::series_analytic::rows;
use super::series_comparison::flatten;
use super::series_verify::SumParts;
use crate::ast::{
    ConvergenceVerdict, Expr, FuncKind, MathConst, SeriesConvergence, SeriesTestKind, Step,
};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

pub(super) fn check(parts: &SumParts, step: &Step, series: &SeriesConvergence) -> Option<bool> {
    let start = int_value(&parts.lower)?;
    if start < 1 || series.sum.is_some() || !step.args.is_empty() {
        return None;
    }
    let n = Expr::Symbol(parts.var.clone());
    let (label, quantity, limit, decays) = if series.test == SeriesTestKind::RootTest {
        let Expr::Pow(b, e) = &parts.body else {
            return None;
        };
        if **b != Expr::constant(MathConst::E) {
            return None;
        }
        let p = UniPoly::from_expr(e, &parts.var).ok()??;
        if p.degree()? < 2 {
            return None;
        }
        let decays = p.leading_coeff()?.is_negative();
        let limit = if decays {
            Expr::int(0)
        } else {
            Expr::infinity()
        };
        (
            "r_n",
            Expr::pow(parts.body.clone(), Expr::pow(n, Expr::int(-1))),
            limit,
            decays,
        )
    } else {
        let next = substitute_expr(&parts.body, &parts.var, &Expr::add(vec![n, Expr::int(1)]));
        let quotient = Expr::mul(vec![next, Expr::pow(parts.body.clone(), Expr::int(-1))]);
        let (limit, decays) = ratio(parts, start)?;
        ("q_n", quotient, limit, decays)
    };
    let verdict = if decays {
        ConvergenceVerdict::ConvergesAbsolutely
    } else {
        ConvergenceVerdict::Diverges
    };
    Some(series.verdict == verdict && rows(step, &[(label, quantity)], &[("L", limit)]))
}

fn ratio(parts: &SumParts, start: i64) -> Option<(Expr, bool)> {
    let mut factors = Vec::new();
    flatten(&parts.body, 1, &mut factors)?;
    let n = Expr::Symbol(parts.var.clone());
    let (mut d, mut exp, mut c) = (0i64, 0i64, Rat::one());
    for (f, k) in factors {
        match f {
            Expr::Pow(b, e) if **b == n && **e == n => {
                // (n+1)^(n+1)/n^n = (n+1)(1+1/n)^n.
                d = d.checked_add(k)?;
                exp = exp.checked_add(k)?;
            }
            Expr::Pow(b, e) => {
                let p = UniPoly::from_expr(e, &parts.var).ok()??;
                if p.degree() != Some(1) || !p.coeff(1).is_integer() {
                    return None;
                }
                let slope = p.coeff(1).numer().to_i64()?.checked_mul(k)?;
                if **b == Expr::constant(MathConst::E) {
                    exp = exp.checked_add(slope)?;
                } else {
                    let r = rat_value(b)?;
                    if !r.is_positive() || slope.unsigned_abs() > 64 {
                        return None;
                    }
                    c = c
                        .checked_mul(&r.checked_pow(i32::try_from(slope).ok()?).ok()?)
                        .ok()?;
                }
            }
            Expr::Func(FuncKind::Factorial, args) if args.len() == 1 => {
                let p = UniPoly::from_expr(&args[0], &parts.var).ok()??;
                if p.degree() != Some(1) || !p.coeff(1).is_integer() || !p.coeff(0).is_integer() {
                    return None;
                }
                let a = p.coeff(1);
                let first = a
                    .checked_mul(&Rat::from_i64(start))
                    .ok()?
                    .checked_add(&p.coeff(0))
                    .ok()?;
                let count = a.numer().to_i64()?;
                if !(1..=16).contains(&count) || first.is_negative() {
                    return None;
                }
                // The quotient contributes a consecutive linear factor for every step in the index.
                for _ in 0..count {
                    d = d.checked_add(k)?;
                    c = c
                        .checked_mul(&a.checked_pow(i32::try_from(k).ok()?).ok()?)
                        .ok()?;
                }
            }
            _ => {
                let p = UniPoly::from_expr(f, &parts.var).ok()??;
                if p.is_zero() || p.coeffs().iter().any(Rat::is_negative) {
                    return None;
                }
            }
        }
    }
    classify(d, exp, c)
}
fn classify(d: i64, exp: i64, c: Rat) -> Option<(Expr, bool)> {
    match d.cmp(&0) {
        core::cmp::Ordering::Less => Some((Expr::int(0), true)),
        core::cmp::Ordering::Greater => Some((Expr::infinity(), false)),
        _ if exp == 0 && !c.is_one() => Some((rat_expr(&c), c < Rat::one())),
        _ if c.is_one() && exp != 0 => {
            let e = Expr::constant(MathConst::E);
            let limit = if exp == 1 {
                e
            } else {
                Expr::pow(e, Expr::int(exp))
            };
            Some((limit, exp < 0))
        }
        _ => None,
    }
}
