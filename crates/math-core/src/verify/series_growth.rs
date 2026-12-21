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
    if start < 0 || series.sum.is_some() || !step.args.is_empty() {
        return None;
    }
    let n = Expr::Symbol(parts.var.clone());
    let (label, quantity, limit, decays) = if series.test == SeriesTestKind::RootTest {
        if start < 1 {
            return None;
        }
        let decays = super_exp_root_decays(&parts.body, &parts.var)?;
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

fn super_exp_root_decays(body: &Expr, var: &crate::ast::SymbolId) -> Option<bool> {
    let items: Vec<&Expr> = match body {
        Expr::Mul(xs) => xs.iter().collect(),
        other => vec![other],
    };
    let mut exp_decays: Option<bool> = None;
    let sym = Expr::Symbol(var.clone());
    for item in items {
        if let Expr::Pow(b, e) = item
            && **b == Expr::constant(MathConst::E)
            && let Some(p) = UniPoly::from_expr(e, var).ok()?
            && p.degree()? >= 2
        {
            if exp_decays.is_some() {
                return None;
            }
            exp_decays = Some(p.leading_coeff()?.is_negative());
        } else if let Expr::Pow(b, e) = item
            && **b == sym
            && **e == sym
        {
            continue;
        } else {
            return None;
        }
    }
    exp_decays
}

fn ratio_pow(
    b: &Expr,
    e: &Expr,
    var: &crate::ast::SymbolId,
    k: i64,
    exp: &mut i64,
    c: &mut Rat,
    log_base: &mut Option<(Rat, i64)>,
) -> Option<()> {
    let p = UniPoly::from_expr(e, var).ok()??;
    if p.degree() != Some(1) || !p.coeff(1).is_integer() {
        return None;
    }
    let slope = p.coeff(1).numer().to_i64()?.checked_mul(k)?;
    if *b == Expr::constant(MathConst::E) {
        *exp = exp.checked_add(slope)?;
        return Some(());
    }
    if let Expr::Func(FuncKind::Ln, args) = b
        && let [arg] = args.as_slice()
        && let Some(val) = rat_value(arg)
        && val > Rat::one()
    {
        if log_base.is_some() {
            return None;
        }
        *log_base = Some((val, slope));
        return Some(());
    }
    let r = rat_value(b)?;
    if !r.is_positive() || slope.unsigned_abs() > 64 {
        return None;
    }
    *c = c
        .checked_mul(&r.checked_pow(i32::try_from(slope).ok()?).ok()?)
        .ok()?;
    Some(())
}

fn ratio(parts: &SumParts, start: i64) -> Option<(Expr, bool)> {
    let mut factors = Vec::new();
    flatten(&parts.body, 1, &mut factors)?;
    let n = Expr::Symbol(parts.var.clone());
    let (mut d, mut exp, mut c) = (0i64, 0i64, Rat::one());
    let mut log_base: Option<(Rat, i64)> = None;
    for (f, k) in factors {
        match f {
            Expr::Pow(b, e) if **b == n && **e == n => {
                if start < 1 {
                    return None;
                }
                d = d.checked_add(k)?;
                exp = exp.checked_add(k)?;
            }
            Expr::Pow(b, e) => {
                ratio_pow(b, e, &parts.var, k, &mut exp, &mut c, &mut log_base)?;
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
                for _ in 0..count {
                    d = d.checked_add(k)?;
                    c = c
                        .checked_mul(&a.checked_pow(i32::try_from(k).ok()?).ok()?)
                        .ok()?;
                }
            }
            _ => {
                let p = UniPoly::from_expr(f, &parts.var).ok()??;
                let ok_start = p
                    .eval_rat(&Rat::from_i64(start))
                    .is_ok_and(|val| val.is_positive());
                if !ok_start || p.coeffs().iter().any(Rat::is_negative) {
                    return None;
                }
            }
        }
    }
    classify(d, exp, c, log_base)
}
fn classify(d: i64, exp: i64, c: Rat, log_base: Option<(Rat, i64)>) -> Option<(Expr, bool)> {
    match d.cmp(&0) {
        core::cmp::Ordering::Less => Some((Expr::int(0), true)),
        core::cmp::Ordering::Greater => Some((Expr::infinity(), false)),
        _ if log_base.is_some() => {
            let (k, p) = log_base?;
            if exp != 0 || !c.is_one() || p == 0 {
                return None;
            }
            let (e_lo, e_hi) = super::rat_interval::rat_interval(&Expr::Const(MathConst::E), 0)?;
            let gt_e = k > e_hi;
            let lt_e = k > Rat::one() && k < e_lo;
            if !gt_e && !lt_e {
                return None;
            }
            let ln_k = Expr::ln(rat_expr(&k));
            let expr = if p == 1 {
                ln_k
            } else {
                Expr::pow(ln_k, Expr::int(p))
            };
            Some((expr, if p > 0 { lt_e } else { gt_e }))
        }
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
