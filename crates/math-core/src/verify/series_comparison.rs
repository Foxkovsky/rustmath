//! Structural limit comparison and the logarithmic integral criterion.
use super::m4_support::int_value;
use super::numeric_eval::rat_expr;
use super::series_analytic::rows;
use super::series_verify::SumParts;
use crate::ast::{
    ConvergenceVerdict, Expr, FuncKind, MathConst, SeriesConvergence, SeriesTestKind, Step,
    SymbolId,
};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

pub(super) fn check(parts: &SumParts, step: &Step, series: &SeriesConvergence) -> Option<bool> {
    let lower = int_value(&parts.lower)?;
    if lower < 1 || series.sum.is_some() || !step.args.is_empty() {
        return None;
    }
    let mut factors = Vec::new();
    flatten(&parts.body, 1, &mut factors)?;
    let (mut p, mut pi, mut q) = (Rat::zero(), 0i64, 0i64);
    let mut special = false;
    let mut exact = true;
    for (atom, k) in factors {
        let degree = match atom {
            Expr::Func(kind, args) => {
                special = true;
                match (*kind, args.as_slice()) {
                    (FuncKind::Ln, [Expr::Symbol(x)]) if *x == parts.var && lower >= 2 => {
                        q = q.checked_sub(k)?;
                        continue;
                    }
                    (FuncKind::Sqrt, [rad]) => radical(rad, &parts.var, 2, &mut exact)?,
                    (FuncKind::Root, [m, rad]) => {
                        radical(rad, &parts.var, int_value(m)?, &mut exact)?
                    }
                    (FuncKind::Sin | FuncKind::Tan | FuncKind::Atan, [x]) if k > 0 => {
                        exact = false;
                        let (d, has_pi) = angle(x, &parts.var)?;
                        // Each small-angle quotient tends to +1. For tangent also exclude every pole.
                        if has_pi {
                            if *kind == FuncKind::Tan && lower < 3 {
                                return None;
                            }
                            pi = pi.checked_add(k)?;
                        }
                        Rat::from_i64(d)
                    }
                    _ => return None,
                }
            }
            Expr::Symbol(x) if *x == parts.var => Rat::one(),
            _ if int_value(atom) == Some(1) => continue,
            _ => return None,
        };
        p = p
            .checked_sub(&degree.checked_mul(&Rat::from_i64(k)).ok()?)
            .ok()?;
    }
    if !special {
        return None;
    }
    let n = Expr::Symbol(parts.var.clone());
    if q != 0 {
        return exact.then(|| integral(step, series, n, p, q)).flatten();
    }
    comparison(step, series, n, p, pi)
}

fn comparison(step: &Step, series: &SeriesConvergence, n: Expr, p: Rat, pi: i64) -> Option<bool> {
    let limit = match pi {
        0 => Expr::int(1),
        1 => Expr::constant(MathConst::Pi),
        m => Expr::pow(Expr::constant(MathConst::Pi), Expr::int(m)),
    };
    let reference = Expr::pow(n, rat_expr(&p.neg_val()));
    Some(
        series.test == SeriesTestKind::LimitComparison
            && series.verdict == verdict(p > Rat::one())
            && rows(
                step,
                &[("b_n", reference), ("L", limit)],
                &[("p", rat_expr(&p))],
            ),
    )
}

fn verdict(converges: bool) -> ConvergenceVerdict {
    if converges {
        ConvergenceVerdict::ConvergesAbsolutely
    } else {
        ConvergenceVerdict::Diverges
    }
}

fn integral(step: &Step, series: &SeriesConvergence, n: Expr, p: Rat, q: i64) -> Option<bool> {
    if !p.is_positive() || series.test != SeriesTestKind::IntegralTest {
        return None;
    }
    // For p>0, n^-p ln(n)^-q is eventually positive and decreasing.
    let rate = Rat::one().checked_sub(&p).ok()?;
    let converges = rate.is_negative() || (rate.is_zero() && q > 1);
    let t = Expr::sym("t");
    let transformed = Expr::mul(vec![
        Expr::pow(
            Expr::constant(MathConst::E),
            Expr::mul(vec![rat_expr(&rate), t.clone()]),
        ),
        Expr::pow(t, Expr::int(q.checked_neg()?)),
    ]);
    Some(
        series.verdict == verdict(converges)
            && rows(
                step,
                &[("t", Expr::ln(n)), ("g", transformed)],
                &[("p", rat_expr(&p)), ("q", Expr::int(q))],
            ),
    )
}

fn radical(rad: &Expr, var: &SymbolId, index: i64, exact: &mut bool) -> Option<Rat> {
    if !(2..=16).contains(&index) {
        return None;
    }
    let poly = UniPoly::from_expr(rad, var).ok()??;
    // Dividing a monic polynomial by n^degree leaves constant term one in 1/n.
    let d = poly.degree()?;
    if !poly.coeff(d).is_one() || (0..d).any(|k| poly.coeff(k).is_negative()) {
        return None;
    }
    *exact &= (0..d).all(|k| poly.coeff(k).is_zero());
    Rat::from_i64(i64::try_from(d).ok()?)
        .checked_div(&Rat::from_i64(index))
        .ok()
}

fn angle(arg: &Expr, var: &SymbolId) -> Option<(i64, bool)> {
    let mut factors = Vec::new();
    flatten(arg, 1, &mut factors)?;
    let mut degree = 0i64;
    let mut pi = false;
    for (atom, k) in factors {
        match atom {
            Expr::Symbol(x) if x == var => degree = degree.checked_add(k)?,
            Expr::Const(MathConst::Pi) if k == 1 && !pi => pi = true,
            _ if int_value(atom) == Some(1) => {}
            _ => return None,
        }
    }
    (degree < 0).then_some((degree, pi))
}

pub(super) fn flatten<'a>(expr: &'a Expr, k: i64, out: &mut Vec<(&'a Expr, i64)>) -> Option<()> {
    if !(1..=64).contains(&k.unsigned_abs()) {
        return None;
    }
    match expr {
        Expr::Mul(xs) if !xs.is_empty() => xs.iter().try_for_each(|x| flatten(x, k, out)),
        Expr::Pow(base, exp) if int_value(exp).is_some() => {
            let exponent = int_value(exp)?;
            // Retain original poles even if a second reciprocal would cancel them.
            if exponent < 0 && contains_sine(base) {
                return None;
            }
            flatten(base, k.checked_mul(exponent)?, out)
        }
        _ => {
            out.push((expr, k));
            Some(())
        }
    }
}

fn contains_sine(expr: &Expr) -> bool {
    match expr {
        Expr::Func(FuncKind::Sin, _) => true,
        Expr::Mul(xs) => xs.iter().any(contains_sine),
        Expr::Pow(base, _) => contains_sine(base),
        _ => false,
    }
}
