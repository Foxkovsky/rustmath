//! Elementary primitives for the reduced one-variable differential.
use super::super::{deriv_rules, integrate, ode};
use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::canon::{canon, canon_expand};
use crate::num::Rat;
use crate::poly::rational::extract_rational;

pub(super) fn div(a: Expr, b: Expr) -> Expr {
    Expr::mul(vec![a, Expr::pow(b, Expr::int(-1))])
}
pub(super) fn neg(a: Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), a])
}
pub(super) fn log(a: Expr) -> Expr {
    Expr::ln(Expr::func(FuncKind::Abs, vec![a]))
}

fn scaled(expr: &Expr) -> Option<(Rat, Expr)> {
    if let Some(value) = ode::rat(expr) {
        return Some((value, Expr::int(1)));
    }
    let Expr::Mul(items) = expr else {
        return Some((Rat::one(), expr.clone()));
    };
    let mut scale = Rat::one();
    let mut rest = Vec::new();
    for item in items {
        if let Some(value) = ode::rat(item) {
            scale = scale.checked_mul(&value).ok()?;
        } else {
            rest.push(item.clone());
        }
    }
    Some((scale, canon(&Expr::mul(rest)).ok()?))
}

fn proportional(p: &Expr, d: &Expr) -> Option<Expr> {
    let (a, t) = scaled(p)?;
    let (b, s) = scaled(d)?;
    (t == s).then_some(ode::number(&a.checked_div(&b).ok()?))
}

pub(super) fn primitive(p: &Expr, q: &Expr, var: &SymbolId) -> Option<Expr> {
    let p = canon(p).ok()?;
    let q = canon(q).ok()?;
    if ode::is_zero(&q) {
        return None;
    }
    if let Expr::Pow(base, k) = &q
        && **k == Expr::int(-1)
    {
        let integrand = canon(&Expr::mul(vec![p, *base.clone()])).ok()?;
        return integrate::basic(&integrand, var, 0).ok()?;
    }
    if let Some(result) = rational(&p, &q, var) {
        return canon(&result).ok();
    }
    let (scale, den) = scaled(&q)?;
    let top = canon(&div(p.clone(), ode::number(&scale))).ok()?;
    let (a, num) = scaled(&top)?;
    let result = match &den {
        Expr::Pow(base, t)
            if **base == Expr::constant(MathConst::E) && ode::rat(&num).is_some() =>
        {
            let exponent = canon(&neg(*t.clone())).ok()?;
            let k = ode::rat(&deriv_rules::differentiate(&exponent, var).ok()?.0)?;
            Expr::mul(vec![
                ode::number(&a.checked_div(&k).ok()?),
                Expr::pow(*base.clone(), exponent),
            ])
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let d = canon(&deriv_rules::differentiate(&args[0], var).ok()?.0).ok()?;
            Expr::mul(vec![Expr::int(2), proportional(&top, &d)?, den])
        }
        Expr::Func(FuncKind::Tan, args)
            if args.as_slice() == [Expr::Symbol(var.clone())]
                && num == Expr::pow(Expr::func(FuncKind::Sec, args.clone()), Expr::int(2)) =>
        {
            Expr::mul(vec![ode::number(&a), log(den)])
        }
        _ => {
            let d = canon(&deriv_rules::differentiate(&den, var).ok()?.0).ok()?;
            if let Some(k) = proportional(&top, &d) {
                Expr::mul(vec![k, log(den)])
            } else {
                if !den.free_symbols().is_empty() {
                    return None;
                }
                let ratio = canon(&div(p, q)).ok()?;
                integrate::basic(&ratio, var, 0).ok()??
            }
        }
    };
    canon(&result).ok()
}

// Long division followed by the logarithmic derivative of the denominator.
fn rational(p: &Expr, q: &Expr, var: &SymbolId) -> Option<Expr> {
    let form = extract_rational(&div(p.clone(), q.clone()), var).ok()??;
    let q = form.denom;
    let (poly, rest) = form.numer.checked_div_rem(&q).ok()?;
    let mut terms = vec![super::super::steps_m3_integral::integrate_poly(&poly, var).ok()?];
    if !rest.is_zero() {
        let d = q.derivative().ok()?;
        let factor = rest.leading_coeff()?.checked_div(d.leading_coeff()?).ok()?;
        if d.checked_scale(&factor).ok()? == rest {
            terms.push(Expr::mul(vec![ode::number(&factor), log(q.to_expr(var))]));
        } else if q.degree() == Some(2) && q.coeff(1).is_zero() && rest.degree() == Some(0) {
            let root = q
                .coeff(0)
                .checked_div(&q.coeff(2))
                .ok()?
                .checked_exact_sqrt()
                .ok()??;
            let coefficient = rest
                .coeff(0)
                .checked_div(&q.coeff(2))
                .ok()?
                .checked_div(&root)
                .ok()?;
            let theta = Expr::func(
                FuncKind::Atan,
                vec![div(Expr::Symbol(var.clone()), ode::number(&root))],
            );
            terms.push(Expr::mul(vec![ode::number(&coefficient), theta]));
        } else {
            return None;
        }
    }
    canon_expand(&Expr::add(terms)).ok()
}
