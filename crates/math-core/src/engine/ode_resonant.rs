//! Polynomial amplitudes at a non-real characteristic root.
use super::super::ode_ivp::{add, div, mul, sub};
use super::super::ode_second::{Coeffs, linear_slope};
use crate::ast::{Expr, FuncKind, MathConst, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

pub(super) fn frequencies(c: &Coeffs, var: &SymbolId) -> Option<(Rat, Rat)> {
    let (a, w, ..) = components(c, var).ok()??;
    Some((a, w))
}
type Components = (Rat, Rat, UniPoly, UniPoly, Expr, Expr);
fn components(c: &Coeffs, var: &SymbolId) -> Result<Option<Components>, Unsupported> {
    let Expr::Mul(items) = &c.forcing else {
        return Ok(None);
    };
    let [a, b] = items.as_slice() else {
        return Ok(None);
    };
    let (env, sum) = if matches!(a, Expr::Pow(..)) {
        (a, b)
    } else {
        (b, a)
    };
    let (Expr::Pow(base, power), Expr::Add(terms)) = (env, sum) else {
        return Ok(None);
    };
    if **base != Expr::Const(MathConst::E) {
        return Ok(None);
    }
    let Some(alpha) = linear_slope(power, var)? else {
        return Ok(None);
    };
    let [u, v] = terms.as_slice() else {
        return Ok(None);
    };
    let (Some((k, t, p)), Some((l, s, q))) = (amplitude(u, var)?, amplitude(v, var)?) else {
        return Ok(None);
    };
    if k == l || t != s {
        return Ok(None);
    }
    let Some(w) = linear_slope(&t, var)? else {
        return Ok(None);
    };
    let two_a = add(&c.a, &c.a)?;
    if mul(&two_a, &alpha)? != c.b.neg_val()
        || mul(&c.a, &add(&mul(&alpha, &alpha)?, &mul(&w, &w)?)?)? != c.c
    {
        return Ok(None);
    }
    let (cos, sin) = if k == FuncKind::Cos { (p, q) } else { (q, p) };
    Ok(Some((alpha, w, cos, sin, env.clone(), t)))
}
pub(super) fn particular(c: &Coeffs, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Some((_, w, cos, sin, env, t)) = components(c, var)? else {
        return Ok(None);
    };
    let two_a = add(&c.a, &c.a)?;
    let degree = cos.degree().max(sin.degree()).unwrap_or(0);
    if degree > 8 {
        return Ok(None);
    }
    let mut p = vec![Rat::zero(); degree + 3];
    let mut q = p.clone();
    // a(P''+2wQ') = cos amplitude; a(Q''-2wP') = sin amplitude.
    for i in (0..=degree).rev() {
        let n = Rat::from_i64((i + 1) as i64);
        let d = mul(&mul(&c.a, &n)?, &Rat::from_i64((i + 2) as i64))?;
        let scale = mul(&mul(&two_a, &w)?, &n)?;
        q[i + 1] = div(&sub(&cos.coeff(i), &mul(&d, &p[i + 2])?)?, &scale)?;
        p[i + 1] = div(&sub(&mul(&d, &q[i + 2])?, &sin.coeff(i))?, &scale)?;
    }
    let term = |coeff, kind| -> Result<Expr, Unsupported> {
        Ok(Expr::mul(vec![
            UniPoly::from_coeffs(coeff)?.to_expr(var),
            Expr::func(kind, vec![t.clone()]),
        ]))
    };
    let sum = Expr::add(vec![term(p, FuncKind::Cos)?, term(q, FuncKind::Sin)?]);
    canon(&Expr::mul(vec![env, sum])).map(Some)
}

fn amplitude(
    term: &Expr,
    var: &SymbolId,
) -> Result<Option<(FuncKind, Expr, UniPoly)>, Unsupported> {
    let Expr::Mul(factors) = term else {
        return Ok(None);
    };
    let mut polynomial = UniPoly::constant(Rat::one());
    let mut trig = None;
    for f in factors {
        if let Expr::Func(kind @ (FuncKind::Sin | FuncKind::Cos), args) = f
            && let [angle] = args.as_slice()
        {
            if trig.replace((*kind, angle.clone())).is_some() {
                return Ok(None);
            }
        } else if let Some(poly) = UniPoly::from_expr(f, var)? {
            polynomial = polynomial.checked_mul(&poly)?;
        } else {
            return Ok(None);
        }
    }
    Ok(trig.map(|(kind, angle)| (kind, angle, polynomial)))
}
