//! Extended quadratic-radical antiderivatives:
//! - `c / (x * sqrt(a*x^2 + b*x + d))` (`d > 0`, or `d < 0, b = 0, a > 0`)
//! - `c * sqrt(x^2 - k) / x` (`k > 0`) and `c * sqrt(x^2 + k) / x^2` (`k != 0`)
//! - `c / sqrt((a*x^2 + d)^3)` (`d != 0`)
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::{as_rat, rat_to_expr};
use crate::num::{Int, NumError, Rat};
use crate::poly::unipoly::UniPoly;

fn num(e: NumError) -> Unsupported {
    crate::canon::eval::to_unsupported(e)
}

fn scaled(expr: Expr, factor: &Rat) -> Expr {
    if factor.is_one() {
        expr
    } else {
        Expr::mul(vec![rat_to_expr(factor), expr])
    }
}

fn sqrt_rat(r: &Rat) -> Expr {
    if let Ok(Some(exact)) = r.checked_exact_sqrt() {
        rat_to_expr(&exact)
    } else {
        Expr::func(FuncKind::Sqrt, vec![rat_to_expr(r)])
    }
}

fn flat_mul(expr: &Expr) -> Vec<Expr> {
    let mut out = Vec::new();
    push_mul(expr, &mut out);
    out
}

fn push_mul(expr: &Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::Mul(items) => items.iter().for_each(|i| push_mul(i, out)),
        Expr::Pow(base, exp)
            if let Some(p) = const_rat(exp)
                .filter(Rat::is_integer)
                .and_then(|r| r.numer().to_i64()) =>
        {
            match base.as_ref() {
                Expr::Mul(items) => {
                    for item in items {
                        push_mul(&Expr::pow(item.clone(), Expr::int(p)), out);
                    }
                }
                Expr::Pow(inner, inner_exp)
                    if let Some(q) = const_rat(inner_exp)
                        .filter(Rat::is_integer)
                        .and_then(|r| r.numer().to_i64())
                        && let Some(prod) = p.checked_mul(q) =>
                {
                    push_mul(&Expr::pow(inner.as_ref().clone(), Expr::int(prod)), out);
                }
                _ => out.push(expr.clone()),
            }
        }
        other => out.push(other.clone()),
    }
}

fn const_rat(expr: &Expr) -> Option<Rat> {
    as_rat(expr).or_else(|| canon(expr).ok().and_then(|e| as_rat(&e)))
}

fn inv_sqrt_arg(expr: &Expr) -> Option<Expr> {
    let Expr::Pow(base, exp) = expr else {
        return None;
    };
    let r = const_rat(exp)?;
    if r == Rat::from_i64(-1)
        && let Expr::Func(FuncKind::Sqrt, args) = base.as_ref()
        && args.len() == 1
    {
        return Some(args[0].clone());
    }
    if r == Rat::new(Int::from_i64(-1), Int::from_i64(2)).ok()? {
        return Some(base.as_ref().clone());
    }
    None
}

fn inv_sqrt_cube_arg(expr: &Expr) -> Option<Expr> {
    let Expr::Pow(base, exp) = expr else {
        return None;
    };
    let r = const_rat(exp)?;
    if r == Rat::new(Int::from_i64(-3), Int::from_i64(2)).ok()? {
        return Some(base.as_ref().clone());
    }
    if r == Rat::from_i64(-1)
        && let Expr::Func(FuncKind::Sqrt, args) = base.as_ref()
        && let [Expr::Pow(inner, p)] = args.as_slice()
        && const_rat(p) == Some(Rat::from_i64(3))
    {
        return Some(inner.as_ref().clone());
    }
    None
}

fn pos_sqrt_arg(expr: &Expr) -> Option<Expr> {
    if let Expr::Func(FuncKind::Sqrt, args) = expr
        && args.len() == 1
    {
        return Some(args[0].clone());
    }
    if let Expr::Pow(base, exp) = expr
        && const_rat(exp) == Rat::new(Int::from_i64(1), Int::from_i64(2)).ok()
    {
        return Some(base.as_ref().clone());
    }
    None
}

fn parse_inv_x_sqrt_quad(
    body: &Expr,
    var: &SymbolId,
) -> Result<Option<(Rat, Expr, UniPoly)>, Unsupported> {
    let (mut scale, mut has_inv_x, mut quad) = (Rat::one(), false, None);
    for f in flat_mul(body) {
        if !f.free_symbols().contains(var) {
            let Some(r) = const_rat(&f) else {
                return Ok(None);
            };
            scale = scale.checked_mul(&r).map_err(num)?;
            continue;
        }
        if let Expr::Pow(b, e) = &f
            && matches!(b.as_ref(), Expr::Symbol(s) if s == var)
            && const_rat(e) == Some(Rat::from_i64(-1))
            && !has_inv_x
        {
            has_inv_x = true;
            continue;
        }
        if let Some(rad) = inv_sqrt_arg(&f)
            && quad.is_none()
            && let Some(poly) = UniPoly::from_expr(&rad, var)?
            && poly.degree() == Some(2)
        {
            quad = Some((rad, poly));
            continue;
        }
        return Ok(None);
    }
    Ok(match (has_inv_x, quad) {
        (true, Some((rad, poly))) => Some((scale, rad, poly)),
        _ => None,
    })
}

/// Integrates `c / (x * sqrt(a*x^2 + b*x + d))`.
fn inv_x_sqrt_quad(body: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Some((scale, rad, poly)) = parse_inv_x_sqrt_quad(body, var)? else {
        return Ok(None);
    };
    let (a, b, d) = (poly.coeff(2), poly.coeff(1), poly.coeff(0));
    if d.is_zero() {
        return Ok(None);
    }
    let x = Expr::Symbol(var.clone());
    let sqrt_q = Expr::func(FuncKind::Sqrt, vec![rad]);
    if d.is_positive() {
        let sd = sqrt_rat(&d);
        let num_expr = if b.is_zero() {
            Expr::add(vec![sd.clone(), sqrt_q])
        } else {
            let two_d = d.checked_mul(&Rat::from_i64(2)).map_err(num)?;
            Expr::add(vec![
                rat_to_expr(&two_d),
                Expr::mul(vec![rat_to_expr(&b), x.clone()]),
                Expr::mul(vec![Expr::int(2), sd.clone(), sqrt_q]),
            ])
        };
        let frac = Expr::mul(vec![num_expr, Expr::pow(x, Expr::int(-1))]);
        let core = Expr::mul(vec![
            Expr::int(-1),
            Expr::pow(sd, Expr::int(-1)),
            Expr::ln(Expr::func(FuncKind::Abs, vec![frac])),
        ]);
        return Ok(Some(canon(&scaled(core, &scale))?));
    }
    if b.is_zero() && a.is_positive() {
        let k = d.neg_val();
        let sk = sqrt_rat(&k);
        let arg = Expr::mul(vec![sqrt_q, Expr::pow(sk.clone(), Expr::int(-1))]);
        let core = Expr::mul(vec![
            Expr::pow(sk, Expr::int(-1)),
            Expr::func(FuncKind::Atan, vec![arg]),
        ]);
        return Ok(Some(canon(&scaled(core, &scale))?));
    }
    Ok(None)
}

fn parse_sqrt_quad_over_x(
    body: &Expr,
    var: &SymbolId,
) -> Result<Option<(Rat, i64, Expr, Rat)>, Unsupported> {
    let (mut scale, mut x_neg_pow, mut rad_info) = (Rat::one(), 0i64, None);
    for f in flat_mul(body) {
        if !f.free_symbols().contains(var) {
            let Some(r) = const_rat(&f) else {
                return Ok(None);
            };
            scale = scale.checked_mul(&r).map_err(num)?;
            continue;
        }
        if let Some(rad) = pos_sqrt_arg(&f)
            && rad_info.is_none()
            && let Some(poly) = UniPoly::from_expr(&rad, var)?
            && poly.degree() == Some(2)
            && poly.coeff(2).is_one()
            && poly.coeff(1).is_zero()
            && !poly.coeff(0).is_zero()
        {
            rad_info = Some((rad, poly.coeff(0)));
            continue;
        }
        if let Expr::Pow(b, e) = &f
            && matches!(b.as_ref(), Expr::Symbol(s) if s == var)
            && let Some(r) = const_rat(e)
            && r.is_integer()
            && r.is_negative()
        {
            x_neg_pow += -r.numer().to_i64().unwrap_or(0);
            continue;
        }
        return Ok(None);
    }
    Ok(rad_info.map(|(rad, c)| (scale, x_neg_pow, rad, c)))
}

/// Integrates `c * sqrt(x^2 - k) / x` (`k > 0`) and `c * sqrt(x^2 + k) / x^2` (`k != 0`).
fn sqrt_quad_over_x_1_or_2(body: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Some((scale, x_neg_pow, rad, c)) = parse_sqrt_quad_over_x(body, var)? else {
        return Ok(None);
    };
    let x = Expr::Symbol(var.clone());
    let sqrt_q = Expr::func(FuncKind::Sqrt, vec![rad]);
    if x_neg_pow == 1 && c.is_negative() {
        let k = c.neg_val();
        let sk = sqrt_rat(&k);
        let arg = Expr::mul(vec![sqrt_q.clone(), Expr::pow(sk.clone(), Expr::int(-1))]);
        let core = Expr::add(vec![
            sqrt_q,
            Expr::mul(vec![
                Expr::int(-1),
                sk,
                Expr::func(FuncKind::Atan, vec![arg]),
            ]),
        ]);
        return Ok(Some(canon(&scaled(core, &scale))?));
    }
    if x_neg_pow == 2 {
        let core = Expr::add(vec![
            Expr::mul(vec![
                Expr::int(-1),
                sqrt_q.clone(),
                Expr::pow(x.clone(), Expr::int(-1)),
            ]),
            Expr::ln(Expr::func(FuncKind::Abs, vec![Expr::add(vec![x, sqrt_q])])),
        ]);
        return Ok(Some(canon(&scaled(core, &scale))?));
    }
    Ok(None)
}

/// Integrates `c / sqrt((a*x^2 + d)^3)` -> `(c / d) * x / sqrt(a*x^2 + d)`.
fn inv_sqrt_quad_cube(body: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let (mut scale, mut quad) = (Rat::one(), None);
    for f in flat_mul(body) {
        if !f.free_symbols().contains(var) {
            let Some(r) = const_rat(&f) else {
                return Ok(None);
            };
            scale = scale.checked_mul(&r).map_err(num)?;
            continue;
        }
        if let Some(rad) = inv_sqrt_cube_arg(&f)
            && quad.is_none()
            && let Some(poly) = UniPoly::from_expr(&rad, var)?
            && poly.degree() == Some(2)
            && poly.coeff(1).is_zero()
            && !poly.coeff(0).is_zero()
        {
            quad = Some((rad, poly.coeff(0)));
            continue;
        }
        return Ok(None);
    }
    let Some((rad, d)) = quad else {
        return Ok(None);
    };
    let coeff = scale.checked_div(&d).map_err(num)?;
    let core = Expr::mul(vec![
        Expr::Symbol(var.clone()),
        Expr::pow(Expr::func(FuncKind::Sqrt, vec![rad]), Expr::int(-1)),
    ]);
    Ok(Some(canon(&scaled(core, &coeff))?))
}

/// Integrates extended quadratic-radical shapes.
pub(super) fn integrate(body: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    if let Some(v) = inv_x_sqrt_quad(body, var)? {
        return Ok(Some(v));
    }
    if let Some(v) = sqrt_quad_over_x_1_or_2(body, var)? {
        return Ok(Some(v));
    }
    inv_sqrt_quad_cube(body, var)
}
