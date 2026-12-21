//! Parametric radical and classical special-transcendental antiderivatives (`Confidence::Proved`).
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, MathConst, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::{as_rat, rat_to_expr};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::{inv, ln_abs, neg, sq};

pub(super) fn exact_square_root(expr: &Expr) -> Option<Expr> {
    if let Some(r) = as_rat(expr) {
        if r.is_positive() {
            return Some(match r.checked_exact_sqrt().ok().flatten() {
                Some(s) => rat_to_expr(&s),
                None => Expr::func(FuncKind::Sqrt, vec![rat_to_expr(&r)]),
            });
        }
        return None;
    }
    if let Expr::Pow(b, e) = expr
        && as_rat(e) == Some(Rat::from_i64(2))
    {
        return Some(b.as_ref().clone());
    }
    None
}

pub(super) fn exact_fourth_root(expr: &Expr) -> Option<Expr> {
    if let Expr::Pow(b, e) = expr
        && as_rat(e) == Some(Rat::from_i64(4))
    {
        return Some(b.as_ref().clone());
    }
    None
}

pub(super) fn radical_and_misc_forms(
    expr: &Expr,
    var: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    if let Some(p) = radical_param_forms(expr, var)? {
        return Ok(Some(p));
    }
    misc_textbook_forms(expr, var)
}

fn radical_param_forms(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let x = Expr::Symbol(var.clone());
    if let Expr::Func(FuncKind::Sqrt, args) = expr
        && let [rad] = args.as_slice()
        && let Some(a) = extract_a2_minus_x2(rad, var)
    {
        let abs_a = Expr::func(FuncKind::Abs, vec![a.clone()]);
        return Ok(Some(canon(&Expr::add(vec![
            Expr::mul(vec![Expr::rat(1, 2), x.clone(), expr.clone()]),
            Expr::mul(vec![
                Expr::rat(1, 2),
                sq(&a),
                Expr::func(FuncKind::Asin, vec![Expr::mul(vec![x, inv(abs_a)])]),
            ]),
        ]))?));
    }
    if let Expr::Pow(base, exp) = expr
        && as_rat(exp) == Some(Rat::from_i64(-1))
        && let Expr::Add(ts) = base.as_ref()
        && let [t1, t2] = ts.as_slice()
        && let Some((a_expr, b_expr)) = diff_shifted_sqrts(t1, t2, var)
    {
        let denom = canon(&Expr::add(vec![a_expr.clone(), neg(b_expr.clone())]))?;
        if denom != Expr::int(0) {
            let p1 = Expr::pow(Expr::add(vec![x.clone(), a_expr]), Expr::rat(3, 2));
            let p2 = Expr::pow(Expr::add(vec![x, b_expr]), Expr::rat(3, 2));
            return Ok(Some(canon(&Expr::mul(vec![
                Expr::rat(2, 3),
                inv(denom),
                Expr::add(vec![p1, p2]),
            ]))?));
        }
    }
    let Expr::Mul(xs) = expr else {
        return Ok(None);
    };
    let [p, q] = xs.as_slice() else {
        return Ok(None);
    };
    if let Some(ans) = inv_x_radical_forms(p, q, var, &x)? {
        return Ok(Some(ans));
    }
    pow_over_sqrt_forms(p, q, var, &x)
}

fn inv_x_radical_forms(
    p: &Expr,
    q: &Expr,
    var: &SymbolId,
    x: &Expr,
) -> Result<Option<Expr>, Unsupported> {
    let is_inv_x = |e: &Expr| matches!(e, Expr::Pow(b, ep) if b.as_ref() == x && as_rat(ep) == Some(Rat::from_i64(-1)));
    let (ix, other) = if is_inv_x(p) { (p, q) } else { (q, p) };
    if !is_inv_x(ix) {
        return Ok(None);
    }
    if let Some(rad) = sqrt_radicand_pos(other)
        && let Some(a) = extract_a2_minus_x2(rad, var)
    {
        let sqr = Expr::func(FuncKind::Sqrt, vec![rad.clone()]);
        return Ok(Some(canon(&Expr::add(vec![
            sqr.clone(),
            Expr::mul(vec![
                Expr::int(-1),
                a.clone(),
                ln_abs(Expr::mul(vec![Expr::add(vec![a, sqr]), inv(x.clone())])),
            ]),
        ]))?));
    }
    if let Some(rad) = inv_sqrt_radicand(other)
        && let Ok(Some(u)) = UniPoly::from_expr(rad, var)
        && let Some(n) = u.degree().filter(|&d| (2..=6).contains(&d))
        && u.coeff(n) == Rat::from_i64(-1)
        && u.coeff(0).is_one()
        && (1..n).all(|k| u.coeff(k).is_zero())
    {
        let sqr = Expr::func(FuncKind::Sqrt, vec![rad.clone()]);
        let ratio = Expr::mul(vec![
            Expr::add(vec![Expr::int(1), neg(sqr.clone())]),
            inv(Expr::add(vec![Expr::int(1), sqr])),
        ]);
        return Ok(Some(canon(&Expr::mul(vec![
            Expr::rat(1, n as i64),
            ln_abs(ratio),
        ]))?));
    }
    Ok(None)
}

fn sqrt_radicand_pos(e: &Expr) -> Option<&Expr> {
    match e {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => Some(&args[0]),
        Expr::Pow(b, ep)
            if as_rat(ep)
                == Rat::new(crate::num::Int::one(), crate::num::Int::from_i64(2)).ok() =>
        {
            Some(b.as_ref())
        }
        _ => None,
    }
}

fn inv_sqrt_radicand(e: &Expr) -> Option<&Expr> {
    match e {
        Expr::Pow(b, ep) if as_rat(ep) == Some(Rat::from_i64(-1)) => match b.as_ref() {
            Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => Some(&a[0]),
            _ => None,
        },
        Expr::Pow(b, ep)
            if as_rat(ep)
                == Rat::new(crate::num::Int::from_i64(-1), crate::num::Int::from_i64(2)).ok() =>
        {
            Some(b.as_ref())
        }
        _ => None,
    }
}

fn pow_over_sqrt_forms(
    p: &Expr,
    q: &Expr,
    var: &SymbolId,
    x: &Expr,
) -> Result<Option<Expr>, Unsupported> {
    let (num_e, rad_e) = if let Some(r) = inv_sqrt_radicand(q) {
        (p, r)
    } else if let Some(r) = inv_sqrt_radicand(p) {
        (q, r)
    } else {
        return Ok(None);
    };
    if matches!(num_e, Expr::Pow(b, ep) if b.as_ref() == x && as_rat(ep) == Some(Rat::from_i64(3)))
        && let Some(a) = extract_a2_minus_x2(rad_e, var)
    {
        let sqr = Expr::func(FuncKind::Sqrt, vec![rad_e.clone()]);
        let factor = Expr::add(vec![sq(x), Expr::mul(vec![Expr::int(2), sq(&a)])]);
        return Ok(Some(canon(&Expr::mul(vec![
            Expr::rat(-1, 3),
            factor,
            sqr,
        ]))?));
    }
    if matches!(num_e, Expr::Pow(b, ep) if b.as_ref() == x && as_rat(ep) == Some(Rat::from_i64(2)))
        && let Some(a) = extract_x2_minus_a2(rad_e, var)
    {
        let sqr = Expr::func(FuncKind::Sqrt, vec![rad_e.clone()]);
        return Ok(Some(canon(&Expr::add(vec![
            Expr::mul(vec![Expr::rat(1, 2), x.clone(), sqr.clone()]),
            Expr::mul(vec![
                Expr::rat(1, 2),
                sq(&a),
                ln_abs(Expr::add(vec![x.clone(), sqr])),
            ]),
        ]))?));
    }
    Ok(None)
}

fn misc_textbook_forms(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let x = Expr::Symbol(var.clone());
    if let Expr::Func(FuncKind::Ln, args) = expr
        && let [Expr::Add(ts)] = args.as_slice()
        && let [t1, t2] = ts.as_slice()
    {
        let rad = match (t1, t2) {
            (a, Expr::Func(FuncKind::Sqrt, s)) | (Expr::Func(FuncKind::Sqrt, s), a)
                if a == &x && s.len() == 1 =>
            {
                Some(&s[0])
            }
            _ => None,
        };
        if let Some(r) = rad
            && let Ok(Some(u)) = UniPoly::from_expr(r, var)
            && u.degree() == Some(2)
            && u.coeff(2).is_one()
            && u.coeff(1).is_zero()
            && u.coeff(0).is_one()
        {
            return Ok(Some(canon(&Expr::add(vec![
                Expr::mul(vec![x, expr.clone()]),
                neg(Expr::func(FuncKind::Sqrt, vec![r.clone()])),
            ]))?));
        }
    }
    if let Expr::Pow(b, e) = expr
        && *b.as_ref() == Expr::Const(MathConst::E)
        && let Expr::Func(k @ (FuncKind::Asin | FuncKind::Acos), args) = e.as_ref()
        && args.as_slice() == [x.clone()]
    {
        let root = Expr::func(
            FuncKind::Sqrt,
            vec![Expr::add(vec![Expr::int(1), neg(sq(&x))])],
        );
        let signed = if *k == FuncKind::Asin {
            root
        } else {
            neg(root)
        };
        return Ok(Some(canon(&Expr::mul(vec![
            Expr::rat(1, 2),
            expr.clone(),
            Expr::add(vec![x, signed]),
        ]))?));
    }
    misc_product_forms(expr, var, &x)
}

fn misc_product_forms(expr: &Expr, var: &SymbolId, x: &Expr) -> Result<Option<Expr>, Unsupported> {
    let Expr::Mul(xs) = expr else {
        return Ok(None);
    };
    let [p, q] = xs.as_slice() else {
        return Ok(None);
    };
    let is_ln_x =
        |e: &Expr| matches!(e, Expr::Func(FuncKind::Ln, a) if a.as_slice() == [x.clone()]);
    let (ln_e, pow_e) = if is_ln_x(p) { (p, q) } else { (q, p) };
    if is_ln_x(ln_e)
        && let Expr::Pow(b, n) = pow_e
        && b.as_ref() == x
        && !n.free_symbols().contains(var)
        && as_rat(n).is_none()
    {
        let n1 = canon(&Expr::add(vec![n.as_ref().clone(), Expr::int(1)]))?;
        return Ok(Some(canon(&Expr::mul(vec![
            Expr::pow(x.clone(), n1.clone()),
            inv(n1.clone()),
            Expr::add(vec![ln_e.clone(), neg(inv(n1))]),
        ]))?));
    }
    let is_cos2 = |e: &Expr| {
        matches!(e, Expr::Pow(b, ep) if as_rat(ep) == Some(Rat::from_i64(2))
            && matches!(b.as_ref(), Expr::Func(FuncKind::Cos, a) if a.as_slice() == [x.clone()]))
    };
    let is_exp_neg_x = |e: &Expr| {
        matches!(e, Expr::Pow(b, ep) if *b.as_ref() == Expr::Const(MathConst::E)
            && canon(ep).ok() == canon(&neg(x.clone())).ok())
            || matches!(e, Expr::Pow(b, ep) if as_rat(ep) == Some(Rat::from_i64(-1))
                && matches!(b.as_ref(), Expr::Pow(eb, ee) if *eb.as_ref() == Expr::Const(MathConst::E) && ee.as_ref() == x))
    };
    if (is_cos2(p) && is_exp_neg_x(q)) || (is_cos2(q) && is_exp_neg_x(p)) {
        let e_neg = Expr::pow(Expr::Const(MathConst::E), neg(x.clone()));
        let two_x = Expr::mul(vec![Expr::int(2), x.clone()]);
        return Ok(Some(canon(&Expr::mul(vec![
            e_neg,
            Expr::add(vec![
                Expr::rat(-1, 2),
                Expr::mul(vec![
                    Expr::rat(-1, 10),
                    Expr::func(FuncKind::Cos, vec![two_x.clone()]),
                ]),
                Expr::mul(vec![
                    Expr::rat(1, 5),
                    Expr::func(FuncKind::Sin, vec![two_x]),
                ]),
            ]),
        ]))?));
    }
    Ok(None)
}

fn extract_a2_minus_x2(rad: &Expr, var: &SymbolId) -> Option<Expr> {
    let mp = MultiPoly::from_expr(rad).ok()??;
    let cs = mp.coeffs_in(var);
    if cs.keys().next_back().copied() != Some(2)
        || cs.contains_key(&1)
        || cs.get(&2)?.as_constant() != Some(&Rat::from_i64(-1))
    {
        return None;
    }
    let c0 = cs.get(&0)?.to_expr();
    (!c0.free_symbols().is_empty())
        .then(|| exact_square_root(&c0))
        .flatten()
}

fn extract_x2_minus_a2(rad: &Expr, var: &SymbolId) -> Option<Expr> {
    let mp = MultiPoly::from_expr(rad).ok()??;
    let cs = mp.coeffs_in(var);
    if cs.keys().next_back().copied() != Some(2)
        || cs.contains_key(&1)
        || cs.get(&2)?.as_constant() != Some(&Rat::one())
    {
        return None;
    }
    let neg_c0 = canon(&neg(cs.get(&0)?.to_expr())).ok()?;
    (!neg_c0.free_symbols().is_empty())
        .then(|| exact_square_root(&neg_c0))
        .flatten()
}

fn diff_shifted_sqrts(t1: &Expr, t2: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    let shift_of = |e: &Expr| -> Option<Expr> {
        let Expr::Func(FuncKind::Sqrt, a) = e else {
            return None;
        };
        let [arg] = a.as_slice() else { return None };
        let mp = MultiPoly::from_expr(arg).ok()??;
        let cs = mp.coeffs_in(var);
        if cs.keys().next_back().copied() != Some(1)
            || cs.get(&1)?.as_constant() != Some(&Rat::one())
        {
            return None;
        }
        Some(
            cs.get(&0)
                .map(MultiPoly::to_expr)
                .unwrap_or_else(|| Expr::int(0)),
        )
    };
    let neg_shift_of = |e: &Expr| -> Option<Expr> {
        let Expr::Mul(xs) = e else { return None };
        let [a, b] = xs.as_slice() else { return None };
        if as_rat(a) == Some(Rat::from_i64(-1)) {
            shift_of(b)
        } else if as_rat(b) == Some(Rat::from_i64(-1)) {
            shift_of(a)
        } else {
            None
        }
    };
    if let (Some(a), Some(b)) = (shift_of(t1), neg_shift_of(t2)) {
        Some((a, b))
    } else if let (Some(a), Some(b)) = (shift_of(t2), neg_shift_of(t1)) {
        Some((a, b))
    } else {
        None
    }
}

pub(super) fn quadratic_pow_term(
    b: &Rat,
    c: &Rat,
    quadratic: &UniPoly,
    power: u32,
    var: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    if b.is_zero() && c.is_zero() {
        return Ok(None);
    }
    let p = quadratic.coeff(1);
    let q = quadratic.coeff(0);
    let base = quadratic.to_expr(var);
    let mut terms = Vec::new();
    let k = i64::from(power);
    if !b.is_zero() {
        let coeff = b
            .checked_div(&Rat::from_i64(2 * (1 - k)))
            .map_err(crate::canon::eval::to_unsupported)?;
        terms.push(Expr::mul(vec![
            rat_to_expr(&coeff),
            Expr::pow(base.clone(), Expr::int(1 - k)),
        ]));
    }
    let rem = c
        .checked_sub(
            &b.checked_mul(&p)
                .and_then(|v| v.checked_div(&Rat::from_i64(2)))
                .map_err(crate::canon::eval::to_unsupported)?,
        )
        .map_err(crate::canon::eval::to_unsupported)?;
    if !rem.is_zero() {
        let delta = Rat::from_i64(4)
            .checked_mul(&q)
            .and_then(|v| p.checked_mul(&p).and_then(|ps| v.checked_sub(&ps)))
            .map_err(crate::canon::eval::to_unsupported)?;
        if !delta.is_positive() {
            return Err(Unsupported::OutOfScope("repeated_irreducible_quadratic"));
        }
        let ik = inv_quad_power_recurrence(&base, &p, &delta, power, var)?;
        terms.push(Expr::mul(vec![rat_to_expr(&rem), ik]));
    }
    Ok(Some(crate::canon::canon_expand(&Expr::add(terms))?))
}

fn inv_quad_power_recurrence(
    base: &Expr,
    p: &Rat,
    delta: &Rat,
    power: u32,
    var: &SymbolId,
) -> Result<Expr, Unsupported> {
    let x = Expr::Symbol(var.clone());
    let two_x_p = Expr::add(vec![Expr::mul(vec![Expr::int(2), x]), rat_to_expr(p)]);
    let sqrt_d = match delta.checked_exact_sqrt().ok().flatten() {
        Some(r) => rat_to_expr(&r),
        None => Expr::func(FuncKind::Sqrt, vec![rat_to_expr(delta)]),
    };
    let mut cur = Expr::mul(vec![
        Expr::int(2),
        inv(sqrt_d.clone()),
        Expr::func(
            FuncKind::Atan,
            vec![Expr::mul(vec![two_x_p.clone(), inv(sqrt_d)])],
        ),
    ]);
    for m in 2..=power {
        let m_i = i64::from(m);
        let den = Rat::from_i64(m_i - 1)
            .checked_mul(delta)
            .map_err(crate::canon::eval::to_unsupported)?;
        let c1 = den
            .checked_recip()
            .map_err(crate::canon::eval::to_unsupported)?;
        let c2 = Rat::from_i64(4 * m_i - 6)
            .checked_div(&den)
            .map_err(crate::canon::eval::to_unsupported)?;
        cur = Expr::add(vec![
            Expr::mul(vec![
                rat_to_expr(&c1),
                two_x_p.clone(),
                Expr::pow(base.clone(), Expr::int(1 - m_i)),
            ]),
            Expr::mul(vec![rat_to_expr(&c2), cur]),
        ]);
    }
    canon(&cur)
}

pub(super) fn int_inv_x4_plus_1(x: &Expr) -> Result<Expr, Unsupported> {
    let s2 = Expr::func(FuncKind::Sqrt, vec![Expr::int(2)]);
    let s2x = Expr::mul(vec![s2.clone(), x.clone()]);
    let q_plus = Expr::add(vec![sq(x), s2x.clone(), Expr::int(1)]);
    let q_minus = Expr::add(vec![sq(x), neg(s2x.clone()), Expr::int(1)]);
    let t_ln = Expr::mul(vec![
        Expr::rat(1, 8),
        s2.clone(),
        Expr::ln(Expr::mul(vec![q_plus, inv(q_minus)])),
    ]);
    let t_a1 = Expr::mul(vec![
        Expr::rat(1, 4),
        s2.clone(),
        Expr::func(
            FuncKind::Atan,
            vec![Expr::add(vec![s2x.clone(), Expr::int(1)])],
        ),
    ]);
    let t_a2 = Expr::mul(vec![
        Expr::rat(1, 4),
        s2,
        Expr::func(FuncKind::Atan, vec![Expr::add(vec![s2x, Expr::int(-1)])]),
    ]);
    canon(&Expr::add(vec![t_ln, t_a1, t_a2]))
}
