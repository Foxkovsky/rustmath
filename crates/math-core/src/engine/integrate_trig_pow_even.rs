//! Even-power trigonometric integration (`sin^m * cos^n`, `tan^(2k)`, `cot^(2k)`, `csc^(2k)`, `sec^(2k)`).

#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::rat_to_expr;
use crate::num::Rat;

use super::integrate::{self, SubstTrace};
use super::integrate_trig_ext;
use super::integrate_trig_pow::{binom, num, pow_expr, scaled};

fn recip_reduced_and_primitive(
    u_sym: &Expr,
    p: i64,
    k: i64,
    coeff: &Rat,
) -> Result<(Expr, Expr), Unsupported> {
    let one_plus_u2 = Expr::add(vec![Expr::int(1), Expr::pow(u_sym.clone(), Expr::int(2))]);
    let mut red_factors = Vec::new();
    if p != 0 {
        red_factors.push(pow_expr(u_sym.clone(), p));
    }
    if k != 0 {
        red_factors.push(pow_expr(one_plus_u2, k));
    }
    let core = match red_factors.len() {
        0 => Expr::int(1),
        1 => red_factors.remove(0),
        _ => Expr::mul(red_factors),
    };
    let reduced = canon(&scaled(core, coeff))?;
    let terms = (0..=k)
        .map(|j| {
            let exp = p + 2 * j + 1;
            let c = binom(k, j)?.checked_div(&Rat::from_i64(exp)).map_err(num)?;
            Ok(scaled(pow_expr(u_sym.clone(), exp), &c))
        })
        .collect::<Result<Vec<_>, Unsupported>>()?;
    let primitive = canon(&scaled(Expr::add(terms), coeff))?;
    Ok((reduced, primitive))
}

/// `u = tan(arg)` (when `n < 0`) or `u = cot(arg)` (when `m < 0 && n >= 0`) trace
/// for even `sin^m * cos^n` with `m + n <= -2`, introducing no spurious poles.
pub(super) fn even_recip_subst_trace(
    body: &Expr,
    var: &SymbolId,
    arg: &Expr,
    slope: &Rat,
    scale: &Rat,
    m: i64,
    n: i64,
) -> Result<Option<SubstTrace>, Unsupported> {
    if m.rem_euclid(2) != 0 || n.rem_euclid(2) != 0 || m + n > -2 {
        return Ok(None);
    }
    let use_cot = m < 0 && n >= 0;
    if !use_cot && n >= 0 {
        return Ok(None);
    }
    let k = -(m + n) / 2 - 1;
    if !(0..=5).contains(&k) {
        return Ok(None);
    }
    let (p, inner_fn, diff_fn, sign) = if use_cot {
        (n, FuncKind::Cot, FuncKind::Sin, Rat::from_i64(-1))
    } else {
        (m, FuncKind::Tan, FuncKind::Cos, Rat::one())
    };
    let u = integrate::fresh(var, &[body]);
    let u_sym = Expr::Symbol(u.clone());
    let inner = Expr::func(inner_fn, vec![arg.clone()]);
    let coeff = scale
        .checked_div(slope)
        .map_err(num)?
        .checked_mul(&sign)
        .map_err(num)?;
    let (reduced, primitive) = recip_reduced_and_primitive(&u_sym, p, k, &coeff)?;
    let result = canon(&integrate::replace(&primitive, &u_sym, &inner))?;
    let differential = canon(&Expr::mul(vec![
        rat_to_expr(&slope.checked_mul(&sign).map_err(num)?),
        Expr::pow(Expr::func(diff_fn, vec![arg.clone()]), Expr::int(-2)),
    ]))?;
    Ok(Some(SubstTrace {
        var: u,
        inner,
        differential,
        reduced,
        primitive,
        result,
    }))
}

/// Integrates `sin(arg)^m * cos(arg)^n` for even integer exponents `m, n`.
pub(super) fn integrate_even_pair(
    arg: &Expr,
    slope: &Rat,
    var: &SymbolId,
    m: i64,
    n: i64,
) -> Result<Option<Expr>, Unsupported> {
    if m.rem_euclid(2) != 0 || n.rem_euclid(2) != 0 {
        return Ok(None);
    }
    let x = Expr::Symbol(var.clone());
    if m == 0 && n == 0 {
        return Ok(Some(x));
    }
    if m > 0 && n == -m {
        return Ok(Some(integrate_tan_cot_even(arg, slope, &x, m, false)?));
    }
    if n > 0 && m == -n {
        return Ok(Some(integrate_tan_cot_even(arg, slope, &x, n, true)?));
    }
    if m >= 0 && n >= 0 {
        return integrate_nonneg_even(arg, slope, &x, m, n).map(Some);
    }
    if m < 0 && n < 0 {
        let Some(a) = integrate_even_pair(arg, slope, var, m + 2, n)? else {
            return Ok(None);
        };
        let Some(b) = integrate_even_pair(arg, slope, var, m, n + 2)? else {
            return Ok(None);
        };
        return Ok(Some(Expr::add(vec![a, b])));
    }
    if m > 0 && n < 0 {
        return expand_mixed_even(arg, slope, var, m, n, true);
    }
    if n > 0 && m < 0 {
        return expand_mixed_even(arg, slope, var, n, m, false);
    }
    if m < 0 && n == 0 {
        return Ok(Some(integrate_recip_even_direct(arg, slope, -m, true)?));
    }
    if n < 0 && m == 0 {
        return Ok(Some(integrate_recip_even_direct(arg, slope, -n, false)?));
    }
    Ok(None)
}

fn expand_mixed_even(
    arg: &Expr,
    slope: &Rat,
    var: &SymbolId,
    pos_exp: i64,
    neg_exp: i64,
    sin_is_pos: bool,
) -> Result<Option<Expr>, Unsupported> {
    let half = pos_exp / 2;
    let mut terms = Vec::new();
    for j in 0..=half {
        let mut c = binom(half, j)?;
        if j % 2 == 1 {
            c = c.neg_val();
        }
        let (next_m, next_n) = if sin_is_pos {
            (0, neg_exp + 2 * j)
        } else {
            (neg_exp + 2 * j, 0)
        };
        let Some(part) = integrate_even_pair(arg, slope, var, next_m, next_n)? else {
            return Ok(None);
        };
        terms.push(scaled(part, &c));
    }
    Ok(Some(Expr::add(terms)))
}

fn integrate_tan_cot_even(
    arg: &Expr,
    slope: &Rat,
    x: &Expr,
    power: i64,
    is_cot: bool,
) -> Result<Expr, Unsupported> {
    let inv_a = slope.checked_recip().map_err(num)?;
    let kind = if is_cot { FuncKind::Cot } else { FuncKind::Tan };
    let base = Expr::func(kind, vec![arg.clone()]);
    let mut terms = Vec::new();
    let mut k = power;
    let mut flip = is_cot;
    while k >= 2 {
        let mut c = inv_a.checked_div(&Rat::from_i64(k - 1)).map_err(num)?;
        if flip {
            c = c.neg_val();
        }
        terms.push(scaled(pow_expr(base.clone(), k - 1), &c));
        flip = !flip;
        k -= 2;
    }
    let sign = if (power / 2) % 2 == 1 { -1 } else { 1 };
    terms.push(Expr::mul(vec![Expr::int(sign), x.clone()]));
    Ok(Expr::add(terms))
}

fn integrate_recip_even_direct(
    arg: &Expr,
    slope: &Rat,
    exp: i64,
    is_sin: bool,
) -> Result<Expr, Unsupported> {
    let k = (exp / 2) - 1;
    let sign = if is_sin {
        Rat::from_i64(-1)
    } else {
        Rat::one()
    };
    let coeff = sign.checked_div(slope).map_err(num)?;
    let base = Expr::func(
        if is_sin { FuncKind::Cot } else { FuncKind::Tan },
        vec![arg.clone()],
    );
    let mut terms = Vec::new();
    for j in 0..=k {
        let c = binom(k, j)?
            .checked_div(&Rat::from_i64(2 * j + 1))
            .map_err(num)?
            .checked_mul(&coeff)
            .map_err(num)?;
        terms.push(scaled(pow_expr(base.clone(), 2 * j + 1), &c));
    }
    Ok(Expr::add(terms))
}

fn integrate_nonneg_even(
    arg: &Expr,
    slope: &Rat,
    x: &Expr,
    m: i64,
    n: i64,
) -> Result<Expr, Unsupported> {
    let (expand_half, keep, sine_kept) = if m <= n {
        (m / 2, n, false)
    } else {
        (n / 2, m, true)
    };
    let mut terms = Vec::new();
    for j in 0..=expand_half {
        let mut c = binom(expand_half, j)?;
        if j % 2 == 1 {
            c = c.neg_val();
        }
        let deg = keep + 2 * j;
        let part = if deg == 0 {
            x.clone()
        } else {
            integrate_trig_ext::reduced_trig_power(arg, slope, x, deg, sine_kept)?
        };
        terms.push(scaled(part, &c));
    }
    crate::canon::canon_expand(&Expr::add(terms))
}

/// Power-reduction or Pythagorean rewrite of one squared even trig factor.
pub(crate) fn trig_power_rewrite(body: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Some((arg, slope, scale, m, n)) = super::integrate_trig_pow::even_powers(body, var)? else {
        return Ok(None);
    };
    let int_a = slope
        .is_integer()
        .then(|| slope.numer().abs().to_i64())
        .flatten();
    let can_double = is_direct_sin_cos_product(body)
        && ((m <= 4 && n <= 4)
            || slope.denom() == crate::num::Int::from_i64(2)
            || int_a == Some(1)
            || (int_a == Some(2) && m + 2 * n <= 16)
            || (int_a == Some(3) && 3 * m + 2 * n <= 14));
    let one_minus = |e: Expr| Expr::add(vec![Expr::int(1), Expr::mul(vec![Expr::int(-1), e])]);
    let mut factors = Vec::new();
    if can_double {
        let doubled = Expr::mul(vec![Expr::int(2), arg.clone()]);
        if m >= 2 && n >= 2 {
            let s2 = Expr::func(FuncKind::Sin, vec![doubled]);
            factors.push(Expr::mul(vec![
                Expr::rat(1, 4),
                Expr::pow(s2, Expr::int(2)),
            ]));
            push_power(&mut factors, FuncKind::Sin, &arg, m - 2);
            push_power(&mut factors, FuncKind::Cos, &arg, n - 2);
        } else if m >= 2 {
            let c2 = Expr::func(FuncKind::Cos, vec![doubled]);
            factors.push(Expr::mul(vec![Expr::rat(1, 2), one_minus(c2)]));
            push_power(&mut factors, FuncKind::Sin, &arg, m - 2);
        } else {
            let c2 = Expr::func(FuncKind::Cos, vec![doubled]);
            factors.push(Expr::mul(vec![
                Expr::rat(1, 2),
                Expr::add(vec![Expr::int(1), c2]),
            ]));
            push_power(&mut factors, FuncKind::Cos, &arg, n - 2);
        }
    } else if m >= 2 {
        let c = Expr::func(FuncKind::Cos, vec![arg.clone()]);
        factors.push(one_minus(Expr::pow(c, Expr::int(2))));
        push_power(&mut factors, FuncKind::Sin, &arg, m - 2);
        push_power(&mut factors, FuncKind::Cos, &arg, n);
    } else {
        let s = Expr::func(FuncKind::Sin, vec![arg.clone()]);
        factors.push(one_minus(Expr::pow(s, Expr::int(2))));
        push_power(&mut factors, FuncKind::Cos, &arg, n - 2);
    }
    let product = if factors.len() == 1 {
        factors.remove(0)
    } else {
        Expr::mul(factors)
    };
    Ok(Some(crate::canon::canon(&scaled(product, &scale))?))
}

fn push_power(factors: &mut Vec<Expr>, kind: FuncKind, arg: &Expr, power: i64) {
    if power > 0 {
        factors.push(pow_expr(Expr::func(kind, vec![arg.clone()]), power));
    }
}

/// True only for flat products of rational scalars and direct positive integer
/// powers of `sin`/`cos` (excluding `tan`/`cot`/`sec`/`csc` and `Pow(Mul(..))`).
fn is_direct_sin_cos_product(expr: &Expr) -> bool {
    match expr {
        Expr::Int(_) | Expr::Rat(_) => true,
        Expr::Func(FuncKind::Sin | FuncKind::Cos, args) => args.len() == 1,
        Expr::Pow(base, exp) => {
            matches!(base.as_ref(), Expr::Func(FuncKind::Sin | FuncKind::Cos, args) if args.len() == 1)
                && matches!(exp.as_ref(), Expr::Int(v) if v.to_i64().is_some_and(|k| k > 0))
        }
        Expr::Mul(items) => items.iter().all(is_direct_sin_cos_product),
        _ => false,
    }
}
