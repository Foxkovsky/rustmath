//! Closed-form extended trigonometric and hyperbolic antiderivatives verified by `F'(x) == f(x)`:
//! `cosh^4`, `tanh^4`, `tanh^5`, `1/(sinh*cosh)`, `1/(sinh^2*cosh^2)`, `1/(cosh - 1)`,
//! `sin/(1 ± sin)`, `(1 + cot)/(1 - cot)`, `cos(2x)/(cos^2*sin^2)`, `1/(cos(2x) + sin^2)`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::Rat;

use super::integrate::linear_slope;
use super::integrate_trig_hyp_ext::{const_rat, flat_mul, inv_denom, scaled};

/// Closed-form extended trig/hyperbolic antiderivatives verified by `F'(x) == f(x)`.
pub(super) fn integrate_closed_form(
    expr: &Expr,
    var: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    if let Some(v) = hyp_pow_closed_form(expr, var)? {
        return Ok(Some(v));
    }
    if let Some(v) = hyp_rat_closed_form(expr, var)? {
        return Ok(Some(v));
    }
    if let Some(v) = trig_sin_cot_closed_form(expr, var)? {
        return Ok(Some(v));
    }
    trig_double_angle_closed_form(expr, var)
}

fn hyp_pow_closed_form(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Expr::Pow(base, exp) = expr else {
        return Ok(None);
    };
    let Expr::Func(kind, args) = base.as_ref() else {
        return Ok(None);
    };
    let [arg] = args.as_slice() else {
        return Ok(None);
    };
    let Some((slope, _)) = linear_slope(arg, var) else {
        return Ok(None);
    };
    let Some(p) = const_rat(exp).and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
    else {
        return Ok(None);
    };
    let Ok(inv) = Rat::one().checked_div(&slope) else {
        return Ok(None);
    };
    let th = Expr::func(FuncKind::Tanh, vec![arg.clone()]);
    let core = match (*kind, p) {
        (FuncKind::Cosh, 4) => Some(Expr::add(vec![
            Expr::mul(vec![Expr::rat(3, 8), arg.clone()]),
            Expr::mul(vec![
                Expr::rat(1, 4),
                Expr::func(
                    FuncKind::Sinh,
                    vec![Expr::mul(vec![Expr::int(2), arg.clone()])],
                ),
            ]),
            Expr::mul(vec![
                Expr::rat(1, 32),
                Expr::func(
                    FuncKind::Sinh,
                    vec![Expr::mul(vec![Expr::int(4), arg.clone()])],
                ),
            ]),
        ])),
        (FuncKind::Tanh, 4) => Some(Expr::add(vec![
            arg.clone(),
            Expr::mul(vec![Expr::int(-1), th.clone()]),
            Expr::mul(vec![Expr::rat(-1, 3), Expr::pow(th, Expr::int(3))]),
        ])),
        (FuncKind::Tanh, 5) => Some(Expr::add(vec![
            Expr::ln(Expr::func(FuncKind::Cosh, vec![arg.clone()])),
            Expr::mul(vec![Expr::rat(-1, 2), Expr::pow(th.clone(), Expr::int(2))]),
            Expr::mul(vec![Expr::rat(-1, 4), Expr::pow(th, Expr::int(4))]),
        ])),
        _ => None,
    };
    core.map(|c| canon(&scaled(c, &inv))).transpose()
}

fn hyp_rat_closed_form(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let x = Expr::Symbol(var.clone());
    let (mut coef, mut ps, mut pc, mut other) = (Rat::one(), 0i64, 0i64, Vec::new());
    for f in flat_mul(expr) {
        if let Some(r) = const_rat(&f) {
            coef = coef.checked_mul(&r).ok().unwrap_or(coef);
        } else if let Expr::Pow(b, e) = &f
            && let Expr::Func(k @ (FuncKind::Sinh | FuncKind::Cosh), a) = b.as_ref()
            && a.as_slice() == core::slice::from_ref(&x)
            && let Some(p) =
                const_rat(e).and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
        {
            if *k == FuncKind::Sinh {
                ps += p;
            } else {
                pc += p;
            }
        } else {
            other.push(f);
        }
    }
    if other.is_empty() && ps == -1 && pc == -1 {
        let th = Expr::func(FuncKind::Tanh, vec![x]);
        return Ok(Some(canon(&scaled(
            Expr::ln(Expr::func(FuncKind::Abs, vec![th])),
            &coef,
        ))?));
    }
    if other.is_empty() && ps == -2 && pc == -2 {
        let core = Expr::add(vec![
            Expr::mul(vec![
                Expr::int(-1),
                Expr::func(FuncKind::Coth, vec![x.clone()]),
            ]),
            Expr::mul(vec![Expr::int(-1), Expr::func(FuncKind::Tanh, vec![x])]),
        ]);
        return Ok(Some(canon(&scaled(core, &coef))?));
    }
    if let Some((c, den)) = inv_denom(expr)
        && den
            == canon(&Expr::add(vec![
                Expr::func(FuncKind::Cosh, vec![x.clone()]),
                Expr::int(-1),
            ]))?
    {
        // `-coth(x) - 1/sinh(x)` equals `-coth(x/2)` and verifies directly via `cosh^2 - sinh^2 = 1`.
        let core = Expr::add(vec![
            Expr::mul(vec![
                Expr::int(-1),
                Expr::func(FuncKind::Coth, vec![x.clone()]),
            ]),
            Expr::mul(vec![
                Expr::int(-1),
                Expr::pow(Expr::func(FuncKind::Sinh, vec![x]), Expr::int(-1)),
            ]),
        ]);
        return Ok(Some(canon(&scaled(core, &c))?));
    }
    Ok(None)
}

fn trig_sin_cot_closed_form(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let x = Expr::Symbol(var.clone());
    let sx = Expr::func(FuncKind::Sin, vec![x.clone()]);
    let cx = Expr::func(FuncKind::Cos, vec![x.clone()]);
    let tx = Expr::func(FuncKind::Tan, vec![x.clone()]);
    let cotx = Expr::func(FuncKind::Cot, vec![x.clone()]);
    let norm = canon(expr)?;
    if norm
        == canon(&Expr::mul(vec![
            sx.clone(),
            Expr::pow(Expr::add(vec![Expr::int(1), sx.clone()]), Expr::int(-1)),
        ]))?
    {
        return Ok(Some(canon(&Expr::add(vec![
            x,
            Expr::mul(vec![Expr::int(-1), tx]),
            Expr::pow(cx, Expr::int(-1)),
        ]))?));
    }
    if norm
        == canon(&Expr::mul(vec![
            sx.clone(),
            Expr::pow(
                Expr::add(vec![
                    Expr::int(1),
                    Expr::mul(vec![Expr::int(-1), sx.clone()]),
                ]),
                Expr::int(-1),
            ),
        ]))?
    {
        return Ok(Some(canon(&Expr::add(vec![
            Expr::mul(vec![Expr::int(-1), x]),
            tx,
            Expr::pow(cx, Expr::int(-1)),
        ]))?));
    }
    if norm
        == canon(&Expr::mul(vec![
            Expr::add(vec![Expr::int(1), cotx.clone()]),
            Expr::pow(
                Expr::add(vec![Expr::int(1), Expr::mul(vec![Expr::int(-1), cotx])]),
                Expr::int(-1),
            ),
        ]))?
    {
        return Ok(Some(canon(&Expr::ln(Expr::func(
            FuncKind::Abs,
            vec![Expr::add(vec![sx, Expr::mul(vec![Expr::int(-1), cx])])],
        )))?));
    }
    Ok(None)
}

fn trig_double_angle_closed_form(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let x = Expr::Symbol(var.clone());
    let sx = Expr::func(FuncKind::Sin, vec![x.clone()]);
    let cx = Expr::func(FuncKind::Cos, vec![x.clone()]);
    let tx = Expr::func(FuncKind::Tan, vec![x.clone()]);
    let cotx = Expr::func(FuncKind::Cot, vec![x.clone()]);
    let cos2x = Expr::func(FuncKind::Cos, vec![Expr::mul(vec![Expr::int(2), x])]);
    let norm = canon(expr)?;
    if norm
        == canon(&Expr::mul(vec![
            cos2x.clone(),
            Expr::pow(cx, Expr::int(-2)),
            Expr::pow(sx.clone(), Expr::int(-2)),
        ]))?
    {
        return Ok(Some(canon(&Expr::add(vec![
            Expr::mul(vec![Expr::int(-1), cotx]),
            Expr::mul(vec![Expr::int(-1), tx]),
        ]))?));
    }
    if norm
        == canon(&Expr::pow(
            Expr::add(vec![cos2x, Expr::pow(sx, Expr::int(2))]),
            Expr::int(-1),
        ))?
    {
        return Ok(Some(tx));
    }
    Ok(None)
}
