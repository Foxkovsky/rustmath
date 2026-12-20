//! Hyperbolic power and product integrals (`sinh^k`, `cosh^k`, `tanh^k`,
//! `sinh^2 * cosh^2`) with multi-step identity rewrites.

#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::rat_to_expr;
use crate::num::{NumError, Rat};

use super::integrate::linear_slope;

/// Integrates hyperbolic powers and even `sinh^2 * cosh^2` products.
pub(crate) fn integrate(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    if let Some(val) = hyp_single_power(expr, var)? {
        return Ok(Some(val));
    }
    hyp_product(expr, var)
}

/// Emits an equivalent hyperbolic identity rewrite for multi-step traces.
pub(crate) fn rewrite(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    if let Expr::Pow(base, exp) = expr
        && let Expr::Func(kind, args) = base.as_ref()
        && let [arg] = args.as_slice()
        && linear_slope(arg, var).is_some()
        && let Expr::Int(v) = exp.as_ref()
        && let Some(p) = v.to_i64()
        && let Some(rewritten) = hyp_power_rewrite(*kind, p, arg)
    {
        return Ok(Some(canon(&rewritten)?));
    }
    if let Some((arg, mut constants)) = extract_sinh2_cosh2(expr, var) {
        let four_u = Expr::mul(vec![Expr::int(4), arg]);
        let core = Expr::mul(vec![
            Expr::rat(1, 8),
            Expr::add(vec![
                Expr::func(FuncKind::Cosh, vec![four_u]),
                Expr::int(-1),
            ]),
        ]);
        constants.push(core);
        return Ok(Some(canon(&Expr::mul(constants))?));
    }
    Ok(None)
}

fn hyp_power_rewrite(kind: FuncKind, p: i64, arg: &Expr) -> Option<Expr> {
    let sh = Expr::func(FuncKind::Sinh, vec![arg.clone()]);
    let ch = Expr::func(FuncKind::Cosh, vec![arg.clone()]);
    let th = Expr::func(FuncKind::Tanh, vec![arg.clone()]);
    let ch2 = Expr::func(
        FuncKind::Cosh,
        vec![Expr::mul(vec![Expr::int(2), arg.clone()])],
    );
    let one = Expr::int(1);
    Some(match (kind, p) {
        (FuncKind::Sinh, 2) => {
            Expr::mul(vec![Expr::rat(1, 2), Expr::add(vec![ch2, Expr::int(-1)])])
        }
        (FuncKind::Cosh, 2) => Expr::mul(vec![Expr::rat(1, 2), Expr::add(vec![ch2, one])]),
        (FuncKind::Sinh, 3) => Expr::mul(vec![
            sh,
            Expr::add(vec![Expr::pow(ch, Expr::int(2)), Expr::int(-1)]),
        ]),
        (FuncKind::Cosh, 3) => {
            Expr::mul(vec![ch, Expr::add(vec![one, Expr::pow(sh, Expr::int(2))])])
        }
        (FuncKind::Tanh, 2) => Expr::add(vec![
            one,
            Expr::mul(vec![Expr::int(-1), Expr::pow(ch, Expr::int(-2))]),
        ]),
        (FuncKind::Tanh, 3) => Expr::mul(vec![
            th,
            Expr::add(vec![
                one,
                Expr::mul(vec![Expr::int(-1), Expr::pow(ch, Expr::int(-2))]),
            ]),
        ]),
        (FuncKind::Coth, 2) => Expr::add(vec![one, Expr::pow(sh, Expr::int(-2))]),
        (FuncKind::Coth, 3) => Expr::mul(vec![
            Expr::func(FuncKind::Coth, vec![arg.clone()]),
            Expr::add(vec![one, Expr::pow(sh, Expr::int(-2))]),
        ]),
        _ => return None,
    })
}

fn hyp_single_power(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Expr::Pow(base, exp) = expr else {
        return Ok(None);
    };
    let Expr::Func(kind, args) = base.as_ref() else {
        return Ok(None);
    };
    let ([arg], Expr::Int(v)) = (args.as_slice(), exp.as_ref()) else {
        return Ok(None);
    };
    let (Some(p), Some((slope, _))) = (v.to_i64(), linear_slope(arg, var)) else {
        return Ok(None);
    };
    if slope.is_zero() {
        return Ok(None);
    }
    let Some(raw) = hyp_power_antideriv(*kind, p, arg, &slope, var)? else {
        return Ok(None);
    };
    Ok(Some(canon(&raw)?))
}

fn hyp_power_antideriv(
    kind: FuncKind,
    p: i64,
    arg: &Expr,
    slope: &Rat,
    var: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    let inv_slope = slope.checked_recip().map_err(num)?;
    let x = Expr::Symbol(var.clone());
    let sh = Expr::func(FuncKind::Sinh, vec![arg.clone()]);
    let ch = Expr::func(FuncKind::Cosh, vec![arg.clone()]);
    let th = Expr::func(FuncKind::Tanh, vec![arg.clone()]);
    let sh2 = Expr::func(
        FuncKind::Sinh,
        vec![Expr::mul(vec![Expr::int(2), arg.clone()])],
    );
    let quarter = Rat::from_i64(4)
        .checked_mul(slope)
        .and_then(|d| d.checked_recip())
        .map_err(num)?;
    let raw = match (kind, p) {
        (FuncKind::Sinh, 2) => Expr::add(vec![
            Expr::mul(vec![rat_to_expr(&quarter), sh2]),
            Expr::mul(vec![Expr::rat(-1, 2), x]),
        ]),
        (FuncKind::Cosh, 2) => Expr::add(vec![
            Expr::mul(vec![rat_to_expr(&quarter), sh2]),
            Expr::mul(vec![Expr::rat(1, 2), x]),
        ]),
        (FuncKind::Sinh, 3) => Expr::mul(vec![
            rat_to_expr(&inv_slope),
            Expr::add(vec![
                Expr::mul(vec![Expr::rat(1, 3), Expr::pow(ch.clone(), Expr::int(3))]),
                Expr::mul(vec![Expr::int(-1), ch]),
            ]),
        ]),
        (FuncKind::Cosh, 3) => Expr::mul(vec![
            rat_to_expr(&inv_slope),
            Expr::add(vec![
                sh.clone(),
                Expr::mul(vec![Expr::rat(1, 3), Expr::pow(sh, Expr::int(3))]),
            ]),
        ]),
        (FuncKind::Tanh, 2) => Expr::add(vec![
            x,
            Expr::mul(vec![Expr::int(-1), rat_to_expr(&inv_slope), th]),
        ]),
        (FuncKind::Tanh, 3) => Expr::mul(vec![
            rat_to_expr(&inv_slope),
            Expr::add(vec![
                Expr::ln(ch),
                Expr::mul(vec![Expr::rat(-1, 2), Expr::pow(th, Expr::int(2))]),
            ]),
        ]),
        (FuncKind::Coth, 2 | 3) => coth_power_antideriv(p, arg, &inv_slope, x, sh),
        _ => return Ok(None),
    };
    Ok(Some(raw))
}

fn coth_power_antideriv(p: i64, arg: &Expr, inv_slope: &Rat, x: Expr, sh: Expr) -> Expr {
    let coth = Expr::func(FuncKind::Coth, vec![arg.clone()]);
    if p == 2 {
        Expr::add(vec![
            x,
            Expr::mul(vec![Expr::int(-1), rat_to_expr(inv_slope), coth]),
        ])
    } else {
        Expr::mul(vec![
            rat_to_expr(inv_slope),
            Expr::add(vec![
                Expr::ln(Expr::func(FuncKind::Abs, vec![sh])),
                Expr::mul(vec![Expr::rat(-1, 2), Expr::pow(coth, Expr::int(2))]),
            ]),
        ])
    }
}

fn hyp_product(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Some((arg, mut constants)) = extract_sinh2_cosh2(expr, var) else {
        return Ok(None);
    };
    let Some((slope, _)) = linear_slope(&arg, var) else {
        return Ok(None);
    };
    if slope.is_zero() {
        return Ok(None);
    }
    let c32 = Rat::from_i64(32)
        .checked_mul(&slope)
        .and_then(|d| d.checked_recip())
        .map_err(num)?;
    let four_u = Expr::mul(vec![Expr::int(4), arg]);
    let x = Expr::Symbol(var.clone());
    let core = Expr::add(vec![
        Expr::mul(vec![
            rat_to_expr(&c32),
            Expr::func(FuncKind::Sinh, vec![four_u]),
        ]),
        Expr::mul(vec![Expr::rat(-1, 8), x]),
    ]);
    constants.push(core);
    Ok(Some(canon(&Expr::mul(constants))?))
}

fn extract_sinh2_cosh2(expr: &Expr, var: &SymbolId) -> Option<(Expr, Vec<Expr>)> {
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut sh_arg = None;
    let mut ch_arg = None;
    let mut constants = Vec::new();
    for item in items {
        match item {
            Expr::Pow(base, exp) if *exp.as_ref() == Expr::int(2) => match base.as_ref() {
                Expr::Func(FuncKind::Sinh, args) if args.len() == 1 && sh_arg.is_none() => {
                    sh_arg = Some(args[0].clone());
                }
                Expr::Func(FuncKind::Cosh, args) if args.len() == 1 && ch_arg.is_none() => {
                    ch_arg = Some(args[0].clone());
                }
                _ => return None,
            },
            other if !other.free_symbols().contains(var) => constants.push(other.clone()),
            _ => return None,
        }
    }
    let (s, c) = (sh_arg?, ch_arg?);
    if s != c || linear_slope(&s, var).is_none() {
        return None;
    }
    Some((s, constants))
}

fn num(err: NumError) -> Unsupported {
    crate::canon::eval::to_unsupported(err)
}
