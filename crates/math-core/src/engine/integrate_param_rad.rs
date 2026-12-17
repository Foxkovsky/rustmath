//! Parametric quadratic-radical integrals:
//! - `∫ sqrt(x^2 + a) dx`
//! - `∫ 1 / sqrt(x^2 + a) dx`
//! - `∫ x^2 / sqrt(a^2 - x^2) dx`
//!
//! Emits multi-step Euler / Ostrogradsky traces and sound domain guards.

#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId, Unsupported};
use crate::canon::canon;

use super::integrate::{self, ForwardTrace};

/// Integrates parametric quadratic-radical forms (`sqrt(x^2+a)`, `1/sqrt(x^2+a)`, `x^2/sqrt(a^2-x^2)`).
pub(crate) fn integrate(body: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Some(form) = parse_param_rad(body, var) else {
        return Ok(None);
    };
    let x = Expr::Symbol(var.clone());
    let core = match form.kind {
        ParamRadKind::InvSqrtX2PlusA { a, rad } => {
            let sum = Expr::add(vec![x, Expr::func(FuncKind::Sqrt, vec![rad])]);
            let _ = a;
            Expr::ln(Expr::func(FuncKind::Abs, vec![sum]))
        }
        ParamRadKind::SqrtX2PlusA { a, rad } => {
            let sq = Expr::func(FuncKind::Sqrt, vec![rad]);
            let sum = Expr::add(vec![x.clone(), sq.clone()]);
            Expr::add(vec![
                Expr::mul(vec![Expr::rat(1, 2), x, sq]),
                Expr::mul(vec![
                    Expr::rat(1, 2),
                    a,
                    Expr::ln(Expr::func(FuncKind::Abs, vec![sum])),
                ]),
            ])
        }
        ParamRadKind::X2OverSqrtA2MinusX2 { a, rad } => {
            let sq = Expr::func(FuncKind::Sqrt, vec![rad]);
            let abs_a = Expr::func(FuncKind::Abs, vec![a.clone()]);
            let ratio = Expr::mul(vec![x.clone(), Expr::pow(abs_a, Expr::int(-1))]);
            Expr::add(vec![
                Expr::mul(vec![
                    Expr::rat(1, 2),
                    Expr::pow(a, Expr::int(2)),
                    Expr::func(FuncKind::Asin, vec![ratio]),
                ]),
                Expr::mul(vec![Expr::rat(-1, 2), x, sq]),
            ])
        }
    };
    let mut factors = form.constants;
    factors.push(core);
    Ok(Some(canon(&Expr::mul(factors))?))
}

/// Euler substitution trace `u = x + sqrt(x^2 + a)` for `c / sqrt(x^2 + a)`.
pub(crate) fn euler_trace(
    body: &Expr,
    var: &SymbolId,
) -> Result<Option<ForwardTrace>, Unsupported> {
    let Some(form) = parse_param_rad(body, var) else {
        return Ok(None);
    };
    let ParamRadKind::InvSqrtX2PlusA { rad, .. } = form.kind else {
        return Ok(None);
    };
    let u = integrate::fresh(var, &[body]);
    let x = Expr::Symbol(var.clone());
    let sq = Expr::func(FuncKind::Sqrt, vec![rad]);
    let inner = Expr::add(vec![x.clone(), sq.clone()]);
    let differential = canon(&Expr::add(vec![
        Expr::int(1),
        Expr::mul(vec![x, Expr::pow(sq, Expr::int(-1))]),
    ]))?;
    let mut factors = form.constants;
    factors.push(Expr::pow(Expr::Symbol(u.clone()), Expr::int(-1)));
    let reduced = canon(&Expr::mul(factors))?;
    Ok(Some(ForwardTrace {
        var: u,
        inner,
        differential,
        reduced,
    }))
}

/// Ostrogradsky intermediate step for `sqrt(x^2 + a)` and `x^2 / sqrt(a^2 - x^2)`.
pub(crate) fn ostrogradsky_step(body: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Some(form) = parse_param_rad(body, var) else {
        return Ok(None);
    };
    let x = Expr::Symbol(var.clone());
    let core = match form.kind {
        ParamRadKind::SqrtX2PlusA { a, rad } => {
            let sq = Expr::func(FuncKind::Sqrt, vec![rad.clone()]);
            let inv_sq = Expr::pow(Expr::func(FuncKind::Sqrt, vec![rad]), Expr::int(-1));
            Expr::add(vec![
                Expr::mul(vec![Expr::rat(1, 2), x, sq]),
                Expr::mul(vec![
                    Expr::rat(1, 2),
                    a,
                    Expr::integral(inv_sq, Some(var.clone()), None),
                ]),
            ])
        }
        ParamRadKind::X2OverSqrtA2MinusX2 { a, rad } => {
            let sq = Expr::func(FuncKind::Sqrt, vec![rad.clone()]);
            let inv_sq = Expr::pow(Expr::func(FuncKind::Sqrt, vec![rad]), Expr::int(-1));
            Expr::add(vec![
                Expr::mul(vec![Expr::rat(-1, 2), x, sq]),
                Expr::mul(vec![
                    Expr::rat(1, 2),
                    Expr::pow(a, Expr::int(2)),
                    Expr::integral(inv_sq, Some(var.clone()), None),
                ]),
            ])
        }
        ParamRadKind::InvSqrtX2PlusA { .. } => return Ok(None),
    };
    if form.constants.is_empty() {
        Ok(Some(canon(&core)?))
    } else {
        let mut factors = form.constants;
        factors.push(core);
        Ok(Some(canon(&Expr::mul(factors))?))
    }
}

enum ParamRadKind {
    SqrtX2PlusA { a: Expr, rad: Expr },
    InvSqrtX2PlusA { a: Expr, rad: Expr },
    X2OverSqrtA2MinusX2 { a: Expr, rad: Expr },
}

struct ParamRadForm {
    kind: ParamRadKind,
    constants: Vec<Expr>,
}

fn parse_param_rad(body: &Expr, var: &SymbolId) -> Option<ParamRadForm> {
    let items = match body {
        Expr::Mul(list) => list.as_slice(),
        other => std::slice::from_ref(other),
    };
    let mut constants = Vec::new();
    let mut has_x2 = false;
    let mut rad_info: Option<(Expr, bool)> = None; // (radicand, is_inv)
    for item in items {
        if !item.free_symbols().contains(var) {
            constants.push(item.clone());
            continue;
        }
        if is_var_sq(item, var) && !has_x2 {
            has_x2 = true;
            continue;
        }
        if let Some((rad, is_inv)) = extract_sqrt_or_inv(item)
            && rad_info.is_none()
        {
            rad_info = Some((rad, is_inv));
            continue;
        }
        return None;
    }
    let (rad, is_inv) = rad_info?;
    // Only take over when radicand has a symbolic parameter (numeric handled by `integrate_trig_sub`).
    if rad.free_symbols().len() < 2 {
        return None;
    }
    if has_x2 {
        if !is_inv {
            return None;
        }
        let a = extract_a2_minus_x2(&rad, var)?;
        return Some(ParamRadForm {
            kind: ParamRadKind::X2OverSqrtA2MinusX2 { a, rad },
            constants,
        });
    }
    let a = extract_x2_plus_a(&rad, var)?;
    let kind = if is_inv {
        ParamRadKind::InvSqrtX2PlusA { a, rad }
    } else {
        ParamRadKind::SqrtX2PlusA { a, rad }
    };
    Some(ParamRadForm { kind, constants })
}

fn is_var_sq(expr: &Expr, var: &SymbolId) -> bool {
    matches!(
        expr,
        Expr::Pow(b, e) if b.as_ref() == &Expr::Symbol(var.clone()) && e.as_ref() == &Expr::int(2)
    )
}

fn extract_sqrt_or_inv(expr: &Expr) -> Option<(Expr, bool)> {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => Some((args[0].clone(), false)),
        Expr::Pow(b, e) if *e.as_ref() == Expr::rat(1, 2) => Some((b.as_ref().clone(), false)),
        Expr::Pow(b, e) if *e.as_ref() == Expr::rat(-1, 2) => Some((b.as_ref().clone(), true)),
        Expr::Pow(b, e) if *e.as_ref() == Expr::int(-1) => {
            let (rad, is_inv) = extract_sqrt_or_inv(b)?;
            (!is_inv).then_some((rad, true))
        }
        _ => None,
    }
}

/// Extracts symbolic constant `a` from `x^2 + a`.
fn extract_x2_plus_a(rad: &Expr, var: &SymbolId) -> Option<Expr> {
    let Expr::Add(terms) = rad else {
        return None;
    };
    let mut saw_x2 = false;
    let mut rest = Vec::new();
    for t in terms {
        if is_var_sq(t, var) && !saw_x2 {
            saw_x2 = true;
        } else if !t.free_symbols().contains(var) {
            rest.push(t.clone());
        } else {
            return None;
        }
    }
    if !saw_x2 || rest.is_empty() {
        return None;
    }
    Some(if rest.len() == 1 {
        rest.remove(0)
    } else {
        Expr::add(rest)
    })
}

/// Extracts symbolic constant `a` from `a^2 - x^2`.
fn extract_a2_minus_x2(rad: &Expr, var: &SymbolId) -> Option<Expr> {
    let Expr::Add(terms) = rad else {
        return None;
    };
    if terms.len() != 2 {
        return None;
    }
    let neg_x2 = |e: &Expr| match e {
        Expr::Mul(items) if items.len() == 2 => {
            (items[0] == Expr::int(-1) && is_var_sq(&items[1], var))
                || (items[1] == Expr::int(-1) && is_var_sq(&items[0], var))
        }
        _ => false,
    };
    let square_param = |e: &Expr| match e {
        Expr::Pow(b, p) if *p.as_ref() == Expr::int(2) && !b.free_symbols().contains(var) => {
            Some(b.as_ref().clone())
        }
        _ => None,
    };
    if neg_x2(&terms[0]) {
        square_param(&terms[1])
    } else if neg_x2(&terms[1]) {
        square_param(&terms[0])
    } else {
        None
    }
}
