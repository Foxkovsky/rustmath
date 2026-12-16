//! Parametric exponential-trig (`e^(a*x)*cos(b*x)`, `e^(a*x)*sin(b*x)`) and
//! log-trig (`cos(a*ln(x))`, `sin(a*ln(x))`) cyclic integration by parts.

#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, MathConst, SymbolId, Unsupported};
use crate::canon::canon;

/// Integrates parametric `c * e^(a*x) * sin/cos(b*x)` or `c * sin/cos(a*ln(x))`.
pub(crate) fn integrate(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    if let Some((kind, a, b, mut c)) = extract_param_exp_trig(expr, var) {
        c.push(param_exp_trig_value(kind, &a, &b, var));
        return Ok(Some(canon(&Expr::mul(c))?));
    }
    if let Some((kind, a, mut c)) = extract_log_trig(expr, var) {
        c.push(log_trig_value(kind, &a, var));
        return Ok(Some(canon(&Expr::mul(c))?));
    }
    Ok(None)
}

/// Emits the 2-pass textbook cyclic integration-by-parts expansion `I = F(x) - k * ∫ integrand dx`
/// for `PartsKind::Cyclic`.
pub(crate) fn cyclic_expansion(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    if let Some((kind, a, b, c)) = extract_param_exp_trig(expr, var) {
        return Ok(Some(param_exp_trig_expansion(kind, &a, &b, &c, var)?));
    }
    if let Some((kind, a, c)) = extract_log_trig(expr, var) {
        return Ok(Some(log_trig_expansion(kind, &a, &c, var)?));
    }
    Ok(None)
}

fn param_exp_trig_value(kind: FuncKind, a: &Expr, b: &Expr, var: &SymbolId) -> Expr {
    let x = Expr::Symbol(var.clone());
    let ax = Expr::mul(vec![a.clone(), x.clone()]);
    let bx = Expr::mul(vec![b.clone(), x]);
    let exp = Expr::pow(Expr::Const(MathConst::E), ax);
    let s = Expr::func(FuncKind::Sin, vec![bx.clone()]);
    let c = Expr::func(FuncKind::Cos, vec![bx]);
    let denom = Expr::add(vec![
        Expr::pow(a.clone(), Expr::int(2)),
        Expr::pow(b.clone(), Expr::int(2)),
    ]);
    let numer = match kind {
        FuncKind::Sin => Expr::add(vec![
            Expr::mul(vec![a.clone(), s]),
            Expr::mul(vec![Expr::int(-1), b.clone(), c]),
        ]),
        _ => Expr::add(vec![
            Expr::mul(vec![a.clone(), c]),
            Expr::mul(vec![b.clone(), s]),
        ]),
    };
    Expr::mul(vec![exp, numer, Expr::pow(denom, Expr::int(-1))])
}

/// Two-pass cyclic expansion using `u = sin/cos(b*x), dv = e^(a*x) dx`:
/// `∫ e^(ax) cos(bx) dx = (1/a) e^(ax) cos(bx) + (b/a^2) e^(ax) sin(bx) - (b^2/a^2) ∫ e^(ax) cos(bx) dx`
/// `∫ e^(ax) sin(bx) dx = (1/a) e^(ax) sin(bx) - (b/a^2) e^(ax) cos(bx) - (b^2/a^2) ∫ e^(ax) sin(bx) dx`.
fn param_exp_trig_expansion(
    kind: FuncKind,
    a: &Expr,
    b: &Expr,
    constants: &[Expr],
    var: &SymbolId,
) -> Result<Expr, Unsupported> {
    let x = Expr::Symbol(var.clone());
    let exp = Expr::pow(
        Expr::Const(MathConst::E),
        Expr::mul(vec![a.clone(), x.clone()]),
    );
    let bx = Expr::mul(vec![b.clone(), x]);
    let s = Expr::func(FuncKind::Sin, vec![bx.clone()]);
    let c = Expr::func(FuncKind::Cos, vec![bx]);
    let inv_a = Expr::pow(a.clone(), Expr::int(-1));
    let inv_a2 = Expr::pow(a.clone(), Expr::int(-2));
    let (t1, t2, base_trig) = match kind {
        FuncKind::Sin => (
            Expr::mul(vec![inv_a, exp.clone(), s.clone()]),
            Expr::mul(vec![
                Expr::int(-1),
                b.clone(),
                inv_a2.clone(),
                exp.clone(),
                c,
            ]),
            s,
        ),
        _ => (
            Expr::mul(vec![inv_a, exp.clone(), c.clone()]),
            Expr::mul(vec![b.clone(), inv_a2.clone(), exp.clone(), s]),
            c,
        ),
    };
    let integrand = Expr::mul(vec![exp, base_trig]);
    let tail = Expr::mul(vec![
        Expr::int(-1),
        Expr::pow(b.clone(), Expr::int(2)),
        inv_a2,
        Expr::integral(integrand, Some(var.clone()), None),
    ]);
    let core = Expr::add(vec![t1, t2, tail]);
    if constants.is_empty() {
        canon(&core)
    } else {
        let mut factors = constants.to_vec();
        factors.push(core);
        canon(&Expr::mul(factors))
    }
}

fn log_trig_value(kind: FuncKind, a: &Expr, var: &SymbolId) -> Expr {
    let x = Expr::Symbol(var.clone());
    let arg = Expr::mul(vec![a.clone(), Expr::ln(x.clone())]);
    let s = Expr::func(FuncKind::Sin, vec![arg.clone()]);
    let c = Expr::func(FuncKind::Cos, vec![arg]);
    let denom = Expr::add(vec![Expr::int(1), Expr::pow(a.clone(), Expr::int(2))]);
    let numer = match kind {
        FuncKind::Sin => Expr::add(vec![s, Expr::mul(vec![Expr::int(-1), a.clone(), c])]),
        _ => Expr::add(vec![c, Expr::mul(vec![a.clone(), s])]),
    };
    Expr::mul(vec![x, numer, Expr::pow(denom, Expr::int(-1))])
}

/// Two-pass cyclic expansion for `∫ cos(a*ln(x)) dx` / `∫ sin(a*ln(x)) dx`:
/// `I = x*cos(a*ln x) + a*x*sin(a*ln x) - a^2 * ∫ cos(a*ln x) dx`.
fn log_trig_expansion(
    kind: FuncKind,
    a: &Expr,
    constants: &[Expr],
    var: &SymbolId,
) -> Result<Expr, Unsupported> {
    let x = Expr::Symbol(var.clone());
    let arg = Expr::mul(vec![a.clone(), Expr::ln(x.clone())]);
    let s = Expr::func(FuncKind::Sin, vec![arg.clone()]);
    let c = Expr::func(FuncKind::Cos, vec![arg]);
    let (t1, t2, base_trig) = match kind {
        FuncKind::Sin => (
            Expr::mul(vec![x.clone(), s.clone()]),
            Expr::mul(vec![Expr::int(-1), a.clone(), x, c]),
            s,
        ),
        _ => (
            Expr::mul(vec![x.clone(), c.clone()]),
            Expr::mul(vec![a.clone(), x, s]),
            c,
        ),
    };
    let tail = Expr::mul(vec![
        Expr::int(-1),
        Expr::pow(a.clone(), Expr::int(2)),
        Expr::integral(base_trig, Some(var.clone()), None),
    ]);
    let core = Expr::add(vec![t1, t2, tail]);
    if constants.is_empty() {
        canon(&core)
    } else {
        let mut factors = constants.to_vec();
        factors.push(core);
        canon(&Expr::mul(factors))
    }
}

/// Extracts `(Sin|Cos, a, b, constants)` from `c * e^(a*x) * sin/cos(b*x)`
/// where `a` and `b` are constant (possibly symbolic) expressions independent of `var`.
fn extract_param_exp_trig(
    expr: &Expr,
    var: &SymbolId,
) -> Option<(FuncKind, Expr, Expr, Vec<Expr>)> {
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut exp_arg = None;
    let mut trig = None;
    let mut constants = Vec::new();
    for item in items {
        match item {
            Expr::Pow(base, exp) if matches!(base.as_ref(), Expr::Const(MathConst::E)) => {
                if exp_arg.is_some() {
                    return None;
                }
                exp_arg = Some(exp.as_ref().clone());
            }
            Expr::Func(kind @ (FuncKind::Sin | FuncKind::Cos), args) if args.len() == 1 => {
                if trig.is_some() {
                    return None;
                }
                trig = Some((*kind, args[0].clone()));
            }
            other if !other.free_symbols().contains(var) => constants.push(other.clone()),
            _ => return None,
        }
    }
    let (a, (kind, b_arg)) = (linear_coeff_expr(&exp_arg?, var)?, trig?);
    let b = linear_coeff_expr(&b_arg, var)?;
    // Require at least one symbolic parameter (numeric rational `a, b` is handled by `integrate_trig::cyclic`).
    if a.free_symbols().is_empty() && b.free_symbols().is_empty() {
        return None;
    }
    Some((kind, a, b, constants))
}

/// Extracts `(Sin|Cos, a, constants)` from `c * sin/cos(a*ln(x))`.
fn extract_log_trig(expr: &Expr, var: &SymbolId) -> Option<(FuncKind, Expr, Vec<Expr>)> {
    let factors = match expr {
        Expr::Mul(items) => items.as_slice(),
        other => std::slice::from_ref(other),
    };
    let mut trig = None;
    let mut constants = Vec::new();
    for item in factors {
        match item {
            Expr::Func(kind @ (FuncKind::Sin | FuncKind::Cos), args) if args.len() == 1 => {
                if trig.is_some() {
                    return None;
                }
                trig = Some((*kind, args[0].clone()));
            }
            other if !other.free_symbols().contains(var) => constants.push(other.clone()),
            _ => return None,
        }
    }
    let (kind, arg) = trig?;
    let a = ln_linear_coeff(&arg, var)?;
    Some((kind, a, constants))
}

/// Extracts `a` from `a * x` (with `a` independent of `var` and nonzero).
fn linear_coeff_expr(expr: &Expr, var: &SymbolId) -> Option<Expr> {
    if expr == &Expr::Symbol(var.clone()) {
        return Some(Expr::int(1));
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut saw_var = false;
    let mut coeffs = Vec::new();
    for item in items {
        if item == &Expr::Symbol(var.clone()) && !saw_var {
            saw_var = true;
        } else if !item.free_symbols().contains(var) {
            coeffs.push(item.clone());
        } else {
            return None;
        }
    }
    if !saw_var {
        return None;
    }
    let c = match coeffs.len() {
        0 => Expr::int(1),
        1 => coeffs.remove(0),
        _ => Expr::mul(coeffs),
    };
    (c != Expr::int(0)).then_some(c)
}

/// Extracts `a` from `a * ln(var)` (with `a` independent of `var` and nonzero).
fn ln_linear_coeff(expr: &Expr, var: &SymbolId) -> Option<Expr> {
    let target = Expr::ln(Expr::Symbol(var.clone()));
    if *expr == target {
        return Some(Expr::int(1));
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut saw_ln = false;
    let mut coeffs = Vec::new();
    for item in items {
        if *item == target && !saw_ln {
            saw_ln = true;
        } else if !item.free_symbols().contains(var) {
            coeffs.push(item.clone());
        } else {
            return None;
        }
    }
    if !saw_ln {
        return None;
    }
    let c = match coeffs.len() {
        0 => Expr::int(1),
        1 => coeffs.remove(0),
        _ => Expr::mul(coeffs),
    };
    (c != Expr::int(0)).then_some(c)
}
