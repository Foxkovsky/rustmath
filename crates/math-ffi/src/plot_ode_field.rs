//! 2D direction-field (slope-field) overlay for first-order ODE trajectories.

use math_core::ast::{Expr, RelOp, SymbolId};
use math_core::num::fixed_eval;

use crate::dto_plot::{PLOT_MICRO_SCALE, PlotPointDto, PlotSegmentDto, PlotStrokeDto};
use crate::plot_builder::{MAX_ABS_COORD, from_micros, to_micros};

const GRID_X: i64 = 9;
const GRID_Y: i64 = 7;

/// Builds subtle tangent guide segments representing `y' = f(x, y)` on a 2D viewport grid.
#[must_use]
pub(crate) fn build_ode_slope_field(
    problem: &Expr,
    indep: &SymbolId,
    dep: &SymbolId,
    bounds: (i64, i64, i64, i64),
) -> Vec<PlotSegmentDto> {
    let Some((coeff_a, coeff_b)) = extract_first_order_linear(problem, indep, dep) else {
        return Vec::new();
    };
    let (x_min, x_max, y_min, y_max) = bounds;
    let x_span = from_micros(x_max.saturating_sub(x_min));
    let y_span = from_micros(y_max.saturating_sub(y_min));
    if x_span <= 1e-6 || y_span <= 1e-6 {
        return Vec::new();
    }
    let mut out = Vec::new();
    for ix in 1..=GRID_X {
        let x = x_min + (x_max - x_min) * ix / (GRID_X + 1);
        for iy in 1..=GRID_Y {
            let y = y_min + (y_max - y_min) * iy / (GRID_Y + 1);
            let Some(a_val) = eval_xy(&coeff_a, indep, x, dep, y) else {
                continue;
            };
            let Some(b_val) = eval_xy(&coeff_b, indep, x, dep, y) else {
                continue;
            };
            if a_val == 0 {
                continue;
            }
            if let Some(seg) = slope_tick(x, y, a_val, -b_val, x_span, y_span) {
                out.push(seg);
            }
        }
    }
    out
}

/// Evaluates a two-variable expression deterministically at fixed-point `(x_micros, y_micros)`.
#[must_use]
pub(crate) fn eval_xy(
    expr: &Expr,
    x_var: &SymbolId,
    x_micros: i64,
    y_var: &SymbolId,
    y_micros: i64,
) -> Option<i64> {
    let y_lit = Expr::rat(y_micros, PLOT_MICRO_SCALE);
    let subbed = subst_symbol_or_call(expr, y_var, &y_lit);
    fixed_eval::eval(&subbed, x_var, x_micros)
        .ok()
        .filter(|val| val.abs() <= MAX_ABS_COORD)
}

/// Substitutes symbol `target` (and 0-order calls `target(...)`) with `replacement`.
#[must_use]
pub(crate) fn subst_symbol_or_call(expr: &Expr, target: &SymbolId, replacement: &Expr) -> Expr {
    match expr {
        Expr::Symbol(s) if s == target => replacement.clone(),
        Expr::FuncCall { name, order: 0, .. } if name == target => replacement.clone(),
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|e| subst_symbol_or_call(e, target, replacement))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|e| subst_symbol_or_call(e, target, replacement))
                .collect(),
        ),
        Expr::Pow(b, e) => Expr::pow(
            subst_symbol_or_call(b, target, replacement),
            subst_symbol_or_call(e, target, replacement),
        ),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter()
                .map(|a| subst_symbol_or_call(a, target, replacement))
                .collect(),
        ),
        other => other.clone(),
    }
}

fn slope_tick(
    x: i64,
    y: i64,
    dx_raw: i64,
    dy_raw: i64,
    x_span: f64,
    y_span: f64,
) -> Option<PlotSegmentDto> {
    let ux = from_micros(dx_raw) / x_span;
    let uy = from_micros(dy_raw) / y_span;
    let norm = ux.hypot(uy);
    if norm <= 1e-9 {
        return None;
    }
    let half_screen = 0.028;
    let dx = to_micros((ux / norm) * half_screen * x_span)?;
    let dy = to_micros((uy / norm) * half_screen * y_span)?;
    Some(PlotSegmentDto {
        points: vec![
            PlotPointDto::new(x.saturating_sub(dx), y.saturating_sub(dy)),
            PlotPointDto::new(x.saturating_add(dx), y.saturating_add(dy)),
        ],
        closed: false,
        style: PlotStrokeDto::Guide,
    })
}

fn extract_first_order_linear(
    problem: &Expr,
    indep: &SymbolId,
    dep: &SymbolId,
) -> Option<(Expr, Expr)> {
    match problem {
        Expr::Rel(RelOp::Eq, lhs, rhs) => split_ode_eq(lhs, rhs, indep, dep),
        Expr::System(items) => items.iter().find_map(|item| {
            let Expr::Rel(RelOp::Eq, lhs, rhs) = item else {
                return None;
            };
            split_ode_eq(lhs, rhs, indep, dep)
        }),
        _ => None,
    }
}

fn split_ode_eq(lhs: &Expr, rhs: &Expr, indep: &SymbolId, dep: &SymbolId) -> Option<(Expr, Expr)> {
    let diff = Expr::add(vec![
        lhs.clone(),
        Expr::mul(vec![Expr::int(-1), rhs.clone()]),
    ]);
    let (a, b, has_deriv) = linear_in_first_deriv(&diff, indep, dep)?;
    if has_deriv { Some((a, b)) } else { None }
}

fn linear_in_first_deriv(
    expr: &Expr,
    indep: &SymbolId,
    dep: &SymbolId,
) -> Option<(Expr, Expr, bool)> {
    if is_first_deriv(expr, indep, dep) {
        return Some((Expr::int(1), Expr::int(0), true));
    }
    match expr {
        Expr::Deriv { .. } => None,
        Expr::FuncCall { order, .. } if *order > 0 => None,
        Expr::Add(terms) => {
            let mut a_terms = Vec::new();
            let mut b_terms = Vec::new();
            let mut seen = false;
            for t in terms {
                let (a, b, has) = linear_in_first_deriv(t, indep, dep)?;
                if has {
                    a_terms.push(a);
                    seen = true;
                }
                b_terms.push(b);
            }
            let a_expr = if a_terms.is_empty() {
                Expr::int(0)
            } else {
                Expr::add(a_terms)
            };
            Some((a_expr, Expr::add(b_terms), seen))
        }
        Expr::Mul(factors) => split_mul_deriv(factors, indep, dep),
        other => {
            if contains_any_deriv(other) {
                None
            } else {
                Some((Expr::int(0), other.clone(), false))
            }
        }
    }
}

fn split_mul_deriv(
    factors: &[Expr],
    indep: &SymbolId,
    dep: &SymbolId,
) -> Option<(Expr, Expr, bool)> {
    let mut deriv_idx = None;
    let mut deriv_parts = None;
    for (i, f) in factors.iter().enumerate() {
        let (a, b, has) = linear_in_first_deriv(f, indep, dep)?;
        if has {
            if deriv_idx.is_some() {
                return None;
            }
            deriv_idx = Some(i);
            deriv_parts = Some((a, b));
        }
    }
    let Some(idx) = deriv_idx else {
        return Some((Expr::int(0), Expr::mul(factors.to_vec()), false));
    };
    let (a, b) = deriv_parts?;
    let rest: Vec<Expr> = factors
        .iter()
        .enumerate()
        .filter(|&(i, _)| i != idx)
        .map(|(_, f)| f.clone())
        .collect();
    let scale = |inner: Expr| {
        let mut all = rest.clone();
        all.push(inner);
        Expr::mul(all)
    };
    Some((scale(a), scale(b), true))
}

fn is_first_deriv(expr: &Expr, indep: &SymbolId, dep: &SymbolId) -> bool {
    match expr {
        Expr::Deriv {
            body,
            var,
            order: 1,
        } => {
            let var_ok = var.as_ref().is_none_or(|v| v == indep);
            let body_ok = match body.as_ref() {
                Expr::Symbol(s) => s == dep,
                Expr::FuncCall { name, order: 0, .. } => name == dep,
                _ => false,
            };
            var_ok && body_ok
        }
        Expr::FuncCall { name, order: 1, .. } => name == dep,
        _ => false,
    }
}

fn contains_any_deriv(expr: &Expr) -> bool {
    match expr {
        Expr::Deriv { .. } => true,
        Expr::FuncCall { order, args, .. } => *order > 0 || args.iter().any(contains_any_deriv),
        Expr::Add(items) | Expr::Mul(items) | Expr::Func(_, items) | Expr::System(items) => {
            items.iter().any(contains_any_deriv)
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => contains_any_deriv(a) || contains_any_deriv(b),
        _ => false,
    }
}
