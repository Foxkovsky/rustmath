//! Verified 2D polynomial-factoring plots with exact linear-factor roots.
//!
//! Real roots and multiplicities are extracted strictly from the verified linear
//! factors of `solution.answer` (never inferred numerically from curve crossings).

use math_core::ast::{Answer, BaseSet, Expr, FuncKind, MethodId, Report, Solution, SymbolId};
use math_core::num::Rat;

use crate::dto::LocaleDto;
use crate::dto_plot::{PlotDataDto, PlotMarkerDto, PlotMarkerKindDto};
use crate::plot_algebra::{CURVE_STEPS, function_plot_dto, horizontal_span, vertical_span};
use crate::plot_builder::{DEFAULT_HALF_SPAN, MAX_ABS_COORD, eval_const_micros, proved_last_step};
use crate::plot_param::substitute;
use crate::plot_sampling::sample_curve;

const TITLE_FACTOR: [&str; 8] = [
    "Factored Polynomial",
    "Разложенный многочлен",
    "Polinomio factorizado",
    "Polynôme factorisé",
    "Faktorisiertes Polynom",
    "كثير الحدود المُحلَّل",
    "因式分解多项式",
    "Polinômio fatorado",
];

/// Builds a 2D graph `y = P(x)` marking exact proved linear-factor zeros.
#[must_use]
pub(crate) fn build_poly_factor_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    if solution.method != MethodId::PolyFactoring
        || solution.domain.base_set != BaseSet::Real
        || !report.passed()
    {
        return None;
    }
    let Answer::Expr(factored) = &solution.answer else {
        return None;
    };
    let poly = unwrap_factor_target(&solution.problem);
    let var = single_symbol(poly)?;
    if factored.free_symbols().iter().any(|s| s != &var) {
        return None;
    }
    let step_index = proved_last_step(solution, report)?;
    let mut markers = extract_factor_markers(factored, &var, step_index);
    if markers.is_empty()
        && let Some(y0) = eval_const_micros(&substitute(poly, &var, &Expr::int(0)))
        && y0.abs() <= 20 * crate::dto_plot::PLOT_MICRO_SCALE
    {
        let y_expr = substitute(poly, &var, &Expr::int(0));
        let label = eval_const_micros(&y_expr)
            .map(|m| format!("(0, {})", format_micros_compact(m)))
            .unwrap_or_else(|| "(0, y₀)".to_owned());
        markers.push(PlotMarkerDto {
            x_micros: 0,
            y_micros: y0,
            label,
            kind: PlotMarkerKindDto::Intercept,
            step_index: Some(step_index),
            open: false,
        });
    }
    let focus_xs: Vec<i64> = markers.iter().map(|m| m.x_micros).collect();
    let (x_min, x_max) = horizontal_span(&focus_xs, DEFAULT_HALF_SPAN);
    let pins: Vec<(i64, i64)> = markers.iter().map(|m| (m.x_micros, m.y_micros)).collect();
    let segments = sample_curve(poly, &var, (x_min, x_max), CURVE_STEPS, &pins, &[]);
    if segments.is_empty() {
        return None;
    }
    let (y_min, y_max) = vertical_span(&segments, &markers, DEFAULT_HALF_SPAN);
    Some(function_plot_dto(
        locale.pick(TITLE_FACTOR).to_owned(),
        &var,
        (x_min, x_max, y_min, y_max),
        segments,
        markers,
        Vec::new(),
    ))
}

fn unwrap_factor_target(problem: &Expr) -> &Expr {
    if let Expr::Func(FuncKind::PrimeFactor, args) = problem
        && args.len() == 1
    {
        &args[0]
    } else {
        problem
    }
}

fn single_symbol(expr: &Expr) -> Option<SymbolId> {
    let mut syms = expr.free_symbols().into_iter();
    let first = syms.next()?;
    syms.next().is_none().then_some(first)
}

fn extract_factor_markers(factored: &Expr, var: &SymbolId, step_index: u32) -> Vec<PlotMarkerDto> {
    let mut roots: Vec<(i64, Rat, i64)> = Vec::new();
    collect_linear_roots(factored, var, 1, &mut roots);
    roots.sort_by_key(|(xm, _, _)| *xm);
    let mut merged: Vec<(i64, Rat, i64)> = Vec::new();
    for (xm, r, mult) in roots {
        if let Some(last) = merged.last_mut()
            && last.0 == xm
        {
            last.2 = last.2.saturating_add(mult);
        } else {
            merged.push((xm, r, mult));
        }
    }
    merged
        .into_iter()
        .map(|(xm, r, mult)| {
            let r_txt = format_rat(&r);
            let label = if mult >= 2 {
                format!("{var} = {r_txt} (×{mult})")
            } else {
                format!("{var} = {r_txt}")
            };
            PlotMarkerDto {
                x_micros: xm,
                y_micros: 0,
                label,
                kind: PlotMarkerKindDto::Intercept,
                step_index: Some(step_index),
                open: false,
            }
        })
        .collect()
}

fn collect_linear_roots(expr: &Expr, var: &SymbolId, mult: i64, out: &mut Vec<(i64, Rat, i64)>) {
    match expr {
        Expr::Mul(items) => {
            for item in items {
                collect_linear_roots(item, var, mult, out);
            }
        }
        Expr::Pow(base, exp) => {
            if let Expr::Int(n) = exp.as_ref()
                && let Some(k) = n.to_i64()
                && k >= 1
            {
                collect_linear_roots(base, var, mult.saturating_mul(k), out);
            }
        }
        other => {
            if let Some((a, b)) = extract_linear_coeffs(other, var)
                && !a.is_zero()
                && let Ok(root) = b.neg_val().checked_div(&a)
            {
                let root_expr = if root.is_integer() {
                    Expr::Int(root.numer())
                } else {
                    Expr::Rat(root.clone())
                };
                if let Some(xm) = eval_const_micros(&root_expr)
                    && xm.abs() <= MAX_ABS_COORD
                {
                    out.push((xm, root, mult));
                }
            }
        }
    }
}

fn extract_linear_coeffs(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    match expr {
        Expr::Int(v) => Some((Rat::zero(), Rat::from_int(v.clone()))),
        Expr::Rat(q) => Some((Rat::zero(), q.clone())),
        Expr::Symbol(s) if s == var => Some((Rat::one(), Rat::zero())),
        Expr::Add(items) => {
            let mut a = Rat::zero();
            let mut b = Rat::zero();
            for item in items {
                let (ai, bi) = extract_linear_coeffs(item, var)?;
                a = a.checked_add(&ai).ok()?;
                b = b.checked_add(&bi).ok()?;
            }
            Some((a, b))
        }
        Expr::Mul(items) => {
            let mut a = Rat::zero();
            let mut b = Rat::one();
            for item in items {
                let (ai, bi) = extract_linear_coeffs(item, var)?;
                if !a.is_zero() && !ai.is_zero() {
                    return None;
                }
                let next_a = a
                    .checked_mul(&bi)
                    .ok()?
                    .checked_add(&b.checked_mul(&ai).ok()?)
                    .ok()?;
                let next_b = b.checked_mul(&bi).ok()?;
                a = next_a;
                b = next_b;
            }
            Some((a, b))
        }
        _ => None,
    }
}

fn format_rat(value: &Rat) -> String {
    if value.is_integer() {
        format!("{}", value.numer())
    } else {
        format!("{}/{}", value.numer(), value.denom())
    }
}

fn format_micros_compact(micros: i64) -> String {
    let scale = crate::dto_plot::PLOT_MICRO_SCALE;
    if micros % scale == 0 {
        format!("{}", micros / scale)
    } else {
        format!("{:.2}", (micros as f64) / (scale as f64))
    }
}
