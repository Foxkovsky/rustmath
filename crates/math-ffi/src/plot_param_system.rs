//! Verified 2x2 parametric linear-system plots with critical-parameter sliders.
//!
//! Each snapshot substitutes an exact rational parameter value into the original
//! 2x2 linear system and obtains its unique intersection or degenerate regime
//! (parallel / coincident) from an independent verified `math-core` solve.

use math_core::ast::{
    Answer, BaseSet, Completeness, Expr, MethodId, Opts, RelOp, Report, Solution, SymbolId,
};
use math_core::num::Rat;

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto,
    PlotParamSliderDto, PlotParamSnapshotDto, PlotPointDto, PlotSegmentDto, PlotStrokeDto,
};
use crate::plot_builder::{
    DEFAULT_HALF_SPAN, eval_const_micros, from_micros, proved_last_step, to_micros,
    viewport_from_points,
};
use crate::plot_param::{
    build_sample_values, collect_critical_params, format_rat, rat_to_expr, substitute,
};
use crate::plot_param_labels::{
    parametric_title, regime_identity, regime_none, regime_unique_system,
};

const EPS: f64 = 1e-11;

struct SolvedSystemRow {
    val: Rat,
    critical: bool,
    lines: Vec<(f64, f64, f64)>,
    markers: Vec<PlotMarkerDto>,
    regime: String,
}

/// Builds a 2D line-intersection exploration plot for a verified 2x2 parametric system.
#[must_use]
pub(crate) fn build_parametric_system_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    if solution.method != MethodId::SystemParametric
        || solution.domain.base_set != BaseSet::Real
        || !report.passed()
    {
        return None;
    }
    let Answer::Conditional { branches } = &solution.answer else {
        return None;
    };
    let Expr::System(eqs) = &solution.problem else {
        return None;
    };
    if eqs.len() != 2 || solution.target_vars.len() != 2 {
        return None;
    }
    let (x_var, y_var) = ordered_axes(&solution.target_vars);
    let param = single_system_param(&solution.problem, &x_var, &y_var)?;
    let critical = collect_critical_params(branches, &param);
    if critical.is_empty() {
        return None;
    }
    let step_index = proved_last_step(solution, report)?;
    let samples = build_sample_values(&critical);
    let (rows, anchors) = solve_system_rows(
        &solution.problem,
        (&x_var, &y_var, &param),
        &samples,
        step_index,
        locale,
    );
    if rows.len() < 2 {
        return None;
    }
    let bounds = viewport_from_points(&anchors, DEFAULT_HALF_SPAN);
    let snapshots = build_snapshots(rows, &param, bounds);
    if snapshots.len() < 2 {
        return None;
    }
    Some(assemble_plot(
        (&x_var, &y_var, &param),
        bounds,
        snapshots,
        locale,
    ))
}

fn assemble_plot(
    syms: (&SymbolId, &SymbolId, &SymbolId),
    bounds: (i64, i64, i64, i64),
    snapshots: Vec<PlotParamSnapshotDto>,
    locale: LocaleDto,
) -> PlotDataDto {
    let (x_var, y_var, param) = syms;
    let default_index = snapshots
        .iter()
        .position(|s| !s.critical)
        .unwrap_or(snapshots.len() / 2);
    let initial = &snapshots[default_index];
    PlotDataDto {
        kind: PlotKindDto::Function,
        title: parametric_title(locale),
        x_label: x_var.as_str().to_owned(),
        y_label: y_var.as_str().to_owned(),
        x_min_micros: bounds.0,
        x_max_micros: bounds.1,
        y_min_micros: bounds.2,
        y_max_micros: bounds.3,
        equal_aspect: false,
        segments: initial.segments.clone(),
        shaded: Vec::new(),
        markers: initial.markers.clone(),
        vectors: Vec::new(),
        circles: Vec::new(),
        intervals: Vec::new(),
        param_slider: Some(PlotParamSliderDto {
            param_name: param.as_str().to_owned(),
            default_index: u32::try_from(default_index).unwrap_or(0),
            snapshots,
        }),
    }
}

fn solve_system_rows(
    problem: &Expr,
    syms: (&SymbolId, &SymbolId, &SymbolId),
    samples: &[(Rat, bool)],
    step_index: u32,
    locale: LocaleDto,
) -> (Vec<SolvedSystemRow>, Vec<PlotPointDto>) {
    let (x_var, y_var, param) = syms;
    let mut rows = Vec::new();
    let mut anchors = Vec::new();
    let opts = Opts::new();
    for (val, is_crit) in samples {
        let val_expr = rat_to_expr(val);
        let concrete = substitute(problem, param, &val_expr);
        let Ok((sub_sol, sub_rep)) = math_core::solve_with_report(&concrete, &opts) else {
            continue;
        };
        if !sub_rep.passed() {
            continue;
        }
        let Expr::System(eqs) = &concrete else {
            continue;
        };
        let lines: Vec<(f64, f64, f64)> = eqs
            .iter()
            .filter_map(|eq| extract_line(eq, x_var, y_var))
            .collect();
        if lines.is_empty() {
            continue;
        }
        let Some((markers, regime, critical)) =
            classify_sys_snapshot(&sub_sol.answer, x_var, y_var, step_index, *is_crit, locale)
        else {
            continue;
        };
        for m in &markers {
            anchors.push(PlotPointDto::new(m.x_micros, m.y_micros));
        }
        rows.push(SolvedSystemRow {
            val: val.clone(),
            critical,
            lines,
            markers,
            regime,
        });
    }
    (rows, anchors)
}

fn classify_sys_snapshot(
    answer: &Answer,
    x_var: &SymbolId,
    y_var: &SymbolId,
    step_index: u32,
    is_crit: bool,
    locale: LocaleDto,
) -> Option<(Vec<PlotMarkerDto>, String, bool)> {
    match answer {
        Answer::SystemSolution {
            assignments,
            free_vars,
            completeness: Completeness::Complete,
        } if free_vars.is_empty() => {
            let x_expr = assignments.get(x_var)?;
            let y_expr = assignments.get(y_var)?;
            let xm = eval_const_micros(x_expr)?;
            let ym = eval_const_micros(y_expr)?;
            if xm.abs() > 80 * PLOT_MICRO_SCALE || ym.abs() > 80 * PLOT_MICRO_SCALE {
                return None;
            }
            let marker = PlotMarkerDto {
                x_micros: xm,
                y_micros: ym,
                label: format!("({x_expr}, {y_expr})"),
                kind: PlotMarkerKindDto::Intercept,
                step_index: Some(step_index),
                open: false,
            };
            Some((vec![marker], regime_unique_system(locale), is_crit))
        }
        Answer::SystemSolution { free_vars, .. } if !free_vars.is_empty() => {
            Some((Vec::new(), regime_identity(locale), true))
        }
        Answer::Identity(_) => Some((Vec::new(), regime_identity(locale), true)),
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => Some((Vec::new(), regime_none(true, locale), true)),
        _ => None,
    }
}

fn build_snapshots(
    rows: Vec<SolvedSystemRow>,
    param: &SymbolId,
    bounds: (i64, i64, i64, i64),
) -> Vec<PlotParamSnapshotDto> {
    let mut out = Vec::with_capacity(rows.len());
    for row in rows {
        let mut segments = Vec::new();
        for (idx, &line) in row.lines.iter().enumerate() {
            let style = if idx == 0 {
                PlotStrokeDto::Primary
            } else {
                PlotStrokeDto::Secondary
            };
            if let Some(seg) = clip_line_to_box(line, bounds, style) {
                segments.push(seg);
            }
        }
        if segments.is_empty() {
            continue;
        }
        out.push(PlotParamSnapshotDto {
            param_value_label: format!("{} = {}", param.as_str(), format_rat(&row.val)),
            regime_label: row.regime,
            segments,
            markers: row.markers,
            shaded: None,
            critical: row.critical,
        });
    }
    out
}

fn ordered_axes(vars: &[SymbolId]) -> (SymbolId, SymbolId) {
    if vars[1].as_str() == "x" && vars[0].as_str() == "y" {
        (vars[1].clone(), vars[0].clone())
    } else {
        (vars[0].clone(), vars[1].clone())
    }
}

fn single_system_param(problem: &Expr, x: &SymbolId, y: &SymbolId) -> Option<SymbolId> {
    let mut others = problem
        .free_symbols()
        .into_iter()
        .filter(|s| s != x && s != y);
    let param = others.next()?;
    others.next().is_none().then_some(param)
}

fn extract_line(eq: &Expr, x: &SymbolId, y: &SymbolId) -> Option<(f64, f64, f64)> {
    let Expr::Rel(RelOp::Eq, lhs, rhs) = eq else {
        return None;
    };
    let (a1, b1, c1) = extract_affine(lhs, x, y)?;
    let (a2, b2, c2) = extract_affine(rhs, x, y)?;
    let (d, e, f) = (a1 - a2, b1 - b2, c1 - c2);
    if !d.is_finite() || !e.is_finite() || !f.is_finite() || d.abs() + e.abs() <= EPS {
        return None;
    }
    Some((d, e, f))
}

fn extract_affine(expr: &Expr, x: &SymbolId, y: &SymbolId) -> Option<(f64, f64, f64)> {
    match expr {
        Expr::Int(v) => Some((0.0, 0.0, v.to_i64()? as f64)),
        Expr::Rat(q) => Some((
            0.0,
            0.0,
            (q.numer().to_i64()? as f64) / (q.denom().to_i64()? as f64),
        )),
        Expr::Symbol(s) if s == x => Some((1.0, 0.0, 0.0)),
        Expr::Symbol(s) if s == y => Some((0.0, 1.0, 0.0)),
        Expr::Add(items) => items.iter().try_fold((0.0, 0.0, 0.0), |acc, it| {
            let (a, b, c) = extract_affine(it, x, y)?;
            Some((acc.0 + a, acc.1 + b, acc.2 + c))
        }),
        Expr::Mul(items) => items
            .iter()
            .try_fold((0.0_f64, 0.0_f64, 1.0_f64), |acc, it| {
                let (a, b, c) = extract_affine(it, x, y)?;
                let acc_lin = acc.0.abs() > EPS || acc.1.abs() > EPS;
                let rhs_lin = a.abs() > EPS || b.abs() > EPS;
                if acc_lin && rhs_lin {
                    return None;
                }
                Some((acc.0 * c + acc.2 * a, acc.1 * c + acc.2 * b, acc.2 * c))
            }),
        _ => None,
    }
}

fn clip_line_to_box(
    line: (f64, f64, f64),
    bounds: (i64, i64, i64, i64),
    style: PlotStrokeDto,
) -> Option<PlotSegmentDto> {
    let (d, e, f) = line;
    let (x0, x1) = (from_micros(bounds.0), from_micros(bounds.1));
    let (y0, y1) = (from_micros(bounds.2), from_micros(bounds.3));
    let mut hits: Vec<(f64, f64)> = Vec::new();
    if e.abs() > EPS {
        for x in [x0, x1] {
            let y = -(d * x + f) / e;
            if y >= y0 - 1e-6 && y <= y1 + 1e-6 {
                hits.push((x, y.clamp(y0, y1)));
            }
        }
    }
    if d.abs() > EPS {
        for y in [y0, y1] {
            let x = -(e * y + f) / d;
            if x >= x0 - 1e-6 && x <= x1 + 1e-6 {
                hits.push((x.clamp(x0, x1), y));
            }
        }
    }
    let mut uniq: Vec<(f64, f64)> = Vec::new();
    for pt in hits {
        if !uniq
            .iter()
            .any(|q| (q.0 - pt.0).abs() + (q.1 - pt.1).abs() < 1e-4)
        {
            uniq.push(pt);
        }
    }
    if uniq.len() < 2 {
        return None;
    }
    let p0 = PlotPointDto::new(to_micros(uniq[0].0)?, to_micros(uniq[0].1)?);
    let p1 = PlotPointDto::new(to_micros(uniq[1].0)?, to_micros(uniq[1].1)?);
    Some(PlotSegmentDto {
        points: vec![p0, p1],
        closed: false,
        style,
    })
}
