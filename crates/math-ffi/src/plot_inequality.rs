//! 2D plots for real one-variable inequalities with interval highlights and open/closed bounds.

use math_core::ast::{Bound, Endpoint, Expr, Interval, Report, Solution, SymbolId};

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PlotDataDto, PlotIntervalDto, PlotMarkerDto, PlotMarkerKindDto, PlotSegmentDto, PlotStrokeDto,
};
use crate::plot_algebra::{
    CURVE_STEPS, excluded_points_from_step, function_plot_dto, horizontal_span, only_free_var,
    relation_residual, vertical_span,
};
use crate::plot_builder::{
    DEFAULT_HALF_SPAN, MAX_ABS_COORD, eval_const_micros, proved_last_step, proved_step_by_rule,
};
use crate::plot_sampling::sample_curve;
use math_core::num::fixed_eval;

/// Builds a 2D inequality plot with highlighted intervals, unbounded rays, and exact endpoints.
#[must_use]
pub(crate) fn build_inequality_plot(
    solution: &Solution,
    report: &Report,
    var: &SymbolId,
    intervals: &[Interval],
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    if intervals.is_empty() || !only_free_var(&solution.problem, var) {
        return None;
    }
    if let Expr::System(members) = &solution.problem {
        return build_inequality_system_plot(solution, report, var, members, intervals, locale);
    }
    let residual = relation_residual(&solution.problem, false)?;
    let step_index = proved_last_step(solution, report)?;

    let (plot_intervals, markers) = extract_interval_geometry(intervals, var, step_index)?;
    let excluded_xs = collect_excluded_xs(solution, report, var);
    let mut focus_xs: Vec<i64> = markers.iter().map(|m| m.x_micros).collect();
    focus_xs.extend_from_slice(&excluded_xs);
    let (x_min, x_max) = horizontal_span(&focus_xs, DEFAULT_HALF_SPAN);

    // A closed interval can start at a domain boundary with nonzero residual.
    let pins: Vec<(i64, i64)> = markers
        .iter()
        .filter(|m| !m.open && !excluded_xs.contains(&m.x_micros))
        .filter_map(|m| {
            let y = fixed_eval::eval(&residual, var, m.x_micros).ok()?;
            (y.abs() <= MAX_ABS_COORD).then_some((m.x_micros, y))
        })
        .collect();
    let segments = sample_curve(
        &residual,
        var,
        (x_min, x_max),
        CURVE_STEPS,
        &pins,
        &excluded_xs,
    );
    if segments.is_empty() {
        return None;
    }
    let (y_min, y_max) = vertical_span(&segments, &markers, DEFAULT_HALF_SPAN);
    Some(function_plot_dto(
        inequality_title(locale),
        var,
        (x_min, x_max, y_min, y_max),
        segments,
        markers,
        plot_intervals,
    ))
}

fn extract_interval_geometry(
    intervals: &[Interval],
    var: &SymbolId,
    step_index: u32,
) -> Option<(Vec<PlotIntervalDto>, Vec<PlotMarkerDto>)> {
    let mut plot_intervals = Vec::with_capacity(intervals.len());
    let mut markers: Vec<PlotMarkerDto> = Vec::new();
    for interval in intervals {
        let left_micros = bound_micros(interval.lower(), true)?;
        let right_micros = bound_micros(interval.upper(), false)?;
        plot_intervals.push(PlotIntervalDto {
            left_micros,
            right_micros,
        });
        push_bound_marker(interval.lower(), left_micros, var, step_index, &mut markers);
        push_bound_marker(
            interval.upper(),
            right_micros,
            var,
            step_index,
            &mut markers,
        );
    }
    markers.sort_by_key(|m| m.x_micros);
    Some((plot_intervals, markers))
}

fn bound_micros(bound: &Bound, is_lower: bool) -> Option<Option<i64>> {
    match bound.endpoint() {
        Endpoint::NegInf if is_lower => Some(None),
        Endpoint::PosInf if !is_lower => Some(None),
        Endpoint::Finite(expr) => eval_const_micros(expr).map(Some),
        _ => None,
    }
}

fn push_bound_marker(
    bound: &Bound,
    micros: Option<i64>,
    var: &SymbolId,
    step_index: u32,
    markers: &mut Vec<PlotMarkerDto>,
) {
    let (Some(x_micros), Endpoint::Finite(expr)) = (micros, bound.endpoint()) else {
        return;
    };
    let open = !bound.is_inclusive();
    if let Some(existing) = markers.iter_mut().find(|m| m.x_micros == x_micros) {
        existing.open = existing.open && open;
        return;
    }
    markers.push(PlotMarkerDto {
        x_micros,
        y_micros: 0,
        label: format!("{var} = {expr}"),
        kind: PlotMarkerKindDto::Intercept,
        step_index: Some(step_index),
        open,
    });
}

fn collect_excluded_xs(solution: &Solution, report: &Report, var: &SymbolId) -> Vec<i64> {
    let Some(idx) = proved_step_by_rule(solution, report, "kernel_collect_domain") else {
        return Vec::new();
    };
    excluded_points_from_step(solution, idx as usize, var)
        .map(|pts| pts.into_iter().map(|(_, x)| x).collect())
        .unwrap_or_default()
}

fn inequality_title(locale: LocaleDto) -> String {
    locale
        .pick([
            "Inequality Graph",
            "График неравенства",
            "Gráfica de la inecuación",
            "Courbe de l’inéquation",
            "Ungleichungsgraph",
            "الرسم البياني للمتباينة",
            "不等式图像",
            "Gráfico da inequação",
        ])
        .to_owned()
}

fn build_inequality_system_plot(
    solution: &Solution,
    report: &Report,
    var: &SymbolId,
    members: &[Expr],
    intervals: &[Interval],
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    if !(2..=4).contains(&members.len()) {
        return None;
    }
    let residuals: Vec<Expr> = members
        .iter()
        .map(|m| relation_residual(m, false))
        .collect::<Option<Vec<_>>>()?;
    let step_index = proved_last_step(solution, report)?;
    let (plot_intervals, markers) = extract_interval_geometry(intervals, var, step_index)?;
    let excluded_xs = collect_excluded_xs(solution, report, var);
    let mut focus_xs: Vec<i64> = markers.iter().map(|m| m.x_micros).collect();
    focus_xs.extend_from_slice(&excluded_xs);
    let (x_min, x_max) = horizontal_span(&focus_xs, DEFAULT_HALF_SPAN);
    let mut segments: Vec<PlotSegmentDto> = Vec::new();
    for (idx, residual) in residuals.iter().enumerate() {
        let style = match idx {
            0 => PlotStrokeDto::Primary,
            1 => PlotStrokeDto::Secondary,
            _ => PlotStrokeDto::Guide,
        };
        let mut curve = sample_curve(
            residual,
            var,
            (x_min, x_max),
            CURVE_STEPS,
            &[],
            &excluded_xs,
        );
        for seg in &mut curve {
            seg.style = style;
        }
        segments.extend(curve);
    }
    if segments.is_empty() {
        return None;
    }
    let (y_min, y_max) = vertical_span(&segments, &markers, DEFAULT_HALF_SPAN);
    Some(function_plot_dto(
        ineq_system_title(locale),
        var,
        (x_min, x_max, y_min, y_max),
        segments,
        markers,
        plot_intervals,
    ))
}

fn ineq_system_title(locale: LocaleDto) -> String {
    locale
        .pick([
            "Inequality System",
            "Система неравенств",
            "Sistema de inecuaciones",
            "Système d’inéquations",
            "Ungleichungssystem",
            "نظام المتباينات",
            "不等式组",
            "Sistema de inequações",
        ])
        .to_owned()
}
