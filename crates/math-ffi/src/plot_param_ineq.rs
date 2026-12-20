//! Verified parametric inequality plots with discrete critical-value sliders.
//!
//! Each snapshot substitutes an exact rational parameter value into the original
//! inequality and obtains its solution intervals and boundary openness from an
//! independent verified `math-core` solve.

use math_core::ast::{
    Answer, BaseSet, Bound, Endpoint, Expr, Interval, MethodId, Opts, RelOp, Report, Solution,
    SymbolId,
};
use math_core::num::Rat;

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto,
    PlotParamSliderDto, PlotParamSnapshotDto, PlotPointDto, PlotSegmentDto, PlotShadedRegionDto,
    PlotStrokeDto,
};
use crate::plot_algebra::{CURVE_STEPS, horizontal_span, vertical_span};
use crate::plot_builder::{DEFAULT_HALF_SPAN, eval_const_micros, proved_last_step};
use crate::plot_param::{
    build_sample_values, collect_critical_params, format_rat, rat_to_expr, substitute,
};
use crate::plot_param_labels::{parametric_title, regime_none};
use crate::plot_sampling::sample_curve;

type IntervalSpan = (Option<i64>, Option<i64>);

const ALL_REALS: [&str; 8] = [
    "All real numbers",
    "Все вещественные числа",
    "Todos los números reales",
    "Tous les nombres réels",
    "Alle reellen Zahlen",
    "جميع الأعداد الحقيقية",
    "全体实数",
    "Todos os números reais",
];

const SINGLE_POINT: [&str; 8] = [
    "Degenerate: single point",
    "Вырожденный случай: одна точка",
    "Caso degenerado: un solo punto",
    "Cas dégénéré : un seul point",
    "Entarteter Fall: ein einzelner Punkt",
    "حالة خاصة: نقطة واحدة",
    "退化情形：单点",
    "Caso degenerado: um único ponto",
];

const CRITICAL_PREFIX: [&str; 8] = [
    "Critical",
    "Критический",
    "Crítico",
    "Critique",
    "Kritisch",
    "حرج",
    "临界",
    "Crítico",
];

struct SolvedIneqRow {
    val: Rat,
    critical: bool,
    residual: Expr,
    intervals: Vec<IntervalSpan>,
    markers: Vec<PlotMarkerDto>,
    regime: String,
}

/// Builds a 2D parametric inequality exploration plot with shaded solution strips.
#[must_use]
pub(crate) fn build_parametric_ineq_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    if solution.method != MethodId::InequalityParametric
        || solution.domain.base_set != BaseSet::Real
        || !report.passed()
    {
        return None;
    }
    let Answer::Conditional { branches } = &solution.answer else {
        return None;
    };
    let [var] = solution.target_vars.as_slice() else {
        return None;
    };
    let Expr::Rel(op, lhs, rhs) = &solution.problem else {
        return None;
    };
    if !matches!(op, RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge) {
        return None;
    }
    let param = single_param(&solution.problem, var)?;
    let critical = collect_critical_params(branches, &param);
    if critical.is_empty() {
        return None;
    }
    let step_index = proved_last_step(solution, report)?;
    let residual = Expr::add(vec![
        lhs.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), rhs.as_ref().clone()]),
    ]);
    let samples = build_sample_values(&critical);
    let (rows, focus_xs) = solve_ineq_rows(
        &solution.problem,
        &residual,
        var,
        &param,
        &samples,
        step_index,
        locale,
    );
    if rows.len() < 2 {
        return None;
    }
    let (x_min, x_max) = horizontal_span(&focus_xs, DEFAULT_HALF_SPAN);
    let (snapshots, y_min, y_max) = build_ineq_snapshots(rows, var, &param, (x_min, x_max));
    if snapshots.len() < 2 {
        return None;
    }
    Some(assemble_plot(
        var,
        &param,
        (x_min, x_max, y_min, y_max),
        snapshots,
        locale,
    ))
}

fn assemble_plot(
    var: &SymbolId,
    param: &SymbolId,
    bounds: (i64, i64, i64, i64),
    snapshots: Vec<PlotParamSnapshotDto>,
    locale: LocaleDto,
) -> PlotDataDto {
    let default_index = snapshots
        .iter()
        .position(|s| s.critical)
        .unwrap_or(snapshots.len() / 2);
    let initial = &snapshots[default_index];
    PlotDataDto {
        kind: PlotKindDto::Function,
        title: parametric_title(locale),
        x_label: var.as_str().to_owned(),
        y_label: "y".to_owned(),
        x_min_micros: bounds.0,
        x_max_micros: bounds.1,
        y_min_micros: bounds.2,
        y_max_micros: bounds.3,
        equal_aspect: false,
        segments: initial.segments.clone(),
        shaded: initial.shaded.clone().unwrap_or_default(),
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

fn solve_ineq_rows(
    problem: &Expr,
    residual: &Expr,
    var: &SymbolId,
    param: &SymbolId,
    samples: &[(Rat, bool)],
    step_index: u32,
    locale: LocaleDto,
) -> (Vec<SolvedIneqRow>, Vec<i64>) {
    let mut rows = Vec::new();
    let mut focus_xs = Vec::new();
    let opts = Opts::new().with_target_var(var.clone());
    for (val, is_crit) in samples {
        let val_expr = rat_to_expr(val);
        let concrete = substitute(problem, param, &val_expr);
        let Ok((sub_sol, sub_rep)) = math_core::solve_with_report(&concrete, &opts) else {
            continue;
        };
        if !sub_rep.passed() {
            continue;
        }
        let Some((intervals, markers, regime)) =
            classify_ineq_answer(&sub_sol.answer, var, step_index, *is_crit, locale)
        else {
            continue;
        };
        for m in &markers {
            focus_xs.push(m.x_micros);
        }
        rows.push(SolvedIneqRow {
            val: val.clone(),
            critical: *is_crit,
            residual: substitute(residual, param, &val_expr),
            intervals,
            markers,
            regime,
        });
    }
    (rows, focus_xs)
}

fn classify_ineq_answer(
    answer: &Answer,
    var: &SymbolId,
    step_index: u32,
    critical: bool,
    locale: LocaleDto,
) -> Option<(Vec<IntervalSpan>, Vec<PlotMarkerDto>, String)> {
    match answer {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => Some((Vec::new(), Vec::new(), regime_none(critical, locale))),
        Answer::IntervalSet { intervals, .. } => {
            let (bounds, markers) = extract_bounds_and_markers(intervals, var, step_index)?;
            let regime = interval_regime(&bounds, critical, locale);
            Some((bounds, markers, regime))
        }
        _ => None,
    }
}

fn extract_bounds_and_markers(
    intervals: &[Interval],
    var: &SymbolId,
    step_index: u32,
) -> Option<(Vec<IntervalSpan>, Vec<PlotMarkerDto>)> {
    let mut bounds = Vec::with_capacity(intervals.len());
    let mut markers: Vec<PlotMarkerDto> = Vec::new();
    for iv in intervals {
        let lo = bound_micros(iv.lower(), true)?;
        let hi = bound_micros(iv.upper(), false)?;
        bounds.push((lo, hi));
        push_marker(iv.lower(), lo, var, step_index, &mut markers);
        push_marker(iv.upper(), hi, var, step_index, &mut markers);
    }
    markers.sort_by_key(|m| m.x_micros);
    Some((bounds, markers))
}

fn bound_micros(bound: &Bound, is_lower: bool) -> Option<Option<i64>> {
    match bound.endpoint() {
        Endpoint::NegInf if is_lower => Some(None),
        Endpoint::PosInf if !is_lower => Some(None),
        Endpoint::Finite(expr) => {
            let v = eval_const_micros(expr)?;
            (v.abs() <= 80 * PLOT_MICRO_SCALE).then_some(Some(v))
        }
        _ => None,
    }
}

fn push_marker(
    bound: &Bound,
    micros: Option<i64>,
    var: &SymbolId,
    step_index: u32,
    markers: &mut Vec<PlotMarkerDto>,
) {
    let (Some(x), Endpoint::Finite(expr)) = (micros, bound.endpoint()) else {
        return;
    };
    let open = !bound.is_inclusive();
    if let Some(existing) = markers.iter_mut().find(|m| m.x_micros == x) {
        existing.open = existing.open && open;
        return;
    }
    markers.push(PlotMarkerDto {
        x_micros: x,
        y_micros: 0,
        label: format!("{var} = {expr}"),
        kind: PlotMarkerKindDto::Intercept,
        step_index: Some(step_index),
        open,
    });
}

fn build_ineq_snapshots(
    rows: Vec<SolvedIneqRow>,
    var: &SymbolId,
    param: &SymbolId,
    x_bounds: (i64, i64),
) -> (Vec<PlotParamSnapshotDto>, i64, i64) {
    let (x_min, x_max) = x_bounds;
    let mut sampled: Vec<(SolvedIneqRow, Vec<PlotSegmentDto>)> = Vec::with_capacity(rows.len());
    let mut all_segs = Vec::new();
    let mut all_markers = Vec::new();
    for row in rows {
        let pins: Vec<(i64, i64)> = row.markers.iter().map(|m| (m.x_micros, 0)).collect();
        let segs = sample_curve(&row.residual, var, (x_min, x_max), CURVE_STEPS, &pins, &[]);
        all_segs.extend(segs.iter().cloned());
        all_markers.extend(row.markers.iter().cloned());
        sampled.push((row, segs));
    }
    let (y_min, y_max) = vertical_span(&all_segs, &all_markers, DEFAULT_HALF_SPAN);
    let mut snapshots = Vec::with_capacity(sampled.len());
    for (row, mut segs) in sampled {
        let mut shaded = Vec::new();
        for (lo, hi) in &row.intervals {
            let a = lo.unwrap_or(x_min).clamp(x_min, x_max);
            let b = hi.unwrap_or(x_max).clamp(x_min, x_max);
            if b > a {
                segs.push(PlotSegmentDto {
                    points: vec![PlotPointDto::new(a, 0), PlotPointDto::new(b, 0)],
                    closed: false,
                    style: PlotStrokeDto::Secondary,
                });
                shaded.push(PlotShadedRegionDto {
                    polygon: vec![
                        PlotPointDto::new(a, y_min),
                        PlotPointDto::new(b, y_min),
                        PlotPointDto::new(b, y_max),
                        PlotPointDto::new(a, y_max),
                    ],
                    positive: true,
                });
            }
        }
        snapshots.push(PlotParamSnapshotDto {
            param_value_label: format!("{} = {}", param.as_str(), format_rat(&row.val)),
            regime_label: row.regime,
            segments: segs,
            markers: row.markers,
            shaded: Some(shaded),
            critical: row.critical,
        });
    }
    (snapshots, y_min, y_max)
}

fn single_param(problem: &Expr, var: &SymbolId) -> Option<SymbolId> {
    let mut others = problem.free_symbols().into_iter().filter(|s| s != var);
    let param = others.next()?;
    others.next().is_none().then_some(param)
}

fn interval_regime(bounds: &[IntervalSpan], critical: bool, locale: LocaleDto) -> String {
    if bounds.len() == 1 && bounds[0] == (None, None) {
        return locale.pick(ALL_REALS).to_owned();
    }
    let count = bounds.len();
    if count == 1 && bounds[0].0.is_some() && bounds[0].0 == bounds[0].1 {
        return locale.pick(SINGLE_POINT).to_owned();
    }
    let suffix = if count == 1 {
        locale.pick([
            "interval",
            "интервал",
            "intervalo",
            "intervalle",
            "Intervall",
            "فترة",
            "个区间",
            "intervalo",
        ])
    } else {
        locale.pick([
            "intervals",
            "интервала",
            "intervalos",
            "intervalles",
            "Intervalle",
            "فترات",
            "个区间",
            "intervalos",
        ])
    };
    if critical {
        format!("{}: {count} {suffix}", locale.pick(CRITICAL_PREFIX))
    } else {
        format!("{count} {suffix}")
    }
}
