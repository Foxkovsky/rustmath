//! Convergence-interval and partial-sum plots for power series (`MethodId::SeriesRadius`).

use math_core::ast::{Endpoint, Expr, Report, SeriesConvergence, Solution, SymbolId};

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotIntervalDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto,
    PlotPointDto, PlotSegmentDto, PlotStrokeDto,
};
use crate::plot_builder::{
    DEFAULT_HALF_SPAN, eval_const_micros, proved_last_step, viewport_from_points,
};
use crate::plot_sampling::sample_curve;

const POWER_SERIES_TITLE: [&str; 8] = [
    "Power Series Convergence Interval",
    "Интервал сходимости степенного ряда",
    "Intervalo de convergencia",
    "Intervalle de convergence",
    "Konvergenzintervall der Potenzreihe",
    "مجال تقارب متسلسلة القوى",
    "幂级数收敛区间",
    "Intervalo de convergência",
];

const PARTIAL_SUM_TERMS: i64 = 6;

/// Builds a step-linked convergence-interval plot with partial-sum curve `S_N(x)` for power series.
#[must_use]
pub(crate) fn build_power_series_plot(
    solution: &Solution,
    report: &Report,
    series: &SeriesConvergence,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let interval = series.interval.as_ref()?;
    let Expr::Sum {
        var: index_var,
        lower: sum_lower,
        body,
        ..
    } = &solution.problem
    else {
        return None;
    };
    let last_step = proved_last_step(solution, report);
    let (left_m, right_m) = (
        finite_endpoint_micros(interval.lower().endpoint())?,
        finite_endpoint_micros(interval.upper().endpoint())?,
    );
    let x_var = find_free_var(body, index_var);
    let (range_lo, range_hi) = compute_plot_range(left_m, right_m);
    let mut segments = Vec::new();
    let mut all_pts = vec![
        PlotPointDto::new(range_lo, -2 * PLOT_MICRO_SCALE),
        PlotPointDto::new(range_hi, 2 * PLOT_MICRO_SCALE),
    ];
    if let (Some(xv), Some(k0)) = (x_var.as_ref(), expr_small_int(sum_lower)) {
        let partial = build_partial_sum_expr(body, index_var, k0, k0 + PARTIAL_SUM_TERMS - 1);
        let curve = sample_curve(&partial, xv, (range_lo, range_hi), 96, &[], &[]);
        all_pts.extend(curve.iter().flat_map(|s| s.points.iter().copied()));
        segments.extend(curve);
    }
    let (x_min, x_max, y_min, y_max) = viewport_from_points(&all_pts, 2 * PLOT_MICRO_SCALE);
    let markers = build_endpoint_markers(
        series,
        interval,
        left_m,
        right_m,
        y_min,
        y_max,
        last_step,
        &mut segments,
    );
    Some(PlotDataDto {
        kind: PlotKindDto::Function,
        title: locale.pick(POWER_SERIES_TITLE).to_owned(),
        x_label: x_var.map_or_else(|| "x".to_owned(), |v| v.as_str().to_owned()),
        y_label: "S_N".to_owned(),
        x_min_micros: x_min,
        x_max_micros: x_max,
        y_min_micros: y_min,
        y_max_micros: y_max,
        equal_aspect: false,
        segments,
        shaded: Vec::new(),
        markers,
        vectors: Vec::new(),
        circles: Vec::new(),
        intervals: vec![PlotIntervalDto {
            left_micros: left_m,
            right_micros: right_m,
        }],
        param_slider: None,
    })
}

#[allow(clippy::too_many_arguments)]
fn build_endpoint_markers(
    series: &SeriesConvergence,
    interval: &math_core::ast::Interval,
    left_m: Option<i64>,
    right_m: Option<i64>,
    y_min: i64,
    y_max: i64,
    last_step: Option<u32>,
    segments: &mut Vec<PlotSegmentDto>,
) -> Vec<PlotMarkerDto> {
    let mut markers = Vec::new();
    push_endpoint_guides(
        left_m,
        interval.lower().endpoint(),
        interval.lower().is_inclusive(),
        y_min,
        y_max,
        last_step,
        segments,
        &mut markers,
    );
    if right_m != left_m || right_m.is_none() {
        push_endpoint_guides(
            right_m,
            interval.upper().endpoint(),
            interval.upper().is_inclusive(),
            y_min,
            y_max,
            last_step,
            segments,
            &mut markers,
        );
    }
    if markers.is_empty() {
        let radius_label = series
            .radius
            .as_ref()
            .map_or_else(|| "R = inf".to_owned(), |r| format!("R = {r}"));
        markers.push(PlotMarkerDto {
            x_micros: 0,
            y_micros: 0,
            label: radius_label,
            kind: PlotMarkerKindDto::Vertex,
            step_index: last_step,
            open: false,
        });
    }
    markers
}

fn finite_endpoint_micros(ep: &Endpoint) -> Option<Option<i64>> {
    match ep {
        Endpoint::NegInf | Endpoint::PosInf => Some(None),
        Endpoint::Finite(expr) => Some(Some(eval_const_micros(expr)?)),
        _ => None,
    }
}

fn compute_plot_range(left_m: Option<i64>, right_m: Option<i64>) -> (i64, i64) {
    match (left_m, right_m) {
        (Some(a), Some(b)) if b > a => {
            let pad = ((b - a) / 3).max(PLOT_MICRO_SCALE);
            (a.saturating_sub(pad), b.saturating_add(pad))
        }
        (Some(a), Some(_)) => (
            a.saturating_sub(2 * PLOT_MICRO_SCALE),
            a.saturating_add(2 * PLOT_MICRO_SCALE),
        ),
        _ => (-DEFAULT_HALF_SPAN, DEFAULT_HALF_SPAN),
    }
}

#[allow(clippy::too_many_arguments)]
fn push_endpoint_guides(
    coord: Option<i64>,
    endpoint: &Endpoint,
    inclusive: bool,
    y_min: i64,
    y_max: i64,
    last_step: Option<u32>,
    segments: &mut Vec<PlotSegmentDto>,
    markers: &mut Vec<PlotMarkerDto>,
) {
    let (Some(x_m), Endpoint::Finite(expr)) = (coord, endpoint) else {
        return;
    };
    segments.push(PlotSegmentDto {
        points: vec![PlotPointDto::new(x_m, y_min), PlotPointDto::new(x_m, y_max)],
        closed: false,
        style: PlotStrokeDto::Asymptote,
    });
    markers.push(PlotMarkerDto {
        x_micros: x_m,
        y_micros: 0,
        label: format!("{expr}"),
        kind: PlotMarkerKindDto::Intercept,
        step_index: last_step,
        open: !inclusive,
    });
}

fn build_partial_sum_expr(body: &Expr, index_var: &SymbolId, k0: i64, k1: i64) -> Expr {
    let mut terms = Vec::new();
    for k in k0..=k1 {
        terms.push(subst_sym(body, index_var, &Expr::int(k)));
    }
    Expr::add(terms)
}

fn expr_small_int(expr: &Expr) -> Option<i64> {
    let Expr::Int(v) = expr else {
        return None;
    };
    v.to_i64().filter(|&k| (0..=4).contains(&k))
}

fn find_free_var(expr: &Expr, bound: &SymbolId) -> Option<SymbolId> {
    match expr {
        Expr::Symbol(s) if s != bound => Some(s.clone()),
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(|x| find_free_var(x, bound))
        }
        Expr::Pow(a, b) => find_free_var(a, bound).or_else(|| find_free_var(b, bound)),
        _ => None,
    }
}

fn subst_sym(expr: &Expr, target: &SymbolId, value: &Expr) -> Expr {
    match expr {
        Expr::Symbol(sym) if sym == target => value.clone(),
        Expr::Add(terms) => Expr::add(terms.iter().map(|t| subst_sym(t, target, value)).collect()),
        Expr::Mul(factors) => Expr::mul(
            factors
                .iter()
                .map(|f| subst_sym(f, target, value))
                .collect(),
        ),
        Expr::Pow(base, exp) => Expr::pow(
            subst_sym(base, target, value),
            subst_sym(exp, target, value),
        ),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter().map(|a| subst_sym(a, target, value)).collect(),
        ),
        _ => expr.clone(),
    }
}
