//! 2D shaded-tail and singular-endpoint plots for improper integrals (`MethodId::IntegralImproper`).

use math_core::ast::{Answer, DivergenceKind, Expr, Report, Solution, SymbolId};
use math_core::num::fixed_eval;

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto, PlotPointDto,
    PlotSegmentDto, PlotStrokeDto,
};
use crate::plot_builder::{eval_const_micros, proved_last_step, viewport_from_points};
use crate::plot_sampling::{build_shaded_regions, sample_curve};

const IMPROPER_TITLE: [&str; 8] = [
    "Improper Integral",
    "Несобственный интеграл",
    "Integral impropia",
    "Intégrale impropre",
    "Uneigentliches Integral",
    "التكامل المعتل",
    "广义积分",
    "Integral imprópria",
];

const DIVERGES_LABEL: [&str; 8] = [
    "Diverges",
    "Расходится",
    "Diverge",
    "Diverge",
    "Divergiert",
    "يتباعد",
    "发散",
    "Diverge",
];

const TAIL_SPAN: i64 = 6 * PLOT_MICRO_SCALE;
const BOTH_HALF: i64 = 5 * PLOT_MICRO_SCALE;
const POLE_THRESHOLD: i64 = 18 * PLOT_MICRO_SCALE;

struct WindowSpec {
    shade_lo: i64,
    shade_hi: i64,
    curve_lo: i64,
    curve_hi: i64,
    poles: Vec<i64>,
    bound_markers: Vec<(i64, String, bool)>,
    has_infinite_tail: bool,
}

/// Builds a 2D visualization for 1-variable improper integrals with bounded shading windows.
#[must_use]
pub(crate) fn build_improper_integral_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let Expr::Integral {
        body,
        var,
        bounds: Some((lo_expr, hi_expr)),
    } = &solution.problem
    else {
        return None;
    };
    let var = var
        .clone()
        .or_else(|| solution.target_vars.first().cloned())
        .unwrap_or_else(|| SymbolId::new("x"));
    if body.free_symbols().iter().any(|s| s != &var) {
        return None;
    }
    let spec = resolve_window(body, &var, lo_expr, hi_expr)?;
    let segments = sample_curve(
        body,
        &var,
        (spec.curve_lo, spec.curve_hi),
        140,
        &[],
        &spec.poles,
    );
    if segments.is_empty() {
        return None;
    }
    let (shaded, mut markers) = build_shaded_regions(body, &var, spec.shade_lo, spec.shade_hi);
    let proved_step = proved_last_step(solution, report);
    append_markers(
        &mut markers,
        body,
        &var,
        &spec,
        &solution.answer,
        proved_step,
        locale,
    );
    Some(assemble_improper_plot(
        &var, segments, shaded, markers, &spec, locale,
    ))
}

fn append_markers(
    markers: &mut Vec<PlotMarkerDto>,
    body: &Expr,
    var: &SymbolId,
    spec: &WindowSpec,
    answer: &Answer,
    proved_step: Option<u32>,
    locale: LocaleDto,
) {
    for (x, label, open) in &spec.bound_markers {
        markers.push(PlotMarkerDto {
            x_micros: *x,
            y_micros: 0,
            label: label.clone(),
            kind: PlotMarkerKindDto::SplitZero,
            step_index: proved_step,
            open: *open,
        });
    }
    let result_x = spec.shade_lo.saturating_add(spec.shade_hi) / 2;
    let result_y = fixed_eval::eval(body, var, result_x)
        .ok()
        .filter(|v| v.abs() <= POLE_THRESHOLD)
        .unwrap_or(0);
    markers.push(PlotMarkerDto {
        x_micros: result_x,
        y_micros: result_y,
        label: answer_marker_label(answer, locale),
        kind: PlotMarkerKindDto::Vertex,
        step_index: proved_step,
        open: false,
    });
}

fn assemble_improper_plot(
    var: &SymbolId,
    mut segments: Vec<PlotSegmentDto>,
    shaded: Vec<crate::dto_plot::PlotShadedRegionDto>,
    markers: Vec<PlotMarkerDto>,
    spec: &WindowSpec,
    locale: LocaleDto,
) -> PlotDataDto {
    let mut all_pts: Vec<PlotPointDto> = segments
        .iter()
        .flat_map(|s| s.points.iter().copied())
        .collect();
    all_pts.extend(
        markers
            .iter()
            .map(|m| PlotPointDto::new(m.x_micros, m.y_micros)),
    );
    let (x_min, x_max, y_min, y_max) = viewport_from_points(&all_pts, 2 * PLOT_MICRO_SCALE);
    append_guides(&mut segments, spec, (x_min, x_max, y_min, y_max));
    PlotDataDto {
        kind: PlotKindDto::DefiniteArea,
        title: locale.pick(IMPROPER_TITLE).to_owned(),
        x_label: var.as_str().to_owned(),
        y_label: "y".to_owned(),
        x_min_micros: x_min,
        x_max_micros: x_max,
        y_min_micros: y_min,
        y_max_micros: y_max,
        equal_aspect: false,
        segments,
        shaded,
        markers,
        vectors: Vec::new(),
        circles: Vec::new(),
        intervals: Vec::new(),
        param_slider: None,
    }
}

fn resolve_window(
    body: &Expr,
    var: &SymbolId,
    lo_expr: &Expr,
    hi_expr: &Expr,
) -> Option<WindowSpec> {
    let lo_inf = lo_expr.is_neg_infinity();
    let hi_inf = hi_expr.is_pos_infinity();
    match (lo_inf, hi_inf) {
        (true, true) => Some(WindowSpec {
            shade_lo: -BOTH_HALF,
            shade_hi: BOTH_HALF,
            curve_lo: -BOTH_HALF - PLOT_MICRO_SCALE,
            curve_hi: BOTH_HALF + PLOT_MICRO_SCALE,
            poles: Vec::new(),
            bound_markers: Vec::new(),
            has_infinite_tail: true,
        }),
        (false, true) => {
            let a = eval_const_micros(lo_expr)?;
            let sing = is_singular(body, var, a);
            let eps = PLOT_MICRO_SCALE / 20;
            let poles = if sing { vec![a] } else { Vec::new() };
            Some(WindowSpec {
                shade_lo: if sing { a.saturating_add(eps) } else { a },
                shade_hi: a.saturating_add(TAIL_SPAN),
                curve_lo: a.saturating_sub(PLOT_MICRO_SCALE),
                curve_hi: a.saturating_add(TAIL_SPAN + PLOT_MICRO_SCALE),
                poles,
                bound_markers: vec![(a, format!("a={lo_expr}"), sing)],
                has_infinite_tail: true,
            })
        }
        (true, false) => {
            let b = eval_const_micros(hi_expr)?;
            let sing = is_singular(body, var, b);
            let eps = PLOT_MICRO_SCALE / 20;
            let poles = if sing { vec![b] } else { Vec::new() };
            Some(WindowSpec {
                shade_lo: b.saturating_sub(TAIL_SPAN),
                shade_hi: if sing { b.saturating_sub(eps) } else { b },
                curve_lo: b.saturating_sub(TAIL_SPAN + PLOT_MICRO_SCALE),
                curve_hi: b.saturating_add(PLOT_MICRO_SCALE),
                poles,
                bound_markers: vec![(b, format!("b={hi_expr}"), sing)],
                has_infinite_tail: true,
            })
        }
        (false, false) => finite_singular_window(body, var, lo_expr, hi_expr),
    }
}

fn finite_singular_window(
    body: &Expr,
    var: &SymbolId,
    lo_expr: &Expr,
    hi_expr: &Expr,
) -> Option<WindowSpec> {
    let lo = eval_const_micros(lo_expr)?;
    let hi = eval_const_micros(hi_expr)?;
    let (a, b) = if lo < hi { (lo, hi) } else { (hi, lo) };
    let span = b.saturating_sub(a);
    if span <= PLOT_MICRO_SCALE / 20 {
        return None;
    }
    let eps = (span / 40).max(PLOT_MICRO_SCALE / 100);
    let sing_a = is_singular(body, var, a);
    let sing_b = is_singular(body, var, b);
    let mut poles = Vec::new();
    if sing_a {
        poles.push(a);
    }
    if sing_b {
        poles.push(b);
    }
    let pad = (span / 3).max(PLOT_MICRO_SCALE);
    Some(WindowSpec {
        shade_lo: if sing_a { a.saturating_add(eps) } else { a },
        shade_hi: if sing_b { b.saturating_sub(eps) } else { b },
        curve_lo: a.saturating_sub(pad),
        curve_hi: b.saturating_add(pad),
        poles,
        bound_markers: vec![
            (a, format!("a={lo_expr}"), sing_a),
            (b, format!("b={hi_expr}"), sing_b),
        ],
        has_infinite_tail: false,
    })
}

fn is_singular(body: &Expr, var: &SymbolId, x: i64) -> bool {
    fixed_eval::eval(body, var, x)
        .map(|y| y.abs() > POLE_THRESHOLD)
        .unwrap_or(true)
}

fn append_guides(
    segments: &mut Vec<PlotSegmentDto>,
    spec: &WindowSpec,
    viewport: (i64, i64, i64, i64),
) {
    let (x_min, x_max, y_min, y_max) = viewport;
    for &pole in &spec.poles {
        segments.push(PlotSegmentDto {
            points: vec![
                PlotPointDto::new(pole, y_min),
                PlotPointDto::new(pole, y_max),
            ],
            closed: false,
            style: PlotStrokeDto::Asymptote,
        });
    }
    if spec.has_infinite_tail {
        segments.push(PlotSegmentDto {
            points: vec![PlotPointDto::new(x_min, 0), PlotPointDto::new(x_max, 0)],
            closed: false,
            style: PlotStrokeDto::Guide,
        });
    }
}

fn answer_marker_label(answer: &Answer, locale: LocaleDto) -> String {
    match answer {
        Answer::Expr(val) => format!("∫ = {val}"),
        Answer::Diverges { kind } => {
            let suffix = match kind {
                DivergenceKind::PosInfinity => " (+∞)",
                DivergenceKind::NegInfinity => " (−∞)",
                _ => "",
            };
            format!("{}{suffix}", locale.pick(DIVERGES_LABEL))
        }
        _ => locale.pick(IMPROPER_TITLE).to_owned(),
    }
}
