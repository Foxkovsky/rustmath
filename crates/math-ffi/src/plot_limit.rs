//! 2D convergence and asymptote plots for single-variable limits (`lim_{x -> x0} f(x)`).

use math_core::ast::{
    Answer, DivergenceKind, Expr, LimitDir, MathConst, Report, Solution, SymbolId,
};
use math_core::num::fixed_eval;

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto, PlotPointDto,
    PlotSegmentDto, PlotStrokeDto,
};
use crate::plot_builder::{eval_const_micros, proved_last_step, viewport_from_points};
use crate::plot_sampling::sample_curve;

const LIMIT_TITLE: [&str; 8] = [
    "Limit Behavior",
    "Поведение предела",
    "Comportamiento del límite",
    "Comportement de la limite",
    "Grenzwertverhalten",
    "سلوك النهاية",
    "极限趋势",
    "Comportamento do limite",
];

/// Builds a 2D visualization for a verified single-variable limit with holes or asymptotes.
#[must_use]
pub(crate) fn build_limit_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let Expr::Limit {
        body,
        var,
        point,
        dir,
    } = &solution.problem
    else {
        return None;
    };
    let var = resolve_limit_var(var.as_ref(), body, &solution.target_vars)?;
    if body.free_symbols().iter().any(|sym| sym != &var) {
        return None;
    }
    let last_step = proved_last_step(solution, report);
    match &solution.answer {
        Answer::Expr(limit_expr) => {
            if let Some(inf_sign) = classify_infinity(point) {
                return build_limit_at_infinity(
                    body, &var, inf_sign, limit_expr, last_step, locale,
                );
            }
            let x0 = eval_const_micros(point)?;
            if let Some(limit_y) = eval_const_micros(limit_expr) {
                return build_finite_limit_plot(
                    body, &var, *dir, x0, limit_y, limit_expr, last_step, locale,
                );
            }
            if let Some(sign) = classify_infinity(limit_expr) {
                let sym = if sign > 0 { "+∞" } else { "−∞" };
                return build_vertical_pole_limit(
                    body, &var, *dir, x0, point, sym, last_step, locale,
                );
            }
            None
        }
        Answer::Diverges { kind } => {
            let x0 = eval_const_micros(point)?;
            let tag = match kind {
                DivergenceKind::PosInfinity => "+∞",
                DivergenceKind::NegInfinity => "−∞",
                DivergenceKind::DoesNotExist | _ => "∄",
            };
            build_vertical_pole_limit(body, &var, *dir, x0, point, tag, last_step, locale)
        }
        _ => None,
    }
}

fn resolve_limit_var(
    explicit: Option<&SymbolId>,
    body: &Expr,
    targets: &[SymbolId],
) -> Option<SymbolId> {
    if let Some(v) = explicit {
        return Some(v.clone());
    }
    if targets.len() == 1 {
        return Some(targets[0].clone());
    }
    let free = body.free_symbols();
    if free.len() == 1 {
        free.into_iter().next()
    } else {
        None
    }
}

#[allow(clippy::too_many_arguments)]
fn build_finite_limit_plot(
    body: &Expr,
    var: &SymbolId,
    dir: LimitDir,
    x0: i64,
    limit_y: i64,
    limit_expr: &Expr,
    last_step: Option<u32>,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let range = finite_limit_range(x0, dir);
    let mut segments = sample_curve(body, var, range, 128, &[], &[x0]);
    if segments.is_empty() {
        return None;
    }
    let is_hole = fixed_eval::eval(body, var, x0).is_err();
    let mut pts: Vec<PlotPointDto> = segments
        .iter()
        .flat_map(|s| s.points.iter().copied())
        .collect();
    pts.push(PlotPointDto::new(x0, limit_y));
    let bounds = viewport_from_points(&pts, 4 * PLOT_MICRO_SCALE);
    segments.push(PlotSegmentDto {
        points: vec![
            PlotPointDto::new(bounds.0, limit_y),
            PlotPointDto::new(bounds.1, limit_y),
        ],
        closed: false,
        style: PlotStrokeDto::Asymptote,
    });
    segments.push(PlotSegmentDto {
        points: vec![
            PlotPointDto::new(x0, bounds.2),
            PlotPointDto::new(x0, bounds.3),
        ],
        closed: false,
        style: PlotStrokeDto::Guide,
    });
    let markers = vec![PlotMarkerDto {
        x_micros: x0,
        y_micros: limit_y,
        label: format!("lim = {limit_expr}"),
        kind: PlotMarkerKindDto::Vertex,
        step_index: last_step,
        open: is_hole,
    }];
    Some(assemble_limit_plot(var, bounds, segments, markers, locale))
}

#[allow(clippy::too_many_arguments)]
fn build_vertical_pole_limit(
    body: &Expr,
    var: &SymbolId,
    dir: LimitDir,
    x0: i64,
    point: &Expr,
    div_tag: &str,
    last_step: Option<u32>,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let range = finite_limit_range(x0, dir);
    let mut segments = sample_curve(body, var, range, 128, &[], &[x0]);
    if segments.is_empty() {
        return None;
    }
    let mut pts: Vec<PlotPointDto> = segments
        .iter()
        .flat_map(|s| s.points.iter().copied())
        .collect();
    pts.push(PlotPointDto::new(x0, 0));
    let bounds = viewport_from_points(&pts, 4 * PLOT_MICRO_SCALE);
    segments.push(PlotSegmentDto {
        points: vec![
            PlotPointDto::new(x0, bounds.2),
            PlotPointDto::new(x0, bounds.3),
        ],
        closed: false,
        style: PlotStrokeDto::Asymptote,
    });
    let markers = vec![PlotMarkerDto {
        x_micros: x0,
        y_micros: 0,
        label: format!("{var} = {point} → {div_tag}"),
        kind: PlotMarkerKindDto::Intercept,
        step_index: last_step,
        open: true,
    }];
    Some(assemble_limit_plot(var, bounds, segments, markers, locale))
}

fn build_limit_at_infinity(
    body: &Expr,
    var: &SymbolId,
    inf_sign: i8,
    limit_expr: &Expr,
    last_step: Option<u32>,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let limit_y = eval_const_micros(limit_expr)?;
    let (range, marker_x) = if inf_sign > 0 {
        ((0, 12 * PLOT_MICRO_SCALE), 10 * PLOT_MICRO_SCALE)
    } else {
        ((-12 * PLOT_MICRO_SCALE, 0), -10 * PLOT_MICRO_SCALE)
    };
    let mut segments = sample_curve(body, var, range, 120, &[], &[]);
    if segments.is_empty() {
        return None;
    }
    let mut pts: Vec<PlotPointDto> = segments
        .iter()
        .flat_map(|s| s.points.iter().copied())
        .collect();
    pts.push(PlotPointDto::new(marker_x, limit_y));
    let bounds = viewport_from_points(&pts, 4 * PLOT_MICRO_SCALE);
    segments.push(PlotSegmentDto {
        points: vec![
            PlotPointDto::new(bounds.0, limit_y),
            PlotPointDto::new(bounds.1, limit_y),
        ],
        closed: false,
        style: PlotStrokeDto::Asymptote,
    });
    let markers = vec![PlotMarkerDto {
        x_micros: marker_x,
        y_micros: limit_y,
        label: format!("lim = {limit_expr}"),
        kind: PlotMarkerKindDto::Vertex,
        step_index: last_step,
        open: false,
    }];
    Some(assemble_limit_plot(var, bounds, segments, markers, locale))
}

fn assemble_limit_plot(
    var: &SymbolId,
    bounds: (i64, i64, i64, i64),
    segments: Vec<PlotSegmentDto>,
    markers: Vec<PlotMarkerDto>,
    locale: LocaleDto,
) -> PlotDataDto {
    PlotDataDto {
        kind: PlotKindDto::Function,
        title: locale.pick(LIMIT_TITLE).to_owned(),
        x_label: var.as_str().to_owned(),
        y_label: "y".to_owned(),
        x_min_micros: bounds.0,
        x_max_micros: bounds.1,
        y_min_micros: bounds.2,
        y_max_micros: bounds.3,
        equal_aspect: false,
        segments,
        shaded: Vec::new(),
        markers,
        vectors: Vec::new(),
        circles: Vec::new(),
        intervals: Vec::new(),
        param_slider: None,
    }
}

fn finite_limit_range(x0: i64, dir: LimitDir) -> (i64, i64) {
    let span = 4 * PLOT_MICRO_SCALE;
    match dir {
        LimitDir::Left => (x0.saturating_sub(span), x0),
        LimitDir::Right => (x0, x0.saturating_add(span)),
        LimitDir::Both | _ => (x0.saturating_sub(span), x0.saturating_add(span)),
    }
}

fn classify_infinity(expr: &Expr) -> Option<i8> {
    match expr {
        Expr::Const(MathConst::Infinity) => Some(1),
        Expr::Mul(items) if items.len() == 2 => match (&items[0], &items[1]) {
            (Expr::Int(n), Expr::Const(MathConst::Infinity))
            | (Expr::Const(MathConst::Infinity), Expr::Int(n))
                if n.to_i64() == Some(-1) =>
            {
                Some(-1)
            }
            _ => None,
        },
        _ => None,
    }
}
