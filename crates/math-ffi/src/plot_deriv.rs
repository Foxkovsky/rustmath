//! 2D function-and-derivative plots with an interactive movable tangent-line slider.

use math_core::ast::{Answer, Expr, Report, Solution, SymbolId};
use math_core::num::fixed_eval;

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto,
    PlotParamSliderDto, PlotParamSnapshotDto, PlotPointDto, PlotSegmentDto, PlotStrokeDto,
};
use crate::plot_builder::{
    MAX_ABS_COORD, from_micros, proved_last_step, to_micros, viewport_from_points,
};
use crate::plot_sampling::sample_curve;

const DERIV_TITLE: [&str; 8] = [
    "Function, Derivative & Tangent",
    "Функция, производная и касательная",
    "Función, derivada y tangente",
    "Fonction, dérivée et tangente",
    "Funktion, Ableitung und Tangente",
    "الدالة والمشتقة والمماس",
    "函数、导数与切线",
    "Função, derivada e tangente",
];

const TANGENT_FLAT: [&str; 8] = [
    "Horizontal tangent (f' = 0)",
    "Горизонтальная касательная (f' = 0)",
    "Tangente horizontal (f' = 0)",
    "Tangente horizontale (f' = 0)",
    "Waagerechte Tangente (f' = 0)",
    "مماس أفقي (f' = 0)",
    "水平切线 (f' = 0)",
    "Tangente horizontal (f' = 0)",
];

const TANGENT_INC: [&str; 8] = [
    "Increasing (f' > 0)",
    "Возрастает (f' > 0)",
    "Creciente (f' > 0)",
    "Croissante (f' > 0)",
    "Steigend (f' > 0)",
    "متزايدة (f' > 0)",
    "递增 (f' > 0)",
    "Crescente (f' > 0)",
];

const TANGENT_DEC: [&str; 8] = [
    "Decreasing (f' < 0)",
    "Убывает (f' < 0)",
    "Decreciente (f' < 0)",
    "Décroissante (f' < 0)",
    "Fallend (f' < 0)",
    "متناقصة (f' < 0)",
    "递减 (f' < 0)",
    "Decrescente (f' < 0)",
];

/// Builds a 2D graph showing `f(x)`, proved `f'(x)`, and a movable tangent line at `x0`.
#[must_use]
pub(crate) fn build_derivative_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let Expr::Deriv {
        body,
        var,
        order: 1,
    } = &solution.problem
    else {
        return None;
    };
    let Answer::Expr(deriv_expr) = &solution.answer else {
        return None;
    };
    if matches!(body.as_ref(), Expr::Rel(..)) {
        return None;
    }
    let var = resolve_deriv_var(var.as_ref(), body, &solution.target_vars)?;
    if body.free_symbols().iter().any(|s| s != &var)
        || deriv_expr.free_symbols().iter().any(|s| s != &var)
    {
        return None;
    }
    let range = (-4 * PLOT_MICRO_SCALE, 4 * PLOT_MICRO_SCALE);
    let f_segs = sample_curve(body, &var, range, 120, &[], &[]);
    let df_segs = recolor_secondary(sample_curve(deriv_expr, &var, range, 120, &[], &[]));
    if f_segs.is_empty() || df_segs.is_empty() {
        return None;
    }
    let mut base_segments = f_segs;
    base_segments.extend(df_segs);
    let last_step = proved_last_step(solution, report);
    let snapshots =
        build_tangent_snapshots(body, deriv_expr, &var, &base_segments, last_step, locale);
    assemble_deriv_plot(&var, &base_segments, snapshots, locale)
}

fn assemble_deriv_plot(
    var: &SymbolId,
    base_segments: &[PlotSegmentDto],
    snapshots: Vec<PlotParamSnapshotDto>,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let default_idx = snapshots
        .iter()
        .position(|s| s.param_value_label.ends_with("= 1"))
        .unwrap_or(snapshots.len() / 2);
    let default_snap = snapshots.get(default_idx)?;
    let mut pts: Vec<PlotPointDto> = base_segments
        .iter()
        .flat_map(|s| s.points.iter().copied())
        .collect();
    for snap in &snapshots {
        pts.extend(
            snap.markers
                .iter()
                .map(|m| PlotPointDto::new(m.x_micros, m.y_micros)),
        );
    }
    let (x_min, x_max, y_min, y_max) = viewport_from_points(&pts, 4 * PLOT_MICRO_SCALE);
    let segments = default_snap.segments.clone();
    let markers = default_snap.markers.clone();
    Some(PlotDataDto {
        kind: PlotKindDto::Function,
        title: locale.pick(DERIV_TITLE).to_owned(),
        x_label: var.as_str().to_owned(),
        y_label: "y".to_owned(),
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
        intervals: Vec::new(),
        param_slider: Some(PlotParamSliderDto {
            param_name: "x₀".to_owned(),
            default_index: u32::try_from(default_idx).ok()?,
            snapshots,
        }),
    })
}

fn build_tangent_snapshots(
    body: &Expr,
    deriv_expr: &Expr,
    var: &SymbolId,
    base_segments: &[PlotSegmentDto],
    last_step: Option<u32>,
    locale: LocaleDto,
) -> Vec<PlotParamSnapshotDto> {
    let mut out = Vec::new();
    for x_int in [-2_i64, -1, 0, 1, 2] {
        let x0 = x_int * PLOT_MICRO_SCALE;
        let Ok(y0) = fixed_eval::eval(body, var, x0) else {
            continue;
        };
        let Ok(slope) = fixed_eval::eval(deriv_expr, var, x0) else {
            continue;
        };
        if y0.abs() > MAX_ABS_COORD || slope.abs() > MAX_ABS_COORD {
            continue;
        }
        let Some(tangent_seg) = tangent_segment(x0, y0, slope) else {
            continue;
        };
        let mut segs = base_segments.to_vec();
        segs.push(tangent_seg);
        let markers = vec![
            PlotMarkerDto {
                x_micros: x0,
                y_micros: y0,
                label: format!("f({x_int})"),
                kind: PlotMarkerKindDto::Vertex,
                step_index: last_step,
                open: false,
            },
            PlotMarkerDto {
                x_micros: x0,
                y_micros: slope,
                label: format!("f'({x_int})"),
                kind: PlotMarkerKindDto::Intercept,
                step_index: last_step,
                open: false,
            },
        ];
        let critical = slope == 0;
        let regime = if critical {
            TANGENT_FLAT
        } else if slope > 0 {
            TANGENT_INC
        } else {
            TANGENT_DEC
        };
        out.push(PlotParamSnapshotDto {
            param_value_label: format!("x₀ = {x_int}"),
            regime_label: locale.pick(regime).to_owned(),
            segments: segs,
            markers,
            shaded: None,
            critical,
        });
    }
    out
}

fn tangent_segment(x0: i64, y0: i64, slope: i64) -> Option<PlotSegmentDto> {
    let half_dx = 1.4_f64;
    let m = from_micros(slope);
    let dy = m * half_dx;
    let x_lo = x0.saturating_sub(to_micros(half_dx)?);
    let x_hi = x0.saturating_add(to_micros(half_dx)?);
    let y_lo = to_micros(from_micros(y0) - dy)?;
    let y_hi = to_micros(from_micros(y0) + dy)?;
    Some(PlotSegmentDto {
        points: vec![PlotPointDto::new(x_lo, y_lo), PlotPointDto::new(x_hi, y_hi)],
        closed: false,
        style: PlotStrokeDto::Directrix,
    })
}

fn recolor_secondary(mut segments: Vec<PlotSegmentDto>) -> Vec<PlotSegmentDto> {
    for seg in &mut segments {
        seg.style = PlotStrokeDto::Secondary;
    }
    segments
}

const HIGHER_TITLE: [&str; 8] = [
    "Function & Higher Derivative",
    "Функция и производная высшего порядка",
    "Función y derivada superior",
    "Fonction et dérivée supérieure",
    "Funktion und höhere Ableitung",
    "الدالة والمشتقة العليا",
    "函数与高阶导数",
    "Função e derivada superior",
];

const CONCAVE_UP: [&str; 8] = [
    "Concave up (f'' > 0)",
    "Вогнута вверх (f'' > 0)",
    "Cóncava hacia arriba (f'' > 0)",
    "Convexe (f'' > 0)",
    "Linkskrümmung (f'' > 0)",
    "مقعرة لأعلى (f'' > 0)",
    "上凹 (f'' > 0)",
    "Côncava para cima (f'' > 0)",
];

const CONCAVE_DOWN: [&str; 8] = [
    "Concave down (f'' < 0)",
    "Выпукла вверх (f'' < 0)",
    "Cóncava hacia abajo (f'' < 0)",
    "Concave (f'' < 0)",
    "Rechtskrümmung (f'' < 0)",
    "مقعرة لأسفل (f'' < 0)",
    "下凹 (f'' < 0)",
    "Côncava para baixo (f'' < 0)",
];

const INFLECTION_CAND: [&str; 8] = [
    "Inflection point (f'' = 0)",
    "Точка перегиба (f'' = 0)",
    "Punto de inflexión (f'' = 0)",
    "Point d'inflexion (f'' = 0)",
    "Wendepunkt (f'' = 0)",
    "نقطة انعطاف (f'' = 0)",
    "拐点 (f'' = 0)",
    "Ponto de inflexão (f'' = 0)",
];

/// Builds a 2D graph showing `f(x)` and proved `f^(n)(x)` (`order >= 2`), with a concavity slider for `order == 2`.
#[must_use]
pub(crate) fn build_higher_deriv_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let Expr::Deriv { body, var, order } = &solution.problem else {
        return None;
    };
    if *order < 2 || matches!(body.as_ref(), Expr::Rel(..)) {
        return None;
    }
    let Answer::Expr(deriv_expr) = &solution.answer else {
        return None;
    };
    let var = resolve_deriv_var(var.as_ref(), body, &solution.target_vars)?;
    if body.free_symbols().iter().any(|s| s != &var)
        || deriv_expr.free_symbols().iter().any(|s| s != &var)
    {
        return None;
    }
    let range = (-4 * PLOT_MICRO_SCALE, 4 * PLOT_MICRO_SCALE);
    let mut base_segments = sample_curve(body, &var, range, 120, &[], &[]);
    let df_segs = recolor_secondary(sample_curve(deriv_expr, &var, range, 120, &[], &[]));
    if base_segments.is_empty() || df_segs.is_empty() {
        return None;
    }
    base_segments.extend(df_segs);
    let last_step = proved_last_step(solution, report);
    if *order == 2 {
        let snapshots =
            build_concavity_snapshots(body, deriv_expr, &var, &base_segments, last_step, locale);
        return assemble_higher_slider_plot(&var, &base_segments, snapshots, locale);
    }
    assemble_higher_static_plot(&var, deriv_expr, base_segments, last_step, locale)
}

fn build_concavity_snapshots(
    body: &Expr,
    d2_expr: &Expr,
    var: &SymbolId,
    base_segments: &[PlotSegmentDto],
    last_step: Option<u32>,
    locale: LocaleDto,
) -> Vec<PlotParamSnapshotDto> {
    let mut out = Vec::new();
    for x_int in [-2_i64, -1, 0, 1, 2] {
        let x0 = x_int * PLOT_MICRO_SCALE;
        let Ok(y0) = fixed_eval::eval(body, var, x0) else {
            continue;
        };
        let Ok(curv) = fixed_eval::eval(d2_expr, var, x0) else {
            continue;
        };
        if y0.abs() > MAX_ABS_COORD || curv.abs() > MAX_ABS_COORD {
            continue;
        }
        let critical = curv == 0;
        let (regime, kind) = if critical {
            (INFLECTION_CAND, PlotMarkerKindDto::Inflection)
        } else if curv > 0 {
            (CONCAVE_UP, PlotMarkerKindDto::Vertex)
        } else {
            (CONCAVE_DOWN, PlotMarkerKindDto::Vertex)
        };
        let markers = vec![
            PlotMarkerDto {
                x_micros: x0,
                y_micros: y0,
                label: format!("f({x_int})"),
                kind,
                step_index: last_step,
                open: false,
            },
            PlotMarkerDto {
                x_micros: x0,
                y_micros: curv,
                label: format!("f''({x_int})"),
                kind: PlotMarkerKindDto::Intercept,
                step_index: last_step,
                open: false,
            },
        ];
        out.push(PlotParamSnapshotDto {
            param_value_label: format!("x₀ = {x_int}"),
            regime_label: locale.pick(regime).to_owned(),
            segments: base_segments.to_vec(),
            markers,
            shaded: None,
            critical,
        });
    }
    out
}

fn assemble_higher_slider_plot(
    var: &SymbolId,
    base_segments: &[PlotSegmentDto],
    snapshots: Vec<PlotParamSnapshotDto>,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let default_idx = snapshots
        .iter()
        .position(|s| s.critical)
        .unwrap_or(snapshots.len() / 2);
    let default_snap = snapshots.get(default_idx)?;
    let pts: Vec<PlotPointDto> = base_segments
        .iter()
        .flat_map(|s| s.points.iter().copied())
        .collect();
    let (x_min, x_max, y_min, y_max) = viewport_from_points(&pts, 4 * PLOT_MICRO_SCALE);
    Some(PlotDataDto {
        kind: PlotKindDto::Function,
        title: locale.pick(HIGHER_TITLE).to_owned(),
        x_label: var.as_str().to_owned(),
        y_label: "y".to_owned(),
        x_min_micros: x_min,
        x_max_micros: x_max,
        y_min_micros: y_min,
        y_max_micros: y_max,
        equal_aspect: false,
        segments: default_snap.segments.clone(),
        shaded: Vec::new(),
        markers: default_snap.markers.clone(),
        vectors: Vec::new(),
        circles: Vec::new(),
        intervals: Vec::new(),
        param_slider: Some(PlotParamSliderDto {
            param_name: "x₀".to_owned(),
            default_index: u32::try_from(default_idx).ok()?,
            snapshots,
        }),
    })
}

fn assemble_higher_static_plot(
    var: &SymbolId,
    deriv_expr: &Expr,
    segments: Vec<PlotSegmentDto>,
    last_step: Option<u32>,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let pts: Vec<PlotPointDto> = segments
        .iter()
        .flat_map(|s| s.points.iter().copied())
        .collect();
    let (x_min, x_max, y_min, y_max) = viewport_from_points(&pts, 4 * PLOT_MICRO_SCALE);
    let y0 = fixed_eval::eval(deriv_expr, var, 0)
        .ok()
        .filter(|v| v.abs() <= MAX_ABS_COORD)
        .unwrap_or(0);
    let markers = vec![PlotMarkerDto {
        x_micros: 0,
        y_micros: y0,
        label: format!("{deriv_expr}"),
        kind: PlotMarkerKindDto::Vertex,
        step_index: last_step,
        open: false,
    }];
    Some(PlotDataDto {
        kind: PlotKindDto::Function,
        title: locale.pick(HIGHER_TITLE).to_owned(),
        x_label: var.as_str().to_owned(),
        y_label: "y".to_owned(),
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
        intervals: Vec::new(),
        param_slider: None,
    })
}

fn resolve_deriv_var(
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
