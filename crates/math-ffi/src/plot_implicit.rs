//! 2D implicit-curve contour plots (`F(x, y) = G(x, y)`) with proved tangent slope for `dy/dx`.

use std::collections::BTreeSet;

use math_core::ast::{Answer, Expr, RelOp, Report, Solution, SymbolId};

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto, PlotPointDto,
    PlotSegmentDto, PlotStrokeDto,
};
use crate::plot_builder::{from_micros, proved_last_step, to_micros, viewport_from_points};
use crate::plot_contours::build_zero_level_curve;
use crate::plot_ode_field::eval_xy;

const IMPLICIT_TITLE: [&str; 8] = [
    "Implicit Curve & Slope",
    "Неявная кривая и наклон",
    "Curva implícita y pendiente",
    "Courbe implicite et pente",
    "Implizite Kurve und Steigung",
    "المنحنى الضمني والميل",
    "隐函数曲线与斜率",
    "Curva implícita e inclinação",
];

/// Builds a 2D zero-level curve `lhs(x, y) - rhs(x, y) = 0` with a proved tangent guide.
#[must_use]
pub(crate) fn build_implicit_deriv_plot(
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
    let Expr::Rel(RelOp::Eq, lhs, rhs) = body.as_ref() else {
        return None;
    };
    let Answer::Expr(slope_expr) = &solution.answer else {
        return None;
    };
    let (x_var, y_var) = resolve_pair(var.as_ref(), &solution.target_vars, lhs, rhs, slope_expr)?;
    let scalar = Expr::add(vec![
        lhs.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), rhs.as_ref().clone()]),
    ]);
    let mut segments = pick_curve(&scalar, &x_var, &y_var)?;
    let mut all_pts: Vec<PlotPointDto> = segments
        .iter()
        .flat_map(|s| s.points.iter().copied())
        .collect();
    let last_step = proved_last_step(solution, report);
    let label = format!("d{}/d{} = {slope_expr}", y_var.as_str(), x_var.as_str());
    let (tangent_seg, marker) =
        build_tangent_overlay(&segments, slope_expr, &x_var, &y_var, label, last_step);
    if let Some(seg) = tangent_seg {
        all_pts.extend(seg.points.iter().copied());
        segments.push(seg);
    }
    let mut markers = Vec::new();
    if let Some(m) = marker {
        all_pts.push(PlotPointDto::new(m.x_micros, m.y_micros));
        markers.push(m);
    }
    let (x_min, x_max, y_min, y_max) = viewport_from_points(&all_pts, 4 * PLOT_MICRO_SCALE);
    Some(PlotDataDto {
        kind: PlotKindDto::Function,
        title: locale.pick(IMPLICIT_TITLE).to_owned(),
        x_label: x_var.as_str().to_owned(),
        y_label: y_var.as_str().to_owned(),
        x_min_micros: x_min,
        x_max_micros: x_max,
        y_min_micros: y_min,
        y_max_micros: y_max,
        equal_aspect: true,
        segments,
        shaded: Vec::new(),
        markers,
        vectors: Vec::new(),
        circles: Vec::new(),
        intervals: Vec::new(),
        param_slider: None,
    })
}

fn resolve_pair(
    explicit: Option<&SymbolId>,
    targets: &[SymbolId],
    lhs: &Expr,
    rhs: &Expr,
    slope: &Expr,
) -> Option<(SymbolId, SymbolId)> {
    let x_var = explicit.or_else(|| targets.first())?.clone();
    let mut syms: BTreeSet<SymbolId> = BTreeSet::new();
    syms.extend(lhs.free_symbols());
    syms.extend(rhs.free_symbols());
    syms.extend(slope.free_symbols());
    syms.remove(&x_var);
    if syms.len() != 1 {
        return None;
    }
    let y_var = syms.into_iter().next()?;
    Some((x_var, y_var))
}

fn pick_curve(scalar: &Expr, x_var: &SymbolId, y_var: &SymbolId) -> Option<Vec<PlotSegmentDto>> {
    for bound in [6 * PLOT_MICRO_SCALE, 12 * PLOT_MICRO_SCALE] {
        let segs = build_zero_level_curve(scalar, x_var, y_var, bound, PlotStrokeDto::Primary);
        if segs.len() >= 4 {
            return Some(segs);
        }
    }
    None
}

fn build_tangent_overlay(
    segments: &[PlotSegmentDto],
    slope_expr: &Expr,
    x_var: &SymbolId,
    y_var: &SymbolId,
    label: String,
    step_index: Option<u32>,
) -> (Option<PlotSegmentDto>, Option<PlotMarkerDto>) {
    let candidates = collect_sample_points(segments);
    let chosen = candidates
        .iter()
        .copied()
        .filter(|p| p.x_micros > 0 && p.y_micros > 0)
        .chain(candidates.iter().copied())
        .find_map(|pt| {
            let m_micros = eval_xy(slope_expr, x_var, pt.x_micros, y_var, pt.y_micros)?;
            let m = from_micros(m_micros);
            (m.is_finite() && m.abs() <= 8.0).then_some((pt, m))
        });
    if let Some((pt, m)) = chosen {
        let seg = tangent_segment(pt, m);
        let marker = PlotMarkerDto {
            x_micros: pt.x_micros,
            y_micros: pt.y_micros,
            label,
            kind: PlotMarkerKindDto::Vertex,
            step_index,
            open: false,
        };
        return (seg, Some(marker));
    }
    let fallback = candidates.first().map(|pt| PlotMarkerDto {
        x_micros: pt.x_micros,
        y_micros: pt.y_micros,
        label,
        kind: PlotMarkerKindDto::Vertex,
        step_index,
        open: false,
    });
    (None, fallback)
}

fn collect_sample_points(segments: &[PlotSegmentDto]) -> Vec<PlotPointDto> {
    segments
        .iter()
        .filter_map(|seg| {
            let a = seg.points.first()?;
            let b = seg.points.last()?;
            Some(PlotPointDto::new(
                a.x_micros.saturating_add(b.x_micros) / 2,
                a.y_micros.saturating_add(b.y_micros) / 2,
            ))
        })
        .collect()
}

fn tangent_segment(pt: PlotPointDto, slope: f64) -> Option<PlotSegmentDto> {
    let norm = (1.0 + slope * slope).sqrt();
    let dx = 1.4 / norm;
    let dy = slope * dx;
    let cx = from_micros(pt.x_micros);
    let cy = from_micros(pt.y_micros);
    let p0 = PlotPointDto::new(to_micros(cx - dx)?, to_micros(cy - dy)?);
    let p1 = PlotPointDto::new(to_micros(cx + dx)?, to_micros(cy + dy)?);
    Some(PlotSegmentDto {
        points: vec![p0, p1],
        closed: false,
        style: PlotStrokeDto::Secondary,
    })
}
