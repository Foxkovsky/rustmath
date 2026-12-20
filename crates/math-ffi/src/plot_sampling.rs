//! Discontinuity-aware 2D curve sampling and branch splitting helpers.

use math_core::ast::{Expr, MethodId, Report, Solution, SymbolId};
use math_core::num::fixed_eval;

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto, PlotPointDto,
    PlotSegmentDto, PlotShadedRegionDto, PlotStrokeDto,
};
use crate::plot_builder::{
    MAX_ABS_COORD, eval_const_micros, from_micros, proved_last_step, viewport_from_points,
};
use crate::plot_riemann::{RiemannContext, build_riemann_slider};

const JUMP_LIMIT: i64 = 40 * PLOT_MICRO_SCALE;
const AREA_SAMPLES: i64 = 96;
const GEOMETRIC_AREA: [&str; 8] = [
    "Geometric Area",
    "Площадь фигуры",
    "Área geométrica",
    "Aire géométrique",
    "Geometrischer Flächeninhalt",
    "المساحة الهندسية",
    "几何面积",
    "Área geométrica",
];
const DEFINITE_INTEGRAL: [&str; 8] = [
    "Definite Integral",
    "Определённый интеграл",
    "Integral definida",
    "Intégrale définie",
    "Bestimmtes Integral",
    "التكامل المحدد",
    "定积分",
    "Integral definida",
];

/// Splits pre-sampled function curves at out-of-range excursions, steep jumps, or poles.
#[must_use]
pub(crate) fn split_function_samples(
    samples: &[Vec<(i64, i64)>],
    vertical_poles: &[i64],
) -> Vec<PlotSegmentDto> {
    let mut out = Vec::new();
    for seg in samples {
        let mut current = Vec::new();
        for &(x, y) in seg {
            if y.abs() > MAX_ABS_COORD || vertical_poles.contains(&x) {
                flush_segment(&mut out, &mut current);
                continue;
            }
            if let Some(prev) = current.last()
                && ((y - prev.y_micros).abs() > JUMP_LIMIT
                    || crosses_excluded(prev.x_micros, x, vertical_poles))
            {
                flush_segment(&mut out, &mut current);
            }
            current.push(PlotPointDto::new(x, y));
        }
        flush_segment(&mut out, &mut current);
    }
    out
}

/// Samples `body(var)` over `[lo, hi]`, pinning exact points and splitting around exclusions.
#[must_use]
pub(crate) fn sample_curve(
    body: &Expr,
    var: &SymbolId,
    range: (i64, i64),
    steps: i64,
    pinned: &[(i64, i64)],
    excluded: &[i64],
) -> Vec<PlotSegmentDto> {
    let (lo, hi) = range;
    if hi <= lo || steps <= 0 {
        return Vec::new();
    }
    let xs = sample_grid(lo, hi, steps, pinned, excluded);
    let mut out = Vec::new();
    let mut current: Vec<PlotPointDto> = Vec::new();
    for x in xs {
        if excluded.contains(&x) {
            flush_segment(&mut out, &mut current);
            continue;
        }
        if let Some(prev) = current.last()
            && crosses_excluded(prev.x_micros, x, excluded)
        {
            flush_segment(&mut out, &mut current);
        }
        let point = match pinned.iter().find(|&&(px, _)| px == x) {
            Some(&(px, py)) => PlotPointDto::new(px, py),
            None => {
                let Ok(y) = fixed_eval::eval(body, var, x) else {
                    flush_segment(&mut out, &mut current);
                    continue;
                };
                if y.abs() > MAX_ABS_COORD {
                    flush_segment(&mut out, &mut current);
                    continue;
                }
                PlotPointDto::new(x, y)
            }
        };
        if let Some(prev) = current.last()
            && (point.y_micros - prev.y_micros).abs() > JUMP_LIMIT
        {
            flush_segment(&mut out, &mut current);
        }
        current.push(point);
    }
    flush_segment(&mut out, &mut current);
    out
}

fn sample_grid(lo: i64, hi: i64, steps: i64, pinned: &[(i64, i64)], excluded: &[i64]) -> Vec<i64> {
    let mut xs = Vec::with_capacity((steps as usize) + pinned.len() + excluded.len() * 2 + 2);
    for i in 0..=steps {
        let x = lo + (i128::from(hi - lo) * i128::from(i) / i128::from(steps)) as i64;
        xs.push(x);
    }
    for &(px, _) in pinned {
        if px >= lo && px <= hi {
            xs.push(px);
        }
    }
    let eps = ((hi - lo) / 2_000).max(1_000);
    for &ex in excluded {
        if ex > lo && ex < hi {
            let left = ex.saturating_sub(eps);
            let right = ex.saturating_add(eps);
            if left >= lo && !excluded.contains(&left) {
                xs.push(left);
            }
            if right <= hi && !excluded.contains(&right) {
                xs.push(right);
            }
        }
    }
    xs.sort_unstable();
    xs.dedup();
    xs
}

fn crosses_excluded(prev_x: i64, next_x: i64, excluded: &[i64]) -> bool {
    let (a, b) = if prev_x <= next_x {
        (prev_x, next_x)
    } else {
        (next_x, prev_x)
    };
    excluded.iter().any(|&ex| a < ex && ex < b)
}

fn flush_segment(out: &mut Vec<PlotSegmentDto>, current: &mut Vec<PlotPointDto>) {
    if current.len() >= 2 {
        out.push(PlotSegmentDto {
            points: std::mem::take(current),
            closed: false,
            style: PlotStrokeDto::Primary,
        });
    } else {
        current.clear();
    }
}

/// Builds a definite-integral or geometric-area 2D plot with signed shaded regions.
#[must_use]
pub(crate) fn build_definite_area_plot(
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
    let var = var.clone().unwrap_or_else(|| SymbolId::new("x"));
    let lo_micros = eval_const_micros(lo_expr)?;
    let hi_micros = eval_const_micros(hi_expr)?;
    let (a, b) = ordered_bounds(lo_micros, hi_micros)?;
    let pad = ((b - a) / 3).max(PLOT_MICRO_SCALE);
    let curve_segments = sample_curve(
        body,
        &var,
        (a.saturating_sub(pad), b.saturating_add(pad)),
        120,
        &[],
        &[],
    );
    if curve_segments.is_empty() {
        return None;
    }
    let (shaded, mut markers) = build_shaded_regions(body, &var, a, b);
    let proved_step = proved_last_step(solution, report);
    markers.push(endpoint_marker(lo_micros, "a", lo_expr, proved_step));
    markers.push(endpoint_marker(hi_micros, "b", hi_expr, proved_step));
    let signed_sign = if lo_micros <= hi_micros { 1 } else { -1 };
    Some(assemble_definite_area_plot(
        solution,
        body,
        &var,
        (a, b, signed_sign),
        curve_segments,
        shaded,
        markers,
        locale,
    ))
}

#[allow(clippy::too_many_arguments)]
fn assemble_definite_area_plot(
    solution: &Solution,
    body: &Expr,
    var: &SymbolId,
    bounds: (i64, i64, i64),
    curve_segments: Vec<PlotSegmentDto>,
    shaded: Vec<PlotShadedRegionDto>,
    markers: Vec<PlotMarkerDto>,
    locale: LocaleDto,
) -> PlotDataDto {
    let (a, b, signed_sign) = bounds;
    let mut all_pts: Vec<PlotPointDto> = curve_segments
        .iter()
        .flat_map(|s| s.points.iter().copied())
        .collect();
    all_pts.extend([PlotPointDto::new(a, 0), PlotPointDto::new(b, 0)]);
    let (x_min, x_max, y_min, y_max) = viewport_from_points(&all_pts, PLOT_MICRO_SCALE * 2);
    let is_geometric_area = solution.method == MethodId::AreaSplitZeros;
    let title = if is_geometric_area {
        locale.pick(GEOMETRIC_AREA).to_owned()
    } else {
        locale.pick(DEFINITE_INTEGRAL).to_owned()
    };
    let param_slider = build_riemann_slider(&RiemannContext {
        body,
        var,
        a,
        b,
        signed_sign,
        is_geometric_area,
        curve_segments: &curve_segments,
        exact_shaded: &shaded,
        markers: &markers,
        answer: &solution.answer,
        locale,
    });
    PlotDataDto {
        kind: PlotKindDto::DefiniteArea,
        title,
        x_label: var.as_str().to_owned(),
        y_label: "y".to_owned(),
        x_min_micros: x_min,
        x_max_micros: x_max,
        y_min_micros: y_min,
        y_max_micros: y_max,
        equal_aspect: false,
        segments: curve_segments,
        shaded,
        markers,
        vectors: Vec::new(),
        circles: Vec::new(),
        intervals: Vec::new(),
        param_slider,
    }
}

fn ordered_bounds(lo: i64, hi: i64) -> Option<(i64, i64)> {
    let (a, b) = if lo <= hi { (lo, hi) } else { (hi, lo) };
    (a != b && (b - a) <= MAX_ABS_COORD).then_some((a, b))
}

fn endpoint_marker(
    x_micros: i64,
    prefix: &str,
    expr: &Expr,
    step_index: Option<u32>,
) -> PlotMarkerDto {
    PlotMarkerDto {
        x_micros,
        y_micros: 0,
        label: format!("{prefix}={expr}"),
        kind: PlotMarkerKindDto::SplitZero,
        step_index,
        open: false,
    }
}

pub(crate) fn build_shaded_regions(
    body: &Expr,
    var: &SymbolId,
    a: i64,
    b: i64,
) -> (Vec<PlotShadedRegionDto>, Vec<PlotMarkerDto>) {
    let mut regions = Vec::new();
    let mut zeros = Vec::new();
    let mut current: Vec<PlotPointDto> = Vec::new();
    let mut current_pos: Option<bool> = None;
    let mut prev: Option<(i64, i64)> = None;
    for i in 0..=AREA_SAMPLES {
        let x = a + (i128::from(b - a) * i128::from(i) / i128::from(AREA_SAMPLES)) as i64;
        let Ok(y) = fixed_eval::eval(body, var, x) else {
            flush_region(&mut regions, &mut current, &mut current_pos);
            prev = None;
            continue;
        };
        if y.abs() > MAX_ABS_COORD {
            flush_region(&mut regions, &mut current, &mut current_pos);
            prev = None;
            continue;
        }
        if y == 0 {
            if prev.is_some_and(|(_, py)| py != 0) {
                current.push(PlotPointDto::new(x, 0));
                flush_region(&mut regions, &mut current, &mut current_pos);
                zeros.push(zero_marker(x));
            }
            current.push(PlotPointDto::new(x, 0));
            prev = Some((x, 0));
            continue;
        }
        if let Some((px, py)) = prev
            && ((py > 0 && y < 0) || (py < 0 && y > 0))
        {
            let denom = i128::from(py) - i128::from(y);
            let zero_x = px + (i128::from(x - px) * i128::from(py) / denom) as i64;
            current.push(PlotPointDto::new(zero_x, 0));
            flush_region(&mut regions, &mut current, &mut current_pos);
            zeros.push(zero_marker(zero_x));
            current.push(PlotPointDto::new(zero_x, 0));
            current_pos = Some(y > 0);
        }
        if current_pos.is_none() {
            current_pos = Some(y > 0);
        }
        current.push(PlotPointDto::new(x, y));
        prev = Some((x, y));
    }
    flush_region(&mut regions, &mut current, &mut current_pos);
    (regions, zeros)
}

fn zero_marker(x_micros: i64) -> PlotMarkerDto {
    PlotMarkerDto {
        x_micros,
        y_micros: 0,
        label: format!("{:.2}", from_micros(x_micros)),
        kind: PlotMarkerKindDto::SplitZero,
        step_index: None,
        open: false,
    }
}

fn flush_region(
    regions: &mut Vec<PlotShadedRegionDto>,
    pts: &mut Vec<PlotPointDto>,
    positive: &mut Option<bool>,
) {
    if pts.len() >= 2
        && let (Some(first), Some(last)) = (pts.first().copied(), pts.last().copied())
    {
        let mut polygon = Vec::with_capacity(pts.len() + 2);
        polygon.push(PlotPointDto::new(first.x_micros, 0));
        polygon.extend(pts.iter().copied());
        polygon.push(PlotPointDto::new(last.x_micros, 0));
        regions.push(PlotShadedRegionDto {
            polygon,
            positive: positive.unwrap_or(true),
        });
    }
    pts.clear();
    *positive = None;
}
