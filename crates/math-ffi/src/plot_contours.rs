//! Deterministic 2D Marching-Squares level-curve (`f(x, y) = c`) generator for scalar fields.

use math_core::ast::{Expr, SymbolId};

use crate::dto_plot::{PLOT_MICRO_SCALE, PlotPointDto, PlotSegmentDto, PlotStrokeDto};
use crate::plot_builder::{from_micros, to_micros};
use crate::plot_ode_field::eval_xy;

const CELLS: usize = 20;
const ZERO_CELLS: usize = 28;

/// Extracts up to four evenly spaced contour levels `f(x, y) = c` over `[-bound, bound]^2`.
#[must_use]
pub(crate) fn build_level_curves(
    scalar_fn: &Expr,
    x_var: &SymbolId,
    y_var: &SymbolId,
    bound_micros: i64,
) -> Vec<PlotSegmentDto> {
    let (xs, ys, grid, mut finite_vals) =
        sample_scalar_grid(scalar_fn, x_var, y_var, bound_micros, CELLS);
    let levels = pick_contour_levels(&mut finite_vals);
    if levels.is_empty() {
        return Vec::new();
    }
    let mut segments = Vec::new();
    for level in levels {
        march_level(
            &xs,
            &ys,
            &grid,
            CELLS,
            level,
            PlotStrokeDto::Guide,
            &mut segments,
        );
    }
    segments
}

/// Extracts the implicit zero-level curve `f(x, y) = 0` over `[-bound, bound]^2`.
#[must_use]
pub(crate) fn build_zero_level_curve(
    scalar_fn: &Expr,
    x_var: &SymbolId,
    y_var: &SymbolId,
    bound_micros: i64,
    style: PlotStrokeDto,
) -> Vec<PlotSegmentDto> {
    let (xs, ys, grid, _) = sample_scalar_grid(scalar_fn, x_var, y_var, bound_micros, ZERO_CELLS);
    let mut segments = Vec::new();
    march_level(&xs, &ys, &grid, ZERO_CELLS, 0.0, style, &mut segments);
    segments
}

fn sample_scalar_grid(
    scalar_fn: &Expr,
    x_var: &SymbolId,
    y_var: &SymbolId,
    bound_micros: i64,
    cells: usize,
) -> (Vec<i64>, Vec<i64>, Vec<Option<f64>>, Vec<f64>) {
    let n = cells + 1;
    let mut xs = Vec::with_capacity(n);
    let mut ys = Vec::with_capacity(n);
    for k in 0..n {
        let frac = (k as i64) * 2 - (cells as i64);
        let coord = bound_micros * frac / (cells as i64);
        xs.push(coord);
        ys.push(coord);
    }
    let mut grid = vec![None; n * n];
    let mut finite_vals = Vec::new();
    for (ix, &x) in xs.iter().enumerate() {
        for (iy, &y) in ys.iter().enumerate() {
            if let Some(vm) = eval_xy(scalar_fn, x_var, x, y_var, y) {
                let v = from_micros(vm);
                grid[ix * n + iy] = Some(v);
                finite_vals.push(v);
            }
        }
    }
    (xs, ys, grid, finite_vals)
}

fn pick_contour_levels(vals: &mut [f64]) -> Vec<f64> {
    if vals.len() < 16 {
        return Vec::new();
    }
    vals.sort_by(f64::total_cmp);
    // Use 10th..90th percentiles so extreme corner peaks do not wash out interior contours.
    let lo = vals[vals.len() / 10];
    let hi = vals[vals.len() * 9 / 10];
    if (hi - lo).abs() <= 1e-6 {
        return Vec::new();
    }
    [0.2, 0.4, 0.6, 0.8]
        .into_iter()
        .map(|t| lo + t * (hi - lo))
        .collect()
}

fn march_level(
    xs: &[i64],
    ys: &[i64],
    grid: &[Option<f64>],
    cells: usize,
    level: f64,
    style: PlotStrokeDto,
    out: &mut Vec<PlotSegmentDto>,
) {
    let n = cells + 1;
    for ix in 0..cells {
        for iy in 0..cells {
            let (Some(v00), Some(v10), Some(v11), Some(v01)) = (
                grid[ix * n + iy],
                grid[(ix + 1) * n + iy],
                grid[(ix + 1) * n + iy + 1],
                grid[ix * n + iy + 1],
            ) else {
                continue;
            };
            let (x0, x1) = (from_micros(xs[ix]), from_micros(xs[ix + 1]));
            let (y0, y1) = (from_micros(ys[iy]), from_micros(ys[iy + 1]));
            let mut hits = Vec::with_capacity(4);
            push_edge_hit((x0, y0, v00), (x1, y0, v10), level, &mut hits);
            push_edge_hit((x1, y0, v10), (x1, y1, v11), level, &mut hits);
            push_edge_hit((x1, y1, v11), (x0, y1, v01), level, &mut hits);
            push_edge_hit((x0, y1, v01), (x0, y0, v00), level, &mut hits);
            if hits.len() == 2 {
                out.push(PlotSegmentDto {
                    points: vec![hits[0], hits[1]],
                    closed: false,
                    style,
                });
            } else if hits.len() == 4 {
                out.push(PlotSegmentDto {
                    points: vec![hits[0], hits[1]],
                    closed: false,
                    style,
                });
                out.push(PlotSegmentDto {
                    points: vec![hits[2], hits[3]],
                    closed: false,
                    style,
                });
            }
        }
    }
}

fn push_edge_hit(a: (f64, f64, f64), b: (f64, f64, f64), level: f64, out: &mut Vec<PlotPointDto>) {
    let da = a.2 - level;
    let db = b.2 - level;
    if (da >= 0.0 && db >= 0.0) || (da < 0.0 && db < 0.0) {
        return;
    }
    let denom = a.2 - b.2;
    if denom.abs() <= 1e-12 {
        return;
    }
    let t = (da / denom).clamp(0.0, 1.0);
    let x = a.0 + t * (b.0 - a.0);
    let y = a.1 + t * (b.1 - a.1);
    if let (Some(xm), Some(ym)) = (to_micros(x), to_micros(y))
        && xm.abs() <= 20 * PLOT_MICRO_SCALE
        && ym.abs() <= 20 * PLOT_MICRO_SCALE
    {
        out.push(PlotPointDto::new(xm, ym));
    }
}
