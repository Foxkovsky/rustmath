//! 2D phase-portrait visualization for `2x2` autonomous linear ODE systems.

use math_core::ast::{Answer, Expr, RelOp, Report, Solution, SymbolId};
use math_core::num::fixed_eval;

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto, PlotPointDto,
    PlotSegmentDto, PlotStrokeDto,
};
use crate::plot_builder::{from_micros, proved_last_step, to_micros};
use crate::plot_ode_field::eval_xy;

const PHASE_TITLE: [&str; 8] = [
    "ODE Phase Portrait",
    "Фазовый портрет ОДУ",
    "Retrato de fase EDO",
    "Portrait de phase EDO",
    "Phasenporträt der DGL",
    "مخطط الطور لنظام المعادلات",
    "常微分方程相图",
    "Retrato de fase da EDO",
];

struct PhaseSystemSpec<'a> {
    x_var: SymbolId,
    y_var: SymbolId,
    t_var: SymbolId,
    rhs_x: &'a Expr,
    rhs_y: &'a Expr,
}

/// Builds an equal-aspect 2D phase portrait (`x` vs `y`) with vector field and IVP trajectory.
#[must_use]
pub(crate) fn build_ode_phase_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let spec = extract_phase_system(&solution.problem)?;
    let mut segments = sample_phase_field(&spec);
    if segments.len() < 8 {
        return None;
    }
    let last_step = proved_last_step(solution, report);
    let mut markers = Vec::new();
    let mut bound = 4 * PLOT_MICRO_SCALE;
    attach_ivp_trajectory(
        &solution.answer,
        &spec,
        last_step,
        &mut bound,
        &mut segments,
        &mut markers,
    );
    if markers.is_empty() {
        markers.push(PlotMarkerDto {
            x_micros: 0,
            y_micros: 0,
            label: "(0, 0)".to_owned(),
            kind: PlotMarkerKindDto::Center,
            step_index: last_step,
            open: false,
        });
    }
    Some(PlotDataDto {
        kind: PlotKindDto::Function,
        title: locale.pick(PHASE_TITLE).to_owned(),
        x_label: spec.x_var.as_str().to_owned(),
        y_label: spec.y_var.as_str().to_owned(),
        x_min_micros: -bound,
        x_max_micros: bound,
        y_min_micros: -bound,
        y_max_micros: bound,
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

fn attach_ivp_trajectory(
    answer: &Answer,
    spec: &PhaseSystemSpec<'_>,
    last_step: Option<u32>,
    bound: &mut i64,
    segments: &mut Vec<PlotSegmentDto>,
    markers: &mut Vec<PlotMarkerDto>,
) {
    let Answer::SystemSolution { assignments, .. } = answer else {
        return;
    };
    let (Some(x_t), Some(y_t)) = (assignments.get(&spec.x_var), assignments.get(&spec.y_var))
    else {
        return;
    };
    if !is_only_var(x_t, &spec.t_var) || !is_only_var(y_t, &spec.t_var) {
        return;
    }
    if let (Ok(x0), Ok(y0)) = (
        fixed_eval::eval(x_t, &spec.t_var, 0),
        fixed_eval::eval(y_t, &spec.t_var, 0),
    ) {
        let need = x0.abs().max(y0.abs()).saturating_add(PLOT_MICRO_SCALE);
        if need > *bound && need <= 16 * PLOT_MICRO_SCALE {
            *bound = need;
        }
        markers.push(PlotMarkerDto {
            x_micros: x0,
            y_micros: y0,
            label: format!("({}, {})", spec.x_var, spec.y_var),
            kind: PlotMarkerKindDto::Vertex,
            step_index: last_step,
            open: false,
        });
    }
    segments.extend(sample_phase_trajectory(x_t, y_t, &spec.t_var, *bound));
}

fn extract_phase_system(problem: &Expr) -> Option<PhaseSystemSpec<'_>> {
    let Expr::System(items) = problem else {
        return None;
    };
    let mut rows: Vec<(SymbolId, SymbolId, &Expr)> = Vec::new();
    for item in items {
        let Expr::Rel(RelOp::Eq, lhs, rhs) = item else {
            continue;
        };
        if let Expr::Deriv {
            body,
            var: Some(t_var),
            order: 1,
        } = lhs.as_ref()
            && let Expr::Symbol(dep) = body.as_ref()
        {
            rows.push((dep.clone(), t_var.clone(), rhs.as_ref()));
        }
    }
    if rows.len() != 2 || rows[0].1 != rows[1].1 || rows[0].0 == rows[1].0 {
        return None;
    }
    if rows[1].0 < rows[0].0 {
        rows.swap(0, 1);
    }
    Some(PhaseSystemSpec {
        x_var: rows[0].0.clone(),
        y_var: rows[1].0.clone(),
        t_var: rows[0].1.clone(),
        rhs_x: rows[0].2,
        rhs_y: rows[1].2,
    })
}

fn sample_phase_field(spec: &PhaseSystemSpec<'_>) -> Vec<PlotSegmentDto> {
    let mut raw = Vec::new();
    let mut max_mag = 0.0_f64;
    for ix in -3_i64..=3 {
        let x = ix * PLOT_MICRO_SCALE;
        for iy in -3_i64..=3 {
            let y = iy * PLOT_MICRO_SCALE;
            let Some(vx_m) = eval_xy(spec.rhs_x, &spec.x_var, x, &spec.y_var, y) else {
                continue;
            };
            let Some(vy_m) = eval_xy(spec.rhs_y, &spec.x_var, x, &spec.y_var, y) else {
                continue;
            };
            let (vx, vy) = (from_micros(vx_m), from_micros(vy_m));
            let mag = vx.hypot(vy);
            if mag > 1e-6 {
                max_mag = max_mag.max(mag);
                raw.push((x, y, vx, vy, mag));
            }
        }
    }
    if max_mag <= 1e-9 {
        return Vec::new();
    }
    raw.into_iter()
        .filter_map(|(x, y, vx, vy, mag)| phase_arrow(x, y, vx, vy, mag, max_mag))
        .collect()
}

fn phase_arrow(x: i64, y: i64, vx: f64, vy: f64, mag: f64, max_mag: f64) -> Option<PlotSegmentDto> {
    let (ux, uy) = (vx / mag, vy / mag);
    let len = 0.28 + 0.40 * (mag / max_mag).clamp(0.0, 1.0);
    let head = len * 0.28;
    let wing = len * 0.16;
    let tail = PlotPointDto::new(x, y);
    let tip = PlotPointDto::new(
        x.saturating_add(to_micros(ux * len)?),
        y.saturating_add(to_micros(uy * len)?),
    );
    let (bx, by) = (-ux * head, -uy * head);
    let (px, py) = (-uy * wing, ux * wing);
    let left = PlotPointDto::new(
        tip.x_micros.saturating_add(to_micros(bx + px)?),
        tip.y_micros.saturating_add(to_micros(by + py)?),
    );
    let right = PlotPointDto::new(
        tip.x_micros.saturating_add(to_micros(bx - px)?),
        tip.y_micros.saturating_add(to_micros(by - py)?),
    );
    Some(PlotSegmentDto {
        points: vec![tail, tip, left, tip, right],
        closed: false,
        style: PlotStrokeDto::Guide,
    })
}

fn sample_phase_trajectory(
    x_t: &Expr,
    y_t: &Expr,
    t_var: &SymbolId,
    bound: i64,
) -> Vec<PlotSegmentDto> {
    let steps: i64 = 96;
    let t_min = -1_500_000_i64;
    let t_max = 1_500_000_i64;
    let mut segments = Vec::new();
    let mut current = Vec::new();
    for k in 0..=steps {
        let t = t_min + (t_max - t_min) * k / steps;
        let (Ok(xm), Ok(ym)) = (
            fixed_eval::eval(x_t, t_var, t),
            fixed_eval::eval(y_t, t_var, t),
        ) else {
            flush_traj(&mut current, &mut segments);
            continue;
        };
        if xm.abs() <= bound && ym.abs() <= bound {
            current.push(PlotPointDto::new(xm, ym));
        } else {
            flush_traj(&mut current, &mut segments);
        }
    }
    flush_traj(&mut current, &mut segments);
    segments
}

fn flush_traj(current: &mut Vec<PlotPointDto>, segments: &mut Vec<PlotSegmentDto>) {
    if current.len() >= 2 {
        segments.push(PlotSegmentDto {
            points: std::mem::take(current),
            closed: false,
            style: PlotStrokeDto::Primary,
        });
    } else {
        current.clear();
    }
}

fn is_only_var(expr: &Expr, var: &SymbolId) -> bool {
    expr.free_symbols().iter().all(|s| s == var)
}
