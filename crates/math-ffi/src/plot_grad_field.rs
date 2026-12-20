//! 2D gradient vector-field visualization for two-variable `grad(f, x, y)` solutions.

use math_core::ast::{Answer, Expr, FuncKind, Report, Solution, SymbolId};

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto, PlotPointDto,
    PlotSegmentDto, PlotStrokeDto,
};
use crate::plot_builder::{from_micros, proved_last_step, to_micros};
use crate::plot_contours::build_level_curves;
use crate::plot_ode_field::eval_xy;

const GRAD_FIELD_TITLE: [&str; 8] = [
    "Gradient Vector Field",
    "Векторное поле градиента",
    "Campo vectorial gradiente",
    "Champ vectoriel gradient",
    "Gradientenvektorfeld",
    "حقل متجه التدرج",
    "梯度向量场",
    "Campo vetorial gradiente",
];

/// Builds an equal-aspect 2D gradient vector field for two-variable `grad(f, x, y)`.
///
/// Higher-dimensional gradients (`3+` variables) return `None` rather than inventing a 2D slice.
#[must_use]
pub(crate) fn build_gradient_field_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let Expr::Func(FuncKind::Grad, args) = &solution.problem else {
        return None;
    };
    let [scalar_fn, Expr::Symbol(x_var), Expr::Symbol(y_var)] = args.as_slice() else {
        return None;
    };
    let Answer::Expr(Expr::Matrix(rows)) = &solution.answer else {
        return None;
    };
    if rows.len() != 2 || rows[0].len() != 1 || rows[1].len() != 1 {
        return None;
    }
    let (df_dx, df_dy) = (&rows[0][0], &rows[1][0]);
    let samples = sample_grad_grid(df_dx, df_dy, x_var, y_var);
    if samples.len() < 8 {
        return None;
    }
    let max_mag = samples
        .iter()
        .map(|s| s.gx.hypot(s.gy))
        .fold(0.0_f64, f64::max);
    if max_mag <= 1e-9 {
        return None;
    }
    let arrows: Vec<PlotSegmentDto> = samples
        .iter()
        .filter_map(|s| grad_arrow_segment(s, max_mag))
        .collect();
    if arrows.len() < 8 {
        return None;
    }
    let bound = 4 * PLOT_MICRO_SCALE;
    let mut segments = build_level_curves(scalar_fn, x_var, y_var, bound);
    segments.extend(arrows);
    let markers = vec![PlotMarkerDto {
        x_micros: 0,
        y_micros: 0,
        label: format!("∇f = ({df_dx}, {df_dy})"),
        kind: PlotMarkerKindDto::Center,
        step_index: proved_last_step(solution, report),
        open: false,
    }];
    Some(PlotDataDto {
        kind: PlotKindDto::Function,
        title: locale.pick(GRAD_FIELD_TITLE).to_owned(),
        x_label: x_var.as_str().to_owned(),
        y_label: y_var.as_str().to_owned(),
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

struct GradSample {
    x_micros: i64,
    y_micros: i64,
    gx: f64,
    gy: f64,
}

fn sample_grad_grid(
    df_dx: &Expr,
    df_dy: &Expr,
    x_var: &SymbolId,
    y_var: &SymbolId,
) -> Vec<GradSample> {
    let mut out = Vec::new();
    for ix in -3_i64..=3 {
        let x = ix * PLOT_MICRO_SCALE;
        for iy in -3_i64..=3 {
            let y = iy * PLOT_MICRO_SCALE;
            let Some(gx_m) = eval_xy(df_dx, x_var, x, y_var, y) else {
                continue;
            };
            let Some(gy_m) = eval_xy(df_dy, x_var, x, y_var, y) else {
                continue;
            };
            let (gx, gy) = (from_micros(gx_m), from_micros(gy_m));
            if gx.hypot(gy) > 1e-6 {
                out.push(GradSample {
                    x_micros: x,
                    y_micros: y,
                    gx,
                    gy,
                });
            }
        }
    }
    out
}

fn grad_arrow_segment(sample: &GradSample, max_mag: f64) -> Option<PlotSegmentDto> {
    let mag = sample.gx.hypot(sample.gy);
    if mag <= 1e-9 {
        return None;
    }
    let ux = sample.gx / mag;
    let uy = sample.gy / mag;
    // Scale length smoothly in [0.28, 0.72] grid units so arrows reflect magnitude without overlap.
    let len = 0.28 + 0.44 * (mag / max_mag).clamp(0.0, 1.0);
    let head = len * 0.28;
    let wing = len * 0.16;
    let dx = to_micros(ux * len)?;
    let dy = to_micros(uy * len)?;
    let tail = PlotPointDto::new(sample.x_micros, sample.y_micros);
    let tip = PlotPointDto::new(
        sample.x_micros.saturating_add(dx),
        sample.y_micros.saturating_add(dy),
    );
    let back_x = -ux * head;
    let back_y = -uy * head;
    let perp_x = -uy * wing;
    let perp_y = ux * wing;
    let left_wing = PlotPointDto::new(
        tip.x_micros.saturating_add(to_micros(back_x + perp_x)?),
        tip.y_micros.saturating_add(to_micros(back_y + perp_y)?),
    );
    let right_wing = PlotPointDto::new(
        tip.x_micros.saturating_add(to_micros(back_x - perp_x)?),
        tip.y_micros.saturating_add(to_micros(back_y - perp_y)?),
    );
    Some(PlotSegmentDto {
        points: vec![tail, tip, left_wing, tip, right_wing],
        closed: false,
        style: PlotStrokeDto::Primary,
    })
}
