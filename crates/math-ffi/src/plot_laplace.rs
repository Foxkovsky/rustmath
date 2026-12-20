//! 2D time/frequency plots for direct and inverse Laplace transforms.

use math_core::ast::{Answer, Expr, FuncKind, Report, Solution, SymbolId};
use math_core::num::fixed_eval;

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto, PlotPointDto,
    PlotSegmentDto, PlotStrokeDto,
};
use crate::plot_builder::{from_micros, proved_last_step, viewport_from_points};
use crate::plot_sampling::sample_curve;

const LAPLACE_TITLE: [&str; 8] = [
    "Laplace Transform f(t) & F(s)",
    "Преобразование Лапласа f(t) и F(s)",
    "Transformada de Laplace f(t) y F(s)",
    "Transformée de Laplace f(t) et F(s)",
    "Laplace-Transformation f(t) und F(s)",
    "تحويل لابلاس f(t) و F(s)",
    "拉普拉斯变换 f(t) 与 F(s)",
    "Transformada de Laplace f(t) e F(s)",
];

const INV_LAPLACE_TITLE: [&str; 8] = [
    "Inverse Laplace F(s) → f(t)",
    "Обратное преобразование Лапласа F(s) → f(t)",
    "Laplace inversa F(s) → f(t)",
    "Laplace inverse F(s) → f(t)",
    "Inverse Laplace-Transformation F(s) → f(t)",
    "تحويل لابلاس العكسي F(s) → f(t)",
    "拉普拉斯逆变换 F(s) → f(t)",
    "Laplace inversa F(s) → f(t)",
];

const MARKER_Y_CAP: i64 = 15 * PLOT_MICRO_SCALE;

/// Builds a 2D comparison plot of causal `f(t)` (`t >= 0`) and `F(s)` for Laplace problems.
#[must_use]
pub(crate) fn build_laplace_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let (f_t, t_var, f_s, s_var, direct) = extract_laplace_pair(solution)?;
    if f_t.free_symbols().iter().any(|sym| sym != &t_var)
        || f_s.free_symbols().iter().any(|sym| sym != &s_var)
    {
        return None;
    }
    let time_segs = sample_curve(f_t, &t_var, (0, 5 * PLOT_MICRO_SCALE), 100, &[], &[]);
    let mut freq_segs = sample_curve(
        f_s,
        &s_var,
        (-4 * PLOT_MICRO_SCALE, 6 * PLOT_MICRO_SCALE),
        120,
        &[],
        &[],
    );
    for seg in &mut freq_segs {
        seg.style = PlotStrokeDto::Secondary;
    }
    if time_segs.is_empty() && freq_segs.is_empty() {
        return None;
    }
    let mut segments = time_segs;
    segments.extend(freq_segs);
    let last_step = proved_last_step(solution, report);
    let markers = build_laplace_markers(f_t, &t_var, f_s, &s_var, direct, last_step);
    Some(assemble_laplace_plot(
        &t_var, &s_var, direct, segments, markers, locale,
    ))
}

fn assemble_laplace_plot(
    t_var: &SymbolId,
    s_var: &SymbolId,
    direct: bool,
    mut segments: Vec<PlotSegmentDto>,
    markers: Vec<PlotMarkerDto>,
    locale: LocaleDto,
) -> PlotDataDto {
    let mut pts: Vec<PlotPointDto> = segments
        .iter()
        .flat_map(|s| s.points.iter().copied())
        .collect();
    pts.extend(
        markers
            .iter()
            .map(|m| PlotPointDto::new(m.x_micros, m.y_micros)),
    );
    let (x_min, x_max, y_min, y_max) = viewport_from_points(&pts, 4 * PLOT_MICRO_SCALE);
    segments.push(PlotSegmentDto {
        points: vec![PlotPointDto::new(0, y_min), PlotPointDto::new(0, y_max)],
        closed: false,
        style: PlotStrokeDto::Guide,
    });
    let title = if direct {
        locale.pick(LAPLACE_TITLE)
    } else {
        locale.pick(INV_LAPLACE_TITLE)
    };
    PlotDataDto {
        kind: PlotKindDto::Function,
        title: title.to_owned(),
        x_label: format!("{}, {}", t_var.as_str(), s_var.as_str()),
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
    }
}

fn extract_laplace_pair(solution: &Solution) -> Option<(&Expr, SymbolId, &Expr, SymbolId, bool)> {
    let Expr::Func(kind, args) = &solution.problem else {
        return None;
    };
    let [body, src, dst] = args.as_slice() else {
        return None;
    };
    let (Expr::Symbol(src_var), Expr::Symbol(dst_var)) = (src, dst) else {
        return None;
    };
    let Answer::Expr(ans) = &solution.answer else {
        return None;
    };
    match kind {
        FuncKind::Laplace => Some((body, src_var.clone(), ans, dst_var.clone(), true)),
        FuncKind::InvLaplace => Some((ans, dst_var.clone(), body, src_var.clone(), false)),
        _ => None,
    }
}

fn build_laplace_markers(
    f_t: &Expr,
    t_var: &SymbolId,
    f_s: &Expr,
    s_var: &SymbolId,
    direct: bool,
    step_index: Option<u32>,
) -> Vec<PlotMarkerDto> {
    let mut markers = Vec::new();
    if let Ok(y0) = fixed_eval::eval(f_t, t_var, 0)
        && y0.abs() <= MARKER_Y_CAP
    {
        markers.push(PlotMarkerDto {
            x_micros: 0,
            y_micros: y0,
            label: format!("f(0) = {:.2}", from_micros(y0)),
            kind: PlotMarkerKindDto::Intercept,
            step_index,
            open: false,
        });
    }
    if let Some((sx, sy)) = [1_i64, 2, 3, 4, 5].into_iter().find_map(|s_int| {
        let sx = s_int * PLOT_MICRO_SCALE;
        let sy = fixed_eval::eval(f_s, s_var, sx).ok()?;
        (sy.abs() <= MARKER_Y_CAP).then_some((sx, sy))
    }) {
        let label = if direct {
            format!("F({}) = {f_s}", s_var.as_str())
        } else {
            format!("f({}) = {f_t}", t_var.as_str())
        };
        markers.push(PlotMarkerDto {
            x_micros: sx,
            y_micros: sy,
            label,
            kind: PlotMarkerKindDto::Vertex,
            step_index,
            open: false,
        });
    }
    markers
}
