//! 2D plane-transformation & signed-area parallelogram plot for `2x2` matrix determinants.

use math_core::ast::{Answer, Expr, Report, Solution};

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto, PlotPointDto,
    PlotSegmentDto, PlotShadedRegionDto, PlotStrokeDto, PlotVectorDto,
};
use crate::plot_builder::{eval_const_micros, proved_last_step, viewport_from_points};

const DET2D_TITLE: [&str; 8] = [
    "2D Determinant & Area",
    "Определитель 2×2 и площадь",
    "Determinante 2×2 y área",
    "Déterminant 2×2 et aire",
    "2×2-Determinante und Fläche",
    "محدد 2×2 والمساحة",
    "二阶行列式与面积",
    "Determinante 2×2 e área",
];

/// Builds an equal-aspect 2D parallelogram-area visualization for a numeric `2x2` determinant.
///
/// Symbolic matrices and dimensions `!= 2` return `None`.
#[must_use]
pub(crate) fn build_det2d_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let Expr::Det(inner) = &solution.problem else {
        return None;
    };
    let Expr::Matrix(rows) = inner.as_ref() else {
        return None;
    };
    if rows.len() != 2 || rows[0].len() != 2 || rows[1].len() != 2 {
        return None;
    }
    let Answer::Expr(det_expr) = &solution.answer else {
        return None;
    };
    let det_val = eval_const_micros(det_expr)?;
    let a = eval_const_micros(&rows[0][0])?;
    let b = eval_const_micros(&rows[0][1])?;
    let c = eval_const_micros(&rows[1][0])?;
    let d = eval_const_micros(&rows[1][1])?;
    Some(assemble_det2d_dto(
        (a, b, c, d),
        det_val,
        det_expr,
        proved_last_step(solution, report),
        locale,
    ))
}

fn assemble_det2d_dto(
    (a, b, c, d): (i64, i64, i64, i64),
    det_val: i64,
    det_expr: &Expr,
    last_step: Option<u32>,
    locale: LocaleDto,
) -> PlotDataDto {
    let origin = PlotPointDto::new(0, 0);
    let col1 = PlotPointDto::new(a, c);
    let col2 = PlotPointDto::new(b, d);
    let sum_pt = PlotPointDto::new(a.saturating_add(b), c.saturating_add(d));
    let unit = PLOT_MICRO_SCALE;
    let unit_square = PlotSegmentDto {
        points: vec![
            origin,
            PlotPointDto::new(unit, 0),
            PlotPointDto::new(unit, unit),
            PlotPointDto::new(0, unit),
        ],
        closed: true,
        style: PlotStrokeDto::Guide,
    };
    let para_pts = vec![origin, col1, sum_pt, col2];
    let parallelogram_outline = PlotSegmentDto {
        points: para_pts.clone(),
        closed: true,
        style: PlotStrokeDto::Primary,
    };
    let shaded = if det_val != 0 {
        vec![PlotShadedRegionDto {
            polygon: para_pts,
            positive: det_val > 0,
        }]
    } else {
        Vec::new()
    };
    let vectors = det2d_vectors(a, b, c, d);
    let markers = vec![PlotMarkerDto {
        x_micros: sum_pt.x_micros / 2,
        y_micros: sum_pt.y_micros / 2,
        label: format!("det = {det_expr}"),
        kind: PlotMarkerKindDto::Center,
        step_index: last_step,
        open: false,
    }];
    let all_pts = [origin, PlotPointDto::new(unit, unit), col1, col2, sum_pt];
    let (x_min, x_max, y_min, y_max) = viewport_from_points(&all_pts, 2 * PLOT_MICRO_SCALE);
    PlotDataDto {
        kind: PlotKindDto::Function,
        title: locale.pick(DET2D_TITLE).to_owned(),
        x_label: "x".to_owned(),
        y_label: "y".to_owned(),
        x_min_micros: x_min,
        x_max_micros: x_max,
        y_min_micros: y_min,
        y_max_micros: y_max,
        equal_aspect: true,
        segments: vec![unit_square, parallelogram_outline],
        shaded,
        markers,
        vectors,
        circles: Vec::new(),
        intervals: Vec::new(),
        param_slider: None,
    }
}

fn det2d_vectors(a: i64, b: i64, c: i64, d: i64) -> Vec<PlotVectorDto> {
    vec![
        PlotVectorDto {
            x_micros: a,
            y_micros: c,
            label: "v₁".to_owned(),
            primary: true,
            angle_mdeg: None,
        },
        PlotVectorDto {
            x_micros: b,
            y_micros: d,
            label: "v₂".to_owned(),
            primary: false,
            angle_mdeg: None,
        },
    ]
}
