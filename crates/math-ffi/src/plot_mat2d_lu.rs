//! 2D plane-transformation plots for verified 2x2 LU decompositions (`P * A = L * U`).
//!
//! Displays the unit square (`Guide`), the intermediate upper-triangular image `U([0,1]^2)`
//! (`Secondary`), and the final composed image `(L * U)([0,1]^2) = (P * A)([0,1]^2)` (`Primary`).

use math_core::ast::{BaseSet, Expr, MethodId, Report, Solution};

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto, PlotPointDto,
    PlotSegmentDto, PlotStrokeDto, PlotVectorDto,
};
use crate::plot_builder::{
    DEFAULT_HALF_SPAN, eval_const_micros, from_micros, proved_last_step, to_micros,
    viewport_from_points,
};

const TITLE_LU: [&str; 8] = [
    "LU Decomposition (P·A = L·U)",
    "LU-разложение (P·A = L·U)",
    "Descomposición LU (P·A = L·U)",
    "Décomposition LU (P·A = L·U)",
    "LU-Zerlegung (P·A = L·U)",
    "تحليل LU (P·A = L·U)",
    "LU 分解 (P·A = L·U)",
    "Decomposição LU (P·A = L·U)",
];

type Mat2F = [[f64; 2]; 2];

/// Builds a verified 2D plane-transformation plot for a numeric 2x2 LU decomposition.
#[must_use]
pub(crate) fn build_mat2d_lu_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    if solution.method != MethodId::MatrixLu
        || solution.domain.base_set != BaseSet::Real
        || !report.passed()
    {
        return None;
    }
    let last = solution.steps.last()?;
    if last.args.len() < 2 {
        return None;
    }
    let lower = extract_mat2(&last.args[0])?;
    let upper = extract_mat2(&last.args[1])?;
    let step_index = proved_last_step(solution, report)?;
    let prod = mat2_mul(lower, upper);
    assemble_lu_plot(upper, prod, step_index, locale)
}

fn assemble_lu_plot(
    u: Mat2F,
    lu: Mat2F,
    step_index: u32,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let u1 = pt(u[0][0], u[1][0])?;
    let u2 = pt(u[0][1], u[1][1])?;
    let u12 = pt(u[0][0] + u[0][1], u[1][0] + u[1][1])?;
    let c1 = pt(lu[0][0], lu[1][0])?;
    let c2 = pt(lu[0][1], lu[1][1])?;
    let c12 = pt(lu[0][0] + lu[0][1], lu[1][0] + lu[1][1])?;
    let o = PlotPointDto::new(0, 0);
    let e1 = PlotPointDto::new(PLOT_MICRO_SCALE, 0);
    let e2 = PlotPointDto::new(0, PLOT_MICRO_SCALE);
    let e12 = PlotPointDto::new(PLOT_MICRO_SCALE, PLOT_MICRO_SCALE);

    let anchors = [o, e1, e2, e12, u1, u2, u12, c1, c2, c12];
    let (x0, x1, y0, y1) = viewport_from_points(&anchors, DEFAULT_HALF_SPAN / 2);
    let segments = vec![
        parallelogram(o, e1, e12, e2, PlotStrokeDto::Guide),
        parallelogram(o, u1, u12, u2, PlotStrokeDto::Secondary),
        parallelogram(o, c1, c12, c2, PlotStrokeDto::Primary),
    ];
    let vectors = vec![
        vec_dto(u1, "Ue₁", false),
        vec_dto(u2, "Ue₂", false),
        vec_dto(c1, "(LU)e₁", true),
        vec_dto(c2, "(LU)e₂", true),
    ];
    let marker = PlotMarkerDto {
        x_micros: c12.x_micros,
        y_micros: c12.y_micros,
        label: "P·A = L·U".to_owned(),
        kind: PlotMarkerKindDto::Vertex,
        step_index: Some(step_index),
        open: false,
    };
    Some(PlotDataDto {
        kind: PlotKindDto::Function,
        title: locale.pick(TITLE_LU).to_owned(),
        x_label: "x".to_owned(),
        y_label: "y".to_owned(),
        x_min_micros: x0,
        x_max_micros: x1,
        y_min_micros: y0,
        y_max_micros: y1,
        equal_aspect: true,
        segments,
        shaded: Vec::new(),
        markers: vec![marker],
        vectors,
        circles: Vec::new(),
        intervals: Vec::new(),
        param_slider: None,
    })
}

fn extract_mat2(expr: &Expr) -> Option<Mat2F> {
    let Expr::Matrix(rows) = expr else {
        return None;
    };
    if rows.len() != 2 || rows[0].len() != 2 || rows[1].len() != 2 {
        return None;
    }
    let a = from_micros(eval_const_micros(&rows[0][0])?);
    let b = from_micros(eval_const_micros(&rows[0][1])?);
    let c = from_micros(eval_const_micros(&rows[1][0])?);
    let d = from_micros(eval_const_micros(&rows[1][1])?);
    Some([[a, b], [c, d]])
}

fn mat2_mul(a: Mat2F, b: Mat2F) -> Mat2F {
    [
        [
            a[0][0] * b[0][0] + a[0][1] * b[1][0],
            a[0][0] * b[0][1] + a[0][1] * b[1][1],
        ],
        [
            a[1][0] * b[0][0] + a[1][1] * b[1][0],
            a[1][0] * b[0][1] + a[1][1] * b[1][1],
        ],
    ]
}

fn pt(x: f64, y: f64) -> Option<PlotPointDto> {
    Some(PlotPointDto::new(to_micros(x)?, to_micros(y)?))
}

fn parallelogram(
    o: PlotPointDto,
    a: PlotPointDto,
    ab: PlotPointDto,
    b: PlotPointDto,
    style: PlotStrokeDto,
) -> PlotSegmentDto {
    PlotSegmentDto {
        points: vec![o, a, ab, b],
        closed: true,
        style,
    }
}

fn vec_dto(p: PlotPointDto, label: &str, primary: bool) -> PlotVectorDto {
    PlotVectorDto {
        x_micros: p.x_micros,
        y_micros: p.y_micros,
        label: label.to_owned(),
        primary,
        angle_mdeg: None,
    }
}
