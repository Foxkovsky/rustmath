//! 2D column-space rank plots for verified numeric 2x2 matrices (`MethodId::MatrixRank`).
//!
//! Visually distinguishes all three 2D rank regimes using the proved rank from `solution.answer`:
//! - `rank = 0`: collapses the unit square to the origin `{(0, 0)}`.
//! - `rank = 1`: collapses the plane onto a 1D span line through the origin.
//! - `rank = 2`: maps the unit square to a non-degenerate parallelogram spanning `R^2`.

use math_core::ast::{Answer, BaseSet, Expr, MethodId, Report, Solution};

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto, PlotPointDto,
    PlotSegmentDto, PlotStrokeDto, PlotVectorDto,
};
use crate::plot_builder::{
    DEFAULT_HALF_SPAN, eval_const_micros, proved_last_step, viewport_from_points,
};

const TITLE_RANK: [&str; 8] = [
    "2D Matrix Rank & Column Span",
    "Ранг матрицы 2×2 и образ",
    "Rango de matriz 2×2 e imagen",
    "Rang d'une matrice 2×2 et image",
    "Rang einer 2×2-Matrix und Bild",
    "رتبة المصفوفة 2×2 وصورتها",
    "二阶矩阵秩与列空间",
    "Posto da matriz 2×2 e imagem",
];

type Col2 = (i64, i64);

/// Builds a verified 2D rank plot for a numeric 2x2 matrix (`rank in {0, 1, 2}`).
#[must_use]
pub(crate) fn build_mat2d_rank_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    if solution.method != MethodId::MatrixRank
        || solution.domain.base_set != BaseSet::Real
        || !report.passed()
    {
        return None;
    }
    let Answer::Expr(Expr::Int(rank_int)) = &solution.answer else {
        return None;
    };
    let rank = rank_int.to_i64()?;
    if !(0..=2).contains(&rank) {
        return None;
    }
    let Expr::Matrix(rows) = &solution.problem else {
        return None;
    };
    let (c1, c2) = extract_cols2(rows)?;
    let step_index = proved_last_step(solution, report)?;
    Some(assemble_rank_plot(c1, c2, rank, step_index, locale))
}

fn assemble_rank_plot(
    c1: Col2,
    c2: Col2,
    rank: i64,
    step_index: u32,
    locale: LocaleDto,
) -> PlotDataDto {
    let unit = unit_square();
    let mut anchors = unit.points.clone();
    let mut segments = vec![unit];
    let mut vectors = Vec::new();
    let marker = build_rank_geometry(
        c1,
        c2,
        rank,
        step_index,
        &mut anchors,
        &mut segments,
        &mut vectors,
    );
    let (x0, x1, y0, y1) = viewport_from_points(&anchors, DEFAULT_HALF_SPAN / 2);
    PlotDataDto {
        kind: PlotKindDto::Function,
        title: locale.pick(TITLE_RANK).to_owned(),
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
    }
}

fn build_rank_geometry(
    c1: Col2,
    c2: Col2,
    rank: i64,
    step_index: u32,
    anchors: &mut Vec<PlotPointDto>,
    segments: &mut Vec<PlotSegmentDto>,
    vectors: &mut Vec<PlotVectorDto>,
) -> PlotMarkerDto {
    match rank {
        2 => {
            let img = parallelogram(c1, c2);
            anchors.extend(img.points.iter().copied());
            segments.push(img);
            vectors.push(vec_dto(c1, "a₁", true));
            vectors.push(vec_dto(c2, "a₂", true));
            PlotMarkerDto {
                x_micros: c1.0.saturating_add(c2.0),
                y_micros: c1.1.saturating_add(c2.1),
                label: "rank = 2".to_owned(),
                kind: PlotMarkerKindDto::Vertex,
                step_index: Some(step_index),
                open: false,
            }
        }
        1 => {
            let lead = if c1 != (0, 0) { c1 } else { c2 };
            let line = span_line(lead);
            anchors.extend(line.points.iter().copied());
            segments.push(line);
            if c1 != (0, 0) {
                vectors.push(vec_dto(c1, "a₁", true));
            }
            if c2 != (0, 0) {
                vectors.push(vec_dto(c2, "a₂", c1 == (0, 0)));
            }
            PlotMarkerDto {
                x_micros: lead.0,
                y_micros: lead.1,
                label: "rank = 1".to_owned(),
                kind: PlotMarkerKindDto::Vertex,
                step_index: Some(step_index),
                open: false,
            }
        }
        _ => PlotMarkerDto {
            x_micros: 0,
            y_micros: 0,
            label: "rank = 0".to_owned(),
            kind: PlotMarkerKindDto::Center,
            step_index: Some(step_index),
            open: false,
        },
    }
}

fn extract_cols2(rows: &[Vec<Expr>]) -> Option<(Col2, Col2)> {
    if rows.len() != 2 || rows[0].len() != 2 || rows[1].len() != 2 {
        return None;
    }
    let a = eval_const_micros(&rows[0][0])?;
    let b = eval_const_micros(&rows[0][1])?;
    let c = eval_const_micros(&rows[1][0])?;
    let d = eval_const_micros(&rows[1][1])?;
    Some(((a, c), (b, d)))
}

fn unit_square() -> PlotSegmentDto {
    let u = PLOT_MICRO_SCALE;
    PlotSegmentDto {
        points: vec![
            PlotPointDto::new(0, 0),
            PlotPointDto::new(u, 0),
            PlotPointDto::new(u, u),
            PlotPointDto::new(0, u),
        ],
        closed: true,
        style: PlotStrokeDto::Guide,
    }
}

fn parallelogram(c1: Col2, c2: Col2) -> PlotSegmentDto {
    PlotSegmentDto {
        points: vec![
            PlotPointDto::new(0, 0),
            PlotPointDto::new(c1.0, c1.1),
            PlotPointDto::new(c1.0.saturating_add(c2.0), c1.1.saturating_add(c2.1)),
            PlotPointDto::new(c2.0, c2.1),
        ],
        closed: true,
        style: PlotStrokeDto::Primary,
    }
}

fn span_line((vx, vy): Col2) -> PlotSegmentDto {
    PlotSegmentDto {
        points: vec![
            PlotPointDto::new(vx.saturating_mul(-3), vy.saturating_mul(-3)),
            PlotPointDto::new(vx.saturating_mul(3), vy.saturating_mul(3)),
        ],
        closed: false,
        style: PlotStrokeDto::Secondary,
    }
}

fn vec_dto((x_micros, y_micros): Col2, label: &str, primary: bool) -> PlotVectorDto {
    PlotVectorDto {
        x_micros,
        y_micros,
        label: label.to_owned(),
        primary,
        angle_mdeg: None,
    }
}
