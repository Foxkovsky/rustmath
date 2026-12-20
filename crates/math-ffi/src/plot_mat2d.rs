//! 2D plane-transformation plots for `2x2` matrix inverses and `2x2 * 2x1` linear maps.

use math_core::ast::{Answer, Expr, Report, Solution};

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto, PlotPointDto,
    PlotSegmentDto, PlotStrokeDto, PlotVectorDto,
};
use crate::plot_builder::{eval_const_micros, proved_last_step, viewport_from_points};

const INV2D_TITLE: [&str; 8] = [
    "2D Matrix & Inverse Map",
    "Матрица 2×2 и обратное отображение",
    "Matriz 2×2 e inversa",
    "Matrice 2×2 et inverse",
    "2×2-Matrix und Inverse",
    "مصفوفة 2×2 ومعكوسها",
    "二阶矩阵与逆变换",
    "Matriz 2×2 e inversa",
];

const MAP2D_TITLE: [&str; 8] = [
    "2D Linear Transformation A·v",
    "Линейное преобразование A·v",
    "Transformación lineal A·v",
    "Transformation linéaire A·v",
    "Lineare Abbildung A·v",
    "تحويل خطي A·v",
    "二维线性变换 A·v",
    "Transformação linear A·v",
];

type Mat2Micros = (i64, i64, i64, i64);

/// Builds a 2D transformation plot comparing `A` and `A⁻¹` on the unit square.
#[must_use]
pub(crate) fn build_mat2d_inverse_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let a_rows = match &solution.problem {
        Expr::Pow(base, _) => match base.as_ref() {
            Expr::Matrix(rows) => rows,
            _ => return None,
        },
        Expr::Matrix(rows) => rows,
        _ => return None,
    };
    let Answer::Expr(Expr::Matrix(inv_rows)) = &solution.answer else {
        return None;
    };
    let a = eval_mat2(a_rows)?;
    let inv = eval_mat2(inv_rows)?;
    let unit = unit_square_segment();
    let img_a = parallelogram_segment(a, PlotStrokeDto::Primary);
    let img_inv = parallelogram_segment(inv, PlotStrokeDto::Secondary);
    let mut pts: Vec<PlotPointDto> = unit.points.clone();
    pts.extend(img_a.points.iter().copied());
    pts.extend(img_inv.points.iter().copied());
    let (x_min, x_max, y_min, y_max) = viewport_from_points(&pts, 2 * PLOT_MICRO_SCALE);
    let last_step = proved_last_step(solution, report);
    let markers = vec![PlotMarkerDto {
        x_micros: PLOT_MICRO_SCALE,
        y_micros: PLOT_MICRO_SCALE,
        label: "A·A⁻¹ = I".to_owned(),
        kind: PlotMarkerKindDto::Center,
        step_index: last_step,
        open: false,
    }];
    let vectors = vec![
        vec_dto(a.0, a.2, "A·e₁", true),
        vec_dto(inv.0, inv.2, "A⁻¹·e₁", false),
    ];
    Some(PlotDataDto {
        kind: PlotKindDto::Function,
        title: locale.pick(INV2D_TITLE).to_owned(),
        x_label: "x".to_owned(),
        y_label: "y".to_owned(),
        x_min_micros: x_min,
        x_max_micros: x_max,
        y_min_micros: y_min,
        y_max_micros: y_max,
        equal_aspect: true,
        segments: vec![unit, img_a, img_inv],
        shaded: Vec::new(),
        markers,
        vectors,
        circles: Vec::new(),
        intervals: Vec::new(),
        param_slider: None,
    })
}

/// Builds a 2D linear-map plot for numeric `2x2 * 2x1` matrix-vector products `A·v = w`.
#[must_use]
pub(crate) fn build_mat2d_vec_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let Expr::Mul(factors) = &solution.problem else {
        return None;
    };
    let [Expr::Matrix(a_rows), Expr::Matrix(v_rows)] = factors.as_slice() else {
        return None;
    };
    let Answer::Expr(Expr::Matrix(w_rows)) = &solution.answer else {
        return None;
    };
    let a = eval_mat2(a_rows)?;
    let (vx, vy) = eval_col2(v_rows)?;
    let (wx, wy) = eval_col2(w_rows)?;
    let unit = unit_square_segment();
    let img_a = parallelogram_segment(a, PlotStrokeDto::Secondary);
    let mut pts: Vec<PlotPointDto> = unit.points.clone();
    pts.extend(img_a.points.iter().copied());
    pts.push(PlotPointDto::new(vx, vy));
    pts.push(PlotPointDto::new(wx, wy));
    let (x_min, x_max, y_min, y_max) = viewport_from_points(&pts, 2 * PLOT_MICRO_SCALE);
    let last_step = proved_last_step(solution, report);
    let w_label = format!("A·v = ({}, {})", w_rows[0][0], w_rows[1][0]);
    let markers = vec![PlotMarkerDto {
        x_micros: wx,
        y_micros: wy,
        label: w_label,
        kind: PlotMarkerKindDto::Vertex,
        step_index: last_step,
        open: false,
    }];
    let vectors = vec![vec_dto(vx, vy, "v", false), vec_dto(wx, wy, "A·v", true)];
    Some(PlotDataDto {
        kind: PlotKindDto::Function,
        title: locale.pick(MAP2D_TITLE).to_owned(),
        x_label: "x".to_owned(),
        y_label: "y".to_owned(),
        x_min_micros: x_min,
        x_max_micros: x_max,
        y_min_micros: y_min,
        y_max_micros: y_max,
        equal_aspect: true,
        segments: vec![unit, img_a],
        shaded: Vec::new(),
        markers,
        vectors,
        circles: Vec::new(),
        intervals: Vec::new(),
        param_slider: None,
    })
}

fn eval_mat2(rows: &[Vec<Expr>]) -> Option<Mat2Micros> {
    if rows.len() != 2 || rows[0].len() != 2 || rows[1].len() != 2 {
        return None;
    }
    Some((
        eval_const_micros(&rows[0][0])?,
        eval_const_micros(&rows[0][1])?,
        eval_const_micros(&rows[1][0])?,
        eval_const_micros(&rows[1][1])?,
    ))
}

fn eval_col2(rows: &[Vec<Expr>]) -> Option<(i64, i64)> {
    if rows.len() != 2 || rows[0].len() != 1 || rows[1].len() != 1 {
        return None;
    }
    Some((
        eval_const_micros(&rows[0][0])?,
        eval_const_micros(&rows[1][0])?,
    ))
}

fn unit_square_segment() -> PlotSegmentDto {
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

fn parallelogram_segment((a, b, c, d): Mat2Micros, style: PlotStrokeDto) -> PlotSegmentDto {
    PlotSegmentDto {
        points: vec![
            PlotPointDto::new(0, 0),
            PlotPointDto::new(a, c),
            PlotPointDto::new(a.saturating_add(b), c.saturating_add(d)),
            PlotPointDto::new(b, d),
        ],
        closed: true,
        style,
    }
}

fn vec_dto(x_micros: i64, y_micros: i64, label: &str, primary: bool) -> PlotVectorDto {
    PlotVectorDto {
        x_micros,
        y_micros,
        label: label.to_owned(),
        primary,
        angle_mdeg: None,
    }
}
