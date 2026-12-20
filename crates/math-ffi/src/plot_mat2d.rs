//! 2D plane-transformation plots for `2x2` matrix inverses and `2x2 * 2x1` linear maps.

use math_core::ast::{Answer, Expr, FuncKind, Report, Solution};

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotCircleDto, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto,
    PlotPointDto, PlotSegmentDto, PlotStrokeDto, PlotVectorDto,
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

const QR2D_TITLE: [&str; 8] = [
    "Gram-Schmidt QR Orthonormal Basis",
    "Ортонормированный базис QR",
    "Base ortonormal QR (Gram-Schmidt)",
    "Base orthonormée QR (Gram-Schmidt)",
    "QR-Orthonormalbasis (Gram-Schmidt)",
    "قاعدة QR المتعامدة الموحدة",
    "Gram-Schmidt 正交规范基 QR",
    "Base ortonormal QR (Gram-Schmidt)",
];

const NULLSPACE_TITLE: [&str; 8] = [
    "2D Nullspace (Kernel)",
    "Ядро матрицы (Nullspace)",
    "Núcleo de la matriz (Nullspace)",
    "Noyau de la matrice (Ker)",
    "Kern der Matrix (Nullraum)",
    "نواة المصفوفة (Nullspace)",
    "二维零空间（核）",
    "Núcleo da matriz (Nullspace)",
];

const COLSPACE_TITLE: [&str; 8] = [
    "2D Column Space (Span)",
    "Пространство столбцов (Colspace)",
    "Espacio columna (Span)",
    "Espace des colonnes (Im)",
    "Spaltenraum (Span)",
    "فضاء الأعمدة (Colspace)",
    "二维列空间（张成）",
    "Espaço coluna (Span)",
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

/// Builds a 2D Gram-Schmidt QR plot showing input columns `a₁, a₂` and proved orthonormal `q₁, q₂`.
#[must_use]
pub(crate) fn build_mat2d_qr_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let Expr::Func(FuncKind::Qr, args) = &solution.problem else {
        return None;
    };
    let [Expr::Matrix(a_rows)] = args.as_slice() else {
        return None;
    };
    let last = solution.steps.last()?;
    let Expr::Matrix(q_rows) = last.args.first()? else {
        return None;
    };
    let a = eval_mat2(a_rows)?;
    let q = eval_mat2(q_rows)?;
    let last_step = proved_last_step(solution, report);
    let corner = right_angle_glyph((q.0, q.2), (q.1, q.3));
    let pts = [
        PlotPointDto::new(-PLOT_MICRO_SCALE, -PLOT_MICRO_SCALE),
        PlotPointDto::new(PLOT_MICRO_SCALE, PLOT_MICRO_SCALE),
        PlotPointDto::new(a.0, a.2),
        PlotPointDto::new(a.1, a.3),
        PlotPointDto::new(q.0, q.2),
        PlotPointDto::new(q.1, q.3),
    ];
    let (x_min, x_max, y_min, y_max) = viewport_from_points(&pts, 2 * PLOT_MICRO_SCALE);
    let vectors = vec![
        vec_dto(a.0, a.2, "a₁", false),
        vec_dto(a.1, a.3, "a₂", false),
        vec_dto(q.0, q.2, "q₁", true),
        vec_dto(q.1, q.3, "q₂", true),
    ];
    let markers = vec![PlotMarkerDto {
        x_micros: q.0,
        y_micros: q.2,
        label: "q₁ ⊥ q₂, |q| = 1".to_owned(),
        kind: PlotMarkerKindDto::Vertex,
        step_index: last_step,
        open: false,
    }];
    Some(PlotDataDto {
        kind: PlotKindDto::Function,
        title: locale.pick(QR2D_TITLE).to_owned(),
        x_label: "x".to_owned(),
        y_label: "y".to_owned(),
        x_min_micros: x_min,
        x_max_micros: x_max,
        y_min_micros: y_min,
        y_max_micros: y_max,
        equal_aspect: true,
        segments: vec![corner],
        shaded: Vec::new(),
        markers,
        vectors,
        circles: vec![PlotCircleDto {
            cx_micros: 0,
            cy_micros: 0,
            radius_micros: PLOT_MICRO_SCALE,
            style: PlotStrokeDto::Guide,
        }],
        intervals: Vec::new(),
        param_slider: None,
    })
}

/// Builds a 2D subspace plot for `nullspace` or `colspace` of a numeric `2x2` matrix.
#[must_use]
pub(crate) fn build_mat2d_subspace_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let (is_null, a_rows) = match &solution.problem {
        Expr::Func(FuncKind::Nullspace, args) => match args.as_slice() {
            [Expr::Matrix(rows)] => (true, rows),
            _ => return None,
        },
        Expr::Func(FuncKind::Colspace, args) => match args.as_slice() {
            [Expr::Matrix(rows)] => (false, rows),
            _ => return None,
        },
        _ => return None,
    };
    let _ = eval_mat2(a_rows)?;
    let last = solution.steps.last()?;
    let basis: Vec<(i64, i64)> = last
        .args
        .iter()
        .map(|arg| match arg {
            Expr::Matrix(rows) => eval_col2(rows),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    if basis.is_empty() || basis.len() > 2 {
        return None;
    }
    let last_step = proved_last_step(solution, report);
    Some(assemble_subspace_plot(is_null, &basis, last_step, locale))
}

fn assemble_subspace_plot(
    is_null: bool,
    basis: &[(i64, i64)],
    last_step: Option<u32>,
    locale: LocaleDto,
) -> PlotDataDto {
    let mut pts = vec![PlotPointDto::new(0, 0)];
    let mut segments = Vec::new();
    let mut vectors = Vec::new();
    let mut markers = Vec::new();
    let prefix = if is_null { "n" } else { "c" };
    for (idx, &(vx, vy)) in basis.iter().enumerate() {
        pts.push(PlotPointDto::new(vx, vy));
        if vx == 0 && vy == 0 {
            markers.push(PlotMarkerDto {
                x_micros: 0,
                y_micros: 0,
                label: "{(0, 0)}".to_owned(),
                kind: PlotMarkerKindDto::Center,
                step_index: last_step,
                open: false,
            });
            continue;
        }
        vectors.push(vec_dto(vx, vy, &format!("{prefix}{}", idx + 1), idx == 0));
        if basis.len() == 1 {
            let line = span_line(vx, vy);
            pts.extend(line.points.iter().copied());
            segments.push(line);
        }
        markers.push(PlotMarkerDto {
            x_micros: vx,
            y_micros: vy,
            label: format!("Span({prefix}{})", idx + 1),
            kind: PlotMarkerKindDto::Vertex,
            step_index: last_step,
            open: false,
        });
    }
    let (x_min, x_max, y_min, y_max) = viewport_from_points(&pts, 3 * PLOT_MICRO_SCALE);
    let title = locale.pick(if is_null {
        NULLSPACE_TITLE
    } else {
        COLSPACE_TITLE
    });
    PlotDataDto {
        kind: PlotKindDto::Function,
        title: title.to_owned(),
        x_label: "x".to_owned(),
        y_label: "y".to_owned(),
        x_min_micros: x_min,
        x_max_micros: x_max,
        y_min_micros: y_min,
        y_max_micros: y_max,
        equal_aspect: true,
        segments,
        shaded: Vec::new(),
        markers,
        vectors,
        circles: Vec::new(),
        intervals: Vec::new(),
        param_slider: None,
    }
}

fn span_line(vx: i64, vy: i64) -> PlotSegmentDto {
    PlotSegmentDto {
        points: vec![
            PlotPointDto::new(vx.saturating_mul(-3), vy.saturating_mul(-3)),
            PlotPointDto::new(vx.saturating_mul(3), vy.saturating_mul(3)),
        ],
        closed: false,
        style: PlotStrokeDto::Secondary,
    }
}

fn right_angle_glyph((q1x, q1y): (i64, i64), (q2x, q2y): (i64, i64)) -> PlotSegmentDto {
    let p1 = PlotPointDto::new(q1x / 5, q1y / 5);
    let p2 = PlotPointDto::new((q1x + q2x) / 5, (q1y + q2y) / 5);
    let p3 = PlotPointDto::new(q2x / 5, q2y / 5);
    PlotSegmentDto {
        points: vec![p1, p2, p3],
        closed: false,
        style: PlotStrokeDto::Guide,
    }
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
