//! Equal-aspect 2D visualizations for 2x2 matrix eigendirections/plane maps and 2D vector algebra.

use math_core::ast::{Answer, EigenResult, Expr, FuncKind, Report, Solution};

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotCircleDto, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto,
    PlotPointDto, PlotSegmentDto, PlotStrokeDto, PlotVectorDto,
};
use crate::plot_builder::{
    DEFAULT_HALF_SPAN, eval_const_micros, from_micros, proved_last_step, to_micros,
    viewport_from_points,
};

const EIGEN_TITLE: [&str; 8] = [
    "Eigendirections & Plane Map",
    "Собственные направления",
    "Direcciones propias",
    "Directions propres",
    "Eigenrichtungen",
    "الاتجاهات الذاتية",
    "特征方向与平面变换",
    "Direções próprias",
];
const VECTOR_TITLE: [&str; 8] = [
    "2D Vectors",
    "Векторы на плоскости",
    "Vectores en 2D",
    "Vecteurs 2D",
    "2D-Vektoren",
    "متجهات ثنائية الأبعاد",
    "平面向量",
    "Vetores 2D",
];
const CIRCLE_SAMPLES: usize = 72;

/// Builds an equal-aspect 2D plane transformation plot for a 2x2 real eigendecomposition.
#[must_use]
pub(crate) fn build_eigen_plot(
    solution: &Solution,
    report: &Report,
    eigen: &EigenResult,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let mat = extract_2x2_matrix(&solution.problem)?;
    let step_index = proved_last_step(solution, report);
    let image_ellipse = sample_unit_circle_image(mat)?;
    let mut all_pts: Vec<PlotPointDto> = image_ellipse.points.clone();
    all_pts.extend([
        PlotPointDto::new(-PLOT_MICRO_SCALE, 0),
        PlotPointDto::new(PLOT_MICRO_SCALE, 0),
        PlotPointDto::new(0, -PLOT_MICRO_SCALE),
        PlotPointDto::new(0, PLOT_MICRO_SCALE),
    ]);
    let (vectors, markers, dirs) = collect_eigen_geometry(eigen, step_index, &mut all_pts)?;
    let (x_min, x_max, y_min, y_max) = viewport_from_points(&all_pts, DEFAULT_HALF_SPAN / 2);
    let mut segments = vec![image_ellipse];
    let span = from_micros((x_max - x_min).max(y_max - y_min)).max(2.0);
    for (vx, vy) in dirs {
        if let Some(line) = span_line(vx, vy, span) {
            segments.push(line);
        }
    }
    Some(PlotDataDto {
        kind: PlotKindDto::Function,
        title: locale.pick(EIGEN_TITLE).to_owned(),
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

type EigenGeom = (Vec<PlotVectorDto>, Vec<PlotMarkerDto>, Vec<(f64, f64)>);

fn collect_eigen_geometry(
    eigen: &EigenResult,
    step_index: Option<u32>,
    all_pts: &mut Vec<PlotPointDto>,
) -> Option<EigenGeom> {
    let mut vectors = Vec::new();
    let mut markers = Vec::new();
    let mut dirs = Vec::new();
    let mut vec_idx = 0usize;
    for pair in &eigen.pairs {
        let Some(lam_m) = eval_const_micros(&pair.eigenvalue) else {
            continue;
        };
        let lam = from_micros(lam_m);
        for raw_vec in &pair.eigenvectors {
            let [vx_e, vy_e] = raw_vec.as_slice() else {
                continue;
            };
            let (Some(vx_m), Some(vy_m)) = (eval_const_micros(vx_e), eval_const_micros(vy_e))
            else {
                continue;
            };
            if vx_m == 0 && vy_m == 0 {
                continue;
            }
            vec_idx += 1;
            let (vx, vy) = (from_micros(vx_m), from_micros(vy_m));
            dirs.push((vx, vy));
            vectors.push(vec_dto(vx_m, vy_m, format!("v{vec_idx}"), false));
            all_pts.push(PlotPointDto::new(vx_m, vy_m));

            let (sx_m, sy_m) = (to_micros(lam * vx)?, to_micros(lam * vy)?);
            let show_scaled = (sx_m != 0 || sy_m != 0) && (sx_m != vx_m || sy_m != vy_m);
            if show_scaled {
                vectors.push(vec_dto(sx_m, sy_m, format!("λ{vec_idx}v{vec_idx}"), true));
                all_pts.push(PlotPointDto::new(sx_m, sy_m));
            }
            let (mx, my) = if show_scaled {
                (sx_m, sy_m)
            } else {
                (vx_m, vy_m)
            };
            markers.push(PlotMarkerDto {
                x_micros: mx,
                y_micros: my,
                label: format!("λ={}, v=({vx_e}, {vy_e})", pair.eigenvalue),
                kind: PlotMarkerKindDto::Vertex,
                step_index,
                open: false,
            });
        }
    }
    (!vectors.is_empty()).then_some((vectors, markers, dirs))
}

/// Builds an equal-aspect 2D vector diagram for 2D vector algebra operations.
#[must_use]
pub(crate) fn build_vector_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let mut raw_operands = Vec::new();
    collect_2d_vectors(&solution.problem, &mut raw_operands, 0);
    if raw_operands.is_empty() {
        return None;
    }
    let step_index = proved_last_step(solution, report);
    let names = ["u", "v", "w", "a"];
    let mut vectors = Vec::new();
    let mut markers = Vec::new();
    let mut pts = vec![PlotPointDto::new(0, 0)];
    for (idx, (x_m, y_m, x_e, y_e)) in raw_operands.iter().take(4).enumerate() {
        let name = names.get(idx).copied().unwrap_or("v");
        vectors.push(vec_dto(*x_m, *y_m, name.to_owned(), false));
        pts.push(PlotPointDto::new(*x_m, *y_m));
        if !matches!(&solution.answer, Answer::Expr(Expr::Matrix(_))) && idx == 0 {
            markers.push(PlotMarkerDto {
                x_micros: *x_m,
                y_micros: *y_m,
                label: format!("{name}=({x_e}, {y_e})"),
                kind: PlotMarkerKindDto::Vertex,
                step_index,
                open: false,
            });
        }
    }
    push_result_vector(
        &solution.answer,
        step_index,
        &mut vectors,
        &mut markers,
        &mut pts,
    );
    let mut segments = Vec::new();
    append_vector_parallelogram(&raw_operands, &solution.answer, &mut segments);
    append_dot_projection(
        &solution.problem,
        step_index,
        &mut segments,
        &mut markers,
        &mut pts,
    );
    let (x_min, x_max, y_min, y_max) = viewport_from_points(&pts, DEFAULT_HALF_SPAN / 2);
    Some(PlotDataDto {
        kind: PlotKindDto::Function,
        title: locale.pick(VECTOR_TITLE).to_owned(),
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
    })
}

fn push_result_vector(
    answer: &Answer,
    step_index: Option<u32>,
    vectors: &mut Vec<PlotVectorDto>,
    markers: &mut Vec<PlotMarkerDto>,
    pts: &mut Vec<PlotPointDto>,
) {
    if let Answer::Expr(ans_expr) = answer
        && let Some((rx_m, ry_m, rx_e, ry_e)) = extract_2d_vector(ans_expr)
    {
        vectors.push(vec_dto(rx_m, ry_m, "r".to_owned(), true));
        pts.push(PlotPointDto::new(rx_m, ry_m));
        markers.push(PlotMarkerDto {
            x_micros: rx_m,
            y_micros: ry_m,
            label: format!("({rx_e}, {ry_e})"),
            kind: PlotMarkerKindDto::Vertex,
            step_index,
            open: false,
        });
    }
}

fn append_vector_parallelogram(
    operands: &[(i64, i64, Expr, Expr)],
    answer: &Answer,
    segments: &mut Vec<PlotSegmentDto>,
) {
    let [(ux, uy, _, _), (vx, vy, _, _)] = operands else {
        return;
    };
    if (*ux == 0 && *uy == 0) || (*vx == 0 && *vy == 0) {
        return;
    }
    let Answer::Expr(ans_expr) = answer else {
        return;
    };
    let Some((rx, ry, _, _)) = extract_2d_vector(ans_expr) else {
        return;
    };
    let (u, v, r) = (
        PlotPointDto::new(*ux, *uy),
        PlotPointDto::new(*vx, *vy),
        PlotPointDto::new(rx, ry),
    );
    if rx == ux.saturating_add(*vx) && ry == uy.saturating_add(*vy) {
        segments.push(PlotSegmentDto {
            points: vec![u, r],
            closed: false,
            style: PlotStrokeDto::Guide,
        });
        segments.push(PlotSegmentDto {
            points: vec![v, r],
            closed: false,
            style: PlotStrokeDto::Guide,
        });
    } else if rx == ux.saturating_sub(*vx) && ry == uy.saturating_sub(*vy) {
        segments.push(PlotSegmentDto {
            points: vec![v, u],
            closed: false,
            style: PlotStrokeDto::Guide,
        });
        segments.push(PlotSegmentDto {
            points: vec![r, u],
            closed: false,
            style: PlotStrokeDto::Guide,
        });
    }
}

fn append_dot_projection(
    problem: &Expr,
    step_index: Option<u32>,
    segments: &mut Vec<PlotSegmentDto>,
    markers: &mut Vec<PlotMarkerDto>,
    pts: &mut Vec<PlotPointDto>,
) {
    let Expr::Func(FuncKind::Dot, args) = problem else {
        return;
    };
    let [u_expr, v_expr] = args.as_slice() else {
        return;
    };
    let (Some((ux_m, uy_m, _, _)), Some((vx_m, vy_m, _, _))) =
        (extract_2d_vector(u_expr), extract_2d_vector(v_expr))
    else {
        return;
    };
    let (ux, uy) = (from_micros(ux_m), from_micros(uy_m));
    let (vx, vy) = (from_micros(vx_m), from_micros(vy_m));
    let v_sq = vx * vx + vy * vy;
    if v_sq <= 1e-9 {
        return;
    }
    let scale = (ux * vx + uy * vy) / v_sq;
    let (Some(px_m), Some(py_m)) = (to_micros(scale * vx), to_micros(scale * vy)) else {
        return;
    };
    let origin = PlotPointDto::new(0, 0);
    let proj_pt = PlotPointDto::new(px_m, py_m);
    let u_pt = PlotPointDto::new(ux_m, uy_m);
    if scale < 0.0 || scale > 1.0 {
        segments.push(PlotSegmentDto {
            points: vec![PlotPointDto::new(vx_m, vy_m), proj_pt],
            closed: false,
            style: PlotStrokeDto::Guide,
        });
    }
    if px_m != 0 || py_m != 0 {
        segments.push(PlotSegmentDto {
            points: vec![origin, proj_pt],
            closed: false,
            style: PlotStrokeDto::Secondary,
        });
    }
    if px_m != ux_m || py_m != uy_m {
        segments.push(PlotSegmentDto {
            points: vec![u_pt, proj_pt],
            closed: false,
            style: PlotStrokeDto::Directrix,
        });
    }
    pts.push(proj_pt);
    markers.push(PlotMarkerDto {
        x_micros: px_m,
        y_micros: py_m,
        label: "proj_v(u)".to_owned(),
        kind: PlotMarkerKindDto::Intercept,
        step_index,
        open: false,
    });
}

fn extract_2x2_matrix(expr: &Expr) -> Option<[[f64; 2]; 2]> {
    let Expr::Matrix(rows) = expr else {
        return None;
    };
    if rows.len() != 2 || rows[0].len() != 2 || rows[1].len() != 2 {
        return None;
    }
    Some([
        [
            from_micros(eval_const_micros(&rows[0][0])?),
            from_micros(eval_const_micros(&rows[0][1])?),
        ],
        [
            from_micros(eval_const_micros(&rows[1][0])?),
            from_micros(eval_const_micros(&rows[1][1])?),
        ],
    ])
}

fn sample_unit_circle_image(mat: [[f64; 2]; 2]) -> Option<PlotSegmentDto> {
    let mut points = Vec::with_capacity(CIRCLE_SAMPLES);
    for k in 0..CIRCLE_SAMPLES {
        let theta = std::f64::consts::TAU * (k as f64) / (CIRCLE_SAMPLES as f64);
        let (c, s) = (theta.cos(), theta.sin());
        let x = mat[0][0] * c + mat[0][1] * s;
        let y = mat[1][0] * c + mat[1][1] * s;
        points.push(PlotPointDto::new(to_micros(x)?, to_micros(y)?));
    }
    Some(PlotSegmentDto {
        points,
        closed: true,
        style: PlotStrokeDto::Secondary,
    })
}

fn span_line(vx: f64, vy: f64, span: f64) -> Option<PlotSegmentDto> {
    let norm = vx.hypot(vy);
    if norm <= 1e-9 {
        return None;
    }
    let scale = span / norm;
    let p0 = PlotPointDto::new(to_micros(-vx * scale)?, to_micros(-vy * scale)?);
    let p1 = PlotPointDto::new(to_micros(vx * scale)?, to_micros(vy * scale)?);
    Some(PlotSegmentDto {
        points: vec![p0, p1],
        closed: false,
        style: PlotStrokeDto::Directrix,
    })
}

fn vec_dto(x_micros: i64, y_micros: i64, label: String, primary: bool) -> PlotVectorDto {
    let angle = if x_micros == 0 && y_micros == 0 {
        None
    } else {
        #[allow(clippy::cast_possible_truncation)]
        Some(
            (from_micros(y_micros)
                .atan2(from_micros(x_micros))
                .to_degrees()
                * 1000.0)
                .round() as i64,
        )
    };
    PlotVectorDto {
        x_micros,
        y_micros,
        label,
        primary,
        angle_mdeg: angle,
    }
}

fn extract_2d_vector(expr: &Expr) -> Option<(i64, i64, Expr, Expr)> {
    let Expr::Matrix(rows) = expr else {
        return None;
    };
    let (e0, e1) = if rows.len() == 1 && rows[0].len() == 2 {
        (&rows[0][0], &rows[0][1])
    } else if rows.len() == 2 && rows[0].len() == 1 && rows[1].len() == 1 {
        (&rows[0][0], &rows[1][0])
    } else {
        return None;
    };
    Some((
        eval_const_micros(e0)?,
        eval_const_micros(e1)?,
        e0.clone(),
        e1.clone(),
    ))
}

fn collect_2d_vectors(expr: &Expr, out: &mut Vec<(i64, i64, Expr, Expr)>, depth: usize) {
    if depth > 16 || out.len() >= 4 {
        return;
    }
    if let Some(v) = extract_2d_vector(expr) {
        if !out.iter().any(|(x, y, _, _)| *x == v.0 && *y == v.1) {
            out.push(v);
        }
        return;
    }
    match expr {
        Expr::Add(items) | Expr::Mul(items) | Expr::Func(FuncKind::Dot | FuncKind::Abs, items) => {
            for item in items {
                collect_2d_vectors(item, out, depth + 1);
            }
        }
        Expr::Pow(base, _) => collect_2d_vectors(base, out, depth + 1),
        _ => {}
    }
}
