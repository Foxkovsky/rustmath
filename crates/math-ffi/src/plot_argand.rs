//! Argand complex-plane 2D plot builder with root polygons, operand rotations, and step links.

use math_core::ast::{Answer, ComplexForm, Expr, FuncKind, MathConst, Report, Root, Solution};

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotCircleDto, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto,
    PlotPointDto, PlotSegmentDto, PlotStrokeDto, PlotVectorDto,
};
use crate::plot_builder::{proved_last_step, to_micros, viewport_from_points};

/// Projects a verified complex polar form onto the Argand plane.
#[must_use]
pub(crate) fn build_complex_form_plot(
    solution: &Solution,
    report: &Report,
    form: &ComplexForm,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let step_idx = proved_last_step(solution, report);
    build_single_vector(
        &solution.problem,
        &form.rectangular,
        form.rectangular.to_string(),
        step_idx,
        locale,
    )
}

/// Projects complex arithmetic or complex polynomial root sets onto the Argand plane.
#[must_use]
pub(crate) fn build_complex_solution_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let step_idx = proved_last_step(solution, report);
    match &solution.answer {
        Answer::Expr(expr) => build_single_vector(
            &solution.problem,
            expr,
            format!("z = {expr}"),
            step_idx,
            locale,
        ),
        Answer::RootSet { roots, .. } => build_roots_plot(roots, step_idx, locale),
        _ => None,
    }
}

fn build_single_vector(
    problem: &Expr,
    expr: &Expr,
    label: String,
    step_index: Option<u32>,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let (re, im) = eval_complex(expr)?;
    let (xm, ym) = (to_micros(re)?, to_micros(im)?);
    #[allow(clippy::cast_possible_truncation)]
    let angle = (im.atan2(re).to_degrees() * 1000.0).round() as i64;
    let mut vectors = extract_operand_vectors(problem, (xm, ym));
    vectors.push(PlotVectorDto {
        x_micros: xm,
        y_micros: ym,
        label: label.clone(),
        primary: true,
        angle_mdeg: Some(angle),
    });
    let mut circles = Vec::new();
    if let Some(rm) = to_micros(re.hypot(im))
        && rm > 0
    {
        circles.push(PlotCircleDto {
            cx_micros: 0,
            cy_micros: 0,
            radius_micros: rm,
            style: PlotStrokeDto::Guide,
        });
    }
    let markers = vec![PlotMarkerDto {
        x_micros: xm,
        y_micros: ym,
        label,
        kind: PlotMarkerKindDto::ComplexRoot,
        step_index,
        open: false,
    }];
    Some(finish_argand(vectors, Vec::new(), markers, circles, locale))
}

fn extract_operand_vectors(problem: &Expr, result: (i64, i64)) -> Vec<PlotVectorDto> {
    let raw_ops = match problem {
        Expr::Add(items) | Expr::Mul(items) if items.len() == 2 => (&items[0], &items[1]),
        _ => return Vec::new(),
    };
    let (Some((r1, i1)), Some((r2, i2))) = (eval_complex(raw_ops.0), eval_complex(raw_ops.1))
    else {
        return Vec::new();
    };
    // Skip single rectangular complex literals `a + b*i` and scalar multiples `b * i`.
    let is_rect_pair = (i1.abs() < 1e-9 && r2.abs() < 1e-9) || (r1.abs() < 1e-9 && i2.abs() < 1e-9);
    if is_rect_pair {
        return Vec::new();
    }
    let mut out = Vec::new();
    for (idx, (re, im)) in [(r1, i1), (r2, i2)].into_iter().enumerate() {
        if let (Some(xm), Some(ym)) = (to_micros(re), to_micros(im))
            && (xm != 0 || ym != 0)
            && (xm, ym) != result
        {
            #[allow(clippy::cast_possible_truncation)]
            let angle = (im.atan2(re).to_degrees() * 1000.0).round() as i64;
            out.push(PlotVectorDto {
                x_micros: xm,
                y_micros: ym,
                label: format!("w{}", idx + 1),
                primary: false,
                angle_mdeg: Some(angle),
            });
        }
    }
    out
}

fn build_roots_plot(
    roots: &[Root],
    step_index: Option<u32>,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let mut vectors = Vec::new();
    let mut markers = Vec::new();
    let mut radii = Vec::new();
    let mut angular_pts: Vec<(f64, PlotPointDto)> = Vec::new();
    for (idx, root) in roots.iter().enumerate() {
        if let Some((re, im)) = eval_complex(&root.expr)
            && let (Some(xm), Some(ym)) = (to_micros(re), to_micros(im))
        {
            radii.push(re.hypot(im));
            let rad = im.atan2(re);
            angular_pts.push((rad, PlotPointDto::new(xm, ym)));
            #[allow(clippy::cast_possible_truncation)]
            let angle = (rad.to_degrees() * 1000.0).round() as i64;
            vectors.push(PlotVectorDto {
                x_micros: xm,
                y_micros: ym,
                label: format!("z{}", idx + 1),
                primary: idx == 0,
                angle_mdeg: Some(angle),
            });
            markers.push(PlotMarkerDto {
                x_micros: xm,
                y_micros: ym,
                label: format!("z{} = {}", idx + 1, root.expr),
                kind: PlotMarkerKindDto::ComplexRoot,
                step_index,
                open: false,
            });
        }
    }
    if vectors.is_empty() {
        return None;
    }
    let mut circles = Vec::new();
    let mut segments = Vec::new();
    if let Some(&first_r) = radii.first()
        && first_r > 1e-6
        && radii.iter().all(|r| (r - first_r).abs() < 1e-4)
        && let Some(rm) = to_micros(first_r)
    {
        circles.push(PlotCircleDto {
            cx_micros: 0,
            cy_micros: 0,
            radius_micros: rm,
            style: PlotStrokeDto::Guide,
        });
        if angular_pts.len() >= 3 {
            angular_pts.sort_by(|a, b| a.0.total_cmp(&b.0));
            segments.push(PlotSegmentDto {
                points: angular_pts.into_iter().map(|(_, p)| p).collect(),
                closed: true,
                style: PlotStrokeDto::Directrix,
            });
        }
    }
    Some(finish_argand(vectors, segments, markers, circles, locale))
}

fn finish_argand(
    vectors: Vec<PlotVectorDto>,
    segments: Vec<PlotSegmentDto>,
    markers: Vec<PlotMarkerDto>,
    circles: Vec<PlotCircleDto>,
    locale: LocaleDto,
) -> PlotDataDto {
    let mut pts = vec![PlotPointDto::new(0, 0)];
    for v in &vectors {
        pts.push(PlotPointDto::new(v.x_micros, v.y_micros));
    }
    for c in &circles {
        pts.push(PlotPointDto::new(-c.radius_micros, -c.radius_micros));
        pts.push(PlotPointDto::new(c.radius_micros, c.radius_micros));
    }
    let (x0, x1, y0, y1) = viewport_from_points(&pts, PLOT_MICRO_SCALE * 2);
    let span = (x1 - x0).max(y1 - y0) / 2;
    let cx = (x0 + x1) / 2;
    let cy = (y0 + y1) / 2;
    PlotDataDto {
        kind: PlotKindDto::Argand,
        title: locale
            .pick([
                "Argand Complex Plane",
                "Комплексная плоскость",
                "Plano complejo de Argand",
                "Plan complexe d’Argand",
                "Gaußsche Zahlenebene",
                "مستوى أرغاند المركب",
                "复平面",
                "Plano complexo de Argand",
            ])
            .to_owned(),
        x_label: "Re".to_owned(),
        y_label: "Im".to_owned(),
        x_min_micros: cx - span,
        x_max_micros: cx + span,
        y_min_micros: cy - span,
        y_max_micros: cy + span,
        equal_aspect: true,
        segments,
        shaded: Vec::new(),
        markers,
        vectors,
        circles,
        intervals: Vec::new(),
        param_slider: None,
    }
}

fn eval_complex(expr: &Expr) -> Option<(f64, f64)> {
    match expr {
        Expr::Int(v) => Some((v.to_i64()? as f64, 0.0)),
        Expr::Rat(q) => Some((q.numer().to_i64()? as f64 / q.denom().to_i64()? as f64, 0.0)),
        Expr::Const(MathConst::Pi) => Some((std::f64::consts::PI, 0.0)),
        Expr::Const(MathConst::E) => Some((std::f64::consts::E, 0.0)),
        Expr::Const(MathConst::I) => Some((0.0, 1.0)),
        Expr::Add(items) => eval_complex_add(items),
        Expr::Mul(items) => eval_complex_mul(items),
        Expr::Pow(base, exp) => eval_complex_pow(base, exp),
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let (a, b) = eval_complex(&args[0])?;
            let mag = a.hypot(b).sqrt();
            let half = b.atan2(a) / 2.0;
            Some((mag * half.cos(), mag * half.sin()))
        }
        _ => None,
    }
}

fn eval_complex_add(items: &[Expr]) -> Option<(f64, f64)> {
    let (mut re, mut im) = (0.0, 0.0);
    for item in items {
        let (a, b) = eval_complex(item)?;
        re += a;
        im += b;
    }
    Some((re, im))
}

fn eval_complex_mul(items: &[Expr]) -> Option<(f64, f64)> {
    let (mut re, mut im) = (1.0, 0.0);
    for item in items {
        let (a, b) = eval_complex(item)?;
        (re, im) = (re * a - im * b, re * b + im * a);
    }
    Some((re, im))
}

fn eval_complex_pow(base: &Expr, exp: &Expr) -> Option<(f64, f64)> {
    let (br, bi) = eval_complex(base)?;
    let (er, ei) = eval_complex(exp)?;
    if ei.abs() > 1e-12 {
        return None;
    }
    let r = br.hypot(bi);
    if r == 0.0 {
        return (er > 0.0).then_some((0.0, 0.0));
    }
    let mag = r.powf(er);
    let ang = bi.atan2(br) * er;
    Some((mag * ang.cos(), mag * ang.sin()))
}
