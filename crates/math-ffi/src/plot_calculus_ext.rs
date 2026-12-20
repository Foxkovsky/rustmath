//! Interactive visualizations for Taylor/Maclaurin polynomial approximations
//! (`f(x)` vs `T_n(x)` with interactive truncation slider) and finite numeric sums
//! (`a_k` term stems + cumulative partial sums `S_k`).

use math_core::ast::{Answer, Expr, FuncKind, Report, Solution, SymbolId};
use math_core::num::fixed_eval;

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto,
    PlotParamSliderDto, PlotParamSnapshotDto, PlotPointDto, PlotSegmentDto, PlotStrokeDto,
};
use crate::plot_builder::{eval_const_micros, proved_last_step, viewport_from_points};
use crate::plot_sampling::sample_curve;

const TAYLOR_TITLE: [&str; 8] = [
    "Taylor Approximation",
    "Приближение Тейлора",
    "Aproximación de Taylor",
    "Approximation de Taylor",
    "Taylor-Näherung",
    "تقريب تايلور",
    "泰勒多项式逼近",
    "Aproximação de Taylor",
];
const FINITE_SUM_TITLE: [&str; 8] = [
    "Finite Sum (Terms & Partial Sums)",
    "Конечная сумма (члены и частичные суммы)",
    "Suma finita (términos y sumas parciales)",
    "Somme finie (termes et sommes partielles)",
    "Endliche Summe (Glieder & Partialsummen)",
    "المجموع المنتهي",
    "有限和（通项与部分和）",
    "Soma finita (termos e somas parciais)",
];
const TAYLOR_REGIME: [&str; 8] = [
    "Partial Taylor sum",
    "Частичная сумма Тейлора",
    "Suma parcial de Taylor",
    "Somme partielle de Taylor",
    "Taylor-Teilsumme",
    "مجموع تايلور الجزئي",
    "泰勒部分和",
    "Soma parcial de Taylor",
];
const TAYLOR_PROVED_REGIME: [&str; 8] = [
    "Proved Taylor polynomial",
    "Доказанный полином Тейлора",
    "Polinomio de Taylor demostrado",
    "Polynôme de Taylor prouvé",
    "Bewiesenes Taylor-Polynom",
    "كثير حدود تايلور المثبت",
    "已证明的泰勒多项式",
    "Polinômio de Taylor provado",
];

const TAYLOR_HALF_SPAN: i64 = 3 * PLOT_MICRO_SCALE;
const TAYLOR_SAMPLES: i64 = 96;
const MAX_FINITE_SUM_TERMS: i64 = 24;

/// Builds a comparison plot of `y = f(x)` vs proved `y = T_n(x)` around `(x0, f(x0))`,
/// with an optional term-prefix exploration slider when `T_n(x)` has multiple terms.
#[must_use]
pub(crate) fn build_taylor_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let Expr::Func(FuncKind::Taylor, args) = &solution.problem else {
        return None;
    };
    let [func_expr, Expr::Symbol(var), center_expr, _order_expr] = args.as_slice() else {
        return None;
    };
    let Answer::Expr(poly_expr) = &solution.answer else {
        return None;
    };
    let x0 = eval_const_micros(center_expr)?;
    let y0 = fixed_eval::eval(poly_expr, var, x0).ok()?;
    let range = (
        x0.saturating_sub(TAYLOR_HALF_SPAN),
        x0.saturating_add(TAYLOR_HALF_SPAN),
    );
    let pinned = [(x0, y0)];

    let f_segs = recolor_segments(
        sample_curve(func_expr, var, range, TAYLOR_SAMPLES, &pinned, &[]),
        PlotStrokeDto::Secondary,
    );
    let t_segs = recolor_segments(
        sample_curve(poly_expr, var, range, TAYLOR_SAMPLES, &pinned, &[]),
        PlotStrokeDto::Primary,
    );
    if f_segs.is_empty() || t_segs.is_empty() {
        return None;
    }

    let last_step = proved_last_step(solution, report);
    let center_marker = PlotMarkerDto {
        x_micros: x0,
        y_micros: y0,
        label: format!("x0 = {center_expr}"),
        kind: PlotMarkerKindDto::Vertex,
        step_index: last_step,
        open: false,
    };
    let slider = build_taylor_slider(
        poly_expr,
        var,
        range,
        &pinned,
        &f_segs,
        &center_marker,
        locale,
    );
    let mut segments = f_segs;
    segments.extend(t_segs);
    Some(assemble_taylor_plot_dto(
        var,
        segments,
        center_marker,
        slider,
        locale,
    ))
}

fn assemble_taylor_plot_dto(
    var: &SymbolId,
    segments: Vec<PlotSegmentDto>,
    center_marker: PlotMarkerDto,
    param_slider: Option<PlotParamSliderDto>,
    locale: LocaleDto,
) -> PlotDataDto {
    let all_pts: Vec<PlotPointDto> = segments
        .iter()
        .flat_map(|s| s.points.iter().copied())
        .collect();
    let (x_min, x_max, y_min, y_max) = viewport_from_points(&all_pts, 2 * PLOT_MICRO_SCALE);
    PlotDataDto {
        kind: PlotKindDto::Function,
        title: locale.pick(TAYLOR_TITLE).to_owned(),
        x_label: var.as_str().to_owned(),
        y_label: "y".to_owned(),
        x_min_micros: x_min,
        x_max_micros: x_max,
        y_min_micros: y_min,
        y_max_micros: y_max,
        equal_aspect: false,
        segments,
        shaded: Vec::new(),
        markers: vec![center_marker],
        vectors: Vec::new(),
        circles: Vec::new(),
        intervals: Vec::new(),
        param_slider,
    }
}

fn build_taylor_slider(
    poly_expr: &Expr,
    var: &SymbolId,
    range: (i64, i64),
    pinned: &[(i64, i64)],
    f_segs: &[PlotSegmentDto],
    center_marker: &PlotMarkerDto,
    locale: LocaleDto,
) -> Option<PlotParamSliderDto> {
    let Expr::Add(terms) = poly_expr else {
        return None;
    };
    if terms.len() < 2 || terms.len() > 8 {
        return None;
    }
    let mut snapshots = Vec::with_capacity(terms.len());
    for count in 1..=terms.len() {
        let prefix = if count == 1 {
            terms[0].clone()
        } else {
            Expr::add(terms[..count].to_vec())
        };
        let mut segs = f_segs.to_vec();
        segs.extend(recolor_segments(
            sample_curve(&prefix, var, range, TAYLOR_SAMPLES, pinned, &[]),
            PlotStrokeDto::Primary,
        ));
        let is_proved = count == terms.len();
        snapshots.push(PlotParamSnapshotDto {
            param_value_label: format!("k = {count}"),
            regime_label: locale
                .pick(if is_proved {
                    TAYLOR_PROVED_REGIME
                } else {
                    TAYLOR_REGIME
                })
                .to_owned(),
            segments: segs,
            markers: vec![center_marker.clone()],
            shaded: None,
            critical: is_proved,
        });
    }
    let default_index = u32::try_from(snapshots.len().saturating_sub(1)).ok()?;
    Some(PlotParamSliderDto {
        param_name: "k".to_owned(),
        default_index,
        snapshots,
    })
}

/// Builds a discrete plot of term stems `a_k` and cumulative partial sums `S_k` for
/// finite numeric sums `sum_{k=a}^b f(k)` (`1 <= b - a + 1 <= 24`).
#[must_use]
pub(crate) fn build_finite_sum_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let Expr::Sum {
        var,
        lower,
        upper,
        body,
    } = &solution.problem
    else {
        return None;
    };
    let Answer::Expr(ans_expr) = &solution.answer else {
        return None;
    };
    let (lo, hi) = (small_int(lower)?, small_int(upper)?);
    if hi < lo || hi - lo + 1 > MAX_FINITE_SUM_TERMS {
        return None;
    }
    let (segments, points, final_sum) = evaluate_finite_sum_segments(body, var, lo, hi)?;
    let (x_min, x_max, y_min, y_max) = viewport_from_points(&points, 2 * PLOT_MICRO_SCALE);
    let last_step = proved_last_step(solution, report);
    let markers = vec![PlotMarkerDto {
        x_micros: hi.checked_mul(PLOT_MICRO_SCALE)?,
        y_micros: final_sum,
        label: format!("S_{hi} = {ans_expr}"),
        kind: PlotMarkerKindDto::Vertex,
        step_index: last_step,
        open: false,
    }];
    Some(PlotDataDto {
        kind: PlotKindDto::Function,
        title: locale.pick(FINITE_SUM_TITLE).to_owned(),
        x_label: var.as_str().to_owned(),
        y_label: "S".to_owned(),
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
    })
}

fn evaluate_finite_sum_segments(
    body: &Expr,
    var: &SymbolId,
    lo: i64,
    hi: i64,
) -> Option<(Vec<PlotSegmentDto>, Vec<PlotPointDto>, i64)> {
    let mut segments = Vec::new();
    let mut sum_pts = Vec::new();
    let mut all_pts = Vec::new();
    let mut running: i64 = 0;
    for k in lo..=hi {
        let term_expr = subst_symbol(body, var, &Expr::int(k));
        let term_y = eval_const_micros(&term_expr)?;
        running = running.checked_add(term_y)?;
        let x_m = k.checked_mul(PLOT_MICRO_SCALE)?;
        let stem_base = PlotPointDto::new(x_m, 0);
        let stem_top = PlotPointDto::new(x_m, term_y);
        let sum_pt = PlotPointDto::new(x_m, running);
        segments.push(PlotSegmentDto {
            points: vec![stem_base, stem_top],
            closed: false,
            style: PlotStrokeDto::Secondary,
        });
        sum_pts.push(sum_pt);
        all_pts.push(stem_base);
        all_pts.push(stem_top);
        all_pts.push(sum_pt);
    }
    if sum_pts.len() >= 2 {
        segments.push(PlotSegmentDto {
            points: sum_pts,
            closed: false,
            style: PlotStrokeDto::Primary,
        });
    }
    Some((segments, all_pts, running))
}

fn recolor_segments(mut segs: Vec<PlotSegmentDto>, style: PlotStrokeDto) -> Vec<PlotSegmentDto> {
    for seg in &mut segs {
        seg.style = style;
    }
    segs
}

fn small_int(expr: &Expr) -> Option<i64> {
    let Expr::Int(v) = expr else {
        return None;
    };
    v.to_i64()
}

fn subst_symbol(expr: &Expr, target: &SymbolId, value: &Expr) -> Expr {
    match expr {
        Expr::Symbol(sym) if sym == target => value.clone(),
        Expr::Add(terms) => Expr::add(
            terms
                .iter()
                .map(|t| subst_symbol(t, target, value))
                .collect(),
        ),
        Expr::Mul(factors) => Expr::mul(
            factors
                .iter()
                .map(|f| subst_symbol(f, target, value))
                .collect(),
        ),
        Expr::Pow(base, exp) => Expr::pow(
            subst_symbol(base, target, value),
            subst_symbol(exp, target, value),
        ),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter()
                .map(|a| subst_symbol(a, target, value))
                .collect(),
        ),
        _ => expr.clone(),
    }
}
