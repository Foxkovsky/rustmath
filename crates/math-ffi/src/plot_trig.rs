//! Unit-circle 2D plots for verified periodic trigonometric equations and inequalities.

use std::f64::consts::TAU;

use math_core::ast::{
    Answer, BaseSet, Completeness, Expr, FuncKind, PeriodicFamily, PeriodicInterval, RelOp, Report,
    Solution, SymbolId,
};

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotCircleDto, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto,
    PlotPointDto, PlotSegmentDto, PlotStrokeDto,
};
use crate::plot_builder::{
    eval_const_micros, from_micros, proved_last_step, proved_step_index, to_micros,
};

const UNIT_VIEW_HALF: i64 = 1_550_000;
const GUIDE_EXTENT: i64 = 1_350_000;
const ARC_STEPS: usize = 48;
const ANGLE_EPS: f64 = 1e-4;

/// Builds a verified unit-circle plot for trigonometric equations or inequalities.
#[must_use]
pub(crate) fn build_trig_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    if solution.domain.base_set != BaseSet::Real || !report.passed() {
        return None;
    }
    let [var] = solution.target_vars.as_slice() else {
        return None;
    };
    let mut segments = Vec::new();
    let mut markers = Vec::new();
    if let Some(guide) = directrix_guide(&solution.problem, var) {
        segments.push(guide);
    }
    match &solution.answer {
        Answer::PeriodicSet {
            families,
            completeness,
            ..
        } if *completeness == Completeness::Complete && !families.is_empty() => {
            let step_index = proved_last_step(solution, report)?;
            populate_families(families, step_index, &mut segments, &mut markers)?;
        }
        Answer::PeriodicIntervalSet { intervals, .. } if !intervals.is_empty() => {
            let step_index = (0..solution.steps.len())
                .rev()
                .find_map(|idx| proved_step_index(solution, report, idx));
            populate_intervals(intervals, step_index, &mut segments, &mut markers)?;
        }
        _ => return None,
    }
    if markers.is_empty() {
        return None;
    }
    Some(PlotDataDto {
        kind: PlotKindDto::Conic,
        title: unit_circle_title(locale),
        x_label: "cos".to_owned(),
        y_label: "sin".to_owned(),
        x_min_micros: -UNIT_VIEW_HALF,
        x_max_micros: UNIT_VIEW_HALF,
        y_min_micros: -UNIT_VIEW_HALF,
        y_max_micros: UNIT_VIEW_HALF,
        equal_aspect: true,
        segments,
        shaded: Vec::new(),
        markers,
        vectors: Vec::new(),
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

fn populate_families(
    families: &[PeriodicFamily],
    step_index: u32,
    segments: &mut Vec<PlotSegmentDto>,
    markers: &mut Vec<PlotMarkerDto>,
) -> Option<()> {
    let mut seen_angles: Vec<f64> = Vec::new();
    for family in families {
        let base_rad = eval_rad(&family.base)?;
        let period_rad = eval_rad(&family.period)?;
        let copies = copies_per_turn(period_rad, 6)?;
        for j in 0..copies {
            let theta = base_rad + (j as f64) * period_rad;
            let norm = normalize_angle(theta);
            if seen_angles.iter().any(|&a| angle_dist(a, norm) < ANGLE_EPS) {
                continue;
            }
            seen_angles.push(norm);
            let x_m = to_micros(theta.cos())?;
            let y_m = to_micros(theta.sin())?;
            segments.push(PlotSegmentDto {
                points: vec![PlotPointDto::new(0, 0), PlotPointDto::new(x_m, y_m)],
                closed: false,
                style: PlotStrokeDto::Secondary,
            });
            markers.push(PlotMarkerDto {
                x_micros: x_m,
                y_micros: y_m,
                label: shifted_label(&family.base, &family.period, j),
                kind: PlotMarkerKindDto::Intercept,
                step_index: Some(step_index),
                open: false,
            });
        }
    }
    Some(())
}

fn populate_intervals(
    intervals: &[PeriodicInterval],
    step_index: Option<u32>,
    segments: &mut Vec<PlotSegmentDto>,
    markers: &mut Vec<PlotMarkerDto>,
) -> Option<()> {
    for iv in intervals {
        let lo = eval_rad(&iv.lower)?;
        let hi = eval_rad(&iv.upper)?;
        let period_rad = eval_rad(&iv.period)?;
        let copies = copies_per_turn(period_rad, 4)?;
        let span = hi - lo;
        if span <= ANGLE_EPS || span >= TAU - ANGLE_EPS {
            return None;
        }
        for j in 0..copies {
            let shift = (j as f64) * period_rad;
            let a = lo + shift;
            let b = hi + shift;
            segments.push(unit_arc(a, b)?);
            markers.push(endpoint_marker(
                a,
                shifted_label(&iv.lower, &iv.period, j),
                !iv.lower_closed,
                step_index,
            )?);
            markers.push(endpoint_marker(
                b,
                shifted_label(&iv.upper, &iv.period, j),
                !iv.upper_closed,
                step_index,
            )?);
        }
    }
    Some(())
}

fn unit_arc(start: f64, end: f64) -> Option<PlotSegmentDto> {
    let mut points = Vec::with_capacity(ARC_STEPS + 1);
    for i in 0..=ARC_STEPS {
        let t = start + (end - start) * (i as f64) / (ARC_STEPS as f64);
        points.push(PlotPointDto::new(to_micros(t.cos())?, to_micros(t.sin())?));
    }
    Some(PlotSegmentDto {
        points,
        closed: false,
        style: PlotStrokeDto::Primary,
    })
}

fn endpoint_marker(
    angle: f64,
    label: String,
    open: bool,
    step_index: Option<u32>,
) -> Option<PlotMarkerDto> {
    Some(PlotMarkerDto {
        x_micros: to_micros(angle.cos())?,
        y_micros: to_micros(angle.sin())?,
        label,
        kind: PlotMarkerKindDto::Intercept,
        step_index,
        open,
    })
}

fn directrix_guide(problem: &Expr, var: &SymbolId) -> Option<PlotSegmentDto> {
    let Expr::Rel(op, lhs, rhs) = problem else {
        return None;
    };
    if !matches!(
        op,
        RelOp::Eq | RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge
    ) {
        return None;
    }
    let (func, rhs_expr) = match (lhs.as_ref(), rhs.as_ref()) {
        (Expr::Func(k, args), other) if args.len() == 1 && args[0] == Expr::Symbol(var.clone()) => {
            (*k, other)
        }
        (other, Expr::Func(k, args)) if args.len() == 1 && args[0] == Expr::Symbol(var.clone()) => {
            (*k, other)
        }
        _ => return None,
    };
    let val = eval_const_micros(rhs_expr)?;
    if val.abs() > PLOT_MICRO_SCALE {
        return None;
    }
    let points = match func {
        FuncKind::Sin => vec![
            PlotPointDto::new(-GUIDE_EXTENT, val),
            PlotPointDto::new(GUIDE_EXTENT, val),
        ],
        FuncKind::Cos => vec![
            PlotPointDto::new(val, -GUIDE_EXTENT),
            PlotPointDto::new(val, GUIDE_EXTENT),
        ],
        _ => return None,
    };
    Some(PlotSegmentDto {
        points,
        closed: false,
        style: PlotStrokeDto::Directrix,
    })
}

fn eval_rad(expr: &Expr) -> Option<f64> {
    eval_const_micros(expr).map(from_micros)
}

fn copies_per_turn(period_rad: f64, max_copies: u32) -> Option<u32> {
    if period_rad <= ANGLE_EPS || period_rad > TAU + ANGLE_EPS {
        return None;
    }
    let ratio = TAU / period_rad;
    let rounded = ratio.round();
    if rounded < 1.0 || rounded > f64::from(max_copies) {
        return None;
    }
    if (rounded * period_rad - TAU).abs() > 1e-3 {
        return None;
    }
    #[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]
    Some(rounded as u32)
}

fn normalize_angle(theta: f64) -> f64 {
    let rem = theta.rem_euclid(TAU);
    if (TAU - rem).abs() < ANGLE_EPS {
        0.0
    } else {
        rem
    }
}

fn angle_dist(a: f64, b: f64) -> f64 {
    let diff = (a - b).abs();
    diff.min(TAU - diff)
}

fn shifted_label(base: &Expr, period: &Expr, j: u32) -> String {
    match j {
        0 => format!("{base}"),
        1 => format!("{base} + {period}"),
        _ => format!("{base} + {j}·{period}"),
    }
}

/// Builds a verified unit-circle plot for a single constant trig evaluation (`sin`, `cos`, `tan`, `cot`).
#[must_use]
pub(crate) fn build_trig_eval_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    if solution.domain.base_set != BaseSet::Real || !report.passed() {
        return None;
    }
    let Answer::Expr(val_expr) = &solution.answer else {
        return None;
    };
    let Expr::Func(kind, args) = &solution.problem else {
        return None;
    };
    if args.len() != 1 || !args[0].free_symbols().is_empty() {
        return None;
    }
    let fn_name = match kind {
        FuncKind::Sin => "sin",
        FuncKind::Cos => "cos",
        FuncKind::Tan => "tan",
        FuncKind::Cot => "cot",
        _ => return None,
    };
    let theta = eval_rad(&args[0])?;
    let step_index = proved_last_step(solution, report)?;
    let (cx, cy) = (to_micros(theta.cos())?, to_micros(theta.sin())?);
    let label = format!("{fn_name}({}) = {val_expr}", args[0]);
    Some(assemble_trig_eval_plot(
        *kind,
        (cx, cy),
        label,
        step_index,
        locale,
    ))
}

fn assemble_trig_eval_plot(
    kind: FuncKind,
    coords: (i64, i64),
    label: String,
    step_index: u32,
    locale: LocaleDto,
) -> PlotDataDto {
    let (cx, cy) = coords;
    let (v_style, h_style) = match kind {
        FuncKind::Sin => (PlotStrokeDto::Secondary, PlotStrokeDto::Directrix),
        FuncKind::Cos => (PlotStrokeDto::Directrix, PlotStrokeDto::Secondary),
        _ => (PlotStrokeDto::Directrix, PlotStrokeDto::Directrix),
    };
    let segments = vec![
        PlotSegmentDto {
            points: vec![PlotPointDto::new(0, 0), PlotPointDto::new(cx, cy)],
            closed: false,
            style: PlotStrokeDto::Primary,
        },
        PlotSegmentDto {
            points: vec![PlotPointDto::new(cx, 0), PlotPointDto::new(cx, cy)],
            closed: false,
            style: v_style,
        },
        PlotSegmentDto {
            points: vec![PlotPointDto::new(0, cy), PlotPointDto::new(cx, cy)],
            closed: false,
            style: h_style,
        },
    ];
    let marker = PlotMarkerDto {
        x_micros: cx,
        y_micros: cy,
        label,
        kind: PlotMarkerKindDto::Intercept,
        step_index: Some(step_index),
        open: false,
    };
    PlotDataDto {
        kind: PlotKindDto::Conic,
        title: unit_circle_title(locale),
        x_label: "cos".to_owned(),
        y_label: "sin".to_owned(),
        x_min_micros: -UNIT_VIEW_HALF,
        x_max_micros: UNIT_VIEW_HALF,
        y_min_micros: -UNIT_VIEW_HALF,
        y_max_micros: UNIT_VIEW_HALF,
        equal_aspect: true,
        segments,
        shaded: Vec::new(),
        markers: vec![marker],
        vectors: Vec::new(),
        circles: vec![PlotCircleDto {
            cx_micros: 0,
            cy_micros: 0,
            radius_micros: PLOT_MICRO_SCALE,
            style: PlotStrokeDto::Guide,
        }],
        intervals: Vec::new(),
        param_slider: None,
    }
}

fn unit_circle_title(locale: LocaleDto) -> String {
    locale
        .pick([
            "Unit Circle",
            "Единичная окружность",
            "Círculo unitario",
            "Cercle trigonométrique",
            "Einheitskreis",
            "دائرة الوحدة",
            "单位圆",
            "Círculo trigonométrico",
        ])
        .to_owned()
}
