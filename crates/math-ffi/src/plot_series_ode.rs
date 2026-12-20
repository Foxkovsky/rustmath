//! 2D convergence and trajectory plots for infinite series and ODE solutions.

use math_core::ast::{
    Expr, MathConst, OdeForm, OdeSolution, RelOp, Report, SeriesConvergence, Solution, SymbolId,
};
use math_core::num::fixed_eval;

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto,
    PlotParamSliderDto, PlotParamSnapshotDto, PlotPointDto, PlotSegmentDto, PlotStrokeDto,
};
use crate::plot_builder::{
    MAX_ABS_COORD, eval_const_micros, proved_last_step, viewport_from_points,
};
use crate::plot_sampling::sample_curve;

const SERIES_TITLE: [&str; 8] = [
    "Series Partial Sums",
    "Частичные суммы ряда",
    "Sumas parciales de la serie",
    "Sommes partielles de la série",
    "Partialsummen der Reihe",
    "المجاميع الجزئية للمتسلسلة",
    "级数部分和",
    "Somas parciais da série",
];

const ODE_IVP_TITLE: [&str; 8] = [
    "ODE Particular Solution",
    "Частное решение ОДУ",
    "Solución particular de la EDO",
    "Solution particulière de l'EDO",
    "Partikuläre Lösung der DGL",
    "الحل الخاص للمعادلة التفاضلية",
    "常微分方程特解",
    "Solução particular da EDO",
];

const ODE_FAMILY_TITLE: [&str; 8] = [
    "ODE Solution Family",
    "Семейство решений ОДУ",
    "Familia de soluciones de la EDO",
    "Famille de solutions de l'EDO",
    "Lösungsschar der DGL",
    "عائلة حلول المعادلة التفاضلية",
    "常微分方程解族",
    "Família de soluções da EDO",
];

const ODE_CURVE_LABEL: [&str; 8] = [
    "Integral curve",
    "Интегральная кривая",
    "Curva integral",
    "Courbe intégrale",
    "Integralkurve",
    "منحنى تكاملي",
    "积分曲线",
    "Curva integral",
];

const ODE_TRIVIAL_LABEL: [&str; 8] = [
    "Constant = 0 branch",
    "Ветвь при C = 0",
    "Rama con constante = 0",
    "Branche constante = 0",
    "Zweig mit Konstante = 0",
    "فرع الثابت = 0",
    "常数 = 0 分支",
    "Ramo constante = 0",
];

/// Builds a partial-sum convergence plot `S_N` vs `N` for an infinite numerical series.
#[must_use]
pub(crate) fn build_series_plot(
    solution: &Solution,
    report: &Report,
    series: &SeriesConvergence,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let Expr::Sum {
        body,
        var,
        lower,
        upper,
    } = &solution.problem
    else {
        return None;
    };
    if !matches!(upper.as_ref(), Expr::Const(MathConst::Infinity)) {
        return None;
    }
    let k0 = expr_small_int(lower)?;
    if !(0..=4).contains(&k0) {
        return None;
    }
    let partial_points = compute_partial_sums(body, var, k0, k0 + 12);
    if partial_points.len() < 3 {
        return None;
    }
    let last_step = proved_last_step(solution, report);
    let max_x = partial_points.last()?.x_micros;
    let mut segments = vec![PlotSegmentDto {
        points: partial_points.clone(),
        closed: false,
        style: PlotStrokeDto::Primary,
    }];
    let mut markers = sample_partial_sum_markers(&partial_points, k0);
    let mut all_points = partial_points;
    if let Some(sum_expr) = &series.sum {
        push_series_limit_asymptote(
            sum_expr,
            k0,
            max_x,
            last_step,
            &mut segments,
            &mut markers,
            &mut all_points,
        );
    }
    let (x_min, x_max, y_min, y_max) = viewport_from_points(&all_points, 3 * PLOT_MICRO_SCALE);
    Some(PlotDataDto {
        kind: PlotKindDto::Function,
        title: locale.pick(SERIES_TITLE).to_owned(),
        x_label: "N".to_owned(),
        y_label: "S_N".to_owned(),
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

fn push_series_limit_asymptote(
    sum_expr: &Expr,
    k0: i64,
    max_x: i64,
    last_step: Option<u32>,
    segments: &mut Vec<PlotSegmentDto>,
    markers: &mut Vec<PlotMarkerDto>,
    all_points: &mut Vec<PlotPointDto>,
) {
    let Some(limit_y) = eval_const_micros(sum_expr) else {
        return;
    };
    let lo_x = (k0 - 1) * PLOT_MICRO_SCALE;
    let hi_x = max_x + PLOT_MICRO_SCALE;
    segments.push(PlotSegmentDto {
        points: vec![
            PlotPointDto::new(lo_x, limit_y),
            PlotPointDto::new(hi_x, limit_y),
        ],
        closed: false,
        style: PlotStrokeDto::Asymptote,
    });
    markers.push(PlotMarkerDto {
        x_micros: max_x,
        y_micros: limit_y,
        label: format!("S = {sum_expr}"),
        kind: PlotMarkerKindDto::Vertex,
        step_index: last_step,
        open: false,
    });
    all_points.push(PlotPointDto::new(lo_x, limit_y));
    all_points.push(PlotPointDto::new(hi_x, limit_y));
}

/// Builds a 2D trajectory plot for an explicit ODE IVP or single-constant ODE family.
#[must_use]
pub(crate) fn build_ode_plot(
    solution: &Solution,
    report: &Report,
    ode: &OdeSolution,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let rhs = extract_explicit_rhs(&ode.relation, &ode.dependent_var)?;
    let last_step = proved_last_step(solution, report);
    if ode.form == OdeForm::Particular && ode.constants.is_empty() {
        return build_ode_ivp_plot(solution, ode, rhs, last_step, locale);
    }
    if ode.form == OdeForm::Explicit && ode.constants.len() == 1 {
        return build_ode_family_plot(ode, rhs, &ode.constants[0], last_step, locale);
    }
    None
}

fn build_ode_ivp_plot(
    solution: &Solution,
    ode: &OdeSolution,
    rhs: &Expr,
    last_step: Option<u32>,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let ics = extract_initial_conditions(&solution.problem, &ode.dependent_var);
    let center_x = ics.first().map_or(0, |ic| ic.x_micros);
    let span = 4 * PLOT_MICRO_SCALE;
    let range = (center_x.saturating_sub(span), center_x.saturating_add(span));
    let pinned: Vec<(i64, i64)> = ics.iter().map(|ic| (ic.x_micros, ic.y_micros)).collect();
    let segments = sample_curve(rhs, &ode.independent_var, range, 120, &pinned, &[]);
    if segments.is_empty() {
        return None;
    }
    let mut markers: Vec<PlotMarkerDto> = ics
        .into_iter()
        .map(|ic| PlotMarkerDto {
            x_micros: ic.x_micros,
            y_micros: ic.y_micros,
            label: format!("{}({}) = {}", ode.dependent_var, ic.x_label, ic.y_label),
            kind: PlotMarkerKindDto::Vertex,
            step_index: last_step,
            open: false,
        })
        .collect();
    if markers.iter().all(|m| m.x_micros != 0)
        && let Ok(y0) = fixed_eval::eval(rhs, &ode.independent_var, 0)
        && y0.abs() <= MAX_ABS_COORD
    {
        markers.push(PlotMarkerDto {
            x_micros: 0,
            y_micros: y0,
            label: format!("{}(0)", ode.dependent_var),
            kind: PlotMarkerKindDto::Intercept,
            step_index: None,
            open: false,
        });
    }
    let mut pts: Vec<PlotPointDto> = segments
        .iter()
        .flat_map(|s| s.points.iter().copied())
        .collect();
    for m in &markers {
        pts.push(PlotPointDto::new(m.x_micros, m.y_micros));
    }
    let (x_min, x_max, y_min, y_max) = viewport_from_points(&pts, 4 * PLOT_MICRO_SCALE);
    Some(PlotDataDto {
        kind: PlotKindDto::Function,
        title: locale.pick(ODE_IVP_TITLE).to_owned(),
        x_label: ode.independent_var.as_str().to_owned(),
        y_label: ode.dependent_var.as_str().to_owned(),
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

fn build_ode_family_plot(
    ode: &OdeSolution,
    rhs: &Expr,
    const_sym: &SymbolId,
    last_step: Option<u32>,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let mut snapshots = Vec::new();
    let mut default_idx = 0_usize;
    for val in [-2_i64, -1, 0, 1, 2] {
        let Some(snap) = ode_family_snapshot(ode, rhs, const_sym, val, last_step, locale) else {
            continue;
        };
        if val == 1 {
            default_idx = snapshots.len();
        }
        snapshots.push(snap);
    }
    let default_snap = snapshots.get(default_idx)?;
    let mut pts: Vec<PlotPointDto> = default_snap
        .segments
        .iter()
        .flat_map(|s| s.points.iter().copied())
        .collect();
    for snap in &snapshots {
        for m in &snap.markers {
            pts.push(PlotPointDto::new(m.x_micros, m.y_micros));
        }
    }
    let (x_min, x_max, y_min, y_max) = viewport_from_points(&pts, 4 * PLOT_MICRO_SCALE);
    Some(PlotDataDto {
        kind: PlotKindDto::Function,
        title: locale.pick(ODE_FAMILY_TITLE).to_owned(),
        x_label: ode.independent_var.as_str().to_owned(),
        y_label: ode.dependent_var.as_str().to_owned(),
        x_min_micros: x_min,
        x_max_micros: x_max,
        y_min_micros: y_min,
        y_max_micros: y_max,
        equal_aspect: false,
        segments: default_snap.segments.clone(),
        shaded: Vec::new(),
        markers: default_snap.markers.clone(),
        vectors: Vec::new(),
        circles: Vec::new(),
        intervals: Vec::new(),
        param_slider: Some(PlotParamSliderDto {
            param_name: const_sym.as_str().to_owned(),
            default_index: u32::try_from(default_idx).ok()?,
            snapshots,
        }),
    })
}

fn ode_family_snapshot(
    ode: &OdeSolution,
    rhs: &Expr,
    const_sym: &SymbolId,
    val: i64,
    last_step: Option<u32>,
    locale: LocaleDto,
) -> Option<PlotParamSnapshotDto> {
    let range = (-4 * PLOT_MICRO_SCALE, 4 * PLOT_MICRO_SCALE);
    let instantiated = subst_symbol(rhs, const_sym, &Expr::int(val));
    let segments = sample_curve(&instantiated, &ode.independent_var, range, 96, &[], &[]);
    if segments.is_empty() {
        return None;
    }
    let mut markers = Vec::new();
    if let Ok(y0) = fixed_eval::eval(&instantiated, &ode.independent_var, 0)
        && y0.abs() <= MAX_ABS_COORD
    {
        markers.push(PlotMarkerDto {
            x_micros: 0,
            y_micros: y0,
            label: format!("{const_sym} = {val}"),
            kind: PlotMarkerKindDto::Intercept,
            step_index: last_step,
            open: false,
        });
    }
    let regime = if val == 0 {
        ODE_TRIVIAL_LABEL
    } else {
        ODE_CURVE_LABEL
    };
    Some(PlotParamSnapshotDto {
        param_value_label: format!("{const_sym} = {val}"),
        regime_label: locale.pick(regime).to_owned(),
        segments,
        markers,
        shaded: None,
        critical: val == 0,
    })
}

fn compute_partial_sums(body: &Expr, var: &SymbolId, k0: i64, k_max: i64) -> Vec<PlotPointDto> {
    let mut out = Vec::new();
    let mut acc: i64 = 0;
    for k in k0..=k_max {
        // Substitute integer index `k` directly so alternating bases `(-1)^k` evaluate cleanly.
        let term_expr = subst_symbol(body, var, &Expr::int(k));
        let Some(term) = eval_const_micros(&term_expr) else {
            break;
        };
        let Some(next) = acc.checked_add(term) else {
            break;
        };
        if next.abs() > MAX_ABS_COORD {
            break;
        }
        acc = next;
        out.push(PlotPointDto::new(k * PLOT_MICRO_SCALE, acc));
    }
    out
}

fn sample_partial_sum_markers(points: &[PlotPointDto], k0: i64) -> Vec<PlotMarkerDto> {
    let mut markers = Vec::new();
    for offset in [0_usize, 2, 6] {
        if let Some(pt) = points.get(offset) {
            let n_val = k0 + i64::try_from(offset).unwrap_or(0);
            markers.push(PlotMarkerDto {
                x_micros: pt.x_micros,
                y_micros: pt.y_micros,
                label: format!("S_{n_val}"),
                kind: PlotMarkerKindDto::SplitZero,
                step_index: None,
                open: false,
            });
        }
    }
    markers
}

struct InitialCondPoint {
    x_micros: i64,
    y_micros: i64,
    x_label: String,
    y_label: String,
}

fn extract_initial_conditions(problem: &Expr, dep_var: &SymbolId) -> Vec<InitialCondPoint> {
    let Expr::System(items) = problem else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for item in items {
        let Expr::Rel(RelOp::Eq, lhs, rhs) = item else {
            continue;
        };
        let found = match (lhs.as_ref(), rhs.as_ref()) {
            (
                Expr::FuncCall {
                    name,
                    order: 0,
                    args,
                },
                val,
            ) if name == dep_var && args.len() == 1 => Some((&args[0], val)),
            (
                val,
                Expr::FuncCall {
                    name,
                    order: 0,
                    args,
                },
            ) if name == dep_var && args.len() == 1 => Some((&args[0], val)),
            _ => None,
        };
        if let Some((x_expr, y_expr)) = found
            && let (Some(x_m), Some(y_m)) = (eval_const_micros(x_expr), eval_const_micros(y_expr))
        {
            out.push(InitialCondPoint {
                x_micros: x_m,
                y_micros: y_m,
                x_label: x_expr.to_string(),
                y_label: y_expr.to_string(),
            });
        }
    }
    out
}

fn extract_explicit_rhs<'a>(relation: &'a Expr, dep_var: &SymbolId) -> Option<&'a Expr> {
    let Expr::Rel(RelOp::Eq, lhs, rhs) = relation else {
        return None;
    };
    match (lhs.as_ref(), rhs.as_ref()) {
        (Expr::Symbol(s), other) if s == dep_var => Some(other),
        (other, Expr::Symbol(s)) if s == dep_var => Some(other),
        _ => None,
    }
}

fn expr_small_int(expr: &Expr) -> Option<i64> {
    match expr {
        Expr::Int(v) => v.to_i64(),
        _ => None,
    }
}

fn subst_symbol(expr: &Expr, target: &SymbolId, replacement: &Expr) -> Expr {
    match expr {
        Expr::Symbol(s) if s == target => replacement.clone(),
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|e| subst_symbol(e, target, replacement))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|e| subst_symbol(e, target, replacement))
                .collect(),
        ),
        Expr::Pow(b, e) => Expr::pow(
            subst_symbol(b, target, replacement),
            subst_symbol(e, target, replacement),
        ),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter()
                .map(|a| subst_symbol(a, target, replacement))
                .collect(),
        ),
        other => other.clone(),
    }
}
