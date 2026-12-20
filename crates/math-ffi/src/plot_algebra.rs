//! 2D plots for linear/quadratic equations and rational cancellations with domain holes.

use math_core::ast::{
    Answer, BaseSet, Completeness, Constraint, Expr, MethodId, RelOp, Report, Root, Solution,
    StepDetail, SymbolId,
};

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotIntervalDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto,
    PlotPointDto, PlotSegmentDto, PlotStrokeDto,
};
use crate::plot_builder::{
    DEFAULT_HALF_SPAN, MAX_ABS_COORD, eval_const_micros, proved_last_step, proved_step_by_rule,
    viewport_from_points,
};
use crate::plot_inequality::build_inequality_plot;
use crate::plot_sampling::sample_curve;

pub(crate) const CURVE_STEPS: i64 = 160;

/// Builds a verified algebra plot for equations, rational cancellations, or inequalities.
#[must_use]
pub(crate) fn build_algebra_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    if solution.domain.base_set != BaseSet::Real || !report.passed() {
        return None;
    }
    match &solution.answer {
        Answer::RootSet {
            roots,
            completeness,
        } => build_equation_plot(solution, report, roots, *completeness, locale),
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => build_equation_plot(solution, report, &[], Completeness::Complete, locale),
        Answer::Expr(simplified) if solution.method == MethodId::RationalStandard => {
            build_cancellation_plot(solution, report, simplified, locale)
        }
        Answer::IntervalSet { var, intervals } => {
            build_inequality_plot(solution, report, var, intervals, locale)
        }
        Answer::SystemSolution { .. } | Answer::SolutionTuples { .. } => {
            crate::plot_system::build_system_plot(solution, report, locale)
        }
        Answer::PeriodicSet { .. } | Answer::PeriodicIntervalSet { .. } => {
            crate::plot_trig::build_trig_plot(solution, report, locale)
        }
        Answer::Conditional { .. } if solution.method == MethodId::ParametricStandard => {
            crate::plot_param::build_parametric_plot(solution, report, locale)
        }
        Answer::Conditional { .. } if solution.method == MethodId::SystemParametric => {
            crate::plot_param_system::build_parametric_system_plot(solution, report, locale)
        }
        Answer::Conditional { .. } if solution.method == MethodId::InequalityParametric => {
            crate::plot_param_ineq::build_parametric_ineq_plot(solution, report, locale)
        }
        _ => None,
    }
}

fn build_equation_plot(
    solution: &Solution,
    report: &Report,
    roots: &[Root],
    completeness: Completeness,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    if !is_plottable_equation(solution.method) || completeness != Completeness::Complete {
        return None;
    }
    let [var] = solution.target_vars.as_slice() else {
        return None;
    };
    if !only_free_var(&solution.problem, var) {
        return None;
    }
    let residual = relation_residual(&solution.problem, true)?;
    let step_index = proved_last_step(solution, report)?;
    let (excluded, domain_idx) = equation_exclusions(solution, report, var)?;
    let excluded_xs: Vec<i64> = excluded.iter().map(|&(_, x)| x).collect();

    let (mut markers, pins) = build_root_markers(roots, var, step_index)?;
    let mut span_xs: Vec<i64> = markers.iter().map(|m| m.x_micros).collect();
    span_xs.extend(excluded_xs.iter().copied());
    let (x_min, x_max) = horizontal_span(&span_xs, DEFAULT_HALF_SPAN);
    let mut segments = sample_curve(
        &residual,
        var,
        (x_min, x_max),
        CURVE_STEPS,
        &pins,
        &excluded_xs,
    );
    if segments.is_empty() {
        return None;
    }
    let (y_min, y_max) = vertical_span(&segments, &markers, DEFAULT_HALF_SPAN);
    for (expr, pole) in excluded {
        segments.push(PlotSegmentDto {
            points: vec![
                PlotPointDto::new(pole, y_min),
                PlotPointDto::new(pole, y_max),
            ],
            closed: false,
            style: PlotStrokeDto::Asymptote,
        });
        if let Some(d_idx) = domain_idx {
            markers.push(PlotMarkerDto {
                x_micros: pole,
                y_micros: 0,
                label: format!("{var} ≠ {expr}"),
                kind: PlotMarkerKindDto::Intercept,
                step_index: Some(d_idx),
                open: true,
            });
        }
    }
    Some(function_plot_dto(
        equation_title(locale),
        var,
        (x_min, x_max, y_min, y_max),
        segments,
        markers,
        Vec::new(),
    ))
}

type RootMarkers = (Vec<PlotMarkerDto>, Vec<(i64, i64)>);
type ExcludedInfo = (Vec<(Expr, i64)>, Option<u32>);

fn build_root_markers(roots: &[Root], var: &SymbolId, step_index: u32) -> Option<RootMarkers> {
    let mut markers = Vec::with_capacity(roots.len());
    let mut pins = Vec::with_capacity(roots.len());
    for root in roots {
        let x = eval_const_micros(&root.expr)?;
        markers.push(PlotMarkerDto {
            x_micros: x,
            y_micros: 0,
            label: format!("{var} = {}", root.expr),
            kind: PlotMarkerKindDto::Intercept,
            step_index: Some(step_index),
            open: false,
        });
        pins.push((x, 0));
    }
    Some((markers, pins))
}

fn equation_exclusions(
    solution: &Solution,
    report: &Report,
    var: &SymbolId,
) -> Option<ExcludedInfo> {
    if solution.method != MethodId::RationalEqStandard {
        return Some((Vec::new(), None));
    }
    let domain_idx = proved_step_by_rule(solution, report, "kernel_collect_domain")?;
    let excluded = excluded_points_from_step(solution, domain_idx as usize, var)?;
    Some((excluded, Some(domain_idx)))
}

fn build_cancellation_plot(
    solution: &Solution,
    report: &Report,
    simplified: &Expr,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let var = single_symbol_across(&solution.problem, simplified)?;
    let domain_idx = proved_step_by_rule(solution, report, "kernel_collect_domain")?;
    let excluded = excluded_points_from_step(solution, domain_idx as usize, &var)?;
    let (markers, pole_xs, all_excluded_xs) =
        classify_exclusions(&excluded, simplified, &var, domain_idx);
    if markers.is_empty() {
        return None;
    }

    let (x_min, x_max) = horizontal_span(&all_excluded_xs, DEFAULT_HALF_SPAN);
    let mut segments = sample_curve(
        simplified,
        &var,
        (x_min, x_max),
        CURVE_STEPS,
        &[],
        &all_excluded_xs,
    );
    if segments.is_empty() {
        return None;
    }
    let (y_min, y_max) = vertical_span(&segments, &markers, DEFAULT_HALF_SPAN);
    for pole in pole_xs {
        segments.push(PlotSegmentDto {
            points: vec![
                PlotPointDto::new(pole, y_min),
                PlotPointDto::new(pole, y_max),
            ],
            closed: false,
            style: PlotStrokeDto::Asymptote,
        });
    }
    Some(function_plot_dto(
        function_title(locale),
        &var,
        (x_min, x_max, y_min, y_max),
        segments,
        markers,
        Vec::new(),
    ))
}

fn classify_exclusions(
    excluded: &[(Expr, i64)],
    simplified: &Expr,
    var: &SymbolId,
    domain_idx: u32,
) -> (Vec<PlotMarkerDto>, Vec<i64>, Vec<i64>) {
    let mut markers = Vec::new();
    let mut pole_xs = Vec::new();
    let mut all_excluded_xs = Vec::with_capacity(excluded.len());
    for (expr, x_micros) in excluded {
        all_excluded_xs.push(*x_micros);
        let substituted = substitute_var(simplified, var, expr);
        if let Some(y_micros) = eval_const_micros(&substituted) {
            markers.push(PlotMarkerDto {
                x_micros: *x_micros,
                y_micros,
                label: format!("{var} ≠ {expr}"),
                kind: PlotMarkerKindDto::Intercept,
                step_index: Some(domain_idx),
                open: true,
            });
        } else {
            pole_xs.push(*x_micros);
        }
    }
    (markers, pole_xs, all_excluded_xs)
}

pub(crate) fn function_plot_dto(
    title: String,
    var: &SymbolId,
    bounds: (i64, i64, i64, i64),
    segments: Vec<PlotSegmentDto>,
    markers: Vec<PlotMarkerDto>,
    intervals: Vec<PlotIntervalDto>,
) -> PlotDataDto {
    let (x_min_micros, x_max_micros, y_min_micros, y_max_micros) = bounds;
    PlotDataDto {
        kind: PlotKindDto::Function,
        title,
        x_label: var.as_str().to_owned(),
        y_label: "y".to_owned(),
        x_min_micros,
        x_max_micros,
        y_min_micros,
        y_max_micros,
        equal_aspect: false,
        segments,
        shaded: Vec::new(),
        markers,
        vectors: Vec::new(),
        circles: Vec::new(),
        intervals,
        param_slider: None,
    }
}

pub(crate) fn excluded_points_from_step(
    solution: &Solution,
    step_index: usize,
    var: &SymbolId,
) -> Option<Vec<(Expr, i64)>> {
    let step = solution.steps.get(step_index)?;
    let Some(StepDetail::DomainGuards(items)) = &step.detail else {
        return None;
    };
    let mut out = Vec::new();
    for item in items {
        let Constraint::NonZero(denom) = &item.constraint else {
            continue;
        };
        let mut found = false;
        for rel in &item.simplified {
            if let Some(val) = neq_value(rel, var) {
                let x = eval_const_micros(val)?;
                if !out.iter().any(|&(_, prev)| prev == x) {
                    out.push((val.clone(), x));
                }
                found = true;
            }
        }
        if !found {
            if matches!(denom, Expr::Symbol(s) if s == var) {
                if !out.iter().any(|&(_, prev)| prev == 0) {
                    out.push((Expr::int(0), 0));
                }
            } else {
                return None;
            }
        }
    }
    out.sort_by_key(|&(_, x)| x);
    Some(out)
}

fn neq_value<'a>(rel: &'a Expr, var: &SymbolId) -> Option<&'a Expr> {
    let Expr::Rel(RelOp::Neq, left, right) = rel else {
        return None;
    };
    match (left.as_ref(), right.as_ref()) {
        (Expr::Symbol(s), val) if s == var => Some(val),
        (val, Expr::Symbol(s)) if s == var => Some(val),
        _ => None,
    }
}

pub(crate) fn relation_residual(problem: &Expr, expect_eq: bool) -> Option<Expr> {
    let Expr::Rel(op, lhs, rhs) = problem else {
        return None;
    };
    let ok = if expect_eq {
        *op == RelOp::Eq
    } else {
        matches!(op, RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge)
    };
    ok.then(|| {
        Expr::add(vec![
            lhs.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), rhs.as_ref().clone()]),
        ])
    })
}

fn is_plottable_equation(method: MethodId) -> bool {
    matches!(
        method,
        MethodId::LinearStandard
            | MethodId::QuadraticFormula
            | MethodId::QuadraticFactoring
            | MethodId::QuadraticVieta
            | MethodId::QuadraticCompletingSquare
            | MethodId::HigherPolyRationalRoots
            | MethodId::AbsoluteEqSplit
            | MethodId::RationalEqStandard
            | MethodId::RadicalEqIsolateSquare
            | MethodId::ExponentialEqStandard
            | MethodId::LogarithmicEqStandard
    )
}

pub(crate) fn only_free_var(expr: &Expr, var: &SymbolId) -> bool {
    let syms = expr.free_symbols();
    syms.len() == 1 && syms.contains(var)
}

fn single_symbol_across(first: &Expr, second: &Expr) -> Option<SymbolId> {
    let mut syms = first.free_symbols();
    syms.extend(second.free_symbols());
    (syms.len() == 1).then(|| syms.into_iter().next()).flatten()
}

pub(crate) fn horizontal_span(xs: &[i64], min_half: i64) -> (i64, i64) {
    if xs.is_empty() {
        return (-min_half, min_half);
    }
    let mut lo = 0_i64;
    let mut hi = 0_i64;
    for &x in xs {
        lo = lo.min(x);
        hi = hi.max(x);
    }
    let span = hi.saturating_sub(lo);
    let pad = (span / 3).max(PLOT_MICRO_SCALE * 2);
    let mut x_min = lo.saturating_sub(pad);
    let mut x_max = hi.saturating_add(pad);
    if x_max.saturating_sub(x_min) < min_half.saturating_mul(2) {
        let mid = x_min.saturating_add(x_max) / 2;
        x_min = mid.saturating_sub(min_half);
        x_max = mid.saturating_add(min_half);
    }
    (
        x_min.max(-MAX_ABS_COORD - PLOT_MICRO_SCALE),
        x_max.min(MAX_ABS_COORD + PLOT_MICRO_SCALE),
    )
}

pub(crate) fn vertical_span(
    segments: &[PlotSegmentDto],
    markers: &[PlotMarkerDto],
    min_half: i64,
) -> (i64, i64) {
    let mut pts: Vec<PlotPointDto> = segments
        .iter()
        .flat_map(|s| s.points.iter().copied())
        .collect();
    for m in markers {
        pts.push(PlotPointDto::new(m.x_micros, m.y_micros));
    }
    let (_, _, y_min, y_max) = viewport_from_points(&pts, min_half);
    (y_min, y_max)
}

fn substitute_var(expr: &Expr, var: &SymbolId, replacement: &Expr) -> Expr {
    match expr {
        Expr::Symbol(s) if s == var => replacement.clone(),
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|i| substitute_var(i, var, replacement))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|i| substitute_var(i, var, replacement))
                .collect(),
        ),
        Expr::Pow(b, e) => Expr::pow(
            substitute_var(b, var, replacement),
            substitute_var(e, var, replacement),
        ),
        Expr::Func(k, args) => Expr::func(
            *k,
            args.iter()
                .map(|a| substitute_var(a, var, replacement))
                .collect(),
        ),
        other => other.clone(),
    }
}

fn equation_title(locale: LocaleDto) -> String {
    locale
        .pick([
            "Equation Graph",
            "График уравнения",
            "Gráfica de la ecuación",
            "Courbe de l’équation",
            "Gleichungsgraph",
            "الرسم البياني للمعادلة",
            "方程图像",
            "Gráfico da equação",
        ])
        .to_owned()
}

fn function_title(locale: LocaleDto) -> String {
    locale
        .pick([
            "Function Graph",
            "График функции",
            "Gráfica de la función",
            "Courbe de la fonction",
            "Funktionsgraph",
            "الرسم البياني للدالة",
            "函数图像",
            "Gráfico da função",
        ])
        .to_owned()
}
