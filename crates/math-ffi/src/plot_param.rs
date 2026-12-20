//! Verified parametric equation plots with discrete critical-value exploration sliders.
//!
//! Every snapshot substitutes an exact rational parameter value into the original
//! equation and obtains its roots and degenerate classification from an independent
//! verified `math-core` solve. Moving the slider explores geometry without altering
//! the original symbolic answer.

use std::collections::BTreeSet;

use math_core::ast::{
    Answer, BaseSet, Completeness, ConditionalBranch, Expr, MethodId, Opts, RelOp, Report,
    Solution, SymbolId,
};
use math_core::num::Rat;

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto,
    PlotParamSliderDto, PlotParamSnapshotDto,
};
use crate::plot_algebra::{CURVE_STEPS, horizontal_span, vertical_span};
use crate::plot_builder::{DEFAULT_HALF_SPAN, eval_const_micros, proved_last_step};
use crate::plot_param_labels::{
    parametric_title, regime_double, regime_identity, regime_many, regime_none, regime_one,
};
use crate::plot_sampling::sample_curve;

const MAX_PARAM_ABS: i64 = 20;
const MAX_SNAPSHOTS: usize = 9;

struct SolvedParamRow {
    val: Rat,
    critical: bool,
    residual: Expr,
    markers: Vec<PlotMarkerDto>,
    regime: String,
}

/// Builds a parametric exploration plot with critical & intermediate snapshots.
#[must_use]
pub(crate) fn build_parametric_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    if solution.method != MethodId::ParametricStandard
        || solution.domain.base_set != BaseSet::Real
        || !report.passed()
    {
        return None;
    }
    let Answer::Conditional { branches } = &solution.answer else {
        return None;
    };
    let [var] = solution.target_vars.as_slice() else {
        return None;
    };
    let Expr::Rel(RelOp::Eq, lhs, rhs) = &solution.problem else {
        return None;
    };
    let param = single_parameter(&solution.problem, var)?;
    let critical = collect_critical_params(branches, &param);
    if critical.is_empty() {
        return None;
    }
    let step_index = proved_last_step(solution, report)?;
    let residual = Expr::add(vec![
        lhs.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), rhs.as_ref().clone()]),
    ]);
    let samples = build_sample_values(&critical);
    let (solved_rows, all_root_xs) = solve_param_rows(
        &solution.problem,
        &residual,
        var,
        &param,
        &samples,
        step_index,
        locale,
    );
    if solved_rows.len() < 2 {
        return None;
    }
    let (x_min, x_max) = horizontal_span(&all_root_xs, DEFAULT_HALF_SPAN);
    let (snapshots, y_min, y_max) = sample_param_snapshots(solved_rows, var, &param, x_min, x_max);
    Some(assemble_parametric_plot(
        var,
        &param,
        (x_min, x_max, y_min, y_max),
        snapshots,
        locale,
    ))
}

fn assemble_parametric_plot(
    var: &SymbolId,
    param: &SymbolId,
    bounds: (i64, i64, i64, i64),
    snapshots: Vec<PlotParamSnapshotDto>,
    locale: LocaleDto,
) -> PlotDataDto {
    let default_index = snapshots
        .iter()
        .position(|s| s.critical)
        .unwrap_or(snapshots.len() / 2);
    let initial = &snapshots[default_index];
    PlotDataDto {
        kind: PlotKindDto::Function,
        title: parametric_title(locale),
        x_label: var.as_str().to_owned(),
        y_label: "y".to_owned(),
        x_min_micros: bounds.0,
        x_max_micros: bounds.1,
        y_min_micros: bounds.2,
        y_max_micros: bounds.3,
        equal_aspect: false,
        segments: initial.segments.clone(),
        shaded: Vec::new(),
        markers: initial.markers.clone(),
        vectors: Vec::new(),
        circles: Vec::new(),
        intervals: Vec::new(),
        param_slider: Some(PlotParamSliderDto {
            param_name: param.as_str().to_owned(),
            default_index: u32::try_from(default_index).unwrap_or(0),
            snapshots,
        }),
    }
}

fn solve_param_rows(
    problem: &Expr,
    residual: &Expr,
    var: &SymbolId,
    param: &SymbolId,
    samples: &[(Rat, bool)],
    step_index: u32,
    locale: LocaleDto,
) -> (Vec<SolvedParamRow>, Vec<i64>) {
    let mut rows = Vec::new();
    let mut all_root_xs = Vec::new();
    let opts = Opts::new().with_target_var(var.clone());
    for (val, is_crit) in samples {
        let val_expr = rat_to_expr(val);
        let concrete_eq = substitute(problem, param, &val_expr);
        let Ok((sub_sol, sub_rep)) = math_core::solve_with_report(&concrete_eq, &opts) else {
            continue;
        };
        if !sub_rep.passed() {
            continue;
        }
        let concrete_res = substitute(residual, param, &val_expr);
        let Some((markers, regime)) =
            classify_snapshot(&sub_sol.answer, var, step_index, *is_crit, locale)
        else {
            continue;
        };
        for m in &markers {
            all_root_xs.push(m.x_micros);
        }
        rows.push(SolvedParamRow {
            val: val.clone(),
            critical: *is_crit,
            residual: concrete_res,
            markers,
            regime,
        });
    }
    (rows, all_root_xs)
}

fn sample_param_snapshots(
    rows: Vec<SolvedParamRow>,
    var: &SymbolId,
    param: &SymbolId,
    x_min: i64,
    x_max: i64,
) -> (Vec<PlotParamSnapshotDto>, i64, i64) {
    let mut snapshots = Vec::with_capacity(rows.len());
    let mut all_segments = Vec::new();
    let mut all_markers = Vec::new();
    for row in rows {
        let pins: Vec<(i64, i64)> = row
            .markers
            .iter()
            .map(|m| (m.x_micros, m.y_micros))
            .collect();
        let segments = sample_curve(&row.residual, var, (x_min, x_max), CURVE_STEPS, &pins, &[]);
        all_segments.extend(segments.iter().cloned());
        all_markers.extend(row.markers.iter().cloned());
        snapshots.push(PlotParamSnapshotDto {
            param_value_label: format!("{} = {}", param.as_str(), format_rat(&row.val)),
            regime_label: row.regime,
            segments,
            markers: row.markers,
            shaded: None,
            critical: row.critical,
        });
    }
    let (y_min, y_max) = vertical_span(&all_segments, &all_markers, DEFAULT_HALF_SPAN);
    (snapshots, y_min, y_max)
}

fn single_parameter(problem: &Expr, var: &SymbolId) -> Option<SymbolId> {
    let mut others = problem.free_symbols().into_iter().filter(|sym| sym != var);
    let param = others.next()?;
    others.next().is_none().then_some(param)
}

pub(crate) fn collect_critical_params(
    branches: &[ConditionalBranch],
    param: &SymbolId,
) -> Vec<Rat> {
    let mut found = BTreeSet::new();
    let opts = Opts::new().with_target_var(param.clone());
    for branch in branches {
        for guard in branch.condition.guards() {
            let eq = Expr::rel(RelOp::Eq, guard.lhs().clone(), Expr::int(0));
            let Ok((sol, rep)) = math_core::solve_with_report(&eq, &opts) else {
                continue;
            };
            if !rep.passed() {
                continue;
            }
            if let Answer::RootSet { roots, .. } = sol.answer {
                for root in roots {
                    if let Some(r) = as_bounded_rat(&root.expr) {
                        found.insert(r);
                    }
                }
            }
        }
    }
    found.into_iter().collect()
}

fn as_bounded_rat(expr: &Expr) -> Option<Rat> {
    let r = match expr {
        Expr::Int(v) => Rat::from_int(v.clone()),
        Expr::Rat(r) => r.clone(),
        _ => return None,
    };
    let bound = Rat::from_i64(MAX_PARAM_ABS);
    (r >= bound.neg_val() && r <= bound).then_some(r)
}

pub(crate) fn build_sample_values(critical: &[Rat]) -> Vec<(Rat, bool)> {
    let crit_set: BTreeSet<Rat> = critical.iter().cloned().collect();
    let mut values = crit_set.clone();
    let one = Rat::one();
    let two = Rat::from_i64(2);
    if let Some(first) = critical.first() {
        for delta in [&one, &two] {
            if let Ok(v) = first.checked_sub(delta) {
                values.insert(v);
            }
        }
    }
    for pair in critical.windows(2) {
        if let [lo, hi] = pair
            && let Ok(sum) = lo.checked_add(hi)
            && let Ok(mid) = sum.checked_div(&two)
        {
            values.insert(mid);
        }
    }
    if let Some(last) = critical.last() {
        for delta in [&one, &two] {
            if let Ok(v) = last.checked_add(delta) {
                values.insert(v);
            }
        }
    }
    let mut ordered: Vec<(Rat, bool)> = values
        .into_iter()
        .map(|v| {
            let is_c = crit_set.contains(&v);
            (v, is_c)
        })
        .collect();
    while ordered.len() > MAX_SNAPSHOTS {
        if let Some(pos) = ordered.iter().rposition(|(_, is_c)| !*is_c) {
            ordered.remove(pos);
        } else {
            break;
        }
    }
    ordered
}

fn classify_snapshot(
    answer: &Answer,
    var: &SymbolId,
    step_index: u32,
    critical: bool,
    locale: LocaleDto,
) -> Option<(Vec<PlotMarkerDto>, String)> {
    match answer {
        Answer::Identity(_) => Some((Vec::new(), regime_identity(locale))),
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => Some((Vec::new(), regime_none(critical, locale))),
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        } => {
            let mut markers = Vec::with_capacity(roots.len());
            for root in roots {
                let x = eval_const_micros(&root.expr)?;
                if x.abs() > 80 * PLOT_MICRO_SCALE {
                    return None;
                }
                markers.push(PlotMarkerDto {
                    x_micros: x,
                    y_micros: 0,
                    label: format!("{} = {}", var.as_str(), root.expr),
                    kind: PlotMarkerKindDto::Intercept,
                    step_index: Some(step_index),
                    open: false,
                });
            }
            let double_root = roots.len() == 1 && roots[0].multiplicity >= 2;
            let regime = if double_root {
                regime_double(locale)
            } else if roots.len() == 1 {
                regime_one(critical, locale)
            } else {
                regime_many(roots.len(), locale)
            };
            Some((markers, regime))
        }
        _ => None,
    }
}

pub(crate) fn rat_to_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}

pub(crate) fn format_rat(value: &Rat) -> String {
    if value.is_integer() {
        format!("{}", value.numer())
    } else {
        format!("{}/{}", value.numer(), value.denom())
    }
}

pub(crate) fn substitute(expr: &Expr, var: &SymbolId, replacement: &Expr) -> Expr {
    match expr {
        Expr::Symbol(s) if s == var => replacement.clone(),
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|i| substitute(i, var, replacement))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|i| substitute(i, var, replacement))
                .collect(),
        ),
        Expr::Pow(b, e) => Expr::pow(
            substitute(b, var, replacement),
            substitute(e, var, replacement),
        ),
        Expr::Rel(op, l, r) => Expr::rel(
            *op,
            substitute(l, var, replacement),
            substitute(r, var, replacement),
        ),
        Expr::Func(k, args) => Expr::func(
            *k,
            args.iter()
                .map(|a| substitute(a, var, replacement))
                .collect(),
        ),
        Expr::System(eqs) => Expr::System(
            eqs.iter()
                .map(|eq| substitute(eq, var, replacement))
                .collect(),
        ),
        other => other.clone(),
    }
}
