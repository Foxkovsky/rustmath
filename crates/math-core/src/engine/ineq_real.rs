//! Present a checked comparison as exact legacy intervals and a sign chart.

use super::{alg_eq, ineq_roots::finish, kernels::KernelOutcome, radical_eq::expression_guards};
use crate::ast::{
    Answer, BaseSet, Bound, Confidence, Constraint, CriticalPoint, Domain, DomainGuardItem,
    Endpoint, Expr, FuncKind, Interval, MethodId, Obligation, Opts, RealOrderProof, RelOp, Report,
    RuleId, SignInterval, Solution, Step, StepDetail, SymbolId, Unsupported,
    real_order::{rational, request, selected, sign},
};
use crate::canon::surd::QuadSurd;
use crate::poly::{algebra_order, unipoly::UniPoly};
use math_cert::real::{self, Cell, Order, Point, Witness};

/// Only actual boundaries need to fit the presentation vocabulary. The
/// defining polynomial can have unrelated factors and additional roots.
fn display(point: &Point) -> Option<QuadSurd> {
    match point {
        Point::Rational { value } => Some(QuadSurd::from_rat(&rational(value)?)),
        Point::Isolated {
            lower,
            upper,
            polynomial,
        } => {
            let lo = QuadSurd::from_rat(&rational(lower)?);
            let hi = QuadSurd::from_rat(&rational(upper)?);
            let p = UniPoly::from_coeffs(
                polynomial
                    .iter()
                    .map(|q| rational(q))
                    .collect::<Option<_>>()?,
            )
            .ok()?;
            alg_eq::real_roots(&p)
                .ok()?
                .roots
                .into_iter()
                .find_map(|(expr, _)| {
                    let q = QuadSurd::try_from_expr(&expr).ok()??;
                    (lo.cmp_real(&q).ok()?.is_lt() && q.cmp_real(&hi).ok()?.is_lt()).then_some(q)
                })
        }
    }
}

fn intervals(op: RelOp, cells: &[Cell], w: &Witness) -> Option<Vec<Interval>> {
    let mut lower = selected(op, cells.first()?.order).then(Bound::neg_inf);
    let mut output = Vec::new();
    for (i, pair) in cells.windows(2).enumerate() {
        let left = selected(op, pair[0].order);
        let right = selected(op, pair[1].order);
        if left == right {
            continue;
        }
        let x = display(w.points.get(i / 2)?)?.to_expr();
        let include = if i % 2 == 0 { right } else { left };
        let end = if include {
            Bound::closed(x)
        } else {
            Bound::open(x)
        };
        if right {
            lower = Some(end);
        } else {
            output.push(Interval::new(lower.take()?, end).ok()?);
        }
    }
    if let Some(lo) = lower {
        output.push(Interval::new(lo, Bound::pos_inf()).ok()?);
    }
    Some(output)
}

/// Only redundant cuts between cells of the same order can disappear.
/// The displayed samples illustrate a gap. Replay proves its entire sign.
fn chart(var: &SymbolId, op: RelOp, cells: &[Cell], w: &Witness) -> Option<StepDetail> {
    let mut points = Vec::new();
    let mut values = Vec::new();
    let mut orders = Vec::new();
    for (i, triple) in cells.windows(3).step_by(2).enumerate() {
        let at = triple[1].order;
        if triple[0].order == at && triple[2].order == at {
            continue;
        }
        let value = display(w.points.get(i)?)?;
        orders.push(triple[0].order);
        points.push(CriticalPoint {
            value: value.to_expr(),
            is_pole: at == Order::Unavailable,
            included: selected(op, at),
            // Each distinct point occurs once on the square-free axis.
            multiplicity: 1,
        });
        values.push(value);
    }
    orders.push(cells.last()?.order);
    let intervals = super::m2_sign_chart::chart_ranges(values.iter())
        .ok()?
        .into_iter()
        .zip(orders)
        .map(|((lower, upper, sample), order)| SignInterval {
            lower,
            upper,
            test_point: Some(sample.to_expr()),
            test_value: None,
            sign: sign(order),
            selected: selected(op, order),
        })
        .collect();
    Some(StepDetail::SignChart {
        var: var.clone(),
        points,
        intervals,
    })
}

pub(super) struct Partition {
    pub(super) intervals: Vec<Interval>,
    pub(super) witness: Witness,
    op: RelOp,
    cells: Vec<Cell>,
}

pub(super) fn partition(problem: &Expr, var: &SymbolId) -> Option<Partition> {
    let (op, query) = request(problem, var)?;
    let witness = algebra_order::propose(&query)?;
    let report = real::replay(&query, &witness, real::Limits::default()).ok()?;
    let intervals = intervals(op, &report.cells, &witness)?;
    Some(Partition {
        intervals,
        witness,
        op,
        cells: report.cells,
    })
}

// Some valid constants lie outside the quadratic field used by the
// legacy domain checker. Record the original guards in that case too.
fn constant_bases(expr: &Expr, guards: &mut Vec<Constraint>) {
    if let Expr::Func(FuncKind::Log, args) = expr
        && let [_, base] = args.as_slice()
        && base.free_symbols().is_empty()
        && QuadSurd::try_from_expr(base).ok().flatten().is_none()
    {
        guards.push(Constraint::positive(base.clone()));
        guards.push(Constraint::non_zero(Expr::add(vec![
            base.clone(),
            Expr::int(-1),
        ])));
    }
    let _ = expr.any_child(|child| {
        constant_bases(child, guards);
        false
    });
}

pub(super) fn finish_order(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
    answer: Vec<Interval>,
    proof: RealOrderProof,
    detail: Option<StepDetail>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let mut guards = expression_guards(problem, var);
    constant_bases(problem, &mut guards);
    let Some(mut out) = finish(current, var, answer, guards)? else {
        return Ok(None);
    };
    out.step.obligation = Obligation::RealOrder(Box::new(proof));
    out.step.detail = detail;
    Ok(Some(out))
}

pub(super) fn solve(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(p) = partition(problem, var) else {
        return Ok(None);
    };
    let detail = chart(var, p.op, &p.cells, &p.witness);
    finish_order(
        current,
        problem,
        var,
        p.intervals,
        RealOrderProof::Direct(p.witness),
        detail,
    )
}

fn equation_target(input: &Expr, opts: &Opts) -> Option<SymbolId> {
    if opts.allow_complex()
        || opts.deriv_order().is_some()
        || opts.area_mode()
        || opts.analysis_mode().is_some()
        || opts.method().is_some()
        || !matches!(input, Expr::Rel(RelOp::Eq, _, _))
    {
        return None;
    }
    let syms = input.free_symbols();
    let var = (syms.len() == 1)
        .then(|| syms.into_iter().next())
        .flatten()?;
    (!opts.target_var().is_some_and(|t| t != &var)).then_some(var)
}

fn has_const_base_var_exp(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Pow(b, e) if !b.free_symbols().contains(var) && e.free_symbols().contains(var) => {
            true
        }
        _ => expr.any_child(|c| has_const_base_var_exp(c, var)),
    }
}

fn has_log(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Func(FuncKind::Ln | FuncKind::Log10 | FuncKind::Log, _)
    ) || expr.any_child(has_log)
}

fn equation_domain(input: &Expr, var: &SymbolId) -> Domain {
    let mut guards = expression_guards(input, var);
    constant_bases(input, &mut guards);
    let mut domain = Domain::real();
    for g in guards {
        domain.insert(g);
    }
    domain
}

fn simplified_guard(constraint: &Constraint, var: &SymbolId) -> Vec<Expr> {
    if matches!(constraint.expr(), Expr::Symbol(s) if s == var) {
        return Vec::new();
    }
    match constraint {
        Constraint::NonNegative(e) => {
            super::ineq_steps_build::simplified_linear_guard(e, var, RelOp::Ge, RelOp::Le)
        }
        Constraint::Positive(e) => {
            super::ineq_steps_build::simplified_linear_guard(e, var, RelOp::Gt, RelOp::Lt)
        }
        Constraint::Negative(e) => {
            super::ineq_steps_build::simplified_linear_guard(e, var, RelOp::Lt, RelOp::Gt)
        }
        Constraint::NonZero(e) => {
            super::ineq_steps_build::simplified_linear_guard(e, var, RelOp::Neq, RelOp::Neq)
        }
        Constraint::Zero(e) => {
            super::ineq_steps_build::simplified_linear_guard(e, var, RelOp::Eq, RelOp::Eq)
        }
    }
}

fn equation_domain_step(input: &Expr, var: &SymbolId, domain: &Domain) -> Option<Step> {
    let items: Vec<DomainGuardItem> = domain
        .constraints
        .iter()
        .filter(|c| c.expr().free_symbols().contains(var))
        .map(|c| DomainGuardItem {
            constraint: c.clone(),
            simplified: simplified_guard(c, var),
        })
        .collect();
    if items.is_empty() {
        return None;
    }
    let mut step = Step::conclusion(
        RuleId::new("kernel_collect_domain"),
        input.clone(),
        input.clone(),
        Obligation::EqAddSub,
        Confidence::Proved,
        Vec::new(),
    );
    step.detail = Some(StepDetail::DomainGuards(items));
    Some(step)
}

/// Solves a one-variable real equation via an independently replayed real-line partition.
///
/// The partition certifies set membership rather than algebraic multiplicity, so finite
/// solution sets are represented as closed point intervals `[r, r]` and empty sets as
/// `Answer::NoSolution { base_set: BaseSet::Real }`.
pub(super) fn solve_equation(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Some(var) = equation_target(input, opts) else {
        return Ok(None);
    };
    let Some(p) = partition(input, &var) else {
        return Ok(None);
    };
    let detail = chart(&var, p.op, &p.cells, &p.witness);
    let answer = if p.intervals.is_empty() {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        }
    } else {
        Answer::IntervalSet {
            var: var.clone(),
            intervals: p.intervals,
        }
    };
    let method = if super::classify_helpers::contains_any_radical(input) {
        MethodId::RadicalEqIsolateSquare
    } else if !has_log(input) && has_const_base_var_exp(input, &var) {
        MethodId::ExponentialEqStandard
    } else {
        MethodId::InequalitySignChart
    };
    let domain = equation_domain(input, &var);
    let mut steps = Vec::with_capacity(2);
    if let Some(guard_step) = equation_domain_step(input, &var, &domain) {
        steps.push(guard_step);
    }
    let mut step = Step::conclusion(
        RuleId::new("ineq_find_critical_points"),
        input.clone(),
        input.clone(),
        Obligation::RealOrder(Box::new(RealOrderProof::Direct(p.witness))),
        Confidence::Proved,
        Vec::new(),
    );
    step.detail = detail;
    steps.push(step);
    let solution = Solution {
        problem: input.clone(),
        method,
        target_vars: vec![var.clone()],
        steps,
        answer,
        alternatives: Vec::new(),
        domain,
        confidence: Confidence::Proved,
        alternative_eligible_count: 1,
    };
    let report = crate::verify::verify(&solution);
    Ok(report.passed().then_some((solution, report)))
}

/// Extracts exact finite points from an `Answer::IntervalSet` of closed point intervals `[r, r]`.
pub(in crate::engine) fn point_intervals(ans: &Answer) -> Option<Vec<Expr>> {
    match ans {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => Some(Vec::new()),
        Answer::IntervalSet { intervals, .. } => {
            let mut out = Vec::with_capacity(intervals.len());
            for iv in intervals {
                if !iv.lower().is_inclusive() || !iv.upper().is_inclusive() {
                    return None;
                }
                match (iv.lower().endpoint(), iv.upper().endpoint()) {
                    (Endpoint::Finite(lo), Endpoint::Finite(hi)) if lo == hi => {
                        out.push(lo.clone());
                    }
                    _ => return None,
                }
            }
            Some(out)
        }
        _ => None,
    }
}

fn extract_inner_real_order(inner: &Solution) -> Option<(Witness, Vec<Expr>, Expr)> {
    let last = inner.steps.last()?;
    let Obligation::RealOrder(ref proof) = last.obligation else {
        return None;
    };
    let (w, mut pts) = match proof.as_ref() {
        RealOrderProof::Direct(w) => (w.clone(), point_intervals(&inner.answer)?),
        RealOrderProof::Filtered { witness, discarded } => {
            let mut all = point_intervals(&inner.answer)?;
            all.extend(discarded.iter().cloned());
            let mut pairs: Vec<(QuadSurd, Expr)> = all
                .into_iter()
                .map(|e| Some((QuadSurd::try_from_expr(&e).ok()??, e)))
                .collect::<Option<Vec<_>>>()?;
            pairs.sort_by(|(a, _), (b, _)| a.cmp_real(b).unwrap_or(core::cmp::Ordering::Equal));
            (witness.clone(), pairs.into_iter().map(|(_, e)| e).collect())
        }
        _ => return None,
    };
    pts.dedup();
    Some((w, pts, last.before.clone()))
}

/// Wraps injective reduction step(s) whose inner equation was proved by `RealOrder`.
#[allow(clippy::too_many_arguments)]
pub(super) fn finish_filtered_real_order(
    input: &Expr,
    _reduced: Expr,
    var: SymbolId,
    inner: &Solution,
    _domain: Domain,
    mut prefix_steps: Vec<Step>,
    method: MethodId,
) -> Option<(Solution, Report)> {
    let (witness, points, leaf_eq) = extract_inner_real_order(inner)?;
    if inner.steps.len() > 1 {
        prefix_steps.extend(
            inner.steps[..inner.steps.len() - 1]
                .iter()
                .filter(|s| matches!(s.obligation, Obligation::ApplyInjective { .. }))
                .cloned(),
        );
    }
    let domain = equation_domain(input, &var);
    let mut kept = Vec::new();
    let mut discarded = Vec::new();
    for expr in points {
        let pt = QuadSurd::try_from_expr(&expr).ok()??;
        if crate::verify::violated_constraint(&domain, input, &var, &pt).is_some() {
            discarded.push(expr);
        } else {
            kept.push(Interval::new(Bound::closed(expr.clone()), Bound::closed(expr)).ok()?);
        }
    }
    let answer = if kept.is_empty() {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        }
    } else {
        Answer::IntervalSet {
            var: var.clone(),
            intervals: kept,
        }
    };
    prefix_steps.push(Step::conclusion(
        RuleId::new("kernel_filter_domain_roots"),
        leaf_eq.clone(),
        leaf_eq,
        Obligation::RealOrder(Box::new(RealOrderProof::Filtered { witness, discarded })),
        Confidence::Proved,
        Vec::new(),
    ));
    let sol = Solution {
        problem: input.clone(),
        method,
        steps: prefix_steps,
        answer,
        domain,
        confidence: Confidence::Proved,
        alternatives: Vec::new(),
        alternative_eligible_count: 0,
        target_vars: vec![var],
    };
    let rep = crate::verify::verify(&sol);
    rep.passed().then_some((sol, rep))
}
