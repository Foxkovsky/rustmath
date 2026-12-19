//! Low-level verified line builders for inequality derivation steps.

use crate::ast::{
    CalcKind, CalcLine, Confidence, Constraint, DomainGuardItem, Expr, Obligation, RelOp,
    StepDetail, StepKind, SymbolId,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::ineq_extra::{relation, sample_between};
use super::kernels::KernelStep;
use super::poly_extract::rat_expr;

const MAX_CRITICAL_LINES: usize = 6;
const MAX_TEST_SAMPLES: usize = 5;

pub(crate) fn preserved() -> Obligation {
    Obligation::InequalityPreserved {
        scale: None,
        flipped: false,
    }
}

fn conclusion(current: &Expr, rule: &'static str, detail: StepDetail) -> KernelStep {
    KernelStep {
        after: current.clone(),
        obligation: preserved(),
        args: Vec::new(),
        kind: StepKind::Conclusion,
        rule: Some(rule),
        detail: Some(detail),
        substeps: Vec::new(),
    }
}

fn one() -> QuadSurd {
    QuadSurd::from_rat(&Rat::one())
}

/// True for the integer or rational number zero.
pub(crate) fn is_zero(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(value) if value.is_zero())
        || matches!(expr, Expr::Rat(value) if value.is_zero())
}

/// Residual `left - right`, omitting a zero right-hand side.
pub(crate) fn residual_expr(expr: &Expr) -> Option<Expr> {
    let (_, left, right) = relation(expr)?;
    if is_zero(right) {
        return Some(left.clone());
    }
    Some(Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ]))
}

fn critical_lines(current: &Expr, var: &SymbolId, critical: &[QuadSurd]) -> Option<Vec<CalcLine>> {
    let reserved = current.free_symbols();
    let mut lines = Vec::new();
    for (index, point) in critical.iter().take(MAX_CRITICAL_LINES).enumerate() {
        let symbol = SymbolId::new(format!("{}_{}", var.as_str(), index + 1));
        if reserved.contains(&symbol) {
            return None;
        }
        lines.push(CalcLine {
            kind: CalcKind::ExprChain,
            lhs: Some(Expr::Symbol(symbol)),
            var: None,
            formula: None,
            chain: vec![point.to_expr()],
            confidence: Confidence::Proved,
        });
    }
    (!lines.is_empty()).then_some(lines)
}

/// Solve ax+b = −c, 0, c in increasing x order, reversing the levels for a < 0.
pub(super) fn abs_boundaries(
    step: &mut KernelStep,
    var: &SymbolId,
    inner: &crate::poly::UniPoly,
    bound: &Rat,
) {
    let Some(StepDetail::Calculations(lines)) = &mut step.detail else {
        return;
    };
    if !bound.is_positive() || lines.len() != 3 {
        return;
    }
    let (a, b) = (inner.coeff(1), inner.coeff(0));
    let mut levels = [bound.neg_val(), Rat::zero(), bound.clone()];
    if a.is_negative() {
        levels.reverse();
    }
    for (line, level) in lines.iter_mut().zip(levels) {
        let mut raw = rat_expr(&level);
        if !b.is_zero() {
            raw = Expr::add(vec![raw, rat_expr(&b.neg_val())]);
        }
        if a != Rat::one() {
            raw = Expr::mul(vec![raw, Expr::pow(rat_expr(&a), Expr::int(-1))]);
        }
        line.var = Some(var.clone());
        if line.chain.first() != Some(&raw) {
            line.chain.insert(0, raw);
        }
    }
}

fn sample_points(critical: &[QuadSurd]) -> Vec<QuadSurd> {
    let Some(first) = critical.first() else {
        return vec![QuadSurd::from_rat(&Rat::zero())];
    };
    let mut samples = Vec::new();
    if let Ok(value) = first.checked_sub(&one()) {
        samples.push(value);
    }
    for pair in critical.windows(2) {
        if samples.len() >= MAX_TEST_SAMPLES {
            break;
        }
        let [low, high] = pair else { continue };
        if let Ok(value) = sample_between(low, high) {
            samples.push(value);
        }
    }
    if samples.len() < MAX_TEST_SAMPLES
        && let Some(last) = critical.last()
        && let Ok(value) = last.checked_add(&one())
    {
        samples.push(value);
    }
    samples.truncate(MAX_TEST_SAMPLES);
    samples
}

fn test_lines(var: &SymbolId, residual: &Expr, critical: &[QuadSurd]) -> Vec<CalcLine> {
    let mut lines = Vec::new();
    for point in sample_points(critical) {
        let sample = point.to_expr();
        let Some(value) = crate::verify::eval_at_point(residual, var, &point) else {
            continue;
        };
        let value_expr = value.to_expr();
        let mut bindings = std::collections::BTreeMap::new();
        bindings.insert(var.clone(), sample.clone());
        let substituted = super::parametric_helpers::substitute_into(residual, &bindings);
        let reduced = crate::canon::canon(&substituted).unwrap_or_else(|_| substituted.clone());
        let confirmed = reduced.free_symbols().is_empty()
            && crate::verify::eval_at_point(&reduced, var, &point) == Some(value.clone());
        let chain = if reduced == value_expr {
            vec![value_expr]
        } else if confirmed {
            vec![reduced, value_expr]
        } else {
            continue;
        };
        lines.push(CalcLine {
            kind: CalcKind::ExprChain,
            lhs: Some(Expr::FuncCall {
                name: SymbolId::new("f"),
                order: 0,
                args: vec![sample],
            }),
            var: None,
            formula: None,
            chain,
            confidence: Confidence::Proved,
        });
    }
    lines
}

/// Verified critical-point step for a sign-chart inequality.
pub(crate) fn critical_points(
    current: &Expr,
    var: &SymbolId,
    critical: &[QuadSurd],
) -> Option<(Option<&'static str>, KernelStep)> {
    let lines = critical_lines(current, var, critical)?;
    Some((
        Some("ineq_find_critical_points"),
        conclusion(
            current,
            "ineq_find_critical_points",
            StepDetail::Calculations(lines),
        ),
    ))
}

/// Verified interval test-point step for a sign-chart inequality.
pub(crate) fn interval_tests(
    current: &Expr,
    var: &SymbolId,
    residual: &Expr,
    critical: &[QuadSurd],
) -> Option<(Option<&'static str>, KernelStep)> {
    let lines = test_lines(var, residual, critical);
    if lines.is_empty() {
        return None;
    }
    Some((
        Some("ineq_test_intervals"),
        conclusion(
            current,
            "ineq_test_intervals",
            StepDetail::Calculations(lines),
        ),
    ))
}

/// Combined critical-point and interval-test lines for one exponential step.
pub(crate) fn exp_compare_step(
    current: &Expr,
    var: &SymbolId,
    residual: &Expr,
    critical: &[QuadSurd],
) -> Option<(Option<&'static str>, KernelStep)> {
    let mut lines = critical_lines(current, var, critical)?;
    lines.extend(test_lines(var, residual, critical));
    Some((
        Some("ineq_exp_compare_exponents"),
        conclusion(
            current,
            "ineq_exp_compare_exponents",
            StepDetail::Calculations(lines),
        ),
    ))
}

/// Same-base exponential rewrite note `C = b^k`.
pub(crate) fn exp_same_base(
    current: &Expr,
    base: &Expr,
    log: &QuadSurd,
    constant: &Expr,
) -> Option<(Option<&'static str>, KernelStep)> {
    // The exact checker cannot fold `b^k` inside a transcendental residual, so
    // the rewrite is presented as a verified constant-equality note.
    let same_base = Expr::pow(base.clone(), log.to_expr());
    if same_base == *constant {
        return None;
    }
    let line = CalcLine {
        kind: CalcKind::ExprChain,
        lhs: None,
        var: None,
        formula: None,
        chain: vec![same_base, constant.clone()],
        confidence: Confidence::Proved,
    };
    Some((
        Some("ineq_exp_same_base"),
        conclusion(
            current,
            "ineq_exp_same_base",
            StepDetail::Calculations(vec![line]),
        ),
    ))
}

/// Domain-guard step for a radical/literal-log inequality.
pub(crate) fn domain_guard(
    current: &Expr,
    rule: &'static str,
    constraint: Constraint,
    simplified: Vec<Expr>,
) -> (Option<&'static str>, KernelStep) {
    let item = DomainGuardItem {
        constraint,
        simplified,
    };
    (
        Some(rule),
        conclusion(current, rule, StepDetail::DomainGuards(vec![item])),
    )
}

/// Appends guards that are not already present.
pub(crate) fn merge_guards(guards: &mut Vec<Constraint>, extra: Vec<Constraint>) {
    for guard in extra {
        if !guards.contains(&guard) {
            guards.push(guard);
        }
    }
}

/// Simplifies a linear domain guard into `x >= r` / `x > r` form.
pub(crate) fn simplified_linear_guard(
    expr: &Expr,
    var: &SymbolId,
    when_positive: RelOp,
    when_negative: RelOp,
) -> Vec<Expr> {
    let Ok(Some(coefficients)) = super::poly_extract::expression_coefficients(expr, var) else {
        return Vec::new();
    };
    if coefficients.keys().any(|degree| *degree > 1) {
        return Vec::new();
    }
    let slope = coefficients.get(&1).cloned().unwrap_or_else(Rat::zero);
    if slope.is_zero() {
        return Vec::new();
    }
    let constant = coefficients.get(&0).cloned().unwrap_or_else(Rat::zero);
    let Ok(root) = constant.neg_val().checked_div(&slope) else {
        return Vec::new();
    };
    let op = if slope.is_positive() {
        when_positive
    } else {
        when_negative
    };
    vec![Expr::rel(op, Expr::Symbol(var.clone()), rat_expr(&root))]
}
