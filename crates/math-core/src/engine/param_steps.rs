//! Intermediate calculation steps for parametric, absolute and exponential kernels.

use std::collections::BTreeSet;

use crate::ast::{
    Answer, CalcKind, CalcLine, Confidence, Expr, Obligation, RelOp, StepDetail, StepKind,
    SymbolId, Unsupported,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::kernels::KernelStep;
use super::poly_extract::rat_expr;

/// Builds the coefficient-grouping or discriminant step of a parametric equation.
pub(super) fn equation_prefix(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
    degree: u32,
    coefficients: &[MultiPoly],
) -> Option<KernelStep> {
    match degree {
        1 => grouped_step(current, var, coefficients),
        2 => {
            let lines = quadratic_lines(current, problem, var, coefficients)?;
            Some(conclusion(
                current,
                Obligation::EqAddSub,
                "param_quad_discriminant",
                StepDetail::Calculations(lines),
            ))
        }
        _ => None,
    }
}

/// Groups the variable coefficient of a linear parametric equation.
fn grouped_step(current: &Expr, var: &SymbolId, coefficients: &[MultiPoly]) -> Option<KernelStep> {
    let leading = coefficients.get(1)?;
    if leading == &MultiPoly::one()
        && let Expr::Add(terms) = coefficients.first()?.to_expr()
        && let [first, second] = terms.as_slice()
    {
        let target = Expr::Symbol(var.clone());
        let moved = crate::canon::canon(&Expr::mul(vec![Expr::int(-1), second.clone()])).ok()?;
        let after = Expr::rel(RelOp::Eq, Expr::add(vec![target, first.clone()]), moved);
        if !crate::verify::is_no_op(current, &after)
            && matches!(current, Expr::Rel(RelOp::Eq,_,rhs) if **rhs == Expr::int(0))
        {
            return Some(KernelStep {
                after,
                obligation: Obligation::EqAddSub,
                args: vec![second.clone()],
                kind: StepKind::Transform,
                rule: Some("move_const_right"),
                detail: None,
                substeps: Vec::new(),
            });
        }
    }
    if leading.terms().len() < 2 {
        return None;
    }
    let mut terms = vec![Expr::mul(vec![
        leading.to_expr(),
        Expr::Symbol(var.clone()),
    ])];
    if let Some(constant) = coefficients.first().filter(|value| !value.is_zero()) {
        terms.push(constant.to_expr());
    }
    let grouped = Expr::rel(RelOp::Eq, Expr::add(terms), Expr::int(0));
    if crate::display_ast::expr_to_display(&grouped) == crate::display_ast::expr_to_display(current)
        || crate::verify::is_no_op(current, &grouped)
    {
        return None;
    }
    Some(KernelStep {
        after: grouped,
        obligation: Obligation::EqAddSub,
        args: Vec::new(),
        kind: StepKind::Transform,
        rule: Some("param_group_var"),
        detail: None,
        substeps: Vec::new(),
    })
}

fn quadratic_lines(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
    coefficients: &[MultiPoly],
) -> Option<Vec<CalcLine>> {
    let [c, b, a] = coefficients else {
        return None;
    };
    let reserved = reserved_symbols(current, problem);
    let labels = coefficient_labels(&reserved)?;
    Some(vec![
        line(Some(labels.0), var, vec![a.to_expr()]),
        line(Some(labels.1), var, vec![b.to_expr()]),
        line(Some(labels.2), var, vec![c.to_expr()]),
        discriminant_line(&reserved, var, coefficients)?,
    ])
}

/// An unconditional quadratic already has a discriminant row in its prefix.
pub(super) fn quadratic_terminal(
    step: &mut KernelStep,
    var: &SymbolId,
    a: &MultiPoly,
    b: &MultiPoly,
    c: &MultiPoly,
    answer: &Answer,
) {
    let roots = match answer {
        Answer::RootSet { roots, .. } => roots,
        Answer::NoSolution { .. } => {
            step.rule = Some("quad_no_real_roots");
            step.detail = None;
            return;
        }
        _ => return,
    };
    step.rule = Some(if roots.len() == 1 {
        "quad_formula_double_root"
    } else {
        "kernel_apply_quadratic_formula"
    });
    if let Some(lines) = root_substitutions(var, a, b, c, roots) {
        step.detail = Some(StepDetail::Calculations(lines));
    }
}

fn root_substitutions(
    var: &SymbolId,
    a: &MultiPoly,
    b: &MultiPoly,
    c: &MultiPoly,
    roots: &[crate::ast::Root],
) -> Option<Vec<CalcLine>> {
    let denominator = a.as_constant()?.checked_mul(&Rat::from_i64(2)).ok()?;
    let d = super::parametric::discriminant(a, b, c).ok()?;
    let delta = if d.is_zero() {
        Rat::zero()
    } else {
        d.as_constant()?.checked_exact_sqrt().ok()??
    };
    let minus_b = b.checked_neg().ok()?;
    let minus = minus_b
        .checked_sub(&MultiPoly::constant(delta.clone()))
        .ok()?;
    let minus_root = minus
        .checked_scale(&denominator.checked_recip().ok()?)
        .ok()?
        .to_expr();
    let reserved = b.to_expr().free_symbols();
    roots
        .iter()
        .enumerate()
        .map(|(i, root)| {
            let numerator = if delta.is_zero() {
                minus_b.to_expr()
            } else {
                let term = if root.expr == minus_root {
                    delta.neg_val()
                } else {
                    delta.clone()
                };
                Expr::add(vec![minus_b.to_expr(), rat_expr(&term)])
            };
            let quotient = Expr::mul(vec![
                numerator,
                Expr::pow(rat_expr(&denominator), Expr::int(-1)),
            ]);
            let lhs = label(&reserved, &format!("{}_{}", var.as_str(), i + 1))?;
            Some(line(Some(lhs), var, vec![quotient, root.expr.clone()]))
        })
        .collect()
}

/// Builds the leading-coefficient step of a linear parametric inequality.
pub(super) fn inequality_prefix(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
    degree: u32,
    coefficients: &[MultiPoly],
) -> Option<KernelStep> {
    let reserved = reserved_symbols(current, problem);
    let lines = match degree {
        1 => linear_inequality_lines(&reserved, var, coefficients)?,
        2 => vec![discriminant_line(&reserved, var, coefficients)?],
        _ => return None,
    };
    Some(conclusion(
        current,
        Obligation::InequalityPreserved {
            scale: None,
            flipped: false,
        },
        "ineq_param_critical_values",
        StepDetail::Calculations(lines),
    ))
}

fn linear_inequality_lines(
    reserved: &BTreeSet<SymbolId>,
    var: &SymbolId,
    coefficients: &[MultiPoly],
) -> Option<Vec<CalcLine>> {
    let leading = coefficients.get(1)?;
    let mut lines = vec![line(label(reserved, "A"), var, vec![leading.to_expr()])];
    if let Some(root) = parameter_root(leading) {
        let lhs = label(reserved, "p_0")?;
        lines.push(line(Some(lhs), var, vec![root]));
    }
    Some(lines)
}

/// Lists the breakpoints of `|a1*x + b1| + |a2*x + b2| = c`.
pub(super) fn abs_sum_step(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelStep>, Unsupported> {
    if super::abs_eq::split_items(problem, var).is_some() {
        return Ok(None);
    }
    let Some((points, cases)) = abs_breakpoints(problem, var) else {
        return Ok(None);
    };
    let reserved = reserved_symbols(current, problem);
    let mut lines = Vec::new();
    for (index, point) in points.iter().enumerate() {
        let Some(lhs) = label(&reserved, &format!("x_{}", index + 1)) else {
            return Ok(None);
        };
        lines.push(line(Some(lhs), var, vec![point.clone()]));
    }
    lines.extend(cases.into_iter().map(|case| line(None, var, vec![case])));
    Ok(Some(conclusion(
        current,
        Obligation::EqAddSub,
        "abs_sum_critical_points",
        StepDetail::Calculations(lines),
    )))
}

/// Lists the zeros of both moduli of a two-modulus sum.
fn abs_breakpoints(problem: &Expr, var: &SymbolId) -> Option<(Vec<Expr>, Vec<Expr>)> {
    let (left, right) = equation_parts(problem)?;
    let (terms, rhs) = match (left, right) {
        (Expr::Add(items), rhs) if items.len() == 2 => (items, rhs),
        (rhs, Expr::Add(items)) if items.len() == 2 => (items, rhs),
        _ => return None,
    };
    let mut pieces = Vec::new();
    for term in terms {
        let (scale, inner) = super::abs_eq::scaled_abs(term)?;
        let coefficients = super::poly_extract::expression_coefficients(inner, var).ok()??;
        if coefficients.keys().any(|degree| *degree > 1) {
            return None;
        }
        let slope = coefficients.get(&1)?;
        if slope.is_zero() {
            return None;
        }
        let intercept = coefficients.get(&0).cloned().unwrap_or_else(Rat::zero);
        let root = intercept.neg_val().checked_div(slope).ok()?;
        let weight = if slope.is_negative() {
            scale.neg_val()
        } else {
            scale
        };
        pieces.push((root, Expr::mul(vec![rat_expr(&weight), inner.clone()])));
    }
    pieces.sort_by(|a, b| a.0.cmp(&b.0));
    let mut points: Vec<_> = pieces.iter().map(|(root, _)| rat_expr(root)).collect();
    points.dedup();
    let mut cases = Vec::new();
    for index in 0..=points.len() {
        let mut rows = Vec::new();
        let x = Expr::Symbol(var.clone());
        if index > 0 {
            rows.push(Expr::rel(RelOp::Ge, x.clone(), points[index - 1].clone()));
        }
        if let Some(high) = points.get(index) {
            rows.push(Expr::rel(RelOp::Lt, x, high.clone()));
        }
        let terms = pieces
            .iter()
            .map(|(root, term)| {
                if points[..index].contains(&rat_expr(root)) {
                    term.clone()
                } else {
                    Expr::mul(vec![Expr::int(-1), term.clone()])
                }
            })
            .collect();
        let lhs = crate::canon::canon_expand(&Expr::add(terms)).ok()?;
        rows.push(Expr::rel(RelOp::Eq, lhs.clone(), rhs.clone()));
        if let Some(outcome) = super::abs_eq::abs_case_outcome(&lhs, rhs, var) {
            rows.push(outcome);
        }
        cases.push(Expr::System(rows));
    }
    Some((points, cases))
}

fn equation_parts(expr: &Expr) -> Option<(&Expr, &Expr)> {
    match expr {
        Expr::Rel(RelOp::Eq, left, right) => Some((left, right)),
        _ => None,
    }
}

/// Shows the discriminant and positive substitution roots of `A*t^2 + B*t + C = 0`.
pub(super) fn exp_quad_step(current: &Expr, problem: &Expr, var: &SymbolId) -> Option<KernelStep> {
    // Rational exponential equations need the cleared denominator guard on this
    // step, which the terminal filtering step already carries.
    if super::trans_steps::has_exp_denominator(problem) {
        return None;
    }
    let (base, coefficients, slope) =
        super::trans_steps::quadratic_candidate(problem, var).ok()??;
    let [c, b, a] = coefficients.as_slice() else {
        return None;
    };
    let disc = super::trans_steps::quadratic_discriminant(a, b, c)?;
    if disc.is_negative() {
        return None;
    }
    let roots = super::trans_steps::positive_quadratic_roots(a, b, &disc).unwrap_or_default();
    let reserved = reserved_symbols(current, problem);
    let power = super::transcendental_eq::substitution_power(base, &slope, var)?;
    let poly = crate::poly::unipoly::UniPoly::from_coeffs(coefficients.clone()).ok()?;
    let quadratic = Expr::rel(RelOp::Eq, poly.to_expr(&SymbolId::new("t")), Expr::int(0));
    let mut lines = vec![
        line(None, var, vec![quadratic]),
        numeric_discriminant_line(&reserved, var, a, b, c, &disc)?,
    ];
    if !super::transcendental_eq::contains_power(problem, &power) {
        lines.insert(
            0,
            line(
                None,
                var,
                vec![Expr::rel(RelOp::Eq, Expr::sym("t"), power.clone())],
            ),
        );
    }
    for (index, root) in roots.iter().enumerate() {
        let lhs = label(&reserved, &format!("t_{}", index + 1))?;
        lines.push(line(Some(lhs), var, vec![rat_expr(root)]));
    }
    for root in &roots {
        lines.push(line(
            None,
            var,
            vec![Expr::rel(RelOp::Eq, power.clone(), rat_expr(root))],
        ));
    }
    Some(conclusion(
        current,
        Obligation::EqAddSub,
        "exp_quad_roots",
        StepDetail::Calculations(lines),
    ))
}

fn numeric_discriminant_line(
    reserved: &BTreeSet<SymbolId>,
    var: &SymbolId,
    a: &Rat,
    b: &Rat,
    c: &Rat,
    disc: &Rat,
) -> Option<CalcLine> {
    let raw = Expr::add(vec![
        Expr::pow(rat_expr(b), Expr::int(2)),
        Expr::mul(vec![Expr::int(-4), rat_expr(a), rat_expr(c)]),
    ]);
    let lhs = label(reserved, "D")?;
    Some(line(Some(lhs), var, vec![raw, rat_expr(disc)]))
}

fn discriminant_line(
    reserved: &BTreeSet<SymbolId>,
    var: &SymbolId,
    coefficients: &[MultiPoly],
) -> Option<CalcLine> {
    let [c, b, a] = coefficients else {
        return None;
    };
    let raw = Expr::add(vec![
        Expr::pow(b.to_expr(), Expr::int(2)),
        Expr::mul(vec![Expr::int(-4), a.to_expr(), c.to_expr()]),
    ]);
    let simplified = super::parametric::discriminant(a, b, c).ok()?.to_expr();
    let lhs = label(reserved, "D")?;
    Some(line(Some(lhs), var, vec![raw, simplified]))
}

/// Finds the single parameter root where a leading coefficient vanishes.
fn parameter_root(poly: &MultiPoly) -> Option<Expr> {
    let mut symbol: Option<SymbolId> = None;
    let mut linear = Rat::zero();
    let mut constant = Rat::zero();
    for (monomial, coefficient) in poly.terms() {
        match monomial.len() {
            0 => constant = coefficient.clone(),
            1 => {
                let (name, exponent) = monomial.iter().next()?;
                if *exponent != 1 || symbol.as_ref().is_some_and(|prev| prev != name) {
                    return None;
                }
                symbol = Some(name.clone());
                linear = coefficient.clone();
            }
            _ => return None,
        }
    }
    if symbol.is_none() || linear.is_zero() {
        return None;
    }
    let root = constant.neg_val().checked_div(&linear).ok()?;
    Some(rat_expr(&root))
}

fn coefficient_labels(reserved: &BTreeSet<SymbolId>) -> Option<(Expr, Expr, Expr)> {
    let lower = ["a", "b", "c"]
        .iter()
        .all(|name| !reserved.contains(&SymbolId::new(*name)));
    let bases = if lower {
        ["a", "b", "c"]
    } else {
        ["A", "B", "C"]
    };
    Some((
        label(reserved, bases[0])?,
        label(reserved, bases[1])?,
        label(reserved, bases[2])?,
    ))
}

fn reserved_symbols(current: &Expr, problem: &Expr) -> BTreeSet<SymbolId> {
    let mut reserved = problem.free_symbols();
    reserved.extend(current.free_symbols());
    reserved
}

fn label(reserved: &BTreeSet<SymbolId>, base: &str) -> Option<Expr> {
    (0..=3)
        .map(|index| match index {
            0 => SymbolId::new(base),
            suffix => SymbolId::new(format!("{base}_{suffix}")),
        })
        .find(|symbol| !reserved.contains(symbol))
        .map(Expr::Symbol)
}

pub(super) fn line(lhs: Option<Expr>, var: &SymbolId, chain: Vec<Expr>) -> CalcLine {
    let mut chain = chain;
    chain.dedup();
    CalcLine {
        kind: CalcKind::ExprChain,
        lhs,
        var: Some(var.clone()),
        formula: None,
        chain,
        confidence: Confidence::Proved,
    }
}

fn conclusion(
    current: &Expr,
    obligation: Obligation,
    rule: &'static str,
    detail: StepDetail,
) -> KernelStep {
    KernelStep {
        after: current.clone(),
        obligation,
        args: Vec::new(),
        kind: StepKind::Conclusion,
        rule: Some(rule),
        detail: Some(detail),
        substeps: Vec::new(),
    }
}
