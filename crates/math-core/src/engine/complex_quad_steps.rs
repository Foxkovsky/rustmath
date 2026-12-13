//! Textbook intermediate steps for complex quadratic equations.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{
    Answer, AssignRole, CalcKind, CalcLine, Confidence, Constraint, Expr, Obligation, RelOp,
    StepDetail, StepKind, SymbolId, Unsupported,
};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::complex_quad_lines::{
    calc_line, complex_formula_lines, pure_sqrt_lines, real_formula_lines,
};
use super::eval_chain;
use super::kernels::{KernelOutcome, KernelStep};
use super::m1_quad_steps;
use super::plan;
use super::poly_extract::{num_error, rat_expr};

/// Builds a full textbook complex root derivation for a univariate polynomial.
#[allow(clippy::too_many_arguments)]
pub(crate) fn build_steps(
    poly: &UniPoly,
    var: &SymbolId,
    current: &Expr,
    problem: &Expr,
    direct: bool,
    guards: Vec<Constraint>,
    obligation: Obligation,
    answer: Answer,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if !direct {
        return Ok(None);
    }
    match poly.degree() {
        Some(2) => build_quadratic(poly, var, current, problem, guards, obligation, answer),
        Some(deg) if deg >= 3 => super::complex_poly_steps::build_higher_degree(
            poly, var, current, guards, obligation, answer,
        ),
        _ => Ok(None),
    }
}

pub(super) fn build_quadratic(
    poly: &UniPoly,
    var: &SymbolId,
    current: &Expr,
    problem: &Expr,
    guards: Vec<Constraint>,
    obligation: Obligation,
    answer: Answer,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let (a_raw, b_raw, c_raw) = (poly.coeff(2), poly.coeff(1), poly.coeff(0));
    let cleared = m1_quad_steps::clear_rational_coeffs(&a_raw, &b_raw, &c_raw);
    let (lcd, (a, b, c)) = match cleared {
        Some((factor, scaled)) => (Some(factor), scaled),
        None => (None, (a_raw, b_raw, c_raw)),
    };
    if b.is_zero() && !c.is_zero() {
        return build_pure_quadratic(
            var, current, problem, lcd, &a, &c, guards, obligation, answer,
        );
    }
    build_general_quadratic(
        var, current, problem, lcd, &a, &b, &c, guards, obligation, answer,
    )
}

#[allow(clippy::too_many_arguments)]
fn build_pure_quadratic(
    var: &SymbolId,
    current: &Expr,
    problem: &Expr,
    lcd: Option<i64>,
    a: &Rat,
    c: &Rat,
    guards: Vec<Constraint>,
    obligation: Obligation,
    answer: Answer,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let mut steps = Vec::new();
    let mut state = current.clone();
    if let Some(factor) = lcd {
        let cleared_eq = Expr::rel(RelOp::Eq, std_poly(var, a, &Rat::zero(), c), Expr::int(0));
        if distinct(&state, &cleared_eq) {
            steps.push(transform(
                "linear_clear_denominators",
                cleared_eq.clone(),
                Obligation::EqScale {
                    factor: Expr::int(factor),
                },
                vec![Expr::int(factor)],
            ));
            state = cleared_eq;
        }
    }
    let rhs_unscaled = c.neg_val();
    let isolated = Expr::rel(RelOp::Eq, quad_term(var, a), rat_expr(&rhs_unscaled));
    let monic_rhs = rhs_unscaled.checked_div(a).map_err(num_error)?;
    let monic_eq = Expr::rel(
        RelOp::Eq,
        Expr::pow(Expr::Symbol(var.clone()), Expr::int(2)),
        rat_expr(&monic_rhs),
    );
    if distinct(&state, &monic_eq) {
        if distinct(&state, &isolated) {
            steps.push(transform(
                "move_const_right",
                isolated.clone(),
                Obligation::EqAddSub,
                vec![rat_expr(c)],
            ));
            state = isolated;
        }
        if !a.is_one() && distinct(&state, &monic_eq) {
            steps.push(transform(
                "divide_leading_coeff",
                monic_eq.clone(),
                Obligation::EqScale {
                    factor: rat_expr(a),
                },
                vec![rat_expr(a)],
            ));
            state = monic_eq;
        }
    }
    let lines = pure_sqrt_lines(current, problem, var, &monic_rhs)?;
    steps.push(conclusion(
        "complex_quad_pure_sqrt",
        state,
        obligation,
        Vec::new(),
        Some(StepDetail::Calculations(lines)),
    ));
    Ok(assemble_with_guards(steps, answer, guards))
}

#[allow(clippy::too_many_arguments)]
fn build_general_quadratic(
    var: &SymbolId,
    current: &Expr,
    problem: &Expr,
    lcd: Option<i64>,
    a: &Rat,
    b: &Rat,
    c: &Rat,
    guards: Vec<Constraint>,
    obligation: Obligation,
    answer: Answer,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let mut steps = Vec::new();
    let mut state = current.clone();
    let std_eq = Expr::rel(RelOp::Eq, std_poly(var, a, b, c), Expr::int(0));
    if distinct(&state, &std_eq) {
        let (rule, obl, args) = match lcd {
            Some(factor) => (
                "linear_clear_denominators",
                Obligation::EqScale {
                    factor: Expr::int(factor),
                },
                vec![Expr::int(factor)],
            ),
            None => ("quad_standard_form", Obligation::EqAddSub, Vec::new()),
        };
        steps.push(transform(rule, std_eq.clone(), obl, args));
        state = std_eq;
    }
    let syms = m1_quad_steps::meta_symbols(&state, problem, &["a", "b", "c", "A", "B", "C"], 3);
    let Some(d_sym) =
        m1_quad_steps::meta_symbols(&state, problem, &["D", "Delta", "disc"], 1).pop()
    else {
        return Ok(None);
    };
    if syms.len() < 3 {
        return Ok(None);
    }
    let (a_sym, b_sym, c_sym) = (&syms[0], &syms[1], &syms[2]);
    steps.push(identify_step(&state, a_sym, b_sym, c_sym, a, b, c));
    let disc = plan::discriminant(a, b, c)?;
    steps.push(discriminant_step(
        &state, a_sym, b_sym, c_sym, &d_sym, a, b, c, &disc,
    ));
    let (rule, lines) = if disc.is_negative() {
        (
            "complex_quad_formula",
            complex_formula_lines(&state, problem, var, a_sym, b_sym, &d_sym, a, b, &disc)?,
        )
    } else if disc.is_zero() {
        (
            "quad_formula_double_root",
            real_formula_lines(&state, problem, var, a_sym, b_sym, &d_sym, a, b, &disc)?,
        )
    } else {
        (
            "quad_formula_two_real",
            real_formula_lines(&state, problem, var, a_sym, b_sym, &d_sym, a, b, &disc)?,
        )
    };
    steps.push(conclusion(
        rule,
        state,
        obligation,
        Vec::new(),
        Some(StepDetail::Calculations(lines)),
    ));
    Ok(assemble_with_guards(steps, answer, guards))
}

fn identify_step(
    state: &Expr,
    a_sym: &SymbolId,
    b_sym: &SymbolId,
    c_sym: &SymbolId,
    a: &Rat,
    b: &Rat,
    c: &Rat,
) -> KernelStep {
    let assign = |degree: u8, sym: &SymbolId, value: &Rat| CalcLine {
        kind: CalcKind::Assign {
            role: AssignRole::PolyCoeff { degree },
        },
        lhs: Some(Expr::Symbol(sym.clone())),
        var: None,
        formula: None,
        chain: vec![rat_expr(value)],
        confidence: Confidence::Proved,
    };
    conclusion(
        "quad_identify_coeffs",
        state.clone(),
        Obligation::EqAddSub,
        vec![rat_expr(a), rat_expr(b), rat_expr(c)],
        Some(StepDetail::Calculations(vec![
            assign(2, a_sym, a),
            assign(1, b_sym, b),
            assign(0, c_sym, c),
        ])),
    )
}

#[allow(clippy::too_many_arguments)]
fn discriminant_step(
    state: &Expr,
    a_sym: &SymbolId,
    b_sym: &SymbolId,
    c_sym: &SymbolId,
    d_sym: &SymbolId,
    a: &Rat,
    b: &Rat,
    c: &Rat,
    disc: &Rat,
) -> KernelStep {
    let formula = Expr::add(vec![
        Expr::pow(Expr::Symbol(b_sym.clone()), Expr::int(2)),
        Expr::mul(vec![
            Expr::int(-4),
            Expr::Symbol(a_sym.clone()),
            Expr::Symbol(c_sym.clone()),
        ]),
    ]);
    let bindings = BTreeMap::from([
        (a_sym.clone(), rat_expr(a)),
        (b_sym.clone(), rat_expr(b)),
        (c_sym.clone(), rat_expr(c)),
    ]);
    let disc_expr = rat_expr(disc);
    let chain = eval_chain::subst_eval_chain(&formula, &bindings, &disc_expr);
    let rule = if disc.is_negative() {
        "quad_discriminant_complex"
    } else {
        "quad_discriminant"
    };
    conclusion(
        rule,
        state.clone(),
        Obligation::EqAddSub,
        vec![disc_expr],
        Some(StepDetail::Calculations(vec![calc_line(
            Some(Expr::Symbol(d_sym.clone())),
            chain,
        )])),
    )
}

fn std_poly(var: &SymbolId, a: &Rat, b: &Rat, c: &Rat) -> Expr {
    let mut terms = vec![quad_term(var, a)];
    if !b.is_zero() {
        let lin = if b.is_one() {
            Expr::Symbol(var.clone())
        } else {
            Expr::mul(vec![rat_expr(b), Expr::Symbol(var.clone())])
        };
        terms.push(lin);
    }
    if !c.is_zero() {
        terms.push(rat_expr(c));
    }
    Expr::add(terms)
}

fn quad_term(var: &SymbolId, a: &Rat) -> Expr {
    let sq = Expr::pow(Expr::Symbol(var.clone()), Expr::int(2));
    if a.is_one() {
        sq
    } else {
        Expr::mul(vec![rat_expr(a), sq])
    }
}

pub(super) fn distinct(left: &Expr, right: &Expr) -> bool {
    crate::display_ast::expr_to_display(left) != crate::display_ast::expr_to_display(right)
}

pub(super) fn transform(
    rule: &'static str,
    after: Expr,
    obligation: Obligation,
    args: Vec<Expr>,
) -> KernelStep {
    KernelStep {
        after,
        obligation,
        args,
        kind: StepKind::Transform,
        rule: Some(rule),
        detail: None,
        substeps: Vec::new(),
    }
}

pub(super) fn conclusion(
    rule: &'static str,
    after: Expr,
    obligation: Obligation,
    args: Vec<Expr>,
    detail: Option<StepDetail>,
) -> KernelStep {
    KernelStep {
        after,
        obligation,
        args,
        kind: StepKind::Conclusion,
        rule: Some(rule),
        detail,
        substeps: Vec::new(),
    }
}

pub(super) fn assemble_with_guards(
    mut steps: Vec<KernelStep>,
    answer: Answer,
    guards: Vec<Constraint>,
) -> Option<KernelOutcome> {
    if steps.is_empty() {
        return None;
    }
    let first = steps.remove(0);
    Some(KernelOutcome {
        step: first,
        answer: Some(answer),
        guards,
        extra_steps: steps.into_iter().map(|s| (None, s)).collect(),
    })
}
