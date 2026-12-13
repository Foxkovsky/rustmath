//! Stepwise integer powers of complex numbers and the imaginary unit.

#![forbid(unsafe_code)]

use crate::ast::{CalcKind, CalcLine, Confidence, Expr, MathConst, StepDetail};

use super::complex;
use super::kernels::KernelStep;
use super::m4_complex_arith_steps::{foil_grouped, foil_raw, push_if_new};
use super::m4_complex_steps::{imaginary_square, product, split};

/// Builds stepwise rewrites for `(a + bi)^n` or `i^n`.
pub(super) fn power_steps(problem: &Expr, rectangle: &Expr) -> Option<Vec<KernelStep>> {
    let Expr::Pow(base, exp) = problem else {
        return None;
    };
    let Expr::Int(val) = exp.as_ref() else {
        return None;
    };
    let power = val.to_i64()?;
    if matches!(base.as_ref(), Expr::Const(MathConst::I)) && power.abs() > 2 {
        return unit_i_power_steps(problem, rectangle, power);
    }
    let parts = split(base, 0)?;
    if power < 0 {
        let positive = Expr::pow(base.as_ref().clone(), Expr::int(-power));
        let reciprocal = Expr::pow(positive, Expr::int(-1));
        let mut steps = Vec::new();
        push_if_new(
            &mut steps,
            problem,
            rectangle,
            reciprocal,
            "complex_power_split",
            None,
        );
        return (!steps.is_empty()).then_some(steps);
    }
    if !(2..=8).contains(&power) {
        return None;
    }
    let steps = if power == 2 {
        square_power_steps(problem, rectangle, &parts)
    } else if power % 2 == 0 {
        even_power_steps(problem, rectangle, base, &parts, power)?
    } else {
        odd_power_steps(problem, rectangle, base, power)?
    };
    (!steps.is_empty()).then_some(steps)
}

fn square_power_steps(problem: &Expr, rectangle: &Expr, parts: &(Expr, Expr)) -> Vec<KernelStep> {
    let mut steps = Vec::new();
    let expanded = foil_raw(parts, parts);
    push_if_new(
        &mut steps,
        problem,
        rectangle,
        expanded,
        "complex_foil_expand",
        None,
    );
    let grouped = foil_grouped(parts, parts);
    let detail = Some(StepDetail::Calculations(vec![imaginary_square()]));
    push_if_new(
        &mut steps,
        problem,
        rectangle,
        grouped,
        "complex_substitute_i_sq",
        detail,
    );
    steps
}

fn even_power_steps(
    problem: &Expr,
    rectangle: &Expr,
    base: &Expr,
    parts: &(Expr, Expr),
    power: i64,
) -> Option<Vec<KernelStep>> {
    let half = power / 2;
    let sq_expr = Expr::pow(base.clone(), Expr::int(2));
    let sq_val = complex::eval(&sq_expr, 0).ok()?;
    let sq_rect = complex::complex_expr(&sq_val.re, &sq_val.im);
    let sq_detail = Some(StepDetail::Calculations(vec![imaginary_square()]));
    let mut steps = Vec::new();
    push_if_new(
        &mut steps,
        problem,
        rectangle,
        Expr::pow(sq_expr, Expr::int(half)),
        "complex_power_split",
        None,
    );
    push_if_new(
        &mut steps,
        problem,
        rectangle,
        Expr::pow(foil_raw(parts, parts), Expr::int(half)),
        "complex_foil_expand",
        None,
    );
    push_if_new(
        &mut steps,
        problem,
        rectangle,
        Expr::pow(sq_rect, Expr::int(half)),
        "complex_substitute_i_sq",
        sq_detail,
    );
    Some(steps)
}

fn odd_power_steps(
    problem: &Expr,
    rectangle: &Expr,
    base: &Expr,
    power: i64,
) -> Option<Vec<KernelStep>> {
    let even = power - 1;
    let even_pow = Expr::pow(base.clone(), Expr::int(even));
    let even_val = complex::eval(&even_pow, 0).ok()?;
    let even_rect = complex::complex_expr(&even_val.re, &even_val.im);
    let sq_detail = Some(StepDetail::Calculations(vec![imaginary_square()]));
    let mut steps = Vec::new();
    push_if_new(
        &mut steps,
        problem,
        rectangle,
        product(vec![even_pow, base.clone()]),
        "complex_power_split",
        None,
    );
    push_if_new(
        &mut steps,
        problem,
        rectangle,
        product(vec![even_rect, base.clone()]),
        "complex_substitute_i_sq",
        sq_detail,
    );
    Some(steps)
}

fn unit_i_power_steps(problem: &Expr, rectangle: &Expr, power: i64) -> Option<Vec<KernelStep>> {
    let rem = power.rem_euclid(4);
    let q = (power - rem) / 4;
    if q == 0 {
        return None;
    }
    let i_sym = Expr::constant(MathConst::I);
    let cycle = Expr::pow(i_sym.clone(), Expr::int(4));
    let cycle_pow = if q == 1 {
        cycle.clone()
    } else {
        Expr::pow(cycle.clone(), Expr::int(q))
    };
    let split_expr = match rem {
        0 => cycle_pow,
        1 => product(vec![cycle_pow, i_sym]),
        _ => product(vec![cycle_pow, Expr::pow(i_sym, Expr::int(rem))]),
    };
    let cycle_line = CalcLine {
        kind: CalcKind::ExprChain,
        lhs: None,
        var: None,
        formula: None,
        chain: vec![cycle, Expr::int(1)],
        confidence: Confidence::Proved,
    };
    let mut steps = Vec::new();
    push_if_new(
        &mut steps,
        problem,
        rectangle,
        split_expr,
        "complex_power_split",
        Some(StepDetail::Calculations(vec![cycle_line])),
    );
    (!steps.is_empty()).then_some(steps)
}
