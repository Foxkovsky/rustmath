//! Textbook intermediate steps for complex arithmetic and polynomial roots.
//!
//! Every intermediate keeps the original complex value, so it is certified by
//! `ComplexIdentity` or `EqAddSub`; the terminal step carries the answer.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, CalcKind, CalcLine, Confidence, Expr, FuncKind, MathConst, Obligation, StepDetail,
    StepKind, SymbolId,
};

use super::eval_chain;
use super::kernels::{KernelOutcome, KernelStep};

/// Builds one complex identity step.
pub(crate) fn complex_step(after: Expr, check_polar: bool, rule: &'static str) -> KernelStep {
    KernelStep {
        after,
        obligation: Obligation::ComplexIdentity { check_polar },
        args: Vec::new(),
        kind: StepKind::Conclusion,
        rule: Some(rule),
        detail: None,
        substeps: Vec::new(),
    }
}

/// Wraps an ordered step list into a kernel outcome, answer on the last step.
pub(crate) fn assemble(steps: Vec<KernelStep>, answer: Option<Answer>) -> Option<KernelOutcome> {
    let mut iter = steps.into_iter();
    let step = iter.next()?;
    Some(KernelOutcome {
        step,
        answer,
        guards: Vec::new(),
        extra_steps: iter.map(|item| (None, item)).collect(),
    })
}

/// True when two expressions differ both structurally and visually.
pub(crate) fn distinct(left: &Expr, right: &Expr) -> bool {
    left != right
        && crate::display_ast::expr_to_display(left) != crate::display_ast::expr_to_display(right)
        && left.to_string() != right.to_string()
}

pub(super) fn zero() -> Expr {
    Expr::int(0)
}

pub(super) fn is_zero(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(value) if value.is_zero())
        || matches!(expr, Expr::Rat(value) if value.is_zero())
}

pub(super) fn add_expr(left: Expr, right: Expr) -> Expr {
    if is_zero(&left) {
        return right;
    }
    if is_zero(&right) {
        return left;
    }
    Expr::add(vec![left, right])
}

pub(super) fn neg_expr(expr: Expr) -> Expr {
    if is_zero(&expr) {
        return expr;
    }
    match expr {
        Expr::Int(value) => Expr::Int(value.neg_val()),
        Expr::Rat(value) => Expr::Rat(value.neg_val()),
        Expr::Mul(mut items) if matches!(items.first(), Some(Expr::Int(v)) if v.to_i64() == Some(-1)) =>
        {
            items.remove(0);
            product(items)
        }
        other => Expr::mul(vec![Expr::int(-1), other]),
    }
}

fn sub_expr(left: Expr, right: Expr) -> Expr {
    add_expr(left, neg_expr(right))
}

pub(super) fn product(factors: Vec<Expr>) -> Expr {
    let mut kept = Vec::new();
    for factor in factors {
        if is_zero(&factor) {
            return zero();
        }
        if !matches!(&factor, Expr::Int(value) if value.is_one()) {
            kept.push(factor);
        }
    }
    match kept.len() {
        0 => Expr::int(1),
        1 => kept.remove(0),
        _ => Expr::mul(kept),
    }
}

pub(super) fn rect(re: Expr, im: Expr) -> Expr {
    if is_zero(&im) {
        return re;
    }
    let imaginary = product(vec![im, Expr::constant(MathConst::I)]);
    add_expr(re, imaginary)
}

/// Splits a closed real/imaginary expression without evaluating it fully.
pub(super) fn split(expr: &Expr, depth: usize) -> Option<(Expr, Expr)> {
    if depth > 32 {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::Const(MathConst::I) => Some((zero(), Expr::int(1))),
        Expr::Int(_) | Expr::Rat(_) => Some((expr.clone(), zero())),
        Expr::Const(_) => Some((expr.clone(), zero())),
        Expr::Add(items) => {
            let mut parts = (zero(), zero());
            for item in items {
                let (re, im) = split(item, next)?;
                parts = (add_expr(parts.0, re), add_expr(parts.1, im));
            }
            Some(parts)
        }
        Expr::Mul(items) => {
            let mut parts = (Expr::int(1), zero());
            for item in items {
                let other = split(item, next)?;
                parts = multiply(&parts, &other);
            }
            Some(parts)
        }
        Expr::Pow(base, exponent) => {
            let power = match exponent.as_ref() {
                Expr::Int(value) => value.to_i64()?,
                _ => return None,
            };
            if matches!(base.as_ref(), Expr::Const(MathConst::I)) {
                return Some(match power.rem_euclid(4) {
                    0 => (Expr::int(1), zero()),
                    1 => (zero(), Expr::int(1)),
                    2 => (Expr::int(-1), zero()),
                    _ => (zero(), Expr::int(-1)),
                });
            }
            if power.unsigned_abs() > 8 {
                return None;
            }
            let base = split(base, next)?;
            Some(power_parts(&base, power))
        }
        Expr::Func(FuncKind::Conj, args) if args.len() == 1 => {
            let (re, im) = split(&args[0], next)?;
            Some((re, neg_expr(im)))
        }
        _ => None,
    }
}

fn multiply(left: &(Expr, Expr), right: &(Expr, Expr)) -> (Expr, Expr) {
    let ac = product(vec![left.0.clone(), right.0.clone()]);
    let bd = product(vec![left.1.clone(), right.1.clone()]);
    let ad = product(vec![left.0.clone(), right.1.clone()]);
    let bc = product(vec![left.1.clone(), right.0.clone()]);
    (sub_expr(ac, bd), add_expr(ad, bc))
}

fn power_parts(base: &(Expr, Expr), power: i64) -> (Expr, Expr) {
    let magnitude = power.unsigned_abs();
    let mut result = (Expr::int(1), zero());
    for _ in 0..magnitude {
        result = multiply(&result, base);
    }
    if power >= 0 {
        return result;
    }
    let norm = add_expr(
        product(vec![base.0.clone(), base.0.clone()]),
        product(vec![base.1.clone(), base.1.clone()]),
    );
    inversed(&result, &norm)
}

fn inversed(parts: &(Expr, Expr), norm: &Expr) -> (Expr, Expr) {
    let inverse = Expr::pow(norm.clone(), Expr::int(-1));
    (
        product(vec![parts.0.clone(), inverse.clone()]),
        neg_expr(product(vec![parts.1.clone(), inverse])),
    )
}

/// Emits the didactic chain for one complex arithmetic problem plus the answer.
pub(crate) fn arith_steps(problem: &Expr, rectangle: &Expr) -> Vec<KernelStep> {
    super::m4_complex_arith_steps::arith_steps(problem, rectangle)
}

/// Builds one calculation detail around an explicit verified chain.
pub(crate) fn calculation_chain(chain: Vec<Expr>) -> StepDetail {
    StepDetail::Calculations(vec![CalcLine {
        kind: CalcKind::ExprChain,
        lhs: None,
        var: None,
        formula: None,
        chain,
        confidence: Confidence::Proved,
    }])
}

/// Builds one labelled display-only calculation line `lhs = value`.
pub(crate) fn labelled_calculation(label: &str, value: Expr) -> StepDetail {
    StepDetail::Calculations(vec![CalcLine {
        kind: CalcKind::ExprChain,
        lhs: Some(Expr::sym(label)),
        var: None,
        formula: None,
        chain: vec![value],
        confidence: Confidence::Proved,
    }])
}

/// Builds display-only calculation lines around several exact values.
pub(crate) fn calculations(values: Vec<Expr>) -> StepDetail {
    StepDetail::Calculations(
        values
            .into_iter()
            .map(|value| CalcLine {
                kind: CalcKind::ExprChain,
                lhs: None,
                var: None,
                formula: None,
                chain: vec![value],
                confidence: Confidence::Proved,
            })
            .collect(),
    )
}

/// Stepwise `r = sqrt(a^2 + b^2)` modulus and argument detail.
pub(crate) fn polar_detail(re: &Expr, im: &Expr, modulus: &Expr, argument: &Expr) -> StepDetail {
    let formula = Expr::func(
        FuncKind::Sqrt,
        vec![Expr::add(vec![
            Expr::pow(re.clone(), Expr::int(2)),
            Expr::pow(im.clone(), Expr::int(2)),
        ])],
    );
    let chain = eval_chain::arith_eval_chain(&formula, modulus);
    StepDetail::Calculations(vec![
        CalcLine {
            kind: CalcKind::ExprChain,
            lhs: Some(Expr::Symbol(SymbolId::new("r"))),
            var: None,
            formula: None,
            chain,
            confidence: Confidence::Proved,
        },
        CalcLine {
            kind: CalcKind::ExprChain,
            lhs: Some(Expr::Symbol(SymbolId::new("phi"))),
            var: None,
            formula: None,
            chain: vec![argument.clone()],
            confidence: Confidence::Proved,
        },
    ])
}

/// Calculation line showing the `i^2 = -1` step used by complex products.
pub(crate) fn imaginary_square() -> CalcLine {
    CalcLine {
        kind: CalcKind::ExprChain,
        lhs: None,
        var: None,
        formula: None,
        chain: vec![
            Expr::pow(Expr::constant(MathConst::I), Expr::int(2)),
            Expr::int(-1),
        ],
        confidence: Confidence::Proved,
    }
}

/// Builds one ordinary algebraic rewrite step with an attached calculation.
pub(crate) fn algebra_step(after: Expr, detail: StepDetail, rule: &'static str) -> KernelStep {
    KernelStep {
        after,
        obligation: Obligation::EqAddSub,
        args: Vec::new(),
        kind: StepKind::Transform,
        rule: Some(rule),
        detail: Some(detail),
        substeps: Vec::new(),
    }
}
