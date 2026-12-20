//! Expression fallback for symbolic trigonometric evaluation.
//!
//! When no identity rewrite applies, the canonical expression is the answer,
//! matching what `poly_standard` reports for the same input.

use crate::ast::{
    Answer, CalcKind, CalcLine, Confidence, Constraint, Expr, FuncKind, Obligation, StepDetail,
    StepKind,
};

use super::kernels::{self, KernelOutcome};

/// Builds the terminal step that returns the canonical expression unchanged.
pub(crate) fn identity(current: &Expr, canonical: Expr) -> KernelOutcome {
    let mut result = kernels::outcome(
        canonical.clone(),
        Obligation::TrigIdentity,
        Some(Answer::Expr(canonical)),
        vec![current.clone()],
    );
    if result.step.after == *current
        || crate::verify::is_no_op(current, &result.step.after)
        || crate::display_ast::expr_to_display(current)
            == crate::display_ast::expr_to_display(&result.step.after)
    {
        result.step.kind = StepKind::Conclusion;
        if current.free_symbols().is_empty() {
            result.step.detail = Some(StepDetail::Calculations(vec![CalcLine {
                kind: CalcKind::ExprChain,
                lhs: Some(current.clone()),
                var: None,
                formula: None,
                chain: vec![result.step.after.clone()],
                confidence: Confidence::Proved,
            }]));
        } else if result.step.after != *current {
            result.step.detail = Some(StepDetail::Calculations(vec![CalcLine {
                kind: CalcKind::ExprChain,
                lhs: None,
                var: None,
                formula: None,
                chain: vec![current.clone(), result.step.after.clone()],
                confidence: Confidence::Proved,
            }]));
        }
    }
    let mut guards = Vec::new();
    collect_eval_guards(current, &mut guards);
    collect_eval_guards(&result.step.after, &mut guards);
    result.guards = guards;
    result
}

/// Collects all evaluation-domain guards (functions, powers, trig poles) in `expr`.
pub(crate) fn collect_eval_guards(expr: &Expr, guards: &mut Vec<Constraint>) {
    push_function_guards(expr, guards);
    super::m2_domain::collect_pow_guards(expr, guards);
    super::deriv::collect_pole_guards(expr, guards);
}

/// Collects the evaluation-domain guards of every function and power in the step.
fn push_function_guards(expr: &Expr, guards: &mut Vec<Constraint>) {
    match expr {
        Expr::Func(kind, args) => {
            eval_func_guards(*kind, args, guards);
            for arg in args {
                push_function_guards(arg, guards);
            }
        }
        Expr::Pow(base, exponent) => {
            push_function_guards(base, guards);
            push_function_guards(exponent, guards);
        }
        Expr::Add(items) | Expr::Mul(items) => {
            for item in items {
                push_function_guards(item, guards);
            }
        }
        _ => {}
    }
}

fn eval_func_guards(kind: FuncKind, args: &[Expr], guards: &mut Vec<Constraint>) {
    let push_unique = |list: &mut Vec<Constraint>, guard: Constraint| {
        if !list.contains(&guard) {
            list.push(guard);
        }
    };
    match (kind, args) {
        (FuncKind::Sqrt, [u]) if !u.free_symbols().is_empty() => {
            push_unique(guards, Constraint::non_negative(u.clone()));
        }
        (FuncKind::Root, [deg, u]) if !u.free_symbols().is_empty() => {
            let even = super::steps_m1_arith::numeric(deg).is_none_or(|v| {
                !v.is_integer()
                    || v.numer()
                        .checked_rem_euclid(&crate::num::Int::from_i64(2))
                        .is_ok_and(|r| r.is_zero())
            });
            if even {
                push_unique(guards, Constraint::non_negative(u.clone()));
            }
        }
        (FuncKind::Ln | FuncKind::Log10, [u]) if !u.free_symbols().is_empty() => {
            push_unique(guards, Constraint::positive(u.clone()));
        }
        (FuncKind::Log, [u, b]) => {
            if !u.free_symbols().is_empty() {
                push_unique(guards, Constraint::positive(u.clone()));
            }
            if !b.free_symbols().is_empty() {
                push_unique(guards, Constraint::positive(b.clone()));
                push_unique(
                    guards,
                    Constraint::non_zero(Expr::add(vec![b.clone(), Expr::int(-1)])),
                );
            }
        }
        (
            FuncKind::Asin
            | FuncKind::Acos
            | FuncKind::Asec
            | FuncKind::Acsc
            | FuncKind::Acosh
            | FuncKind::Atanh
            | FuncKind::Acoth
            | FuncKind::Asech
            | FuncKind::Acsch,
            [u],
        ) if !u.free_symbols().is_empty() => {
            eval_inv_trig_guards(kind, u, guards);
        }
        _ => {}
    }
}

fn eval_inv_trig_guards(kind: FuncKind, u: &Expr, guards: &mut Vec<Constraint>) {
    let push_unique = |list: &mut Vec<Constraint>, guard: Constraint| {
        if !list.contains(&guard) {
            list.push(guard);
        }
    };
    let one_minus_sq = || {
        Expr::add(vec![
            Expr::int(1),
            Expr::mul(vec![Expr::int(-1), Expr::pow(u.clone(), Expr::int(2))]),
        ])
    };
    let sq_minus_one = || Expr::add(vec![Expr::pow(u.clone(), Expr::int(2)), Expr::int(-1)]);
    match kind {
        FuncKind::Asin | FuncKind::Acos => {
            push_unique(guards, Constraint::non_negative(one_minus_sq()))
        }
        FuncKind::Asec | FuncKind::Acsc => {
            push_unique(guards, Constraint::non_negative(sq_minus_one()))
        }
        FuncKind::Acosh => {
            push_unique(
                guards,
                Constraint::non_negative(Expr::add(vec![Expr::int(-1), u.clone()])),
            );
        }
        FuncKind::Atanh => push_unique(guards, Constraint::positive(one_minus_sq())),
        FuncKind::Acoth => push_unique(guards, Constraint::positive(sq_minus_one())),
        FuncKind::Asech => {
            push_unique(guards, Constraint::positive(u.clone()));
            let bound = Expr::add(vec![
                Expr::int(1),
                Expr::mul(vec![Expr::int(-1), u.clone()]),
            ]);
            push_unique(guards, Constraint::non_negative(bound));
        }
        FuncKind::Acsch => push_unique(guards, Constraint::non_zero(u.clone())),
        _ => {}
    }
}
