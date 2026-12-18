//! Independent affine extraction and substitution for real trigonometric systems.
use std::collections::BTreeSet;

use super::obligations::VerificationContext;
use super::{domain_check, trig_equiv};
use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Constraint, Expr, FuncKind, Obligation, RelOp,
    RuleId, Step, SymbolId,
};

pub(super) fn contains_trig(e: &Expr) -> bool {
    matches!(
        e,
        Expr::Func(FuncKind::Sin | FuncKind::Cos | FuncKind::Tan, _)
    ) || e.any_child(contains_trig)
}

fn allowed(e: &Expr, vars: &[SymbolId]) -> bool {
    if e.free_symbols().iter().any(|s| vars.contains(s)) {
        return false;
    }
    match e {
        Expr::Int(_) | Expr::Rat(_) | Expr::Symbol(_) => true,
        Expr::Add(v) | Expr::Mul(v) => v.iter().all(|e| allowed(e, vars)),
        Expr::Func(FuncKind::Sin | FuncKind::Cos | FuncKind::Tan, v) => {
            v.len() == 1 && allowed(&v[0], vars)
        }
        Expr::Pow(base, exp) => matches!(**exp, Expr::Int(_)) && allowed(base, vars),
        _ => false,
    }
}

fn add_term(expr: &Expr, vars: &[SymbolId], factor: &Expr, row: &mut [Vec<Expr>]) -> Option<()> {
    if let Expr::Add(items) = expr {
        for item in items {
            add_term(item, vars, factor, row)?;
        }
        return Some(());
    }
    let mut factors = vec![factor.clone()];
    let mut column = None;
    split_product(expr, vars, &mut column, &mut factors)?;
    if column.is_none() {
        factors.push(Expr::int(-1));
    }
    row[column.unwrap_or(vars.len())].push(Expr::mul(factors));
    Some(())
}

fn split_product(
    e: &Expr,
    vars: &[SymbolId],
    column: &mut Option<usize>,
    out: &mut Vec<Expr>,
) -> Option<()> {
    if let Expr::Mul(items) = e {
        for item in items {
            split_product(item, vars, column, out)?;
        }
    } else if let Expr::Symbol(s) = e
        && let Some(i) = vars.iter().position(|v| v == s)
    {
        if column.replace(i).is_some() {
            return None;
        }
    } else if allowed(e, vars) {
        out.push(e.clone());
    } else {
        return None;
    }
    Some(())
}

fn rows(problem: &Expr, vars: &[SymbolId]) -> Option<Vec<Vec<Expr>>> {
    let Expr::System(items) = problem else {
        return None;
    };
    if vars.len() != 2 || vars[0] == vars[1] || items.len() != 2 || problem.node_count() > 192 {
        return None;
    }
    let mut rows = Vec::new();
    for item in items {
        let Expr::Rel(RelOp::Eq, a, b) = item else {
            return None;
        };
        let mut row = vec![Vec::new(); 3];
        add_term(a, vars, &Expr::int(1), &mut row)?;
        add_term(b, vars, &Expr::int(-1), &mut row)?;
        rows.push(
            row.into_iter()
                .map(|v| {
                    if v.is_empty() {
                        Expr::int(0)
                    } else {
                        Expr::add(v)
                    }
                })
                .collect(),
        );
    }
    Some(rows)
}

pub(super) fn augment(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    let Some(rows) = rows(&step.before, ctx.target_vars) else {
        return false;
    };
    let Expr::Matrix(m) = &step.after else {
        return false;
    };
    ctx.active_domain.base_set == BaseSet::Real
        && m.iter().flatten().all(|e| allowed(e, ctx.target_vars))
        && super::matrix_verify_core::matrix_equal_in(&rows, m, BaseSet::Real)
}

fn invertible(ctx: &VerificationContext<'_>, rows: &[Vec<Expr>]) -> bool {
    let det = Expr::add(vec![
        Expr::mul(vec![rows[0][0].clone(), rows[1][1].clone()]),
        Expr::mul(vec![Expr::int(-1), rows[0][1].clone(), rows[1][0].clone()]),
    ]);
    let unit = |x: &Expr| {
        trig_equiv::equivalent(x, &Expr::int(1)) || trig_equiv::equivalent(x, &Expr::int(-1))
    };
    if unit(&det) {
        return true;
    }
    let mut guards = BTreeSet::new();
    domain_check::collect_required(ctx.original_problem, BaseSet::Real, &mut guards);
    guards.iter().any(|g| {
        let Constraint::NonZero(cos @ Expr::Func(FuncKind::Cos, _)) = g else {
            return false;
        };
        unit(&Expr::mul(vec![
            det.clone(),
            Expr::pow(cos.clone(), Expr::int(2)),
        ]))
    })
}

pub(super) fn check(ctx: &VerificationContext<'_>) -> Option<()> {
    let Some(Answer::SystemSolution {
        assignments,
        free_vars,
        completeness: Completeness::Complete,
    }) = ctx.answer
    else {
        return None;
    };
    if ctx.active_domain.base_set != BaseSet::Real
        || !free_vars.is_empty()
        || assignments.len() != 2
    {
        return None;
    }
    let vars = ctx.target_vars;
    let matrix = rows(ctx.original_problem, vars)?;
    domain_check::check_domain(ctx.active_domain, ctx.original_problem, &Expr::int(0)).ok()?;
    if !invertible(ctx, &matrix) {
        return None;
    }
    for value in assignments.values() {
        if value.node_count() > 256 || !allowed(value, vars) {
            return None;
        }
        domain_check::check_domain(ctx.active_domain, value, &Expr::int(0)).ok()?;
    }
    for row in matrix {
        let lhs = Expr::add(vec![
            Expr::mul(vec![row[0].clone(), assignments.get(&vars[0])?.clone()]),
            Expr::mul(vec![row[1].clone(), assignments.get(&vars[1])?.clone()]),
        ]);
        let identity = Step::transform(
            RuleId::new("system_substitution"),
            lhs,
            row[2].clone(),
            Obligation::TrigIdentity,
            Confidence::Proved,
            Vec::new(),
        );
        super::trig_equiv_identities::check_trig_identity(ctx, &identity).ok()?;
    }
    Some(())
}
