//! Literal formulas with exact constants, denominators and a single square root.

use std::collections::BTreeMap;

use crate::ast::{Constraint, Expr, FuncKind, MathConst, SymbolId, Unsupported};
use crate::poly::multivar::MultiPoly;

use super::kernels::{KernelOutcome, KernelStep};
use super::m2_literal_expr::{map_answer, map_condition, map_constraint, replace_constants};
use super::m2_literal_rational::rational_parts;
use super::parametric::{linear_branches, quadratic_branches};
use super::parametric_helpers::finish;

struct Prepared {
    residual: Expr,
    constants: BTreeMap<SymbolId, MathConst>,
    guards: Vec<Constraint>,
    rhs_nonneg: Option<Expr>,
}

struct IsolatedSqrt {
    residual: Expr,
    guards: Vec<Constraint>,
    rhs_nonneg: Option<Expr>,
}

/// True when the literal-formula solver can handle `problem` for `var`.
pub(crate) fn supported(problem: &Expr, var: &SymbolId) -> Result<bool, Unsupported> {
    Ok(prepare(problem, var)?.is_some())
}

/// Domain guards needed before the first normalization step.
pub(crate) fn guards(problem: &Expr, var: &SymbolId) -> Result<Vec<Constraint>, Unsupported> {
    let Some(residual) = super::poly_extract::equation_residual(problem) else {
        return Ok(Vec::new());
    };
    if MultiPoly::from_expr(&residual)?.is_some() {
        return Ok(Vec::new());
    }
    Ok(prepare(problem, var)?
        .map(|prepared| {
            prepared
                .guards
                .iter()
                .map(|constraint| map_constraint(constraint, &prepared.constants))
                .collect()
        })
        .unwrap_or_default())
}

/// Rule entry point: handles only forms the plain polynomial path cannot read.
pub(crate) fn rule_solve(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some(residual) = super::poly_extract::equation_residual(problem) else {
        return Ok(None);
    };
    if MultiPoly::from_expr(&residual)?.is_some() {
        return Ok(None);
    }
    solve(current, problem, Some(var))
}

/// Solves a literal formula for one target symbol.
pub(crate) fn solve(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    if let Some(square) = super::m2_literal_square::parts(current, var) {
        return square.solve(problem, var).map(Some);
    }
    let Some(prepared) = prepare(problem, var)? else {
        return Ok(None);
    };
    let Some(poly) = MultiPoly::from_expr(&prepared.residual)? else {
        return Ok(None);
    };
    let coefficients = poly.coeffs_in(var);
    let degree = coefficients.keys().next_back().copied().unwrap_or(0);
    if !(1..=2).contains(&degree) {
        return Ok(None);
    }
    let coefficient = |power: u32| {
        coefficients
            .get(&power)
            .cloned()
            .unwrap_or_else(MultiPoly::zero)
    };
    let a = coefficient(degree);
    let b = coefficient(1);
    let c = coefficient(0);
    let guards = prepared.guards.clone();
    let (base, extra_branches) = rhs_nonneg_split(prepared.rhs_nonneg.as_ref())?;
    let mut branches = if degree == 1 {
        linear_branches(&a, &c, &base)?
    } else {
        quadratic_branches(&a, &b, &c, &base)?
    };
    branches.extend(extra_branches);
    for branch in &mut branches {
        branch.answer = map_answer(&branch.answer, &prepared.constants);
        branch.condition = map_condition(&branch.condition, &prepared.constants);
    }
    let guards = guards
        .iter()
        .map(|constraint| map_constraint(constraint, &prepared.constants))
        .collect::<Vec<_>>();
    let Some(branches) = split_target_pole_branches(branches, var, &guards)? else {
        return Ok(None);
    };
    let finished = finish(var, branches, problem, &guards)?;
    Ok(Some(KernelOutcome {
        step: KernelStep {
            after: finished.after,
            obligation: finished.obligation,
            args: Vec::new(),
            kind: finished.kind,
            rule: None,
            detail: finished.detail,
            substeps: Vec::new(),
        },
        answer: Some(finished.answer),
        guards,
        extra_steps: Vec::new(),
    }))
}

fn rhs_nonneg_split(
    rhs_nonneg: Option<&Expr>,
) -> Result<
    (
        Vec<crate::ast::Guard>,
        Vec<super::parametric_helpers::Branch>,
    ),
    Unsupported,
> {
    let Some(other) = rhs_nonneg else {
        return Ok((Vec::new(), Vec::new()));
    };
    let ge = crate::canon::interval::canonical_guard(
        crate::ast::RelOp::Ge,
        other.clone(),
        Expr::int(0),
    )?;
    let lt = crate::canon::interval::canonical_guard(
        crate::ast::RelOp::Lt,
        other.clone(),
        Expr::int(0),
    )?;
    let no_sol = super::parametric_helpers::Branch {
        condition: crate::ast::Condition::from_guards([lt]),
        answer: crate::ast::Answer::NoSolution {
            base_set: crate::ast::BaseSet::Real,
        },
        obligation: crate::ast::Obligation::NoSolutionProof,
    };
    Ok((vec![ge], vec![no_sol]))
}

fn prepare(problem: &Expr, var: &SymbolId) -> Result<Option<Prepared>, Unsupported> {
    let Some(residual) = super::poly_extract::equation_residual(problem) else {
        return Ok(None);
    };
    let Some(mut isolated) = isolate_sqrt(&residual, var)? else {
        return Ok(None);
    };
    let mut constants = BTreeMap::new();
    let residual = replace_constants(&isolated.residual, &mut constants);
    let rhs_nonneg = isolated
        .rhs_nonneg
        .map(|expr| replace_constants(&expr, &mut constants));
    let mut mapped_guards = isolated
        .guards
        .drain(..)
        .map(|constraint| map_constraint(&constraint, &constants))
        .collect::<Vec<_>>();
    let Some((numer, denom, denominator_guards)) = rational_parts(&residual)? else {
        return Ok(None);
    };
    mapped_guards.extend(
        denominator_guards
            .iter()
            .map(|constraint| map_constraint(constraint, &constants)),
    );
    if denom != MultiPoly::one() {
        mapped_guards.push(Constraint::non_zero(denom.to_expr()));
    }
    let degree = numer.degree_in(var);
    if !(1..=2).contains(&degree) {
        return Ok(None);
    }
    Ok(Some(Prepared {
        residual: numer.to_expr(),
        constants,
        guards: mapped_guards,
        rhs_nonneg,
    }))
}

fn isolate_sqrt(residual: &Expr, var: &SymbolId) -> Result<Option<IsolatedSqrt>, Unsupported> {
    let terms = match residual {
        Expr::Add(items) => items.clone(),
        _ => vec![residual.clone()],
    };
    let mut found = None;
    let mut others = Vec::new();
    for term in terms {
        match sqrt_term(&term, var) {
            Some((radicand, sign)) => {
                if found.is_some() {
                    return Ok(None);
                }
                found = Some((radicand, sign));
            }
            None => others.push(term),
        }
    }
    let Some((radicand, sign)) = found else {
        return Ok(Some(IsolatedSqrt {
            residual: residual.clone(),
            guards: Vec::new(),
            rhs_nonneg: None,
        }));
    };
    let rest = match others.len() {
        0 => Expr::int(0),
        1 => others.remove(0),
        _ => Expr::add(others),
    };
    let other = if sign == 1 {
        Expr::mul(vec![Expr::int(-1), rest])
    } else {
        rest
    };
    if other.free_symbols().contains(var) {
        return Ok(None);
    }
    let other_canon = crate::canon::canon(&other)?;
    let rhs_nonneg = if other_canon.free_symbols().is_empty() {
        let Some(val) = super::steps_m1_arith::numeric(&other_canon) else {
            return Ok(None);
        };
        if val.is_negative() {
            return Ok(None);
        }
        None
    } else {
        Some(other_canon.clone())
    };
    let squared = Expr::add(vec![
        radicand.clone(),
        Expr::mul(vec![Expr::int(-1), Expr::pow(other_canon, Expr::int(2))]),
    ]);
    Ok(Some(IsolatedSqrt {
        residual: squared,
        guards: vec![Constraint::non_negative(radicand)],
        rhs_nonneg,
    }))
}

/// Splits linear literal branches on target-dependent denominator guards so a
/// candidate root can never silently hit an excluded pole.
fn split_target_pole_branches(
    branches: Vec<super::parametric_helpers::Branch>,
    var: &SymbolId,
    guards: &[Constraint],
) -> Result<Option<Vec<super::parametric_helpers::Branch>>, Unsupported> {
    let target_guards: Vec<&Expr> = guards
        .iter()
        .filter_map(|guard| match guard {
            Constraint::NonZero(expr) if expr.free_symbols().contains(var) => Some(expr),
            _ => None,
        })
        .collect();
    if target_guards.is_empty() {
        return Ok(Some(branches));
    }
    let mut out = Vec::new();
    for branch in branches {
        let Some(split) = split_one_branch(branch, var, guards, &target_guards)? else {
            return Ok(None);
        };
        out.extend(split);
        if out.len() > crate::ast::MAX_CONDITIONAL_BRANCHES {
            return Ok(None);
        }
    }
    Ok(Some(out))
}

fn split_one_branch(
    mut branch: super::parametric_helpers::Branch,
    var: &SymbolId,
    guards: &[Constraint],
    target_guards: &[&Expr],
) -> Result<Option<Vec<super::parametric_helpers::Branch>>, Unsupported> {
    let crate::ast::Answer::RootSet { ref roots, .. } = branch.answer else {
        return Ok(Some(vec![branch]));
    };
    let [root] = roots.as_slice() else {
        return Ok(None);
    };
    let mut sub = std::collections::BTreeMap::new();
    sub.insert(var.clone(), root.expr.clone());
    let mut branch_constraints = branch_nonzero_constraints(&branch, guards);
    let mut splits = Vec::new();
    for guard in target_guards {
        let substituted =
            crate::canon::canon(&super::parametric_helpers::substitute_into(guard, &sub))?;
        let Some((num, _den)) = super::multivar_rat::extract_fraction(&substituted)? else {
            if super::parametric_guards::expr_provably_nonzero(&substituted, &branch_constraints) {
                continue;
            }
            return Ok(None);
        };
        let num = strip_nonzero_factors(num, &branch_constraints);
        if num.is_zero() {
            branch.answer = crate::ast::Answer::NoSolution {
                base_set: crate::ast::BaseSet::Real,
            };
            branch.obligation = crate::ast::Obligation::NoSolutionProof;
            splits.push(branch);
            return Ok(Some(splits));
        }
        if num.as_constant().is_some() {
            continue;
        }
        let num_expr = crate::canon::canon(&num.to_expr())?;
        if super::parametric_guards::expr_provably_nonzero(&num_expr, &branch_constraints) {
            continue;
        }
        let eq_cond = add_guard(&branch.condition, crate::ast::RelOp::Eq, num_expr.clone())?;
        splits.push(super::parametric_helpers::Branch {
            condition: eq_cond,
            answer: crate::ast::Answer::NoSolution {
                base_set: crate::ast::BaseSet::Real,
            },
            obligation: crate::ast::Obligation::NoSolutionProof,
        });
        branch.condition = add_guard(&branch.condition, crate::ast::RelOp::Neq, num_expr.clone())?;
        branch_constraints.push(Constraint::NonZero(num_expr));
    }
    splits.insert(0, branch);
    Ok(Some(splits))
}

fn strip_nonzero_factors(mut poly: MultiPoly, constraints: &[Constraint]) -> MultiPoly {
    let knowns: Vec<MultiPoly> = constraints
        .iter()
        .filter_map(|c| match c {
            Constraint::NonZero(e) | Constraint::Positive(e) | Constraint::Negative(e) => {
                MultiPoly::from_expr(e)
                    .ok()
                    .flatten()
                    .filter(|p| !p.is_zero() && p.as_constant().is_none())
            }
            _ => None,
        })
        .collect();
    for _ in 0..16 {
        let Some(next) = knowns
            .iter()
            .find_map(|known| poly.exact_div_by(known).ok().flatten())
        else {
            break;
        };
        poly = next;
    }
    poly
}

fn branch_nonzero_constraints(
    branch: &super::parametric_helpers::Branch,
    guards: &[Constraint],
) -> Vec<Constraint> {
    let mut out = guards.to_vec();
    for guard in branch.condition.guards() {
        if matches!(
            guard.op(),
            crate::ast::RelOp::Neq | crate::ast::RelOp::Gt | crate::ast::RelOp::Lt
        ) {
            out.push(Constraint::NonZero(guard.lhs().clone()));
        }
    }
    out
}

fn add_guard(
    condition: &crate::ast::Condition,
    op: crate::ast::RelOp,
    lhs: Expr,
) -> Result<crate::ast::Condition, Unsupported> {
    let mut list: Vec<_> = condition.guards().iter().cloned().collect();
    let guard = crate::canon::interval::canonical_guard(op, lhs, Expr::int(0))?;
    list.push(guard);
    Ok(crate::ast::Condition::from_guards(list))
}

fn sqrt_term(term: &Expr, var: &SymbolId) -> Option<(Expr, i32)> {
    match term {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => args[0]
            .free_symbols()
            .contains(var)
            .then(|| (args[0].clone(), 1)),
        Expr::Mul(items) => {
            let mut sign = 1;
            let mut radicand = None;
            let mut factors = 0;
            for item in items {
                if matches!(item, Expr::Int(value) if *value == crate::num::Int::from_i64(-1)) {
                    sign = -1;
                } else if let Expr::Func(FuncKind::Sqrt, args) = item
                    && args.len() == 1
                    && args[0].free_symbols().contains(var)
                    && radicand.is_none()
                {
                    radicand = Some(args[0].clone());
                    factors += 1;
                } else {
                    return None;
                }
            }
            (factors == 1)
                .then(|| radicand.map(|rad| (rad, sign)))
                .flatten()
        }
        _ => None,
    }
}
