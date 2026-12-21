//! Cauchy initial-value application for first- and second-order solutions.

use crate::ast::{Expr, OdeForm, OdeSolution, RelOp, SymbolId};
use crate::canon::canon;

use super::deriv_rules;
use super::ode::{self, OdeProblem};

pub(super) fn initial_at_pole(problem: &OdeProblem) -> bool {
    let Some((point, _)) = condition(&problem.conditions, &problem.dependent, 0) else {
        return false;
    };
    let mut guards = std::collections::BTreeSet::new();
    super::functions_domain::collect_domain(&problem.equation, &mut guards);
    guards.iter().any(|guard| {
        let crate::ast::Constraint::NonZero(e) = guard else {
            return false;
        };
        // Dependent-variable singularities require the implicit solution's regularity check.
        if e.free_symbols().contains(&problem.dependent) {
            return false;
        }
        let at = ode::substitute(e, &problem.independent, &point);
        canon(&at).is_ok_and(|v| ode::is_zero(&v))
    })
}

pub(super) fn apply(solution: &OdeSolution, problem: &OdeProblem) -> Option<OdeSolution> {
    let value = relation_value(&solution.relation, &problem.dependent)?;
    let (point, initial) = condition(&problem.conditions, &problem.dependent, 0)?;
    let at_point = canon(&ode::substitute(&value, &problem.independent, &point)).ok()?;
    let first = solution.constants.first()?;
    let mut result = solution.clone();
    result.form = OdeForm::Particular;
    result.constants.clear();
    if problem.order == 1 {
        let c1 = solve_one(&at_point, &initial, first)?;
        let substituted = ode::substitute(&value, first, &c1);
        let rhs = canon(&super::ode_ivp::normalize_product(&substituted)).ok()?;
        // If the IVP selects a valid singular equilibrium branch, it is no longer excluded.
        if result.singular_solutions.contains(&rhs) {
            result.excluded_values.retain(|excluded| excluded != &rhs);
        }
        result.relation = Expr::rel(RelOp::Eq, Expr::Symbol(problem.dependent.clone()), rhs);
        return Some(result);
    }
    let order = usize::from(problem.order);
    if solution.constants.len() != order {
        return None;
    }
    let mut derivs = Vec::with_capacity(order);
    derivs.push(value.clone());
    for _ in 1..order {
        let next = deriv_rules::differentiate(derivs.last()?, &problem.independent)
            .ok()
            .map(|(e, _)| e)?;
        derivs.push(next);
    }
    let mut matrix = Vec::with_capacity(order);
    let mut rhs_vec = Vec::with_capacity(order);
    for (k, expr) in derivs.iter().enumerate() {
        let (pt, target) = condition(&problem.conditions, &problem.dependent, k as u8)?;
        let eval_k = canon(&ode::substitute(expr, &problem.independent, &pt)).ok()?;
        let (row_coeffs, row_rhs) = row_n_expr(&eval_k, &target, &solution.constants)?;
        matrix.push(row_coeffs);
        rhs_vec.push(row_rhs);
    }
    let solved = solve_linear_expr(matrix, rhs_vec)?;
    let mut substituted = value;
    for (c_sym, c_val) in solution.constants.iter().zip(solved.iter()) {
        substituted = ode::substitute(&substituted, c_sym, c_val);
    }
    result.relation = Expr::rel(
        RelOp::Eq,
        Expr::Symbol(problem.dependent.clone()),
        canon(&super::ode_ivp::normalize_product(&substituted)).ok()?,
    );
    Some(result)
}

fn relation_value(relation: &Expr, dependent: &SymbolId) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, left, right) = relation else {
        return None;
    };
    if matches!(left.as_ref(), Expr::Symbol(name) if name == dependent) {
        Some(right.as_ref().clone())
    } else if matches!(right.as_ref(), Expr::Symbol(name) if name == dependent) {
        Some(left.as_ref().clone())
    } else {
        None
    }
}

pub(super) fn condition(
    conditions: &[Expr],
    dependent: &SymbolId,
    order: u8,
) -> Option<(Expr, Expr)> {
    for condition in conditions {
        let Expr::Rel(RelOp::Eq, left, right) = condition else {
            continue;
        };
        for (call, value) in [
            (left.as_ref(), right.as_ref()),
            (right.as_ref(), left.as_ref()),
        ] {
            if let Expr::FuncCall {
                name,
                order: current,
                args,
            } = call
                && name == dependent
                && *current == order
                && let [point] = args.as_slice()
            {
                return Some((point.clone(), value.clone()));
            }
        }
    }
    None
}

fn solve_one(expr: &Expr, value: &Expr, constant: &SymbolId) -> Option<Expr> {
    let marker = Expr::Symbol(constant.clone());
    if let Some((coefficient, rest)) = ode::split_linear(expr, &marker) {
        return solve_linear(&coefficient, &rest, value);
    }
    let (numerator, denominator) = rational_parts(expr)?;
    let equation = canon(&Expr::add(vec![
        numerator,
        Expr::mul(vec![Expr::int(-1), value.clone(), denominator]),
    ]))
    .ok()?;
    let (coefficient, rest) = ode::split_linear(&equation, &marker)?;
    solve_linear(&coefficient, &rest, &Expr::int(0))
}

fn rational_parts(expr: &Expr) -> Option<(Expr, Expr)> {
    let items = match expr {
        Expr::Mul(items) => items.as_slice(),
        other => std::slice::from_ref(other),
    };
    let mut numerator = Vec::new();
    let mut denominator = Vec::new();
    for item in items {
        if let Expr::Pow(base, exponent) = item
            && let Some(power) = ode::rat(exponent)
            && power.is_integer()
            && power.is_negative()
        {
            let magnitude = power.neg_val();
            denominator.push(Expr::pow(base.as_ref().clone(), ode::number(&magnitude)));
        } else {
            numerator.push(item.clone());
        }
    }
    Some((
        Expr::mul(numerator),
        if denominator.is_empty() {
            Expr::int(1)
        } else {
            Expr::mul(denominator)
        },
    ))
}

fn solve_linear(coefficient: &Expr, rest: &Expr, value: &Expr) -> Option<Expr> {
    if ode::is_zero(coefficient) {
        return None;
    }
    let numerator = Expr::add(vec![
        value.clone(),
        Expr::mul(vec![Expr::int(-1), rest.clone()]),
    ]);
    let inverse = match coefficient {
        Expr::Pow(base, exponent) => Expr::pow(
            base.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), exponent.as_ref().clone()]),
        ),
        other => match ode::rat(other) {
            Some(value) => ode::number(&value.checked_recip().ok()?),
            None => Expr::pow(other.clone(), Expr::int(-1)),
        },
    };
    let solution = Expr::mul(vec![numerator, inverse]);
    canon(&solution).ok()
}

fn row_n_expr(expr: &Expr, value: &Expr, constants: &[SymbolId]) -> Option<(Vec<Expr>, Expr)> {
    let mut rest = expr.clone();
    let mut coeffs = Vec::with_capacity(constants.len());
    for c in constants {
        let (coeff, next) = ode::split_linear(&rest, &Expr::Symbol(c.clone()))?;
        coeffs.push(canon(&coeff).ok()?);
        rest = next;
    }
    let rhs = canon(&Expr::add(vec![
        value.clone(),
        Expr::mul(vec![Expr::int(-1), rest]),
    ]))
    .ok()?;
    Some((coeffs, rhs))
}

fn solve_linear_expr(mut mat: Vec<Vec<Expr>>, mut rhs: Vec<Expr>) -> Option<Vec<Expr>> {
    let n = rhs.len();
    for col in 0..n {
        let pivot = (col..n).find(|&r| !ode::is_zero(&mat[r][col]))?;
        mat.swap(col, pivot);
        rhs.swap(col, pivot);
        let p = mat[col][col].clone();
        let inv_p = Expr::pow(p, Expr::int(-1));
        for entry in mat[col].iter_mut().skip(col) {
            *entry = canon(&Expr::mul(vec![entry.clone(), inv_p.clone()])).ok()?;
        }
        rhs[col] = canon(&Expr::mul(vec![rhs[col].clone(), inv_p])).ok()?;
        for row in 0..n {
            if row == col || ode::is_zero(&mat[row][col]) {
                continue;
            }
            let factor = mat[row][col].clone();
            for j in col..n {
                let sub = Expr::mul(vec![Expr::int(-1), factor.clone(), mat[col][j].clone()]);
                mat[row][j] = canon(&Expr::add(vec![mat[row][j].clone(), sub])).ok()?;
            }
            let sub = Expr::mul(vec![Expr::int(-1), factor, rhs[col].clone()]);
            rhs[row] = canon(&Expr::add(vec![rhs[row].clone(), sub])).ok()?;
        }
    }
    Some(rhs)
}
