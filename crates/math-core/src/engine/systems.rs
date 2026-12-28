//! Exact rational linear-system kernels shared by the five system methods.
//!
//! The engine extracts a dense augmented matrix `[A|b]`, uses the common rational
//! reduction and renders intermediate systems as `Expr::System`
//! values. Every emitted step is re-checked independently by `verify`.

use std::collections::BTreeMap;

use crate::ast::{
    Answer, BaseSet, Completeness, Expr, MethodId, Obligation, PhaseId, RelOp, SymbolId,
    Unsupported,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::kernels::{KernelOutcome, outcome};
use super::poly_extract::{num_error, rat_expr};
use super::systems_methods;

pub(crate) use crate::poly::algebra_bridge::{Rows, Rref, det, rref};

/// One numeric system with its ordered unknowns.
pub(crate) struct Dense {
    pub(crate) vars: Vec<SymbolId>,
    pub(crate) rows: Rows,
}

/// Dispatches one named system kernel.
pub(crate) fn named(
    name: &str,
    current: &Expr,
    problem: &Expr,
    vars: &[SymbolId],
) -> Result<Option<KernelOutcome>, Unsupported> {
    match name {
        "system_gaussian_rref" => systems_methods::gaussian_eliminate(current, problem, vars),
        "system_substitution" => systems_methods::substitution(current, problem, vars),
        "system_elimination" => systems_methods::elimination(current, problem, vars),
        "system_cramer" => systems_methods::cramer(current, problem, vars),
        "system_matrix_inverse" => systems_methods::inverse(current, problem, vars),
        _ => Ok(None),
    }
}

/// Dispatches one intermediate system phase.
pub(crate) fn phase(
    phase: PhaseId,
    method: MethodId,
    current: &Expr,
    problem: &Expr,
    vars: &[SymbolId],
    allow_complex: bool,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let exact_field = (allow_complex && super::complex::contains_complex(problem))
        || (!allow_complex && super::complex_sys::radical_system(problem));
    match (phase, method) {
        (PhaseId::NormalizeSides, MethodId::SystemGaussian) => {
            if exact_field {
                return Ok(None);
            }
            if has_surd_equation(current, vars)? {
                systems_methods::standard_form(current, vars)
            } else {
                Ok(None)
            }
        }
        (PhaseId::NormalizeSides, _) => systems_methods::standard_form(current, vars),
        (PhaseId::EliminateVariable, MethodId::SystemGaussian) => {
            if exact_field {
                return super::complex_sys::solve_complex_system(problem, current, vars);
            }
            systems_methods::gaussian_eliminate(current, problem, vars)
        }
        (PhaseId::EliminateVariable, MethodId::SystemSubstitution) => {
            systems_methods::substitution(current, problem, vars)
        }
        (PhaseId::EliminateVariable, MethodId::SystemElimination) => {
            systems_methods::elimination(current, problem, vars)
        }
        (PhaseId::BackSubstitute, _) => systems_methods::back_substitute(current, problem, vars),
        (PhaseId::ComputeDeterminants, MethodId::SystemCramer) => {
            systems_methods::cramer(current, problem, vars)
        }
        (PhaseId::InvertMatrix, MethodId::SystemMatrixInverse) => {
            systems_methods::inverse(current, problem, vars)
        }
        (PhaseId::VerifyAnswer, _) => terminal(method, current, problem, vars),
        _ => Ok(None),
    }
}

/// Emits the terminal verified system answer.
pub(crate) fn terminal(
    _method: MethodId,
    current: &Expr,
    problem: &Expr,
    vars: &[SymbolId],
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(dense) = extract(problem, vars)? else {
        return Ok(None);
    };
    let reduced = rref(dense.rows, vars.len())?;
    if reduced.inconsistent {
        return Ok(Some(outcome(
            current.clone(),
            Obligation::NoSolutionProof,
            Some(Answer::NoSolution {
                base_set: BaseSet::Real,
            }),
            Vec::new(),
        )));
    }
    Ok(Some(outcome(
        current.clone(),
        Obligation::SystemSubstitution,
        Some(solution_answer(vars, &reduced)?),
        Vec::new(),
    )))
}

/// True when the system is square with a nonzero determinant.
pub(crate) fn nonsingular(problem: &Expr, vars: &[SymbolId]) -> Result<bool, Unsupported> {
    let Some(dense) = extract(problem, vars)? else {
        return Ok(false);
    };
    if dense.rows.len() != vars.len() {
        return Ok(false);
    }
    let matrix = coefficient_matrix(&dense);
    Ok(!det(&matrix)?.is_zero())
}

/// Extracts the dense augmented matrix of a linear system.
pub(crate) fn extract(problem: &Expr, vars: &[SymbolId]) -> Result<Option<Dense>, Unsupported> {
    let Expr::System(equations) = problem else {
        return Ok(None);
    };
    let mut rows = Vec::with_capacity(equations.len());
    for equation in equations {
        let Some(row) = equation_row(equation, vars)? else {
            return Ok(None);
        };
        rows.push(row);
    }
    Ok(Some(Dense {
        vars: vars.to_vec(),
        rows,
    }))
}

fn has_surd_equation(problem: &Expr, vars: &[SymbolId]) -> Result<bool, Unsupported> {
    let Expr::System(equations) = problem else {
        return Ok(false);
    };
    for equation in equations {
        if let Some((_, Some(_))) = super::surd_scale::scaled_linear_row(equation, vars)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn equation_row(equation: &Expr, vars: &[SymbolId]) -> Result<Option<Vec<Rat>>, Unsupported> {
    let Expr::Rel(RelOp::Eq, left, right) = equation else {
        return Ok(None);
    };
    let residual = Expr::add(vec![
        left.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
    ]);
    let Some(poly) = MultiPoly::from_expr(&residual)? else {
        return Ok(super::surd_scale::scaled_linear_row(equation, vars)?.map(|(row, _)| row));
    };
    rational_row(&poly, vars)
}

pub(super) fn rational_row(
    poly: &MultiPoly,
    vars: &[SymbolId],
) -> Result<Option<Vec<Rat>>, Unsupported> {
    let mut row = vec![Rat::zero(); vars.len() + 1];
    for (monomial, coefficient) in poly.terms() {
        let mut selected = None;
        for (var, exponent) in monomial {
            let Some(index) = vars.iter().position(|candidate| candidate == var) else {
                return Ok(None);
            };
            if *exponent != 1 || selected.replace(index).is_some() {
                return Ok(None);
            }
        }
        let slot = selected.unwrap_or(vars.len());
        row[slot] = row[slot].checked_add(coefficient).map_err(num_error)?;
    }
    row[vars.len()] = row[vars.len()].neg_val();
    Ok(Some(row))
}

/// Renders dense rows as an `Expr::System` equation list.
pub(crate) fn system_expr(vars: &[SymbolId], rows: &[Vec<Rat>]) -> Expr {
    Expr::system(
        rows.iter()
            .map(|row| {
                let mut terms = Vec::new();
                for (index, var) in vars.iter().enumerate() {
                    let coefficient = &row[index];
                    if coefficient.is_zero() {
                        continue;
                    }
                    let term = Expr::Symbol(var.clone());
                    terms.push(if coefficient.is_one() {
                        term
                    } else {
                        Expr::mul(vec![rat_expr(coefficient), term])
                    });
                }
                let left = if terms.is_empty() {
                    Expr::int(0)
                } else {
                    Expr::add(terms)
                };
                Expr::rel(RelOp::Eq, left, rat_expr(&row[vars.len()]))
            })
            .collect(),
    )
}

/// Renders a fully solved system `var_i = values[i]`.
pub(crate) fn solved_system(vars: &[SymbolId], values: &[Rat]) -> Expr {
    Expr::system(
        vars.iter()
            .zip(values)
            .map(|(var, value)| Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), rat_expr(value)))
            .collect(),
    )
}

/// Builds the canonical `SystemSolution` answer from a reduced system.
pub(crate) fn solution_answer(vars: &[SymbolId], reduced: &Rref) -> Result<Answer, Unsupported> {
    render_solution(vars, &reduced.pivots, |row, col| {
        let v = &reduced.matrix[row][col];
        Ok((!v.is_zero()).then(|| {
            if col == vars.len() {
                rat_expr(v)
            } else {
                rat_expr(&v.neg_val())
            }
        }))
    })
}

/// The callback supplies the constant and the signed coefficients of
/// free variables, with missing terms representing exact zeros.
pub(super) fn render_solution(
    vars: &[SymbolId],
    pivots: &[usize],
    mut term: impl FnMut(usize, usize) -> Result<Option<Expr>, Unsupported>,
) -> Result<Answer, Unsupported> {
    let free: Vec<_> = (0..vars.len()).filter(|i| !pivots.contains(i)).collect();
    let mut assignments = BTreeMap::new();
    for (row, &column) in pivots.iter().enumerate() {
        let mut terms = Vec::new();
        if let Some(value) = term(row, vars.len())? {
            terms.push(value);
        }
        for &i in &free {
            if let Some(coefficient) = term(row, i)? {
                let var = Expr::Symbol(vars[i].clone());
                terms.push(if coefficient == Expr::int(1) {
                    var
                } else {
                    Expr::mul(vec![coefficient, var])
                });
            }
        }
        let value = crate::canon::canon(&sum_expr(terms))?;
        assignments.insert(vars[column].clone(), value);
    }
    Ok(Answer::SystemSolution {
        assignments,
        free_vars: free.into_iter().map(|i| vars[i].clone()).collect(),
        completeness: Completeness::Complete,
    })
}

fn sum_expr(mut terms: Vec<Expr>) -> Expr {
    match terms.len() {
        0 => Expr::int(0),
        1 => terms.remove(0),
        _ => Expr::add(terms),
    }
}

/// Copies the coefficient columns of an augmented system.
pub(crate) fn coefficient_matrix(dense: &Dense) -> Vec<Vec<Rat>> {
    dense
        .rows
        .iter()
        .map(|row| row[..dense.vars.len()].to_vec())
        .collect()
}

/// Wraps one intermediate row-equivalence step.
pub(crate) fn equiv_step(after: Expr, args: Vec<Expr>) -> KernelOutcome {
    outcome(after, Obligation::SystemEquivStep, None, args)
}
