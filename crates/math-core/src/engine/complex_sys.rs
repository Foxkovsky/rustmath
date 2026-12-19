#![forbid(unsafe_code)]
//! Exact elimination over a real quadratic field or its complex extension.

use std::collections::BTreeMap;

use crate::ast::{
    Answer, BaseSet, Completeness, Expr, Obligation, RelOp, StepKind, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::complex::{self, CVal, rect_expr};
use super::kernels::{KernelOutcome, KernelStep};

const MAX_COMPLEX_SYS_VARS: usize = 3;
const MAX_DEPTH: usize = 48;

pub(super) fn radical_system(e: &Expr) -> bool {
    fn radical(e: &Expr) -> bool {
        matches!(e, Expr::Func(crate::ast::FuncKind::Sqrt, _)) || e.any_child(radical)
    }
    fn power(e: &Expr) -> bool {
        matches!(e, Expr::Pow(..)) || e.any_child(power)
    }
    matches!(e,Expr::System(rows) if rows.len()==2)
        && e.free_symbols().len() == 2
        && !complex::contains_complex(e)
        && radical(e)
        && !power(e)
}

/// Extracts sorted variables when `input` is a valid 2x2 or 3x3 complex linear system.
pub(crate) fn extract_complex_sys_vars(input: &Expr) -> Option<Vec<SymbolId>> {
    let Expr::System(eqs) = input else {
        return None;
    };
    if eqs.len() < 2 || eqs.len() > MAX_COMPLEX_SYS_VARS {
        return None;
    }
    let vars: Vec<SymbolId> = input.free_symbols().into_iter().collect();
    if vars.len() < 2 || vars.len() > MAX_COMPLEX_SYS_VARS {
        return None;
    }
    extract_matrices(eqs, &vars).is_some().then_some(vars)
}

/// Solves a 2x2 or 3x3 complex linear system via exact Gaussian elimination over `QuadSurd[i]`.
pub(crate) fn solve_complex_system(
    problem: &Expr,
    current: &Expr,
    vars: &[SymbolId],
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Expr::System(eqs) = problem else {
        return Ok(None);
    };
    let mut sorted_vars = vars.to_vec();
    sorted_vars.sort();
    sorted_vars.dedup();
    if complex::contains_complex(problem) {
        sorted_vars.reverse();
    }
    let Some((a, b)) = extract_matrices(eqs, &sorted_vars) else {
        return Ok(None);
    };
    let cols = sorted_vars.len();
    let mut mat: Vec<Vec<CVal>> = a
        .into_iter()
        .zip(b)
        .map(|(mut r, rhs)| {
            r.push(rhs);
            r
        })
        .collect();
    let pivots = eliminate_rref(&mut mat, cols)?;
    let inconsistent = mat
        .iter()
        .any(|r| r[..cols].iter().all(is_c_zero) && !is_c_zero(&r[cols]));
    if inconsistent {
        let base = if complex::contains_complex(problem) {
            BaseSet::Complex
        } else {
            BaseSet::Real
        };
        return build_inconsistent_outcome(current, &mat, &sorted_vars, base).map(Some);
    }
    build_solution_outcome(current, &mat, &pivots, &sorted_vars).map(Some)
}

fn eliminate_rref(mat: &mut [Vec<CVal>], cols: usize) -> Result<Vec<usize>, Unsupported> {
    let rows = mat.len();
    let mut pivots = Vec::new();
    let mut pivot_row = 0usize;
    for col in 0..cols {
        if pivot_row == rows {
            break;
        }
        let Some(found) = (pivot_row..rows).find(|&r| !is_c_zero(&mat[r][col])) else {
            continue;
        };
        mat.swap(pivot_row, found);
        let inv = mat[pivot_row][col].inverse()?;
        for cell in &mut mat[pivot_row][col..=cols] {
            *cell = cell.mul(&inv)?;
        }
        for r in 0..rows {
            if r == pivot_row || is_c_zero(&mat[r][col]) {
                continue;
            }
            let factor = mat[r][col].clone();
            for c in col..=cols {
                let sub = factor.mul(&mat[pivot_row][c])?;
                mat[r][c] = mat[r][c].sub(&sub)?;
            }
        }
        pivots.push(col);
        pivot_row += 1;
    }
    Ok(pivots)
}

fn build_inconsistent_outcome(
    current: &Expr,
    mat: &[Vec<CVal>],
    sorted_vars: &[SymbolId],
    base_set: BaseSet,
) -> Result<KernelOutcome, Unsupported> {
    let reduced = render_system(mat, sorted_vars)?;
    let step1 = KernelStep {
        after: reduced.clone(),
        obligation: Obligation::NoSolutionProof,
        args: Vec::new(),
        kind: StepKind::Conclusion,
        rule: Some("system_no_solution"),
        detail: None,
        substeps: Vec::new(),
    };
    let answer = Some(Answer::NoSolution { base_set });
    if reduced == *current || crate::verify::is_no_op(current, &reduced) {
        return Ok(KernelOutcome {
            step: step1,
            answer,
            guards: Vec::new(),
            extra_steps: Vec::new(),
        });
    }
    let step0 = KernelStep {
        after: reduced,
        obligation: Obligation::SystemEquivStep,
        args: Vec::new(),
        kind: StepKind::Transform,
        rule: Some("system_elimination"),
        detail: None,
        substeps: Vec::new(),
    };
    Ok(KernelOutcome {
        step: step0,
        answer,
        guards: Vec::new(),
        extra_steps: vec![(None, step1)],
    })
}

fn graph(
    mat: &[Vec<CVal>],
    pivots: &[usize],
    sorted_vars: &[SymbolId],
) -> Result<Answer, Unsupported> {
    let cols = sorted_vars.len();
    let mut assignments = BTreeMap::new();
    let mut free_vars = sorted_vars
        .iter()
        .enumerate()
        .filter(|(i, _)| !pivots.contains(i))
        .map(|(_, x)| x.clone())
        .collect::<Vec<_>>();
    free_vars.sort();
    for (row_idx, &col) in pivots.iter().enumerate() {
        let row = &mat[row_idx];
        let mut value = rect_expr(&row[cols])?;
        for (i, var) in sorted_vars.iter().enumerate() {
            if !pivots.contains(&i) && !is_c_zero(&row[i]) {
                let coeff = rect_expr(&c_zero().sub(&row[i])?)?;
                value = canon(&Expr::add(vec![
                    value,
                    Expr::mul(vec![coeff, Expr::Symbol(var.clone())]),
                ]))?;
            }
        }
        assignments.insert(sorted_vars[col].clone(), value);
    }
    Ok(Answer::SystemSolution {
        assignments,
        free_vars,
        completeness: Completeness::Complete,
    })
}
fn build_solution_outcome(
    current: &Expr,
    mat: &[Vec<CVal>],
    pivots: &[usize],
    sorted_vars: &[SymbolId],
) -> Result<KernelOutcome, Unsupported> {
    let reduced = render_system(mat, sorted_vars)?;
    let answer = graph(mat, pivots, sorted_vars)?;
    let step1 = KernelStep {
        after: reduced.clone(),
        obligation: Obligation::SystemSubstitution,
        args: Vec::new(),
        kind: StepKind::Conclusion,
        rule: Some("system_substitution"),
        detail: None,
        substeps: Vec::new(),
    };
    if reduced == *current || crate::verify::is_no_op(current, &reduced) {
        return Ok(KernelOutcome {
            step: step1,
            answer: Some(answer),
            guards: Vec::new(),
            extra_steps: Vec::new(),
        });
    }
    let step0 = KernelStep {
        after: reduced,
        obligation: Obligation::SystemEquivStep,
        args: Vec::new(),
        kind: StepKind::Transform,
        rule: Some("system_elimination"),
        detail: None,
        substeps: Vec::new(),
    };
    Ok(KernelOutcome {
        step: step0,
        answer: Some(answer),
        guards: Vec::new(),
        extra_steps: vec![(None, step1)],
    })
}

fn render_system(mat: &[Vec<CVal>], vars: &[SymbolId]) -> Result<Expr, Unsupported> {
    let cols = vars.len();
    let mut eqs = Vec::with_capacity(mat.len());
    for row in mat {
        let mut lhs_terms = Vec::new();
        for (coeff, var) in row[..cols].iter().zip(vars) {
            if is_c_zero(coeff) {
                continue;
            }
            if is_c_one(coeff) {
                lhs_terms.push(Expr::Symbol(var.clone()));
            } else {
                lhs_terms.push(Expr::mul(vec![
                    rect_expr(coeff)?,
                    Expr::Symbol(var.clone()),
                ]));
            }
        }
        let lhs = match lhs_terms.len() {
            0 => Expr::int(0),
            1 => lhs_terms.remove(0),
            _ => Expr::add(lhs_terms),
        };
        let rhs = rect_expr(&row[cols])?;
        eqs.push(Expr::rel(RelOp::Eq, canon(&lhs)?, rhs));
    }
    Ok(Expr::System(eqs))
}

fn extract_matrices(eqs: &[Expr], vars: &[SymbolId]) -> Option<(Vec<Vec<CVal>>, Vec<CVal>)> {
    let (mut a, mut b) = (Vec::with_capacity(eqs.len()), Vec::with_capacity(eqs.len()));
    for eq in eqs {
        let Expr::Rel(RelOp::Eq, left, right) = eq else {
            return None;
        };
        let residual = Expr::add(vec![
            left.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
        ]);
        let (row, c) = extract_linear(&residual, vars, 0)?;
        a.push(row);
        b.push(c_zero().sub(&c).ok()?);
    }
    Some((a, b))
}

fn extract_linear(expr: &Expr, vars: &[SymbolId], depth: usize) -> Option<(Vec<CVal>, CVal)> {
    if depth > MAX_DEPTH {
        return None;
    }
    let next = depth + 1;
    let syms = expr.free_symbols();
    if syms.iter().all(|s| !vars.contains(s)) {
        return Some((vec![c_zero(); vars.len()], complex::eval(expr, 0).ok()?));
    }
    match expr {
        Expr::Symbol(s) => {
            let idx = vars.iter().position(|v| v == s)?;
            let mut row = vec![c_zero(); vars.len()];
            row[idx] = c_one();
            Some((row, c_zero()))
        }
        Expr::Add(items) => {
            let (mut row, mut c) = (vec![c_zero(); vars.len()], c_zero());
            for item in items {
                let (r, k) = extract_linear(item, vars, next)?;
                for (slot, val) in row.iter_mut().zip(r) {
                    *slot = slot.add(&val).ok()?;
                }
                c = c.add(&k).ok()?;
            }
            Some((row, c))
        }
        Expr::Mul(items) => {
            let mut scalar = c_one();
            let mut lin: Option<(Vec<CVal>, CVal)> = None;
            for item in items {
                if item.free_symbols().iter().any(|s| vars.contains(s)) {
                    if lin.is_some() {
                        return None;
                    }
                    lin = Some(extract_linear(item, vars, next)?);
                } else {
                    scalar = scalar.mul(&complex::eval(item, 0).ok()?).ok()?;
                }
            }
            let (mut row, c) = lin?;
            for cell in &mut row {
                *cell = cell.mul(&scalar).ok()?;
            }
            Some((row, c.mul(&scalar).ok()?))
        }
        _ => None,
    }
}

fn c_zero() -> CVal {
    CVal::real(QuadSurd::from_rat(&Rat::zero()))
}

fn c_one() -> CVal {
    CVal::real(QuadSurd::from_rat(&Rat::one()))
}

fn is_c_zero(v: &CVal) -> bool {
    v.re.is_zero() && v.im.is_zero()
}

fn is_c_one(v: &CVal) -> bool {
    v.im.is_zero() && v.re == QuadSurd::from_rat(&Rat::one())
}
