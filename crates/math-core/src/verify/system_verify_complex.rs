#![forbid(unsafe_code)]
//! Verify affine graphs by substitution and independent elimination over exact fields.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Answer, BaseSet, Completeness, Expr, RelOp, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::complex_verify_core::{Complex, split};
use super::obligations::VerificationContext;

const MAX_SYS_VARS: usize = 5;
const MAX_SYS_DEPTH: usize = 48;

pub(super) fn field(ctx: &VerificationContext<'_>) -> bool {
    fn radical(e: &Expr) -> bool {
        matches!(e, Expr::Func(crate::ast::FuncKind::Sqrt, _)) || e.any_child(radical)
    }
    ctx.active_domain.base_set == BaseSet::Complex
        || (ctx.active_domain.base_set == BaseSet::Real
            && real(ctx.original_problem)
            && radical(ctx.original_problem))
}

fn real(e: &Expr) -> bool {
    match e {
        Expr::Int(_) | Expr::Rat(_) | Expr::Symbol(_) => true,
        Expr::Func(crate::ast::FuncKind::Sqrt, args) => {
            matches!(args.as_slice(),[Expr::Int(i)] if !i.is_negative())
        }
        Expr::Add(v) | Expr::Mul(v) | Expr::System(v) => v.iter().all(real),
        Expr::Rel(RelOp::Eq, a, b) => real(a) && real(b),
        _ => false,
    }
}

struct ComplexSystem {
    a: Vec<Vec<Complex>>,
    b: Vec<Complex>,
}

struct ComplexRref {
    matrix: Vec<Vec<Complex>>,
    pivots: Vec<usize>,
    inconsistent: bool,
}

/// Verifies `Answer::SystemSolution` for a complex linear system under `BaseSet::Complex`.
pub(crate) fn check_complex_system_answer(
    ctx: &VerificationContext<'_>,
) -> Result<(), VerifyFailure> {
    if !field(ctx) || (ctx.active_domain.base_set == BaseSet::Real && !real(ctx.original_problem)) {
        return Err(VerifyFailure::SystemRankMismatch);
    }
    let Some(Answer::SystemSolution {
        assignments,
        free_vars,
        completeness,
    }) = ctx.answer
    else {
        return Err(VerifyFailure::SystemRankMismatch);
    };
    let vars = sorted_vars(ctx.target_vars);
    let sys =
        extract_system(ctx.original_problem, &vars).ok_or(VerifyFailure::SystemRankMismatch)?;
    check_partition(assignments, free_vars, &vars)?;
    if ctx.active_domain.base_set == BaseSet::Real && !assignments.values().all(real) {
        return Err(VerifyFailure::SystemRankMismatch);
    }
    check_graph(&sys, &vars, assignments, free_vars).ok_or(VerifyFailure::SystemRankMismatch)?;
    if *completeness != Completeness::Complete {
        return Ok(());
    }
    let rref = rref_complex(&sys.a, &sys.b).ok_or(VerifyFailure::SystemRankMismatch)?;
    if rref.inconsistent || rref.pivots.len() + free_vars.len() != vars.len() {
        return Err(VerifyFailure::SystemRankMismatch);
    }
    Ok(())
}

// Free coordinates have the identity matrix as their block, so the columns are independent.
fn check_graph(
    sys: &ComplexSystem,
    vars: &[SymbolId],
    assignments: &BTreeMap<SymbolId, Expr>,
    free: &[SymbolId],
) -> Option<()> {
    let mut graph = vec![];
    for v in vars {
        let value = assignments
            .get(v)
            .cloned()
            .unwrap_or_else(|| Expr::Symbol(v.clone()));
        let (mut basis, offset) = extract_linear(&value, free, 0)?;
        basis.push(offset);
        graph.push(basis);
    }
    for (row, rhs) in sys.a.iter().zip(&sys.b) {
        for j in 0..=free.len() {
            let mut residual = if j == free.len() {
                c_zero().sub(rhs)?
            } else {
                c_zero()
            };
            for (a, v) in row.iter().zip(&graph) {
                residual = residual.add(&a.mul(&v[j])?)?;
            }
            if residual != c_zero() {
                return None;
            }
        }
    }
    Some(())
}

/// Verifies a `SystemEquiv` transform step between two complex linear systems.
pub(crate) fn check_complex_system_equiv(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Result<(), VerifyFailure> {
    if !field(ctx)
        || (ctx.active_domain.base_set == BaseSet::Real
            && !(real(&step.before) && real(&step.after)))
    {
        return Err(VerifyFailure::SystemRankMismatch);
    }
    let vars = sorted_vars(ctx.target_vars);
    let left = extract_system(&step.before, &vars).ok_or(VerifyFailure::SystemRankMismatch)?;
    let right = extract_system(&step.after, &vars).ok_or(VerifyFailure::SystemRankMismatch)?;
    let r1 = rref_complex(&left.a, &left.b).ok_or(VerifyFailure::SystemRankMismatch)?;
    let r2 = rref_complex(&right.a, &right.b).ok_or(VerifyFailure::SystemRankMismatch)?;
    (r1.matrix == r2.matrix && r1.inconsistent == r2.inconsistent)
        .then_some(())
        .ok_or(VerifyFailure::SystemRankMismatch)
}

/// Independently proves a complex linear system is inconsistent (`rank A < rank [A|b]`).
pub(crate) fn check_complex_system_no_solution(
    ctx: &VerificationContext<'_>,
) -> Result<(), VerifyFailure> {
    if !field(ctx) || (ctx.active_domain.base_set == BaseSet::Real && !real(ctx.original_problem)) {
        return Err(VerifyFailure::NoSolutionUnproved);
    }
    let vars = sorted_vars(ctx.target_vars);
    let sys =
        extract_system(ctx.original_problem, &vars).ok_or(VerifyFailure::NoSolutionUnproved)?;
    let rref = rref_complex(&sys.a, &sys.b).ok_or(VerifyFailure::NoSolutionUnproved)?;
    rref.inconsistent
        .then_some(())
        .ok_or(VerifyFailure::NoSolutionUnproved)
}

fn sorted_vars(vars: &[SymbolId]) -> Vec<SymbolId> {
    let mut out = vars.to_vec();
    out.sort();
    out.dedup();
    out
}

fn check_partition(
    assignments: &BTreeMap<SymbolId, Expr>,
    free_vars: &[SymbolId],
    vars: &[SymbolId],
) -> Result<(), VerifyFailure> {
    let assigned: BTreeSet<_> = assignments.keys().cloned().collect();
    let free: BTreeSet<_> = free_vars.iter().cloned().collect();
    let expected: BTreeSet<_> = vars.iter().cloned().collect();
    let union: BTreeSet<_> = assigned.union(&free).cloned().collect();
    (assigned.is_disjoint(&free) && union == expected && free_vars.windows(2).all(|p| p[0] < p[1]))
        .then_some(())
        .ok_or(VerifyFailure::SystemRankMismatch)
}

fn extract_system(expr: &Expr, vars: &[SymbolId]) -> Option<ComplexSystem> {
    if vars.is_empty() || vars.len() > MAX_SYS_VARS {
        return None;
    }
    let Expr::System(eqs) = expr else {
        return None;
    };
    if eqs.is_empty() || eqs.len() > MAX_SYS_VARS {
        return None;
    }
    let (mut a, mut b) = (Vec::with_capacity(eqs.len()), Vec::with_capacity(eqs.len()));
    for eq in eqs {
        let Expr::Rel(RelOp::Eq, left, right) = eq else {
            return None;
        };
        let residual = Expr::add(vec![
            left.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
        ]);
        let (row, const_term) = extract_linear(&residual, vars, 0)?;
        a.push(row);
        b.push(c_zero().sub(&const_term)?);
    }
    Some(ComplexSystem { a, b })
}

fn extract_linear(expr: &Expr, vars: &[SymbolId], depth: usize) -> Option<(Vec<Complex>, Complex)> {
    if depth > MAX_SYS_DEPTH {
        return None;
    }
    let next = depth + 1;
    let syms = expr.free_symbols();
    if syms.iter().all(|s| !vars.contains(s)) {
        return Some((vec![c_zero(); vars.len()], split(expr)?));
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
                    *slot = slot.add(&val)?;
                }
                c = c.add(&k)?;
            }
            Some((row, c))
        }
        Expr::Mul(items) => {
            let mut scalar = c_one();
            let mut lin: Option<(Vec<Complex>, Complex)> = None;
            for item in items {
                if item.free_symbols().iter().any(|s| vars.contains(s)) {
                    if lin.is_some() {
                        return None;
                    }
                    lin = Some(extract_linear(item, vars, next)?);
                } else {
                    scalar = scalar.mul(&split(item)?)?;
                }
            }
            let (mut row, c) = lin?;
            for cell in &mut row {
                *cell = cell.mul(&scalar)?;
            }
            Some((row, c.mul(&scalar)?))
        }
        _ => None,
    }
}

fn rref_complex(a: &[Vec<Complex>], b: &[Complex]) -> Option<ComplexRref> {
    let rows = a.len();
    let cols = a.first()?.len();
    let mut mat: Vec<Vec<Complex>> = a
        .iter()
        .zip(b)
        .map(|(r, rhs)| {
            let mut full = r.clone();
            full.push(rhs.clone());
            full
        })
        .collect();
    let mut pivots = Vec::new();
    let mut pivot_row = 0usize;
    for col in 0..cols {
        if pivot_row == rows {
            break;
        }
        let Some(found) = (pivot_row..rows).find(|&r| !mat[r][col].is_zero()) else {
            continue;
        };
        mat.swap(pivot_row, found);
        let inv = mat[pivot_row][col].inverse()?;
        for cell in &mut mat[pivot_row][col..=cols] {
            *cell = cell.mul(&inv)?;
        }
        for r in 0..rows {
            if r == pivot_row || mat[r][col].is_zero() {
                continue;
            }
            let factor = mat[r][col].clone();
            for c in col..=cols {
                let sub_val = factor.mul(&mat[pivot_row][c])?;
                mat[r][c] = mat[r][c].sub(&sub_val)?;
            }
        }
        pivots.push(col);
        pivot_row += 1;
    }
    let inconsistent = mat
        .iter()
        .any(|r| r[..cols].iter().all(Complex::is_zero) && !r[cols].is_zero());
    Some(ComplexRref {
        matrix: mat,
        pivots,
        inconsistent,
    })
}

fn c_zero() -> Complex {
    Complex::real(QuadSurd::from_rat(&Rat::zero()))
}

fn c_one() -> Complex {
    Complex::real(QuadSurd::from_rat(&Rat::one()))
}
