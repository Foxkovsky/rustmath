//! Solve two rational equations by finite projection and exact fiber lifting.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Expr, Opts, RelOp, SubProof, SymbolId,
};
use crate::canon::{QuadSurd, canon};

use crate::poly::multivar::MultiPoly;
use crate::poly::surd_poly::{fiber_zero, real_fiber_roots};
use crate::poly::{
    algebra_bridge::{GraphSearch, PlaneProjection},
    planar::Dense,
};

use super::kernels::KernelOutcome;
use super::m2_sys_nonlinear_ext2::Tuple;

use super::m2_sys_nonlinear_steps::lift;

/// Project either orientation within a single algebra budget.
pub(super) fn solve(rows: &[Expr], vars: &[SymbolId; 2]) -> Option<KernelOutcome> {
    let [p, q] = rows else { return None };
    let mut guards = Vec::new();
    let mut read = |row: &Expr| {
        let (l, r) = super::alg_eq::equation_parts(row)?;
        let diff = super::alg_eq::difference(l, r);
        if let Ok(Some(poly)) = MultiPoly::from_expr(&diff) {
            return Some((poly, MultiPoly::one()));
        }
        guards.extend(super::multivar_rat::collect_denom_guards(&diff));
        crate::poly::rational::extract_multivar_rational(&diff).ok()?
    };
    let rows = [read(p)?, read(q)?];
    if let Some(lifted) = super::m2_sys_nonlinear_atoms::solve_powers(&rows, vars, &guards) {
        return Some(lifted);
    }
    let mut search = GraphSearch::default();
    for [x, y] in [[&vars[0], &vars[1]], [&vars[1], &vars[0]]] {
        if let Some((proof, tuples)) = oriented(&mut search, &rows, x, y) {
            return Some(lift(SubProof::eliminated(proof), x, guards, vars, tuples));
        }
    }
    None
}

fn oriented(
    search: &mut GraphSearch,
    rows: &[(MultiPoly, MultiPoly); 2],
    x: &SymbolId,
    y: &SymbolId,
) -> Option<(crate::ast::Solution, Vec<Tuple>)> {
    let read = |p: &MultiPoly| Dense::from_multi(p, y, x);
    let equations = [read(&rows[0].0)?, read(&rows[1].0)?];
    let poles = [read(&rows[0].1)?, read(&rows[1].1)?];
    let (projection, proof, values) = project(search, &equations, x)?;
    let mut tuples = Vec::new();
    for t in values {
        let den = [poles[0].eval_param(&t)?, poles[1].eval_param(&t)?];
        if den.iter().any(|d| d.iter().all(QuadSurd::is_zero)) {
            continue;
        }
        let h = projection.at(&t)?;
        for z in real_fiber_roots(&h, search)? {
            if fiber_zero(&den[0], &z)? || fiber_zero(&den[1], &z)? {
                continue;
            }
            tuples.push(Tuple::from([
                (x.clone(), canon(&t.to_expr()).ok()?),
                (y.clone(), canon(&z.to_expr()).ok()?),
            ]));
        }
    }
    tuples.sort();
    Some((proof, tuples))
}

pub(super) fn project(
    search: &mut GraphSearch,
    rows: &[Dense],
    coordinate: &SymbolId,
) -> Option<(PlaneProjection, crate::ast::Solution, Vec<QuadSurd>)> {
    let proj = search.project(rows)?;
    let eq = canon(&Expr::rel(
        RelOp::Eq,
        proj.polynomial.to_expr(coordinate),
        Expr::int(0),
    ))
    .ok()?;
    let opts = if eq.free_symbols().is_empty() {
        Opts::new()
    } else {
        Opts::new().with_target_var(coordinate.clone())
    };
    let proof = crate::solve(&eq, &opts).ok()?;
    if proof.confidence != Confidence::Proved {
        return None;
    }
    let values = match &proof.answer {
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        } => roots
            .iter()
            .map(|r| QuadSurd::try_from_expr(&r.expr).ok().flatten())
            .collect::<Option<Vec<_>>>()?,
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => vec![],
        _ => return None,
    };
    Some((proj, proof, values))
}
