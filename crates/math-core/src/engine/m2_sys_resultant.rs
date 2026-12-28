//! Solve two rational equations by finite projection and exact fiber lifting.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Constraint, Expr, Obligation, Opts, RelOp,
    StepDetail, StepKind, SubProof, SubProofRole, SymbolId,
};
use crate::canon::{QuadSurd, canon};

use crate::poly::multivar::MultiPoly;
use crate::poly::surd_poly::{fiber_zero, real_fiber_roots};
use crate::poly::{
    algebra_bridge::{GraphSearch, PlaneProjection},
    planar::Dense,
};

use super::kernels::{KernelOutcome, outcome};
use super::m2_sys_nonlinear_ext2::Tuple;

use super::m2_sys_nonlinear_steps::{BACK_SUB, SOLVE_REDUCED, tuple_lines};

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
    let mut search = GraphSearch::default();
    for [x, y] in [[&vars[0], &vars[1]], [&vars[1], &vars[0]]] {
        if let Some((proof, tuples)) = oriented(&mut search, &rows, x, y) {
            return Some(build_outcome(proof, x, guards, vars, tuples));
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

pub(super) fn build_outcome(
    sub_sol: crate::ast::Solution,
    keep: &SymbolId,
    guards: Vec<Constraint>,
    vars: &[SymbolId; 2],
    tuples: Vec<Tuple>,
) -> KernelOutcome {
    let red_prob = sub_sol.problem.clone();
    let subproof = SubProof {
        role: SubProofRole::SystemEliminated,
        problem: sub_sol.problem,
        method: sub_sol.method,
        target_vars: sub_sol.target_vars,
        domain: sub_sol.domain,
        steps: sub_sol.steps,
        answer: sub_sol.answer,
        confidence: sub_sol.confidence,
    };
    let mut main = outcome(
        red_prob.clone(),
        Obligation::NonlinearSystemProof,
        None,
        Vec::new(),
    );
    main.guards = guards;
    main.step.kind = StepKind::Transform;
    main.step.rule = Some("kernel_eliminate_variable");

    let mut solve_step = outcome(
        red_prob.clone(),
        Obligation::NonlinearSystemProof,
        None,
        vec![Expr::Symbol(keep.clone())],
    )
    .step;
    solve_step.kind = StepKind::Conclusion;
    solve_step.detail = Some(StepDetail::SubProof(Box::new(subproof)));
    main.extra_steps.push((Some(SOLVE_REDUCED), solve_step));

    if tuples.is_empty() {
        main.answer = Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        });
    } else {
        let mut back = outcome(red_prob, Obligation::NonlinearSystemProof, None, Vec::new()).step;
        back.kind = StepKind::Conclusion;
        back.detail = Some(StepDetail::Calculations(tuple_lines(&tuples)));
        main.extra_steps.push((Some(BACK_SUB), back));
        main.answer = Some(Answer::SolutionTuples {
            vars: vars.to_vec(),
            tuples,
            completeness: Completeness::Complete,
        });
    }
    main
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
