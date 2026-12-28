//! Exact pivot and consistency tests for two rows over rational parameters.
use super::super::real_domain::intrinsic_domain;
use super::super::{
    ineq_param::{domain_of, guard},
    multivar_rat::guarded_ratio as ratio,
    systems_param_cramer::rational_row,
};
use super::{
    Answer, BaseSet, Condition, Expr, KernelStep, MultiPoly as P, Obligation, RelOp, SymbolId,
    case_with_rule, substitute_parameters,
};
use crate::ast::{
    Completeness, ConditionalBranch, Constraint, Domain, MatrixStepKind, StepDetail, StepKind,
};

#[path = "systems_rank_facts.rs"]
mod facts;
use facts::Facts;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Coordinates {
    Direct,
    Reciprocal,
}

type Matrix = [[P; 3]; 2];

fn solution(vars: &[SymbolId], values: Vec<(SymbolId, Expr)>) -> Answer {
    let mut free_vars = vars
        .iter()
        .filter(|x| !values.iter().any(|(v, _)| v == *x))
        .cloned()
        .collect::<Vec<_>>();
    free_vars.sort();
    Answer::SystemSolution {
        assignments: values.into_iter().collect(),
        free_vars,
        completeness: Completeness::Complete,
    }
}

fn rows(e: &Expr, vars: &[SymbolId], coords: Coordinates) -> Option<Matrix> {
    let Expr::System(items) = e else { return None };
    let [a, b] = items.as_slice() else {
        return None;
    };
    let read = |item: &Expr| {
        let (row, rhs) = match coords {
            Coordinates::Direct => rational_row(item, vars)?,
            Coordinates::Reciprocal => {
                let (row, rhs, _) =
                    super::super::alg_systems_v43_recip::extract_recip_row(item, vars)?;
                (row, rhs)
            }
        };
        let mut row = row.into_iter();
        Some([row.next()?, row.next().unwrap_or_else(P::zero), rhs])
    };
    Some([read(a)?, read(b)?])
}

enum Decision {
    Split(P),
    Done(Box<Answer>, Option<Constraint>),
    ZeroReciprocal,
}

fn done(answer: Answer) -> Decision {
    Decision::Done(Box::new(answer), None)
}
fn empty() -> Decision {
    done(Answer::NoSolution {
        base_set: BaseSet::Real,
    })
}

fn zero_rows(rows: &Matrix, vars: &[SymbolId], facts: &Facts) -> Decision {
    for r in rows {
        if facts.vanishes(&r[2]) {
            continue;
        }
        if facts.nonzero(&r[2]) {
            return empty();
        }
        return facts.split(&r[2]);
    }
    done(solution(vars, vec![]))
}

fn minor(p: &P, q: &P, u: &P, v: &P) -> Option<P> {
    p.checked_mul(v)
        .ok()?
        .checked_sub(&q.checked_mul(u).ok()?)
        .ok()
}

fn minors([[a, b, u], [c, d, v]]: &Matrix) -> Option<[P; 3]> {
    Some([minor(a, c, b, d)?, minor(u, v, b, d)?, minor(a, c, u, v)?])
}

/// A constant nonzero determinant makes this substitution valid for every
/// parameter value. Do not cancel a factor with a parameter-dependent zero.
pub(in super::super) fn polynomial_pair(problem: &Expr, vars: &[SymbolId]) -> Option<[Expr; 2]> {
    let [det, dx, dy] = minors(&rows(problem, vars, Coordinates::Direct)?)?;
    let inv = det.as_constant()?.checked_recip().ok()?;
    Some([
        dx.checked_scale(&inv).ok()?.to_expr(),
        dy.checked_scale(&inv).ok()?.to_expr(),
    ])
}

// Prefer an already nonzero pivot. When no such entry exists split on
// one coefficient, never on a ratio that could be undefined.
fn pivot(rows: &Matrix, facts: &Facts) -> Option<(usize, usize)> {
    (0..2)
        .flat_map(|j| (0..2).map(move |i| (i, j)))
        .filter(|&(i, j)| !facts.vanishes(&rows[i][j]))
        .min_by_key(|&(i, j)| {
            let p = &rows[i][j];
            (
                !facts.nonzero(p),
                p.as_constant().is_none(),
                p.terms().len(),
                !facts.vanishes(&rows[i][1 - j]),
            )
        })
}

fn regular(
    vars: &[SymbolId],
    coords: Coordinates,
    facts: &Facts,
    det: &P,
    dx: &P,
    dy: &P,
) -> Option<Decision> {
    let [x, y] = vars else { return None };
    if coords == Coordinates::Reciprocal && !(facts.nonzero(dx) && facts.nonzero(dy)) {
        // The inverse of a zero coordinate does not exist. One test covers
        // both axes, including their intersection.
        let product = dx.checked_mul(dy).ok()?;
        return Some(if facts.vanishes(&product) {
            Decision::ZeroReciprocal
        } else {
            facts.split(&product)
        });
    }
    let value = |p: &P| match coords {
        Coordinates::Direct => ratio(p, det),
        Coordinates::Reciprocal => ratio(det, p),
    };
    Some(done(solution(
        vars,
        vec![(x.clone(), value(dx).ok()?), (y.clone(), value(dy).ok()?)],
    )))
}

fn line(
    row: &[P; 3],
    j: usize,
    vars: &[SymbolId],
    coords: Coordinates,
    facts: &Facts,
) -> Option<Decision> {
    let (a, b, e) = (&row[j], &row[1 - j], &row[2]);
    let x = vars[j].clone();
    let mut extra = None;
    let value = if vars.len() == 1 {
        ratio(e, a)
    } else {
        let y = P::var(vars[1 - j].clone());
        match coords {
            Coordinates::Direct => ratio(&e.checked_sub(&b.checked_mul(&y).ok()?).ok()?, a),
            Coordinates::Reciprocal if facts.vanishes(b) => {
                if facts.vanishes(e) {
                    return Some(Decision::ZeroReciprocal);
                }
                if !facts.nonzero(e) {
                    return Some(facts.split(e));
                }
                ratio(a, e)
            }
            Coordinates::Reciprocal => {
                if !facts.nonzero(b) && !facts.nonzero(e) {
                    return Some(facts.split(b));
                }
                // A/x+B/y=E is equivalent on the punctured plane to
                // x(Ey-B)=Ay. Keep the missing value even after reduction.
                let t = if facts.vanishes(e) {
                    b.checked_neg().ok()?
                } else {
                    let t = e.checked_mul(&y).ok()?.checked_sub(b).ok()?;
                    extra = Some(Constraint::non_zero(t.to_expr()));
                    t
                };
                ratio(&a.checked_mul(&y).ok()?, &t)
            }
        }
    }
    .ok()?;
    Some(Decision::Done(
        Box::new(solution(vars, vec![(x, value)])),
        extra,
    ))
}

fn decide(rows: Matrix, vars: &[SymbolId], facts: &Facts, coords: Coordinates) -> Option<Decision> {
    for [a, b, rhs] in &rows {
        if facts.vanishes(a) && facts.vanishes(b) && facts.nonzero(rhs) {
            return Some(empty());
        }
    }
    let [det, dx, dy] = minors(&rows)?;
    if !facts.vanishes(&det) {
        if !facts.nonzero(&det) {
            return Some(facts.split(&det));
        }
        return regular(vars, coords, facts, &det, &dx, &dy);
    }
    let Some((i, j)) = pivot(&rows, facts) else {
        return Some(zero_rows(&rows, vars, facts));
    };
    let pivot = &rows[i][j];
    if !facts.nonzero(pivot) {
        return Some(facts.split(pivot));
    }
    // With this pivot nonzero, vanishing of the other augmented minor
    // follows from the tested one and the zero determinant.
    let residual = if j == 0 { dy } else { dx };
    if !facts.vanishes(&residual) {
        return Some(if facts.nonzero(&residual) {
            empty()
        } else {
            facts.split(&residual)
        });
    }
    line(&rows[i], j, vars, coords, facts)
}

fn case_guard(op: RelOp, p: &P) -> Option<crate::ast::Guard> {
    if !matches!(op, RelOp::Eq | RelOp::Neq) {
        return guard(op, p).ok();
    }
    let base = p.repeated_base();
    let p = base.as_ref().unwrap_or(p);
    if let Some((x, root)) = p.linear_root() {
        return super::root_guard(op, &x, &root).ok();
    }
    guard(op, p).ok()
}

pub(super) fn split(
    problem: &Expr,
    vars: &[SymbolId],
    coords: Coordinates,
) -> Option<Vec<ConditionalBranch>> {
    if !(1..=2).contains(&vars.len())
        || crate::poly::unipoly::coordinate::needs_zero_power_guard(problem)
    {
        return None;
    }
    // If only a projected variable was requested, an independent row
    // can determine it by eliminating the other symbols. Leave those
    // projections to the elimination method.
    if vars.len() == 1 && rows(problem, vars, coords)?.iter().any(|r| r[0].is_zero()) {
        return None;
    }
    let intrinsic = intrinsic_domain(problem);
    let mut pending = vec![vec![]];
    let mut result = vec![];
    while let Some(guards) = pending.pop() {
        let cond = Condition::from_guards(guards.clone());
        let matrix = rows(&substitute_parameters(problem, &cond), vars, coords)?;
        let mut domain = domain_of(&cond);
        domain
            .constraints
            .extend(intrinsic.constraints.iter().cloned());
        let facts = Facts::new(&domain, &cond)?;
        match decide(matrix, vars, &facts, coords)? {
            Decision::Split(p) => {
                if guards.len() >= 12
                    || pending.len() + result.len() + 2 > crate::ast::MAX_CONDITIONAL_BRANCHES
                {
                    return None;
                }
                for op in [RelOp::Eq, RelOp::Neq] {
                    let mut next = guards.clone();
                    next.push(case_guard(op, &p)?);
                    pending.push(next);
                }
            }
            Decision::ZeroReciprocal => {
                let none = Answer::NoSolution {
                    base_set: BaseSet::Real,
                };
                result.push(case_with_rule(
                    problem,
                    cond,
                    none,
                    domain,
                    "system_reciprocal_zero",
                ));
            }
            Decision::Done(answer, extra) => {
                if let Some(c) = extra {
                    domain.insert(c);
                }
                let rule = answer.system_case_rule(coords == Coordinates::Reciprocal);
                result.push(case_with_rule(problem, cond, *answer, domain, rule));
            }
        }
    }
    result.sort_by(|a, b| a.condition.cmp(&b.condition));
    Some(result)
}

/// Write the augmented matrix and the three original minors just once.
/// No division occurs here, including when a whole row vanishes.
pub(super) fn preparation(problem: &Expr, vars: &[SymbolId]) -> Option<KernelStep> {
    let [x, y] = vars else { return None };
    let (coords, name) = if super::super::alg_systems_v43_recip::reciprocal_pair(problem, vars) {
        (Coordinates::Reciprocal, "system_reciprocal_minors")
    } else {
        (Coordinates::Direct, "system_parameter_minors")
    };
    let m = rows(problem, vars, coords)?;
    let augmented = m
        .iter()
        .map(|r| r.iter().map(P::to_expr).collect())
        .collect();
    let mut work = Vec::new();
    for (symbol, l, r) in [("Delta", 0, 1), ("Delta_1", 2, 1), ("Delta_2", 0, 2)] {
        let matrix = m
            .iter()
            .map(|row| vec![row[l].to_expr(), row[r].to_expr()])
            .collect();
        let value = minor(&m[0][l], &m[1][l], &m[0][r], &m[1][r])?.to_expr();
        let mut line = super::super::m4_matrix_steps::det_line(&matrix, &value);
        line.lhs = Some(Expr::sym(symbol));
        work.push(line);
    }
    let mut step = super::super::m4_matrix_steps::step(
        Expr::Matrix(augmented),
        Obligation::MatrixStep {
            kind: MatrixStepKind::AugmentSystem,
        },
        StepKind::Transform,
        name,
    );
    step.args = [x, y]
        .into_iter()
        .map(|s| {
            let v = Expr::Symbol(s.clone());
            if coords == Coordinates::Reciprocal {
                Expr::pow(v, Expr::int(-1))
            } else {
                v
            }
        })
        .collect();
    step.detail = Some(StepDetail::Calculations(work));
    Some(step)
}
