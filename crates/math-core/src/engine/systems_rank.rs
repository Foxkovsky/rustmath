//! Exact pivot and consistency tests for two rows over rational parameters.
use super::super::real_domain::intrinsic_domain;
use super::super::{
    ineq_param::{domain_of, guard},
    multivar_rat::guarded_ratio as ratio,
    systems_param_cramer::rational_row,
};
use super::{
    Answer, BaseSet, Completeness, Condition, Expr, MultiPoly as P, Obligation, RelOp, SymbolId,
    branch, substitute_parameters,
};
use crate::ast::{ConditionalBranch, Constraint, Domain};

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
            empty()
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
                    return Some(empty());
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
    let [[a, b, u], [c, d, v]] = &rows;
    let det = minor(a, c, b, d)?;
    let dy = minor(a, c, u, v)?;
    let dx = minor(u, v, b, d)?;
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
            Decision::Done(answer, extra) => {
                if let Some(c) = extra {
                    domain.insert(c);
                }
                let answer = *answer;
                let proof = if matches!(answer, Answer::NoSolution { .. }) {
                    Obligation::NoSolutionProof
                } else {
                    Obligation::SystemSubstitution
                };
                result.push(branch(problem, cond, answer, proof, domain));
            }
        }
    }
    result.sort_by(|a, b| a.condition.cmp(&b.condition));
    Some(result)
}
