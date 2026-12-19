//! Two-row systems with a monomial pivot. Split on its factors before dividing.
use super::super::{
    ineq_param::{domain_of, guard},
    systems_param_cramer::row,
};
use super::{
    Answer, BaseSet, Completeness, Condition, Expr, MultiPoly as P, Obligation, RelOp, SymbolId,
    branch, substitute_parameters,
};
use crate::ast::{ConditionalBranch, Guard};

fn ratio(n: &P, d: &P) -> Option<Expr> {
    if n.is_zero() {
        return Some(Expr::int(0));
    }
    if let Some(q) = n.exact_div(d).ok()? {
        return Some(q.to_expr());
    }
    if let Some(q) = d.exact_div(n).ok()? {
        return Some(Expr::pow(q.to_expr(), Expr::int(-1)));
    }
    if d.terms().len() == 1 {
        for symbol in d.terms().keys().next()?.keys() {
            let factor = P::var(symbol.clone());
            if let Some(reduced) = n.exact_div(&factor).ok()? {
                return ratio(&reduced, &d.exact_div(&factor).ok()??);
            }
        }
    }
    Some(Expr::mul(vec![
        n.to_expr(),
        Expr::pow(d.to_expr(), Expr::int(-1)),
    ]))
}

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

fn unknown(p: &P, guards: &[Guard]) -> Option<P> {
    if p.terms().len() != 1 {
        return None;
    }
    p.terms()
        .keys()
        .next()?
        .keys()
        .map(|v| P::var(v.clone()))
        .find(|f| {
            !guards
                .iter()
                .any(|g| g.op() == RelOp::Neq && *g.lhs() == f.to_expr())
        })
}

fn rows(e: &Expr, vars: &[SymbolId]) -> Option<[[P; 3]; 2]> {
    let Expr::System(items) = e else { return None };
    let [a, b] = items.as_slice() else {
        return None;
    };
    let read = |item: &Expr| {
        let (c, r) = row(item, vars).ok()?;
        Some([
            P::from_expr(c.first()?).ok()??,
            match c.get(1) {
                Some(x) => P::from_expr(x).ok()??,
                None => P::zero(),
            },
            P::from_expr(&r).ok()??,
        ])
    };
    Some([read(a)?, read(b)?])
}

enum Decision {
    Split(P),
    Done(Box<Answer>),
}

fn done(answer: Answer) -> Decision {
    Decision::Done(Box::new(answer))
}
fn zero_rows(rows: [[P; 3]; 2], vars: &[SymbolId], guards: &[Guard]) -> Option<Decision> {
    for r in rows {
        if let Some(f) = unknown(&r[2], guards) {
            return Some(Decision::Split(f));
        }
        if !r[2].is_zero() {
            return (r[2].terms().len() == 1).then_some(done(Answer::NoSolution {
                base_set: BaseSet::Real,
            }));
        }
    }
    Some(done(solution(vars, vec![])))
}
fn minor(p: &P, q: &P, u: &P, v: &P) -> Option<P> {
    p.checked_mul(v)
        .ok()?
        .checked_sub(&q.checked_mul(u).ok()?)
        .ok()
}
fn decide(mut rows: [[P; 3]; 2], vars: &[SymbolId], guards: &[Guard]) -> Option<Decision> {
    use Decision::Split;
    let Some(j) = (0..vars.len()).find(|&j| rows.iter().any(|r| !r[j].is_zero())) else {
        return zero_rows(rows, vars, guards);
    };
    if rows[0][j].is_zero() {
        rows.swap(0, 1)
    }
    let pivot = &rows[0][j];
    if pivot.terms().len() != 1 || pivot.as_constant().is_some() {
        return None;
    }
    if let Some(f) = unknown(pivot, guards) {
        return Some(Split(f));
    }
    let [[a, b, u], [c, d, v]] = &rows;
    let det = minor(a, c, b, d)?;
    if let Some(f) = unknown(&det, guards) {
        return Some(Split(f));
    }
    let singular = if det.terms().len() > 1 {
        let zero = guard(RelOp::Eq, &det).ok()?;
        if !guards.contains(&zero) && !guards.contains(&guard(RelOp::Neq, &det).ok()?) {
            return Some(Split(det));
        }
        guards.contains(&zero)
    } else {
        det.is_zero()
    };
    let dy = minor(a, c, u, v)?;
    let dx = minor(u, v, b, d)?;
    if !singular {
        return Some(done(solution(
            vars,
            vec![
                (vars[0].clone(), ratio(&dx, &det)?),
                (vars[1].clone(), ratio(&dy, &det)?),
            ],
        )));
    }
    let residual = if j == 0 { dy } else { dx };
    if !residual.is_zero() && (det.is_zero() || residual.exact_div(&det).ok()?.is_none()) {
        return None;
    }
    let rhs = if vars.len() == 1 {
        u.clone()
    } else {
        u.checked_sub(
            &rows[0][1 - j]
                .checked_mul(&P::var(vars[1 - j].clone()))
                .ok()?,
        )
        .ok()?
    };
    Some(done(solution(
        vars,
        vec![(vars[j].clone(), ratio(&rhs, pivot)?)],
    )))
}

pub(super) fn split(problem: &Expr, vars: &[SymbolId]) -> Option<Vec<ConditionalBranch>> {
    if !(1..=2).contains(&vars.len())
        || crate::poly::unipoly::coordinate::needs_zero_power_guard(problem)
    {
        return None;
    }
    let mut pending = vec![vec![]];
    let mut result = vec![];
    while let Some(guards) = pending.pop() {
        let cond = Condition::from_guards(guards.clone());
        let matrix = rows(&substitute_parameters(problem, &cond), vars)?;
        match decide(matrix, vars, &guards)? {
            Decision::Split(p) => {
                if guards.len() >= 4 {
                    return None;
                }
                for op in [RelOp::Eq, RelOp::Neq] {
                    let mut next = guards.clone();
                    next.push(guard(op, &p).ok()?);
                    pending.push(next);
                }
            }
            Decision::Done(answer) => {
                let answer = *answer;
                let proof = if matches!(answer, Answer::NoSolution { .. }) {
                    Obligation::NoSolutionProof
                } else {
                    Obligation::SystemSubstitution
                };
                let domain = domain_of(&cond);
                result.push(branch(problem, cond, answer, proof, domain));
            }
        }
    }
    result.sort_by(|a, b| a.condition.cmp(&b.condition));
    Some(result)
}
