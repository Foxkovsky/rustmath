//! Exact pivot and consistency tests for two rows over rational parameters.
use super::super::real_domain::intrinsic_domain;
use super::super::{
    ineq_param::{domain_of, guard},
    multivar_rat::guarded_ratio as ratio,
    systems_param_cramer::row,
};
use super::{
    Answer, BaseSet, Completeness, Condition, Expr, MultiPoly as P, Obligation, RelOp, SymbolId,
    branch, substitute_parameters,
};
use crate::ast::{ConditionalBranch, Constraint, Domain};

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

fn rows(e: &Expr, vars: &[SymbolId]) -> Option<[[P; 3]; 2]> {
    let Expr::System(items) = e else { return None };
    let [a, b] = items.as_slice() else {
        return None;
    };
    let read = |item: &Expr| {
        if !super::super::systems_param_cramer::param_rational_linear(item, vars) {
            return None;
        }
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
fn empty() -> Decision {
    done(Answer::NoSolution {
        base_set: BaseSet::Real,
    })
}

#[derive(Default)]
struct Facts {
    zero: Vec<P>,
    zero_vars: std::collections::BTreeSet<SymbolId>,
    nonzero: Vec<P>,
}

impl Facts {
    fn new(domain: &Domain, condition: &Condition) -> Option<Self> {
        let mut result = Self::default();
        for c in &domain.constraints {
            let terms = match c {
                Constraint::NonZero(e) => (&mut result.nonzero, e),
                Constraint::Zero(e) => (&mut result.zero, e),
                _ => continue,
            };
            let expr = substitute_parameters(terms.1, condition);
            if let Some(p) = P::from_expr(&expr).ok()?
                && !p.is_zero()
                && p.as_constant().is_none()
            {
                terms.0.push(p);
            }
        }
        for p in &result.zero {
            // A nonzero equality after setting t=0 proves that t itself
            // cannot vanish here, even if the remaining coefficient depends
            // on a parameter (e.g. 2m-mn+n^2=0 with m nonzero).
            for v in p.to_expr().free_symbols() {
                let atom = P::var(v.clone());
                if !result.known_factor(&atom)
                    && p.substitute_var(&v, &P::zero())
                        .is_ok_and(|at_zero| result.nonzero(&at_zero))
                {
                    result.nonzero.push(atom);
                }
            }
        }
        for p in &result.zero {
            if p.terms().len() == 1 || p.even_form_sign().is_some() {
                for m in p.terms().keys().filter(|m| m.len() == 1) {
                    result.zero_vars.extend(m.keys().cloned());
                }
            }
        }
        Some(result)
    }

    fn vanishes(&self, p: &P) -> bool {
        p.terms()
            .keys()
            .all(|m| m.keys().any(|v| self.zero_vars.contains(v)))
            || self
                .zero
                .iter()
                .any(|q| p.exact_div(q).ok().flatten().is_some())
    }

    // Dividing a test by a factor requires its own nonzero witness.
    // In particular a common x or y in an augmented row is not enough.
    fn known_factor(&self, p: &P) -> bool {
        !p.is_zero()
            && (p.as_constant().is_some()
                || self
                    .nonzero
                    .iter()
                    .any(|q| q.exact_div(p).ok().flatten().is_some()))
    }

    fn strip(&self, p: &P) -> P {
        if p.is_zero() {
            return p.clone();
        }
        let mut part = p.clone();
        let vars = p
            .terms()
            .keys()
            .next()
            .into_iter()
            .flat_map(|m| m.keys())
            .map(|x| P::var(x.clone()))
            .filter(|v| self.known_factor(v));
        for q in self.nonzero.iter().cloned().chain(vars) {
            while let Ok(Some(r)) = part.exact_div(&q) {
                part = r;
            }
        }
        part
    }

    fn nonzero(&self, p: &P) -> bool {
        if self.known_factor(p) {
            return true;
        }
        let reduced = self.strip(p);
        if self.known_factor(&reduced) {
            return true;
        }
        // Like-signed even terms cannot cancel over the reals. At least
        // one of them must be nonzero on this entire branch.
        reduced.even_form_sign().is_some()
            && reduced
                .terms()
                .keys()
                .any(|m| m.keys().all(|v| self.known_factor(&P::var(v.clone()))))
    }

    fn split(&self, p: &P) -> Decision {
        let reduced = self.strip(p);
        // Specialize a common parameter at zero before splitting the
        // remaining polynomial. This keeps the leading-coefficient drop.
        if let Some(m) = reduced.terms().keys().next()
            && let Some(v) = m
                .keys()
                .find(|v| reduced.terms().keys().all(|q| q.contains_key(*v)))
        {
            return Decision::Split(P::var(v.clone()));
        }
        Decision::Split(reduced)
    }
}

fn zero_rows(rows: &[[P; 3]; 2], vars: &[SymbolId], facts: &Facts) -> Decision {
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
fn pivot(rows: &[[P; 3]; 2], facts: &Facts) -> Option<(usize, usize)> {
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

fn decide(mut rows: [[P; 3]; 2], vars: &[SymbolId], facts: &Facts) -> Option<Decision> {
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
        let [x, y] = vars else {
            return None;
        };
        return Some(done(solution(
            vars,
            vec![
                (x.clone(), ratio(&dx, &det).ok()?),
                (y.clone(), ratio(&dy, &det).ok()?),
            ],
        )));
    }
    let Some((i, j)) = pivot(&rows, facts) else {
        return Some(zero_rows(&rows, vars, facts));
    };
    rows.swap(0, i);
    let pivot = &rows[0][j];
    if !facts.nonzero(pivot) {
        return Some(facts.split(pivot));
    }
    let u = &rows[0][2];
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
        vec![(vars[j].clone(), ratio(&rhs, pivot).ok()?)],
    )))
}

fn case_guard(op: RelOp, p: &P) -> Option<crate::ast::Guard> {
    if let Some((x, root)) = p.linear_root() {
        return super::root_guard(op, &x, &root).ok();
    }
    guard(op, p).ok()
}

pub(super) fn split(problem: &Expr, vars: &[SymbolId]) -> Option<Vec<ConditionalBranch>> {
    if !(1..=2).contains(&vars.len())
        || crate::poly::unipoly::coordinate::needs_zero_power_guard(problem)
    {
        return None;
    }
    // If only a projected variable was requested, an independent row
    // can determine it by eliminating the other symbols. Leave those
    // projections to the elimination method.
    if vars.len() == 1 && rows(problem, vars)?.iter().any(|r| r[0].is_zero()) {
        return None;
    }
    let intrinsic = intrinsic_domain(problem);
    let mut pending = vec![vec![]];
    let mut result = vec![];
    while let Some(guards) = pending.pop() {
        let cond = Condition::from_guards(guards.clone());
        let matrix = rows(&substitute_parameters(problem, &cond), vars)?;
        let mut domain = domain_of(&cond);
        domain
            .constraints
            .extend(intrinsic.constraints.iter().cloned());
        let facts = Facts::new(&domain, &cond)?;
        match decide(matrix, vars, &facts)? {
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
            Decision::Done(answer) => {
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
