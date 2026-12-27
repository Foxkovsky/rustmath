//! Certify an intersection of parameter-dependent half-lines. Instead of
//! selecting tight endpoints, test both implications by eliminating x from
//! each counterexample system. An endpoint comparison can switch only on
//! the zero set of a coefficient or of a two-row determinant.
use super::super::{
    interval_roots::certified_cuts,
    interval_scan::{cell_samples, sorted_critical},
    param_partition_1d::region,
    rational_eval::univariate_fraction,
    system_verify::polynomial_row,
};
use super::{
    Answer, BranchReport, ConditionalBranch, Expr, Obligation, RelOp, SymbolId,
    VerificationContext, VerifyFailure,
};
use crate::ast::{BaseSet, Bound, Confidence, Endpoint, StepKind, StepReport};
use crate::canon::interval::real_set::{Bound as Edge, RealSet};
use crate::canon::surd::QuadSurd as Q;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly as P;
use crate::poly::unipoly::{UniPoly as U, coordinate::needs_zero_power_guard};
use core::cmp::Ordering::{Equal, Greater, Less};

/// A source row is a*x <= b. A claimed endpoint b/a instead has a
/// prescribed direction. Its denominator must be nonzero on this branch.
struct Row {
    a: U,
    b: U,
    strict: bool,
    lower: Option<bool>,
}

fn read_source(expr: &Expr, x: &SymbolId, t: &SymbolId) -> Option<Row> {
    if needs_zero_power_guard(expr) {
        return None;
    }
    let Expr::Rel(op, l, r) = expr else {
        return None;
    };
    let diff = P::from_expr(l)
        .ok()??
        .checked_sub(&P::from_expr(r).ok()??)
        .ok()?;
    let (parts, rhs) = polynomial_row(&diff, std::slice::from_ref(x))?;
    let coefficient = |p: &P| {
        let u = U::from_sparse(p, t).ok()?;
        match op {
            RelOp::Lt | RelOp::Le => Some(u),
            RelOp::Gt | RelOp::Ge => u.checked_neg().ok(),
            _ => None,
        }
    };
    Some(Row {
        a: coefficient(parts.first()?)?,
        b: coefficient(&rhs)?,
        strict: matches!(op, RelOp::Lt | RelOp::Gt),
        lower: None,
    })
}

fn bound(out: &mut Vec<Row>, edge: &Bound, t: &SymbolId, lower: bool) -> Option<()> {
    match edge.endpoint() {
        Endpoint::Finite(e) => {
            let (b, a) = univariate_fraction(e, &Expr::int(0), t)?;
            if a.is_zero() {
                return None;
            }
            out.push(Row {
                a,
                b,
                lower: Some(lower),
                strict: !edge.is_inclusive(),
            });
        }
        Endpoint::NegInf if lower && !edge.is_inclusive() => {}
        Endpoint::PosInf if !lower && !edge.is_inclusive() => {}
        _ => return None,
    }
    Some(())
}

fn samples(rows: &[Row], guard: &RealSet<Q>) -> Option<Vec<Q>> {
    let mut cuts = vec![];
    for iv in &guard.ivs {
        for end in [&iv.lo, &iv.hi] {
            if let Edge::Finite { val, .. } = end {
                cuts.push(val.clone());
            }
        }
    }
    let mut polys = vec![];
    for (i, p) in rows.iter().enumerate() {
        polys.push(p.a.clone());
        if p.a.is_zero() {
            polys.push(p.b.clone());
        }
        for r in &rows[..i] {
            let ab = r.b.checked_mul(&p.a).ok()?;
            let ba = r.a.checked_mul(&p.b).ok()?;
            polys.push(ab.checked_sub(&ba).ok()?);
        }
    }
    for p in &polys {
        cuts.extend(certified_cuts(p)?);
    }
    let mut points = sorted_critical(cuts)?;
    points.extend(cell_samples(&points)?);
    let mut inside = vec![];
    for p in points {
        if guard.contains(&p)? {
            inside.push(p);
        }
    }
    (!inside.is_empty()).then_some(inside)
}

struct Test {
    a: Q,
    b: Q,
    strict: bool,
}
impl Test {
    fn reverse(&self, strict: bool) -> Option<Self> {
        let zero = Q::from_rat(&Rat::zero());
        Some(Self {
            a: zero.checked_sub(&self.a).ok()?,
            b: zero.checked_sub(&self.b).ok()?,
            strict,
        })
    }
    fn at(row: &Row, p: &Q) -> Option<Self> {
        let test = Self {
            a: row.a.eval_surd(p).ok()?,
            b: row.b.eval_surd(p).ok()?,
            strict: row.strict,
        };
        if let Some(lower) = row.lower {
            let sign = test.a.sign_real().ok()?;
            if sign == Equal {
                return None;
            }
            if lower != (sign == Less) {
                return test.reverse(row.strict);
            }
        }
        Some(test)
    }
}

/// Fourier-Motzkin in a single variable. Constant rows must hold, and
/// every lower bound must be compatible with every upper bound.
fn feasible<'a>(tests: impl IntoIterator<Item = &'a Test>) -> Option<bool> {
    let (mut lower, mut upper) = (vec![], vec![]);
    for r in tests {
        match r.a.sign_real().ok()? {
            Less => lower.push(r),
            Greater => upper.push(r),
            Equal => match r.b.sign_real().ok()? {
                Less => return Some(false),
                Equal if r.strict => return Some(false),
                _ => {}
            },
        }
    }
    for l in lower {
        for h in &upper {
            let left = l.b.checked_mul(&h.a).ok()?;
            let right = h.b.checked_mul(&l.a).ok()?;
            match left.cmp_real(&right).ok()? {
                Less => return Some(false),
                Equal if l.strict || h.strict => return Some(false),
                _ => {}
            }
        }
    }
    Some(true)
}

fn implies(premise: &[Test], conclusion: &[Test]) -> Option<bool> {
    for row in conclusion {
        let opposite = row.reverse(!row.strict)?;
        if feasible(premise.iter().chain([&opposite]))? {
            return Some(false);
        }
    }
    Some(true)
}

fn equivalent(rows: &[Row], n: usize, empty: bool, p: &Q) -> Option<bool> {
    let tests = rows
        .iter()
        .map(|r| Test::at(r, p))
        .collect::<Option<Vec<_>>>()?;
    let (source, claim) = tests.split_at(n);
    if empty {
        return Some(!feasible(source)?);
    }
    Some(feasible(claim)? && implies(source, claim)? && implies(claim, source)?)
}

fn prove(
    problem: &Expr,
    ctx: &VerificationContext<'_>,
    branch: &ConditionalBranch,
) -> Option<StepReport> {
    let Expr::System(input) = problem else {
        return None;
    };
    let [x] = ctx.target_vars else { return None };
    let [step] = branch.steps.as_slice() else {
        return None;
    };
    let mut vars = problem.free_symbols();
    if !(2..=3).contains(&input.len()) || vars.len() != 2 || !vars.remove(x) {
        return None;
    }
    let t = vars.pop_first()?;
    let guard = region(branch.condition.guards(), &t)?;
    let (rule, after) = branch.answer.interval_statement(x)?;
    if branch.confidence != Confidence::Proved
        || ctx.active_domain.base_set != BaseSet::Real
        || step.rule.as_str() != rule
        || step.before != *ctx.original_problem
        || step.after != after
        || step.kind != StepKind::Conclusion
        || step.detail.is_some()
        || !step.substeps.is_empty()
        || !step.args.is_empty()
        || step.confidence != Confidence::Proved
    {
        return None;
    }
    let mut rows = input
        .iter()
        .map(|e| read_source(e, x, &t))
        .collect::<Option<Vec<_>>>()?;
    let empty = match (&step.obligation, branch.answer.as_ref()) {
        (
            Obligation::NoSolutionProof,
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
        ) => true,
        (Obligation::IntervalSignProof, Answer::IntervalSet { intervals, .. }) => {
            let [iv] = intervals.as_slice() else {
                return None;
            };
            bound(&mut rows, iv.lower(), &t, true)?;
            bound(&mut rows, iv.upper(), &t, false)?;
            false
        }
        _ => return None,
    };
    for p in samples(&rows, &guard)? {
        if !equivalent(&rows, input.len(), empty, &p)? {
            return None;
        }
    }
    Some(StepReport::new(
        0,
        step.rule.clone(),
        Some(Confidence::Proved),
    ))
}

pub(super) fn verify(
    problem: &Expr,
    ctx: &VerificationContext<'_>,
    branch: &ConditionalBranch,
    index: usize,
) -> BranchReport {
    match prove(problem, ctx, branch) {
        Some(report) => BranchReport::new(index, vec![report], vec![]),
        None => BranchReport::new(index, vec![], vec![VerifyFailure::IntervalSignMismatch]),
    }
}
