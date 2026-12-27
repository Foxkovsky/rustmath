//! Sign charts on the real axis, including pullbacks by a monotone logarithm.
use super::{functions_domain, ineq_extra as cells, ineq_steps, kernels::KernelOutcome};
use crate::ast::{
    CriticalPoint, DomainGuardItem, Endpoint, Expr, RelOp, SignInterval, SignValue, StepDetail,
    SymbolId, Unsupported,
};
use crate::canon::surd::QuadSurd as Q;
use crate::num::Rat;
use crate::poly::unipoly::{
    UniPoly as P,
    sign::{Comparison, Coordinates as C, LogTest, coordinates},
};
use std::cmp::Ordering::{self, Equal, Greater, Less};
use std::collections::BTreeSet;
#[path = "ineq_bases.rs"]
mod bases;
#[path = "ineq_guard_steps.rs"]
mod reductions;

fn boundaries(c: &C) -> Option<(Vec<P>, Option<Rat>)> {
    let sq = |r: &Rat| r.checked_pow(2).ok();
    let (a, b, extra) = match c {
        C::Variable(v) => return Some((bases::boundaries(v)?, None)),
        C::Ratio(a, b) => (a, b, vec![]),
        C::Radical(a, b, r) => (
            a,
            b,
            vec![a.checked_sub(&b.checked_scale(&sq(r)?).ok()?).ok()?],
        ),
        C::Reciprocal(a, b, r) => (
            a,
            b,
            vec![
                a.checked_mul(a)
                    .ok()?
                    .checked_sub(&b.checked_scale(&sq(r)?).ok()?)
                    .ok()?,
            ],
        ),
        C::Sum(a, b, d) => (
            a,
            b,
            vec![d.clone(), a.checked_sub(&b.checked_mul(b).ok()?).ok()?],
        ),
        C::Pair(a, b, u, v, _) => (
            a,
            b,
            vec![
                u.clone(),
                v.clone(),
                a.checked_mul(v)
                    .ok()?
                    .checked_sub(&b.checked_mul(u).ok()?)
                    .ok()?,
            ],
        ),
        C::Log(p, q, b, outer) => {
            let mut list = vec![p.clone(), q.clone()];
            match outer {
                LogTest::Sign => {}
                LogTest::Quotient { threshold, .. } => {
                    list.push(p.checked_sub(&q.checked_scale(threshold).ok()?).ok()?)
                }
                LogTest::Arguments { .. } => list.push(p.checked_sub(q).ok()?),
            }
            return Some((list, Some(b.clone())));
        }
    };
    let mut list = vec![a.clone(), b.clone()];
    list.extend(extra);
    Some((list, None))
}
fn exponential(base: &Rat, x: &Q) -> Option<Q> {
    if !x.b().is_zero() {
        return None;
    }
    let k = i32::try_from(x.a().numer().to_i64()?)
        .ok()
        .filter(|n| (-32..=32).contains(n))?;
    let power = base.checked_pow(k).ok()?;
    match x.a().denom().to_i64()? {
        1 => Some(Q::from_rat(&power)),
        2 => Q::from_sqrt_rat(&power).ok(),
        _ => None,
    }
}
struct Chart {
    polys: Vec<P>,
    base: Option<Rat>,
    roots: Vec<Q>,
    args: Vec<Q>,
}
impl Chart {
    fn new(c: &C) -> Option<Self> {
        let (polys, base) = boundaries(c)?;
        let mut roots = vec![];
        for p in &polys {
            if !p.is_zero() {
                roots.extend(cells::roots_of(p).ok()?)
            }
        }
        let mut args = cells::sorted_roots(roots).ok()?;
        let roots = if let Some(b) = &base {
            if b < &Rat::one() {
                args.reverse()
            }
            let mut points = vec![Q::from_rat(&Rat::zero())];
            for t in &args {
                points.push(exponential(b, t)?);
            }
            points
        } else {
            args.clone()
        };
        Some(Self {
            polys,
            base,
            roots,
            args,
        })
    }

    fn coordinate(&self, x: &Q) -> Option<Q> {
        let Some(b) = &self.base else {
            return Some(x.clone());
        };
        let one = Q::from_rat(&if b < &Rat::one() {
            Rat::from_i64(-1)
        } else {
            Rat::one()
        });
        for (i, u) in self.roots.iter().skip(1).enumerate() {
            match x.cmp_real(u).ok()? {
                Equal => return Some(self.args[i].clone()),
                Less if i == 0 => return self.args[i].checked_sub(&one).ok(),
                Less => {
                    return self.args[i - 1]
                        .checked_add(&self.args[i])
                        .ok()?
                        .checked_div(&Q::from_rat(&Rat::from_i64(2)))
                        .ok();
                }
                Greater => {}
            }
        }
        self.args
            .last()
            .map_or_else(|| Some(one.clone()), |t| t.checked_add(&one).ok())
    }

    fn sign(&self, c: &C, x: &Q) -> Option<Option<Ordering>> {
        if self.base.is_some() && x.sign_real().ok()? != Greater {
            return Some(None);
        }
        let point = self.coordinate(x)?;
        let s = |i: usize| self.polys.get(i)?.eval_surd(&point).ok()?.sign_real().ok();
        let (a, b) = (s(0)?, s(1)?);
        let orient = |v: Ordering, base: &Rat| if base < &Rat::one() { v.reverse() } else { v };
        Some(match c {
            C::Variable(v) => return bases::sign(v, s),
            C::Ratio(..) => (b != Equal).then(|| product(a, b)),
            C::Radical(..) if b == Equal || (a != Equal && a != b) => None,
            C::Radical(..) => Some(product(s(2)?, b)),
            C::Reciprocal(..) if b != Greater => None,
            C::Reciprocal(..) => Some(if a == Greater { s(2)? } else { Less }),
            C::Sum(..) if a == Less || s(2)? == Equal => None,
            C::Sum(..) => Some(product(if b == Greater { Greater } else { s(3)? }, s(2)?)),
            C::Pair(_, _, _, _, base)
                if a == b && b != Equal && s(2)? == s(3)? && s(3)? != Equal =>
            {
                Some(orient(product(s(4)?, product(b, s(3)?)), base))
            }
            C::Pair(..) => None,
            C::Log(_, _, _, _) if b == Equal => None,
            C::Log(_, _, _, LogTest::Quotient { base, .. }) if a == b => {
                Some(orient(product(s(2)?, b), base))
            }
            C::Log(_, _, _, LogTest::Arguments { base }) if a == Greater && b == Greater => {
                Some(orient(s(2)?, base))
            }
            C::Log(_, _, _, LogTest::Sign) => Some(product(a, b)),
            C::Log(..) => None,
        })
    }
}
fn product(a: Ordering, b: Ordering) -> Ordering {
    match b {
        Equal => Equal,
        Less => a.reverse(),
        Greater => a,
    }
}

pub(super) fn display(
    roots: &[Q],
    sign_at: impl Fn(&Q) -> Option<Option<Ordering>>,
    var: &SymbolId,
    op: RelOp,
) -> Option<StepDetail> {
    let mut points = vec![];
    let mut intervals = vec![];
    let one = Q::from_rat(&Rat::one());
    let endpoint = |q: &Q| Endpoint::Finite(q.to_expr());
    for x in roots {
        let value = sign_at(x)?;
        points.push(CriticalPoint {
            value: x.to_expr(),
            is_pole: value.is_none(),
            included: value.is_some_and(|s| cells::holds(op, s)),
            multiplicity: 1,
        });
    }
    for i in 0..=points.len() {
        let l = i.checked_sub(1).and_then(|j| roots.get(j));
        let r = roots.get(i);
        let x = match (l, r) {
            (Some(a), Some(b)) => cells::sample_between(a, b).ok()?,
            (Some(a), None) => a.checked_add(&one).ok()?,
            (None, Some(b)) => b.checked_sub(&one).ok()?,
            (None, None) => Q::from_rat(&Rat::zero()),
        };
        let value = sign_at(&x)?;
        let sign = match value {
            Some(Greater) => SignValue::Pos,
            Some(Less) => SignValue::Neg,
            None => SignValue::Undefined,
            Some(Equal) => SignValue::Zero,
        };
        intervals.push(SignInterval {
            lower: l.map_or(Endpoint::NegInf, endpoint),
            upper: r.map_or(Endpoint::PosInf, endpoint),
            test_point: Some(x.to_expr()),
            test_value: None,
            sign,
            selected: value.is_some_and(|s| cells::holds(op, s)),
        });
    }
    Some(StepDetail::SignChart {
        var: var.clone(),
        points,
        intervals,
    })
}

struct Partition {
    roots: Vec<Q>,
    intervals: Vec<crate::ast::Interval>,
    detail: StepDetail,
}

fn partition(op: RelOp, comparison: &Comparison, var: &SymbolId) -> Option<Partition> {
    let c = &comparison.value;
    let chart = Chart::new(c)?;
    let mut roots = chart.roots.clone();
    let mut required = vec![];
    for f in &comparison.required {
        let condition = Chart::new(f)?;
        roots.extend(condition.roots.iter().cloned());
        required.push((f, condition));
    }
    let roots = cells::sorted_roots(roots).ok()?;
    let at = |x: &Q| {
        for (f, condition) in &required {
            if matches!(condition.sign(f, x)?, None | Some(Equal)) {
                return Some(None);
            }
        }
        chart.sign(c, x)
    };
    let test = |x: &Q| {
        at(x)
            .map(|sign| sign.is_some_and(|v| cells::holds(op, v)))
            .ok_or(Unsupported::OutOfScope("unknown_sign"))
    };
    let intervals = cells::intervals_from_checks(&roots, test, test).ok()?;
    let detail = display(&roots, at, var, op)?;
    Some(Partition {
        roots,
        intervals,
        detail,
    })
}

pub(super) fn solve(current: &Expr, problem: &Expr, var: &SymbolId) -> Option<KernelOutcome> {
    let ordinary = coordinates(problem, var);
    let power_product = ordinary.is_none();
    let (op, comparison) =
        ordinary.or_else(|| super::ineq_poly_log_x::coordinates(problem, var))?;
    let Partition {
        roots,
        intervals,
        detail,
    } = partition(op, &comparison, var)?;
    let c = &comparison.value;
    let mut guards = BTreeSet::new();
    functions_domain::collect_domain(problem, &mut guards);
    if power_product {
        guards.insert(crate::ast::Constraint::positive(Expr::Symbol(var.clone())));
    }
    let mut out =
        cells::finish(current, var, intervals, guards.iter().cloned().collect()).ok()??;
    out.step.detail = Some(detail);
    let rule = if matches!(c, C::Ratio(..) | C::Variable(_)) {
        "kernel_collect_domain"
    } else if matches!(c, C::Log(..) | C::Pair(..)) {
        "ineq_log_domain"
    } else {
        "ineq_radical_domain"
    };
    let mut steps = vec![];
    if let Some(first) = guards.first() {
        let mut guard = ineq_steps::domain_guard(current, rule, first.clone(), vec![]);
        guard.1.detail = Some(StepDetail::DomainGuards(
            guards
                .into_iter()
                .map(|constraint| DomainGuardItem {
                    constraint,
                    simplified: vec![],
                })
                .collect(),
        ));
        steps.push(guard);
    }
    if !comparison.required.is_empty() {
        reductions::append(&mut steps, problem, c, var)?;
    }
    let current = steps.last().map_or(current, |(_, k)| &k.after);
    if let Some(points) = ineq_steps::critical_points(current, var, &roots) {
        steps.push(points)
    }
    if matches!(problem, Expr::Rel(RelOp::Eq, ..)) {
        for (_, step) in &mut steps {
            step.obligation = crate::ast::Obligation::EqAddSub;
        }
    }
    Some(ineq_steps::prepend(out, steps))
}
