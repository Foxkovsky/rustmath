//! For √A = B only the roots of A − B² with B ≥ 0 are zeros.
//! The chart also needs the roots of A, even if the two sides differ there.

use super::{Equal, Less, P, Q, check_points, scan};
use crate::ast::{
    CalcKind, CalcLine, CriticalPoint, Expr, FuncKind, RelOp, SignInterval, SymbolId,
};
use crate::verify::{domain_check::substitute_expr, eval, exact_eval, ineq_shapes};

pub(crate) fn nth_root_argument(expr: &Expr) -> Option<(u32, &Expr)> {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => Some((2, &args[0])),
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let n = exact_eval::as_int(&args[0])?
                .to_i64()
                .filter(|n| (2..=8).contains(n))?;
            Some((n as u32, &args[1]))
        }
        Expr::Pow(base, exp) => {
            let Expr::Rat(q) = exp.as_ref() else {
                return None;
            };
            let n = q.denom().to_i64().filter(|n| (2..=8).contains(n))?;
            q.numer().is_one().then_some((n as u32, base.as_ref()))
        }
        _ => None,
    }
}

pub(crate) fn nth_root_vs_expr_sign(
    deg: u32,
    radicand: &Expr,
    right: &Expr,
    var: &SymbolId,
    point: &Q,
) -> Option<core::cmp::Ordering> {
    let val = exact_eval::eval_at_point(radicand, var, point)?;
    let rhs = exact_eval::eval_at_point(right, var, point)?;
    if deg.is_multiple_of(2) {
        if val.sign_real().ok()? == Less {
            return None;
        }
        if rhs.sign_real().ok()? == Less {
            return Some(core::cmp::Ordering::Greater);
        }
    }
    val.checked_sub(&rhs.checked_pow(deg).ok()?)
        .ok()?
        .sign_real()
        .ok()
}

pub(super) struct Boundary<'a> {
    var: &'a SymbolId,
    degree: u32,
    inner: &'a Expr,
    other: &'a Expr,
    a: P,
    b: P,
    raised: P,
}

fn poly_pow(base: &P, exp: u32) -> Option<P> {
    let mut acc = P::one();
    for _ in 0..exp {
        acc = acc.checked_mul(base).ok()?;
    }
    Some(acc)
}

impl<'a> Boundary<'a> {
    pub(super) fn parse(problem: &'a Expr, var: &'a SymbolId) -> Option<Self> {
        let (op, l, r) = scan::rel_parts(problem)?;
        if op == RelOp::Eq {
            return None;
        }
        let (degree, inner, other) = match (nth_root_argument(l), nth_root_argument(r)) {
            (Some((d, arg)), None) => (d, arg, r),
            (None, Some((d, arg))) => (d, arg, l),
            _ => return None,
        };
        let a = P::from_expr(inner, var).ok()??;
        let b = P::from_expr(other, var).ok()??;
        let raised = a.checked_sub(&poly_pow(&b, degree)?).ok()?;
        (!raised.is_zero()).then_some(Self {
            var,
            degree,
            inner,
            other,
            a,
            b,
            raised,
        })
    }

    pub(super) fn lines(&self, rows: &[CalcLine]) -> Option<()> {
        let [system, candidates @ ..] = rows else {
            return None;
        };
        let [Expr::System(conditions)] = system.chain.as_slice() else {
            return None;
        };
        let even = self.degree.is_multiple_of(2);
        let (equation, factor) = if even {
            let [guard, eq, rest @ ..] = conditions.as_slice() else {
                return None;
            };
            if guard != &Expr::rel(RelOp::Ge, self.other.clone(), Expr::int(0)) {
                return None;
            }
            (eq, rest)
        } else {
            let [eq, rest @ ..] = conditions.as_slice() else {
                return None;
            };
            (eq, rest)
        };
        if system.lhs.is_some()
            || system.var.as_ref() != Some(self.var)
            || rows
                .iter()
                .any(|r| r.kind != CalcKind::ExprChain || r.formula.is_some())
            || equation
                != &Expr::rel(
                    RelOp::Eq,
                    Expr::pow(self.other.clone(), Expr::int(i64::from(self.degree))),
                    self.inner.clone(),
                )
        {
            return None;
        }
        if !factor.is_empty() {
            let [Expr::Rel(RelOp::Eq, product, zero)] = factor else {
                return None;
            };
            if **zero != Expr::int(0) || !eval::equivalent(product, &self.raised.to_expr(self.var))
            {
                return None;
            }
        }
        let roots = scan::sorted_critical(scan::roots_of(&self.raised)?)?;
        if candidates.len() != roots.len() {
            return None;
        }
        for (row, x) in candidates.iter().zip(roots) {
            let (lhs, value) = if even && self.b.eval_surd(&x).ok()?.sign_real().ok()? == Less {
                let at = substitute_expr(self.other, self.var, &x.to_expr());
                (None, Expr::rel(RelOp::Lt, at, Expr::int(0)))
            } else {
                (Some(Expr::Symbol(self.var.clone())), x.to_expr())
            };
            if row.lhs != lhs || row.chain != [value] || row.var.is_some() {
                return None;
            }
        }
        Some(())
    }

    pub(super) fn endpoints(&self, problem: &Expr) -> Option<Vec<Q>> {
        let mut roots = if !self.degree.is_multiple_of(2) || self.a.is_zero() {
            Vec::new()
        } else {
            scan::roots_of(&self.a)?
        };
        for x in scan::roots_of(&self.raised)? {
            if ineq_shapes::transcendental_sign(problem, self.var, &x)? == Equal {
                roots.push(x);
            }
        }
        scan::sorted_critical(roots)
    }

    pub(super) fn chart(
        &self,
        problem: &Expr,
        points: &[CriticalPoint],
        intervals: &[SignInterval],
    ) -> Option<()> {
        let (op, _, _) = scan::rel_parts(problem)?;
        let even = self.degree.is_multiple_of(2);
        let sign = |x: &Q| {
            if even && self.a.eval_surd(x).ok()?.sign_real().ok()? == Less {
                return Some(None);
            }
            Some(Some(ineq_shapes::transcendental_sign(
                problem, self.var, x,
            )?))
        };
        check_points(self.endpoints(problem)?, sign, op, points, intervals)
    }
}
