//! For √A = B only the roots of A − B² with B ≥ 0 are zeros.
//! The chart also needs the roots of A, even if the two sides differ there.

use super::{Equal, Less, P, Q, check_points, scan};
use crate::ast::{CalcKind, CalcLine, CriticalPoint, Expr, RelOp, SignInterval, SymbolId};
use crate::verify::{domain_check::substitute_expr, eval, ineq_shapes};

pub(super) struct Boundary<'a> {
    var: &'a SymbolId,
    inner: &'a Expr,
    other: &'a Expr,
    a: P,
    b: P,
    squared: P,
}

impl<'a> Boundary<'a> {
    pub(super) fn parse(problem: &'a Expr, var: &'a SymbolId) -> Option<Self> {
        let (op, l, r) = scan::rel_parts(problem)?;
        if op == RelOp::Eq {
            return None;
        }
        let (inner, other) = match (scan::sqrt_argument(l), scan::sqrt_argument(r)) {
            (Some(arg), None) => (arg, r),
            (None, Some(arg)) => (arg, l),
            _ => return None,
        };
        let a = P::from_expr(inner, var).ok()??;
        let b = P::from_expr(other, var).ok()??;
        let squared = a.checked_sub(&b.checked_mul(&b).ok()?).ok()?;
        (!squared.is_zero()).then_some(Self {
            var,
            inner,
            other,
            a,
            b,
            squared,
        })
    }

    pub(super) fn lines(&self, rows: &[CalcLine]) -> Option<()> {
        let [system, candidates @ ..] = rows else {
            return None;
        };
        let [Expr::System(conditions)] = system.chain.as_slice() else {
            return None;
        };
        let [guard, equation, factor @ ..] = conditions.as_slice() else {
            return None;
        };
        if system.lhs.is_some()
            || system.var.as_ref() != Some(self.var)
            || rows
                .iter()
                .any(|r| r.kind != CalcKind::ExprChain || r.formula.is_some())
            || guard != &Expr::rel(RelOp::Ge, self.other.clone(), Expr::int(0))
            || equation
                != &Expr::rel(
                    RelOp::Eq,
                    Expr::pow(self.other.clone(), Expr::int(2)),
                    self.inner.clone(),
                )
        {
            return None;
        }
        if !factor.is_empty() {
            let [Expr::Rel(RelOp::Eq, product, zero)] = factor else {
                return None;
            };
            if **zero != Expr::int(0) || !eval::equivalent(product, &self.squared.to_expr(self.var))
            {
                return None;
            }
        }
        let roots = scan::sorted_critical(scan::roots_of(&self.squared)?)?;
        if candidates.len() != roots.len() {
            return None;
        }
        for (row, x) in candidates.iter().zip(roots) {
            let (lhs, value) = if self.b.eval_surd(&x).ok()?.sign_real().ok()? == Less {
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
        let mut roots = if self.a.is_zero() {
            Vec::new()
        } else {
            scan::roots_of(&self.a)?
        };
        for x in scan::roots_of(&self.squared)? {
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
        let sign = |x: &Q| {
            if self.a.eval_surd(x).ok()?.sign_real().ok()? == Less {
                return Some(None);
            }
            Some(Some(ineq_shapes::transcendental_sign(
                problem, self.var, x,
            )?))
        };
        check_points(self.endpoints(problem)?, sign, op, points, intervals)
    }
}
