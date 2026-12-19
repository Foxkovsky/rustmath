//! For x²+y²=a, xy=p, the independent coordinates x±y have squares a±2p.
use super::{Answer, Expr, MultiPoly, Rat, RelOp, Step, SymbolId, UniPoly, VerificationContext};
use crate::ast::{CalcKind, FuncKind, StepDetail};
use crate::verify::{domain_check, exact_eval::as_rat};

pub(super) struct Circle {
    a: Rat,
    p: Rat,
}

impl Circle {
    pub(super) fn parse(rows: &[Expr], vars: &[SymbolId]) -> Option<Self> {
        let [x, y] = vars else { return None };
        let mut a = None;
        let mut p = None;
        for row in rows {
            let poly = MultiPoly::from_expr(&super::residual(row)).ok()??;
            let terms = poly.terms();
            let c = terms.get(&Default::default()).cloned().unwrap_or_default();
            let n = terms.len() - usize::from(!c.is_zero());
            if n == 1 {
                let scale = terms.get(&[(x.clone(), 1), (y.clone(), 1)].into())?;
                p = Some(c.neg_val().checked_div(scale).ok()?);
            } else if n == 2 {
                let scale = terms.get(&[(x.clone(), 2)].into())?;
                if terms.get(&[(y.clone(), 2)].into())? != scale {
                    return None;
                }
                a = Some(c.neg_val().checked_div(scale).ok()?);
            }
        }
        Some(Self { a: a?, p: p? })
    }

    pub(super) fn count(&self) -> Option<usize> {
        let signs = |r: Rat| {
            if r.is_negative() {
                0
            } else if r.is_zero() {
                1
            } else {
                2
            }
        };
        let twice = self.p.checked_add(&self.p).ok()?;
        Some(signs(self.a.checked_add(&twice).ok()?) * signs(self.a.checked_sub(&twice).ok()?))
    }

    pub(super) fn check(&self, ctx: &VerificationContext<'_>, step: &Step) -> Option<()> {
        super::substitution::check_count(ctx, self.count()?)?;
        if !domain_check::intrinsic_only(ctx.active_domain, ctx.original_problem) {
            return None;
        }
        let [x, y] = ctx.target_vars else { return None };
        let square = self
            .a
            .checked_add(&self.p.checked_add(&self.p).ok()?)
            .ok()?;
        let Expr::Rel(RelOp::Eq, lhs, zero) = &step.after else {
            return None;
        };
        // Eliminate y directly: x⁴ − ax² + p² = 0. For x+y=0 the factors coincide.
        let coefficients = if square.is_zero() {
            vec![self.p.clone(), Rat::zero(), Rat::one()]
        } else {
            vec![
                self.p.checked_mul(&self.p).ok()?,
                Rat::zero(),
                self.a.neg_val(),
                Rat::zero(),
                Rat::one(),
            ]
        };
        let polynomial = UniPoly::from_coeffs(coefficients).ok()?;
        if **zero != Expr::int(0) || UniPoly::from_expr(lhs, x).ok()?? != polynomial {
            return None;
        }
        match step.rule.as_str() {
            "sys_nonlinear_symmetric"
                if crate::verify::is_no_op(&step.before, ctx.original_problem)
                    && step.args.is_empty() =>
            {
                let sum = Expr::add(vec![Expr::Symbol(x.clone()), Expr::Symbol(y.clone())]);
                self.lines(step, sum, &square)
            }
            "system_nonlinear_solve_reduced" => {
                super::substitution::check_roots(step, x, &polynomial)
            }
            "system_nonlinear_back_sub" if step.before == step.after && step.args.is_empty() => {
                let Some(Answer::SolutionTuples { tuples, .. }) = ctx.answer else {
                    return None;
                };
                super::check_tuple_lines(step, tuples, None)
            }
            _ => None,
        }
    }

    fn lines(&self, step: &Step, pair: Expr, square: &Rat) -> Option<()> {
        let Some(StepDetail::Calculations(lines)) = &step.detail else {
            return None;
        };
        let [calc, bound] = lines.as_slice() else {
            return None;
        };
        let [Expr::Add(terms), result] = calc.chain.as_slice() else {
            return None;
        };
        let [circle, Expr::Mul(factors)] = terms.as_slice() else {
            return None;
        };
        let [two, product] = factors.as_slice() else {
            return None;
        };
        let [Expr::Rel(RelOp::Eq, left, right)] = bound.chain.as_slice() else {
            return None;
        };
        (lines
            .iter()
            .all(|l| l.kind == CalcKind::ExprChain && l.formula.is_none() && l.var.is_none())
            && calc.lhs == Some(Expr::pow(pair.clone(), Expr::int(2)))
            && as_rat(circle)? == self.a
            && *two == Expr::int(2)
            && as_rat(product)? == self.p
            && as_rat(result)? == *square
            && bound.lhs.is_none()
            && **left == Expr::func(FuncKind::Abs, vec![pair])
            && as_rat(right)? == square.checked_exact_sqrt().ok()??)
        .then_some(())
    }
}
