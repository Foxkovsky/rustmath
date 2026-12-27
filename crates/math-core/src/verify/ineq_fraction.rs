//! Exact sign cells for rational comparisons with an original denominator
//! or a guarded zeroth power. Neither the claimed domain nor the displayed
//! critical points may supply missing roots of the input.
use super::{P, Q, check_evidence, scan};
use crate::ast::{BaseSet, CriticalPoint, Expr, RelOp, SignInterval, SymbolId};
use crate::poly::rational::is_pure_algebraic_expr;
use crate::verify::{
    interval_roots::certified_cuts, rational_eval::univariate_fraction, root_poles,
};
use std::cmp::Ordering;

pub(super) struct Fraction {
    pub op: RelOp,
    pub scaled: bool,
    numer: P,
    denom: P,
    holes: Vec<P>,
}

impl Fraction {
    pub fn parse(problem: &Expr, var: &SymbolId) -> Option<Self> {
        let (op, left, right) = scan::rel_parts(problem)?;
        if let Some((coefficient, part)) = crate::poly::sign_product::scaled_rational(problem, var)
        {
            let sign = crate::verify::domain_check_const::certified_sign(&coefficient)?;
            let holes = root_poles::poles(&root_poles::required(&part, BaseSet::Real), var)?;
            let (n, d) = univariate_fraction(&part, &Expr::int(0), var)?;
            let n = match sign {
                Ordering::Less => n.checked_scale(&crate::num::Rat::from_i64(-1)).ok()?,
                Ordering::Equal => P::zero(),
                Ordering::Greater => n,
            };
            let (numer, denom) = crate::verify::rational_eval::coprime(&n, &d)?;
            return Some(Self {
                op,
                scaled: true,
                numer,
                denom,
                holes,
            });
        }
        if op == RelOp::Eq
            || !is_pure_algebraic_expr(left)
            || !is_pure_algebraic_expr(right)
            || problem.free_symbols().len() != 1
        {
            return None;
        }
        let guards = root_poles::required(problem, BaseSet::Real);
        if guards.is_empty() {
            return None;
        }
        let (n, d) = univariate_fraction(left, right, var)?;
        let holes = root_poles::poles(&guards, var)?;
        let (numer, denom) = crate::verify::rational_eval::coprime(&n, &d)?;
        Some(Self {
            op,
            scaled: false,
            numer,
            denom,
            holes,
        })
    }

    fn factors(&self) -> impl Iterator<Item = &P> {
        [&self.numer, &self.denom].into_iter().chain(&self.holes)
    }

    pub fn cuts(&self) -> Option<Vec<Q>> {
        let mut cuts = Vec::new();
        for p in self.factors() {
            cuts.extend(certified_cuts(p)?);
        }
        scan::sorted_critical(cuts)
    }

    fn evaluate(&self, x: &Q) -> Option<Option<Q>> {
        for p in &self.holes {
            if p.eval_surd(x).ok()?.is_zero() {
                return Some(None);
            }
        }
        let d = self.denom.eval_surd(x).ok()?;
        if d.is_zero() {
            return Some(None);
        }
        Some(Some(self.numer.eval_surd(x).ok()?.checked_div(&d).ok()?))
    }

    pub fn sign(&self, x: &Q) -> Option<Option<Ordering>> {
        self.evaluate(x)?.map(|v| v.sign_real()).transpose().ok()
    }

    pub fn multiplicity(&self, x: &Q) -> Option<u8> {
        let mut max = 0;
        for factor in self.factors() {
            let mut p = factor.clone();
            let mut m = 0;
            while !p.is_zero() && p.eval_surd(x).ok()?.is_zero() {
                p = p.derivative().ok()?;
                m += 1;
            }
            max = max.max(m);
        }
        Some(max)
    }

    pub fn verifies_value(&self, x: &Q, expr: &Expr) -> bool {
        !self.scaled
            && self
                .evaluate(x)
                .flatten()
                .is_some_and(|expected| crate::verify::eval::constant_value(expr) == Some(expected))
    }

    pub fn detail(&self, points: &[CriticalPoint], intervals: &[SignInterval]) -> Option<()> {
        check_evidence(
            self.cuts()?,
            |x| self.sign(x),
            self.op,
            points,
            intervals,
            Some(self),
        )
    }
}
