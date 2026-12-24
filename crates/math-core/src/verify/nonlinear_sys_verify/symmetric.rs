//! For x²+y²=a, xy=p, the independent coordinates x±y have squares a±2p.
use super::{Answer, Expr, MultiPoly, Rat, RelOp, Step, SymbolId, VerificationContext};
use crate::ast::{CalcKind, FuncKind, StepDetail};
use crate::poly::unipoly::UniPoly;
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

/// Independent certificate for cubic-symmetric, biquadratic-diff, and monomial-sum-diff 2x2 systems.
pub(super) struct ExtSymmetric {
    poly: UniPoly,
    expected_count: usize,
}

fn exact_rat_nth_root(r: &Rat, n: u32) -> Option<Rat> {
    if n == 1 {
        return Some(r.clone());
    }
    if r.is_zero() {
        return Some(Rat::zero());
    }
    if r.is_negative() && n.is_multiple_of(2) {
        return None;
    }
    let sign = r.is_negative();
    let abs = if sign { r.neg_val() } else { r.clone() };
    let root_i = |v: &crate::num::Int| -> Option<crate::num::Int> {
        let t = v.to_i64()?;
        if t < 0 {
            return None;
        }
        let a = (t as f64).powf(1.0 / f64::from(n)).round() as i64;
        (a.saturating_sub(2)..=a.saturating_add(2))
            .find(|&c| c >= 0 && c.checked_pow(n) == Some(t))
            .map(crate::num::Int::from_i64)
    };
    let out = Rat::from_int(root_i(&abs.numer())?)
        .checked_div(&Rat::from_int(root_i(&abs.denom())?))
        .ok()?;
    Some(if sign { out.neg_val() } else { out })
}

fn mon(pairs: &[(&SymbolId, u32)]) -> std::collections::BTreeMap<SymbolId, u32> {
    pairs
        .iter()
        .filter(|(_, p)| *p > 0)
        .map(|(v, p)| ((*v).clone(), *p))
        .collect()
}

fn read_cubic(p: &MultiPoly, x: &SymbolId, y: &SymbolId) -> Option<(bool, bool, Rat)> {
    let t = p.terms();
    let c = t.get(&Default::default()).cloned().unwrap_or_default();
    if t.len() - usize::from(!c.is_zero()) != 2 {
        return None;
    }
    if let (Some(cx), Some(cy)) = (t.get(&mon(&[(x, 3)])), t.get(&mon(&[(y, 3)]))) {
        if cx == cy {
            return Some((true, true, c.neg_val().checked_div(cx).ok()?));
        }
        if cx == &cy.neg_val() {
            return Some((true, false, c.neg_val().checked_div(cx).ok()?));
        }
    }
    if let (Some(c1), Some(c2)) = (
        t.get(&mon(&[(x, 2), (y, 1)])),
        t.get(&mon(&[(x, 1), (y, 2)])),
    ) {
        if c1 == c2 {
            return Some((false, true, c.neg_val().checked_div(c1).ok()?));
        }
        if c1 == &c2.neg_val() {
            return Some((false, false, c.neg_val().checked_div(c1).ok()?));
        }
    }
    None
}

fn read_biquad(p: &MultiPoly, x: &SymbolId, y: &SymbolId) -> Option<(bool, Rat)> {
    let t = p.terms();
    let c = t.get(&Default::default()).cloned().unwrap_or_default();
    if t.len() - usize::from(!c.is_zero()) != 2 {
        return None;
    }
    if let (Some(cx), Some(cy)) = (t.get(&mon(&[(x, 4)])), t.get(&mon(&[(y, 4)])))
        && cx == &cy.neg_val()
    {
        return Some((true, c.neg_val().checked_div(cx).ok()?));
    }
    if let (Some(c1), Some(c2)) = (
        t.get(&mon(&[(x, 3), (y, 1)])),
        t.get(&mon(&[(x, 1), (y, 3)])),
    ) && c1 == &c2.neg_val()
    {
        return Some((false, c.neg_val().checked_div(c1).ok()?));
    }
    None
}

impl ExtSymmetric {
    pub(super) fn parse(rows: &[Expr], vars: &[SymbolId]) -> Option<Self> {
        let [x, y] = vars else { return None };
        let [r0, r1] = rows else { return None };
        let p0 = MultiPoly::from_expr(&super::residual(r0)).ok()??;
        let p1 = MultiPoly::from_expr(&super::residual(r1)).ok()??;
        Self::parse_cubic(x, y, &p0, &p1)
            .or_else(|| Self::parse_biquad(x, y, &p0, &p1))
            .or_else(|| Self::parse_monomial_sum_diff(x, y, &p0, &p1))
    }

    fn parse_cubic(x: &SymbolId, y: &SymbolId, p0: &MultiPoly, p1: &MultiPoly) -> Option<Self> {
        let (plus, a, b) = match (read_cubic(p0, x, y)?, read_cubic(p1, x, y)?) {
            ((true, pl1, a), (false, pl2, b)) if pl1 == pl2 => (pl1, a, b),
            ((false, pl1, b), (true, pl2, a)) if pl1 == pl2 => (pl1, a, b),
            _ => return None,
        };
        let tb = b.checked_mul(&Rat::from_i64(3)).ok()?;
        let cube = if plus {
            a.checked_add(&tb).ok()?
        } else {
            a.checked_sub(&tb).ok()?
        };
        let s = exact_rat_nth_root(&cube, 3)?;
        if s.is_zero() {
            return None;
        }
        let p = b.checked_div(&s).ok()?;
        let c0 = if plus { p } else { p.neg_val() };
        let poly = UniPoly::from_coeffs(vec![c0, s.neg_val(), Rat::one()]).ok()?;
        let expected_count = crate::verify::sturm::real_root_count(&poly).ok()?;
        Some(Self {
            poly,
            expected_count,
        })
    }

    fn parse_biquad(x: &SymbolId, y: &SymbolId, p0: &MultiPoly, p1: &MultiPoly) -> Option<Self> {
        let (a, b) = match (read_biquad(p0, x, y)?, read_biquad(p1, x, y)?) {
            ((true, a), (false, b)) | ((false, b), (true, a)) => (a, b),
            _ => return None,
        };
        if b.is_zero() {
            return None;
        }
        let disc = a
            .checked_mul(&a)
            .ok()?
            .checked_sub(
                &b.checked_mul(&b)
                    .ok()?
                    .checked_mul(&Rat::from_i64(4))
                    .ok()?,
            )
            .ok()?;
        let d = disc.checked_exact_sqrt().ok()??;
        let two_b = b.checked_mul(&Rat::from_i64(2)).ok()?;
        let k1 = a.checked_add(&d).ok()?.checked_div(&two_b).ok()?;
        let k2 = a.checked_sub(&d).ok()?.checked_div(&two_b).ok()?;
        let ks = if k1 == k2 { vec![k1] } else { vec![k1, k2] };
        let mut acc = UniPoly::one();
        let mut expected_count = 0usize;
        for k in ks {
            let k4 = k.checked_pow(4).ok()?;
            let den = k4.checked_sub(&Rat::one()).ok()?;
            if den.is_zero() {
                continue;
            }
            let x4 = a.checked_mul(&k4).ok()?.checked_div(&den).ok()?;
            if !x4.is_positive() {
                continue;
            }
            let x2 = x4.checked_exact_sqrt().ok()??;
            let fac = UniPoly::from_coeffs(vec![x2.neg_val(), Rat::zero(), Rat::one()]).ok()?;
            acc = acc.checked_mul(&fac).ok()?;
            expected_count += 2;
        }
        (expected_count > 0).then_some(Self {
            poly: acc,
            expected_count,
        })
    }

    fn parse_monomial_sum_diff(
        x: &SymbolId,
        y: &SymbolId,
        p0: &MultiPoly,
        p1: &MultiPoly,
    ) -> Option<Self> {
        let mut nonconst = Vec::new();
        for m in p0.terms().keys().chain(p1.terms().keys()) {
            if !m.is_empty() && !nonconst.contains(m) {
                nonconst.push(m.clone());
            }
        }
        if nonconst.len() != 2 {
            return None;
        }
        let (m0, m1) = (&nonconst[0], &nonconst[1]);
        let (a0, b0) = (
            m0.get(x).copied().unwrap_or(0),
            m0.get(y).copied().unwrap_or(0),
        );
        let (a1, b1) = (
            m1.get(x).copied().unwrap_or(0),
            m1.get(y).copied().unwrap_or(0),
        );
        if a0 == 0
            || b0 == 0
            || a0 != b1
            || b0 != a1
            || a0.abs_diff(b0) != 1
            || (a0 + b0).is_multiple_of(2)
        {
            return None;
        }
        let (u, v) = solve_2x2_monomials(p0, p1, m0, m1)?;
        if u.is_zero() || v.is_zero() {
            return None;
        }
        let k = if b0 > a0 {
            u.checked_div(&v).ok()?
        } else {
            v.checked_div(&u).ok()?
        };
        let kn = k.checked_pow(i32::try_from(b0).ok()?).ok()?;
        let rx = exact_rat_nth_root(&u.checked_div(&kn).ok()?, a0 + b0)?;
        let poly = UniPoly::from_coeffs(vec![rx.neg_val(), Rat::one()]).ok()?;
        Some(Self {
            poly,
            expected_count: 1,
        })
    }

    pub(super) fn check(&self, ctx: &VerificationContext<'_>, step: &Step) -> Option<()> {
        super::substitution::check_count(ctx, self.expected_count)?;
        if !domain_check::intrinsic_only(ctx.active_domain, ctx.original_problem) {
            return None;
        }
        let [x, _] = ctx.target_vars else {
            return None;
        };
        let Expr::Rel(RelOp::Eq, lhs, zero) = &step.after else {
            return None;
        };
        if **zero != Expr::int(0) || UniPoly::from_expr(lhs, x).ok()?? != self.poly {
            return None;
        }
        match step.rule.as_str() {
            "sys_nonlinear_symmetric" | "sys_nonlinear_no_solution"
                if crate::verify::is_no_op(&step.before, ctx.original_problem)
                    && step.args.is_empty() =>
            {
                Some(())
            }
            "system_nonlinear_solve_reduced" => {
                super::substitution::check_roots(step, x, &self.poly)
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
}

fn solve_2x2_monomials(
    p0: &MultiPoly,
    p1: &MultiPoly,
    m0: &std::collections::BTreeMap<SymbolId, u32>,
    m1: &std::collections::BTreeMap<SymbolId, u32>,
) -> Option<(Rat, Rat)> {
    let get = |p: &MultiPoly, k: &std::collections::BTreeMap<SymbolId, u32>| {
        p.terms().get(k).cloned().unwrap_or_else(Rat::zero)
    };
    let (c00, c01, r0) = (
        get(p0, m0),
        get(p0, m1),
        get(p0, &Default::default()).neg_val(),
    );
    let (c10, c11, r1) = (
        get(p1, m0),
        get(p1, m1),
        get(p1, &Default::default()).neg_val(),
    );
    let det = c00
        .checked_mul(&c11)
        .ok()?
        .checked_sub(&c01.checked_mul(&c10).ok()?)
        .ok()?;
    if det.is_zero() {
        return None;
    }
    let u = r0
        .checked_mul(&c11)
        .ok()?
        .checked_sub(&c01.checked_mul(&r1).ok()?)
        .ok()?
        .checked_div(&det)
        .ok()?;
    let v = c00
        .checked_mul(&r1)
        .ok()?
        .checked_sub(&r0.checked_mul(&c10).ok()?)
        .ok()?
        .checked_div(&det)
        .ok()?;
    Some((u, v))
}
