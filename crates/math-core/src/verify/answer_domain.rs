//! Definedness of claimed values before any algebraic cancellations.
//!
//! A residual identity alone does not certify e.g. a*(a-2)/(a-2) as a
//! solution of x=a. Every emitted value must exist throughout its branch.
//! Only the problem and branch guards supply hypotheses. A claimed domain
//! cannot be used to justify itself.

use super::obligations::VerificationContext;
use super::{domain_check, domain_check_imply, interval_roots, interval_scan, param_partition};
use crate::ast::{Answer, BaseSet, Constraint, Domain, Endpoint, Expr, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::poly::unipoly::UniPoly;
use std::collections::BTreeSet;

pub(super) fn check(ctx: &VerificationContext<'_>) -> Result<(), VerifyFailure> {
    let Some(answer) = ctx.answer else {
        return Ok(());
    };
    if ctx.active_domain.base_set == BaseSet::Complex {
        return Ok(());
    }
    if !matches!(
        answer,
        Answer::Conditional { .. }
            | Answer::IntervalSet { .. }
            | Answer::RootSet { .. }
            | Answer::SolutionTuples { .. }
            | Answer::SystemSolution { .. }
    ) {
        return Ok(());
    }
    // Integer answers cannot be certified by treating a real interval or
    // a symbolic real root as a solution over the integers.
    if ctx.active_domain.base_set == BaseSet::Integer {
        match answer {
            Answer::SolutionTuples { .. } => {}
            Answer::RootSet { roots, .. }
                if roots.iter().all(|r| {
                    super::exact_eval::constant_rational(&r.expr).is_some_and(|v| v.is_integer())
                }) => {}
            _ => return Err(VerifyFailure::InvalidConclusion),
        }
    }
    let mut source = ctx.original_problem.free_symbols();
    // Periodic tuples declare integer indices implicitly. The trigonometric
    // checker independently verifies that each tuple is affine in them.
    if let Answer::SolutionTuples { tuples, .. } = answer
        && super::trig_v43_systems_verify::periodic_system(ctx).is_some()
    {
        for value in tuples.iter().flat_map(|t| t.values()) {
            source.extend(value.free_symbols());
        }
    }
    let mut params = source.clone();
    for target in ctx.target_vars.iter().chain(ctx.target_var) {
        params.remove(target);
    }
    let mut intrinsic =
        param_partition::problem_intrinsic_domain(ctx.original_problem, BaseSet::Real);
    // An endpoint may itself violate a restriction on x (an open end at
    // a pole), but it still has to be a well-defined function of parameters.
    intrinsic
        .constraints
        .retain(|c| c.expr().free_symbols().is_subset(&params));
    if let Answer::Conditional { branches } = answer {
        for branch in branches {
            let mut active = intrinsic.clone();
            for guard in branch.condition.guards() {
                active.insert(guard.constraint());
            }
            leaf(&branch.answer, &source, &params, &active)?;
        }
        Ok(())
    } else {
        regular_locus(ctx, answer, &mut intrinsic);
        leaf(answer, &source, &params, &intrinsic)
    }
}

// Some system methods explicitly state a result only where their matrix
// is invertible. Derive the relevant determinants again from the problem.
// Arbitrary additional restrictions in the report confer no proof.
fn regular_locus(ctx: &VerificationContext<'_>, answer: &Answer, active: &mut Domain) {
    let Expr::System(eqs) = ctx.original_problem else {
        return;
    };
    let mut include = |p: crate::poly::MultiPoly| {
        if p.as_constant().is_none() && super::sym_surd::nonzero(ctx.active_domain, &p) {
            active.insert(Constraint::NonZero(p.to_expr()));
        }
    };
    match answer {
        Answer::SystemSolution { free_vars, .. } if free_vars.is_empty() => {
            if let Some(det) =
                super::system_verify::linear_determinant(ctx.original_problem, ctx.target_vars)
            {
                include(det);
            }
        }
        Answer::SolutionTuples { .. } => {
            if let Some((det, nums)) =
                super::alg_systems_v43_verify::reciprocal_minors(eqs, ctx.target_vars)
            {
                include(det);
                for n in nums {
                    include(n);
                }
            }
        }
        _ => {}
    }
}

fn leaf(
    answer: &Answer,
    source: &BTreeSet<SymbolId>,
    params: &BTreeSet<SymbolId>,
    active: &Domain,
) -> Result<(), VerifyFailure> {
    let mut required = BTreeSet::new();
    let mut include = |expr: &Expr, free: &[SymbolId]| -> Result<(), VerifyFailure> {
        if expr
            .free_symbols()
            .iter()
            .any(|id| !source.contains(id) || (!params.contains(id) && !free.contains(id)))
        {
            return Err(VerifyFailure::InvalidConclusion);
        }
        domain_check::collect_required(expr, BaseSet::Real, &mut required);
        Ok(())
    };
    match answer {
        Answer::RootSet { roots, .. } => {
            for r in roots {
                include(&r.expr, &[])?;
            }
        }
        Answer::IntervalSet { intervals, .. } => {
            for iv in intervals {
                for b in [iv.lower(), iv.upper()] {
                    if let Endpoint::Finite(e) = b.endpoint() {
                        include(e, &[])?;
                    }
                }
            }
        }
        Answer::SystemSolution {
            assignments,
            free_vars,
            ..
        } => {
            for e in assignments.values() {
                include(e, free_vars)?;
            }
        }
        Answer::SolutionTuples { tuples, .. } => {
            for e in tuples.iter().flat_map(|t| t.values()) {
                include(e, &[])?;
            }
        }
        _ => return Ok(()),
    }
    for c in required {
        if !domain_check_imply::proves(active, &c)
            && !closed_proof(&c)
            && !log_nonzero(active, &c).unwrap_or(false)
            && univariate_implication(active, &c) != Some(true)
        {
            return Err(VerifyFailure::MissingDomainGuard(c));
        }
    }
    Ok(())
}

// An algebraic guard with one radical. On each cell all four signs
// below and the comparison of the two squared summands are invariant.
// The original expression, not this field representation, supplies
// exclusions for removable singularities.
struct Curve {
    a: UniPoly,
    b: UniPoly,
    r: UniPoly,
    d: UniPoly,
}

impl Curve {
    fn parse(e: &Expr, param: &SymbolId) -> Option<Self> {
        let v = super::sym_surd::sym_expr(e)?;
        let univariate =
            |p: &crate::poly::MultiPoly| UniPoly::from_expr(&p.to_expr(), param).ok().flatten();
        Some(Self {
            a: univariate(v.a())?,
            b: univariate(v.b())?,
            r: match v.radicand() {
                Some(r) => univariate(r)?,
                None => UniPoly::zero(),
            },
            d: univariate(v.den())?,
        })
    }

    fn cuts(&self) -> Option<Vec<QuadSurd>> {
        let mut cuts = Vec::new();
        for p in [&self.a, &self.b, &self.r, &self.d] {
            cuts.extend(interval_roots::certified_cuts(p)?);
        }
        if !self.b.is_zero() {
            let aa = self.a.checked_mul(&self.a).ok()?;
            let bbr = self
                .b
                .checked_mul(&self.b)
                .ok()?
                .checked_mul(&self.r)
                .ok()?;
            cuts.extend(interval_roots::certified_cuts(&aa.checked_sub(&bbr).ok()?)?);
        }
        Some(cuts)
    }

    fn sign(&self, w: &QuadSurd) -> Option<core::cmp::Ordering> {
        use core::cmp::Ordering;
        let n = super::radical_sign::sign_one_sqrt(
            &self.a.eval_surd(w).ok()?,
            &self.b.eval_surd(w).ok()?,
            &self.r.eval_surd(w).ok()?,
        )?;
        match self.d.eval_surd(w).ok()?.sign_real().ok()? {
            Ordering::Equal => None,
            Ordering::Less => Some(n.reverse()),
            Ordering::Greater => Some(n),
        }
    }
}

// Ignoring conditions on other symbols only enlarges the set to prove over.
// Test every cut separately, including tangencies and the two different
// real roots of an irreducible quadratic.
fn univariate_implication(active: &Domain, needed: &Constraint) -> Option<bool> {
    let names = needed.expr().free_symbols();
    if names.len() != 1 {
        return None;
    }
    let param = names.first()?;
    let target = Curve::parse(needed.expr(), param)?;
    let mut cuts = target.cuts()?;
    let mut guards = Vec::new();
    for c in &active.constraints {
        let Some(p) = Curve::parse(c.expr(), param) else {
            continue;
        };
        let Some(zeros) = p.cuts() else { continue };
        cuts.extend(zeros);
        guards.push((c, p));
    }
    let cuts = interval_roots::sorted_critical(cuts)?;
    let samples = interval_scan::cell_samples(&cuts)?;
    'points: for w in cuts.iter().chain(&samples) {
        for (c, p) in &guards {
            if p.sign(w).is_some_and(|s| !c.accepts(s)) {
                continue 'points;
            }
        }
        if !needed.accepts(target.sign(w)?) {
            return Some(false);
        }
    }
    Some(true)
}

fn closed_proof(c: &Constraint) -> bool {
    use core::cmp::Ordering;
    let e = c.expr();
    if !e.free_symbols().is_empty() {
        return false;
    }
    if let Some(sign) = super::exact_log_sum_sign(e) {
        return c.accepts(sign);
    }
    if super::rat_interval::is_interval_positive(e) {
        return c.accepts(Ordering::Greater);
    }
    if super::rat_interval::is_interval_negative(e) {
        return c.accepts(Ordering::Less);
    }
    // The exponent's own prerequisites are collected independently.
    matches!(e,Expr::Pow(base,_) if super::domain_check_const::constant_positive(base))
        && c.accepts(Ordering::Greater)
}

// On its intrinsic domain, c + m log_b(u) can vanish only at u=b^(-c/m).
// The argument and base guards are checked independently by the AST walk.
fn log_nonzero(active: &Domain, c: &Constraint) -> Option<bool> {
    use super::exact_eval::constant_rational;
    use super::exact_eval_power::{coefficient_and_log, rational_power};
    let Constraint::NonZero(Expr::Add(terms)) = c else {
        return None;
    };
    let [l, r] = terms.as_slice() else {
        return None;
    };
    let (offset, term) = if let Some(v) = constant_rational(l) {
        (v, r)
    } else {
        (constant_rational(r)?, l)
    };
    let (m, Expr::Func(crate::ast::FuncKind::Log, args)) = coefficient_and_log(term)? else {
        return None;
    };
    let [u, b] = args.as_slice() else {
        return None;
    };
    let base = constant_rational(b)?;
    if !base.is_positive() || base.is_one() {
        return None;
    }
    let power = offset.neg_val().checked_div(&m).ok()?;
    let value = rational_power(&base, &power)?;
    let guard = Constraint::NonZero(Expr::add(vec![u.clone(), Expr::Rat(value.neg_val())]));
    Some(
        domain_check_imply::proves(active, &guard)
            || univariate_implication(active, &guard) == Some(true),
    )
}
