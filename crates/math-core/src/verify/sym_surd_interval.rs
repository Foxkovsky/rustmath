//! Exact signs of polynomial and radical expressions on parameter cells.
use super::{
    interval_roots, interval_scan,
    sym_surd::{Sign, SymQuadSurd},
};
use crate::ast::{BaseSet, Constraint, Domain, Expr, FuncKind, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::poly::{MultiPoly, UniPoly};
use core::cmp::Ordering;
use std::collections::BTreeSet;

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
        Self::from_value(&super::sym_surd::sym_expr(e)?, param)
    }
    fn from_value(v: &SymQuadSurd, param: &SymbolId) -> Option<Self> {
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

// These are real constraints. An absolute value is the principal square
// root of a square, including on the negative half of the real line.
fn lift_absolute(e: &Expr) -> Expr {
    match e {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => Expr::func(
            FuncKind::Sqrt,
            vec![Expr::pow(args[0].clone(), Expr::int(2))],
        ),
        Expr::Add(xs) => Expr::add(xs.iter().map(lift_absolute).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(lift_absolute).collect()),
        Expr::Pow(base, exp) => Expr::pow(lift_absolute(base), *exp.clone()),
        _ => e.clone(),
    }
}

/// Prove that the original guards leave no real point. Unsupported guards
/// are ignored, so an empty superset still witnesses a contradiction.
pub(super) fn incompatible(problem: &Expr, var: &SymbolId) -> bool {
    let mut intrinsic = Domain::real();
    super::domain_check::collect_required(problem, BaseSet::Real, &mut intrinsic.constraints);
    if intrinsic.constraints.is_empty() {
        return false;
    }
    let whole = Curve {
        a: UniPoly::one(),
        b: UniPoly::zero(),
        r: UniPoly::one(),
        d: UniPoly::one(),
    };
    signs(&intrinsic, var, &whole).is_some_and(|s| s.is_empty())
}

// Ignoring conditions on other symbols only enlarges the set to prove over.
// Test every cut separately, including tangencies and the two different
// real roots of an irreducible quadratic.
fn signs(active: &Domain, param: &SymbolId, target: &Curve) -> Option<BTreeSet<Ordering>> {
    if active.base_set != BaseSet::Real {
        return None;
    }
    let mut seen = BTreeSet::new();
    let mut cuts = target.cuts()?;
    let mut guards = Vec::new();
    for c in &active.constraints {
        let Some(p) = Curve::parse(c.expr(), param).or_else(|| {
            fn has_abs(e: &Expr) -> bool {
                matches!(e, Expr::Func(FuncKind::Abs, ..)) || e.any_child(has_abs)
            }
            has_abs(c.expr()).then(|| Curve::parse(&lift_absolute(c.expr()), param))?
        }) else {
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
        seen.insert(target.sign(w)?);
    }
    Some(seen)
}

pub(super) fn univariate_implication(active: &Domain, needed: &Constraint) -> Option<bool> {
    let names = needed.expr().free_symbols();
    if names.len() != 1 {
        return None;
    }
    let param = names.first()?;
    let target = Curve::parse(needed.expr(), param)?;
    Some(
        signs(active, param, &target)?
            .iter()
            .all(|s| needed.accepts(*s)),
    )
}

pub(super) fn sign_under_domain_ineqs(active: &Domain, poly: &MultiPoly) -> Option<Sign> {
    let names = poly.to_expr().free_symbols();
    if names.len() != 1 {
        return None;
    }
    let param = names.first()?;
    let v = SymQuadSurd::from_poly(poly.clone());
    let target = Curve::from_value(&v, param)?;
    let seen = signs(active, param, &target)?;
    use Ordering::{Equal, Greater, Less};
    match (
        seen.contains(&Less),
        seen.contains(&Equal),
        seen.contains(&Greater),
    ) {
        (true, false, false) => Some(Sign::Negative),
        (false, true, false) => Some(Sign::Zero),
        (false, false, true) => Some(Sign::Positive),
        (true, true, false) => Some(Sign::NonPositive),
        (false, true, true) => Some(Sign::NonNegative),
        (true, false, true) => Some(Sign::NonZero),
        _ => None,
    }
}

/// Compare symbolic endpoints throughout the whole branch. Different
/// expressions for the same value do not describe two distinct roots.
pub(super) fn strictly_before(domain: &Domain, lo: &SymQuadSurd, hi: &SymQuadSurd) -> Option<bool> {
    let diff = hi.checked_sub(lo).ok()?;
    // The squared denominator is positive wherever the claim is defined.
    // These cases also cover independent parameters, e.g. x in (a,b), a<b.
    if diff.b().is_zero() || diff.a().is_zero() {
        let scalar = if diff.b().is_zero() {
            diff.a()
        } else {
            diff.b()
        };
        let product = scalar.checked_mul(diff.den()).ok()?;
        let pos = super::sym_surd::param_sign(domain, &product) == Some(Sign::Positive);
        return Some(
            pos && diff
                .radicand()
                .is_none_or(|r| super::sym_surd::param_sign(domain, r) == Some(Sign::Positive)),
        );
    }
    let names = [diff.a(), diff.b(), diff.den(), diff.radicand()?]
        .into_iter()
        .flat_map(|p| p.to_expr().free_symbols())
        .collect::<BTreeSet<_>>();
    if names.is_empty() {
        let val = |p: &MultiPoly| Some(QuadSurd::from_rat(p.as_constant()?));
        let s = super::radical_sign::sign_one_sqrt(
            &val(diff.a())?,
            &val(diff.b())?,
            &val(diff.radicand()?)?,
        )?;
        return Some(s != Ordering::Equal && val(diff.den())?.sign_real().ok()? == s);
    }
    if names.len() != 1 {
        return None;
    }
    let param = names.first()?;
    let target = Curve::from_value(&diff, param)?;
    Some(signs(domain, param, &target)? == BTreeSet::from([Ordering::Greater]))
}
