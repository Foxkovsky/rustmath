//! Condition feasibility and univariate rational interval bounds for higher-degree
//! parametric branch pruning.
#![forbid(unsafe_code)]

use crate::ast::{Condition, Expr, FuncKind, Guard, RelOp, SymbolId, Unsupported};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

#[derive(Clone)]
pub(super) enum Bound {
    Unbounded,
    Open(Rat),
    Closed(Rat),
}

pub(super) fn extend_cond(cond: &Condition, guard: Guard) -> Condition {
    let mut guards: Vec<Guard> = cond.guards().iter().cloned().collect();
    if !guards.contains(&guard) {
        guards.push(guard);
    }
    Condition::from_guards(guards)
}

pub(super) fn single_param(poly: &MultiPoly) -> Option<SymbolId> {
    let syms = poly.to_expr().free_symbols();
    (syms.len() == 1).then(|| syms.into_iter().next()).flatten()
}

pub(super) fn linear_root_val(poly: &MultiPoly, sym: &SymbolId) -> Option<Rat> {
    let (name, root) = poly.linear_root()?;
    (name == *sym).then_some(root)
}

pub(super) fn param_interval(cond: &Condition, sym: &SymbolId) -> Option<(Bound, Bound)> {
    let (mut lo, mut hi) = (Bound::Unbounded, Bound::Unbounded);
    let mut excluded = Vec::new();
    for g in cond.guards() {
        let Some(p) = MultiPoly::from_expr(g.lhs()).ok().flatten() else {
            continue;
        };
        if single_param(&p).as_ref() != Some(sym) {
            continue;
        }
        let c = p.coeffs_in(sym);
        if c.keys().next_back().copied() != Some(1) {
            continue;
        }
        let Some(a) = c.get(&1).and_then(MultiPoly::as_constant) else {
            continue;
        };
        let Some(root) = linear_root_val(&p, sym) else {
            continue;
        };
        let pos = a.is_positive();
        match (g.op(), pos) {
            (RelOp::Eq, _) => {
                lo = tighten_lo(lo, Bound::Closed(root.clone()));
                hi = tighten_hi(hi, Bound::Closed(root));
            }
            (RelOp::Neq, _) => excluded.push(root),
            (RelOp::Gt, true) | (RelOp::Lt, false) => lo = tighten_lo(lo, Bound::Open(root)),
            (RelOp::Ge, true) | (RelOp::Le, false) => lo = tighten_lo(lo, Bound::Closed(root)),
            (RelOp::Lt, true) | (RelOp::Gt, false) => hi = tighten_hi(hi, Bound::Open(root)),
            (RelOp::Le, true) | (RelOp::Ge, false) => hi = tighten_hi(hi, Bound::Closed(root)),
        }
    }
    if !bounds_nonempty(&lo, &hi, &excluded) {
        return None;
    }
    Some((lo, hi))
}

pub(super) fn condition_feasible(cond: &Condition) -> bool {
    let mut syms = std::collections::BTreeSet::new();
    for g in cond.guards() {
        syms.extend(g.lhs().free_symbols());
    }
    for s in syms {
        let Some((lo, hi)) = param_interval(cond, &s) else {
            return false;
        };
        if let (Bound::Closed(a), Bound::Closed(b)) = (&lo, &hi)
            && a == b
            && !pinned_point_satisfies_guards(cond, &s, a)
        {
            return false;
        }
    }
    if cond.guards().len() < 2 {
        return true;
    }
    let guards: Vec<_> = cond
        .guards()
        .iter()
        .map(|g| (g, MultiPoly::from_expr(g.lhs()).ok().flatten()))
        .collect();
    for (i, (a, p)) in guards.iter().enumerate() {
        for (b, q) in &guards[i + 1..] {
            let reverse = if a.lhs() == b.lhs() {
                false
            } else if let (Some(p), Some(q)) = (p, q) {
                if p == q {
                    false
                } else if p.checked_neg().ok().as_ref() == Some(q) {
                    true
                } else {
                    continue;
                }
            } else {
                continue;
            };
            if ops_contradict(a.op(), b.op().converse_if(reverse)) {
                return false;
            }
        }
    }
    true
}

fn pinned_point_satisfies_guards(cond: &Condition, sym: &SymbolId, pt: &Rat) -> bool {
    let val = MultiPoly::constant(pt.clone());
    for g in cond.guards() {
        let Some(p) = MultiPoly::from_expr(g.lhs()).ok().flatten() else {
            continue;
        };
        if single_param(&p).as_ref() != Some(sym) {
            continue;
        }
        let Some(ev) = p
            .substitute_var(sym, &val)
            .ok()
            .and_then(|res| res.as_constant().cloned())
        else {
            continue;
        };
        if !g.op().accepts(ev.cmp(&Rat::zero())) {
            return false;
        }
    }
    true
}

/// Exact positive rational square root, if `r = s^2` for `s > 0`.
pub(super) fn exact_rat_sqrt(r: &Rat) -> Option<Rat> {
    if !r.is_positive() {
        return None;
    }
    let n = exact_i64_sqrt(r.numer().to_i64()?)?;
    let d = exact_i64_sqrt(r.denom().to_i64()?)?;
    Rat::from_i64(n).checked_div(&Rat::from_i64(d)).ok()
}

fn exact_i64_sqrt(v: i64) -> Option<i64> {
    if v < 0 {
        return None;
    }
    let s = (v as f64).sqrt().round() as i64;
    ((s.saturating_sub(1).max(0))..=(s.saturating_add(1))).find(|&c| c.checked_mul(c) == Some(v))
}

/// Classifies a univariate quadratic `a*v^2 + b*v + c`:
/// - `Some(Vec::new())` when discriminant `< 0` (always nonzero over R),
/// - `Some(vec![lin1, lin2])` when it factors into rational linear factors,
/// - `None` otherwise.
pub(super) fn univar_quad_linear_factors(poly: &MultiPoly) -> Option<Vec<MultiPoly>> {
    let sym = single_param(poly)?;
    let coeffs = poly.coeffs_in(&sym);
    if coeffs.keys().next_back().copied() != Some(2) {
        return None;
    }
    let a = coeffs.get(&2)?.as_constant()?.clone();
    let b = coeffs
        .get(&1)
        .and_then(MultiPoly::as_constant)
        .cloned()
        .unwrap_or_else(Rat::zero);
    let c = coeffs
        .get(&0)
        .and_then(MultiPoly::as_constant)
        .cloned()
        .unwrap_or_else(Rat::zero);
    let disc = b
        .checked_mul(&b)
        .ok()?
        .checked_sub(
            &Rat::from_i64(4)
                .checked_mul(&a)
                .ok()?
                .checked_mul(&c)
                .ok()?,
        )
        .ok()?;
    if disc.is_negative() {
        return Some(Vec::new());
    }
    let s = exact_rat_sqrt(&disc)?;
    let two_a = Rat::from_i64(2).checked_mul(&a).ok()?;
    let r1 = b.neg_val().checked_add(&s).ok()?.checked_div(&two_a).ok()?;
    let r2 = b.neg_val().checked_sub(&s).ok()?.checked_div(&two_a).ok()?;
    let v = MultiPoly::var(sym);
    let f1 = v.checked_sub(&MultiPoly::constant(r1)).ok()?;
    let f2 = v.checked_sub(&MultiPoly::constant(r2)).ok()?;
    Some(vec![f1, f2])
}

/// Parsed symbolic quadratic surd `(a + b * sqrt(d)) / den` with `b != 0`.
#[derive(Clone)]
pub(super) struct QuadSurdParts {
    pub(super) a: MultiPoly,
    pub(super) b: MultiPoly,
    pub(super) den: MultiPoly,
    pub(super) d: MultiPoly,
}

impl QuadSurdParts {
    pub(super) fn parse(expr: &Expr) -> Result<Option<Self>, Unsupported> {
        let (scale, core, den) = split_poly_scale_and_denom(expr)?;
        let Some((a, b, d)) = parse_linear_sqrt(&core)? else {
            return Ok(None);
        };
        let a = a.checked_mul(&scale)?;
        let b = b.checked_mul(&scale)?;
        if b.is_zero() || den.is_zero() {
            return Ok(None);
        }
        Ok(Some(Self { a, b, den, d }))
    }

    pub(super) fn is_conjugate_of(&self, other: &Self) -> Result<bool, Unsupported> {
        if self.d != other.d {
            return Ok(false);
        }
        let a_eq = self.a.checked_mul(&other.den)? == other.a.checked_mul(&self.den)?;
        let b_opp = self
            .b
            .checked_mul(&other.den)?
            .checked_add(&other.b.checked_mul(&self.den)?)?
            .is_zero();
        Ok(a_eq && b_opp)
    }
}

fn split_poly_scale_and_denom(expr: &Expr) -> Result<(MultiPoly, Expr, MultiPoly), Unsupported> {
    if let Expr::Mul(items) = expr {
        let mut rest = Vec::new();
        let mut scale = MultiPoly::one();
        let mut den = MultiPoly::one();
        for item in items {
            if let Expr::Pow(base, exp) = item
                && **exp == Expr::int(-1)
                && let Some(p) = MultiPoly::from_expr(base)?
            {
                den = den.checked_mul(&p)?;
                continue;
            }
            if let Expr::Rat(r) = item {
                scale = scale.checked_mul(&MultiPoly::constant(Rat::from_int(r.numer())))?;
                den = den.checked_mul(&MultiPoly::constant(Rat::from_int(r.denom())))?;
                continue;
            }
            if let Some(p) = MultiPoly::from_expr(item)? {
                scale = scale.checked_mul(&p)?;
                continue;
            }
            rest.push(item.clone());
        }
        let core = match rest.len() {
            0 => Expr::int(1),
            1 => rest.remove(0),
            _ => Expr::mul(rest),
        };
        return Ok((scale, core, den));
    }
    Ok((MultiPoly::one(), expr.clone(), MultiPoly::one()))
}

fn parse_linear_sqrt(
    expr: &Expr,
) -> Result<Option<(MultiPoly, MultiPoly, MultiPoly)>, Unsupported> {
    if let Some((b, d)) = parse_sqrt_term(expr)? {
        return Ok(Some((MultiPoly::zero(), b, d)));
    }
    let Expr::Add(terms) = expr else {
        return Ok(None);
    };
    let mut a = MultiPoly::zero();
    let mut b_acc = MultiPoly::zero();
    let mut rad: Option<MultiPoly> = None;
    for t in terms {
        if let Some(p) = MultiPoly::from_expr(t)? {
            a = a.checked_add(&p)?;
            continue;
        }
        let Some((b, d)) = parse_sqrt_term(t)? else {
            return Ok(None);
        };
        if let Some(prev) = &rad {
            if *prev != d {
                return Ok(None);
            }
        } else {
            rad = Some(d);
        }
        b_acc = b_acc.checked_add(&b)?;
    }
    Ok(rad.filter(|_| !b_acc.is_zero()).map(|d| (a, b_acc, d)))
}

fn parse_sqrt_term(expr: &Expr) -> Result<Option<(MultiPoly, MultiPoly)>, Unsupported> {
    if let Expr::Func(FuncKind::Sqrt, args) = expr
        && args.len() == 1
        && let Some(d) = MultiPoly::from_expr(&args[0])?
    {
        return Ok(Some((MultiPoly::one(), d)));
    }
    let Expr::Mul(items) = expr else {
        return Ok(None);
    };
    let mut coeff = MultiPoly::one();
    let mut rad: Option<MultiPoly> = None;
    for item in items {
        if let Expr::Func(FuncKind::Sqrt, args) = item
            && args.len() == 1
            && rad.is_none()
            && let Some(d) = MultiPoly::from_expr(&args[0])?
        {
            rad = Some(d);
            continue;
        }
        let Some(p) = MultiPoly::from_expr(item)? else {
            return Ok(None);
        };
        coeff = coeff.checked_mul(&p)?;
    }
    Ok(rad.map(|d| (coeff, d)))
}

fn ops_contradict(a: RelOp, b: RelOp) -> bool {
    use core::cmp::Ordering::{Equal, Greater, Less};
    ![Less, Equal, Greater]
        .into_iter()
        .any(|sign| a.accepts(sign) && b.accepts(sign))
}

fn tighten_lo(cur: Bound, next: Bound) -> Bound {
    match (cur, next) {
        (Bound::Unbounded, b) | (b, Bound::Unbounded) => b,
        (Bound::Open(a), Bound::Open(b)) => Bound::Open(a.max(b)),
        (Bound::Closed(a), Bound::Closed(b)) => Bound::Closed(a.max(b)),
        (Bound::Open(a), Bound::Closed(b)) | (Bound::Closed(b), Bound::Open(a)) => {
            if b > a {
                Bound::Closed(b)
            } else {
                Bound::Open(a)
            }
        }
    }
}

fn tighten_hi(cur: Bound, next: Bound) -> Bound {
    match (cur, next) {
        (Bound::Unbounded, b) | (b, Bound::Unbounded) => b,
        (Bound::Open(a), Bound::Open(b)) => Bound::Open(a.min(b)),
        (Bound::Closed(a), Bound::Closed(b)) => Bound::Closed(a.min(b)),
        (Bound::Open(a), Bound::Closed(b)) | (Bound::Closed(b), Bound::Open(a)) => {
            if b < a {
                Bound::Closed(b)
            } else {
                Bound::Open(a)
            }
        }
    }
}

fn bounds_nonempty(lo: &Bound, hi: &Bound, excluded: &[Rat]) -> bool {
    match (lo, hi) {
        (Bound::Closed(a), Bound::Closed(b)) => a < b || (a == b && !excluded.contains(a)),
        (Bound::Open(a), Bound::Closed(b))
        | (Bound::Closed(a), Bound::Open(b))
        | (Bound::Open(a), Bound::Open(b)) => a < b,
        _ => true,
    }
}

pub(super) fn point_in_bounds(pt: &Rat, lo: &Bound, hi: &Bound) -> bool {
    let above = match lo {
        Bound::Unbounded => true,
        Bound::Open(a) => pt > a,
        Bound::Closed(a) => pt >= a,
    };
    let below = match hi {
        Bound::Unbounded => true,
        Bound::Open(b) => pt < b,
        Bound::Closed(b) => pt <= b,
    };
    above && below
}

#[cfg(test)]
mod tests {
    use super::{Condition, Expr, Guard, RelOp, condition_feasible};

    fn variants() -> [Expr; 6] {
        let a = Expr::sym("a");
        let b = Expr::sym("b");
        let a2 = Expr::pow(a.clone(), Expr::int(2));
        let b2 = Expr::pow(b.clone(), Expr::int(2));
        let minus = |x: &Expr, y: &Expr| {
            Expr::add(vec![x.clone(), Expr::mul(vec![Expr::int(-1), y.clone()])])
        };
        let sum = Expr::add(vec![a.clone(), b.clone()]);
        [
            minus(&a2, &b2),
            Expr::mul(vec![minus(&a, &b), sum.clone()]),
            minus(&b2, &a2),
            Expr::mul(vec![minus(&b, &a), sum]),
            Expr::add(vec![a2, b2]),
            minus(&a, &b),
        ]
    }

    fn satisfied(op: RelOp, n: i32) -> bool {
        match op {
            RelOp::Eq => n == 0,
            RelOp::Neq => n != 0,
            RelOp::Lt => n < 0,
            RelOp::Le => n <= 0,
            RelOp::Gt => n > 0,
            RelOp::Ge => n >= 0,
        }
    }

    #[test]
    fn pruning_preserves_witnesses_for_equal_and_negated_polynomials() {
        use RelOp::{Eq, Ge, Gt, Le, Lt, Neq};
        let forms = variants();
        let ops = [Eq, Neq, Lt, Le, Gt, Ge];
        let evaluations: Vec<_> = (-2..=2)
            .flat_map(|a| {
                (-2..=2).map(move |b| {
                    [
                        a * a - b * b,
                        (a - b) * (a + b),
                        b * b - a * a,
                        (b - a) * (a + b),
                        a * a + b * b,
                        a - b,
                    ]
                })
            })
            .collect();
        for (i, p) in forms.iter().enumerate() {
            for (j, q) in forms.iter().enumerate() {
                for op in ops {
                    for other in ops {
                        let found = evaluations
                            .iter()
                            .any(|v| satisfied(op, v[i]) && satisfied(other, v[j]));
                        let condition = Condition::from_guards(vec![
                            Guard::new(op, p.clone()),
                            Guard::new(other, q.clone()),
                        ]);
                        // The first four expressions are +/- one polynomial, which takes all three signs.
                        if found || (i < 4 && j < 4) {
                            assert_eq!(condition_feasible(&condition), found, "{condition:?}");
                        }
                    }
                }
            }
        }
    }
}
