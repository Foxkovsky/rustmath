//! Verify a power reduction against its proposed constant. Reconstruct the
//! original base at every real root of the reduced equation.
use super::super::{exact_eval, exact_nth_root_rat, interval_roots};
use super::{Expr, P, Q, Rat, SymbolId, domain_check};
use crate::ast::{FuncKind, RelOp};

pub(super) fn outside_range(m: i64, n: i32, rhs: &Rat) -> bool {
    match rhs.cmp(&Rat::zero()) {
        core::cmp::Ordering::Less => m % 2 == 0 || n % 2 == 0,
        core::cmp::Ordering::Equal => m < 0,
        core::cmp::Ordering::Greater => false,
    }
}

/// At x=0, read the claimed offset K in P^k - K. For a reduced
/// exponent and rational K, the relation K^(|m|/k)=R^n is equivalent
/// to the two exact rational roots agreeing with the allowed signs.
/// The caller matches the whole reconstructed expression to the step.
pub(super) fn reduction(
    p: &P,
    m: i64,
    n: i32,
    rhs: &Rat,
    x: &SymbolId,
    e: &Expr,
) -> Option<(P, Expr)> {
    let Expr::Rel(RelOp::Eq, lhs, _) = e else {
        return None;
    };
    if outside_range(m, n, rhs) {
        return None;
    }
    let at_zero = domain_check::substitute_expr(lhs, x, &Expr::int(0));
    let square = m % 2 == 0;
    let k = if square { 2 } else { 1 };
    let zero = p.coeff(0).checked_pow(k).ok()?;
    let value = zero
        .checked_sub(&exact_eval::constant_rational(&at_zero)?)
        .ok()?;
    if square && value.is_negative() {
        return None;
    }
    let d = u32::try_from(m.unsigned_abs()).ok()? / k as u32;
    let r = if m > 0 {
        rhs.clone()
    } else {
        Rat::one().checked_div(rhs).ok()?
    };
    if exact_nth_root_rat(&value, n as u32)? != exact_nth_root_rat(&r, d)? {
        return None;
    }
    let (u, atom) = match (p.degree()?, square) {
        (1, _) | (2, false) => (p.clone(), Expr::Symbol(x.clone())),
        _ => (
            P::from_coeffs(vec![Rat::zero(), Rat::one()]).ok()?,
            p.to_expr(x),
        ),
    };
    let poly = if square { u.checked_mul(&u).ok()? } else { u };
    Some((poly.checked_sub(&P::constant(value)).ok()?, atom))
}

pub(super) fn back(p: &P, atom: &Expr, t: &Q) -> Option<Vec<(Expr, bool)>> {
    if matches!(atom, Expr::Symbol(_)) {
        return Some(vec![(t.to_expr(), true)]);
    }
    let d = p.degree()?;
    if d > 2 && p.coeffs()[1..d].iter().any(|a| !a.is_zero()) {
        if !t.b().is_zero() {
            return None;
        }
        let eq = p.checked_sub(&P::constant(t.a().clone())).ok()?;
        let roots = interval_roots::certified_cuts(&eq)?;
        return Some(roots.into_iter().map(|q| (q.to_expr(), true)).collect());
    }
    let a = Q::from_rat(p.leading_coeff()?);
    let r = t
        .checked_sub(&Q::from_rat(&p.coeff(0)))
        .ok()?
        .checked_div(&a)
        .ok()?;
    if d != 2 {
        return power_preimage(i64::try_from(d).ok()?, &r, &Rat::zero());
    }
    // Normalize to x² - 2hx - r. Then (x-h)² = r+h².
    let h = p
        .coeff(1)
        .checked_div(p.leading_coeff()?)
        .ok()?
        .checked_div(&Rat::from_i64(-2))
        .ok()?;
    let s = r.checked_add(&Q::from_rat(&h.checked_pow(2).ok()?)).ok()?;
    power_preimage(2, &s, &h)
}

pub(super) fn power_preimage(n: i64, t: &Q, h: &Rat) -> Option<Vec<(Expr, bool)>> {
    let center = Q::from_rat(h);
    if t.is_zero() {
        return Some(vec![(center.to_expr(), true)]);
    }
    let negative = t.sign_real().ok()?.is_lt();
    let even = n % 2 == 0;
    if negative && even {
        return Some(vec![]);
    }
    let exact = if n == 2 {
        t.principal_sqrt()
    } else if t.b().is_zero() {
        exact_nth_root_rat(t.a(), u32::try_from(n).ok()?).map(|q| Q::from_rat(&q))
    } else {
        None
    };
    if let Some(q) = exact {
        if q.checked_pow(u32::try_from(n).ok()?).ok()? != *t {
            return None;
        }
        let mut out = vec![(center.checked_add(&q).ok()?.to_expr(), true)];
        if even {
            out.push((center.checked_sub(&q).ok()?.to_expr(), true));
        }
        return Some(out);
    }
    let radicand = if negative {
        Q::from_rat(&Rat::zero()).checked_sub(t).ok()?
    } else {
        t.clone()
    };
    let root = if n == 2 {
        Expr::func(FuncKind::Sqrt, vec![radicand.to_expr()])
    } else {
        Expr::root(Expr::int(n), radicand.to_expr())
    };
    let mut out = Vec::new();
    for minus in [true, false] {
        if !even && minus != negative {
            continue;
        }
        let term = if minus {
            Expr::mul(vec![Expr::int(-1), root.clone()])
        } else {
            root.clone()
        };
        let value = if h.is_zero() {
            term
        } else {
            Expr::add(vec![center.to_expr(), term])
        };
        out.push((value, true));
    }
    Some(out)
}
