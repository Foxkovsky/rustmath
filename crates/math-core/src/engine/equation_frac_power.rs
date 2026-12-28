//! Compress a signed rational power before solving a polynomial equation.
use super::{Expr, P, Q, Rat, SymbolId, ineq_roots, rat_expr};
use crate::ast::FuncKind;

/// For reduced m/n put k = gcd(m,2). A rational value of P^k
/// requires a rational (|m|/k)-th root of the normalized right side,
/// since |m|/k and n are coprime. Extract it before raising to n.
pub(in crate::engine) fn target(rhs: &Rat, m: i64, n: i32) -> Option<(u32, Rat)> {
    if impossible(rhs, m, n) {
        return None;
    }
    let value = if m < 0 {
        rhs.checked_recip().ok()?
    } else {
        rhs.clone()
    };
    let k = if m % 2 == 0 { 2 } else { 1 };
    let d = u32::try_from(m.unsigned_abs()).ok()? / k;
    Some((k, value.exact_nth_root(d)?.checked_pow(n).ok()?))
}

pub(super) fn impossible(rhs: &Rat, m: i64, n: i32) -> bool {
    (rhs.is_zero() && m < 0) || (rhs.is_negative() && (m % 2 == 0 || n % 2 == 0))
}

pub(super) fn reduction(p: &P, m: i64, n: i32, rhs: &Rat, x: &SymbolId) -> Option<(P, Expr)> {
    let (k, value) = target(rhs, m, n)?;
    let (base, atom) = if p.degree()? * k as usize <= 2 {
        (p.clone(), Expr::Symbol(x.clone()))
    } else {
        (
            P::from_coeffs(vec![Rat::zero(), Rat::one()]).ok()?,
            p.to_expr(x),
        )
    };
    let lhs = if k == 1 {
        base
    } else {
        base.checked_mul(&base).ok()?
    };
    Some((lhs.checked_sub(&P::constant(value)).ok()?, atom))
}

/// Invert P(x)=t. Complete the square in the quadratic case. Sparse
/// powers have exact symbolic preimages even outside quadratic fields.
pub(super) fn back(p: &P, m: i64, t: &Q) -> Option<Vec<(Expr, bool)>> {
    let d = p.degree()?;
    if d == 1 || (d == 2 && m % 2 != 0) {
        return Some(vec![(t.to_expr(), true)]);
    }
    if d > 2 && (1..d).any(|j| !p.coeff(j).is_zero()) {
        if !t.b().is_zero() {
            return None;
        }
        let equation = p.checked_sub(&P::constant(t.a().clone())).ok()?;
        return Some(
            ineq_roots::roots_of(&equation)
                .ok()?
                .into_iter()
                .map(|x| (x.to_expr(), true))
                .collect(),
        );
    }
    let a = p.coeff(d);
    let center = if d == 2 {
        p.coeff(1)
            .neg_val()
            .checked_div(&a.checked_mul(&Rat::from_i64(2)).ok()?)
            .ok()?
    } else {
        Rat::zero()
    };
    let level = t
        .checked_sub(&Q::from_rat(&p.eval_rat(&center).ok()?))
        .ok()?
        .checked_div(&Q::from_rat(&a))
        .ok()?;
    preimage(i64::try_from(d).ok()?, &level, &center)
}

pub(super) fn preimage(n: i64, t: &Q, h: &Rat) -> Option<Vec<(Expr, bool)>> {
    if t.is_zero() {
        return Some(vec![(rat_expr(h), true)]);
    }
    let negative = t.sign_real().ok()?.is_lt();
    if negative && n % 2 == 0 {
        return Some(vec![]);
    }
    if n == 2
        && let Some(s) = t.principal_sqrt()
    {
        let c = Q::from_rat(h);
        return Some(vec![
            (c.checked_sub(&s).ok()?.to_expr(), true),
            (c.checked_add(&s).ok()?.to_expr(), true),
        ]);
    }
    if t.b().is_zero()
        && let Some(z) = t.a().exact_nth_root(u32::try_from(n).ok()?)
    {
        let mut roots = vec![(rat_expr(&h.checked_add(&z).ok()?), true)];
        if n % 2 == 0 {
            roots.push((rat_expr(&h.checked_sub(&z).ok()?), true));
        }
        return Some(roots);
    }
    let mag = if negative {
        Q::from_rat(&Rat::zero()).checked_sub(t).ok()?
    } else {
        t.clone()
    };
    let root = if n == 2 {
        Expr::func(FuncKind::Sqrt, vec![mag.to_expr()])
    } else {
        Expr::root(Expr::int(n), mag.to_expr())
    };
    let shift = |v| {
        if h.is_zero() {
            v
        } else {
            Expr::add(vec![rat_expr(h), v])
        }
    };
    let mut out = vec![];
    if !negative {
        out.push((shift(root.clone()), true));
    }
    if negative || n % 2 == 0 {
        out.push((shift(Expr::mul(vec![Expr::int(-1), root])), true));
    }
    Some(out)
}
