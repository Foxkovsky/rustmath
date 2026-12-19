//! Real cubic extensions: clear denominators and reduce modulo t³ - radicand.
use super::super::{exact_eval::constant_rational, sym_surd::sym_expr};
use crate::ast::{Expr, FuncKind, OdeSolution, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly as P;

fn lift(e: &Expr, t: &SymbolId, base: &mut Option<Expr>) -> Option<Expr> {
    let mut list = |v: &[Expr]| {
        v.iter()
            .map(|x| lift(x, t, base))
            .collect::<Option<Vec<_>>>()
    };
    let (rad, n) = match e {
        Expr::Int(_) | Expr::Rat(_) | Expr::Symbol(_) => return Some(e.clone()),
        Expr::Add(v) => return Some(Expr::add(list(v)?)),
        Expr::Mul(v) => return Some(Expr::mul(list(v)?)),
        Expr::Func(FuncKind::Root, args) if args.len() == 2 && args[0] == Expr::int(3) => {
            (&args[1], 1)
        }
        Expr::Pow(b, k) => {
            let k = constant_rational(k)?;
            if k.is_integer() {
                return Some(Expr::pow(lift(b, t, base)?, Expr::int(k.numer().to_i64()?)));
            }
            if k.denom().to_i64() != Some(3) {
                return None;
            }
            (b.as_ref(), k.numer().to_i64()?)
        }
        _ => return None,
    };
    let (rad, n) = if let Expr::Pow(b, k) = rad
        && **k == Expr::int(2)
    {
        (b.as_ref(), n.checked_mul(2)?)
    } else {
        (rad, n)
    };
    if !(-12..=12).contains(&n) {
        return None;
    }
    let r = sym_expr(rad)?;
    if !r.b().is_zero() {
        return None;
    }
    if r.den().is_zero() {
        return None;
    }
    if r.a().is_zero() {
        return (n > 0).then_some(Expr::int(0));
    }
    if let Some(q) = r.a().exact_div(r.den()).ok()?
        && let Some(value) = q.as_constant()
        && let Some(k) =
            (-16..=16).find(|&k| Rat::from_i64(k).checked_pow(3).ok().as_ref() == Some(value))
    {
        return Some(Expr::pow(Expr::int(k), Expr::int(n)));
    }
    if !super::trig_equiv::equivalent(base.get_or_insert_with(|| rad.clone()), rad) {
        return None;
    }
    Some(Expr::pow(Expr::Symbol(t.clone()), Expr::int(n)))
}
fn has_cube(e: &Expr) -> bool {
    matches!(e,Expr::Func(FuncKind::Root,v) if v.first()==Some(&Expr::int(3)))
        || matches!(e,Expr::Pow(_,k) if constant_rational(k).is_some_and(|q|q.denom().to_i64()==Some(3)))
        || e.any_child(has_cube)
}
fn prove(a: &Expr, b: &Expr) -> Option<bool> {
    let t = SymbolId::new("#cube");
    if a.node_count() + b.node_count() > 1200
        || a.free_symbols().contains(&t)
        || b.free_symbols().contains(&t)
    {
        return None;
    }
    if !has_cube(a) && !has_cube(b) {
        return None;
    }
    let mut base = None;
    let diff = Expr::add(vec![
        lift(a, &t, &mut base)?,
        Expr::mul(vec![Expr::int(-1), lift(b, &t, &mut base)?]),
    ]);
    let v = sym_expr(&diff)?;
    if !v.b().is_zero() || v.den().is_zero() {
        return None;
    }
    let Some(rad) = base else {
        return Some(v.a().is_zero());
    };
    let r = sym_expr(&rad)?;
    let ideal = P::var(t)
        .checked_pow(3)
        .ok()?
        .checked_mul(r.den())
        .ok()?
        .checked_sub(r.a())
        .ok()?;
    Some(
        (v.a().is_zero() || v.a().exact_div(&ideal).ok()?.is_some())
            && v.den().exact_div(&ideal).ok()?.is_none(),
    )
}
pub(crate) fn same(a: &Expr, b: &Expr) -> bool {
    prove(a, b) == Some(true)
}

// Independently identify the stationary levels of the reduced autonomous equation.
pub(super) fn covers(e: &Expr, s: &OdeSolution) -> bool {
    let Expr::Rel(RelOp::Eq, l, r) = e else {
        return true;
    };
    if !matches!(l.as_ref(), Expr::Deriv { order: 1, .. }) || s.constants.is_empty() {
        return true;
    }
    let x = Expr::Symbol(s.independent_var.clone());
    let y = Expr::Symbol(s.dependent_var.clone());
    let pow = |e: &Expr, n| Expr::pow(e.clone(), Expr::int(n));
    let slope = Expr::mul(vec![y.clone(), pow(&x, -1)]);
    let has = |value: &Expr| {
        s.singular_solutions
            .iter()
            .any(|v| super::trig_equiv::equivalent(v, value) || v == value)
    };
    if let Expr::Pow(b, k) = r.as_ref()
        && constant_rational(k).and_then(|v| v.checked_mul(&Rat::from_i64(3)).ok())
            == Some(Rat::one())
        && super::trig_equiv::equivalent(b, &slope)
    {
        return has(&Expr::int(0)) && has(&x) && has(&Expr::mul(vec![Expr::int(-1), x]));
    }
    if let Expr::Func(FuncKind::Root, v) = r.as_ref()
        && let [k, Expr::Pow(u, n)] = v.as_slice()
        && *k == Expr::int(3)
        && **n == Expr::int(2)
        && let Ok(Some(p)) = P::from_expr(u)
    {
        let line = P::var(s.independent_var.clone())
            .checked_scale(&Rat::from_i64(4))
            .and_then(|q| q.checked_sub(&P::var(s.dependent_var.clone())));
        if let Ok(q) = line
            && let Ok(delta) = p.checked_sub(&q)
            && (delta.is_zero() || delta.as_constant().is_some())
        {
            return [-8, 8]
                .iter()
                .all(|k| has(&Expr::add(vec![*u.clone(), y.clone(), Expr::int(*k)])));
        }
    }
    if !r.free_symbols().contains(&s.dependent_var) || r.node_count() > 48 {
        return true;
    }
    !rational_flow(slope, r)
        || (has(&x)
            && has(&Expr::mul(vec![
                Expr::int(-1),
                Expr::func(FuncKind::Root, vec![Expr::int(3), Expr::int(4)]),
                x,
            ])))
}
fn rational_flow(slope: Expr, r: &Expr) -> bool {
    let pow = |e: &Expr, n| Expr::pow(e.clone(), Expr::int(n));
    let z = pow(&slope, 3);
    let change = Expr::mul(vec![
        Expr::int(3),
        pow(&slope, 2),
        Expr::add(vec![r.clone(), Expr::mul(vec![Expr::int(-1), slope])]),
    ]);
    let product = Expr::mul(vec![
        Expr::add(vec![
            Expr::int(1),
            Expr::mul(vec![Expr::int(-1), z.clone()]),
        ]),
        Expr::add(vec![Expr::int(4), z]),
    ]);
    super::trig_equiv::equivalent(&change, &product)
}
