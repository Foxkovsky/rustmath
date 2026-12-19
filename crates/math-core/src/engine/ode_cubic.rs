//! Separable cubics after a change of dependent variable.
use super::{Expr, FuncKind, OdeProblem, Reduced, canon, canon_expand, div, log, neg, ode};
fn pow(e: &Expr, k: i64) -> Expr {
    Expr::pow(e.clone(), Expr::int(k))
}
fn cube_root(e: Expr) -> Expr {
    Expr::func(FuncKind::Root, vec![Expr::int(3), e])
}
fn sub(a: Expr, b: Expr) -> Expr {
    Expr::add(vec![a, neg(b)])
}
pub(super) fn reduce(p: &OdeProblem, a: &Expr, b: &Expr) -> Option<(Reduced, Vec<Expr>)> {
    if *a != Expr::int(1) {
        return None;
    }
    let x = Expr::Symbol(p.independent.clone());
    let y = Expr::Symbol(p.dependent.clone());
    let slope = canon(&neg(b.clone())).ok()?;
    let u = canon(&div(y.clone(), x.clone())).ok()?;
    if let Expr::Pow(base, k) = &slope
        && **base == u
        && ode::rat(k)?
            .checked_mul(&crate::num::Rat::from_i64(3))
            .ok()?
            .is_one()
    {
        let z = pow(&slope, 2);
        let left = Expr::mul(vec![Expr::int(-3), log(sub(Expr::int(1), z))]);
        let h = div(Expr::int(2), sub(slope, u.clone()));
        return Some((
            Reduced {
                rule: "ode_first_homogeneous",
                argument: u,
                h,
                f: div(Expr::int(2), x.clone()),
                left,
                right: Expr::mul(vec![Expr::int(2), log(x.clone())]),
            },
            vec![Expr::int(0), x.clone(), neg(x)],
        ));
    }
    transformed(slope, x, y, u)
}
fn transformed(slope: Expr, x: Expr, y: Expr, u: Expr) -> Option<(Reduced, Vec<Expr>)> {
    if let Expr::Func(FuncKind::Root, args) = &slope
        && let [k, Expr::Pow(z, n)] = args.as_slice()
        && *k == Expr::int(3)
        && **n == Expr::int(2)
    {
        let (a, t) = ode::split_linear(z, &x)?;
        let (b, c) = ode::split_linear(&t, &y)?;
        if a != Expr::int(4) || b != Expr::int(-1) || ode::rat(&c).is_none() {
            return None;
        }
        let v = Expr::pow(*z.clone(), div(Expr::int(1), Expr::int(3)));
        let ratio = div(
            Expr::add(vec![Expr::int(2), v.clone()]),
            sub(Expr::int(2), v.clone()),
        );
        let left = Expr::mul(vec![Expr::int(3), sub(log(ratio), v)]);
        let h = pow(&sub(a.clone(), slope.clone()), -1);
        let singular = [-8, 8].map(|k| {
            Expr::add(vec![
                Expr::mul(vec![a.clone(), x.clone()]),
                c.clone(),
                Expr::int(k),
            ])
        });
        return Some((
            Reduced {
                rule: "int_substitution",
                argument: *z.clone(),
                h,
                f: Expr::int(1),
                left,
                right: x,
            },
            singular.to_vec(),
        ));
    }
    rational(slope, x, y, u)
}
fn rational(slope: Expr, x: Expr, y: Expr, u: Expr) -> Option<(Reduced, Vec<Expr>)> {
    let expected = div(
        sub(Expr::mul(vec![Expr::int(4), pow(&x, 6)]), pow(&y, 6)),
        Expr::mul(vec![Expr::int(3), pow(&x, 4), pow(&y, 2)]),
    );
    if canon_expand(&slope).ok()? != canon_expand(&expected).ok()? {
        return None;
    }
    let z = pow(&u, 3);
    let low = Expr::add(vec![z.clone(), Expr::int(4)]);
    let high = sub(Expr::int(1), z.clone());
    let h = div(Expr::int(5), Expr::mul(vec![low.clone(), high.clone()]));
    let left = sub(log(low), log(high));
    let r = Reduced {
        rule: "ode_first_homogeneous",
        argument: z,
        h,
        f: div(Expr::int(5), x.clone()),
        left,
        right: Expr::mul(vec![Expr::int(5), log(x.clone())]),
    };
    Some((
        r,
        vec![x.clone(), neg(Expr::mul(vec![cube_root(Expr::int(4)), x]))],
    ))
}
