//! Textbook changes of variable with real-domain guards.
use super::integrate::{self, SubstTrace};
use super::kernels::KernelOutcome;
use super::limits_helpers::rat_expr;
use super::steps_m3_integral::{rewrite_chain, subst_chain};
use crate::ast::{Constraint, Expr, FuncKind, SymbolId};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

pub(super) fn solve(body: &Expr, var: &SymbolId) -> Option<KernelOutcome> {
    let x = Expr::Symbol(var.clone());
    let mut guards = vec![];
    let (mut steps, answer) = if let Some(trace) = substitution(body, var, &mut guards) {
        (subst_chain(body, var, &trace.result, &trace), trace.result)
    } else {
        let (reduced, answer, rule) = rewrite(body, &x, var, &mut guards)?;
        let integral = Expr::integral(reduced, Some(var.clone()), None);
        (rewrite_chain(integral, &answer, rule), answer)
    };
    Some(KernelOutcome {
        step: steps.remove(0),
        answer: Some(integrate::antiderivative_answer(answer, var.clone())),
        guards,
        extra_steps: steps.into_iter().map(|s| (None, s)).collect(),
    })
}

fn substitution(body: &Expr, var: &SymbolId, guards: &mut Vec<Constraint>) -> Option<SubstTrace> {
    let x = Expr::Symbol(var.clone());
    let name = integrate::fresh(var, &[body]);
    let u = Expr::Symbol(name.clone());
    let (inner, differential, reduced, primitive) =
        if let Some((rad, a, b)) = affine_root(body, &x, var) {
            guards.push(Constraint::non_negative(rad.clone()));
            guards.push(Constraint::non_zero(a.clone()));
            let scale = Expr::pow(a.clone(), Expr::int(-2));
            let pair = |c, d, m, n| {
                Expr::mul(vec![
                    scale.clone(),
                    Expr::add(vec![
                        Expr::mul(vec![c, Expr::pow(u.clone(), Expr::rat(m, 2))]),
                        Expr::mul(vec![d, b.clone(), Expr::pow(u.clone(), Expr::rat(n, 2))]),
                    ]),
                ])
            };
            (
                rad,
                a,
                pair(Expr::int(1), Expr::int(-1), 3, 1),
                pair(Expr::rat(2, 5), Expr::rat(-2, 3), 5, 3),
            )
        } else {
            tangent(body, var, x, &u, guards)?
        };
    let reduced = canon(&reduced).ok()?;
    let primitive = canon(&primitive).ok()?;
    let result = integrate::replace(&primitive, &u, &inner);
    Some(SubstTrace {
        var: name,
        inner,
        differential,
        reduced,
        primitive,
        result,
    })
}

fn affine_root(body: &Expr, x: &Expr, var: &SymbolId) -> Option<(Expr, Expr, Expr)> {
    let Expr::Mul(items) = body else { return None };
    let [first, Expr::Func(FuncKind::Sqrt, args)] = items.as_slice() else {
        return None;
    };
    let [Expr::Add(terms)] = args.as_slice() else {
        return None;
    };
    let [b, Expr::Mul(product)] = terms.as_slice() else {
        return None;
    };
    let [l, r] = product.as_slice() else {
        return None;
    };
    let a = if l == x {
        r
    } else if r == x {
        l
    } else {
        return None;
    };
    if first != x
        || a.free_symbols().contains(var)
        || b.free_symbols().contains(var)
        || a == &Expr::int(0)
    {
        return None;
    }
    Some((args[0].clone(), a.clone(), b.clone()))
}

fn rewrite(
    body: &Expr,
    x: &Expr,
    var: &SymbolId,
    guards: &mut Vec<Constraint>,
) -> Option<(Expr, Expr, &'static str)> {
    let f = |kind| Expr::func(kind, vec![x.clone()]);
    let square = |e| Expr::pow(e, Expr::int(2));
    let trig = "integrate_trig_rewrite";
    let tan = f(FuncKind::Tan);
    let cot = f(FuncKind::Cot);
    if *body == square(Expr::add(vec![tan.clone(), cot.clone()])) {
        guards.extend([
            Constraint::non_zero(f(FuncKind::Cos)),
            Constraint::non_zero(f(FuncKind::Sin)),
        ]);
        let reduced = Expr::add(vec![square(f(FuncKind::Sec)), square(f(FuncKind::Csc))]);
        return Some((
            reduced,
            Expr::add(vec![tan, Expr::mul(vec![Expr::int(-1), cot])]),
            trig,
        ));
    }
    if *body == Expr::pow(f(FuncKind::Sec), Expr::int(-1)) {
        guards.extend([
            Constraint::non_zero(f(FuncKind::Cos)),
            Constraint::non_zero(f(FuncKind::Sec)),
        ]);
        return Some((f(FuncKind::Cos), f(FuncKind::Sin), trig));
    }
    let Expr::Func(FuncKind::Root, args) = body else {
        return None;
    };
    let [Expr::Int(index), rad] = args.as_slice() else {
        return None;
    };
    let n = index.to_i64()?;
    let p = UniPoly::from_expr(rad, var).ok()??;
    if !(3..=11).contains(&n) || n % 2 == 0 || p.degree() != Some(2) || !p.coeff(2).is_one() {
        return None;
    }
    let c = p.coeff(1).checked_div(&Rat::from_i64(2)).ok()?;
    if c.is_zero() || c.checked_mul(&c).ok()? != p.coeff(0) {
        return None;
    }
    let linear = Expr::add(vec![x.clone(), rat_expr(&c)]);
    let power = Expr::pow(linear.clone(), Expr::rat(2, n));
    let primitive = Expr::mul(vec![
        Expr::rat(n, n + 2),
        Expr::pow(linear, Expr::rat(n + 2, n)),
    ]);
    Some((power, primitive, "integrate_expand"))
}

fn tangent(
    body: &Expr,
    var: &SymbolId,
    x: Expr,
    u: &Expr,
    guards: &mut Vec<Constraint>,
) -> Option<(Expr, Expr, Expr, Expr)> {
    let tan = Expr::func(FuncKind::Tan, vec![x.clone()]);
    let sec = Expr::func(FuncKind::Sec, vec![x.clone()]);
    let jac = Expr::pow(sec.clone(), Expr::int(2));
    let coterm = Expr::func(FuncKind::Cos, vec![x]);
    let rad = Expr::pow(tan.clone(), Expr::int(3));
    Some(
        if *body
            == Expr::mul(vec![
                jac.clone(),
                Expr::func(FuncKind::Sqrt, vec![rad.clone()]),
            ])
        {
            guards.extend([
                Constraint::non_zero(coterm),
                Constraint::non_negative(tan.clone()),
                Constraint::non_negative(rad),
            ]);
            (
                tan,
                jac,
                Expr::pow(u.clone(), Expr::rat(3, 2)),
                Expr::mul(vec![Expr::rat(2, 5), Expr::pow(u.clone(), Expr::rat(5, 2))]),
            )
        } else {
            let Expr::Pow(base, two) = body else {
                return None;
            };
            let Expr::Mul(factors) = base.as_ref() else {
                return None;
            };
            let [Expr::Pow(den, inv), s] = factors.as_slice() else {
                return None;
            };
            if *s != sec
                || **two != Expr::int(2)
                || **inv != Expr::int(-1)
                || !matches!(den.as_ref(),Expr::Add(items) if matches!(items.as_slice(),[a,t] if t==&tan && !a.free_symbols().contains(var)))
            {
                return None;
            }
            guards.extend([
                Constraint::non_zero(coterm),
                Constraint::non_zero((**den).clone()),
            ]);
            (
                (**den).clone(),
                jac,
                Expr::pow(u.clone(), Expr::int(-2)),
                Expr::mul(vec![Expr::int(-1), Expr::pow(u.clone(), Expr::int(-1))]),
            )
        },
    )
}
