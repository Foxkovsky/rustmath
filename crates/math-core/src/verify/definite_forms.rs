//! Exact FTC schemas on connected intervals, with inverse checks for endpoint witnesses.
use super::{VerificationContext, exact_eval::constant_rational as rat, rat_interval, trig_equiv};
use crate::ast::ftc_forms::*;
use crate::ast::{BaseSet, Expr as E, FuncKind as F, MathConst as C, Step};
use crate::canon::surd::QuadSurd;
use Form::*;

// Normalization orders sums and removes a unit numerator; never cancel a variable factor.
fn normalized(f: Form, x: E) -> E {
    let inv = |a| pow(a, -1);
    let s = add(i(3), x.clone());
    let square = pow(x.clone(), 2);
    match f {
        Cubic => mul(square, inv(add(i(1), pow(x, 6)))),
        Reciprocal => mul(exp(inv(square)), inv(pow(x, 3))),
        Log => inv(sqrt(add(i(1), exp(x)))),
        Trig => inv(add(i(1), mul(i(2), pow(E::func(F::Sin, vec![x]), 2)))),
        Secant => inv(mul(x, sqrt(add(i(-1), square)))),
        Shift => inv(add(sqrt(pow(s.clone(), 3)), sqrt(s))),
        Algebraic => inv(sqrt(pow(add(i(1), square), 3))),
    }
}

fn positive(q: &E) -> bool {
    rat_interval::is_interval_positive(q)
}
fn angle(x: &E) -> bool {
    let half = div(E::Const(C::Pi), i(2));
    positive(&add(half.clone(), x.clone())) && positive(&add(half, mul(i(-1), x.clone())))
}
fn log_input(x: &E) -> Option<E> {
    let E::Func(F::Ln, args) = x else { return None };
    let [a] = args.as_slice() else { return None };
    positive(a).then(|| a.clone())
}
fn regular(f: Form, l: &E, r: &E) -> bool {
    if f == Reciprocal {
        return positive(&mul(l.clone(), r.clone()));
    }
    [l, r].iter().all(|&x| match f {
        Trig => angle(x),
        Shift => positive(&add(x.clone(), i(3))),
        Secant => positive(&add(x.clone(), i(-1))),
        Log => log_input(x).is_some(),
        _ => QuadSurd::try_from_expr(x).ok().flatten().is_some(),
    })
}
fn same(a: &E, b: &E) -> bool {
    if let (Ok(Some(a)), Ok(Some(b))) = (QuadSurd::try_from_expr(a), QuadSurd::try_from_expr(b)) {
        return a == b;
    }
    trig_equiv::equivalent(a, b)
}
fn endpoint(f: Form, x: &E, v: &E) -> Option<bool> {
    let sq = |x: &E| pow(x.clone(), 2);
    let one = add(i(1), sq(x));
    if f == Algebraic {
        return Some(
            same(&mul(sq(v), one), &sq(x))
                && (positive(&mul(v.clone(), x.clone())) || same(x, &i(0))),
        );
    }
    if f == Reciprocal {
        return Some(same(&mul(v.clone(), sq(x)), &i(1)));
    }
    if f == Log {
        let u = div(add(i(1), v.clone()), add(i(1), mul(i(-1), v.clone())));
        return Some(positive(v) && positive(&u) && same(&sq(&u), &add(i(1), log_input(x)?)));
    }
    if !angle(v) {
        return None;
    }
    let tangent = |a: &E| {
        if rat(a).is_some_and(|q| q.is_zero()) {
            return Some(i(0));
        }
        let trig = |f| super::complex_verify_core::trig_value(f, a);
        Some(trig(F::Sin)?.checked_div(&trig(F::Cos)?).ok()?.to_expr())
    };
    let t = tangent(v)?;
    Some(match f {
        Cubic => same(&t, &pow(x.clone(), 3)),
        Shift => positive(&t) && same(&sq(&t), &add(x.clone(), i(3))),
        Secant => positive(&t) && same(&add(sq(&t), i(1)), &sq(x)),
        Trig => same(&t, &mul(sqrt(i(3)), tangent(x)?)),
        _ => false,
    })
}
pub(super) fn check(ctx: &VerificationContext<'_>, step: &Step, first: bool) -> Option<bool> {
    let E::Integral {
        body,
        var: Some(v),
        bounds: Some((l, r)),
    } = ctx.original_problem
    else {
        return None;
    };
    let x = E::Symbol(v.clone());
    let f = FORMS
        .into_iter()
        .find(|f| f.body(x.clone()) == **body || normalized(*f, x.clone()) == **body)?;
    let p = f.primitive(x);
    let bar = E::eval_bar(p.clone(), Some(v.clone()), *l.clone(), *r.clone());
    if ctx.active_domain.base_set != BaseSet::Real || !regular(f, l, r) {
        return Some(false);
    }
    if first {
        return (step.before == *ctx.original_problem && step.after == bar).then_some(true);
    }
    let [primitive, a, b] = step.args.as_slice() else {
        return Some(false);
    };
    if step.before != bar
        || *primitive != p
        || endpoint(f, l, a) != Some(true)
        || endpoint(f, r, b) != Some(true)
    {
        return Some(false);
    }
    let diff = |a, b| add(b, mul(i(-1), a));
    let expected = match f {
        Log => E::ln(div(b.clone(), a.clone())),
        Reciprocal => {
            let power = |u: &E| {
                if rat(u).is_some_and(|q| q.is_one()) {
                    E::Const(C::E)
                } else {
                    exp(u.clone())
                }
            };
            f.scale(diff(power(a), power(b)))
        }
        _ => f.scale(diff(a.clone(), b.clone())),
    };
    Some(same(&step.after, &expected))
}
