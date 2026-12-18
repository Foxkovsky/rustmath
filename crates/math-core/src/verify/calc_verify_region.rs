//! Region and Jacobian certificates for positive finite slices.
use super::{
    Axis, Ctx, Expr, FuncKind, MathConst, Obligation, Step, SymbolId, diff, pi, polynomial, slice,
    trig_equiv,
};

fn sq(x: &Expr) -> Expr {
    Expr::pow(x.clone(), Expr::int(2))
}
fn exp(x: &Expr) -> Expr {
    Expr::pow(Expr::Const(MathConst::E), sq(x))
}

pub(super) fn safe_scalar(e: &Expr, axis: Option<&Axis<'_>>) -> bool {
    scalar_cost(e, axis).is_some()
}

fn scalar_cost(e: &Expr, axis: Option<&Axis<'_>>) -> Option<usize> {
    let count = match e {
        Expr::Int(_)
        | Expr::Rat(_)
        | Expr::Symbol(_)
        | Expr::Const(MathConst::E | MathConst::Pi) => 1,
        Expr::Mul(xs) if !xs.is_empty() => xs
            .iter()
            .try_fold(1usize, |n, x| n.checked_mul(scalar_cost(x, axis)?))?,
        Expr::Add(xs) if !xs.is_empty() => xs
            .iter()
            .try_fold(0usize, |n, x| n.checked_add(scalar_cost(x, axis)?))?,
        Expr::Pow(base, n) if base.as_ref() == &Expr::Const(MathConst::E) => {
            polynomial(n)?;
            1
        }
        Expr::Pow(base, n)
            if matches!(base.as_ref(), Expr::Symbol(_) | Expr::Int(_) | Expr::Rat(_))
                && matches!(n.as_ref(),Expr::Int(i) if matches!(i.to_i64(),Some(1..=16))) =>
        {
            1
        }
        Expr::Func(FuncKind::Sqrt, args) => {
            let a = axis?;
            (args == &[Expr::mul(vec![a.hi.clone(), Expr::Symbol(a.var.clone())])]
                && matches!(a.hi, Expr::Symbol(_) | Expr::Int(_) | Expr::Rat(_)))
            .then_some(1)?
        }
        _ => return None,
    };
    (count <= 48).then_some(count)
}

pub(super) fn validate(axes: &[Axis<'_>]) -> Option<()> {
    let [x, rest @ ..] = axes else { return None };
    let mut positive = x.hi.free_symbols();
    positive.insert(x.var.clone());
    for a in rest {
        if !a.lo.free_symbols().is_subset(&positive) || !a.hi.free_symbols().is_subset(&positive) {
            return None;
        }
        let lo = polynomial(a.lo)?;
        let hi = match a.hi {
            Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 && lo.is_zero() => {
                polynomial(args.first()?)?
            }
            e => polynomial(e)?,
        };
        if [lo.terms().len(), hi.terms().len()]
            .into_iter()
            .any(|n| n > 4)
        {
            return None;
        }
        let gap = hi.checked_sub(&lo).ok()?;
        let complement = polynomial(x.hi)?
            .checked_sub(&polynomial(&Expr::Symbol(x.var.clone()))?)
            .ok()?;
        // Every outer variable is strictly positive in the interior, and x < a.
        if gap.is_zero()
            || [&lo, &gap]
                .iter()
                .any(|p| p.terms().values().any(|q| q.is_negative()) && **p != complement)
        {
            return None;
        }
        positive.insert(a.var.clone());
    }
    Some(())
}

pub(super) fn wedge(x: &Axis<'_>, y: &Axis<'_>, body: &Expr) -> Option<Expr> {
    let u = Expr::Symbol(x.var.clone());
    let v = Expr::Symbol(y.var.clone());
    let den = Expr::add(vec![sq(&u), sq(&v)]);
    if body != &Expr::mul(vec![u.clone(), Expr::pow(den, Expr::int(-1))]) {
        return None;
    }
    // x>0 in the open interval; the excluded vertex has a finite constant slice limit.
    let slope = |e: &Expr| {
        if e == &Expr::int(0) {
            Some(0)
        } else if e == &u {
            Some(3)
        } else if e
            == &Expr::mul(vec![
                u.clone(),
                Expr::func(FuncKind::Sqrt, vec![Expr::int(3)]),
            ])
        {
            Some(4)
        } else {
            None
        }
    };
    let n = slope(y.hi)? - slope(y.lo)?;
    (n > 0).then(|| pi(n, 12))
}

pub(super) fn polar(
    ctx: &Ctx<'_>,
    step: &Step,
    x: &Axis<'_>,
    y: &Axis<'_>,
    body: &Expr,
) -> Option<bool> {
    let u = Expr::Symbol(x.var.clone());
    let v = Expr::Symbol(y.var.clone());
    let a = x.hi;
    let r = SymbolId::new("r");
    let angle = SymbolId::new("θ");
    let radius = Expr::Symbol(r.clone());
    let theta = Expr::Symbol(angle.clone());
    let zero = Expr::int(0);
    // On the first quadrant the circular cap and r <= a give the same closed region.
    let Expr::Func(FuncKind::Sqrt, cap) = y.hi else {
        return None;
    };
    let Expr::Pow(_, exponent) = body else {
        return None;
    };
    let mut names = a.free_symbols();
    names.insert(x.var.clone());
    if y.lo != &zero
        || cap.len() != 1
        || a == &radius
        || a == &theta
        || !cap.first()?.free_symbols().is_subset(&names)
        || polynomial(&Expr::add(vec![cap.first()?.clone(), sq(&u)]))?
            != polynomial(a)?.checked_pow(2).ok()?
        || polynomial(exponent)? != polynomial(&Expr::add(vec![sq(&u), sq(&v)]))?
    {
        return None;
    }
    let right = pi(1, 2);
    let radial = Expr::mul(vec![radius.clone(), exp(&radius)]);
    let t = Axis {
        var: &angle,
        lo: &zero,
        hi: &right,
    };
    let s = Axis {
        var: &r,
        lo: &zero,
        hi: a,
    };
    if &step.before == ctx.original_problem {
        let transformed = Expr::integral(
            Expr::integral(radial, Some(r.clone()), Some((zero.clone(), a.clone()))),
            Some(angle.clone()),
            Some((zero, right)),
        );
        return Some(
            matches!(step.obligation, Obligation::IntegralStep { subst: None })
                && step.after == transformed
                && jacobian(&step.args, &r, &angle),
        );
    }
    let diff = Expr::add(vec![exp(a), Expr::int(-1)]);
    let value = Expr::mul(vec![Expr::rat(1, 2), diff.clone()]);
    if let Some(ok) = slice(ctx, step, std::slice::from_ref(&t), &s, &radial, &value) {
        return Some(ok);
    }
    slice(ctx, step, &[], &t, &value, &Expr::mul(vec![pi(1, 4), diff]))
}

fn jacobian(args: &[Expr], r: &SymbolId, theta: &SymbolId) -> bool {
    let [x, y, j] = args else { return false };
    let radius = Expr::Symbol(r.clone());
    let map = |f| {
        Expr::mul(vec![
            radius.clone(),
            Expr::func(f, vec![Expr::Symbol(theta.clone())]),
        ])
    };
    if x != &map(FuncKind::Cos) || y != &map(FuncKind::Sin) || j != &radius {
        return false;
    }
    let (Ok(xr), Ok(xt), Ok(yr), Ok(yt)) = (
        diff::differentiate(x, r),
        diff::differentiate(x, theta),
        diff::differentiate(y, r),
        diff::differentiate(y, theta),
    ) else {
        return false;
    };
    let det = Expr::add(vec![
        Expr::mul(vec![xr, yt]),
        Expr::mul(vec![Expr::int(-1), xt, yr]),
    ]);
    trig_equiv::equivalent(&det, j)
}
