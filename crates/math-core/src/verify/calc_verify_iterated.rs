//! Reconstruct each slice from the original bounds and its exact definite moments.
use super::calc_support::Ctx;
use super::{diff, trig_equiv};
use crate::ast::{
    Answer, BaseSet, Confidence, Constraint, Domain, Expr, FuncKind, MathConst, Obligation, Step,
    StepDetail, SubProofRole, SymbolId, VerifyFailure,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

#[path = "calc_verify_iterated_ext.rs"]
mod ext;
#[path = "calc_verify_region.rs"]
mod region;

#[derive(PartialEq, Eq)]
struct Axis<'a> {
    var: &'a SymbolId,
    lo: &'a Expr,
    hi: &'a Expr,
}

fn split(e: &Expr) -> Option<(Axis<'_>, &Expr)> {
    let Expr::Integral {
        body,
        var: Some(var),
        bounds: Some((lo, hi)),
    } = e
    else {
        return None;
    };
    Some((Axis { var, lo, hi }, body))
}

fn number(e: &Expr) -> Option<Rat> {
    match e {
        Expr::Int(i) => Some(Rat::from_int(i.clone())),
        Expr::Rat(q) => Some(q.clone()),
        _ => None,
    }
}

fn pi(n: i64, d: i64) -> Expr {
    Expr::mul(vec![Expr::rat(n, d), Expr::Const(MathConst::Pi)])
}

fn polynomial(e: &Expr) -> Option<MultiPoly> {
    // Bound distributive expansion before calling the sparse polynomial parser.
    fn cost(e: &Expr) -> Option<usize> {
        let n = match e {
            Expr::Int(_) | Expr::Rat(_) | Expr::Symbol(_) => 1,
            Expr::Pow(base, exponent)
                if matches!(base.as_ref(), Expr::Symbol(_) | Expr::Int(_) | Expr::Rat(_))
                    && matches!(exponent.as_ref(),Expr::Int(i) if matches!(i.to_i64(),Some(1..=16))) =>
            {
                1
            }
            Expr::Add(xs) if !xs.is_empty() => {
                xs.iter().try_fold(0usize, |n, x| n.checked_add(cost(x)?))?
            }
            Expr::Mul(xs) if !xs.is_empty() => {
                xs.iter().try_fold(1usize, |n, x| n.checked_mul(cost(x)?))?
            }
            _ => return None,
        };
        (n <= 48).then_some(n)
    }
    cost(e)?;
    MultiPoly::from_expr(e).ok()?
}

pub(super) fn check(ctx: &Ctx<'_>, step: &Step) -> Option<Result<Confidence, VerifyFailure>> {
    let Expr::Integral { body, .. } = ctx.original_problem else {
        return None;
    };
    if !matches!(body.as_ref(), Expr::Integral { .. }) {
        return None;
    }
    Some(
        if ctx.active_domain.base_set == BaseSet::Real
            && [ctx.original_problem, &step.before, &step.after]
                .iter()
                .all(|e| e.node_count() <= 384 && e.depth() <= 24)
            && (verify(ctx, step) == Some(true) || ext::verify(ctx, step) == Some(true))
        {
            Ok(Confidence::Proved)
        } else {
            Err(VerifyFailure::DefiniteIntegralMismatch)
        },
    )
}

fn verify(ctx: &Ctx<'_>, step: &Step) -> Option<bool> {
    let original = ctx.original_problem;
    let (outer, inner) = split(original)?;
    let mut domain = Domain::real();
    if outer.lo != &Expr::int(0) {
        return None;
    }
    match outer.hi {
        Expr::Symbol(_) => domain.insert(Constraint::Positive(outer.hi.clone())),
        v if number(v)?.is_positive() => (),
        _ => return None,
    }
    if &domain != ctx.active_domain {
        return None;
    }
    let mut names = outer.hi.free_symbols();
    let mut axes = vec![outer];
    let mut body = inner;
    while let Some((axis, b)) = split(body) {
        if axes.len() >= 3 {
            return None;
        }
        axes.push(axis);
        body = b;
    }
    if axes.len() < 2
        || axes.iter().any(|a| !names.insert(a.var.clone()))
        || !body.free_symbols().is_subset(&names)
    {
        return None;
    }
    if let [x, y] = axes.as_slice()
        && let Expr::Pow(base, _) = body
        && base.as_ref() == &Expr::Const(MathConst::E)
    {
        return region::polar(ctx, step, x, y, body);
    }
    if let [x, y] = axes.as_slice()
        && let Some(v) = region::wedge(x, y, body)
    {
        let total = Expr::mul(vec![v.clone(), x.hi.clone()]);
        return slice(ctx, step, std::slice::from_ref(x), y, body, &v)
            .or_else(|| slice(ctx, step, &[], x, &v, &total));
    }
    region::validate(&axes)?;
    let mut current = body.clone();
    while let Some(axis) = axes.pop() {
        let value = moment(&axis, &current)?;
        if let Some(ok) = slice(ctx, step, &axes, &axis, &current, &value) {
            return Some(ok);
        }
        current = value;
    }
    None
}

fn slice(
    ctx: &Ctx<'_>,
    step: &Step,
    axes: &[Axis<'_>],
    a: &Axis<'_>,
    body: &Expr,
    value: &Expr,
) -> Option<bool> {
    let mut before = &step.before;
    let mut after = &step.after;
    let mut domain = ctx.active_domain.clone();
    for axis in axes {
        let (lhs, b) = split(before)?;
        let (rhs, c) = split(after)?;
        if &lhs != axis || &rhs != axis {
            return None;
        }
        domain.insert(Constraint::Positive(Expr::Symbol(axis.var.clone())));
        before = b;
        after = c;
    }
    let is_bar = step.obligation == Obligation::FtcEvalBar;
    let bar = if is_bar { after } else { before };
    let Expr::EvalBar {
        body: f,
        var: Some(v),
        lower,
        upper,
    } = bar
    else {
        return None;
    };
    if a.var != v || a.lo != lower.as_ref() || a.hi != upper.as_ref() || !primitive(a, body, f) {
        return None;
    }
    if is_bar {
        let Some(StepDetail::SubProof(p)) = &step.detail else {
            return None;
        };
        let problem = Expr::integral(body.clone(), Some(v.clone()), None);
        let (source, integrand) = split(before)?;
        return Some(
            &source == a
                && integrand == body
                && p.role == SubProofRole::DefinitePrimitive
                && p.problem == problem
                && p.domain == domain
                && matches!(&p.answer,Answer::Antiderivative{expr,var,..} if expr==f.as_ref() && var==v),
        );
    }
    if axes.is_empty() {
        Some(
            step.obligation == Obligation::DefiniteIntegralCheck
                && ctx
                    .answer
                    .is_none_or(|ans| matches!(ans,Answer::Expr(e) if e==after))
                && after.free_symbols().is_subset(&value.free_symbols())
                && region::safe_scalar(after, None)
                && trig_equiv::equivalent(value, after),
        )
    } else {
        Some(matches!(step.obligation, Obligation::IntegralStep { subst: None }) && after == value)
    }
}

fn primitive(axis: &Axis<'_>, body: &Expr, f: &Expr) -> bool {
    let mut symbols = body.free_symbols();
    symbols.insert(axis.var.clone());
    if !f.free_symbols().is_subset(&symbols) {
        return false;
    }
    let weighted = matches!(body,Expr::Mul(items)
        if matches!(items.as_slice(),[_,Expr::Func(FuncKind::Sqrt,_)]));
    if let Expr::Func(FuncKind::Atan, args) = f {
        let [arg] = args.as_slice() else { return false };
        let Expr::Mul(parts) = arg else { return false };
        let [Expr::Symbol(y), Expr::Pow(x, n)] = parts.as_slice() else {
            return false;
        };
        if y != axis.var
            || x.as_ref() == &Expr::Symbol(y.clone())
            || !matches!(x.as_ref(), Expr::Symbol(_))
            || n.as_ref() != &Expr::int(-1)
            || !body.free_symbols().contains(y)
            || !x.free_symbols().is_subset(&body.free_symbols())
        {
            return false;
        }
    } else if !region::safe_scalar(f, weighted.then_some(axis)) {
        return false;
    }
    diff::differentiate(f, axis.var).is_ok_and(|d| {
        trig_equiv::equivalent(&d, body) || super::trig_equiv_norm::puiseux_equiv(&d, body)
    })
}

fn moment(axis: &Axis<'_>, body: &Expr) -> Option<Expr> {
    if let Expr::Mul(items) = body
        && let [c, Expr::Func(FuncKind::Sqrt, args)] = items.as_slice()
    {
        return weighted(axis, c, args);
    }
    let lo = polynomial(axis.lo)?;
    let root = matches!(axis.hi, Expr::Func(FuncKind::Sqrt, _));
    let hi = match axis.hi {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => polynomial(args.first()?)?,
        e => polynomial(e)?,
    };
    let mut even = MultiPoly::zero();
    let mut odd = MultiPoly::zero();
    for (n, c) in polynomial(body)?.coeffs_in(axis.var) {
        if n > 10 {
            return None;
        }
        let k = n + 1;
        let scale = Rat::one().checked_div(&Rat::from_i64(k.into())).ok()?;
        let coeff = c.checked_scale(&scale).ok()?;
        let upper = hi
            .checked_pow(if root { k / 2 } else { k })
            .ok()?
            .checked_mul(&coeff)
            .ok()?;
        even = even
            .checked_sub(&lo.checked_pow(k).ok()?.checked_mul(&coeff).ok()?)
            .ok()?;
        let sum = if root && k % 2 == 1 {
            &mut odd
        } else {
            &mut even
        };
        *sum = sum.checked_add(&upper).ok()?;
    }
    if odd.is_zero() {
        Some(even.to_expr())
    } else if even.is_zero() {
        Some(Expr::mul(vec![odd.to_expr(), axis.hi.clone()]))
    } else {
        None
    }
}

fn weighted(axis: &Axis<'_>, c: &Expr, args: &[Expr]) -> Option<Expr> {
    // x = a t², sqrt(a x) = a t and dx = 2 a t dt for 0 <= t <= 1.
    let a = polynomial(axis.hi)?;
    let ax = a.checked_mul(&MultiPoly::var(axis.var.clone())).ok()?;
    if axis.lo != &Expr::int(0) || args.len() != 1 || polynomial(args.first()?)? != ax {
        return None;
    }
    let mut total = MultiPoly::zero();
    for (n, p) in polynomial(c)?.coeffs_in(axis.var) {
        if n > 12 {
            return None;
        }
        let q = Rat::from_i64(2)
            .checked_div(&Rat::from_i64(2 * i64::from(n) + 3))
            .ok()?;
        let term = p
            .checked_mul(&a.checked_pow(n + 2).ok()?)
            .ok()?
            .checked_scale(&q)
            .ok()?;
        total = total.checked_add(&term).ok()?;
    }
    Some(total.to_expr())
}
