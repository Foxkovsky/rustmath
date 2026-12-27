//! Exact one-sided bounds for real comparisons. Bounds apply where the
//! expression is defined. A necessary point is carried only through a
//! strictly monotone operation or an additive extremum.
use crate::ast::{BaseSet, Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::canon::surd::QuadSurd as Q;
use crate::num::Rat;
use crate::verify::{
    domain_check,
    eval::{one_surd, zero_surd},
    exact_eval, rational_eval, root_poles, sym_surd_interval, trig_eq_verify_poles,
    trig_v43_interval_verify::{as_pi_linear, pi_mul, simplify_const},
};

struct Limit {
    value: Q,
    necessary: Option<Expr>,
}

impl Limit {
    fn plain(value: Q) -> Self {
        Self {
            value,
            necessary: None,
        }
    }
}

enum Solutions {
    Empty,
    One(Expr),
}

pub(super) fn impossible(problem: &Expr, var: &SymbolId) -> bool {
    if sym_surd_interval::incompatible(problem, var) {
        return true;
    }
    let empty = |e| matches!(conclusion(e, var), Some(Solutions::Empty));
    match problem {
        Expr::System(rels) => rels.iter().any(empty),
        _ => empty(problem),
    }
}

pub(super) fn unique(problem: &Expr, var: &SymbolId, actual: &Expr) -> bool {
    if !actual.free_symbols().is_empty() {
        return false;
    }
    let Some(Solutions::One(point)) = conclusion(problem, var) else {
        return false;
    };
    if let (Some(a), Some(b)) = (as_pi_linear(actual), as_pi_linear(&point)) {
        return a == b;
    }
    exact_eval::constant_expr_value(actual)
        .is_some_and(|x| exact_eval::constant_expr_value(&point).as_ref() == Some(&x))
}

fn conclusion(problem: &Expr, var: &SymbolId) -> Option<Solutions> {
    let Expr::Rel(op, left, right) = problem else {
        return None;
    };
    // Orient the comparison as L >= R (or its strict or equality version).
    let separate = |l: &Expr, r: &Expr, strict| {
        let upper = bound(l, var, true, 0)?;
        let lower = bound(r, var, false, 0)?;
        match upper.value.cmp_real(&lower.value).ok()? {
            core::cmp::Ordering::Less => Some(Solutions::Empty),
            core::cmp::Ordering::Greater => None,
            core::cmp::Ordering::Equal if strict => Some(Solutions::Empty),
            core::cmp::Ordering::Equal => {
                let x = upper.necessary.or(lower.necessary)?;
                let at = |e: &Expr| closed(&domain_check::substitute_expr(e, var, &x), 0);
                for c in root_poles::required(problem, BaseSet::Real) {
                    if !c.accepts(at(c.expr())?.sign_real().ok()?) {
                        return Some(Solutions::Empty);
                    }
                }
                Some(if at(l)?.cmp_real(&at(r)?).ok()?.is_eq() {
                    Solutions::One(x)
                } else {
                    Solutions::Empty
                })
            }
        }
    };
    match op {
        RelOp::Eq => separate(left, right, false).or_else(|| separate(right, left, false)),
        RelOp::Lt | RelOp::Le => separate(right, left, *op == RelOp::Lt),
        RelOp::Gt | RelOp::Ge => separate(left, right, *op == RelOp::Gt),
        RelOp::Neq => None,
    }
}

// Evaluate the original terms at the forced point. Pi-linear expressions
// such as 3*pi/2 - (3/2)*pi must cancel before an absolute value or log.
fn closed(e: &Expr, depth: usize) -> Option<Q> {
    if depth > 32 || !e.free_symbols().is_empty() {
        return None;
    }
    if let Some(q) = exact_eval::constant_expr_value(e) {
        return Some(q);
    }
    if let Some((a, b)) = as_pi_linear(e)
        && b.is_zero()
    {
        return Some(Q::from_rat(&a));
    }
    // A quotient of powers of π can be constant although its numerator
    // and denominator do not belong to a quadratic field separately.
    let folded = simplify_const(e, 0);
    if let Some(value) = crate::verify::eval::constant_value(&folded) {
        return Some(value);
    }
    let reduce = |x: &Expr| Some(closed(x, depth + 1)?.to_expr());
    let terms = |xs: &[Expr]| xs.iter().map(reduce).collect::<Option<Vec<_>>>();
    let simple = match e {
        Expr::Add(xs) => Expr::add(terms(xs)?),
        Expr::Mul(xs) => Expr::mul(terms(xs)?),
        Expr::Pow(b, n) => Expr::pow(reduce(b)?, reduce(n)?),
        Expr::Func(FuncKind::Sin | FuncKind::Cos, _) => simplify_const(e, 0),
        Expr::Func(k, xs) => Expr::func(*k, terms(xs)?),
        _ => return None,
    };
    exact_eval::constant_expr_value(&simple)
}

fn bound(e: &Expr, var: &SymbolId, upper: bool, depth: usize) -> Option<Limit> {
    if depth > 32 {
        return None;
    }
    if e.free_symbols().is_empty() {
        return Some(Limit::plain(closed(e, 0)?));
    }
    let next = |arg, high| bound(arg, var, high, depth + 1);
    match e {
        Expr::Func(FuncKind::Sin | FuncKind::Cos, a) if a.len() == 1 => {
            Some(Limit::plain(signed(one_surd(), upper)?))
        }
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 && !upper => Some(Limit {
            value: zero_surd(),
            necessary: linear_zero(&a[0], var),
        }),
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            let mut end = next(&a[0], upper)?;
            end.value = rational_eval::sqrt_value(&end.value)?;
            Some(end)
        }
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => {
            let base = exact_eval::constant_rational(&a[1])?;
            if !base.is_positive() || base.is_one() {
                return None;
            }
            let mut end = next(&a[0], upper == (base > Rat::one()))?;
            if !end.value.sign_real().ok()?.is_gt() {
                return None;
            }
            let log = Expr::func(FuncKind::Log, vec![end.value.to_expr(), a[1].clone()]);
            end.value = exact_eval::constant_expr_value(&log)?;
            Some(end)
        }
        Expr::Pow(b, n) => power(b, n, var, upper, depth),
        Expr::Mul(_) => scaled(e, var, upper, depth),
        Expr::Add(terms) => {
            if let [a, b] = terms.as_slice() {
                if !upper && let Some(q) = reciprocal_bound(a, b) {
                    return Some(Limit::plain(q));
                }
                if let Some(q) = amplitude(a, b).or_else(|| amplitude(b, a)) {
                    return Some(Limit::plain(signed(q, upper)?));
                }
            }
            let mut sum = Limit::plain(zero_surd());
            for e in terms {
                let end = next(e, upper)?;
                sum.value = sum.value.checked_add(&end.value).ok()?;
                sum.necessary = sum.necessary.or(end.necessary);
            }
            Some(sum)
        }
        _ => None,
    }
}

fn linear_zero(e: &Expr, var: &SymbolId) -> Option<Expr> {
    if let Some((a, b)) = trig_eq_verify_poles::linear_pi_arg(e, var) {
        let r = b.neg_val().checked_div(&a).ok()?;
        return Some(if r.is_zero() { Expr::int(0) } else { pi_mul(r) });
    }
    let p = crate::poly::UniPoly::from_expr(e, var).ok()??;
    if p.degree() != Some(1) {
        return None;
    }
    Some(Q::from_rat(&p.coeff(0).neg_val().checked_div(&p.coeff(1)).ok()?).to_expr())
}

fn power(base: &Expr, n: &Expr, var: &SymbolId, upper: bool, depth: usize) -> Option<Limit> {
    if !upper
        && exact_eval::as_int(n)
            .and_then(|i| i.to_i64())
            .is_some_and(|k| k > 0 && k % 2 == 0)
    {
        return Some(Limit {
            value: zero_surd(),
            necessary: linear_zero(base, var),
        });
    }
    let natural = matches!(base, Expr::Const(MathConst::E));
    let increasing = if natural {
        true
    } else {
        let b = exact_eval::constant_rational(base)?;
        if !b.is_positive() || b.is_one() {
            return None;
        }
        b > Rat::one()
    };
    let mut end = bound(n, var, upper == increasing, depth + 1)?;
    end.value = if end.value.is_zero() {
        one_surd()
    } else {
        exact_eval::constant_expr_value(&Expr::pow(base.clone(), end.value.to_expr()))?
    };
    Some(end)
}

fn scaled(e: &Expr, var: &SymbolId, upper: bool, depth: usize) -> Option<Limit> {
    let mut coefficient = one_surd();
    let mut child = None;
    for factor in e.product_factors() {
        if factor.free_symbols().is_empty() {
            coefficient = coefficient.checked_mul(&closed(factor, 0)?).ok()?;
        } else if child.replace(factor).is_some() {
            return None;
        }
    }
    if coefficient.is_zero() {
        return Some(Limit::plain(zero_surd()));
    }
    let mut end = bound(
        child?,
        var,
        upper == coefficient.sign_real().ok()?.is_gt(),
        depth + 1,
    )?;
    end.value = end.value.checked_mul(&coefficient).ok()?;
    Some(end)
}

fn signed(q: Q, positive: bool) -> Option<Q> {
    if positive {
        Some(q)
    } else {
        zero_surd().checked_sub(&q).ok()
    }
}

// For |A| <= a and |B| <= b, Cauchy gives
// |A sin(t) + B cos(t)| <= sqrt(a^2+b^2), even for dependent A and B.
fn amplitude(s: &Expr, c: &Expr) -> Option<Q> {
    let (a, sines) = coefficient_bound(s, FuncKind::Sin)?;
    let (b, cosines) = coefficient_bound(c, FuncKind::Cos)?;
    if !sines.iter().any(|x| cosines.contains(x)) {
        return None;
    }
    rational_eval::sqrt_value(
        &a.checked_pow(2)
            .ok()?
            .checked_add(&b.checked_pow(2).ok()?)
            .ok()?,
    )
}

fn coefficient_bound(e: &Expr, kind: FuncKind) -> Option<(Q, Vec<&Expr>)> {
    let mut multiplier = one_surd();
    let mut args = Vec::new();
    for factor in e.product_factors() {
        if let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), a) = factor
            && a.len() == 1
        {
            if *k == kind {
                args.push(&a[0]);
            }
        } else {
            multiplier = multiplier.checked_mul(&closed(factor, 0)?).ok()?;
        }
    }
    Some((multiplier, args))
}

// For a,b > 0 with ab = 1, a^p+b^p increases with |p|. Where defined,
// a reciprocal sine or cosine with numerator of magnitude >= 1 has |p| >= 1.
fn reciprocal_bound(a: &Expr, b: &Expr) -> Option<Q> {
    let (Expr::Pow(x, p), Expr::Pow(y, q)) = (a, b) else {
        return None;
    };
    if p != q {
        return None;
    }
    let mut scale = one_surd();
    for factor in p.product_factors() {
        if let Expr::Pow(d, n) = factor
            && matches!(d.as_ref(),Expr::Func(FuncKind::Sin | FuncKind::Cos, a) if a.len()==1)
            && exact_eval::constant_rational(n)?.is_negative()
        {
            continue;
        }
        scale = scale.checked_mul(&closed(factor, 0)?).ok()?;
    }
    if scale
        .checked_pow(2)
        .ok()?
        .cmp_real(&one_surd())
        .ok()?
        .is_lt()
    {
        return None;
    }
    let (x, y) = (closed(x, 0)?, closed(y, 0)?);
    if !x.sign_real().ok()?.is_gt()
        || !y.sign_real().ok()?.is_gt()
        || x.checked_mul(&y).ok()? != one_surd()
    {
        return None;
    }
    x.checked_add(&y).ok()
}
