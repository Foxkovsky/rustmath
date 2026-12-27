//! Independent TCB verifiers for finite AP intersection and quadratic integer range `sum_cond`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{Expr, SymbolId};
use crate::canon::surd::QuadSurd as Q;
use crate::num::{Int, Rat};

use super::super::exact_eval::constant_expr_value;
use super::parse::flatten_rel;
use super::sum::{linear_int_coeffs, update_var_range};

pub(super) fn verify_sum_ap_intersection(cond: &Expr, var: &SymbolId) -> Option<Int> {
    let (s1, s2) = match_set_in_inter(cond, var)?;
    let vals1 = eval_finite_ap_set(s1)?;
    let vals2 = eval_finite_ap_set(s2)?;
    let mut total = Int::zero();
    for v in vals1.intersection(&vals2) {
        total = total.checked_add(&Int::from_i64(*v)).ok()?;
    }
    Some(total)
}

fn eval_finite_ap_set(expr: &Expr) -> Option<BTreeSet<i64>> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    if name.as_str() != "set_builder" || args.len() != 2 {
        return None;
    }
    let syms = args[0].free_symbols();
    if syms.len() != 1 {
        return None;
    }
    let k_var = syms.into_iter().next()?;
    let (a, b) = linear_int_coeffs(&args[0], &k_var)?;
    let mut flat = Vec::new();
    if !flatten_rel(&args[1], &mut flat) {
        return None;
    }
    let (mut lo, mut hi) = (None, None);
    for rel in flat {
        update_var_range(&rel, &k_var, &mut lo, &mut hi)?;
    }
    let (l, h) = (lo?, hi?);
    if l > h || h.checked_sub(l)? > 10_000 {
        return None;
    }
    let mut set = BTreeSet::new();
    for k in l..=h {
        set.insert(a.checked_mul(k)?.checked_add(b)?);
    }
    Some(set)
}

use super::super::{exact_eval::eval_at_point, obligations::VerificationContext};
use crate::ast::integer_image::{Image, intersection as match_set_in_inter, progression};
use crate::ast::{Answer, BaseSet, Confidence, MethodId, Obligation, RelOp, Step, StepKind};

pub(in super::super) fn valid_frame(
    ctx: &VerificationContext<'_>,
    method: MethodId,
    confidence: Confidence,
    steps: &[Step],
) -> bool {
    let mut rules = steps.iter().map(|s| s.rule.as_str());
    if Image::read(ctx.original_problem).is_none() {
        return !rules.any(|id| {
            matches!(
                id,
                "nt_quad_image" | "nt_integer_endpoints" | "nt_range_empty" | "nt_range_sum"
            )
        });
    }
    let Some((last, chain)) = steps.split_last() else {
        return false;
    };
    let structure = match chain {
        [first] => first.rule.as_str() == "nt_quad_image" && last.rule.as_str() == "nt_range_empty",
        [first, second] => {
            first.rule.as_str() == "nt_quad_image"
                && second.rule.as_str() == "nt_integer_endpoints"
                && last.rule.as_str() == "nt_range_sum"
        }
        _ => false,
    };
    structure
        && method == MethodId::ArithmeticStandard
        && confidence == Confidence::Proved
        && ctx.active_domain.base_set == BaseSet::Integer
        && ctx.active_domain.constraints.is_empty()
        && ctx.target_vars.is_empty()
        && steps[0].before == *ctx.original_problem
        && steps.windows(2).all(|pair| pair[0].after == pair[1].before)
        && matches!(ctx.answer,Some(Answer::Expr(total)) if *total==last.after)
        && last.kind == StepKind::Conclusion
        && chain.iter().all(|s| s.kind == StepKind::Transform)
        && steps.iter().all(|s| {
            s.obligation == Obligation::NumberTheoryCheck
                && s.confidence == Confidence::Proved
                && s.detail.is_none()
                && s.substeps.is_empty()
        })
}

fn q(n: i64) -> Q {
    Q::from_rat(&Rat::from_i64(n))
}
fn number(expr: &Expr) -> Option<Q> {
    Q::try_from_expr(expr).ok()?
}

/// Bound the degree without cancelling factors. In particular, a pole or
/// a variable to the power zero cannot be hidden behind a zero coefficient.
fn degree(e: &Expr, x: &SymbolId, depth: usize) -> Option<usize> {
    if depth > crate::ast::MAX_EXPR_DEPTH {
        return None;
    }
    if number(e).is_some() {
        return Some(0);
    }
    let deg = |arg: &Expr| degree(arg, x, depth + 1);
    let d = match e {
        Expr::Symbol(t) if t == x => 1,
        Expr::Add(v) => v.iter().try_fold(0, |m, a| Some(m.max(deg(a)?)))?,
        Expr::Mul(v) => v.iter().try_fold(0usize, |s, a| s.checked_add(deg(a)?))?,
        Expr::Pow(b, k) if **k == Expr::int(2) => 2 * deg(b)?,
        Expr::Pow(b, k) if **k == Expr::int(1) => deg(b)?,
        _ => return None,
    };
    (d <= 2).then_some(d)
}

/// Interpolate the nonconstant coefficients at -1, 0, 1 independently of
/// the expansion used to find the image.
fn coefficients(image: &Image<'_>) -> Option<(Q, Q)> {
    degree(image.body, image.var, 0)?;
    let f = |i| eval_at_point(image.body, image.var, &q(i));
    let (l, c, r) = (f(-1)?, f(0)?, f(1)?);
    let b = r.checked_sub(&l).ok()?.checked_div(&q(2)).ok()?;
    let a = r.checked_sub(&b).ok()?.checked_sub(&c).ok()?;
    Some((a, b))
}

/// q(x)-q(w)=(x-w)(a(x+w)+b). At an endpoint we need only the
/// signs of a linear function at both ends. In the interior, its zero
/// must coincide with w and the remaining square has the sign of a.
fn extreme(image: &Image<'_>, ab: &(Q, Q), at: &Expr, value: &Q, min: bool) -> Option<()> {
    let Expr::Rel(RelOp::Eq, x, point) = at else {
        return None;
    };
    if !matches!(x.as_ref(),Expr::Symbol(t) if t==image.var) {
        return None;
    }
    let (w, l, h) = (number(point)?, number(image.lo)?, number(image.hi)?);
    let (left, right) = (w.cmp_real(&l).ok()?, w.cmp_real(&h).ok()?);
    if left == Ordering::Less || right == Ordering::Greater {
        return None;
    }
    if eval_at_point(image.body, image.var, &w)?
        .cmp_real(value)
        .ok()?
        != Ordering::Equal
    {
        return None;
    }
    if left == right {
        return Some(());
    }
    let (a, b) = ab;
    let linear = |x: &Q| -> Option<Q> {
        a.checked_mul(&x.checked_add(&w).ok()?)
            .ok()?
            .checked_add(b)
            .ok()
    };
    let wrong = |positive| {
        if positive {
            Ordering::Less
        } else {
            Ordering::Greater
        }
    };
    if left == Ordering::Equal || right == Ordering::Equal {
        let bad = wrong((left == Ordering::Equal) == min);
        return (linear(&l)?.cmp_real(&q(0)).ok()? != bad
            && linear(&h)?.cmp_real(&q(0)).ok()? != bad)
            .then_some(());
    }
    (linear(&w)?.is_zero() && a.cmp_real(&q(0)).ok()? != wrong(min)).then_some(())
}

/// A pair of adjacent integers certifies each endpoint without calling
/// floor, ceil, or an approximation routine.
fn consecutive(image: &Image<'_>, step: &Step) -> Option<()> {
    let (lo, hi) = image.bounds(&step.before)?;
    let (m, max) = (number(lo)?, number(hi)?);
    let [Expr::Int(first), Expr::Int(last), extra @ ..] = step.args.as_slice() else {
        return None;
    };
    let int = |v: &Int| Q::from_rat(&Rat::from_int(v.clone()));
    let u = int(first);
    let v = int(last);
    if m.cmp_real(&u.checked_sub(&q(1)).ok()?).ok()? != Ordering::Greater
        || m.cmp_real(&u).ok()? == Ordering::Greater
        || max.cmp_real(&v).ok()? == Ordering::Less
        || max.cmp_real(&v.checked_add(&q(1)).ok()?).ok()? != Ordering::Less
    {
        return None;
    }
    if step.rule.as_str() == "nt_range_empty" {
        return (extra.is_empty() && first > last && step.after == Expr::int(0)).then_some(());
    }
    let [Expr::Int(count)] = extra else {
        return None;
    };
    (first <= last
        && count.checked_add(first).ok()? == last.checked_add(&Int::one()).ok()?
        && step.after == progression(first, last, count))
    .then_some(())
}

pub(super) fn check_image(image: &Image<'_>, step: &Step) -> Option<()> {
    match step.rule.as_str() {
        "nt_quad_image" => {
            let [low, high] = step.args.as_slice() else {
                return None;
            };
            let (lo, hi) = image.bounds(&step.after)?;
            let (m, max) = (number(lo)?, number(hi)?);
            if m.cmp_real(&max).ok()? == Ordering::Greater {
                return None;
            }
            let ab = coefficients(image)?;
            extreme(image, &ab, low, &m, true)?;
            extreme(image, &ab, high, &max, false)
        }
        "nt_integer_endpoints" | "nt_range_empty" => consecutive(image, step),
        "nt_range_sum" => {
            let Expr::Int(n) = &step.after else {
                return None;
            };
            let sum = constant_expr_value(&step.before)?;
            (step.args.is_empty() && sum == Q::from_rat(&Rat::from_int(n.clone()))).then_some(())
        }
        _ => None,
    }
}
