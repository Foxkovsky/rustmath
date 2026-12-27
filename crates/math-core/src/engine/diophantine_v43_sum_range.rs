//! Finite AP intersection and quadratic integer-range helpers for `sum_cond`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{Expr, SymbolId};
use crate::canon::surd::QuadSurd as Q;
use crate::num::{Int, Rat};

use super::super::parse::flatten_rel;
use super::{linear_int_coeffs, update_var_range};

pub(super) fn eval_sum_ap_intersection(cond: &Expr, var: &SymbolId) -> Option<Int> {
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

use crate::ast::integer_image::{Image, intersection as match_set_in_inter, progression};
use crate::ast::{Confidence, Obligation, RelOp, RuleId, Step};
use crate::canon::interval::samples::{ceil_surd, floor_surd};

struct Extreme {
    point: Q,
    value: Q,
}

/// The real image is the segment between attained extreme values. Evaluate
/// the two endpoints and the stationary point, if it belongs to the domain.
fn extrema(image: &Image<'_>) -> Option<(Extreme, Extreme)> {
    let [a, b, c] = crate::poly::surd_poly::quadratic(image.body, image.var)?;
    let lo = Q::try_from_expr(image.lo).ok()??;
    let hi = Q::try_from_expr(image.hi).ok()??;
    if lo.cmp_real(&hi).ok()? == Ordering::Greater {
        return None;
    }
    let eval = |point: &Q| -> Option<Extreme> {
        let linear = a.checked_mul(point).ok()?.checked_add(&b).ok()?;
        let value = linear.checked_mul(point).ok()?.checked_add(&c).ok()?;
        Some(Extreme {
            point: point.clone(),
            value,
        })
    };
    let (mut min, mut max) = (eval(&lo)?, eval(&hi)?);
    if min.value.cmp_real(&max.value).ok()? == Ordering::Greater {
        core::mem::swap(&mut min, &mut max);
    }
    if !a.is_zero() {
        let minus_b = Q::from_rat(&Rat::zero()).checked_sub(&b).ok()?;
        let x = minus_b.checked_div(&a.checked_add(&a).ok()?).ok()?;
        if x.cmp_real(&lo).ok()? == Ordering::Greater && x.cmp_real(&hi).ok()? == Ordering::Less {
            let vertex = eval(&x)?;
            if vertex.value.cmp_real(&min.value).ok()? == Ordering::Less {
                min = vertex;
            } else if vertex.value.cmp_real(&max.value).ok()? == Ordering::Greater {
                max = vertex;
            }
        }
    }
    Some((min, max))
}

pub(super) fn sum_image(input: &Expr, image: &Image<'_>) -> Option<(Int, Vec<Step>)> {
    let (min, max) = extrema(image)?;
    let at = |x: Q| Expr::rel(RelOp::Eq, Expr::Symbol(image.var.clone()), x.to_expr());
    let reduced = image.interval_sum(min.value.to_expr(), max.value.to_expr());
    let proved = Confidence::Proved;
    let mut steps = vec![Step::transform(
        RuleId::new("nt_quad_image"),
        input.clone(),
        reduced.clone(),
        Obligation::NumberTheoryCheck,
        proved,
        vec![at(min.point), at(max.point)],
    )];
    let (u, v) = (ceil_surd(&min.value)?, floor_surd(&max.value)?);
    if u > v {
        steps.push(Step::conclusion(
            RuleId::new("nt_range_empty"),
            reduced,
            Expr::int(0),
            Obligation::NumberTheoryCheck,
            proved,
            vec![Expr::Int(u), Expr::Int(v)],
        ));
        return Some((Int::zero(), steps));
    }
    let n = v.checked_sub(&u).ok()?.checked_add(&Int::one()).ok()?;
    let twice = u.checked_add(&v).ok()?.checked_mul(&n).ok()?;
    let total = twice.checked_div_exact(&Int::from_i64(2)).ok()??;
    let formula = progression(&u, &v, &n);
    steps.push(Step::transform(
        RuleId::new("nt_integer_endpoints"),
        reduced,
        formula.clone(),
        Obligation::NumberTheoryCheck,
        proved,
        vec![Expr::Int(u), Expr::Int(v), Expr::Int(n)],
    ));
    steps.push(Step::conclusion(
        RuleId::new("nt_range_sum"),
        formula,
        Expr::Int(total.clone()),
        Obligation::NumberTheoryCheck,
        proved,
        vec![],
    ));
    Some((total, steps))
}
