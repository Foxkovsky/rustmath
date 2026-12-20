//! Function asymptotes, poles and domain-break collection.

use crate::ast::{
    Asymptote, AsymptoteKind, Domain, Expr, FuncKind, MathConst, RelOp, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::rational::extract_rational;

use super::functions::{is_negative_exponent, roots_from_poly, zeros};
use super::functions_domain::{domain_compatible_on_side, local_side_sign_engine};
use super::functions_extrema::{value_at, verifier_constant_shape};

fn vertical_asymptote(var: &SymbolId, root: &Expr) -> Asymptote {
    Asymptote {
        kind: AsymptoteKind::Vertical,
        expr: Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), root.clone()),
    }
}

fn line_answer(value: Expr) -> Expr {
    Expr::rel(RelOp::Eq, Expr::sym("y"), value)
}

pub(super) fn asymptotes(
    function: &Expr,
    var: &SymbolId,
    domain: &Domain,
) -> Result<(Vec<Asymptote>, Vec<QuadSurd>), Unsupported> {
    let mut list = Vec::new();
    let mut poles = Vec::new();
    let form = extract_rational(function, var)?;
    if let Some(form) = &form
        && form.denom.degree().is_some_and(|degree| degree > 0)
    {
        for root in roots_from_poly(&form.denom)? {
            if let Some(value) = QuadSurd::try_from_expr(&root).ok().flatten() {
                poles.push(value);
            }
            list.push(vertical_asymptote(var, &root));
        }
        let (quotient, _) = form.numer.checked_div_rem(&form.denom)?;
        match quotient.degree() {
            None => list.push(Asymptote {
                kind: AsymptoteKind::Horizontal,
                expr: line_answer(Expr::int(0)),
            }),
            Some(0) => list.push(Asymptote {
                kind: AsymptoteKind::Horizontal,
                expr: line_answer(quotient.to_expr(var)),
            }),
            Some(1) => list.push(Asymptote {
                kind: AsymptoteKind::Oblique,
                expr: line_answer(quotient.to_expr(var)),
            }),
            _ => {}
        }
    }
    if super::functions_radical::scale(function, var).is_some() {
        list.push(Asymptote {
            kind: AsymptoteKind::Horizontal,
            expr: line_answer(Expr::int(0)),
        });
    }
    if form.is_none() {
        collect_power_poles(function, function, None, var, domain, &mut poles, &mut list)?;
    }
    collect_log_poles(function, var, domain, &mut poles, &mut list)?;
    list.sort();
    list.dedup();
    poles.sort();
    poles.dedup();
    Ok((list, poles))
}

fn collect_power_poles(
    expr: &Expr,
    function: &Expr,
    enclosing_mul: Option<&Expr>,
    var: &SymbolId,
    domain: &Domain,
    poles: &mut Vec<QuadSurd>,
    list: &mut Vec<Asymptote>,
) -> Result<(), Unsupported> {
    match expr {
        Expr::Pow(base, exponent) => {
            if is_negative_exponent(exponent) {
                for root in zeros(base, var)? {
                    if !verifier_constant_shape(&super::ode::substitute(function, var, &root))
                        || has_unreduced_log_at(function, var, &root)
                        || has_vanishing_factor(enclosing_mul.unwrap_or(function), var, &root)
                    {
                        continue;
                    }
                    if let Some(value) = QuadSurd::try_from_expr(&root).ok().flatten() {
                        poles.push(value);
                    }
                    if [true, false]
                        .into_iter()
                        .any(|side| domain_compatible_on_side(domain, var, &root, side))
                    {
                        list.push(vertical_asymptote(var, &root));
                    }
                }
            }
            collect_power_poles(base, function, None, var, domain, poles, list)?;
            if !base.free_symbols().contains(var) {
                collect_power_poles(exponent, function, None, var, domain, poles, list)?;
            }
        }
        Expr::Mul(args) => {
            for arg in args {
                collect_power_poles(arg, function, Some(expr), var, domain, poles, list)?;
            }
        }
        Expr::Func(_, args) | Expr::Add(args) | Expr::System(args) => {
            for arg in args {
                collect_power_poles(arg, function, None, var, domain, poles, list)?;
            }
        }
        Expr::Rel(_, left, right) => {
            collect_power_poles(left, function, None, var, domain, poles, list)?;
            collect_power_poles(right, function, None, var, domain, poles, list)?;
        }
        _ => {}
    }
    Ok(())
}

pub(super) fn const_interval(expr: &Expr, depth: usize) -> Option<(Rat, Rat)> {
    if depth > 64 {
        return None;
    }
    match expr {
        Expr::Int(v) => {
            let r = Rat::from_int(v.clone());
            Some((r.clone(), r))
        }
        Expr::Rat(r) => Some((r.clone(), r.clone())),
        Expr::Const(MathConst::Pi) => Some((
            Rat::from_i64(314_159)
                .checked_div(&Rat::from_i64(100_000))
                .ok()?,
            Rat::from_i64(314_160)
                .checked_div(&Rat::from_i64(100_000))
                .ok()?,
        )),
        Expr::Const(MathConst::E) => Some((
            Rat::from_i64(271_828)
                .checked_div(&Rat::from_i64(100_000))
                .ok()?,
            Rat::from_i64(271_829)
                .checked_div(&Rat::from_i64(100_000))
                .ok()?,
        )),
        Expr::Add(items) => {
            let (mut lo, mut hi) = (Rat::zero(), Rat::zero());
            for item in items {
                let (a, b) = const_interval(item, depth + 1)?;
                lo = lo.checked_add(&a).ok()?;
                hi = hi.checked_add(&b).ok()?;
            }
            Some((lo, hi))
        }
        Expr::Mul(items) => {
            let (mut lo, mut hi) = (Rat::one(), Rat::one());
            for item in items {
                let (a, b) = const_interval(item, depth + 1)?;
                let products = [
                    lo.checked_mul(&a).ok()?,
                    lo.checked_mul(&b).ok()?,
                    hi.checked_mul(&a).ok()?,
                    hi.checked_mul(&b).ok()?,
                ];
                lo = products.iter().min()?.clone();
                hi = products.iter().max()?.clone();
            }
            Some((lo, hi))
        }
        Expr::Pow(base, exp) => const_interval_pow(base, exp, depth + 1),
        _ => None,
    }
}

fn const_interval_pow(base: &Expr, exp: &Expr, depth: usize) -> Option<(Rat, Rat)> {
    let Expr::Int(power) = exp else {
        return None;
    };
    let k = i32::try_from(power.to_i64()?).ok()?;
    if k.unsigned_abs() > 16 {
        return None;
    }
    let (lo, hi) = const_interval(base, depth)?;
    if k == 0 {
        return (!lo.is_positive() && !hi.is_negative())
            .then_some(())
            .map_or(Some((Rat::one(), Rat::one())), |_| None);
    }
    if k < 0 && !lo.is_positive() && !hi.is_negative() {
        return None;
    }
    let a = lo.checked_pow(k).ok()?;
    let b = hi.checked_pow(k).ok()?;
    let (mut min_v, mut max_v) = if a <= b { (a, b) } else { (b, a) };
    if k > 0 && k % 2 == 0 && lo.is_negative() && hi.is_positive() {
        min_v = Rat::zero();
        max_v = max_v.max(Rat::zero());
    }
    Some((min_v, max_v))
}

fn has_unreduced_log_at(expr: &Expr, var: &SymbolId, point: &Expr) -> bool {
    match expr {
        Expr::Func(FuncKind::Ln | FuncKind::Log10, args) if args.len() == 1 => {
            !matches!(canon(&super::ode::substitute(&args[0], var, point)), Ok(v) if v == Expr::int(1))
        }
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            !matches!(canon(&super::ode::substitute(&args[0], var, point)), Ok(v) if v == Expr::int(1))
        }
        other => other.any_child(|child| has_unreduced_log_at(child, var, point)),
    }
}

pub(super) fn exact_sign_at(
    inner: &Expr,
    var: &SymbolId,
    point: &Expr,
) -> Option<core::cmp::Ordering> {
    if let Some(sign) = value_at(inner, var, point).and_then(|v| v.sign_real().ok()) {
        return Some(sign);
    }
    let sub = super::ode::substitute(inner, var, point);
    let (lo, hi) = const_interval(&sub, 0)?;
    if lo.is_positive() {
        Some(core::cmp::Ordering::Greater)
    } else if hi.is_negative() {
        Some(core::cmp::Ordering::Less)
    } else if lo.is_zero() && hi.is_zero() {
        Some(core::cmp::Ordering::Equal)
    } else {
        None
    }
}

fn has_vanishing_factor(function: &Expr, var: &SymbolId, point: &Expr) -> bool {
    let Expr::Mul(items) = function else {
        return false;
    };
    items.iter().any(|item| {
        !matches!(item, Expr::Pow(_, exp) if is_negative_exponent(exp))
            && exact_sign_at(item, var, point) == Some(core::cmp::Ordering::Equal)
    })
}

fn positive_odd_denom_exp(exponent: &Expr) -> bool {
    match exponent {
        Expr::Int(v) => v.is_positive(),
        Expr::Rat(r) => {
            r.is_positive()
                && r.denom()
                    .checked_rem_euclid(&crate::num::Int::from_i64(2))
                    .is_ok_and(|rem| !rem.is_zero())
        }
        _ => false,
    }
}

fn push_log_roots(
    arg: &Expr,
    base: Option<&Expr>,
    var: &SymbolId,
    domain: &Domain,
    poles: &mut Vec<QuadSurd>,
    list: &mut Vec<Asymptote>,
) -> Result<(), Unsupported> {
    use core::cmp::Ordering;
    for root in zeros(arg, var)? {
        if let Some(value) = QuadSurd::try_from_expr(&root).ok().flatten() {
            poles.push(value);
        }
        let base_ok = base.is_none_or(|b| {
            let shifted = Expr::add(vec![b.clone(), Expr::int(-1)]);
            exact_sign_at(b, var, &root) == Some(Ordering::Greater)
                && matches!(
                    exact_sign_at(&shifted, var, &root),
                    Some(Ordering::Greater | Ordering::Less)
                )
        });
        let side_ok = [true, false].into_iter().any(|side| {
            local_side_sign_engine(arg, var, &root, side) == Some(Ordering::Greater)
                && domain_compatible_on_side(domain, var, &root, side)
        });
        if base_ok && side_ok {
            list.push(vertical_asymptote(var, &root));
        }
    }
    Ok(())
}

fn collect_mul_log_poles(
    items: &[Expr],
    var: &SymbolId,
    domain: &Domain,
    poles: &mut Vec<QuadSurd>,
    list: &mut Vec<Asymptote>,
) -> Result<(), Unsupported> {
    for (idx, item) in items.iter().enumerate() {
        let mut sub_list = Vec::new();
        collect_log_poles(item, var, domain, poles, &mut sub_list)?;
        for asym in sub_list {
            let keep = match &asym.expr {
                Expr::Rel(RelOp::Eq, _, root) => items.iter().enumerate().all(|(j, other)| {
                    j == idx
                        || matches!(
                            exact_sign_at(other, var, root),
                            Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Less)
                        )
                }),
                _ => false,
            };
            if keep {
                list.push(asym);
            }
        }
    }
    Ok(())
}

fn collect_add_log_poles(
    items: &[Expr],
    var: &SymbolId,
    domain: &Domain,
    poles: &mut Vec<QuadSurd>,
    list: &mut Vec<Asymptote>,
) -> Result<(), Unsupported> {
    let mut per_term = Vec::with_capacity(items.len());
    for item in items {
        let mut sub = Vec::new();
        collect_log_poles(item, var, domain, poles, &mut sub)?;
        per_term.push(sub);
    }
    for (idx, sub) in per_term.iter().enumerate() {
        for asym in sub {
            let unique = !per_term
                .iter()
                .enumerate()
                .any(|(j, other)| j != idx && other.contains(asym));
            let finite_others = match &asym.expr {
                Expr::Rel(RelOp::Eq, _, root) => items
                    .iter()
                    .enumerate()
                    .all(|(j, other)| j == idx || exact_sign_at(other, var, root).is_some()),
                _ => false,
            };
            if unique && finite_others {
                list.push(asym.clone());
            }
        }
    }
    Ok(())
}

fn collect_log_poles(
    expr: &Expr,
    var: &SymbolId,
    domain: &Domain,
    poles: &mut Vec<QuadSurd>,
    list: &mut Vec<Asymptote>,
) -> Result<(), Unsupported> {
    match expr {
        Expr::Func(FuncKind::Ln | FuncKind::Log10, args) if args.len() == 1 => {
            push_log_roots(&args[0], None, var, domain, poles, list)?;
        }
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            push_log_roots(&args[0], Some(&args[1]), var, domain, poles, list)?;
        }
        Expr::Func(FuncKind::Abs | FuncKind::Sinh | FuncKind::Cosh, args) if args.len() == 1 => {
            collect_log_poles(&args[0], var, domain, poles, list)?;
        }
        Expr::Func(FuncKind::Root, args)
            if args.len() == 2
                && matches!(&args[0], Expr::Int(v) if v.to_i64().is_some_and(|d| d >= 3 && d % 2 != 0)) =>
        {
            collect_log_poles(&args[1], var, domain, poles, list)?;
        }
        Expr::Mul(items) => collect_mul_log_poles(items, var, domain, poles, list)?,
        Expr::Add(items) => collect_add_log_poles(items, var, domain, poles, list)?,
        Expr::Pow(base, exponent) if positive_odd_denom_exp(exponent) => {
            collect_log_poles(base, var, domain, poles, list)?;
        }
        _ => {}
    }
    Ok(())
}

pub(super) fn collect_breaks(
    expr: &Expr,
    var: &SymbolId,
    out: &mut Vec<QuadSurd>,
) -> Result<(), Unsupported> {
    match expr {
        Expr::Pow(base, exponent) => {
            if matches!(exponent.as_ref(), Expr::Int(value) if value.is_negative()) {
                push_roots(&zeros(base, var)?, out);
            }
            collect_breaks(base, var, out)?;
            collect_breaks(exponent, var, out)?;
        }
        Expr::Func(FuncKind::Sqrt | FuncKind::Ln | FuncKind::Log10, args) if args.len() == 1 => {
            push_roots(&zeros(&args[0], var)?, out);
            collect_breaks(&args[0], var, out)?;
        }
        Expr::Func(_, args) | Expr::Add(args) | Expr::Mul(args) | Expr::System(args) => {
            for arg in args {
                collect_breaks(arg, var, out)?;
            }
        }
        Expr::Rel(_, left, right) => {
            collect_breaks(left, var, out)?;
            collect_breaks(right, var, out)?;
        }
        _ => {}
    }
    Ok(())
}

fn push_roots(roots: &[Expr], out: &mut Vec<QuadSurd>) {
    for root in roots {
        if let Ok(Some(value)) = QuadSurd::try_from_expr(root) {
            out.push(value);
        }
    }
}

pub(super) fn feature_values(points: &[Expr]) -> Vec<QuadSurd> {
    let mut values = Vec::new();
    for point in points {
        if let Ok(Some(value)) = QuadSurd::try_from_expr(point) {
            values.push(value);
        }
    }
    values
}
