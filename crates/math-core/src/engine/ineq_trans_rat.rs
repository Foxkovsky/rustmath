//! Rational-argument logarithmic, log-sum, common-base exponential product,
//! and exp-factored polynomial inequality solvers.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Constraint, Expr, FuncKind, MathConst, RelOp, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::rational::{RationalForm, extract_rational};

use super::exp_common_base::push_denom_guards;
use super::ineq_extra::{
    finish, flip_op, holds, intervals_from_checks, relation, roots_of, sorted_roots,
};
use super::ineq_trans::base_order;
use super::kernels::KernelOutcome;
use super::poly_extract::{num_error, rat_expr};
use super::transcendental_eq::is_valid_base;

/// Dispatches non-polynomial logarithmic arguments (`|p(x)|` or rational `P(x)/Q(x)`).
#[allow(clippy::too_many_arguments)]
pub(super) fn non_poly_log_ineq(
    current: &Expr,
    problem: &Expr,
    op: RelOp,
    original_op: RelOp,
    argument: &Expr,
    base: &Expr,
    constant: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if let Expr::Func(FuncKind::Abs, args) = argument
        && let [inner] = args.as_slice()
    {
        return super::ineq_trans_cmp::abs_log_ineq(
            current,
            problem,
            op,
            original_op,
            inner,
            base,
            constant,
            var,
        );
    }
    rational_log_ineq(
        current,
        problem,
        op,
        original_op,
        argument,
        base,
        constant,
        var,
    )
}

/// Solves `log_b(P(x)/Q(x)) op k` when `b^k` is a positive rational constant.
#[allow(clippy::too_many_arguments)]
fn rational_log_ineq(
    current: &Expr,
    problem: &Expr,
    op: RelOp,
    original_op: RelOp,
    argument: &Expr,
    base: &Expr,
    constant: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(form) = extract_rational(argument, var)? else {
        return Ok(None);
    };
    let Some(bound) = QuadSurd::try_from_expr(&canon(&Expr::pow(base.clone(), constant.clone()))?)?
    else {
        return Ok(None);
    };
    let Some(order) = bound
        .b()
        .is_zero()
        .then(|| base_order(base))
        .transpose()?
        .flatten()
    else {
        return Ok(None);
    };
    let effective = if order == Ordering::Greater {
        op
    } else {
        flip_op(op)
    };
    let shifted = Expr::add(vec![
        argument.clone(),
        Expr::mul(vec![Expr::int(-1), bound.to_expr()]),
    ]);
    let Some(shift_form) = extract_rational(&shifted, var)? else {
        return Ok(None);
    };
    let mut crit = roots_of(&form.numer)?;
    crit.extend(roots_of(&form.denom)?);
    crit.extend(roots_of(&shift_form.numer)?);
    let critical = sorted_roots(crit)?;
    let check = |pt: &QuadSurd| -> Result<bool, Unsupported> {
        let Some(val) = eval_rat(&form, pt)? else {
            return Ok(false);
        };
        Ok(val.sign_real()? == Ordering::Greater
            && holds(effective, val.checked_sub(&bound)?.sign_real()?))
    };
    let intervals = intervals_from_checks(&critical, check, check)?;
    let mut guards = vec![Constraint::positive(argument.clone())];
    push_denom_guards(&form, var, &mut guards);
    let chart_points = super::m2_sign_chart::points_of(critical);
    let result = finish(current, var, intervals, guards.clone())?;
    super::m2_sign_chart::attach(result, problem, var, original_op, chart_points, &guards)
}

/// Solves `log_b(R1(x)) op log_b(R2(x))` for rational `R1, R2`.
pub(super) fn rational_same_base_log(
    current: &Expr,
    problem: &Expr,
    op: RelOp,
    left_arg: &Expr,
    right_arg: &Expr,
    base: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((original_op, _, _)) = relation(problem) else {
        return Ok(None);
    };
    if !is_valid_base(base) {
        return Ok(None);
    }
    let (Some(fl), Some(fr)) = (
        extract_rational(left_arg, var)?,
        extract_rational(right_arg, var)?,
    ) else {
        return Ok(None);
    };
    let Some(order) = base_order(base)? else {
        return Ok(None);
    };
    let diff = Expr::add(vec![
        left_arg.clone(),
        Expr::mul(vec![Expr::int(-1), right_arg.clone()]),
    ]);
    let Some(fd) = extract_rational(&diff, var)? else {
        return Ok(None);
    };
    let mut crit = roots_of(&fl.numer)?;
    crit.extend(roots_of(&fl.denom)?);
    crit.extend(roots_of(&fr.numer)?);
    crit.extend(roots_of(&fr.denom)?);
    crit.extend(roots_of(&fd.numer)?);
    let critical = sorted_roots(crit)?;
    let effective = if order == Ordering::Greater {
        op
    } else {
        flip_op(op)
    };
    let check = |pt: &QuadSurd| -> Result<bool, Unsupported> {
        let (Some(vl), Some(vr)) = (eval_rat(&fl, pt)?, eval_rat(&fr, pt)?) else {
            return Ok(false);
        };
        if vl.sign_real()? != Ordering::Greater || vr.sign_real()? != Ordering::Greater {
            return Ok(false);
        }
        Ok(holds(effective, vl.checked_sub(&vr)?.sign_real()?))
    };
    let intervals = intervals_from_checks(&critical, check, check)?;
    let mut guards = vec![
        Constraint::positive(left_arg.clone()),
        Constraint::positive(right_arg.clone()),
    ];
    push_denom_guards(&fl, var, &mut guards);
    push_denom_guards(&fr, var, &mut guards);
    let chart_points = super::m2_sign_chart::points_of(critical);
    let result = finish(current, var, intervals, guards.clone())?;
    super::m2_sign_chart::attach(result, problem, var, original_op, chart_points, &guards)
}

/// Solves `sum_{i} s_i * log_b(A_i(x)) op k` (same base `b`, `s_i in {+1, -1}`, rational `A_i`).
pub(super) fn log_sum_ineq(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((op, left, right)) = relation(problem) else {
        return Ok(None);
    };
    let mut signed = Vec::new();
    flatten_signed(left, 1, &mut signed);
    flatten_signed(right, -1, &mut signed);
    let Some((base, pos_args, neg_args, const_rhs)) = parse_log_sum(&signed)? else {
        return Ok(None);
    };
    if pos_args.len() + neg_args.len() < 2 {
        return Ok(None);
    }
    let Some(order) = base_order(&base)? else {
        return Ok(None);
    };
    let Some(bound) = log_sum_bound(&base, &const_rhs)? else {
        return Ok(None);
    };
    let Some(pos_forms) = parse_rat_list(&pos_args, var)? else {
        return Ok(None);
    };
    let Some(neg_forms) = parse_rat_list(&neg_args, var)? else {
        return Ok(None);
    };
    let diff = Expr::add(vec![
        prod_expr(&pos_args),
        Expr::mul(vec![Expr::int(-1), bound.to_expr(), prod_expr(&neg_args)]),
    ]);
    let Some(diff_form) = extract_rational(&diff, var)? else {
        return Ok(None);
    };
    let critical = log_sum_critical(&diff_form, &pos_forms, &neg_forms)?;
    let effective = if order == Ordering::Greater {
        op
    } else {
        flip_op(op)
    };
    let check = |pt: &QuadSurd| eval_log_sum_point(&pos_forms, &neg_forms, &bound, effective, pt);
    let intervals = intervals_from_checks(&critical, check, check)?;
    let guards = log_sum_guards(&pos_args, &pos_forms, &neg_args, &neg_forms, var);
    let chart_points = super::m2_sign_chart::points_of(critical);
    let result = finish(current, var, intervals, guards.clone())?;
    super::m2_sign_chart::attach(result, problem, var, op, chart_points, &guards)
}

fn log_sum_critical(
    diff: &RationalForm,
    pos: &[RationalForm],
    neg: &[RationalForm],
) -> Result<Vec<QuadSurd>, Unsupported> {
    let mut crit = roots_of(&diff.numer)?;
    crit.extend(roots_of(&diff.denom)?);
    for f in pos.iter().chain(neg.iter()) {
        crit.extend(roots_of(&f.numer)?);
        crit.extend(roots_of(&f.denom)?);
    }
    sorted_roots(crit)
}

fn eval_log_sum_point(
    pos: &[RationalForm],
    neg: &[RationalForm],
    bound: &QuadSurd,
    effective: RelOp,
    pt: &QuadSurd,
) -> Result<bool, Unsupported> {
    let mut num = QuadSurd::from_rat(&Rat::one());
    for f in pos {
        let Some(v) = eval_rat(f, pt)? else {
            return Ok(false);
        };
        if v.sign_real()? != Ordering::Greater {
            return Ok(false);
        }
        num = num.checked_mul(&v)?;
    }
    let mut den = bound.clone();
    for f in neg {
        let Some(v) = eval_rat(f, pt)? else {
            return Ok(false);
        };
        if v.sign_real()? != Ordering::Greater {
            return Ok(false);
        }
        den = den.checked_mul(&v)?;
    }
    Ok(holds(effective, num.checked_sub(&den)?.sign_real()?))
}

fn log_sum_guards(
    pos_args: &[Expr],
    pos_forms: &[RationalForm],
    neg_args: &[Expr],
    neg_forms: &[RationalForm],
    var: &SymbolId,
) -> Vec<Constraint> {
    let mut guards = Vec::new();
    for (arg, form) in pos_args
        .iter()
        .zip(pos_forms)
        .chain(neg_args.iter().zip(neg_forms))
    {
        guards.push(Constraint::positive(arg.clone()));
        push_denom_guards(form, var, &mut guards);
    }
    guards
}

fn eval_rat(form: &RationalForm, pt: &QuadSurd) -> Result<Option<QuadSurd>, Unsupported> {
    let d = form.denom.eval_surd(pt)?;
    if d.is_zero() {
        return Ok(None);
    }
    Ok(Some(form.numer.eval_surd(pt)?.checked_div(&d)?))
}

type LogSumParts = (Expr, Vec<Expr>, Vec<Expr>, Rat);

fn parse_log_sum(terms: &[(i8, &Expr)]) -> Result<Option<LogSumParts>, Unsupported> {
    let (mut base, mut pos, mut neg, mut const_rhs) = (None, Vec::new(), Vec::new(), Rat::zero());
    for &(sign, term) in terms {
        if term.free_symbols().is_empty() {
            let Some(r) = crate::canon::eval::as_rat(&canon(term)?) else {
                return Ok(None);
            };
            let s = if sign > 0 { r.neg_val() } else { r };
            const_rhs = const_rhs.checked_add(&s).map_err(num_error)?;
            continue;
        }
        let Some((coeff, arg, b)) = unit_log_term(term) else {
            return Ok(None);
        };
        if !is_valid_base(&b) {
            return Ok(None);
        }
        let eff = sign * coeff;
        if let Some(ref existing) = base {
            if canon(existing)? != canon(&b)? {
                return Ok(None);
            }
        } else {
            base = Some(b);
        }
        if eff > 0 {
            pos.push(arg);
        } else {
            neg.push(arg);
        }
    }
    Ok(base.map(|b| (b, pos, neg, const_rhs)))
}

fn unit_log_term(expr: &Expr) -> Option<(i8, Expr, Expr)> {
    if let Some((a, b)) = log_node(expr) {
        return Some((1, a, b));
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let [first, second] = items.as_slice() else {
        return None;
    };
    if matches!(first, Expr::Int(v) if v.to_i64() == Some(-1))
        && let Some((a, b)) = log_node(second)
    {
        return Some((-1, a, b));
    }
    None
}

fn log_node(expr: &Expr) -> Option<(Expr, Expr)> {
    match expr {
        Expr::Func(FuncKind::Ln, a) if a.len() == 1 => {
            Some((a[0].clone(), Expr::Const(MathConst::E)))
        }
        Expr::Func(FuncKind::Log10, a) if a.len() == 1 => Some((a[0].clone(), Expr::int(10))),
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => Some((a[0].clone(), a[1].clone())),
        _ => None,
    }
}

fn log_sum_bound(base: &Expr, exp: &Rat) -> Result<Option<QuadSurd>, Unsupported> {
    if exp.is_zero() {
        return Ok(Some(QuadSurd::from_rat(&Rat::one())));
    }
    let val = canon(&Expr::pow(base.clone(), rat_expr(exp)))?;
    let Some(surd) = QuadSurd::try_from_expr(&val)? else {
        return Ok(None);
    };
    Ok(surd.b().is_zero().then_some(surd))
}

fn parse_rat_list(
    exprs: &[Expr],
    var: &SymbolId,
) -> Result<Option<Vec<RationalForm>>, Unsupported> {
    let mut out = Vec::with_capacity(exprs.len());
    for e in exprs {
        let Some(f) = extract_rational(e, var)? else {
            return Ok(None);
        };
        out.push(f);
    }
    Ok(Some(out))
}

fn prod_expr(exprs: &[Expr]) -> Expr {
    match exprs.len() {
        0 => Expr::int(1),
        1 => exprs[0].clone(),
        _ => Expr::mul(exprs.to_vec()),
    }
}

fn flatten_signed<'a>(expr: &'a Expr, sign: i8, out: &mut Vec<(i8, &'a Expr)>) {
    match expr {
        Expr::Add(items) => items.iter().for_each(|i| flatten_signed(i, sign, out)),
        other => out.push((sign, other)),
    }
}
