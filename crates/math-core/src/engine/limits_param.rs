#![forbid(unsafe_code)]
//! Symbolic finite L'Hôpital solver for parametric and shifted-trig limits.

use crate::ast::{
    Answer, Constraint, Expr, FuncKind, IndeterminateForm, LimitStepKind, Obligation, StepDetail,
    StepKind, SymbolId, Unsupported,
};
use crate::canon::eval::as_rat;
use crate::canon::{canon, canon_expand};
use crate::num::{Int, Rat};

use super::deriv_rules;
use super::kernels::{KernelOutcome, KernelStep};
use super::limits::MAX_LHOPITAL_STEPS;
use super::limits_helpers::{self, LimitData};
use super::limits_nested_rad::{form_detail, limit_expr};
use super::limits_param_eval::{
    collect_exp_base_guards, collect_expr_guards, collect_nonzero_guards, contains_nonsmooth,
    dedup_guards, eval_sym_at, is_literal_zero, is_sym_zero, is_zero_at,
};
use super::m3_limit_forms::{ratio, split_quotient_factors};
use super::steps_m3_calc;

/// Solves finite parametric, radical-quotient, and shifted-trig limits by symbolic L'Hôpital.
pub(super) fn solve_param_lhopital(
    current: &Expr,
    data: &LimitData,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if data.point.is_pos_infinity()
        || data.point.is_neg_infinity()
        || contains_nonsmooth(&data.body, 0)
    {
        return Ok(None);
    }
    let mut transforms = Vec::new();
    let (body, before) = prepare_quotient(current, data, &mut transforms)?;
    let (numer, denom) = split_quotient_factors(&body);
    if !is_zero_at(&numer, &data.var, &data.point) || !is_zero_at(&denom, &data.var, &data.point) {
        return Ok(None);
    }
    let mut guards = Vec::new();
    collect_exp_base_guards(&body, &data.var, &data.point, &mut guards, 0);
    run_lhopital_loop(data, numer, denom, before, transforms, guards)
}

fn prepare_quotient(
    current: &Expr,
    data: &LimitData,
    transforms: &mut Vec<KernelStep>,
) -> Result<(Expr, Expr), Unsupported> {
    if let Some(rewritten) = rewrite_zero_times_inf(&data.body, &data.var, &data.point)? {
        let next = limit_expr(rewritten.clone(), data);
        transforms.push(transform_step(
            next.clone(),
            LimitStepKind::Algebraic,
            "limit_algebraic",
            Some(form_detail(
                IndeterminateForm::ZeroTimesInfinity,
                current,
                &data.var,
            )),
        ));
        return Ok((rewritten, next));
    }
    Ok((data.body.clone(), current.clone()))
}

fn run_lhopital_loop(
    data: &LimitData,
    mut numer: Expr,
    mut denom: Expr,
    mut before: Expr,
    mut transforms: Vec<KernelStep>,
    mut guards: Vec<Constraint>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    for round in 0..MAX_LHOPITAL_STEPS {
        let (top_raw, _) = deriv_rules::differentiate(&numer, &data.var)?;
        let (bot_raw, _) = deriv_rules::differentiate(&denom, &data.var)?;
        let (top, bot) = (canon(&top_raw)?, canon(&bot_raw)?);
        if is_literal_zero(&bot) {
            return Ok(None);
        }
        let quotient = canon(&ratio(top.clone(), bot.clone()))?;
        let next = limit_expr(quotient.clone(), data);
        let detail =
            (round == 0).then(|| form_detail(IndeterminateForm::ZeroOverZero, &before, &data.var));
        transforms.push(transform_step(
            next.clone(),
            LimitStepKind::LHopital,
            "limit_lhopital",
            detail,
        ));
        let (q_num, q_den) = split_quotient_factors(&quotient);
        let (Some(top_at), Some(bot_at)) = (
            eval_sym_at(&q_num, &data.var, &data.point)?,
            eval_sym_at(&q_den, &data.var, &data.point)?,
        ) else {
            return Ok(None);
        };
        if is_sym_zero(&top_at) && is_sym_zero(&bot_at) {
            (numer, denom) = (q_num, q_den);
            before = next;
            continue;
        }
        if is_sym_zero(&bot_at) {
            return Ok(None);
        }
        collect_nonzero_guards(&bot_at, &data.var, &mut guards, 0);
        collect_expr_guards(&top_at, &data.var, &mut guards, 0);
        collect_expr_guards(&bot_at, &data.var, &mut guards, 0);
        let value = simplify_quotient(&top_at, &bot_at)?;
        let args =
            steps_m3_calc::limit_shapes("limit_lhopital", &data.body, &data.var, &data.point);
        return Ok(Some(build_outcome(transforms, value, guards, args)));
    }
    Ok(None)
}

fn build_outcome(
    mut transforms: Vec<KernelStep>,
    value: Expr,
    guards: Vec<Constraint>,
    args: Vec<Expr>,
) -> KernelOutcome {
    let mut final_step = KernelStep {
        after: value.clone(),
        obligation: Obligation::LimitCheck,
        args: Vec::new(),
        kind: StepKind::Conclusion,
        rule: Some("limit_direct"),
        detail: None,
        substeps: Vec::new(),
    };
    if let Some(first) = transforms.first_mut() {
        first.args = args;
    } else {
        final_step.args = args;
    }
    let mut iter = transforms.into_iter();
    let (step, extra_steps) = match iter.next() {
        Some(first) => (
            first,
            iter.chain(std::iter::once(final_step))
                .map(|s| (None, s))
                .collect(),
        ),
        None => (final_step, Vec::new()),
    };
    KernelOutcome {
        step,
        answer: Some(Answer::Expr(value)),
        guards: dedup_guards(guards),
        extra_steps,
    }
}

fn rewrite_zero_times_inf(
    body: &Expr,
    var: &SymbolId,
    point: &Expr,
) -> Result<Option<Expr>, Unsupported> {
    let Expr::Mul(items) = body else {
        return Ok(None);
    };
    let mut changed = false;
    let mut out = Vec::with_capacity(items.len() + 1);
    for item in items {
        match item {
            Expr::Func(FuncKind::Tan, args) if args.len() == 1 => {
                let c = Expr::func(FuncKind::Cos, vec![args[0].clone()]);
                if is_zero_at(&c, var, point) {
                    changed = true;
                    out.push(Expr::func(FuncKind::Sin, vec![args[0].clone()]));
                    out.push(Expr::pow(c, Expr::int(-1)));
                    continue;
                }
            }
            Expr::Func(FuncKind::Cot, args) if args.len() == 1 => {
                let s = Expr::func(FuncKind::Sin, vec![args[0].clone()]);
                if is_zero_at(&s, var, point) {
                    changed = true;
                    out.push(Expr::func(FuncKind::Cos, vec![args[0].clone()]));
                    out.push(Expr::pow(s, Expr::int(-1)));
                    continue;
                }
            }
            _ => {}
        }
        out.push(item.clone());
    }
    if !changed {
        return Ok(None);
    }
    canon(&Expr::mul(out)).map(Some)
}

fn simplify_quotient(top: &Expr, bot: &Expr) -> Result<Expr, Unsupported> {
    let top_clean = canon_expand(top).unwrap_or_else(|_| top.clone());
    let raw = canon(&ratio(top_clean, bot.clone()))?;
    canon(&combine_numeric_base_powers(&raw))
}

fn combine_numeric_base_powers(expr: &Expr) -> Expr {
    let Expr::Mul(items) = expr else {
        return expr.clone();
    };
    let (mut coeff, mut bases, mut others) =
        (Rat::one(), std::collections::BTreeMap::new(), Vec::new());
    for item in items {
        if let Some(r) = as_rat(item)
            && let Ok(next) = coeff.checked_mul(&r)
        {
            coeff = next;
        } else if let Some((b, exp)) = pos_int_base_power(item) {
            let entry = bases.entry(b).or_insert_with(Rat::zero);
            if let Ok(sum) = entry.checked_add(&exp) {
                *entry = sum;
            } else {
                others.push(item.clone());
            }
        } else {
            others.push(item.clone());
        }
    }
    let mut out = Vec::new();
    for (b, exp) in bases {
        let Some(rem) = extract_int_power(&b, exp, &mut coeff) else {
            continue;
        };
        if rem == Rat::new(Int::one(), Int::from_i64(2)).unwrap_or_else(|_| Rat::zero()) {
            out.push(Expr::func(FuncKind::Sqrt, vec![Expr::Int(b)]));
        } else {
            out.push(Expr::pow(Expr::Int(b), limits_helpers::rat_expr(&rem)));
        }
    }
    if !coeff.is_one() || (out.is_empty() && others.is_empty()) {
        out.insert(0, limits_helpers::rat_expr(&coeff));
    }
    out.extend(others);
    match out.len() {
        0 => Expr::int(1),
        1 => out.remove(0),
        _ => Expr::mul(out),
    }
}

fn extract_int_power(b: &Int, exp: Rat, coeff: &mut Rat) -> Option<Rat> {
    if exp.is_zero() {
        return None;
    }
    let rem = if let Ok(q) = exp.numer().checked_div_euclid(&exp.denom())
        && !q.is_zero()
        && let Some(p) = q.to_i64().and_then(|v| i32::try_from(v).ok())
        && let Ok(pow_r) = Rat::from_int(b.clone()).checked_pow(p)
        && let Ok(next_c) = coeff.checked_mul(&pow_r)
        && let Ok(frac) = exp.checked_sub(&Rat::from_int(q))
    {
        *coeff = next_c;
        frac
    } else {
        exp
    };
    (!rem.is_zero()).then_some(rem)
}

fn pos_int_base_power(expr: &Expr) -> Option<(Int, Rat)> {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let Expr::Int(n) = &args[0] else {
                return None;
            };
            n.is_positive()
                .then(|| (n.clone(), Rat::new(Int::one(), Int::from_i64(2)).ok()))
                .and_then(|(n, r)| Some((n, r?)))
        }
        Expr::Pow(base, exp) => {
            let Expr::Int(n) = base.as_ref() else {
                return None;
            };
            let r = as_rat(exp)?;
            n.is_positive().then(|| (n.clone(), r))
        }
        _ => None,
    }
}

fn transform_step(
    after: Expr,
    kind: LimitStepKind,
    rule: &'static str,
    detail: Option<StepDetail>,
) -> KernelStep {
    KernelStep {
        after,
        obligation: Obligation::LimitStep { kind },
        args: Vec::new(),
        kind: StepKind::Transform,
        rule: Some(rule),
        detail,
        substeps: Vec::new(),
    }
}
