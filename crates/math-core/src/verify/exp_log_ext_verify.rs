//! Independent TCB verification for exponential-log cancellation (`b^{k + c*log_{b'}(u)}`)
//! and single log-atom substitutions (`E(log_B(f(x))) = 0`).
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MathConst, RelOp, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::domain_filter::rel_parts;
use super::exp_subst_common::opaque_diff_is_zero;
use super::exp_subst_eval::{
    const_base_primes, eval_const_exp_rat, rat_expr, rat_prime_vec, scale_vec, vec_ratio,
    vec_to_const_rat,
};
use super::obligations::VerificationContext;
use super::{domain_check, eval, exact_eval, rational_eval};

pub(super) fn log_parts(expr: &Expr) -> Option<(&Expr, Expr)> {
    match expr {
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => Some((&args[0], args[1].clone())),
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => Some((&args[0], Expr::int(10))),
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => {
            Some((&args[0], Expr::Const(MathConst::E)))
        }
        _ => None,
    }
}

pub(super) fn strip_var_power(expr: &Expr) -> (Expr, i64) {
    if let Expr::Pow(b, e) = expr
        && let Some(k) = eval_const_exp_rat(e, 0)
            .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
            .filter(|&k| (1..=4).contains(&k))
    {
        return (b.as_ref().clone(), k);
    }
    (expr.clone(), 1)
}

fn flatten_exp_terms(expr: &Expr, scale: &Rat, out: &mut Vec<(Rat, Expr)>) -> Option<()> {
    match expr {
        Expr::Add(xs) => xs.iter().try_for_each(|x| flatten_exp_terms(x, scale, out)),
        Expr::Mul(xs) => {
            let (mut coeff, mut add_node, mut rest) = (scale.clone(), None, Vec::new());
            for x in xs {
                if let Some(r) = eval_const_exp_rat(x, 0) {
                    coeff = coeff.checked_mul(&r).ok()?;
                } else if matches!(x, Expr::Add(_)) && add_node.is_none() {
                    add_node = Some(x);
                } else {
                    rest.push(x.clone());
                }
            }
            if let Some(a) = add_node
                && rest.is_empty()
            {
                return flatten_exp_terms(a, &coeff, out);
            }
            if rest.is_empty() {
                out.push((coeff, Expr::int(1)));
            } else if rest.len() == 1 {
                out.push((coeff, rest.remove(0)));
            } else {
                out.push((coeff, Expr::mul(rest)));
            }
            Some(())
        }
        _ => {
            if let Some(r) = eval_const_exp_rat(expr, 0) {
                out.push((scale.checked_mul(&r).ok()?, Expr::int(1)));
            } else {
                out.push((scale.clone(), expr.clone()));
            }
            Some(())
        }
    }
}

fn base_log_ratio_sym(
    outer_base: &Expr,
    log_base: &Expr,
    ctx: &VerificationContext<'_>,
) -> Option<Rat> {
    if outer_base.free_symbols().is_empty() && log_base.free_symbols().is_empty() {
        if matches!(outer_base, Expr::Const(MathConst::E))
            && matches!(log_base, Expr::Const(MathConst::E))
        {
            return Some(Rat::one());
        }
        let ob = const_base_primes(outer_base)?;
        let lb = const_base_primes(log_base)?;
        if ob.is_empty() || lb.is_empty() {
            return None;
        }
        let ratio = vec_ratio(&ob, &lb)?;
        return (!ratio.is_zero()).then_some(ratio);
    }
    let (v1, p1) = strip_var_power(outer_base);
    let (v2, p2) = strip_var_power(log_base);
    if !eval::eval_diff_is_zero(&v1, &v2) {
        return None;
    }
    domain_check::require_positive(ctx.active_domain, &v1).ok()?;
    let minus_one = Expr::add(vec![v1, Expr::int(-1)]);
    let has_nz = ctx.active_domain.constraints.iter().any(|c| {
        matches!(c, crate::ast::Constraint::NonZero(inner) if eval::equivalent(inner, &minus_one))
    });
    if !has_nz {
        return None;
    }
    Rat::new(Int::from_i64(p1), Int::from_i64(p2)).ok()
}

fn build_arg_power(arg: &Expr, exp: &Rat) -> Option<Expr> {
    let twice = exp.checked_mul(&Rat::from_i64(2)).ok()?;
    let k2 = twice
        .is_integer()
        .then(|| twice.numer().to_i64())
        .flatten()?;
    if !(-8..=8).contains(&k2) || k2 == 0 {
        return None;
    }
    if let Some(r) = eval_const_exp_rat(arg, 0) {
        if !r.is_positive() {
            return None;
        }
        if let Some(pv) = rat_prime_vec(&r)
            && let Some(sc) = scale_vec(&pv, exp)
            && let Some(val) = vec_to_const_rat(&sc)
        {
            return Some(rat_expr(&val));
        }
    }
    if k2 % 2 == 0 {
        let k = k2 / 2;
        return Some(if k == 1 {
            arg.clone()
        } else {
            Expr::pow(arg.clone(), Expr::int(k))
        });
    }
    let sqrt_arg = Expr::func(FuncKind::Sqrt, vec![arg.clone()]);
    if k2 == 1 {
        Some(sqrt_arg)
    } else if k2 == -1 {
        Some(Expr::pow(sqrt_arg, Expr::int(-1)))
    } else {
        Some(Expr::pow(sqrt_arg, Expr::int(k2)))
    }
}

fn rewrite_exp_log_tcb(
    expr: &Expr,
    ctx: &VerificationContext<'_>,
    changed: &mut bool,
) -> Option<Expr> {
    match expr {
        Expr::Pow(base, exp) => {
            let nb = rewrite_exp_log_tcb(base, ctx, changed)?;
            let ne = rewrite_exp_log_tcb(exp, ctx, changed)?;
            if let Some(simplified) = simplify_pow_tcb(&nb, &ne, ctx) {
                *changed = true;
                return Some(simplified);
            }
            Some(Expr::pow(nb, ne))
        }
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|x| rewrite_exp_log_tcb(x, ctx, changed))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|x| rewrite_exp_log_tcb(x, ctx, changed))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Func(k, xs) => Some(Expr::func(
            *k,
            xs.iter()
                .map(|x| rewrite_exp_log_tcb(x, ctx, changed))
                .collect::<Option<Vec<_>>>()?,
        )),
        _ => Some(expr.clone()),
    }
}

fn simplify_pow_tcb(base: &Expr, exp: &Expr, ctx: &VerificationContext<'_>) -> Option<Expr> {
    let mut terms = Vec::new();
    flatten_exp_terms(exp, &Rat::one(), &mut terms)?;
    let (mut factors, mut rem_terms, mut const_exp, mut did_cancel) =
        (Vec::new(), Vec::new(), Rat::zero(), false);
    for (c, item) in terms {
        if item == Expr::int(1) {
            const_exp = const_exp.checked_add(&c).ok()?;
            continue;
        }
        if let Some((arg, log_base)) = log_parts(&item)
            && let Some(ratio) = base_log_ratio_sym(base, &log_base, ctx)
        {
            if arg.free_symbols().is_empty() {
                let r = eval_const_exp_rat(arg, 0)?;
                if !r.is_positive() {
                    return None;
                }
            } else {
                domain_check::require_positive(ctx.active_domain, arg).ok()?;
            }
            let eff = c.checked_mul(&ratio).ok()?;
            factors.push(build_arg_power(arg, &eff)?);
            did_cancel = true;
            continue;
        }
        rem_terms.push(if c.is_one() {
            item
        } else {
            Expr::mul(vec![rat_expr(&c), item])
        });
    }
    if !did_cancel {
        return None;
    }
    if !const_exp.is_zero() {
        if base.free_symbols().is_empty()
            && let Some(bp) = const_base_primes(base)
            && let Some(sc) = scale_vec(&bp, &const_exp)
            && let Some(val) = vec_to_const_rat(&sc)
        {
            factors.push(rat_expr(&val));
        } else {
            rem_terms.push(rat_expr(&const_exp));
        }
    }
    if !rem_terms.is_empty() {
        let rem = if rem_terms.len() == 1 {
            rem_terms.remove(0)
        } else {
            Expr::add(rem_terms)
        };
        factors.push(Expr::pow(base.clone(), rem));
    }
    Some(match factors.len() {
        0 => Expr::int(1),
        1 => factors.remove(0),
        _ => Expr::mul(factors),
    })
}

fn abstract_exp_atoms(expr: &Expr, atoms: &mut Vec<Expr>) -> Expr {
    match expr {
        Expr::Pow(b, e) if !e.free_symbols().is_empty() => {
            if let Some(idx) = atoms.iter().position(|prev| {
                let Expr::Pow(pb, pe) = prev else {
                    return false;
                };
                eval::eval_diff_is_zero(pb, b) && eval::eval_diff_is_zero(pe, e)
            }) {
                return Expr::Symbol(SymbolId::new(format!("#exp_pow_{idx}")));
            }
            let idx = atoms.len();
            atoms.push(expr.clone());
            Expr::Symbol(SymbolId::new(format!("#exp_pow_{idx}")))
        }
        Expr::Func(_, _) => {
            if let Some(idx) = atoms.iter().position(|prev| prev == expr) {
                return Expr::Symbol(SymbolId::new(format!("#exp_pow_{idx}")));
            }
            let idx = atoms.len();
            atoms.push(expr.clone());
            Expr::Symbol(SymbolId::new(format!("#exp_pow_{idx}")))
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| abstract_exp_atoms(x, atoms)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| abstract_exp_atoms(x, atoms)).collect()),
        Expr::Pow(b, e) => Expr::pow(abstract_exp_atoms(b, atoms), abstract_exp_atoms(e, atoms)),
        _ => expr.clone(),
    }
}

fn exp_expr_equiv(a: &Expr, b: &Expr) -> bool {
    if opaque_diff_is_zero(a, b) || super::chain_equiv::chain_equiv(a, b) {
        return true;
    }
    let mut atoms = Vec::new();
    let aa = abstract_exp_atoms(a, &mut atoms);
    let ba = abstract_exp_atoms(b, &mut atoms);
    !atoms.is_empty() && eval::eval_diff_is_zero(&aa, &ba)
}

/// Independently verifies an `exp_log_cancel` step (`ApplyInjective::ExpSameBase`).
pub(crate) fn check_exp_log_cancel_step(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<VerifyFailure> {
    let Some((RelOp::Eq, bl, br)) = rel_parts(&step.before) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let Some((RelOp::Eq, al, ar)) = rel_parts(&step.after) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let mut changed = false;
    let (Some(el), Some(er)) = (
        rewrite_exp_log_tcb(bl, ctx, &mut changed),
        rewrite_exp_log_tcb(br, ctx, &mut changed),
    ) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    if !changed {
        return Some(VerifyFailure::NonZeroResidual);
    }
    let ok = (exp_expr_equiv(&el, al) && exp_expr_equiv(&er, ar))
        || (exp_expr_equiv(&el, ar) && exp_expr_equiv(&er, al));
    (!ok).then_some(VerifyFailure::NonZeroResidual)
}

fn eval_const_exp_log(expr: &Expr, depth: usize) -> Option<QuadSurd> {
    if depth > 24 {
        return None;
    }
    if let Some(v) = exact_eval::constant_expr_value(expr) {
        return Some(v);
    }
    if let Some((arg, base)) = log_parts(expr) {
        let av = eval_const_exp_log(arg, depth + 1)?;
        let bv = eval_const_exp_log(&base, depth + 1)?;
        if av.sign_real().ok() != Some(Ordering::Greater)
            || bv.sign_real().ok() != Some(Ordering::Greater)
            || bv == eval::one_surd()
        {
            return None;
        }
        return exact_eval::log_value(&av, &bv);
    }
    match expr {
        Expr::Add(xs) => {
            let mut acc = QuadSurd::from_rat(&Rat::zero());
            for x in xs {
                acc = acc.checked_add(&eval_const_exp_log(x, depth + 1)?).ok()?;
            }
            Some(acc)
        }
        Expr::Mul(xs) => {
            let mut acc = QuadSurd::from_rat(&Rat::one());
            for x in xs {
                acc = acc.checked_mul(&eval_const_exp_log(x, depth + 1)?).ok()?;
            }
            Some(acc)
        }
        Expr::Pow(base, exp) => {
            let bv = eval_const_exp_log(base, depth + 1)?;
            if let Some(ev) = eval_const_exp_log(exp, depth + 1) {
                return eval_surd_pow(&bv, &ev);
            }
            eval_const_pow_with_logs(&bv, exp, depth + 1)
        }
        _ => None,
    }
}

fn eval_surd_pow(base: &QuadSurd, exp: &QuadSurd) -> Option<QuadSurd> {
    if !exp.b().is_zero() {
        return None;
    }
    let e = exp.a();
    if e.is_integer() {
        let k = i32::try_from(e.numer().to_i64()?).ok()?;
        if !(-8..=8).contains(&k) {
            return None;
        }
        let mag = base.checked_pow(k.unsigned_abs()).ok()?;
        return if k < 0 {
            QuadSurd::from_rat(&Rat::one()).checked_div(&mag).ok()
        } else {
            Some(mag)
        };
    }
    let twice = e.checked_mul(&Rat::from_i64(2)).ok()?;
    let k2 = twice
        .is_integer()
        .then(|| twice.numer().to_i64())
        .flatten()?;
    if !(-8..=8).contains(&k2) {
        return None;
    }
    let root = rational_eval::sqrt_value(base)?;
    eval_surd_pow(&root, &QuadSurd::from_rat(&Rat::from_i64(k2)))
}

fn eval_const_pow_with_logs(base: &QuadSurd, exp: &Expr, depth: usize) -> Option<QuadSurd> {
    if base.sign_real().ok() != Some(Ordering::Greater) || *base == eval::one_surd() {
        return None;
    }
    let mut terms = Vec::new();
    flatten_exp_terms(exp, &Rat::one(), &mut terms)?;
    let mut acc = QuadSurd::from_rat(&Rat::one());
    for (c, item) in terms {
        if item == Expr::int(1) {
            acc = acc
                .checked_mul(&eval_surd_pow(base, &QuadSurd::from_rat(&c))?)
                .ok()?;
            continue;
        }
        if let Some((arg, log_base)) = log_parts(&item) {
            let av = eval_const_exp_log(arg, depth + 1)?;
            let lbv = eval_const_exp_log(&log_base, depth + 1)?;
            if av.sign_real().ok() != Some(Ordering::Greater)
                || lbv.sign_real().ok() != Some(Ordering::Greater)
                || lbv == eval::one_surd()
            {
                return None;
            }
            if let Some(ratio) = surd_log_ratio(base, &lbv) {
                let eff = c.checked_mul(&ratio).ok()?;
                acc = acc
                    .checked_mul(&eval_surd_pow(&av, &QuadSurd::from_rat(&eff))?)
                    .ok()?;
                continue;
            }
        }
        let iv = eval_const_exp_log(&item, depth + 1)?;
        let prod = iv.checked_mul(&QuadSurd::from_rat(&c)).ok()?;
        acc = acc.checked_mul(&eval_surd_pow(base, &prod)?).ok()?;
    }
    Some(acc)
}

fn surd_log_ratio(outer: &QuadSurd, inner: &QuadSurd) -> Option<Rat> {
    if outer == inner {
        return Some(Rat::one());
    }
    if let Some(v) = exact_eval::log_value(outer, inner)
        && v.b().is_zero()
    {
        return Some(v.a().clone());
    }
    if outer.checked_pow(2).ok()? == *inner {
        return Rat::new(Int::one(), Int::from_i64(2)).ok();
    }
    if inner.checked_pow(2).ok()? == *outer {
        return Some(Rat::from_i64(2));
    }
    None
}

/// Proves a substituted constant exponential-log equality holds (`left == right`).
pub(crate) fn substituted_exp_log_zero(left: &Expr, right: &Expr) -> bool {
    let (Some(lv), Some(rv)) = (eval_const_exp_log(left, 0), eval_const_exp_log(right, 0)) else {
        return false;
    };
    lv == rv
}

/// Proves a substituted constant exponential-log equality fails (`left != right`).
pub(crate) fn substituted_exp_log_nonzero(left: &Expr, right: &Expr) -> bool {
    let (Some(lv), Some(rv)) = (eval_const_exp_log(left, 0), eval_const_exp_log(right, 0)) else {
        return false;
    };
    lv != rv
}
