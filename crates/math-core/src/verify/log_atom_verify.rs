//! Independent TCB verification for single log-atom substitutions (`E(log_B(f(x))) = 0`).
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, RelOp, Step, SymbolId, VerifyFailure};
use crate::num::Rat;

use super::domain_filter::rel_parts;
use super::exp_log_ext_verify::{log_parts, strip_var_power};
use super::exp_subst_common::opaque_diff_is_zero;
use super::exp_subst_eval::{const_base_primes, rat_expr, scale_vec, vec_ratio, vec_to_const_rat};
use super::{eval, exact_eval, interval_roots, rational_eval};

fn find_innermost_var_log(expr: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    if let Some((arg, base)) = log_parts(expr)
        && !base.free_symbols().contains(var)
        && arg.free_symbols().contains(var)
    {
        if let Some(inner) = find_innermost_var_log(arg, var) {
            return Some(inner);
        }
        let (core, _) = strip_var_power(arg);
        return Some((core, base));
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(|x| find_innermost_var_log(x, var))
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            find_innermost_var_log(a, var).or_else(|| find_innermost_var_log(b, var))
        }
        _ => None,
    }
}

fn replace_log_atom_tcb(
    expr: &Expr,
    var: &SymbolId,
    atom_arg: &Expr,
    atom_base: &Expr,
    t_sym: &SymbolId,
) -> Option<Expr> {
    if let Some((arg, base)) = log_parts(expr)
        && !base.free_symbols().contains(var)
        && arg.free_symbols().contains(var)
    {
        let (core, deg) = strip_var_power(arg);
        if eval::eval_diff_is_zero(&core, atom_arg) {
            let ab = const_base_primes(atom_base)?;
            let bb = const_base_primes(&base)?;
            let ratio = vec_ratio(&ab, &bb)?;
            let coeff = Rat::from_i64(deg).checked_mul(&ratio).ok()?;
            let t = Expr::Symbol(t_sym.clone());
            return Some(if coeff.is_one() {
                t
            } else {
                Expr::mul(vec![rat_expr(&coeff), t])
            });
        }
        let new_arg = replace_log_atom_tcb(arg, var, atom_arg, atom_base, t_sym)?;
        return Some(match expr {
            Expr::Func(FuncKind::Log, _) => Expr::func(FuncKind::Log, vec![new_arg, base]),
            Expr::Func(FuncKind::Log10, _) => Expr::func(FuncKind::Log10, vec![new_arg]),
            Expr::Func(FuncKind::Ln, _) => Expr::func(FuncKind::Ln, vec![new_arg]),
            _ => return None,
        });
    }
    match expr {
        Expr::Symbol(s) if s == var => None,
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|x| replace_log_atom_tcb(x, var, atom_arg, atom_base, t_sym))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|x| replace_log_atom_tcb(x, var, atom_arg, atom_base, t_sym))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(a, b) => Some(Expr::pow(
            replace_log_atom_tcb(a, var, atom_arg, atom_base, t_sym)?,
            replace_log_atom_tcb(b, var, atom_arg, atom_base, t_sym)?,
        )),
        Expr::Func(k, xs) => Some(Expr::func(
            *k,
            xs.iter()
                .map(|x| replace_log_atom_tcb(x, var, atom_arg, atom_base, t_sym))
                .collect::<Option<Vec<_>>>()?,
        )),
        _ => Some(expr.clone()),
    }
}

fn collect_log_args(expr: &Expr, out: &mut Vec<Expr>) {
    if let Some((arg, _)) = log_parts(expr) {
        out.push(arg.clone());
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_log_args(x, out));
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_log_args(a, out);
            collect_log_args(b, out);
        }
        _ => {}
    }
}

fn solve_t_roots_tcb(tl: &Expr, tr: &Expr, t_sym: &SymbolId) -> Option<Vec<Rat>> {
    if let Some((num, den)) = rational_eval::univariate_fraction(tl, tr, t_sym) {
        let roots = interval_roots::roots_of(&num)?;
        let mut out = Vec::new();
        for r in roots {
            if !r.b().is_zero() {
                return None;
            }
            if den.eval_surd(&r).is_ok_and(|v| v.is_zero()) {
                continue;
            }
            if !out.contains(r.a()) {
                out.push(r.a().clone());
            }
        }
        return Some(out);
    }
    let (exp_l, exp_r) = super::log_eq_reduce_verify::exponentiate_same_base_tcb(tl, tr)?;
    let (num, den) = rational_eval::univariate_fraction(&exp_l, &exp_r, t_sym)?;
    let roots = interval_roots::roots_of(&num)?;
    let mut log_args = Vec::new();
    collect_log_args(tl, &mut log_args);
    collect_log_args(tr, &mut log_args);
    let mut out = Vec::new();
    for r in roots {
        if !r.b().is_zero() || den.eval_surd(&r).is_ok_and(|v| v.is_zero()) {
            continue;
        }
        let ok = log_args.iter().all(|a| {
            exact_eval::eval_at_point(a, t_sym, &r).and_then(|v| v.sign_real().ok())
                == Some(Ordering::Greater)
        });
        if ok && !out.contains(r.a()) {
            out.push(r.a().clone());
        }
    }
    Some(out)
}

/// Independently verifies a `log_atom_subst` step (`ApplyInjective::LogSameBase`).
pub(crate) fn check_log_atom_step(step: &Step) -> Option<VerifyFailure> {
    let Some((RelOp::Eq, bl, br)) = rel_parts(&step.before) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let Some((RelOp::Eq, al, ar)) = rel_parts(&step.after) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let mut syms = bl.free_symbols();
    syms.extend(br.free_symbols());
    let Some(var) = (syms.len() == 1).then(|| syms.into_iter().next()).flatten() else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let Some((atom_arg, atom_base)) = find_innermost_var_log(&step.before, &var) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let Some(bp) = const_base_primes(&atom_base).filter(|p| !p.is_empty()) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let t_sym = SymbolId::new("__t_tcb");
    let (Some(tl), Some(tr)) = (
        replace_log_atom_tcb(bl, &var, &atom_arg, &atom_base, &t_sym),
        replace_log_atom_tcb(br, &var, &atom_arg, &atom_base, &t_sym),
    ) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let Some(t_roots) = solve_t_roots_tcb(&tl, &tr, &t_sym).filter(|v| !v.is_empty()) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let mut factors = Vec::with_capacity(t_roots.len());
    for q in t_roots {
        let Some(val) = scale_vec(&bp, &q).and_then(|s| vec_to_const_rat(&s)) else {
            return Some(VerifyFailure::NonZeroResidual);
        };
        factors.push(Expr::add(vec![
            atom_arg.clone(),
            Expr::mul(vec![Expr::int(-1), rat_expr(&val)]),
        ]));
    }
    let expected = if factors.len() == 1 {
        factors.remove(0)
    } else {
        Expr::mul(factors)
    };
    let ok = rational_eval::numerators_equal((&expected, &Expr::int(0)), (al, ar))
        || opaque_diff_is_zero(
            &Expr::add(vec![al.clone(), Expr::mul(vec![Expr::int(-1), ar.clone()])]),
            &expected,
        );
    (!ok).then_some(VerifyFailure::NonZeroResidual)
}
