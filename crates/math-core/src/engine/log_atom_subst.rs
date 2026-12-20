//! Single log-atom equation substitution `E(log_B(f(x))) = 0 -> prod_j (f(x) - B^{t_j}) = 0`.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, Completeness, Constraint, Expr, FuncKind, InjectiveKind, MethodId, Opts, RelOp, Report,
    Solution, SymbolId,
};
use crate::canon::canon;
use crate::num::Rat;

use super::exp_log_ext::{
    base_log_ratio, log_parts, push_unique, strip_var_power, wrap_reduced_solution,
};
use super::exp_subst_common::{const_base_primes, eval_const_rat, scale_vec, vec_to_const_rat};
use super::poly_extract::rat_expr;

pub(super) fn find_innermost_var_log(expr: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    if let Some((arg, base)) = log_parts(expr)
        && !base.free_symbols().contains(var)
        && arg.free_symbols().contains(var)
    {
        if let Some(inner) = find_innermost_var_log(arg, var) {
            return Some(inner);
        }
        let (core, _) = strip_var_power(arg);
        return Some((canon(&core).ok()?, base));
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

fn replace_log_atom(
    expr: &Expr,
    var: &SymbolId,
    atom_arg: &Expr,
    atom_base: &Expr,
    t_sym: &SymbolId,
    guards: &mut Vec<Constraint>,
) -> Option<Expr> {
    if let Some((arg, base)) = log_parts(expr)
        && !base.free_symbols().contains(var)
        && arg.free_symbols().contains(var)
    {
        let (core, deg) = strip_var_power(arg);
        if canon(&core).ok()? == *atom_arg
            && let Some((ratio, _)) = base_log_ratio(atom_base, &base, var)
        {
            push_unique(guards, Constraint::positive(arg.clone()));
            let coeff = Rat::from_i64(deg).checked_mul(&ratio).ok()?;
            let t = Expr::Symbol(t_sym.clone());
            return Some(if coeff.is_one() {
                t
            } else {
                Expr::mul(vec![rat_expr(&coeff), t])
            });
        }
        push_unique(guards, Constraint::positive(arg.clone()));
        let new_arg = replace_log_atom(arg, var, atom_arg, atom_base, t_sym, guards)?;
        return Some(match expr {
            Expr::Func(FuncKind::Log, _) => Expr::func(FuncKind::Log, vec![new_arg, base]),
            Expr::Func(FuncKind::Log10, _) => Expr::func(FuncKind::Log10, vec![new_arg]),
            Expr::Func(FuncKind::Ln, _) => Expr::func(FuncKind::Ln, vec![new_arg]),
            _ => return None,
        });
    }
    match expr {
        Expr::Symbol(s) if s == var => None,
        Expr::Add(xs) => Some(Expr::add(map_children(
            xs, var, atom_arg, atom_base, t_sym, guards,
        )?)),
        Expr::Mul(xs) => Some(Expr::mul(map_children(
            xs, var, atom_arg, atom_base, t_sym, guards,
        )?)),
        Expr::Pow(a, b) => {
            if eval_const_rat(b).is_some_and(|r| r.is_negative()) && a.free_symbols().contains(var)
            {
                push_unique(guards, Constraint::non_zero(a.as_ref().clone()));
            }
            Some(Expr::pow(
                replace_log_atom(a, var, atom_arg, atom_base, t_sym, guards)?,
                replace_log_atom(b, var, atom_arg, atom_base, t_sym, guards)?,
            ))
        }
        Expr::Rel(op, a, b) => Some(Expr::rel(
            *op,
            replace_log_atom(a, var, atom_arg, atom_base, t_sym, guards)?,
            replace_log_atom(b, var, atom_arg, atom_base, t_sym, guards)?,
        )),
        Expr::Func(k, xs) => Some(Expr::func(
            *k,
            map_children(xs, var, atom_arg, atom_base, t_sym, guards)?,
        )),
        _ => Some(expr.clone()),
    }
}

fn map_children(
    xs: &[Expr],
    var: &SymbolId,
    atom_arg: &Expr,
    atom_base: &Expr,
    t_sym: &SymbolId,
    guards: &mut Vec<Constraint>,
) -> Option<Vec<Expr>> {
    xs.iter()
        .map(|x| replace_log_atom(x, var, atom_arg, atom_base, t_sym, guards))
        .collect()
}

pub(super) fn try_single_log_atom(
    input: &Expr,
    var: &SymbolId,
    opts: &Opts,
) -> Option<(Solution, Report)> {
    let (atom_arg, atom_base) = find_innermost_var_log(input, var)?;
    let bp = const_base_primes(&atom_base)?;
    if bp.is_empty() {
        return None;
    }
    let t_sym = SymbolId::new("__t");
    let mut guards = Vec::new();
    let t_eq = replace_log_atom(input, var, &atom_arg, &atom_base, &t_sym, &mut guards)?;
    let t_opts = Opts::new().with_target_var(t_sym.clone());
    let (t_sol, _) = super::api::solve_with_report(&t_eq, &t_opts).ok()?;
    let Answer::RootSet {
        roots: t_roots,
        completeness: Completeness::Complete,
    } = t_sol.answer
    else {
        return None;
    };
    if t_roots.is_empty() || t_roots.len() > 6 {
        return None;
    }
    let mut factors = Vec::with_capacity(t_roots.len());
    for tr in t_roots {
        let q = eval_const_rat(&tr.expr)?;
        let sc = scale_vec(&bp, &q)?;
        let val = vec_to_const_rat(&sc)?;
        factors.push(Expr::add(vec![
            atom_arg.clone(),
            Expr::mul(vec![Expr::int(-1), rat_expr(&val)]),
        ]));
    }
    let lhs = if factors.len() == 1 {
        factors.remove(0)
    } else {
        Expr::mul(factors)
    };
    let reduced = Expr::rel(RelOp::Eq, lhs, Expr::int(0));
    let (inner, _) = super::api::solve_with_report(&reduced, opts).ok()?;
    wrap_reduced_solution(
        input,
        reduced,
        var.clone(),
        inner,
        guards,
        "log_atom_subst",
        InjectiveKind::LogSameBase,
        MethodId::LogarithmicEqStandard,
    )
}
