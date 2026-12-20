//! Symbolic rational simplification of shifted factorial expressions `(n + k)!`.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, Constraint, Expr, FuncKind, Obligation, StepDetail, StepKind, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::kernels::{KernelOutcome, KernelStep};
use super::m4_complex_steps::{assemble, calculation_chain, distinct};

const MAX_SHIFT_ABS: i64 = 32;
const MAX_SHIFT_SPAN: i64 = 12;
const MAX_F_DEGREE: usize = 6;
const MAX_DEPTH: usize = 48;

/// Returns true when `expr` is a single-variable rational expression in shifted
/// factorials `(v + k)!` whose common base factorial cancels out.
pub(crate) fn is_symbolic_factorial_ratio(expr: &Expr) -> bool {
    simplify_symbolic(expr).is_some()
}

/// Simplifies a symbolic factorial rational expression with verified intermediate steps.
pub(crate) fn symbolic_factorial_kernel(
    problem: &Expr,
    current: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(plan) = simplify_symbolic(current).or_else(|| simplify_symbolic(problem)) else {
        return Ok(None);
    };
    let after = canon(&plan.reduced)?;
    let mut steps = Vec::new();
    if distinct(current, &plan.expanded) && distinct(&plan.expanded, &after) {
        steps.push(comb_step(
            plan.expanded.clone(),
            None,
            "comb_factorial_expand",
            Obligation::CombinatoricsCheck,
        ));
    }
    let mut detail = None;
    let mut final_obligation = Obligation::CombinatoricsCheck;
    if let Some(unreduced) = plan.unreduced_ratio
        && distinct(&unreduced, &after)
        && distinct(&unreduced, &plan.expanded)
    {
        detail = Some(calculation_chain(vec![unreduced.clone(), after.clone()]));
        steps.push(comb_step(
            unreduced,
            None,
            "comb_cancel_factors",
            Obligation::CombinatoricsCheck,
        ));
        final_obligation = Obligation::ExprIdentity;
    }
    steps.push(comb_step(
        after.clone(),
        detail,
        "comb_factorial_eval",
        final_obligation,
    ));
    let mut guards = Vec::new();
    collect_denom_guards(problem, &mut guards);
    collect_denom_guards(&plan.expanded, &mut guards);
    collect_denom_guards(&after, &mut guards);
    let Some(mut out) = assemble(steps, Some(Answer::Expr(after))) else {
        return Ok(None);
    };
    out.guards.extend(guards);
    Ok(Some(out))
}

fn collect_denom_guards(expr: &Expr, out: &mut Vec<Constraint>) {
    match expr {
        Expr::Pow(base, exp) => {
            if int_i32(exp).is_some_and(|e| e < 0) && !base.free_symbols().is_empty() {
                let g = Constraint::non_zero(base.as_ref().clone());
                if !out.contains(&g) {
                    out.push(g);
                }
            }
            collect_denom_guards(base, out);
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            for x in xs {
                collect_denom_guards(x, out);
            }
        }
        _ => {}
    }
}

struct SymFactorialPlan {
    expanded: Expr,
    unreduced_ratio: Option<Expr>,
    reduced: Expr,
}

fn comb_step(
    after: Expr,
    detail: Option<StepDetail>,
    rule: &'static str,
    obligation: Obligation,
) -> KernelStep {
    KernelStep {
        after,
        obligation,
        args: Vec::new(),
        kind: StepKind::Conclusion,
        rule: Some(rule),
        detail,
        substeps: Vec::new(),
    }
}

fn simplify_symbolic(expr: &Expr) -> Option<SymFactorialPlan> {
    let (var, k_min) = extract_factorial_domain(expr)?;
    let expanded = expand_shifted_factorials(expr, &var, k_min);
    let (num_f, den_f) = eval_frat(expr, &var, k_min, 0)?;
    let (num_c, den_c) = cancel_common_f(&num_f, &den_f)?;
    if num_c.len() > 1 || den_c.len() > 1 {
        return None;
    }
    let raw_n = num_c.first().cloned().unwrap_or_else(UniPoly::zero);
    let raw_d = den_c.first().cloned().unwrap_or_else(UniPoly::zero);
    if raw_d.is_zero() {
        return None;
    }
    let (red_n, red_d) = reduce_unipoly_ratio(&raw_n, &raw_d)?;
    let reduced = ratio_to_expr(&red_n, &red_d, &var)?;
    let unreduced_ratio = if raw_n != red_n || raw_d != red_d {
        ratio_to_expr(&raw_n, &raw_d, &var)
    } else {
        None
    };
    Some(SymFactorialPlan {
        expanded,
        unreduced_ratio,
        reduced,
    })
}

/// Checks that `expr` uses a single symbol `v` and only bounded shifted factorials `(v + k)!`.
pub(crate) fn extract_factorial_domain(expr: &Expr) -> Option<(SymbolId, i64)> {
    if expr.node_count() > 128 || expr.depth() > MAX_DEPTH {
        return None;
    }
    let syms = expr.free_symbols();
    if syms.len() != 1 {
        return None;
    }
    let var = syms.into_iter().next()?;
    let mut shifts = Vec::new();
    if !collect_shifts(expr, &var, 0, &mut shifts) || shifts.is_empty() {
        return None;
    }
    let k_min = *shifts.iter().min()?;
    let k_max = *shifts.iter().max()?;
    if k_max - k_min > MAX_SHIFT_SPAN {
        return None;
    }
    Some((var, k_min))
}

fn collect_shifts(expr: &Expr, var: &SymbolId, depth: usize, out: &mut Vec<i64>) -> bool {
    if depth > MAX_DEPTH {
        return false;
    }
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Symbol(_) => true,
        Expr::Add(xs) | Expr::Mul(xs) => xs.iter().all(|x| collect_shifts(x, var, depth + 1, out)),
        Expr::Pow(b, e) => int_i32(e).is_some() && collect_shifts(b, var, depth + 1, out),
        Expr::Func(FuncKind::Factorial, args) if args.len() == 1 => {
            if let Some(k) = parse_affine_shift(&args[0], var) {
                out.push(k);
                true
            } else {
                false
            }
        }
        _ => false,
    }
}

fn parse_affine_shift(expr: &Expr, var: &SymbolId) -> Option<i64> {
    let poly = UniPoly::from_expr(expr, var).ok()??;
    if poly.degree() != Some(1) || !poly.coeff(1).is_one() {
        return None;
    }
    let c0 = poly.coeff(0);
    if !c0.is_integer() {
        return None;
    }
    let k = c0.numer().to_i64()?;
    ((-MAX_SHIFT_ABS)..=MAX_SHIFT_ABS).contains(&k).then_some(k)
}

fn shift_expr(var: &SymbolId, k: i64) -> Expr {
    let v = Expr::Symbol(var.clone());
    if k == 0 {
        v
    } else {
        Expr::add(vec![v, Expr::int(k)])
    }
}

fn expand_shifted_factorials(expr: &Expr, var: &SymbolId, k_min: i64) -> Expr {
    match expr {
        Expr::Add(xs) => Expr::add(
            xs.iter()
                .map(|x| expand_shifted_factorials(x, var, k_min))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|x| expand_shifted_factorials(x, var, k_min))
                .collect(),
        ),
        Expr::Pow(b, e) => Expr::pow(expand_shifted_factorials(b, var, k_min), (**e).clone()),
        Expr::Func(FuncKind::Factorial, args) if args.len() == 1 => {
            let Some(k) = parse_affine_shift(&args[0], var) else {
                return expr.clone();
            };
            let base = Expr::func(FuncKind::Factorial, vec![shift_expr(var, k_min)]);
            if k <= k_min {
                return base;
            }
            let mut factors: Vec<Expr> = ((k_min + 1)..=k)
                .rev()
                .map(|j| shift_expr(var, j))
                .collect();
            factors.push(base);
            Expr::mul(factors)
        }
        _ => expr.clone(),
    }
}

type FPoly = Vec<UniPoly>;

fn trim_fpoly(mut p: FPoly) -> FPoly {
    while p.last().is_some_and(UniPoly::is_zero) {
        p.pop();
    }
    p
}

fn fpoly_add(a: &FPoly, b: &FPoly) -> Option<FPoly> {
    let len = a.len().max(b.len());
    let mut out = Vec::with_capacity(len);
    for i in 0..len {
        let l = a.get(i).cloned().unwrap_or_else(UniPoly::zero);
        let r = b.get(i).cloned().unwrap_or_else(UniPoly::zero);
        out.push(l.checked_add(&r).ok()?);
    }
    Some(trim_fpoly(out))
}

fn fpoly_mul(a: &FPoly, b: &FPoly) -> Option<FPoly> {
    if a.is_empty() || b.is_empty() {
        return Some(Vec::new());
    }
    let deg = (a.len() - 1) + (b.len() - 1);
    if deg > MAX_F_DEGREE {
        return None;
    }
    let mut out = vec![UniPoly::zero(); deg + 1];
    for (i, ai) in a.iter().enumerate() {
        if ai.is_zero() {
            continue;
        }
        for (j, bj) in b.iter().enumerate() {
            if bj.is_zero() {
                continue;
            }
            let prod = ai.checked_mul(bj).ok()?;
            out[i + j] = out[i + j].checked_add(&prod).ok()?;
        }
    }
    Some(trim_fpoly(out))
}

fn cancel_common_f(num: &FPoly, den: &FPoly) -> Option<(FPoly, FPoly)> {
    if den.is_empty() {
        return None;
    }
    if num.is_empty() {
        return Some((Vec::new(), vec![UniPoly::one()]));
    }
    let nz = num.iter().take_while(|p| p.is_zero()).count();
    let dz = den.iter().take_while(|p| p.is_zero()).count();
    let shift = nz.min(dz);
    let n = num[shift..].to_vec();
    let d = den[shift..].to_vec();
    if n.len() == 1 && d.len() == 1 {
        let (rn, rd) = reduce_unipoly_ratio(&n[0], &d[0])?;
        return Some((if rn.is_zero() { Vec::new() } else { vec![rn] }, vec![rd]));
    }
    Some((n, d))
}

fn eval_frat(expr: &Expr, var: &SymbolId, k_min: i64, depth: usize) -> Option<(FPoly, FPoly)> {
    if depth > MAX_DEPTH {
        return None;
    }
    match expr {
        Expr::Int(v) => Some((
            if v.is_zero() {
                Vec::new()
            } else {
                vec![UniPoly::constant(Rat::from_int(v.clone()))]
            },
            vec![UniPoly::one()],
        )),
        Expr::Rat(r) => Some((
            if r.is_zero() {
                Vec::new()
            } else {
                vec![UniPoly::constant(r.clone())]
            },
            vec![UniPoly::one()],
        )),
        Expr::Symbol(s) if s == var => Some((
            vec![UniPoly::from_coeffs(vec![Rat::zero(), Rat::one()]).ok()?],
            vec![UniPoly::one()],
        )),
        Expr::Func(FuncKind::Factorial, args) if args.len() == 1 => {
            let k = parse_affine_shift(&args[0], var)?;
            let mut coeff = UniPoly::one();
            for j in (k_min + 1)..=k {
                let lin = UniPoly::from_coeffs(vec![Rat::from_i64(j), Rat::one()]).ok()?;
                coeff = coeff.checked_mul(&lin).ok()?;
            }
            Some((vec![UniPoly::zero(), coeff], vec![UniPoly::one()]))
        }
        Expr::Add(xs) => eval_frat_add(xs, var, k_min, depth),
        Expr::Mul(xs) => eval_frat_mul(xs, var, k_min, depth),
        Expr::Pow(b, e) => eval_frat_pow(b, e, var, k_min, depth),
        _ => None,
    }
}

fn eval_frat_add(xs: &[Expr], var: &SymbolId, k_min: i64, depth: usize) -> Option<(FPoly, FPoly)> {
    let mut acc = (Vec::new(), vec![UniPoly::one()]);
    for item in xs {
        let (n2, d2) = eval_frat(item, var, k_min, depth + 1)?;
        let (n, d) = if acc.1 == d2 {
            (fpoly_add(&acc.0, &n2)?, d2)
        } else {
            let lhs = fpoly_mul(&acc.0, &d2)?;
            let rhs = fpoly_mul(&n2, &acc.1)?;
            (fpoly_add(&lhs, &rhs)?, fpoly_mul(&acc.1, &d2)?)
        };
        acc = cancel_common_f(&n, &d)?;
    }
    Some(acc)
}

fn eval_frat_mul(xs: &[Expr], var: &SymbolId, k_min: i64, depth: usize) -> Option<(FPoly, FPoly)> {
    let mut acc = (vec![UniPoly::one()], vec![UniPoly::one()]);
    for item in xs {
        let (n2, d2) = eval_frat(item, var, k_min, depth + 1)?;
        let n = fpoly_mul(&acc.0, &n2)?;
        let d = fpoly_mul(&acc.1, &d2)?;
        acc = cancel_common_f(&n, &d)?;
    }
    Some(acc)
}

fn eval_frat_pow(
    base: &Expr,
    exp: &Expr,
    var: &SymbolId,
    k_min: i64,
    depth: usize,
) -> Option<(FPoly, FPoly)> {
    let power = int_i32(exp)?;
    if power.unsigned_abs() > MAX_F_DEGREE as u32 {
        return None;
    }
    let (bn, bd) = eval_frat(base, var, k_min, depth + 1)?;
    let (mut n, mut d) = if power < 0 {
        if bn.is_empty() {
            return None;
        }
        (bd, bn)
    } else {
        (bn, bd)
    };
    let mut acc = (vec![UniPoly::one()], vec![UniPoly::one()]);
    for _ in 0..power.unsigned_abs() {
        let an = fpoly_mul(&acc.0, &n)?;
        let ad = fpoly_mul(&acc.1, &d)?;
        acc = cancel_common_f(&an, &ad)?;
    }
    std::mem::swap(&mut n, &mut acc.0);
    std::mem::swap(&mut d, &mut acc.1);
    Some((n, d))
}

fn reduce_unipoly_ratio(num: &UniPoly, den: &UniPoly) -> Option<(UniPoly, UniPoly)> {
    if den.is_zero() {
        return None;
    }
    if num.is_zero() {
        return Some((UniPoly::zero(), UniPoly::one()));
    }
    let g = num.checked_gcd(den).ok()?;
    let (n, rem_n) = num.checked_div_rem(&g).ok()?;
    let (d, rem_d) = den.checked_div_rem(&g).ok()?;
    if !rem_n.is_zero() || !rem_d.is_zero() {
        return None;
    }
    let lead = d.leading_coeff()?;
    let scale = if lead.is_negative() {
        lead.neg_val()
    } else {
        lead.clone()
    };
    let inv = Rat::one().checked_div(&scale).ok()?;
    let signed = if lead.is_negative() {
        inv.neg_val()
    } else {
        inv
    };
    Some((
        n.checked_scale(&signed).ok()?,
        d.checked_scale(&signed).ok()?,
    ))
}

fn ratio_to_expr(num: &UniPoly, den: &UniPoly, var: &SymbolId) -> Option<Expr> {
    if den.is_zero() {
        return None;
    }
    if den.degree() == Some(0) && den.coeff(0).is_one() {
        return Some(num.to_expr(var));
    }
    let n_expr = num.to_expr(var);
    let d_expr = den.to_expr(var);
    Some(Expr::mul(vec![n_expr, Expr::pow(d_expr, Expr::int(-1))]))
}

fn int_i32(expr: &Expr) -> Option<i32> {
    match expr {
        Expr::Int(v) => i32::try_from(v.to_i64()?).ok(),
        Expr::Rat(r) if r.is_integer() => i32::try_from(r.numer().to_i64()?).ok(),
        _ => None,
    }
}
