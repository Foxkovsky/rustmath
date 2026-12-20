//! Single-variable combinatorial equations over shifted factorials, binomial
//! coefficients, and permutations (`(x+a)!`, `C(x+a, k)`, `C(x+a, x+b)`,
//! `P(x+a, k)`).
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Completeness, Constraint, Expr, FuncKind, Obligation, RelOp, Root, StepKind,
    SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::num::{Int, Rat};
use crate::poly::factor::factor_unipoly;
use crate::poly::unipoly::UniPoly;

use super::kernels::{KernelOutcome, KernelStep};
use super::m4_complex_steps::{assemble, calculation_chain, distinct};

const MAX_DEPTH: usize = 48;
const MAX_SHIFT_ABS: i64 = 32;
const MAX_SHIFT_SPAN: i64 = 12;
const MAX_K: i64 = 12;
const MAX_CONST_FACT: u32 = 20;
const MAX_F_DEGREE: usize = 6;
const MAX_POLY_DEGREE: usize = 8;

type FPoly = Vec<UniPoly>;

struct CombEqPlan {
    var: SymbolId,
    lb: i64,
    poly: UniPoly,
    roots: Vec<i64>,
    guards: Vec<Constraint>,
}

fn trim_fpoly(mut p: FPoly) -> FPoly {
    while p.last().is_some_and(UniPoly::is_zero) {
        p.pop();
    }
    p
}

fn fpoly_const(p: UniPoly) -> FPoly {
    if p.is_zero() { vec![] } else { vec![p] }
}

fn fpoly_add_signed(a: &FPoly, b: &FPoly, sign: i64) -> Option<FPoly> {
    let len = a.len().max(b.len());
    let mut out = Vec::with_capacity(len);
    let scale = Rat::from_i64(sign);
    for i in 0..len {
        let l = a.get(i).cloned().unwrap_or_else(UniPoly::zero);
        let r = b
            .get(i)
            .cloned()
            .unwrap_or_else(UniPoly::zero)
            .checked_scale(&scale)
            .ok()?;
        out.push(l.checked_add(&r).ok()?);
    }
    Some(trim_fpoly(out))
}

fn fpoly_mul(a: &FPoly, b: &FPoly) -> Option<FPoly> {
    if a.is_empty() || b.is_empty() {
        return Some(vec![]);
    }
    let deg = (a.len() - 1) + (b.len() - 1);
    if deg > MAX_F_DEGREE {
        return None;
    }
    let mut out = vec![UniPoly::zero(); deg + 1];
    for (i, pi) in a.iter().enumerate().filter(|(_, p)| !p.is_zero()) {
        for (j, pj) in b.iter().enumerate().filter(|(_, p)| !p.is_zero()) {
            out[i + j] = out[i + j].checked_add(&pi.checked_mul(pj).ok()?).ok()?;
        }
    }
    Some(trim_fpoly(out))
}

fn strip_leading_f_zeros(p: &FPoly) -> FPoly {
    let z = p.iter().take_while(|c| c.is_zero()).count();
    p[z..].to_vec()
}

fn const_i64(expr: &Expr) -> Option<i64> {
    match expr {
        Expr::Int(v) => v.to_i64(),
        Expr::Rat(r) if r.is_integer() => r.numer().to_i64(),
        _ => None,
    }
}

fn parse_affine_shift(expr: &Expr, var: &SymbolId) -> Option<i64> {
    let poly = UniPoly::from_expr(expr, var).ok()??;
    if poly.degree() != Some(1) || !poly.coeff(1).is_one() {
        return None;
    }
    let c0 = poly.coeff(0);
    let k = c0.is_integer().then(|| c0.numer().to_i64()).flatten()?;
    ((-MAX_SHIFT_ABS)..=MAX_SHIFT_ABS).contains(&k).then_some(k)
}

fn rising_poly(var_poly: &UniPoly, low: i64, high: i64) -> Option<UniPoly> {
    let mut acc = UniPoly::one();
    for j in low..=high {
        let lin = var_poly
            .checked_add(&UniPoly::constant(Rat::from_i64(j)))
            .ok()?;
        acc = acc.checked_mul(&lin).ok()?;
    }
    Some(acc)
}

fn scan_domain(
    expr: &Expr,
    var: &SymbolId,
    depth: usize,
    shifts: &mut Vec<i64>,
    lb: &mut i64,
    has_comb: &mut bool,
    guards: &mut Vec<Constraint>,
) -> bool {
    if depth > MAX_DEPTH {
        return false;
    }
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Symbol(_) => true,
        Expr::Add(xs) | Expr::Mul(xs) => xs
            .iter()
            .all(|x| scan_domain(x, var, depth + 1, shifts, lb, has_comb, guards)),
        Expr::Pow(b, e) => {
            let Some(k) = const_i64(e) else { return false };
            if !(-4..=4).contains(&k) {
                return false;
            }
            if k < 0 && !b.free_symbols().is_empty() {
                guards.push(Constraint::NonZero(b.as_ref().clone()));
            }
            scan_domain(b, var, depth + 1, shifts, lb, has_comb, guards)
        }
        Expr::Func(FuncKind::Factorial, args) if args.len() == 1 => {
            *has_comb = true;
            if let Some(c) = const_i64(&args[0]) {
                return (0..=i64::from(MAX_CONST_FACT)).contains(&c);
            }
            let Some(a) = parse_affine_shift(&args[0], var) else {
                return false;
            };
            shifts.push(a);
            *lb = (*lb).max(-a);
            true
        }
        Expr::Func(FuncKind::Choose | FuncKind::Perm, args) if args.len() == 2 => {
            *has_comb = true;
            let Some(a) = parse_affine_shift(&args[0], var) else {
                return false;
            };
            if let Some(k) = const_i64(&args[1]) {
                if !(0..=MAX_K).contains(&k) {
                    return false;
                }
                *lb = (*lb).max(-a).max(k - a);
                return true;
            }
            let Some(b) = parse_affine_shift(&args[1], var) else {
                return false;
            };
            let diff = a - b;
            if !(0..=MAX_K).contains(&diff) {
                return false;
            }
            *lb = (*lb).max(-b);
            true
        }
        _ => false,
    }
}

fn eval_frat_func(
    kind: FuncKind,
    args: &[Expr],
    var: &SymbolId,
    k_min: Option<i64>,
    x_poly: &UniPoly,
) -> Option<(FPoly, FPoly)> {
    match (kind, args) {
        (FuncKind::Factorial, [arg]) => {
            if let Some(c) = const_i64(arg) {
                let f = Int::factorial(u32::try_from(c).ok()?).ok()?;
                return Some((
                    fpoly_const(UniPoly::constant(Rat::from_int(f))),
                    fpoly_const(UniPoly::one()),
                ));
            }
            let a = parse_affine_shift(arg, var)?;
            let coeff = rising_poly(x_poly, k_min? + 1, a)?;
            Some((vec![UniPoly::zero(), coeff], fpoly_const(UniPoly::one())))
        }
        (FuncKind::Choose | FuncKind::Perm, [arg_n, arg_k]) => {
            let a = parse_affine_shift(arg_n, var)?;
            let k = match const_i64(arg_k) {
                Some(c) => c,
                None => a - parse_affine_shift(arg_k, var)?,
            };
            let num = rising_poly(x_poly, a - k + 1, a)?;
            let den = if kind == FuncKind::Choose {
                let kf = Int::factorial(u32::try_from(k).ok()?).ok()?;
                UniPoly::constant(Rat::from_int(kf))
            } else {
                UniPoly::one()
            };
            Some((fpoly_const(num), fpoly_const(den)))
        }
        _ => None,
    }
}

fn eval_frat(
    expr: &Expr,
    var: &SymbolId,
    k_min: Option<i64>,
    depth: usize,
) -> Option<(FPoly, FPoly)> {
    if depth > MAX_DEPTH {
        return None;
    }
    let x_poly = UniPoly::from_coeffs(vec![Rat::zero(), Rat::one()]).ok()?;
    match expr {
        Expr::Int(v) => Some((
            fpoly_const(UniPoly::constant(Rat::from_int(v.clone()))),
            fpoly_const(UniPoly::one()),
        )),
        Expr::Rat(r) => Some((
            fpoly_const(UniPoly::constant(r.clone())),
            fpoly_const(UniPoly::one()),
        )),
        Expr::Symbol(s) if s == var => Some((fpoly_const(x_poly), fpoly_const(UniPoly::one()))),
        Expr::Add(xs) => {
            let (mut n, mut d) = (vec![], fpoly_const(UniPoly::one()));
            for item in xs {
                let (ni, di) = eval_frat(item, var, k_min, depth + 1)?;
                n = fpoly_add_signed(&fpoly_mul(&n, &di)?, &fpoly_mul(&ni, &d)?, 1)?;
                d = fpoly_mul(&d, &di)?;
            }
            Some((n, d))
        }
        Expr::Mul(xs) => {
            let (mut n, mut d) = (fpoly_const(UniPoly::one()), fpoly_const(UniPoly::one()));
            for item in xs {
                let (ni, di) = eval_frat(item, var, k_min, depth + 1)?;
                n = fpoly_mul(&n, &ni)?;
                d = fpoly_mul(&d, &di)?;
            }
            Some((n, d))
        }
        Expr::Pow(b, e) => {
            let k = const_i64(e)?;
            let (bn, bd) = eval_frat(b, var, k_min, depth + 1)?;
            let (rn, rd) = if k < 0 { (bd, bn) } else { (bn, bd) };
            let (mut n, mut d) = (fpoly_const(UniPoly::one()), fpoly_const(UniPoly::one()));
            for _ in 0..k.unsigned_abs() {
                n = fpoly_mul(&n, &rn)?;
                d = fpoly_mul(&d, &rd)?;
            }
            Some((n, d))
        }
        Expr::Func(kind, args) => eval_frat_func(*kind, args, var, k_min, &x_poly),
        _ => None,
    }
}

fn eval_exact_at(expr: &Expr, var: &SymbolId, val: i64, depth: usize) -> Option<Rat> {
    if depth > MAX_DEPTH {
        return None;
    }
    match expr {
        Expr::Int(v) => Some(Rat::from_int(v.clone())),
        Expr::Rat(r) => Some(r.clone()),
        Expr::Symbol(s) if s == var => Some(Rat::from_i64(val)),
        Expr::Add(xs) => xs.iter().try_fold(Rat::zero(), |a, x| {
            a.checked_add(&eval_exact_at(x, var, val, depth + 1)?).ok()
        }),
        Expr::Mul(xs) => xs.iter().try_fold(Rat::one(), |a, x| {
            a.checked_mul(&eval_exact_at(x, var, val, depth + 1)?).ok()
        }),
        Expr::Pow(b, e) => {
            let k = i32::try_from(const_i64(e)?).ok()?;
            let bv = eval_exact_at(b, var, val, depth + 1)?;
            if k < 0 && bv.is_zero() {
                return None;
            }
            bv.checked_pow(k).ok()
        }
        Expr::Func(FuncKind::Factorial, args) if args.len() == 1 => {
            let r = eval_exact_at(&args[0], var, val, depth + 1)?;
            let n = u32::try_from(r.is_integer().then(|| r.numer().to_i64()).flatten()?).ok()?;
            (n <= 200)
                .then(|| Int::factorial(n).ok().map(Rat::from_int))
                .flatten()
        }
        Expr::Func(kind @ (FuncKind::Choose | FuncKind::Perm), args) if args.len() == 2 => {
            let rn = eval_exact_at(&args[0], var, val, depth + 1)?;
            let rk = eval_exact_at(&args[1], var, val, depth + 1)?;
            let n = u32::try_from(rn.is_integer().then(|| rn.numer().to_i64()).flatten()?).ok()?;
            let k = u32::try_from(rk.is_integer().then(|| rk.numer().to_i64()).flatten()?).ok()?;
            if k > n || n > 200 {
                return None;
            }
            let v = if *kind == FuncKind::Choose {
                Int::choose(n, k).ok()?
            } else {
                Int::perm(n, k).ok()?
            };
            Some(Rat::from_int(v))
        }
        _ => None,
    }
}

fn extract_integer_roots(
    poly: &UniPoly,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    lb: i64,
) -> Option<Vec<i64>> {
    let factored = factor_unipoly(poly).ok()?;
    let mut roots = Vec::new();
    for factor in factored.factors {
        if factor.poly.degree() != Some(1) {
            continue;
        }
        let r = factor
            .poly
            .coeff(0)
            .neg_val()
            .checked_div(&factor.poly.coeff(1))
            .ok()?;
        if !r.is_integer() {
            continue;
        }
        let iv = r.numer().to_i64()?;
        if iv < lb || roots.contains(&iv) {
            continue;
        }
        let lv = eval_exact_at(left, var, iv, 0);
        if lv.is_some() && lv == eval_exact_at(right, var, iv, 0) {
            roots.push(iv);
        }
    }
    roots.sort_unstable();
    Some(roots)
}

fn reduce_to_poly(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    k_min: Option<i64>,
) -> Option<UniPoly> {
    let (nl, dl) = eval_frat(left, var, k_min, 0)?;
    let (nr, dr) = eval_frat(right, var, k_min, 0)?;
    if dl.is_empty() || dr.is_empty() {
        return None;
    }
    let diff_num = strip_leading_f_zeros(&fpoly_add_signed(
        &fpoly_mul(&nl, &dr)?,
        &fpoly_mul(&nr, &dl)?,
        -1,
    )?);
    let diff_den = strip_leading_f_zeros(&fpoly_mul(&dl, &dr)?);
    if diff_num.len() != 1 || diff_den.len() != 1 {
        return None;
    }
    let g = diff_num[0].checked_gcd(&diff_den[0]).ok()?;
    let (raw_poly, _) = diff_num[0].checked_div_rem(&g).ok()?;
    let deg = raw_poly.degree()?;
    if deg == 0 || deg > MAX_POLY_DEGREE {
        return None;
    }
    let (_, int_coeffs) = raw_poly.primitive_int_coeffs().ok()?;
    UniPoly::from_coeffs(int_coeffs.into_iter().map(Rat::from_int).collect()).ok()
}

fn plan_comb_eq(problem: &Expr) -> Option<CombEqPlan> {
    let Expr::Rel(RelOp::Eq, left, right) = problem else {
        return None;
    };
    if problem.node_count() > 160 || problem.depth() > MAX_DEPTH {
        return None;
    }
    let syms = problem.free_symbols();
    if syms.len() != 1 {
        return None;
    }
    let var = syms.into_iter().next()?;
    let (mut shifts, mut lb, mut has_comb, mut guards) = (Vec::new(), 0i64, false, Vec::new());
    if !scan_domain(
        left,
        &var,
        0,
        &mut shifts,
        &mut lb,
        &mut has_comb,
        &mut guards,
    ) || !scan_domain(
        right,
        &var,
        0,
        &mut shifts,
        &mut lb,
        &mut has_comb,
        &mut guards,
    ) || !has_comb
    {
        return None;
    }
    let k_min = if shifts.is_empty() {
        None
    } else {
        let (mn, mx) = (*shifts.iter().min()?, *shifts.iter().max()?);
        (mx - mn <= MAX_SHIFT_SPAN).then_some(mn)
    };
    let poly = reduce_to_poly(left, right, &var, k_min)?;
    let roots = extract_integer_roots(&poly, left, right, &var, lb)?;
    Some(CombEqPlan {
        var,
        lb,
        poly,
        roots,
        guards,
    })
}

/// Returns the single target variable when `expr` is a supported combinatorial equation.
pub(crate) fn comb_equation_var(expr: &Expr) -> Option<SymbolId> {
    plan_comb_eq(expr).map(|p| p.var)
}

/// Solves a single-variable combinatorial equation over integers with verified steps.
pub(crate) fn solve_kernel(problem: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(plan) = plan_comb_eq(problem) else {
        return Ok(None);
    };
    let poly_expr = canon(&plan.poly.to_expr(&plan.var))?;
    let poly_eq = Expr::rel(RelOp::Eq, poly_expr, Expr::int(0));
    let final_rel = match plan.roots.as_slice() {
        [only] => Expr::rel(RelOp::Eq, Expr::Symbol(plan.var.clone()), Expr::int(*only)),
        _ => poly_eq.clone(),
    };
    let answer = if plan.roots.is_empty() {
        Answer::NoSolution {
            base_set: BaseSet::Integer,
        }
    } else {
        Answer::RootSet {
            roots: plan
                .roots
                .iter()
                .map(|&r| Root {
                    expr: Expr::int(r),
                    multiplicity: 1,
                })
                .collect(),
            completeness: Completeness::Complete,
        }
    };
    let domain_note = Expr::rel(
        RelOp::Ge,
        Expr::Symbol(plan.var.clone()),
        Expr::int(plan.lb),
    );
    let mut steps = Vec::new();
    if distinct(problem, &poly_eq) {
        steps.push(KernelStep {
            after: poly_eq.clone(),
            obligation: Obligation::CombinatoricsCheck,
            args: Vec::new(),
            kind: StepKind::Transform,
            rule: Some("comb_factorial_expand"),
            detail: Some(calculation_chain(vec![domain_note])),
            substeps: Vec::new(),
        });
    }
    steps.push(KernelStep {
        after: final_rel,
        obligation: Obligation::CombinatoricsCheck,
        args: Vec::new(),
        kind: StepKind::Conclusion,
        rule: Some("comb_cancel_factors"),
        detail: None,
        substeps: Vec::new(),
    });
    let Some(mut out) = assemble(steps, Some(answer)) else {
        return Ok(None);
    };
    out.guards = plan.guards;
    Ok(Some(out))
}
