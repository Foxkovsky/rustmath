//! Independent TCB verifier for single-variable combinatorial equations over
//! shifted factorials, binomial coefficients, and permutations.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Expr, FuncKind, RelOp, Step, StepKind, SymbolId,
    VerifyFailure,
};
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::eval;
use super::obligations::VerificationContext;

const MAX_DEPTH: usize = 48;
const MAX_SHIFT_ABS: i64 = 32;
const MAX_SHIFT_SPAN: i64 = 12;
const MAX_K: i64 = 12;
const MAX_CONST_FACT: u32 = 20;
const MAX_F_DEGREE: usize = 6;
const MAX_POLY_DEGREE: usize = 8;

type FPoly = Vec<UniPoly>;

fn trim(mut p: FPoly) -> FPoly {
    while p.last().is_some_and(UniPoly::is_zero) {
        p.pop();
    }
    p
}

fn f_const(p: UniPoly) -> FPoly {
    if p.is_zero() { vec![] } else { vec![p] }
}

fn f_add(a: &FPoly, b: &FPoly) -> Option<FPoly> {
    let len = a.len().max(b.len());
    let mut out = Vec::with_capacity(len);
    for i in 0..len {
        let l = a.get(i).cloned().unwrap_or_else(UniPoly::zero);
        let r = b.get(i).cloned().unwrap_or_else(UniPoly::zero);
        out.push(l.checked_add(&r).ok()?);
    }
    Some(trim(out))
}

fn f_sub(a: &FPoly, b: &FPoly) -> Option<FPoly> {
    let neg: FPoly = b
        .iter()
        .map(|p| p.checked_scale(&Rat::from_i64(-1)).ok())
        .collect::<Option<Vec<_>>>()?;
    f_add(a, &neg)
}

fn f_mul(a: &FPoly, b: &FPoly) -> Option<FPoly> {
    if a.is_empty() || b.is_empty() {
        return Some(vec![]);
    }
    let deg = (a.len() - 1) + (b.len() - 1);
    if deg > MAX_F_DEGREE {
        return None;
    }
    let mut out = vec![UniPoly::zero(); deg + 1];
    for (i, pi) in a.iter().enumerate() {
        if pi.is_zero() {
            continue;
        }
        for (j, pj) in b.iter().enumerate() {
            if pj.is_zero() {
                continue;
            }
            out[i + j] = out[i + j].checked_add(&pi.checked_mul(pj).ok()?).ok()?;
        }
    }
    Some(trim(out))
}

fn strip_f(p: &FPoly) -> FPoly {
    let z = p.iter().take_while(|c| c.is_zero()).count();
    p[z..].to_vec()
}

fn int_of(e: &Expr) -> Option<i64> {
    let r = super::exact_eval::constant_rational(e)?;
    r.is_integer().then(|| r.numer().to_i64()).flatten()
}

fn shift_of(e: &Expr, var: &SymbolId) -> Option<i64> {
    let p = UniPoly::from_expr(e, var).ok()??;
    if p.degree() != Some(1) || !p.coeff(1).is_one() {
        return None;
    }
    let c0 = p.coeff(0);
    let k = c0.is_integer().then(|| c0.numer().to_i64()).flatten()?;
    ((-MAX_SHIFT_ABS)..=MAX_SHIFT_ABS).contains(&k).then_some(k)
}

fn rising(x: &UniPoly, low: i64, high: i64) -> Option<UniPoly> {
    let mut acc = UniPoly::one();
    for j in low..=high {
        let lin = x.checked_add(&UniPoly::constant(Rat::from_i64(j))).ok()?;
        acc = acc.checked_mul(&lin).ok()?;
    }
    Some(acc)
}

fn scan(
    e: &Expr,
    var: &SymbolId,
    depth: usize,
    shifts: &mut Vec<i64>,
    lb: &mut i64,
    has_comb: &mut bool,
) -> bool {
    if depth > MAX_DEPTH {
        return false;
    }
    match e {
        Expr::Int(_) | Expr::Rat(_) | Expr::Symbol(_) => true,
        Expr::Add(xs) | Expr::Mul(xs) => xs
            .iter()
            .all(|x| scan(x, var, depth + 1, shifts, lb, has_comb)),
        Expr::Pow(b, exp) => {
            int_of(exp).is_some_and(|k| (-4..=4).contains(&k))
                && scan(b, var, depth + 1, shifts, lb, has_comb)
        }
        Expr::Func(FuncKind::Factorial, args) if args.len() == 1 => {
            *has_comb = true;
            if let Some(c) = int_of(&args[0]) {
                return (0..=i64::from(MAX_CONST_FACT)).contains(&c);
            }
            let Some(a) = shift_of(&args[0], var) else {
                return false;
            };
            shifts.push(a);
            *lb = (*lb).max(-a);
            true
        }
        Expr::Func(FuncKind::Choose | FuncKind::Perm, args) if args.len() == 2 => {
            *has_comb = true;
            let Some(a) = shift_of(&args[0], var) else {
                return false;
            };
            if let Some(k) = int_of(&args[1]) {
                if !(0..=MAX_K).contains(&k) {
                    return false;
                }
                *lb = (*lb).max(-a).max(k - a);
                return true;
            }
            let Some(b) = shift_of(&args[1], var) else {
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

fn eval_f_func(
    kind: FuncKind,
    args: &[Expr],
    var: &SymbolId,
    k_min: Option<i64>,
    x: &UniPoly,
) -> Option<(FPoly, FPoly)> {
    match (kind, args) {
        (FuncKind::Factorial, [arg]) => {
            if let Some(c) = int_of(arg) {
                let f = Int::factorial(u32::try_from(c).ok()?).ok()?;
                return Some((
                    f_const(UniPoly::constant(Rat::from_int(f))),
                    f_const(UniPoly::one()),
                ));
            }
            let a = shift_of(arg, var)?;
            let coeff = rising(x, k_min? + 1, a)?;
            Some((vec![UniPoly::zero(), coeff], f_const(UniPoly::one())))
        }
        (FuncKind::Choose | FuncKind::Perm, [arg_n, arg_k]) => {
            let a = shift_of(arg_n, var)?;
            let k = match int_of(arg_k) {
                Some(c) => c,
                None => a - shift_of(arg_k, var)?,
            };
            let num = rising(x, a - k + 1, a)?;
            let den = if kind == FuncKind::Choose {
                UniPoly::constant(Rat::from_int(Int::factorial(u32::try_from(k).ok()?).ok()?))
            } else {
                UniPoly::one()
            };
            Some((f_const(num), f_const(den)))
        }
        _ => None,
    }
}

fn eval_f(e: &Expr, var: &SymbolId, k_min: Option<i64>, depth: usize) -> Option<(FPoly, FPoly)> {
    if depth > MAX_DEPTH {
        return None;
    }
    let x = UniPoly::from_coeffs(vec![Rat::zero(), Rat::one()]).ok()?;
    match e {
        Expr::Int(v) => Some((
            f_const(UniPoly::constant(Rat::from_int(v.clone()))),
            f_const(UniPoly::one()),
        )),
        Expr::Rat(r) => Some((
            f_const(UniPoly::constant(r.clone())),
            f_const(UniPoly::one()),
        )),
        Expr::Symbol(s) if s == var => Some((f_const(x), f_const(UniPoly::one()))),
        Expr::Add(xs) => {
            let (mut n, mut d) = (vec![], f_const(UniPoly::one()));
            for item in xs {
                let (ni, di) = eval_f(item, var, k_min, depth + 1)?;
                n = f_add(&f_mul(&n, &di)?, &f_mul(&ni, &d)?)?;
                d = f_mul(&d, &di)?;
            }
            Some((n, d))
        }
        Expr::Mul(xs) => {
            let (mut n, mut d) = (f_const(UniPoly::one()), f_const(UniPoly::one()));
            for item in xs {
                let (ni, di) = eval_f(item, var, k_min, depth + 1)?;
                n = f_mul(&n, &ni)?;
                d = f_mul(&d, &di)?;
            }
            Some((n, d))
        }
        Expr::Pow(b, exp) => {
            let k = int_of(exp)?;
            let (bn, bd) = eval_f(b, var, k_min, depth + 1)?;
            let (rn, rd) = if k < 0 { (bd, bn) } else { (bn, bd) };
            let (mut n, mut d) = (f_const(UniPoly::one()), f_const(UniPoly::one()));
            for _ in 0..k.unsigned_abs() {
                n = f_mul(&n, &rn)?;
                d = f_mul(&d, &rd)?;
            }
            Some((n, d))
        }
        Expr::Func(kind, args) => eval_f_func(*kind, args, var, k_min, &x),
        _ => None,
    }
}

fn eval_orig_at(e: &Expr, var: &SymbolId, val: i64, depth: usize) -> Option<Rat> {
    if depth > MAX_DEPTH {
        return None;
    }
    match e {
        Expr::Int(v) => Some(Rat::from_int(v.clone())),
        Expr::Rat(r) => Some(r.clone()),
        Expr::Symbol(s) if s == var => Some(Rat::from_i64(val)),
        Expr::Add(xs) => xs.iter().try_fold(Rat::zero(), |a, x| {
            a.checked_add(&eval_orig_at(x, var, val, depth + 1)?).ok()
        }),
        Expr::Mul(xs) => xs.iter().try_fold(Rat::one(), |a, x| {
            a.checked_mul(&eval_orig_at(x, var, val, depth + 1)?).ok()
        }),
        Expr::Pow(b, exp) => {
            let k = i32::try_from(int_of(exp)?).ok()?;
            let bv = eval_orig_at(b, var, val, depth + 1)?;
            if k < 0 && bv.is_zero() {
                return None;
            }
            bv.checked_pow(k).ok()
        }
        Expr::Func(FuncKind::Factorial, args) if args.len() == 1 => {
            let r = eval_orig_at(&args[0], var, val, depth + 1)?;
            let n = u32::try_from(r.is_integer().then(|| r.numer().to_i64()).flatten()?).ok()?;
            (n <= 200)
                .then(|| Int::factorial(n).ok().map(Rat::from_int))
                .flatten()
        }
        Expr::Func(kind @ (FuncKind::Choose | FuncKind::Perm), args) if args.len() == 2 => {
            let rn = eval_orig_at(&args[0], var, val, depth + 1)?;
            let rk = eval_orig_at(&args[1], var, val, depth + 1)?;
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

fn poly_eval_i64(coeffs: &[Int], x: i64) -> Option<Int> {
    let xv = Int::from_i64(x);
    let mut acc = Int::zero();
    for c in coeffs.iter().rev() {
        acc = acc.checked_mul(&xv).ok()?;
        acc = acc.checked_add(c).ok()?;
    }
    Some(acc)
}

fn integer_roots_above(poly: &UniPoly, lb: i64) -> Option<Vec<i64>> {
    let (_, mut coeffs) = poly.primitive_int_coeffs().ok()?;
    let mut roots = Vec::new();
    while coeffs.first().is_some_and(Int::is_zero) {
        if 0 >= lb && !roots.contains(&0) {
            roots.push(0);
        }
        coeffs.remove(0);
    }
    if coeffs.len() <= 1 {
        return Some(roots);
    }
    let c0 = coeffs.first()?.to_i64()?.checked_abs()?;
    if c0 == 0 || c0 > 1_000_000_000 {
        return None;
    }
    let mut d = 1i64;
    while d.checked_mul(d).is_some_and(|sq| sq <= c0) {
        if c0 % d == 0 {
            for cand in [d, -d, c0 / d, -(c0 / d)] {
                if cand >= lb && !roots.contains(&cand) && poly_eval_i64(&coeffs, cand)?.is_zero() {
                    roots.push(cand);
                }
            }
        }
        d += 1;
    }
    roots.sort_unstable();
    Some(roots)
}

fn reduce_problem(problem: &Expr) -> Option<(SymbolId, UniPoly, Vec<i64>)> {
    let Expr::Rel(RelOp::Eq, left, right) = problem else {
        return None;
    };
    let syms = problem.free_symbols();
    if syms.len() != 1 {
        return None;
    }
    let var = syms.into_iter().next()?;
    let (mut shifts, mut lb, mut has_comb) = (Vec::new(), 0i64, false);
    if !scan(left, &var, 0, &mut shifts, &mut lb, &mut has_comb)
        || !scan(right, &var, 0, &mut shifts, &mut lb, &mut has_comb)
        || !has_comb
    {
        return None;
    }
    let k_min = if shifts.is_empty() {
        None
    } else {
        let mn = *shifts.iter().min()?;
        let mx = *shifts.iter().max()?;
        if mx - mn > MAX_SHIFT_SPAN {
            return None;
        }
        Some(mn)
    };
    let (nl, dl) = eval_f(left, &var, k_min, 0)?;
    let (nr, dr) = eval_f(right, &var, k_min, 0)?;
    if dl.is_empty() || dr.is_empty() {
        return None;
    }
    let dn = strip_f(&f_sub(&f_mul(&nl, &dr)?, &f_mul(&nr, &dl)?)?);
    let dd = strip_f(&f_mul(&dl, &dr)?);
    if dn.len() != 1 || dd.len() != 1 {
        return None;
    }
    let g = dn[0].checked_gcd(&dd[0]).ok()?;
    let (raw, _) = dn[0].checked_div_rem(&g).ok()?;
    let deg = raw.degree()?;
    if deg == 0 || deg > MAX_POLY_DEGREE {
        return None;
    }
    let poly = raw.monic().ok()?;
    let candidates = integer_roots_above(&raw, lb)?;
    let mut roots = Vec::new();
    for iv in candidates {
        let lv = eval_orig_at(left, &var, iv, 0);
        let rv = eval_orig_at(right, &var, iv, 0);
        if lv.is_some() && lv == rv {
            roots.push(iv);
        }
    }
    roots.sort_unstable();
    Some((var, poly, roots))
}

fn poly_rel_matches(rel: &Expr, var: &SymbolId, expected: &UniPoly) -> bool {
    let Expr::Rel(RelOp::Eq, l, r) = rel else {
        return false;
    };
    let diff = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    let Ok(Some(got)) = UniPoly::from_expr(&diff, var) else {
        return false;
    };
    got.monic().ok().is_some_and(|m| m == *expected)
}

/// Independently verifies a combinatorial equation reduction or conclusion step.
pub(super) fn check_comb_eq(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Result<Confidence, VerifyFailure> {
    let (var, poly, expected_roots) =
        reduce_problem(ctx.original_problem).ok_or(VerifyFailure::CombinatoricsMismatch)?;
    if step.kind == StepKind::Transform {
        if poly_rel_matches(&step.after, &var, &poly) {
            return Ok(Confidence::Proved);
        }
        return Err(VerifyFailure::CombinatoricsMismatch);
    }
    let answer_ok = match ctx.answer {
        Some(Answer::NoSolution {
            base_set: BaseSet::Integer,
        }) => expected_roots.is_empty(),
        Some(Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        }) => {
            let got: Option<Vec<i64>> = roots.iter().map(|r| int_of(&r.expr)).collect();
            got.is_some_and(|mut vals| {
                vals.sort_unstable();
                vals == expected_roots
            })
        }
        _ => false,
    };
    let after_ok = match expected_roots.as_slice() {
        [only] => {
            let expected_after = Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), Expr::int(*only));
            eval::eval_diff_is_zero(&step.after, &expected_after) || step.after == expected_after
        }
        _ => poly_rel_matches(&step.after, &var, &poly),
    };
    if answer_ok && after_ok {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::CombinatoricsMismatch)
    }
}
