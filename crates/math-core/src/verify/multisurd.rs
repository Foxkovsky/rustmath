//! Exact TCB identity checkers for multi-square-root constant rings
//! `Q(sqrt(p_1), ..., sqrt(p_k))` and nested positive-rational prime-power sums.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;

use super::exact_eval;

const MAX_DEPTH: usize = 32;
const MAX_PRIMES: usize = 6;

/// Exact constant equality over `Q(sqrt(p_1), ...)` or nested positive prime-power sums.
pub(super) fn constant_radical_equal(left: &Expr, right: &Expr) -> bool {
    if !left.free_symbols().is_empty() || !right.free_symbols().is_empty() {
        return false;
    }
    if left.node_count() + right.node_count() > 256 {
        return false;
    }
    if let (Some(a), Some(b)) = (eval_prime_power(left, 0), eval_prime_power(right, 0))
        && a == b
    {
        return true;
    }
    multisurd_equal(left, right)
}

fn multisurd_equal(left: &Expr, right: &Expr) -> bool {
    if let (Some(a), Some(b)) = (eval_multisurd(left, 0), eval_multisurd(right, 0)) {
        return a == b;
    }
    if let (Expr::Func(FuncKind::Sqrt, a), Expr::Func(FuncKind::Sqrt, b)) = (left, right)
        && a.len() == 1
        && b.len() == 1
        && let (Some(va), Some(vb)) = (eval_multisurd(&a[0], 0), eval_multisurd(&b[0], 0))
    {
        return va == vb && va.as_constant().is_some_and(|c| !c.is_negative());
    }
    let check_sqrt = |sq: &Expr, other: &Expr| -> bool {
        let Expr::Func(FuncKind::Sqrt, args) = sq else {
            return false;
        };
        if args.len() != 1 {
            return false;
        }
        let (Some(rad), Some(val)) = (eval_multisurd(&args[0], 0), eval_multisurd(other, 0)) else {
            return false;
        };
        let Some(c) = rad.as_constant() else {
            return false;
        };
        if c.is_negative() {
            return false;
        }
        let Some(sq_val) = mul_reduce(&val, &val) else {
            return false;
        };
        sq_val == rad
            && exact_eval::constant_expr_value(other)
                .and_then(|v| v.sign_real().ok())
                .is_some_and(|s| s != core::cmp::Ordering::Less)
    };
    check_sqrt(left, right) || check_sqrt(right, left)
}

fn sq_sym(p: i64) -> SymbolId {
    SymbolId::new(format!("#sq_{p}"))
}

fn parse_sq_prime(s: &SymbolId) -> Option<i64> {
    s.as_str().strip_prefix("#sq_")?.parse::<i64>().ok()
}

fn reduce_squares(poly: &MultiPoly) -> Option<MultiPoly> {
    let mut out = MultiPoly::zero();
    for (mono, coeff) in poly.terms() {
        if coeff.is_zero() {
            continue;
        }
        let mut scale = coeff.clone();
        let mut next_mono = BTreeMap::new();
        for (sym, &exp) in mono {
            let p = parse_sq_prime(sym)?;
            let pairs = i32::try_from(exp / 2).ok()?;
            if pairs > 0 {
                scale = scale
                    .checked_mul(&Rat::from_i64(p).checked_pow(pairs).ok()?)
                    .ok()?;
            }
            if exp % 2 == 1 {
                next_mono.insert(sym.clone(), 1u32);
            }
        }
        let mut term = BTreeMap::new();
        term.insert(next_mono, scale);
        out = out.checked_add(&MultiPoly::from_terms(term).ok()?).ok()?;
    }
    (out.terms().len() <= 64).then_some(out)
}

fn mul_reduce(a: &MultiPoly, b: &MultiPoly) -> Option<MultiPoly> {
    reduce_squares(&a.checked_mul(b).ok()?)
}

fn factor_small_int(mut n: i64) -> Option<Vec<(i64, i32)>> {
    if n <= 0 {
        return None;
    }
    let mut out = Vec::new();
    let mut d = 2i64;
    while d * d <= n && d <= 10_000 {
        let mut e = 0i32;
        while n % d == 0 {
            n /= d;
            e += 1;
        }
        if e > 0 {
            out.push((d, e));
        }
        d += if d == 2 { 1 } else { 2 };
    }
    if n > 1 {
        if n > 1_000_000 {
            return None;
        }
        out.push((n, 1));
    }
    (out.len() <= MAX_PRIMES).then_some(out)
}

fn sqrt_rat_multisurd(r: &Rat) -> Option<MultiPoly> {
    if r.is_zero() {
        return Some(MultiPoly::zero());
    }
    if r.is_negative() {
        return None;
    }
    let n = r.numer().to_i64()?;
    let d = r.denom().to_i64()?;
    let prod = n.checked_mul(d)?;
    let factors = factor_small_int(prod)?;
    let mut out_coeff = Rat::one().checked_div(&Rat::from_i64(d)).ok()?;
    let mut mono = BTreeMap::new();
    for (p, e) in factors {
        if e / 2 > 0 {
            out_coeff = out_coeff
                .checked_mul(&Rat::from_i64(p).checked_pow(e / 2).ok()?)
                .ok()?;
        }
        if e % 2 == 1 {
            mono.insert(sq_sym(p), 1u32);
        }
    }
    let mut terms = BTreeMap::new();
    terms.insert(mono, out_coeff);
    MultiPoly::from_terms(terms).ok()
}

fn eval_multisurd(expr: &Expr, depth: usize) -> Option<MultiPoly> {
    if depth > MAX_DEPTH {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::Int(v) => Some(MultiPoly::constant(Rat::from_int(v.clone()))),
        Expr::Rat(v) => Some(MultiPoly::constant(v.clone())),
        Expr::Add(xs) => xs.iter().try_fold(MultiPoly::zero(), |acc, x| {
            acc.checked_add(&eval_multisurd(x, next)?).ok()
        }),
        Expr::Mul(xs) => xs.iter().try_fold(MultiPoly::one(), |acc, x| {
            mul_reduce(&acc, &eval_multisurd(x, next)?)
        }),
        Expr::Pow(b, e) => {
            let exp = exact_eval::constant_rational(e)?;
            if exp == Rat::new(Int::one(), Int::from_i64(2)).ok()? {
                let inner = eval_multisurd(b, next)?;
                return sqrt_rat_multisurd(inner.as_constant()?);
            }
            if !exp.is_integer() {
                return None;
            }
            let k = exp.numer().to_i64()?;
            let base = eval_multisurd(b, next)?;
            if k < 0 {
                let c = base.as_constant()?;
                if c.is_zero() {
                    return None;
                }
                let ki = i32::try_from(k).ok().filter(|v| v.unsigned_abs() <= 16)?;
                return Some(MultiPoly::constant(c.checked_pow(ki).ok()?));
            }
            let ku = u32::try_from(k).ok().filter(|&v| v <= 12)?;
            let mut acc = MultiPoly::one();
            for _ in 0..ku {
                acc = mul_reduce(&acc, &base)?;
            }
            Some(acc)
        }
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            let inner = eval_multisurd(&a[0], next)?;
            sqrt_rat_multisurd(inner.as_constant()?)
        }
        _ => None,
    }
}

/// Canonical `(coeff, fractional_prime_exponents)` for positive-base nested roots & like sums.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct PrimePower {
    pub(crate) coeff: Rat,
    pub(crate) frac_exps: BTreeMap<i64, Rat>,
}

fn fold_prime_power(mut coeff: Rat, exps: BTreeMap<i64, Rat>) -> Option<PrimePower> {
    if coeff.is_zero() {
        return Some(PrimePower {
            coeff: Rat::zero(),
            frac_exps: BTreeMap::new(),
        });
    }
    let mut frac_exps = BTreeMap::new();
    for (p, e) in exps {
        if e.is_zero() {
            continue;
        }
        let n = e.numer().to_i64()?;
        let d = e.denom().to_i64()?;
        let q = n.div_euclid(d);
        let r = n.rem_euclid(d);
        if q != 0 {
            let qi = i32::try_from(q).ok().filter(|v| v.unsigned_abs() <= 32)?;
            coeff = coeff
                .checked_mul(&Rat::from_i64(p).checked_pow(qi).ok()?)
                .ok()?;
        }
        if r != 0 {
            frac_exps.insert(p, Rat::new(Int::from_i64(r), Int::from_i64(d)).ok()?);
        }
    }
    (frac_exps.len() <= MAX_PRIMES).then_some(PrimePower { coeff, frac_exps })
}

fn rat_prime_exps(r: &Rat) -> Option<BTreeMap<i64, Rat>> {
    if !r.is_positive() {
        return None;
    }
    let mut map = BTreeMap::new();
    for (p, e) in factor_small_int(r.numer().to_i64()?)? {
        map.insert(p, Rat::from_i64(i64::from(e)));
    }
    for (p, e) in factor_small_int(r.denom().to_i64()?)? {
        let prev = map.remove(&p).unwrap_or_else(Rat::zero);
        let next = prev.checked_sub(&Rat::from_i64(i64::from(e))).ok()?;
        if !next.is_zero() {
            map.insert(p, next);
        }
    }
    Some(map)
}

fn pow_prime_power(base: PrimePower, exp: &Rat) -> Option<PrimePower> {
    if base.coeff.is_zero() {
        return exp.is_positive().then_some(base);
    }
    if !base.coeff.is_positive() {
        if !exp.is_integer() {
            return None;
        }
        let k = i32::try_from(exp.numer().to_i64()?)
            .ok()
            .filter(|v| v.unsigned_abs() <= 16)?;
        let c = base.coeff.checked_pow(k).ok()?;
        let mut exps = BTreeMap::new();
        for (p, e) in base.frac_exps {
            exps.insert(p, e.checked_mul(exp).ok()?);
        }
        return fold_prime_power(c, exps);
    }
    let mut exps = rat_prime_exps(&base.coeff)?;
    for (p, e) in base.frac_exps {
        let prev = exps.remove(&p).unwrap_or_else(Rat::zero);
        exps.insert(p, prev.checked_add(&e).ok()?);
    }
    let scaled: BTreeMap<i64, Rat> = exps
        .into_iter()
        .map(|(p, e)| Some((p, e.checked_mul(exp).ok()?)))
        .collect::<Option<_>>()?;
    fold_prime_power(Rat::one(), scaled)
}

pub(crate) fn eval_prime_power(expr: &Expr, depth: usize) -> Option<PrimePower> {
    if depth > MAX_DEPTH {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::Int(v) => Some(PrimePower {
            coeff: Rat::from_int(v.clone()),
            frac_exps: BTreeMap::new(),
        }),
        Expr::Rat(v) => Some(PrimePower {
            coeff: v.clone(),
            frac_exps: BTreeMap::new(),
        }),
        Expr::Mul(xs) => {
            let (mut coeff, mut exps) = (Rat::one(), BTreeMap::<i64, Rat>::new());
            for x in xs {
                let p = eval_prime_power(x, next)?;
                coeff = coeff.checked_mul(&p.coeff).ok()?;
                for (pr, e) in p.frac_exps {
                    let prev = exps.remove(&pr).unwrap_or_else(Rat::zero);
                    exps.insert(pr, prev.checked_add(&e).ok()?);
                }
            }
            fold_prime_power(coeff, exps)
        }
        Expr::Add(xs) => add_prime_powers(xs, next),
        Expr::Pow(b, e) => {
            let exp = exact_eval::constant_rational(e)?;
            pow_prime_power(eval_prime_power(b, next)?, &exp)
        }
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
            pow_prime_power(eval_prime_power(&a[0], next)?, &half)
        }
        Expr::Func(FuncKind::Root, a) if a.len() == 2 => {
            let deg = exact_eval::as_int(&a[0])?
                .to_i64()
                .filter(|&d| (2..=32).contains(&d))?;
            let inv = Rat::new(Int::one(), Int::from_i64(deg)).ok()?;
            pow_prime_power(eval_prime_power(&a[1], next)?, &inv)
        }
        _ => None,
    }
}

fn add_prime_powers(xs: &[Expr], next: usize) -> Option<PrimePower> {
    let mut basis: Option<BTreeMap<i64, Rat>> = None;
    let mut sum = Rat::zero();
    for x in xs {
        let p = eval_prime_power(x, next)?;
        if p.coeff.is_zero() {
            continue;
        }
        match &basis {
            None => basis = Some(p.frac_exps),
            Some(prev) if *prev != p.frac_exps => return None,
            Some(_) => {}
        }
        sum = sum.checked_add(&p.coeff).ok()?;
    }
    Some(PrimePower {
        coeff: sum.clone(),
        frac_exps: if sum.is_zero() {
            BTreeMap::new()
        } else {
            basis.unwrap_or_default()
        },
    })
}

/// Sound structural congruence for expressions with equivalent subtrees (including `log(u,10) = log10(u)`).
pub(crate) fn structurally_congruent(left: &Expr, right: &Expr, depth: usize) -> bool {
    if depth > 24 {
        return false;
    }
    let next = depth + 1;
    let eq = |a: &Expr, b: &Expr| {
        a == b || structurally_congruent(a, b, next) || super::eval::eval_diff_is_zero(a, b)
    };
    match (left, right) {
        (Expr::Pow(b1, e1), Expr::Pow(b2, e2)) => eq(b1, b2) && eq(e1, e2),
        (Expr::Add(xs), Expr::Add(ys)) | (Expr::Mul(xs), Expr::Mul(ys)) if xs.len() == ys.len() => {
            xs.iter().zip(ys).all(|(a, b)| eq(a, b))
        }
        (Expr::Func(k1, a1), Expr::Func(k2, a2)) if k1 == k2 && a1.len() == a2.len() => {
            a1.iter().zip(a2).all(|(a, b)| eq(a, b))
        }
        (Expr::Func(FuncKind::Log, a), Expr::Func(FuncKind::Log10, b))
        | (Expr::Func(FuncKind::Log10, b), Expr::Func(FuncKind::Log, a))
            if a.len() == 2
                && b.len() == 1
                && exact_eval::constant_rational(&a[1]) == Some(Rat::from_i64(10)) =>
        {
            eq(&a[0], &b[0])
        }
        _ => false,
    }
}
