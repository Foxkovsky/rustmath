//! Common-base exponential product and factored square-root completeness TCB checks.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::exp_subst_eval::{eval_const_exp_rat, rat_expr, rat_prime_vec};
use super::{eval, exact_eval, rational_eval};

/// Builds the exact polynomial numerator `prod_j (f(x) - k_j^2)` for a factored
/// square-root equation `prod_j (sqrt(f(x)) - k_j) = 0` with all `k_j >= 0`.
pub(crate) fn factored_sqrt_branch_product(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<UniPoly> {
    let prod = if matches!(right, Expr::Int(v) if v.is_zero()) {
        left
    } else if matches!(left, Expr::Int(v) if v.is_zero()) {
        right
    } else {
        return None;
    };
    let Expr::Mul(factors) = prod else {
        return None;
    };
    if factors.len() < 2 {
        return None;
    }
    let mut poly_factors = Vec::with_capacity(factors.len());
    for f in factors {
        let (inner, k) = extract_sqrt_minus_nonneg(f)?;
        let k_sq = k.checked_mul(&k).ok()?;
        let (num, _) = rational_eval::univariate_fraction(&inner, &rat_expr(&k_sq), var)?;
        poly_factors.push(num);
    }
    poly_factors
        .into_iter()
        .try_fold(UniPoly::from_coeffs(vec![Rat::one()]).ok()?, |acc, p| {
            acc.checked_mul(&p).ok()
        })
}

fn extract_sqrt_minus_nonneg(expr: &Expr) -> Option<(Expr, Rat)> {
    if let Expr::Func(FuncKind::Sqrt, args) = expr
        && args.len() == 1
    {
        return Some((args[0].clone(), Rat::zero()));
    }
    let Expr::Add(items) = expr else {
        return None;
    };
    let (mut inner, mut shift) = (None, Rat::zero());
    for item in items {
        if let Some(r) = exact_eval::constant_rational(item) {
            shift = shift.checked_add(&r).ok()?;
        } else if let Expr::Func(FuncKind::Sqrt, args) = item
            && args.len() == 1
            && inner.is_none()
        {
            inner = Some(args[0].clone());
        } else {
            return None;
        }
    }
    let k = shift.neg_val();
    (!k.is_negative()).then_some((inner?, k))
}

/// Builds the exact polynomial numerator `prod_j (f(x) - b^{k_j})` for a factored
/// logarithmic equation `prod_j (log_b(f(x)) - k_j) = 0` with rational base `b > 0, b != 1`.
pub(crate) fn factored_log_branch_product(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<UniPoly> {
    let prod = if matches!(right, Expr::Int(v) if v.is_zero()) {
        left
    } else if matches!(left, Expr::Int(v) if v.is_zero()) {
        right
    } else {
        return None;
    };
    let Expr::Mul(factors) = prod else {
        return None;
    };
    if factors.len() < 2 {
        return None;
    }
    let mut poly_factors = Vec::with_capacity(factors.len());
    for f in factors {
        let (arg, base, k) = extract_log_minus_rat(f)?;
        let e = i32::try_from(k.is_integer().then(|| k.numer().to_i64()).flatten()?).ok()?;
        if !(-8..=8).contains(&e) {
            return None;
        }
        let target = base.checked_pow(e).ok()?;
        let (num, _) = rational_eval::univariate_fraction(&arg, &rat_expr(&target), var)?;
        poly_factors.push(num);
    }
    poly_factors
        .into_iter()
        .try_fold(UniPoly::from_coeffs(vec![Rat::one()]).ok()?, |acc, p| {
            acc.checked_mul(&p).ok()
        })
}

fn extract_log_minus_rat(expr: &Expr) -> Option<(Expr, Rat, Rat)> {
    let parse_log = |e: &Expr| -> Option<(Expr, Rat)> {
        let Expr::Func(kind, args) = e else {
            return None;
        };
        let (arg, base) = match (kind, args.as_slice()) {
            (FuncKind::Log10, [a]) => (a.clone(), Rat::from_i64(10)),
            (FuncKind::Log, [a, b]) => (a.clone(), exact_eval::constant_rational(b)?),
            _ => return None,
        };
        (base.is_positive() && !base.is_one()).then_some((arg, base))
    };
    if let Some((arg, base)) = parse_log(expr) {
        return Some((arg, base, Rat::zero()));
    }
    let Expr::Add(items) = expr else {
        return None;
    };
    let (mut found, mut shift) = (None, Rat::zero());
    for item in items {
        if let Some(r) = exact_eval::constant_rational(item) {
            shift = shift.checked_add(&r).ok()?;
        } else if let Some(pair) = parse_log(item)
            && found.is_none()
        {
            found = Some(pair);
        } else {
            return None;
        }
    }
    let (arg, base) = found?;
    Some((arg, base, shift.neg_val()))
}

fn decompose_exp_product(
    expr: &Expr,
    scale: &Expr,
    map: &mut BTreeMap<i64, Vec<Expr>>,
    exponent: &impl Fn(&Expr) -> bool,
    atom: fn(&Expr) -> Option<Rat>,
) -> Option<()> {
    if let Some(r) = atom(expr) {
        for (p, m) in rat_prime_vec(&r)? {
            map.entry(p)
                .or_default()
                .push(Expr::mul(vec![rat_expr(&m), scale.clone()]));
        }
        return Some(());
    }
    match expr {
        Expr::Mul(xs) => xs
            .iter()
            .try_for_each(|i| decompose_exp_product(i, scale, map, exponent, atom)),
        Expr::Pow(b, e) if exponent(e) => decompose_exp_product(
            b,
            &Expr::mul(vec![scale.clone(), e.as_ref().clone()]),
            map,
            exponent,
            atom,
        ),
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => decompose_exp_product(
            &args[0],
            &Expr::mul(vec![Expr::rat(1, 2), scale.clone()]),
            map,
            exponent,
            atom,
        ),
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let n = atom(&args[0])?;
            let ni = n
                .is_integer()
                .then(|| n.numer().to_i64())
                .flatten()
                .filter(|&k| (2..=12).contains(&k))?;
            decompose_exp_product(
                &args[1],
                &Expr::mul(vec![Expr::rat(1, ni), scale.clone()]),
                map,
                exponent,
                atom,
            )
        }
        _ => None,
    }
}

pub(super) fn prime_terms(
    left: &Expr,
    right: &Expr,
    exponent: impl Fn(&Expr) -> bool,
) -> Option<BTreeMap<i64, Vec<Expr>>> {
    prime_terms_by(left, right, exponent, |expr| eval_const_exp_rat(expr, 0))
}

pub(super) fn prime_terms_by(
    left: &Expr,
    right: &Expr,
    exponent: impl Fn(&Expr) -> bool,
    atom: fn(&Expr) -> Option<Rat>,
) -> Option<BTreeMap<i64, Vec<Expr>>> {
    let mut terms = BTreeMap::new();
    decompose_exp_product(left, &Expr::int(1), &mut terms, &exponent, atom)?;
    decompose_exp_product(right, &Expr::int(-1), &mut terms, &exponent, atom)?;
    Some(terms)
}

pub(super) fn poly_ratio(a: &UniPoly, b: &UniPoly) -> Option<Rat> {
    let deg = b.degree()?;
    if a.degree() != Some(deg) {
        return None;
    }
    let ratio = a.coeff(deg).checked_div(&b.coeff(deg)).ok()?;
    (0..=deg)
        .all(|k| {
            b.coeff(k)
                .checked_mul(&ratio)
                .ok()
                .is_some_and(|v| v == a.coeff(k))
        })
        .then_some(ratio)
}

/// Certify left / right = B^P on the chosen coordinate. The coefficient
/// vectors for every prime, including the constant terms, must be proportional.
/// The sign of B - 1 also fixes the direction for inequalities.
pub(super) fn prime_polynomial(
    left: &Expr,
    right: &Expr,
    parse: impl Fn(&Expr) -> Option<UniPoly>,
) -> Option<(UniPoly, core::cmp::Ordering)> {
    // Check exponents even when a unit base contributes no prime terms.
    let map = prime_terms(left, right, |e| parse(e).is_some())?;
    let mut common = None;
    let mut powers = BTreeMap::new();
    for (p, terms) in map {
        let poly = parse(&Expr::add(terms))?;
        if poly.is_zero() {
            continue;
        }
        let ratio = if let Some(ref pivot) = common {
            poly_ratio(&poly, pivot)?
        } else {
            common = Some(poly);
            Rat::one()
        };
        powers.insert(p, ratio);
    }
    let poly = common?;
    if poly.degree()? == 0 {
        return None;
    }
    let sign = crate::num::power_product::compare_to_one(&powers)?;
    (!sign.is_eq()).then_some((poly, sign))
}

pub(super) fn verify_common_base_nonpoly(
    left: &Expr,
    right: &Expr,
    after_l: &Expr,
    after_r: &Expr,
    var: &SymbolId,
) -> bool {
    let Some(map) = prime_terms(left, right, |_| true) else {
        return false;
    };
    let bare_log = has_bare_var_log(left, var) || has_bare_var_log(right, var);
    let mut pivot = None;
    for terms in map.into_values() {
        let sum = norm_log_pow(&Expr::add(terms), bare_log.then_some(var));
        if opaque_diff_is_zero(&sum, &Expr::int(0)) {
            continue;
        }
        if let Some(ref first) = pivot {
            if find_const_ratio(&sum, first).is_none() {
                return false;
            }
        } else {
            pivot = Some(sum);
        }
    }
    // Clearing all rational weights leaves the pivot prime with nonzero
    // exponent. Unique factorization rules out a combined base of one.
    pivot.is_some_and(|e| e.free_symbols().contains(var) && eq_matches_zero(after_l, after_r, &e))
}

fn has_bare_var_log(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Func(FuncKind::Log | FuncKind::Log10 | FuncKind::Ln, args) if matches!(args.first(), Some(Expr::Symbol(s)) if s == var) => {
            true
        }
        _ => expr.any_child(|c| has_bare_var_log(c, var)),
    }
}

fn norm_log_pow(expr: &Expr, positive_var: Option<&SymbolId>) -> Expr {
    let Some(var) = positive_var else {
        return expr.clone();
    };
    match expr {
        Expr::Func(kind @ (FuncKind::Log | FuncKind::Log10 | FuncKind::Ln), args) => {
            if let Some(Expr::Pow(b, e)) = args.first()
                && matches!(b.as_ref(),Expr::Symbol(x) if x==var)
                && let Some(k) = eval_const_exp_rat(e, 0)
                    .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                    .filter(|&k| (2..=4).contains(&k))
            {
                let mut next = args.clone();
                next[0] = b.as_ref().clone();
                return Expr::mul(vec![Expr::int(k), Expr::func(*kind, next)]);
            }
            expr.clone()
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| norm_log_pow(x, positive_var)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| norm_log_pow(x, positive_var)).collect()),
        _ => expr.clone(),
    }
}

fn find_const_ratio(a: &Expr, b: &Expr) -> Option<Rat> {
    if opaque_diff_is_zero(a, b) {
        return Some(Rat::one());
    }
    let mut atoms = Vec::new();
    let pa = eval::polynomial(&abstract_func_atoms(a, &mut atoms)).ok()??;
    let pb = eval::polynomial(&abstract_func_atoms(b, &mut atoms)).ok()??;
    let (key, divisor) = pb.first_key_value()?;
    let ratio = pa.get(key)?.checked_div(divisor).ok()?;
    if !ratio.b().is_zero() || ratio.is_zero() || pa.len() != pb.len() {
        return None;
    }
    pb.iter()
        .all(|(key, value)| {
            value
                .checked_mul(&ratio)
                .is_ok_and(|v| pa.get(key) == Some(&v))
        })
        .then(|| ratio.a().clone())
}

fn abstract_func_atoms(expr: &Expr, atoms: &mut Vec<Expr>) -> Expr {
    match expr {
        Expr::Func(_, _) => {
            if let Some(idx) = atoms.iter().position(|prev| func_equiv(prev, expr)) {
                return Expr::Symbol(SymbolId::new(format!("#exp_atom_{idx}")));
            }
            let idx = atoms.len();
            atoms.push(expr.clone());
            Expr::Symbol(SymbolId::new(format!("#exp_atom_{idx}")))
        }
        Expr::Pow(b, e) if !matches!(e.as_ref(), Expr::Int(_)) => {
            if let Some(idx) = atoms.iter().position(|prev| {
                prev == expr || super::exp_subst_eval::substituted_exp_surd_equal(prev, expr)
            }) {
                return Expr::Symbol(SymbolId::new(format!("#exp_atom_{idx}")));
            }
            let idx = atoms.len();
            atoms.push(expr.clone());
            Expr::Symbol(SymbolId::new(format!("#exp_atom_{idx}")))
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| abstract_func_atoms(x, atoms)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| abstract_func_atoms(x, atoms)).collect()),
        Expr::Pow(b, e) => Expr::pow(abstract_func_atoms(b, atoms), abstract_func_atoms(e, atoms)),
        _ => expr.clone(),
    }
}

fn func_equiv(a: &Expr, b: &Expr) -> bool {
    let (Expr::Func(ka, aa), Expr::Func(kb, ab)) = (a, b) else {
        return false;
    };
    ka == kb
        && aa.len() == ab.len()
        && aa
            .iter()
            .zip(ab)
            .all(|(x, y)| eval::eval_diff_is_zero(x, y) || x == y)
}

pub(super) fn opaque_diff_is_zero(a: &Expr, b: &Expr) -> bool {
    if eval::eval_diff_is_zero(a, b) {
        return true;
    }
    let mut atoms = Vec::new();
    let aa = abstract_func_atoms(a, &mut atoms);
    let ba = abstract_func_atoms(b, &mut atoms);
    !atoms.is_empty() && eval::eval_diff_is_zero(&aa, &ba)
}

pub(super) fn eq_matches_zero(after_l: &Expr, after_r: &Expr, expected: &Expr) -> bool {
    let diff = Expr::add(vec![
        after_l.clone(),
        Expr::mul(vec![Expr::int(-1), after_r.clone()]),
    ]);
    opaque_diff_is_zero(&diff, expected)
        || opaque_diff_is_zero(&diff, &Expr::mul(vec![Expr::int(-1), expected.clone()]))
        || rational_eval::numerators_equal((expected, &Expr::int(0)), (after_l, after_r))
}

/// Signed prime exponents of a positive reduced fraction. Large inputs must
/// factor over small primes. Never treat a residual composite as a prime.
pub(super) fn factor_rational(r: &Rat) -> Option<Vec<(i64, i64)>> {
    let mut out = Vec::new();
    for (part, sign) in [(r.numer(), 1), (r.denom(), -1)] {
        let mut n = part.to_i64()?;
        if n <= 0 {
            return None;
        }
        let large = n > 10_000_000;
        for p in std::iter::once(2).chain((3..=10_000).step_by(2)) {
            if p * p > n {
                break;
            }
            if n % p == 0 {
                let mut multiplicity = 0;
                while n % p == 0 {
                    n /= p;
                    multiplicity += sign;
                }
                out.push((p, multiplicity));
            }
        }
        if large && n > 10_000 {
            return None;
        }
        if n > 1 {
            out.push((n, sign));
        }
    }
    Some(out)
}

pub(crate) fn flatten_signed<'a>(expr: &'a Expr, sign: i8, out: &mut Vec<(i8, &'a Expr)>) {
    match expr {
        Expr::Add(items) => items.iter().for_each(|i| flatten_signed(i, sign, out)),
        other => out.push((sign, other)),
    }
}
