#![forbid(unsafe_code)]
//! Helper parsers and polynomial arithmetic for complex-coefficient equations and
//! modulus equations under `BaseSet::Complex`.

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::eval::as_rat;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::complex::{self, CVal, norm_surd};

pub(super) const MAX_DEG: usize = 8;
const MAX_DEPTH: usize = 48;

pub(super) fn c_zero() -> CVal {
    CVal::real(QuadSurd::from_rat(&Rat::zero()))
}

pub(super) fn c_one() -> CVal {
    CVal::real(QuadSurd::from_rat(&Rat::one()))
}

pub(super) fn c_rat(n: i64) -> CVal {
    CVal::real(QuadSurd::from_rat(&Rat::from_i64(n)))
}

pub(super) fn is_c_zero(v: &CVal) -> bool {
    v.re.is_zero() && v.im.is_zero()
}

pub(super) fn contains_abs(expr: &Expr, depth: usize) -> bool {
    if depth > MAX_DEPTH {
        return true;
    }
    matches!(expr, Expr::Func(FuncKind::Abs, _)) || expr.any_child(|c| contains_abs(c, depth + 1))
}

pub(super) fn contains_real_only_non_abs(expr: &Expr, depth: usize) -> bool {
    if depth > MAX_DEPTH {
        return true;
    }
    matches!(
        expr,
        Expr::Func(
            FuncKind::Sqrt
                | FuncKind::Root
                | FuncKind::Sign
                | FuncKind::Ln
                | FuncKind::Log10
                | FuncKind::Log
                | FuncKind::Re
                | FuncKind::Im
                | FuncKind::Arg
                | FuncKind::Conj,
            _
        )
    ) || expr.any_child(|c| contains_real_only_non_abs(c, depth + 1))
}

/// Exact square root of `u + vi` in `QuadSurd[i]` when `|u + vi| ∈ Q`.
pub(super) fn complex_sqrt_exact(val: &CVal) -> Option<CVal> {
    if val.im.is_zero() {
        if !val.re.b().is_zero() {
            return None;
        }
        let r = val.re.a();
        if r.is_negative() {
            let mag = QuadSurd::from_sqrt_rat(&r.neg_val()).ok()?;
            return Some(CVal::new(QuadSurd::from_rat(&Rat::zero()), mag));
        }
        return Some(CVal::real(QuadSurd::from_sqrt_rat(r).ok()?));
    }
    let norm = norm_surd(val).ok()?;
    if !norm.b().is_zero() || !val.re.b().is_zero() {
        return None;
    }
    let r = QuadSurd::from_sqrt_rat(norm.a()).ok()?;
    if !r.b().is_zero() {
        return None;
    }
    let two = Rat::from_i64(2);
    let half_plus = r.a().checked_add(val.re.a()).ok()?.checked_div(&two).ok()?;
    let half_minus = r.a().checked_sub(val.re.a()).ok()?.checked_div(&two).ok()?;
    if half_plus.is_negative() || half_minus.is_negative() {
        return None;
    }
    let re = QuadSurd::from_sqrt_rat(&half_plus).ok()?;
    let mut im = QuadSurd::from_sqrt_rat(&half_minus).ok()?;
    if val.im.sign_real().ok()? == core::cmp::Ordering::Less {
        im = complex::neg_surd(&im).ok()?;
    }
    let cand = CVal::new(re, im);
    let sq = cand.mul(&cand).ok()?;
    (sq.re == val.re && sq.im == val.im).then_some(cand)
}

/// Detects `(z - shift)^n + c = 0` (or `= rhs`) directly for `n in 2..=8`.
pub(super) fn extract_shifted_binomial(
    problem: &Expr,
    var: &SymbolId,
) -> Option<(CVal, i64, CVal)> {
    let Expr::Rel(RelOp::Eq, left, right) = problem else {
        return None;
    };
    let residual = Expr::add(vec![
        left.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
    ]);
    let mut terms = Vec::new();
    flatten_add(&residual, &mut terms, 0)?;
    let (mut pow_term, mut const_sum) = (None, c_zero());
    for t in terms {
        if !t.free_symbols().contains(var) {
            const_sum = const_sum.add(&complex::eval(t, 0).ok()?).ok()?;
        } else if pow_term.is_none() {
            pow_term = Some(t);
        } else {
            return None;
        }
    }
    let Expr::Pow(base, exp) = pow_term? else {
        return None;
    };
    let n = as_rat(exp).filter(Rat::is_integer)?.numer().to_i64()?;
    if !(2..=MAX_DEG as i64).contains(&n) {
        return None;
    }
    let base_poly = extract_cpoly(base, var, 0)?;
    if cpoly_degree(&base_poly) != Some(1) {
        return None;
    }
    if base_poly.get(&1)? != &c_one() {
        return None;
    }
    let b = base_poly.get(&0).cloned().unwrap_or_else(c_zero);
    Some((c_zero().sub(&b).ok()?, n, c_zero().sub(&const_sum).ok()?))
}

pub(super) fn parse_modulus_eq(problem: &Expr, var: &SymbolId) -> Option<(Rat, Rat, CVal)> {
    let Expr::Rel(RelOp::Eq, left, right) = problem else {
        return None;
    };
    let residual = Expr::add(vec![
        left.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
    ]);
    let mut terms = Vec::new();
    flatten_add(&residual, &mut terms, 0)?;
    let (mut a, mut b, mut c_neg) = (Rat::zero(), Rat::zero(), c_zero());
    for term in terms {
        if !term.free_symbols().contains(var) {
            c_neg = c_neg.add(&complex::eval(term, 0).ok()?).ok()?;
        } else if let Some(coeff) = abs_var_coeff(term, var) {
            a = a.checked_add(&coeff).ok()?;
        } else {
            let coeff = lin_var_coeff(term, var)?;
            b = b.checked_add(&coeff).ok()?;
        }
    }
    if a.is_zero() || b.is_zero() || a.checked_mul(&a).ok()? != b.checked_mul(&b).ok()? {
        return None;
    }
    Some((a, b, c_zero().sub(&c_neg).ok()?))
}

fn abs_var_coeff(expr: &Expr, var: &SymbolId) -> Option<Rat> {
    if let Expr::Func(FuncKind::Abs, args) = expr
        && let [Expr::Symbol(s)] = args.as_slice()
        && s == var
    {
        return Some(Rat::one());
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let (mut coeff, mut seen) = (Rat::one(), false);
    for item in items {
        if let Expr::Func(FuncKind::Abs, args) = item
            && let [Expr::Symbol(s)] = args.as_slice()
            && s == var
            && !seen
        {
            seen = true;
        } else {
            coeff = coeff.checked_mul(&as_rat(item)?).ok()?;
        }
    }
    seen.then_some(coeff)
}

fn lin_var_coeff(expr: &Expr, var: &SymbolId) -> Option<Rat> {
    if matches!(expr, Expr::Symbol(s) if s == var) {
        return Some(Rat::one());
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let (mut coeff, mut seen) = (Rat::one(), false);
    for item in items {
        if matches!(item, Expr::Symbol(s) if s == var) && !seen {
            seen = true;
        } else {
            coeff = coeff.checked_mul(&as_rat(item)?).ok()?;
        }
    }
    seen.then_some(coeff)
}

pub(super) fn extract_equation_cpoly(
    problem: &Expr,
    var: &SymbolId,
) -> Option<BTreeMap<usize, CVal>> {
    let Expr::Rel(RelOp::Eq, left, right) = problem else {
        return None;
    };
    let residual = Expr::add(vec![
        left.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
    ]);
    extract_cpoly(&residual, var, 0)
}

fn extract_cpoly(expr: &Expr, var: &SymbolId, depth: usize) -> Option<BTreeMap<usize, CVal>> {
    if depth > MAX_DEPTH {
        return None;
    }
    let next = depth + 1;
    if !expr.free_symbols().contains(var) {
        let c = complex::eval(expr, 0).ok()?;
        let mut out: BTreeMap<usize, CVal> = BTreeMap::new();
        if !is_c_zero(&c) {
            out.insert(0, c);
        }
        return Some(out);
    }
    match expr {
        Expr::Symbol(s) if s == var => Some(BTreeMap::from([(1, c_one())])),
        Expr::Add(items) => {
            let mut acc = BTreeMap::new();
            for item in items {
                add_cpoly(&mut acc, &extract_cpoly(item, var, next)?)?;
            }
            Some(acc)
        }
        Expr::Mul(items) => {
            let mut acc = BTreeMap::from([(0, c_one())]);
            for item in items {
                acc = mul_cpoly(&acc, &extract_cpoly(item, var, next)?)?;
            }
            Some(acc)
        }
        Expr::Pow(base, exp) => {
            let n = as_rat(exp).filter(Rat::is_integer)?.numer().to_i64()?;
            if !(0..=MAX_DEG as i64).contains(&n) {
                return None;
            }
            let base_p = extract_cpoly(base, var, next)?;
            let mut acc = BTreeMap::from([(0, c_one())]);
            for _ in 0..n {
                acc = mul_cpoly(&acc, &base_p)?;
            }
            Some(acc)
        }
        _ => None,
    }
}

fn add_cpoly(acc: &mut BTreeMap<usize, CVal>, other: &BTreeMap<usize, CVal>) -> Option<()> {
    for (deg, c) in other {
        let sum = match acc.get(deg) {
            Some(prev) => prev.add(c).ok()?,
            None => c.clone(),
        };
        if is_c_zero(&sum) {
            acc.remove(deg);
        } else {
            acc.insert(*deg, sum);
        }
    }
    Some(())
}

fn mul_cpoly(
    left: &BTreeMap<usize, CVal>,
    right: &BTreeMap<usize, CVal>,
) -> Option<BTreeMap<usize, CVal>> {
    let mut out: BTreeMap<usize, CVal> = BTreeMap::new();
    for (d1, c1) in left {
        for (d2, c2) in right {
            let deg = d1.checked_add(*d2)?;
            if deg > MAX_DEG {
                return None;
            }
            let prod = c1.mul(c2).ok()?;
            let sum = match out.get(&deg) {
                Some(prev) => prev.add(&prod).ok()?,
                None => prod,
            };
            if is_c_zero(&sum) {
                out.remove(&deg);
            } else {
                out.insert(deg, sum);
            }
        }
    }
    Some(out)
}

pub(super) fn cpoly_degree(poly: &BTreeMap<usize, CVal>) -> Option<usize> {
    poly.keys().next_back().copied()
}

fn flatten_add<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>, depth: usize) -> Option<()> {
    if depth > MAX_DEPTH {
        return None;
    }
    match expr {
        Expr::Add(items) => {
            for item in items {
                flatten_add(item, out, depth + 1)?;
            }
        }
        other => out.push(other),
    }
    Some(())
}
