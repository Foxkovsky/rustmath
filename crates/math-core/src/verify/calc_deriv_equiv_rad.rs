//! Exact rational-function equivalence modulo odd-root relations `r^d = u` (`d >= 3` odd).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::{Monomial, MultiPoly};

use super::calc_deriv_equiv::{exact_int, exact_odd_degree};
use super::exact_eval;

const MAX_DEPTH: usize = 48;
const MAX_TERMS: usize = 512;

type Frac = (MultiPoly, MultiPoly);

/// Proves rational equivalence modulo unconditional odd-root relations `r^d = u` (`d >= 3` odd).
pub(super) fn odd_root_poly_equiv(a: &Expr, b: &Expr) -> Option<bool> {
    let mut roots: BTreeMap<SymbolId, (u32, Frac)> = BTreeMap::new();
    let lhs = to_odd_root_frac(a, &mut roots, 0)?;
    let rhs = to_odd_root_frac(b, &mut roots, 0)?;
    if roots.is_empty() {
        return None;
    }
    let lhs_den = reduce_odd_roots(&lhs.1, &roots)?;
    let rhs_den = reduce_odd_roots(&rhs.1, &roots)?;
    if lhs_den.is_zero() || rhs_den.is_zero() {
        return Some(false);
    }
    if lhs.0.terms().len().saturating_mul(rhs.1.terms().len()) > MAX_TERMS * 4
        || rhs.0.terms().len().saturating_mul(lhs.1.terms().len()) > MAX_TERMS * 4
    {
        return None;
    }
    let cross_l = lhs.0.checked_mul(&rhs.1).ok()?;
    let cross_r = rhs.0.checked_mul(&lhs.1).ok()?;
    if cross_l.terms().len() > MAX_TERMS || cross_r.terms().len() > MAX_TERMS {
        return None;
    }
    let diff = cross_l.checked_sub(&cross_r).ok()?;
    Some(reduce_odd_roots(&diff, &roots)?.is_zero())
}

fn to_odd_root_frac(
    expr: &Expr,
    roots: &mut BTreeMap<SymbolId, (u32, Frac)>,
    depth: usize,
) -> Option<Frac> {
    if depth > MAX_DEPTH {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::Int(v) => Some((
            MultiPoly::constant(Rat::from_int(v.clone())),
            MultiPoly::one(),
        )),
        Expr::Rat(v) => Some((MultiPoly::constant(v.clone()), MultiPoly::one())),
        Expr::Symbol(s) => Some((
            MultiPoly::var(SymbolId::new(format!("v:{s}"))),
            MultiPoly::one(),
        )),
        Expr::Add(items) => add_odd_root_fracs(items, roots, next),
        Expr::Mul(items) => mul_odd_root_fracs(items, roots, next),
        Expr::Pow(base, exp) => pow_odd_root_frac(expr, base, exp, roots, next),
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            if let Some(d) = exact_odd_degree(&args[0]).and_then(|v| u32::try_from(v).ok()) {
                let root = odd_root_atom(d, &args[1], roots, next)?;
                return Some((root, MultiPoly::one()));
            }
            Some((
                MultiPoly::var(SymbolId::new(format!("o:{expr:?}"))),
                MultiPoly::one(),
            ))
        }
        other => Some((
            MultiPoly::var(SymbolId::new(format!("o:{other:?}"))),
            MultiPoly::one(),
        )),
    }
}

fn add_odd_root_fracs(
    items: &[Expr],
    roots: &mut BTreeMap<SymbolId, (u32, Frac)>,
    depth: usize,
) -> Option<Frac> {
    let mut acc = (MultiPoly::zero(), MultiPoly::one());
    for item in items {
        let term = to_odd_root_frac(item, roots, depth)?;
        let left = acc.0.checked_mul(&term.1).ok()?;
        let right = term.0.checked_mul(&acc.1).ok()?;
        let n = left.checked_add(&right).ok()?;
        let d = acc.1.checked_mul(&term.1).ok()?;
        if n.terms().len() > MAX_TERMS || d.terms().len() > MAX_TERMS {
            return None;
        }
        acc = (n, d);
    }
    Some(acc)
}

fn mul_odd_root_fracs(
    items: &[Expr],
    roots: &mut BTreeMap<SymbolId, (u32, Frac)>,
    depth: usize,
) -> Option<Frac> {
    let mut acc = (MultiPoly::one(), MultiPoly::one());
    for item in items {
        let term = to_odd_root_frac(item, roots, depth)?;
        let n = acc.0.checked_mul(&term.0).ok()?;
        let d = acc.1.checked_mul(&term.1).ok()?;
        if n.terms().len() > MAX_TERMS || d.terms().len() > MAX_TERMS {
            return None;
        }
        acc = (n, d);
    }
    Some(acc)
}

fn pow_odd_root_frac(
    full: &Expr,
    base: &Expr,
    exp: &Expr,
    roots: &mut BTreeMap<SymbolId, (u32, Frac)>,
    depth: usize,
) -> Option<Frac> {
    if let Some(k) = exact_int(exp) {
        let p = u32::try_from(k.unsigned_abs()).ok().filter(|&p| p <= 12)?;
        let (n, d) = to_odd_root_frac(base, roots, depth)?;
        let np = n.checked_pow(p).ok()?;
        let dp = d.checked_pow(p).ok()?;
        if np.terms().len() > MAX_TERMS || dp.terms().len() > MAX_TERMS {
            return None;
        }
        return Some(if k < 0 { (dp, np) } else { (np, dp) });
    }
    if let Some(r) = exact_eval::constant_rational(exp)
        && let Some(d) = r.denom().to_i64().filter(|&d| d >= 3 && d % 2 == 1)
        && let Some(num) = r.numer().to_i64()
    {
        let root = odd_root_atom(u32::try_from(d).ok()?, base, roots, depth)?;
        let p = u32::try_from(num.unsigned_abs())
            .ok()
            .filter(|&p| p <= 12)?;
        let rp = root.checked_pow(p).ok()?;
        return Some(if num < 0 {
            (MultiPoly::one(), rp)
        } else {
            (rp, MultiPoly::one())
        });
    }
    Some((
        MultiPoly::var(SymbolId::new(format!("o:{full:?}"))),
        MultiPoly::one(),
    ))
}

fn odd_root_atom(
    deg: u32,
    radicand: &Expr,
    roots: &mut BTreeMap<SymbolId, (u32, Frac)>,
    depth: usize,
) -> Option<MultiPoly> {
    let rad_frac = to_odd_root_frac(radicand, roots, depth)?;
    let key = SymbolId::new(format!("r{deg}:{:?}/{:?}", rad_frac.0, rad_frac.1));
    roots.entry(key.clone()).or_insert((deg, rad_frac));
    Some(MultiPoly::var(key))
}

fn reduce_odd_roots(
    poly: &MultiPoly,
    roots: &BTreeMap<SymbolId, (u32, Frac)>,
) -> Option<MultiPoly> {
    let mut num = poly.clone();
    let mut den = MultiPoly::one();
    for _ in 0..8 {
        let (next_num, step_den, changed) = reduce_odd_roots_pass(&num, roots)?;
        num = next_num;
        den = den.checked_mul(&step_den).ok()?;
        if !changed {
            break;
        }
    }
    (!den.is_zero()).then_some(num)
}

fn reduce_odd_roots_pass(
    num: &MultiPoly,
    roots: &BTreeMap<SymbolId, (u32, Frac)>,
) -> Option<(MultiPoly, MultiPoly, bool)> {
    let mut changed = false;
    let mut next_num = MultiPoly::zero();
    let mut step_den = MultiPoly::one();
    for (mon, coeff) in num.terms() {
        let mut rem_mon = Monomial::new();
        let mut term_num = MultiPoly::constant(coeff.clone());
        let mut term_den = MultiPoly::one();
        for (var, &pow) in mon {
            if let Some(&(deg, (ref r_num, ref r_den))) = roots.get(var)
                && pow >= deg
            {
                changed = true;
                let (q, r) = (pow / deg, pow % deg);
                if r > 0 {
                    rem_mon.insert(var.clone(), r);
                }
                term_num = term_num.checked_mul(&r_num.checked_pow(q).ok()?).ok()?;
                term_den = term_den.checked_mul(&r_den.checked_pow(q).ok()?).ok()?;
            } else {
                rem_mon.insert(var.clone(), pow);
            }
        }
        let mut single = BTreeMap::new();
        single.insert(rem_mon, Rat::one());
        term_num = term_num
            .checked_mul(&MultiPoly::from_terms(single).ok()?)
            .ok()?;
        if term_den == step_den {
            next_num = next_num.checked_add(&term_num).ok()?;
        } else {
            let left = next_num.checked_mul(&term_den).ok()?;
            let right = term_num.checked_mul(&step_den).ok()?;
            next_num = left.checked_add(&right).ok()?;
            step_den = step_den.checked_mul(&term_den).ok()?;
        }
        if next_num.terms().len() > MAX_TERMS || step_den.terms().len() > MAX_TERMS {
            return None;
        }
    }
    Some((next_num, step_den, changed))
}
