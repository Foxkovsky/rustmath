//! Exact rational-function equivalence modulo odd-root relations `r^d = u` (`d >= 3` odd).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Domain, Expr, FuncKind, MathConst, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::multivar::{Monomial, MultiPoly};

use super::calc_deriv_equiv::{exact_int, exact_odd_degree, nonzero_under};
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
    for (_, (_, r_den)) in roots.values() {
        if !is_guaranteed_unit(r_den, &roots, 0) || reduce_odd_roots(r_den, &roots)?.is_zero() {
            return Some(false);
        }
    }
    if !is_guaranteed_unit(&lhs.1, &roots, 0) || !is_guaranteed_unit(&rhs.1, &roots, 0) {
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
        if k < 0 && (!is_guaranteed_unit(&n, roots, 0) || reduce_odd_roots(&n, roots)?.is_zero()) {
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
        if num < 0
            && (!is_guaranteed_unit(&rp, roots, 0) || reduce_odd_roots(&rp, roots)?.is_zero())
        {
            return None;
        }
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
    if !is_guaranteed_unit(&rad_frac.1, roots, 0) || reduce_odd_roots(&rad_frac.1, roots)?.is_zero()
    {
        return None;
    }
    let key = SymbolId::new(format!("r{deg}:{:?}/{:?}", rad_frac.0, rad_frac.1));
    roots.entry(key.clone()).or_insert((deg, rad_frac));
    Some(MultiPoly::var(key))
}

fn reduce_odd_roots(
    poly: &MultiPoly,
    roots: &BTreeMap<SymbolId, (u32, Frac)>,
) -> Option<MultiPoly> {
    reduce_odd_roots_depth(poly, roots, 0)
}

fn reduce_odd_roots_depth(
    poly: &MultiPoly,
    roots: &BTreeMap<SymbolId, (u32, Frac)>,
    depth: usize,
) -> Option<MultiPoly> {
    if depth > 4 {
        return None;
    }
    let mut num = poly.clone();
    let mut den = MultiPoly::one();
    let mut converged = false;
    for _ in 0..8 {
        let (next_num, step_den, changed) = reduce_odd_roots_pass(&num, roots)?;
        num = next_num;
        den = den.checked_mul(&step_den).ok()?;
        if den.terms().len() > MAX_TERMS {
            return None;
        }
        if !changed {
            converged = true;
            break;
        }
    }
    if !converged || den.is_zero() || !is_guaranteed_unit(&den, roots, 0) {
        return None;
    }
    if den != MultiPoly::one() && reduce_odd_roots_depth(&den, roots, depth + 1)?.is_zero() {
        return None;
    }
    Some(num)
}

/// True only when `poly` is provably a unit (non-zero-divisor) in `Q(vars)[r_i]/(r_i^d_i - u_i)`:
/// either a nonzero root-free polynomial in `Q[vars]`, or a single monomial whose root variables
/// all have provably unit radicand numerators and denominators.
fn is_guaranteed_unit(
    poly: &MultiPoly,
    roots: &BTreeMap<SymbolId, (u32, Frac)>,
    depth: usize,
) -> bool {
    if depth > 4 || poly.is_zero() {
        return false;
    }
    let has_root = poly
        .terms()
        .keys()
        .any(|mon| mon.keys().any(|v| roots.contains_key(v)));
    if !has_root {
        return true;
    }
    if poly.terms().len() != 1 {
        return false;
    }
    let Some(mon) = poly.terms().keys().next() else {
        return false;
    };
    mon.keys().all(|v| match roots.get(v) {
        Some((_, (r_num, r_den))) => {
            is_guaranteed_unit(r_num, roots, depth + 1)
                && is_guaranteed_unit(r_den, roots, depth + 1)
        }
        None => true,
    })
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

/// Exact real identity (guarded by `c != 0` in `domain`):
/// - `(u + v / c^2)^(1/2)  = sqrt(u*c^2 + v) / |c|`
/// - `(u + v / c^2)^(-1/2) = |c| * (u*c^2 + v)^(-1/2)`.
pub(super) fn sqrt_pull_sq_denom(
    rad: &Expr,
    reciprocal: bool,
    domain: Option<&Domain>,
) -> Option<Expr> {
    let dom = domain?;
    let Expr::Add(terms) = rad else {
        return None;
    };
    let denom_base = terms.iter().find_map(find_neg_square_factor)?;
    if exact_int(&denom_base) == Some(0) || !nonzero_under(dom, &denom_base) {
        return None;
    }
    let sq = Expr::pow(denom_base.clone(), Expr::int(2));
    let scaled: Vec<Expr> = terms
        .iter()
        .map(|t| cancel_sq_denom(t, &denom_base, &sq))
        .collect();
    let num = Expr::add(scaled);
    let abs_c = Expr::func(FuncKind::Abs, vec![denom_base]);
    Some(if reciprocal {
        Expr::mul(vec![
            abs_c,
            Expr::pow(Expr::func(FuncKind::Sqrt, vec![num]), Expr::int(-1)),
        ])
    } else {
        Expr::mul(vec![
            Expr::func(FuncKind::Sqrt, vec![num]),
            Expr::pow(abs_c, Expr::int(-1)),
        ])
    })
}

fn find_neg_square_factor(term: &Expr) -> Option<Expr> {
    let factors = match term {
        Expr::Mul(items) => items.as_slice(),
        other => std::slice::from_ref(other),
    };
    for f in factors {
        if let Expr::Pow(b, e) = f
            && exact_int(e) == Some(-2)
        {
            return Some((**b).clone());
        }
    }
    None
}

fn cancel_sq_denom(term: &Expr, base: &Expr, sq: &Expr) -> Expr {
    let factors = match term {
        Expr::Mul(items) => items.as_slice(),
        other => std::slice::from_ref(other),
    };
    let mut removed = false;
    let mut out = Vec::new();
    for f in factors {
        if !removed
            && let Expr::Pow(b, e) = f
            && b.as_ref() == base
            && exact_int(e) == Some(-2)
        {
            removed = true;
            continue;
        }
        out.push(f.clone());
    }
    if removed {
        return match out.len() {
            0 => Expr::int(1),
            1 => out.remove(0),
            _ => Expr::mul(out),
        };
    }
    Expr::mul(vec![sq.clone(), term.clone()])
}

/// Exact unconditional phase-shift identities `sin(u ± pi/2) = ±cos(u)` and
/// `cos(u ± pi/2) = ∓sin(u)` over `R`.
pub(super) fn phase_shift_half_pi(kind: FuncKind, arg: &Expr) -> Option<Expr> {
    let Expr::Add(terms) = arg else {
        return None;
    };
    let half = Rat::new(Int::from_i64(1), Int::from_i64(2)).ok()?;
    let neg_half = Rat::new(Int::from_i64(-1), Int::from_i64(2)).ok()?;
    let idx = terms
        .iter()
        .position(|t| pi_coeff(t).is_some_and(|r| r == half || r == neg_half))?;
    let plus = pi_coeff(&terms[idx])?.is_positive();
    let mut rest: Vec<Expr> = terms
        .iter()
        .enumerate()
        .filter(|&(i, _)| i != idx)
        .map(|(_, e)| e.clone())
        .collect();
    let u = match rest.len() {
        0 => return None,
        1 => rest.remove(0),
        _ => Expr::add(rest),
    };
    let (co, neg) = match (kind, plus) {
        (FuncKind::Sin, true) => (FuncKind::Cos, false),
        (FuncKind::Sin, false) => (FuncKind::Cos, true),
        (FuncKind::Cos, true) => (FuncKind::Sin, true),
        (FuncKind::Cos, false) => (FuncKind::Sin, false),
        _ => return None,
    };
    let res = Expr::func(co, vec![u]);
    Some(if neg {
        Expr::mul(vec![Expr::int(-1), res])
    } else {
        res
    })
}

fn pi_coeff(expr: &Expr) -> Option<Rat> {
    if matches!(expr, Expr::Const(MathConst::Pi)) {
        return Some(Rat::one());
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut coeff = Rat::one();
    let mut saw_pi = false;
    for item in items {
        if matches!(item, Expr::Const(MathConst::Pi)) && !saw_pi {
            saw_pi = true;
        } else {
            let r = exact_eval::constant_rational(item)?;
            coeff = coeff.checked_mul(&r).ok()?;
        }
    }
    saw_pi.then_some(coeff)
}

pub(super) fn guarded_power(
    e: &Expr,
    d: i64,
    domain: Option<&crate::ast::Domain>,
    square_root: bool,
) -> Option<Expr> {
    let dom = domain?;
    let Expr::Pow(base, power) = e else {
        return None;
    };
    let n = super::calc_deriv_equiv::exact_int(power)?;
    if n == 0
        || (square_root && (n < 0 || n % 2 == 0))
        || (n < 0 && !super::calc_deriv_equiv::nonzero_under(dom, base))
    {
        return None;
    }
    super::domain_check_imply::covers_set(
        dom,
        &std::collections::BTreeSet::from([crate::ast::Constraint::NonNegative((**base).clone())]),
    )
    .ok()?;
    Some(Expr::pow((**base).clone(), Expr::rat(n, d)))
}

pub(super) fn normalize_log_base(
    u: &Expr,
    b: &Expr,
    domain: Option<&crate::ast::Domain>,
) -> Option<Expr> {
    let dom = domain?;
    let ok_u = super::calc_deriv_equiv::positive_under(dom, u);
    let ok_b = super::calc_deriv_equiv::positive_under(dom, b)
        && super::calc_deriv_equiv::nonzero_under(dom, &Expr::add(vec![b.clone(), Expr::int(-1)]));
    (ok_u && ok_b).then(|| {
        Expr::mul(vec![
            Expr::ln(u.clone()),
            Expr::pow(Expr::ln(b.clone()), Expr::int(-1)),
        ])
    })
}
