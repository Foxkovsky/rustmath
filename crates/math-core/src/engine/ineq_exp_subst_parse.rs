//! Expression parsing helpers for exponential substitution inequalities.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::exp_subst_common::{
    const_base_primes, eval_const_rat, scale_vec, vec_ratio, vec_to_const_rat,
};
use super::log_eq_ext::flatten_add;
use super::poly_extract::num_error;

pub(super) type PrimeVec = BTreeMap<i64, Rat>;

pub(super) fn root_multiplicity(poly: &UniPoly, root: &Rat) -> Result<usize, Unsupported> {
    let lin = UniPoly::from_coeffs(vec![root.neg_val(), Rat::one()])?;
    let (mut cur, mut m) = (poly.clone(), 0usize);
    while m < 6 {
        let (q, rem) = cur.checked_div_rem(&lin)?;
        if !rem.is_zero() {
            break;
        }
        cur = q;
        m += 1;
    }
    Ok(m.max(1))
}

pub(super) fn poly_of_exp_expr(
    expr: &Expr,
    var: &SymbolId,
    shared_u: &mut Option<Expr>,
    unit: &mut Option<PrimeVec>,
) -> Option<UniPoly> {
    let mut raw = Vec::new();
    flatten_signed(expr, &Rat::one(), &mut raw).ok()?;
    let mut parsed = Vec::new();
    for (s, term) in raw {
        if matches!(term, Expr::Int(ref v) if v.is_zero()) {
            continue;
        }
        parsed.push(parse_exp_term(&term, &s, var, shared_u)?);
    }
    if parsed.is_empty() {
        return None;
    }
    let unit_vec = match unit {
        Some(prev) => prev.clone(),
        None => {
            let first = parsed.iter().find(|(_, v)| !v.is_empty())?.1.clone();
            let u_gt_one = normalize_unit_gt_one(&first)?;
            *unit = Some(u_gt_one.clone());
            u_gt_one
        }
    };
    assemble_poly_t(parsed, &unit_vec)
}

fn assemble_poly_t(parsed: Vec<(Rat, PrimeVec)>, unit_vec: &PrimeVec) -> Option<UniPoly> {
    let (mut min_d, mut max_d, mut entries) = (0i64, 0i64, Vec::new());
    for (c, v) in parsed {
        let r = vec_ratio(&v, unit_vec)?;
        let d = r.is_integer().then(|| r.numer().to_i64()).flatten()?;
        min_d = min_d.min(d);
        max_d = max_d.max(d);
        entries.push((d, c));
    }
    let span = usize::try_from(max_d - min_d).ok()?;
    if span == 0 || span > 4 {
        return None;
    }
    let mut coeffs = vec![Rat::zero(); span + 1];
    for (d, c) in entries {
        let idx = usize::try_from(d - min_d).ok()?;
        coeffs[idx] = coeffs[idx].checked_add(&c).ok()?;
    }
    UniPoly::from_coeffs(coeffs).ok()
}

pub(super) fn normalize_unit_gt_one(pv: &PrimeVec) -> Option<PrimeVec> {
    let mut lcm_den = 1i64;
    for r in pv.values() {
        let den = r.denom().to_i64()?;
        lcm_den = (lcm_den / gcd_i64(lcm_den, den)).checked_mul(den)?;
    }
    let (mut ints, mut g) = (Vec::new(), 0i64);
    for (&p, r) in pv {
        let v = r
            .checked_mul(&Rat::from_i64(lcm_den))
            .ok()?
            .numer()
            .to_i64()?;
        g = gcd_i64(g, v);
        ints.push((p, v));
    }
    if g <= 0 {
        return None;
    }
    let (mut out, mut log_val) = (BTreeMap::new(), 0.0f64);
    for (p, v) in ints {
        let e = v / g;
        log_val += (e as f64) * (p as f64).ln();
        out.insert(p, Rat::from_i64(e));
    }
    if log_val.abs() < 1e-12 {
        return None;
    }
    if log_val < 0.0 {
        out = scale_vec(&out, &Rat::from_i64(-1))?;
    }
    Some(out)
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

pub(super) fn parse_exp_term(
    term: &Expr,
    scale: &Rat,
    var: &SymbolId,
    shared_u: &mut Option<Expr>,
) -> Option<(Rat, PrimeVec)> {
    let (mut coeff, mut u_vec) = (scale.clone(), BTreeMap::new());
    let mut factors = Vec::new();
    flatten_mul(term, &mut factors);
    for f in factors {
        if let Some(r) = eval_const_rat(&f) {
            coeff = coeff.checked_mul(&r).ok()?;
            continue;
        }
        let Expr::Pow(b, e) = f else { return None };
        let bp = const_base_primes(&b)?;
        let (slope, u, shift) = split_linear_u(&e, var)?;
        if !shift.is_zero() {
            coeff = coeff
                .checked_mul(&vec_to_const_rat(&scale_vec(&bp, &shift)?)?)
                .ok()?;
        }
        if !slope.is_zero() {
            match shared_u {
                Some(prev) if *prev != u => return None,
                None => *shared_u = Some(u),
                _ => {}
            }
            add_scaled_vec(&mut u_vec, &bp, &slope)?;
        }
    }
    Some((coeff, u_vec))
}

fn add_scaled_vec(dst: &mut PrimeVec, src: &PrimeVec, slope: &Rat) -> Option<()> {
    for (&p, m) in src {
        let d = m.checked_mul(slope).ok()?;
        let next = dst
            .get(&p)
            .cloned()
            .unwrap_or_else(Rat::zero)
            .checked_add(&d)
            .ok()?;
        if next.is_zero() {
            dst.remove(&p);
        } else {
            dst.insert(p, next);
        }
    }
    Some(())
}

pub(super) fn parse_simple_x_exp(
    term: &Expr,
    scale: &Rat,
    var: &SymbolId,
) -> Option<(Rat, PrimeVec)> {
    let mut u = Some(Expr::Symbol(var.clone()));
    parse_exp_term(term, scale, var, &mut u)
}

fn split_linear_u(exp: &Expr, var: &SymbolId) -> Option<(Rat, Expr, Rat)> {
    let c = canon(exp).ok()?;
    let mut items = Vec::new();
    flatten_add(&c, &mut items);
    let (mut shift, mut vars) = (Rat::zero(), Vec::new());
    for item in items {
        if let Some(r) = eval_const_rat(item) {
            shift = shift.checked_add(&r).ok()?;
        } else if item.free_symbols().contains(var) {
            vars.push(item.clone());
        } else {
            return None;
        }
    }
    if vars.is_empty() {
        return Some((Rat::zero(), Expr::int(0), shift));
    }
    let v = if vars.len() == 1 {
        vars.remove(0)
    } else {
        Expr::add(vars)
    };
    let (slope, core) = split_const_scale(&v)?;
    Some((slope, canon(&core).ok()?, shift))
}

fn split_const_scale(expr: &Expr) -> Option<(Rat, Expr)> {
    let Expr::Mul(fs) = expr else {
        return Some((Rat::one(), expr.clone()));
    };
    let (mut s, mut rest) = (Rat::one(), Vec::new());
    for f in fs {
        if let Some(r) = eval_const_rat(f) {
            s = s.checked_mul(&r).ok()?;
        } else {
            rest.push(f.clone());
        }
    }
    let core = if rest.len() == 1 {
        rest.remove(0)
    } else {
        Expr::mul(rest)
    };
    Some((s, core))
}

fn flatten_mul(expr: &Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::Mul(xs) => xs.iter().for_each(|x| flatten_mul(x, out)),
        _ => out.push(expr.clone()),
    }
}

pub(super) fn flatten_signed(
    expr: &Expr,
    scale: &Rat,
    out: &mut Vec<(Rat, Expr)>,
) -> Result<(), Unsupported> {
    match expr {
        Expr::Add(xs) => {
            for x in xs {
                flatten_signed(x, scale, out)?;
            }
            Ok(())
        }
        Expr::Mul(fs) => {
            let (mut r, mut add, mut others) = (scale.clone(), None, 0usize);
            for f in fs {
                if let Some(c) = eval_const_rat(f) {
                    r = r.checked_mul(&c).map_err(num_error)?;
                } else if matches!(f, Expr::Add(_)) && add.is_none() {
                    add = Some(f);
                } else {
                    others += 1;
                }
            }
            if let Some(a) = add
                && others == 0
            {
                return flatten_signed(a, &r, out);
            }
            out.push((scale.clone(), expr.clone()));
            Ok(())
        }
        _ => {
            out.push((scale.clone(), expr.clone()));
            Ok(())
        }
    }
}

pub(super) fn split_frac(expr: &Expr) -> Option<(Expr, Expr)> {
    let Expr::Mul(xs) = expr else {
        if let Expr::Pow(b, e) = expr
            && eval_const_rat(e).is_some_and(|r| r == Rat::from_i64(-1))
        {
            return Some((Expr::int(1), b.as_ref().clone()));
        }
        return None;
    };
    let (mut nums, mut dens) = (Vec::new(), Vec::new());
    for x in xs {
        if let Expr::Pow(b, e) = x
            && eval_const_rat(e).is_some_and(|r| r == Rat::from_i64(-1))
        {
            dens.push(b.as_ref().clone());
        } else {
            nums.push(x.clone());
        }
    }
    if dens.len() != 1 {
        return None;
    }
    let num = match nums.len() {
        0 => Expr::int(1),
        1 => nums.remove(0),
        _ => Expr::mul(nums),
    };
    Some((num, dens.remove(0)))
}
