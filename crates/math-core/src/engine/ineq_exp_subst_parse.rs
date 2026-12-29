//! Expression parsing helpers for exponential substitution inequalities.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::Rat;

use super::exp_subst_common::{const_base_primes, eval_const_rat, scale_vec, vec_to_const_rat};
use super::log_eq_ext::flatten_add;
use super::poly_extract::num_error;

pub(super) type PrimeVec = BTreeMap<i64, Rat>;

fn parse_exp_term(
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
