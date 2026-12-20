//! Exact arithmetic in `Q(sqrt(d))[sqrt(g)]` for single-sqrt rational inequalities.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

/// Exact element `a + b * sqrt(g)` with `a, b, g` in `QuadSurd` and `g >= 0`.
#[derive(Clone)]
pub(super) struct RadVal {
    pub(super) a: QuadSurd,
    pub(super) b: QuadSurd,
}

pub(super) fn sign_rad(v: &RadVal, g: &QuadSurd) -> Option<Ordering> {
    let gs = g.sign_real().ok()?;
    if gs == Ordering::Less {
        return None;
    }
    if gs == Ordering::Equal {
        return v.a.sign_real().ok();
    }
    let (sa, sb) = (v.a.sign_real().ok()?, v.b.sign_real().ok()?);
    if sb == Ordering::Equal {
        return Some(sa);
    }
    if sa == Ordering::Equal || sa == sb {
        return Some(sb);
    }
    let a2 = v.a.checked_pow(2).ok()?;
    let b2g = v.b.checked_pow(2).ok()?.checked_mul(g).ok()?;
    Some(match a2.cmp_real(&b2g).ok()? {
        Ordering::Equal => Ordering::Equal,
        Ordering::Greater => sa,
        Ordering::Less => sb,
    })
}

fn mul_rad(x: &RadVal, y: &RadVal, g: &QuadSurd) -> Option<RadVal> {
    let na =
        x.a.checked_mul(&y.a)
            .ok()?
            .checked_add(&x.b.checked_mul(&y.b).ok()?.checked_mul(g).ok()?)
            .ok()?;
    let nb =
        x.a.checked_mul(&y.b)
            .ok()?
            .checked_add(&x.b.checked_mul(&y.a).ok()?)
            .ok()?;
    Some(RadVal { a: na, b: nb })
}

fn inv_rad(v: &RadVal, g: &QuadSurd) -> Option<RadVal> {
    if sign_rad(v, g)? == Ordering::Equal {
        return None;
    }
    let conj = RadVal {
        a: v.a.clone(),
        b: v.b
            .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
            .ok()?,
    };
    if sign_rad(&conj, g)? == Ordering::Equal {
        let two_a =
            v.a.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2)))
                .ok()?;
        let inv = QuadSurd::from_rat(&Rat::one()).checked_div(&two_a).ok()?;
        return Some(RadVal {
            a: inv,
            b: QuadSurd::from_rat(&Rat::zero()),
        });
    }
    let norm =
        v.a.checked_pow(2)
            .ok()?
            .checked_sub(&v.b.checked_pow(2).ok()?.checked_mul(g).ok()?)
            .ok()?;
    Some(RadVal {
        a: conj.a.checked_div(&norm).ok()?,
        b: conj.b.checked_div(&norm).ok()?,
    })
}

fn pow_rad(v: &RadVal, exp: i32, g: &QuadSurd) -> Option<RadVal> {
    if !(-7..=7).contains(&exp) {
        return None;
    }
    if exp == 0 {
        return Some(RadVal {
            a: QuadSurd::from_rat(&Rat::one()),
            b: QuadSurd::from_rat(&Rat::zero()),
        });
    }
    let base = if exp < 0 { inv_rad(v, g)? } else { v.clone() };
    let mut acc = base.clone();
    for _ in 1..exp.unsigned_abs() {
        acc = mul_rad(&acc, &base, g)?;
    }
    Some(acc)
}

pub(super) fn half_int_exp(expr: &Expr) -> Option<i32> {
    let r = as_rat(expr)?;
    let k2 = r.checked_mul(&Rat::from_i64(2)).ok()?;
    let v = k2.is_integer().then(|| k2.numer().to_i64()).flatten()?;
    (v % 2 != 0 && (-7..=7).contains(&v))
        .then(|| i32::try_from(v).ok())
        .flatten()
}

pub(super) fn eval_rad_val(
    expr: &Expr,
    var: &SymbolId,
    rad_norm: &Expr,
    pt: &QuadSurd,
    g: &QuadSurd,
) -> Option<RadVal> {
    if let Some(r) = as_rat(expr) {
        return Some(RadVal {
            a: QuadSurd::from_rat(&r),
            b: QuadSurd::from_rat(&Rat::zero()),
        });
    }
    match expr {
        Expr::Symbol(s) if s == var => Some(RadVal {
            a: pt.clone(),
            b: QuadSurd::from_rat(&Rat::zero()),
        }),
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            (canon(&args[0]).ok().as_ref() == Some(rad_norm)).then(|| RadVal {
                a: QuadSurd::from_rat(&Rat::zero()),
                b: QuadSurd::from_rat(&Rat::one()),
            })
        }
        Expr::Add(xs) => {
            let mut acc = RadVal {
                a: QuadSurd::from_rat(&Rat::zero()),
                b: QuadSurd::from_rat(&Rat::zero()),
            };
            for x in xs {
                let v = eval_rad_val(x, var, rad_norm, pt, g)?;
                acc.a = acc.a.checked_add(&v.a).ok()?;
                acc.b = acc.b.checked_add(&v.b).ok()?;
            }
            Some(acc)
        }
        Expr::Mul(xs) => {
            let mut acc = RadVal {
                a: QuadSurd::from_rat(&Rat::one()),
                b: QuadSurd::from_rat(&Rat::zero()),
            };
            for x in xs {
                let v = eval_rad_val(x, var, rad_norm, pt, g)?;
                acc = mul_rad(&acc, &v, g)?;
            }
            Some(acc)
        }
        Expr::Pow(base, exp) => {
            if let Some(k) = as_rat(exp)
                .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                .and_then(|v| i32::try_from(v).ok())
            {
                return pow_rad(&eval_rad_val(base, var, rad_norm, pt, g)?, k, g);
            }
            let k2 = half_int_exp(exp)?;
            if canon(base).ok().as_ref() != Some(rad_norm) {
                return None;
            }
            let u = RadVal {
                a: QuadSurd::from_rat(&Rat::zero()),
                b: QuadSurd::from_rat(&Rat::one()),
            };
            pow_rad(&u, k2, g)
        }
        _ => None,
    }
}

fn contains_func(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(_, _)) || expr.any_child(contains_func)
}

fn record_rad(inner: &Expr, var: &SymbolId, found: &mut Option<Expr>) -> bool {
    if !inner.free_symbols().contains(var) || contains_func(inner) {
        return false;
    }
    let Ok(norm) = canon(inner) else {
        return false;
    };
    match found {
        None => {
            *found = Some(norm);
            true
        }
        Some(prev) => *prev == norm,
    }
}

pub(super) fn collect_single_sqrt(expr: &Expr, var: &SymbolId, found: &mut Option<Expr>) -> bool {
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Symbol(_) => true,
        Expr::Add(xs) | Expr::Mul(xs) => xs.iter().all(|x| collect_single_sqrt(x, var, found)),
        Expr::Pow(b, e) => {
            if as_rat(e).is_some_and(|r| r.is_integer()) {
                collect_single_sqrt(b, var, found)
            } else {
                half_int_exp(e).is_some() && record_rad(b, var, found)
            }
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => record_rad(&args[0], var, found),
        _ => false,
    }
}

pub(super) fn collect_denoms(expr: &Expr, var: &SymbolId, out: &mut Vec<Expr>) {
    match expr {
        Expr::Pow(b, e) => {
            if as_rat(e).is_some_and(|r| r.is_negative())
                && b.free_symbols().contains(var)
                && !out.contains(b.as_ref())
            {
                out.push(b.as_ref().clone());
            }
            collect_denoms(b, var, out);
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_denoms(x, var, out));
        }
        _ => {}
    }
}
