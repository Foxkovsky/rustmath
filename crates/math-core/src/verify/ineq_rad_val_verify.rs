//! Independent TCB exact arithmetic in `Q(sqrt(d))[sqrt(g)]` for single-sqrt inequalities.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, Interval, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::{eval, exact_eval};

/// Collects finite `QuadSurd` endpoints and their Galois conjugates from claimed intervals.
pub(super) fn claimed_surd_hints(claimed: &[Interval]) -> Vec<QuadSurd> {
    let mut out = Vec::new();
    let mut push = |q: QuadSurd| {
        if !out.contains(&q) {
            out.push(q);
        }
    };
    for iv in claimed {
        for b in [iv.lower(), iv.upper()] {
            if let crate::ast::Endpoint::Finite(e) = b.endpoint()
                && let Some(q) = exact_eval::constant_expr_value(e)
            {
                if !q.b().is_zero()
                    && let Ok(conj) = QuadSurd::new(q.a().clone(), q.b().neg_val(), q.d().clone())
                {
                    push(conj);
                }
                push(q);
            }
        }
    }
    out
}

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

fn pow_rad(v: &RadVal, k: i32, g: &QuadSurd) -> Option<RadVal> {
    if !(-7..=7).contains(&k) {
        return None;
    }
    if k == 0 {
        return Some(RadVal {
            a: QuadSurd::from_rat(&Rat::one()),
            b: QuadSurd::from_rat(&Rat::zero()),
        });
    }
    let base = if k < 0 { inv_rad(v, g)? } else { v.clone() };
    let mut acc = base.clone();
    for _ in 1..k.unsigned_abs() {
        acc = mul_rad(&acc, &base, g)?;
    }
    Some(acc)
}

pub(super) fn half_int_exp(expr: &Expr) -> Option<i32> {
    let r = exact_eval::constant_rational(expr)?;
    let k2 = r.checked_mul(&Rat::from_i64(2)).ok()?;
    let v = k2.is_integer().then(|| k2.numer().to_i64()).flatten()?;
    (v % 2 != 0 && (-7..=7).contains(&v))
        .then(|| i32::try_from(v).ok())
        .flatten()
}

pub(super) fn eval_rad(
    expr: &Expr,
    var: &SymbolId,
    rad_expr: &Expr,
    pt: &QuadSurd,
    g: &QuadSurd,
) -> Option<RadVal> {
    if let Some(r) = exact_eval::constant_rational(expr) {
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
            eval::eval_diff_is_zero(&args[0], rad_expr).then(|| RadVal {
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
                let v = eval_rad(x, var, rad_expr, pt, g)?;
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
                let v = eval_rad(x, var, rad_expr, pt, g)?;
                acc = mul_rad(&acc, &v, g)?;
            }
            Some(acc)
        }
        Expr::Pow(b, e) => {
            if let Some(k) = exact_eval::constant_rational(e)
                .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                .and_then(|v| i32::try_from(v).ok())
            {
                return pow_rad(&eval_rad(b, var, rad_expr, pt, g)?, k, g);
            }
            let k2 = half_int_exp(e)?;
            if !eval::eval_diff_is_zero(b, rad_expr) {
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
