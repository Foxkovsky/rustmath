//! Independent TCB consequence polynomial for rational equations in a single square root
//! `R(x, sqrt(g(x))) = 0`, using exact arithmetic in `Q(x)[u] / (u^2 - g(x))`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::{eval, exact_eval, rational_eval};

const MAX_DEG: usize = 12;

#[derive(Clone)]
struct QuadFrac {
    a: UniPoly,
    b: UniPoly,
    d: UniPoly,
}

struct RadCtx<'a> {
    var: &'a SymbolId,
    rad_expr: &'a Expr,
    rn: UniPoly,
    rd: UniPoly,
}

fn poly_one() -> Option<UniPoly> {
    UniPoly::from_coeffs(vec![Rat::one()]).ok()
}

fn poly_zero() -> Option<UniPoly> {
    UniPoly::from_coeffs(vec![]).ok()
}

fn poly_const(r: Rat) -> Option<UniPoly> {
    UniPoly::from_coeffs(vec![r]).ok()
}

fn poly_var() -> Option<UniPoly> {
    UniPoly::from_coeffs(vec![Rat::zero(), Rat::one()]).ok()
}

fn poly_gcd(mut a: UniPoly, mut b: UniPoly) -> Option<UniPoly> {
    for _ in 0..64 {
        if b.is_zero() {
            return if a.is_zero() {
                poly_one()
            } else {
                a.monic().ok()
            };
        }
        let (_, r) = a.checked_div_rem(&b).ok()?;
        a = b;
        b = r;
    }
    poly_one()
}

fn deg_ok(p: &UniPoly) -> bool {
    p.degree().is_none_or(|d| d <= MAX_DEG)
}

impl QuadFrac {
    fn from_rat(r: Rat) -> Option<Self> {
        Some(Self {
            a: poly_const(r)?,
            b: poly_zero()?,
            d: poly_one()?,
        })
    }

    fn normalize(self) -> Option<Self> {
        if self.d.is_zero() {
            return None;
        }
        let g = poly_gcd(poly_gcd(self.a.clone(), self.b.clone())?, self.d.clone())?;
        let (a, _) = self.a.checked_div_rem(&g).ok()?;
        let (b, _) = self.b.checked_div_rem(&g).ok()?;
        let (d, _) = self.d.checked_div_rem(&g).ok()?;
        let lead = d.leading_coeff()?;
        let scale = Rat::one().checked_div(lead).ok()?;
        let sc = poly_const(scale)?;
        let a = a.checked_mul(&sc).ok()?;
        let b = b.checked_mul(&sc).ok()?;
        let d = d.checked_mul(&sc).ok()?;
        (deg_ok(&a) && deg_ok(&b) && deg_ok(&d)).then_some(Self { a, b, d })
    }

    fn add(&self, other: &Self) -> Option<Self> {
        let a = self
            .a
            .checked_mul(&other.d)
            .ok()?
            .checked_add(&other.a.checked_mul(&self.d).ok()?)
            .ok()?;
        let b = self
            .b
            .checked_mul(&other.d)
            .ok()?
            .checked_add(&other.b.checked_mul(&self.d).ok()?)
            .ok()?;
        let d = self.d.checked_mul(&other.d).ok()?;
        Self { a, b, d }.normalize()
    }

    fn neg(&self) -> Option<Self> {
        let neg = poly_const(Rat::from_i64(-1))?;
        Some(Self {
            a: self.a.checked_mul(&neg).ok()?,
            b: self.b.checked_mul(&neg).ok()?,
            d: self.d.clone(),
        })
    }

    fn mul(&self, other: &Self, ctx: &RadCtx<'_>) -> Option<Self> {
        let aa = self
            .a
            .checked_mul(&other.a)
            .ok()?
            .checked_mul(&ctx.rd)
            .ok()?;
        let bb = self
            .b
            .checked_mul(&other.b)
            .ok()?
            .checked_mul(&ctx.rn)
            .ok()?;
        let b = self
            .a
            .checked_mul(&other.b)
            .ok()?
            .checked_add(&self.b.checked_mul(&other.a).ok()?)
            .ok()?
            .checked_mul(&ctx.rd)
            .ok()?;
        let d = self
            .d
            .checked_mul(&other.d)
            .ok()?
            .checked_mul(&ctx.rd)
            .ok()?;
        Self {
            a: aa.checked_add(&bb).ok()?,
            b,
            d,
        }
        .normalize()
    }

    fn inv(&self, ctx: &RadCtx<'_>) -> Option<Self> {
        if self.a.is_zero() && self.b.is_zero() {
            return None;
        }
        let a2 = self
            .a
            .checked_mul(&self.a)
            .ok()?
            .checked_mul(&ctx.rd)
            .ok()?;
        let b2 = self
            .b
            .checked_mul(&self.b)
            .ok()?
            .checked_mul(&ctx.rn)
            .ok()?;
        let norm = a2.checked_sub(&b2).ok()?;
        if norm.is_zero() {
            return None;
        }
        let neg = poly_const(Rat::from_i64(-1))?;
        let drd = self.d.checked_mul(&ctx.rd).ok()?;
        Self {
            a: drd.checked_mul(&self.a).ok()?,
            b: drd.checked_mul(&self.b).ok()?.checked_mul(&neg).ok()?,
            d: norm,
        }
        .normalize()
    }

    fn pow_int(&self, exp: i32, ctx: &RadCtx<'_>) -> Option<Self> {
        if !(-4..=4).contains(&exp) {
            return None;
        }
        if exp == 0 {
            return Self::from_rat(Rat::one());
        }
        let base = if exp < 0 {
            self.inv(ctx)?
        } else {
            self.clone()
        };
        let mut acc = base.clone();
        for _ in 1..exp.unsigned_abs() {
            acc = acc.mul(&base, ctx)?;
        }
        Some(acc)
    }
}

fn contains_func(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(_, _)) || expr.any_child(contains_func)
}

fn half_int_exp(expr: &Expr) -> Option<i32> {
    let r = exact_eval::constant_rational(expr)?;
    let k2 = r.checked_mul(&Rat::from_i64(2)).ok()?;
    let v = k2.is_integer().then(|| k2.numer().to_i64()).flatten()?;
    (v % 2 != 0 && (-7..=7).contains(&v))
        .then(|| i32::try_from(v).ok())
        .flatten()
}

fn record_rad(inner: &Expr, var: &SymbolId, found: &mut Option<Expr>) -> bool {
    if !inner.free_symbols().contains(var) || contains_func(inner) {
        return false;
    }
    match found {
        None => {
            *found = Some(inner.clone());
            true
        }
        Some(prev) => eval::eval_diff_is_zero(prev, inner),
    }
}

fn find_unique_sqrt(expr: &Expr, var: &SymbolId, found: &mut Option<Expr>) -> bool {
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Symbol(_) => true,
        Expr::Add(xs) | Expr::Mul(xs) => xs.iter().all(|x| find_unique_sqrt(x, var, found)),
        Expr::Pow(b, e) => {
            if exact_eval::constant_rational(e).is_some_and(|r| r.is_integer()) {
                find_unique_sqrt(b, var, found)
            } else {
                half_int_exp(e).is_some() && record_rad(b, var, found)
            }
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => record_rad(&args[0], var, found),
        _ => false,
    }
}

fn eval_quad(expr: &Expr, ctx: &RadCtx<'_>) -> Option<QuadFrac> {
    if let Some(r) = exact_eval::constant_rational(expr) {
        return QuadFrac::from_rat(r);
    }
    match expr {
        Expr::Symbol(s) if s == ctx.var => Some(QuadFrac {
            a: poly_var()?,
            b: poly_zero()?,
            d: poly_one()?,
        }),
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            eval::eval_diff_is_zero(&args[0], ctx.rad_expr).then_some(QuadFrac {
                a: poly_zero()?,
                b: poly_one()?,
                d: poly_one()?,
            })
        }
        Expr::Add(xs) => {
            let mut acc = QuadFrac::from_rat(Rat::zero())?;
            for x in xs {
                acc = acc.add(&eval_quad(x, ctx)?)?;
            }
            Some(acc)
        }
        Expr::Mul(xs) => {
            let mut acc = QuadFrac::from_rat(Rat::one())?;
            for x in xs {
                acc = acc.mul(&eval_quad(x, ctx)?, ctx)?;
            }
            Some(acc)
        }
        Expr::Pow(b, e) => {
            if let Some(exp) = exact_eval::constant_rational(e)
                .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                .and_then(|v| i32::try_from(v).ok())
            {
                return eval_quad(b, ctx)?.pow_int(exp, ctx);
            }
            let k2 = half_int_exp(e)?;
            if !eval::eval_diff_is_zero(b, ctx.rad_expr) {
                return None;
            }
            let u = QuadFrac {
                a: poly_zero()?,
                b: poly_one()?,
                d: poly_one()?,
            };
            u.pow_int(k2, ctx)
        }
        _ => None,
    }
}

/// Independent TCB consequence polynomial `A(x)^2 * r_den - B(x)^2 * r_num = 0` for
/// any rational equation `left = right` in a single variable and a single `sqrt(g(x))`.
pub(super) fn consequence_poly(left: &Expr, right: &Expr) -> Option<Expr> {
    let mut syms = left.free_symbols();
    syms.extend(right.free_symbols());
    let var = (syms.len() == 1)
        .then(|| syms.into_iter().next())
        .flatten()?;
    let mut rad_opt = None;
    if !find_unique_sqrt(left, &var, &mut rad_opt) || !find_unique_sqrt(right, &var, &mut rad_opt) {
        return None;
    }
    let rad = rad_opt?;
    let (rn, rd) = rational_eval::univariate_fraction(&rad, &Expr::int(0), &var)?;
    if rd.is_zero() || !deg_ok(&rn) || !deg_ok(&rd) {
        return None;
    }
    let ctx = RadCtx {
        var: &var,
        rad_expr: &rad,
        rn,
        rd,
    };
    let diff = eval_quad(left, &ctx)?.add(&eval_quad(right, &ctx)?.neg()?)?;
    if diff.a.is_zero() && diff.b.is_zero() {
        return None;
    }
    let a2 = diff
        .a
        .checked_mul(&diff.a)
        .ok()?
        .checked_mul(&ctx.rd)
        .ok()?;
    let b2 = diff
        .b
        .checked_mul(&diff.b)
        .ok()?
        .checked_mul(&ctx.rn)
        .ok()?;
    let poly = a2.checked_sub(&b2).ok()?;
    if poly.is_zero() || poly.degree().is_none_or(|d| d > 8) {
        return None;
    }
    Some(poly.to_expr(&var))
}
