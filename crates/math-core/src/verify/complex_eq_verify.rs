#![forbid(unsafe_code)]
//! Independent TCB verification for complex-coefficient polynomials (including polar-trig
//! De Moivre roots) and complex modulus equations over `BaseSet::Complex`.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{BaseSet, Expr, FuncKind, RelOp, Root, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::complex_mod_verify::check_modulus_eq;
use super::complex_verify_core::{Complex, split, trig_value};
use super::complex_verify_roots::{
    extract_polar_or_rect, modulus_pow_matches, norm_sq, pi_mul_expr, rect_grid_angle,
    reduce_mod_two,
};
use super::obligations::VerificationContext;
use super::{eval, exact_eval};

const MAX_POLY_DEG: usize = 8;
const MAX_EXTRACT_DEPTH: usize = 48;

/// Verifies complete complex root isolation for complex-coefficient polynomials
/// (degree `1..=8`, rectangular and/or exact polar-trig roots) and modulus equations
/// `a*|z| + b*z = c` strictly under `BaseSet::Complex`.
pub(crate) fn check_complex_eq_isolation(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    roots: &[Root],
    degree: u8,
) -> Option<VerifyFailure> {
    if ctx.active_domain.base_set != BaseSet::Complex {
        return Some(VerifyFailure::VietaMismatch);
    }
    let syms = ctx.original_problem.free_symbols();
    if syms.len() != 1 || !syms.contains(var) {
        return Some(VerifyFailure::VietaMismatch);
    }
    if contains_abs(ctx.original_problem, 0) {
        return check_modulus_eq(ctx, var, roots, degree);
    }
    if eval::contains_real_only_op(ctx.original_problem) {
        return Some(VerifyFailure::VietaMismatch);
    }
    check_complex_poly(ctx, var, roots, degree)
}

fn check_complex_poly(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    roots: &[Root],
    degree: u8,
) -> Option<VerifyFailure> {
    let Expr::Rel(RelOp::Eq, left, right) = ctx.original_problem else {
        return Some(VerifyFailure::VietaMismatch);
    };
    let residual = Expr::add(vec![
        left.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
    ]);
    let Some(poly) = extract_cpoly(&residual, var, 0) else {
        return Some(VerifyFailure::VietaMismatch);
    };
    let Some(deg) = cpoly_degree(&poly) else {
        return Some(VerifyFailure::VietaMismatch);
    };
    if deg == 0 || deg > MAX_POLY_DEG || deg != usize::from(degree) {
        return Some(VerifyFailure::VietaMismatch);
    }
    if roots.len() > MAX_POLY_DEG || roots.iter().any(|r| r.multiplicity == 0) {
        return Some(VerifyFailure::VietaMismatch);
    }
    let Some(total) = roots
        .iter()
        .try_fold(0u32, |acc, r| acc.checked_add(u32::from(r.multiplicity)))
    else {
        return Some(VerifyFailure::VietaMismatch);
    };
    if total != u32::from(degree) {
        return Some(VerifyFailure::VietaMismatch);
    }
    let stride = poly_stride(&poly);
    let mut seen_rect: Vec<Complex> = Vec::new();
    let mut seen_polar: BTreeSet<(Rat, Rat)> = BTreeSet::new();
    for root in roots {
        if let Some(failure) = super::root_check::complex_nonzero_guard(ctx, var, &root.expr) {
            return Some(failure);
        }
        if !verify_one_poly_root(&poly, stride, root, &mut seen_rect, &mut seen_polar) {
            return Some(VerifyFailure::VietaMismatch);
        }
    }
    // A nonzero rectangular value with no certified angle cannot be
    // assumed distinct from a polar candidate. Zero has no positive modulus.
    let zeros = seen_rect.iter().filter(|z| z.is_zero()).count();
    if seen_rect.len() != roots.len() && seen_polar.len() + zeros != roots.len() {
        return Some(VerifyFailure::VietaMismatch);
    }
    None
}

fn verify_one_poly_root(
    poly: &BTreeMap<usize, Complex>,
    stride: usize,
    root: &Root,
    seen_rect: &mut Vec<Complex>,
    seen_polar: &mut BTreeSet<(Rat, Rat)>,
) -> bool {
    if let Some(w) = split(&root.expr) {
        if !eval_cpoly(poly, &w).is_some_and(|v| v.is_zero()) {
            return false;
        }
        let mut deriv = poly.clone();
        for _ in 1..root.multiplicity {
            let Some(next) = diff_cpoly(&deriv) else {
                return false;
            };
            deriv = next;
            if !eval_cpoly(&deriv, &w).is_some_and(|v| v.is_zero()) {
                return false;
            }
        }
        if stride >= 2
            && let Some(r_sq) = norm_sq(&w)
            && let Ok(s_i32) = i32::try_from(stride)
            && let Ok(w_r_sq) = r_sq.checked_pow(s_i32)
            && let Some(angle) = rect_grid_angle(&w)
            && !seen_polar.insert((w_r_sq, angle))
        {
            return false;
        }
        if seen_rect.contains(&w) {
            return false;
        }
        seen_rect.push(w);
        return true;
    }
    if root.multiplicity != 1 || stride < 2 {
        return false;
    }
    verify_polar_stride_root(poly, stride, &root.expr, seen_polar)
}

/// Verifies a polar-trig root `r = m * cis(theta)` of `P(z) = Q(z^stride)` by proving
/// `w = r^stride ∈ QuadSurd[i]` satisfies `Q(w) == 0` and tracking `(m^(2*stride), theta)` distinctness.
fn verify_polar_stride_root(
    poly: &BTreeMap<usize, Complex>,
    stride: usize,
    expr: &Expr,
    seen_polar: &mut BTreeSet<(Rat, Rat)>,
) -> bool {
    let Some((mod_expr, angle_rat)) = extract_polar_or_rect(expr) else {
        return false;
    };
    let Ok(reduced_angle) = reduce_mod_two(&angle_rat) else {
        return false;
    };
    let Ok(s_i64) = i64::try_from(stride) else {
        return false;
    };
    let Some(s_angle) = angle_rat.checked_mul(&Rat::from_i64(s_i64)).ok() else {
        return false;
    };
    let s_angle_expr = pi_mul_expr(&s_angle);
    let (Some(cos_v), Some(sin_v)) = (
        trig_value(FuncKind::Cos, &s_angle_expr),
        trig_value(FuncKind::Sin, &s_angle_expr),
    ) else {
        return false;
    };
    let Some(w_r_sq) = modulus_pow_r_sq(&mod_expr, s_i64) else {
        return false;
    };
    if !modulus_pow_matches(&mod_expr, s_i64, &w_r_sq) {
        return false;
    }
    let Ok(w_r) = QuadSurd::from_sqrt_rat(&w_r_sq) else {
        return false;
    };
    let (Ok(re), Ok(im)) = (w_r.checked_mul(&cos_v), w_r.checked_mul(&sin_v)) else {
        return false;
    };
    let w = Complex::new(re, im);
    let reduced_poly: BTreeMap<usize, Complex> = poly
        .iter()
        .map(|(deg, coeff)| (*deg / stride, coeff.clone()))
        .collect();
    if !eval_cpoly(&reduced_poly, &w).is_some_and(|v| v.is_zero()) {
        return false;
    }
    seen_polar.insert((w_r_sq, reduced_angle))
}

/// Computes `(m^s)^2` as an exact positive rational when `m` is `rat`, `sqrt(q)`, or `root(d, q)`.
fn modulus_pow_r_sq(mod_expr: &Expr, s: i64) -> Option<Rat> {
    if let Some(m_surd) = super::complex_verify_core::real_value(mod_expr) {
        if m_surd.sign_real().ok() != Some(core::cmp::Ordering::Greater) {
            return None;
        }
        let m_sq = m_surd.checked_mul(&m_surd).ok()?;
        if !m_sq.b().is_zero() {
            return None;
        }
        return m_sq.a().checked_pow(i32::try_from(s).ok()?).ok();
    }
    if let Expr::Func(FuncKind::Root, args) = mod_expr
        && let [deg_expr, rad_expr] = args.as_slice()
        && let Some(d) = exact_eval::as_int(deg_expr).and_then(crate::num::Int::to_i64)
        && d >= 2
        && let Some(q) = exact_eval::constant_rational(rad_expr)
        && q.is_positive()
    {
        let two_s = 2 * s;
        if two_s % d == 0 {
            return q.checked_pow(i32::try_from(two_s / d).ok()?).ok();
        }
    }
    None
}

fn extract_cpoly(expr: &Expr, var: &SymbolId, depth: usize) -> Option<BTreeMap<usize, Complex>> {
    if depth > MAX_EXTRACT_DEPTH {
        return None;
    }
    let next = depth + 1;
    if !expr.free_symbols().contains(var) {
        let c = split(expr)?;
        let mut out: BTreeMap<usize, Complex> = BTreeMap::new();
        if !c.is_zero() {
            out.insert(0, c);
        }
        return Some(out);
    }
    match expr {
        Expr::Symbol(s) if s == var => {
            let mut out: BTreeMap<usize, Complex> = BTreeMap::new();
            out.insert(1, Complex::real(QuadSurd::from_rat(&Rat::one())));
            Some(out)
        }
        Expr::Add(items) => {
            let mut acc = BTreeMap::new();
            for item in items {
                add_cpoly(&mut acc, &extract_cpoly(item, var, next)?)?;
            }
            Some(acc)
        }
        Expr::Mul(items) => {
            let mut acc = BTreeMap::new();
            acc.insert(0, Complex::real(QuadSurd::from_rat(&Rat::one())));
            for item in items {
                acc = mul_cpoly(&acc, &extract_cpoly(item, var, next)?)?;
            }
            Some(acc)
        }
        Expr::Pow(base, exp) => {
            let n = exact_eval::as_int(exp)?.to_i64()?;
            if !(1..=MAX_POLY_DEG as i64).contains(&n) {
                return None;
            }
            let base_p = extract_cpoly(base, var, next)?;
            let mut acc = BTreeMap::new();
            acc.insert(0, Complex::real(QuadSurd::from_rat(&Rat::one())));
            for _ in 0..n {
                acc = mul_cpoly(&acc, &base_p)?;
            }
            Some(acc)
        }
        _ => None,
    }
}

fn add_cpoly(acc: &mut BTreeMap<usize, Complex>, other: &BTreeMap<usize, Complex>) -> Option<()> {
    for (deg, c) in other {
        let sum = match acc.get(deg) {
            Some(prev) => prev.add(c)?,
            None => c.clone(),
        };
        if sum.is_zero() {
            acc.remove(deg);
        } else {
            acc.insert(*deg, sum);
        }
    }
    Some(())
}

fn mul_cpoly(
    left: &BTreeMap<usize, Complex>,
    right: &BTreeMap<usize, Complex>,
) -> Option<BTreeMap<usize, Complex>> {
    let mut out: BTreeMap<usize, Complex> = BTreeMap::new();
    for (d1, c1) in left {
        for (d2, c2) in right {
            let deg = d1.checked_add(*d2)?;
            if deg > MAX_POLY_DEG {
                return None;
            }
            let prod = c1.mul(c2)?;
            let sum = match out.get(&deg) {
                Some(prev) => prev.add(&prod)?,
                None => prod,
            };
            if sum.is_zero() {
                out.remove(&deg);
            } else {
                out.insert(deg, sum);
            }
        }
    }
    Some(out)
}

fn cpoly_degree(poly: &BTreeMap<usize, Complex>) -> Option<usize> {
    poly.keys().next_back().copied()
}

fn poly_stride(poly: &BTreeMap<usize, Complex>) -> usize {
    let mut g = 0usize;
    for &deg in poly.keys() {
        g = gcd_usize(g, deg);
    }
    g
}

fn gcd_usize(mut a: usize, mut b: usize) -> usize {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn eval_cpoly(poly: &BTreeMap<usize, Complex>, z: &Complex) -> Option<Complex> {
    let mut acc = Complex::real(QuadSurd::from_rat(&Rat::zero()));
    for (&deg, coeff) in poly {
        let zp = z.pow(i64::try_from(deg).ok()?)?;
        acc = acc.add(&coeff.mul(&zp)?)?;
    }
    Some(acc)
}

fn diff_cpoly(poly: &BTreeMap<usize, Complex>) -> Option<BTreeMap<usize, Complex>> {
    let mut out: BTreeMap<usize, Complex> = BTreeMap::new();
    for (&deg, coeff) in poly {
        if deg == 0 {
            continue;
        }
        let k = i64::try_from(deg).ok()?;
        let scaled = coeff.mul(&Complex::real(QuadSurd::from_rat(&Rat::from_i64(k))))?;
        if !scaled.is_zero() {
            out.insert(deg - 1, scaled);
        }
    }
    Some(out)
}

fn contains_abs(expr: &Expr, depth: usize) -> bool {
    if depth > MAX_EXTRACT_DEPTH {
        return true;
    }
    matches!(expr, Expr::Func(FuncKind::Abs, _))
        || expr.any_child(|child| contains_abs(child, depth + 1))
}
