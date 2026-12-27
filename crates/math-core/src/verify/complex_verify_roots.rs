//! Independent TCB verification for De Moivre complex `n`-th root sets.
//!
//! Verifies `Answer::RootSet { roots, .. }` under `BaseSet::Complex` for a
//! bare complex root problem `{root(n, z)}` or `{sqrt(z)}`:
//! 1. `active_domain.base_set == BaseSet::Complex`
//! 2. Exact root count (`n` for `z != 0`, `1` with `{0}` for `z == 0`)
//! 3. Every root `w_k` satisfies `w_k^n == z` via exact `QuadSurd[i]` arithmetic
//!    OR exact De Moivre polar-trig verification (`m^n == |z|` and `n * theta_k ≡ phi (mod 2*pi)`)
//! 4. Pairwise distinctness of all `n` roots.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Answer, BaseSet, Completeness, Expr, FuncKind, MathConst, Root, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::complex_verify_core::{Complex, real_value, split, trig_value};
use super::obligations::VerificationContext;

/// Verifies a De Moivre `Answer::RootSet` for `{root(n, z)}` / `{sqrt(z)}`.
pub(super) fn check_demoivre_root_set(ctx: &VerificationContext<'_>) -> Result<(), VerifyFailure> {
    let Some(Answer::RootSet {
        roots,
        completeness,
    }) = ctx.answer
    else {
        return Err(VerifyFailure::ComplexMismatch);
    };
    if ctx.active_domain.base_set != BaseSet::Complex || *completeness != Completeness::Complete {
        return Err(VerifyFailure::ComplexMismatch);
    }
    let (n, z_expr) =
        extract_root_problem(ctx.original_problem).ok_or(VerifyFailure::ComplexMismatch)?;
    if !(2..=12).contains(&n) || !z_expr.free_symbols().is_empty() {
        return Err(VerifyFailure::ComplexMismatch);
    }
    let target = split(z_expr).ok_or(VerifyFailure::ComplexMismatch)?;
    if target.re.is_zero() && target.im.is_zero() {
        return if roots.len() == 1
            && roots[0].multiplicity == 1
            && split(&roots[0].expr).is_some_and(|w| w.re.is_zero() && w.im.is_zero())
        {
            Ok(())
        } else {
            Err(VerifyFailure::ComplexMismatch)
        };
    }
    if roots.len() != n as usize || roots.iter().any(|r| r.multiplicity != 1) {
        return Err(VerifyFailure::ComplexMismatch);
    }
    if verify_mixed_roots(roots, n, &target) {
        Ok(())
    } else {
        Err(VerifyFailure::ComplexMismatch)
    }
}

/// Verifies each root independently (rectangular `w^n == z` OR polar-trig De Moivre)
/// and guarantees all `n` roots are pairwise distinct, including mixed sets like `root(5, 1)`.
fn verify_mixed_roots(roots: &[Root], n: i64, target: &Complex) -> bool {
    let target_r_sq = norm_sq(target);
    let mut seen_rect: Vec<Complex> = Vec::new();
    let mut seen_angles: BTreeSet<Rat> = BTreeSet::new();
    let mut has_polar = false;
    for root in roots {
        if let Some(w) = split(&root.expr)
            && pow_complex(&w, n).is_some_and(|p| p == *target)
        {
            if let Some(angle) = rect_grid_angle(&w) {
                if !seen_angles.insert(angle) {
                    return false;
                }
            } else {
                if seen_rect.contains(&w) {
                    return false;
                }
                seen_rect.push(w);
            }
            continue;
        }
        let Some(ref r_sq) = target_r_sq else {
            return false;
        };
        has_polar = true;
        let Some(angle) = verify_one_polar_root(&root.expr, n, target, r_sq) else {
            return false;
        };
        if !seen_angles.insert(angle) {
            return false;
        }
    }
    // Cross-form distinctness needs a common angle for every candidate.
    (!has_polar || seen_rect.is_empty()) && seen_rect.len() + seen_angles.len() == n as usize
}

fn verify_one_polar_root(expr: &Expr, n: i64, target: &Complex, target_r_sq: &Rat) -> Option<Rat> {
    let (mod_expr, angle_rat) = extract_polar_or_rect(expr)?;
    if !modulus_pow_matches(&mod_expr, n, target_r_sq) {
        return None;
    }
    let reduced = reduce_mod_two(&angle_rat).ok()?;
    let n_angle = angle_rat.checked_mul(&Rat::from_i64(n)).ok()?;
    let n_angle_expr = pi_mul_expr(&n_angle);
    let cos_v = trig_value(FuncKind::Cos, &n_angle_expr)?;
    let sin_v = trig_value(FuncKind::Sin, &n_angle_expr)?;
    let r_surd = QuadSurd::from_sqrt_rat(target_r_sq).ok()?;
    let re = r_surd.checked_mul(&cos_v).ok()?;
    let im = r_surd.checked_mul(&sin_v).ok()?;
    (re == target.re && im == target.im).then_some(reduced)
}

/// Identifies the exact angle `k/12` in `[0, 2)` when `w` lies on a `pi/12` ray.
///
/// Matches `w^2 = |w|^2 * (cos(k*pi/6) + i*sin(k*pi/6))` (where `cos/sin(k*pi/6)`
/// are always single `QuadSurd`s) and disambiguates `k` vs `k + 12` by exact signs.
pub(super) fn rect_grid_angle(w: &Complex) -> Option<Rat> {
    let r_sq = norm_sq(w)?;
    if !r_sq.is_positive() {
        return None;
    }
    let w_sq = w.mul(w)?;
    let r_sq_surd = QuadSurd::from_rat(&r_sq);
    let re_sign = w.re.sign_real().ok()?;
    let im_sign = w.im.sign_real().ok()?;
    for k in 0..12i64 {
        let double_angle = Rat::new(Int::from_i64(k), Int::from_i64(6)).ok()?;
        let expr = pi_mul_expr(&double_angle);
        let (Some(c), Some(s)) = (
            trig_value(FuncKind::Cos, &expr),
            trig_value(FuncKind::Sin, &expr),
        ) else {
            continue;
        };
        if r_sq_surd.checked_mul(&c).ok().as_ref() == Some(&w_sq.re)
            && r_sq_surd.checked_mul(&s).ok().as_ref() == Some(&w_sq.im)
        {
            let idx = disambiguate_half_angle(k, re_sign, im_sign)?;
            return Rat::new(Int::from_i64(idx), Int::from_i64(12)).ok();
        }
    }
    None
}

fn disambiguate_half_angle(
    k: i64,
    re_sign: core::cmp::Ordering,
    im_sign: core::cmp::Ordering,
) -> Option<i64> {
    use core::cmp::Ordering::{Equal, Greater, Less};
    match k {
        0 if re_sign == Greater && im_sign == Equal => Some(0),
        0 if re_sign == Less && im_sign == Equal => Some(12),
        1..=5 if re_sign == Greater && im_sign == Greater => Some(k),
        1..=5 if re_sign == Less && im_sign == Less => Some(k + 12),
        6 if re_sign == Equal && im_sign == Greater => Some(6),
        6 if re_sign == Equal && im_sign == Less => Some(18),
        7..=11 if re_sign == Less && im_sign == Greater => Some(k),
        7..=11 if re_sign == Greater && im_sign == Less => Some(k + 12),
        _ => None,
    }
}

/// Extracts `(modulus_expr, theta / pi)` from `m * (cos(theta) + i * sin(theta))`
/// or `cos(theta) + i * sin(theta)`.
pub(super) fn extract_polar_or_rect(expr: &Expr) -> Option<(Expr, Rat)> {
    if let Some(angle) = extract_cis_angle(expr) {
        return Some((Expr::int(1), angle));
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut mod_factors = Vec::new();
    let mut cis_angle = None;
    for item in items {
        if cis_angle.is_none()
            && let Some(angle) = extract_cis_angle(item)
        {
            cis_angle = Some(angle);
        } else {
            mod_factors.push(item.clone());
        }
    }
    let angle = cis_angle?;
    let modulus = match mod_factors.len() {
        0 => Expr::int(1),
        1 => mod_factors.remove(0),
        _ => Expr::mul(mod_factors),
    };
    Some((modulus, angle))
}

fn extract_cis_angle(expr: &Expr) -> Option<Rat> {
    let Expr::Add(terms) = expr else {
        return None;
    };
    if terms.len() != 2 {
        return None;
    }
    let (mut cos_arg, mut sin_arg) = (None, None);
    for t in terms {
        if let Expr::Func(FuncKind::Cos, args) = t
            && args.len() == 1
        {
            cos_arg = Some(&args[0]);
        } else if let Expr::Mul(factors) = t
            && factors.len() == 2
        {
            let has_i = factors
                .iter()
                .any(|f| matches!(f, Expr::Const(MathConst::I)));
            let sin_f = factors.iter().find_map(|f| match f {
                Expr::Func(FuncKind::Sin, args) if args.len() == 1 => Some(&args[0]),
                _ => None,
            });
            if has_i && let Some(arg) = sin_f {
                sin_arg = Some(arg);
            }
        }
    }
    let (c, s) = (cos_arg?, sin_arg?);
    let rc = pi_coeff(c)?;
    let rs = pi_coeff(s)?;
    (rc == rs).then_some(rc)
}

/// Verifies `m > 0` and `(m^n)^2 == target_r_sq` exactly.
pub(super) fn modulus_pow_matches(mod_expr: &Expr, n: i64, target_r_sq: &Rat) -> bool {
    if let Some(m_surd) = real_value(mod_expr) {
        if m_surd.sign_real().ok() != Some(core::cmp::Ordering::Greater) {
            return false;
        }
        let Some(m_sq) = m_surd.checked_mul(&m_surd).ok() else {
            return false;
        };
        if !m_sq.b().is_zero() {
            return false;
        }
        let Ok(p) = i32::try_from(n) else {
            return false;
        };
        return m_sq.a().checked_pow(p).ok().as_ref() == Some(target_r_sq);
    }
    // Check `root(d, q)` where `q > 0` rational and `q^(2n / d) == target_r_sq`.
    if let Expr::Func(FuncKind::Root, args) = mod_expr
        && let [deg_expr, rad_expr] = args.as_slice()
        && let Some(d) = super::exact_eval::as_int(deg_expr).and_then(Int::to_i64)
        && d >= 2
        && let Some(q) = super::exact_eval::constant_rational(rad_expr)
        && q.is_positive()
    {
        let two_n = 2 * n;
        if two_n % d == 0
            && let Ok(p) = i32::try_from(two_n / d)
        {
            return q.checked_pow(p).ok().as_ref() == Some(target_r_sq);
        }
        // Handle `q^2 == target_r_sq^d` cross-powering: `q^(2n) == target_r_sq^d`.
        if let (Ok(p1), Ok(p2)) = (i32::try_from(two_n), i32::try_from(d))
            && let (Ok(lhs), Ok(rhs)) = (q.checked_pow(p1), target_r_sq.checked_pow(p2))
        {
            return lhs == rhs;
        }
    }
    false
}

pub(super) fn norm_sq(z: &Complex) -> Option<Rat> {
    let r2 = z.re.checked_mul(&z.re).ok()?;
    let i2 = z.im.checked_mul(&z.im).ok()?;
    let sum = r2.checked_add(&i2).ok()?;
    (sum.b().is_zero() && sum.a().is_positive()).then(|| sum.a().clone())
}

fn pow_complex(w: &Complex, n: i64) -> Option<Complex> {
    let mut acc = Complex {
        re: QuadSurd::from_rat(&Rat::one()),
        im: QuadSurd::from_rat(&Rat::zero()),
    };
    for _ in 0..n {
        let re = acc
            .re
            .checked_mul(&w.re)
            .ok()?
            .checked_sub(&acc.im.checked_mul(&w.im).ok()?)
            .ok()?;
        let im = acc
            .re
            .checked_mul(&w.im)
            .ok()?
            .checked_add(&acc.im.checked_mul(&w.re).ok()?)
            .ok()?;
        acc = Complex { re, im };
    }
    Some(acc)
}

pub(super) fn extract_root_problem(expr: &Expr) -> Option<(i64, &Expr)> {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => Some((2, &args[0])),
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let degree = super::exact_eval::constant_rational(&args[0])?;
            if !degree.is_integer() {
                return None;
            }
            Some((degree.numer().to_i64()?, &args[1]))
        }
        _ => None,
    }
}

pub(super) fn pi_coeff(expr: &Expr) -> Option<Rat> {
    if super::exact_eval::constant_rational(expr).is_some_and(|r| r.is_zero()) {
        return Some(Rat::zero());
    }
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
            let r = super::exact_eval::constant_rational(item)?;
            coeff = coeff.checked_mul(&r).ok()?;
        }
    }
    saw_pi.then_some(coeff)
}

pub(super) fn pi_mul_expr(r: &Rat) -> Expr {
    if r.is_zero() {
        Expr::int(0)
    } else if r.is_one() {
        Expr::constant(MathConst::Pi)
    } else {
        let c = if r.is_integer() {
            Expr::Int(r.numer())
        } else {
            Expr::Rat(r.clone())
        };
        Expr::mul(vec![c, Expr::constant(MathConst::Pi)])
    }
}

pub(super) fn reduce_mod_two(r: &Rat) -> Result<Rat, ()> {
    let period = r.denom().checked_mul(&Int::from_i64(2)).map_err(|_| ())?;
    let rem = r.numer().checked_rem_euclid(&period).map_err(|_| ())?;
    Rat::new(rem, r.denom()).map_err(|_| ())
}
