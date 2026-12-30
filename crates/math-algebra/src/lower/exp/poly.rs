//! Polynomial arithmetic and exact positive-root factoring on `(0, +inf)`
//! for checked exponential (`r^{f(x)}`) and variable-base (`u(x)^{f(x)}`) terms.
use super::super::same_base::positive_root_count;
use super::super::{Budget, Cover, Error, Item, Poly, Q, Result};
use malachite::base::num::arithmetic::traits::Gcd;

pub(super) const MAX_EXP_DEG: usize = 16;
pub(super) const MAX_ALIGN_SCALE: u32 = 16;
pub(super) const MAX_SHIFT: i64 = 32;
pub(super) const MAX_EXP_BITS: usize = 256;
const MAX_POWER_ROOT_STEPS: i64 = 128;

pub(super) fn parse_affine_align(alpha: &Q, beta: &Q) -> Option<(i64, u32, i64)> {
    let beta_int = beta.integer()?;
    let (u, v) = alpha.exponent()?;
    (v <= MAX_ALIGN_SCALE && u.unsigned_abs() <= u64::from(MAX_ALIGN_SCALE))
        .then_some((u, v, beta_int))
}

/// Decomposes positive rational `q != 1` into `q = r^k` with primitive `r > 1`
/// and nonzero integer `k` (`r` has no exact integer root of order >= 2).
pub(in crate::lower) fn primitive_base(q: &Q, b: &mut Budget) -> Result<Option<(Q, i64)>> {
    if !q.sign().is_gt() || q.is_one() {
        return Ok(None);
    }
    let reverse = *q < Q::one();
    let mut x = if reverse {
        Q::one().div(q, b)?
    } else {
        q.clone()
    };
    let mut exp: i64 = if reverse { -1 } else { 1 };
    let mut k = 2u64;
    while k < x.bits() as u64 {
        b.work(x.bits() as u64)?;
        if let Some(y) = x.exact_root(k, b)? {
            exp = exp
                .checked_mul(i64::try_from(k).map_err(|_| Error::Unsupported("exponent overflow"))?)
                .ok_or(Error::Unsupported("exponent overflow"))?;
            x = y;
        } else {
            k += 1;
        }
    }
    Ok(Some((x, exp)))
}

/// If `q > 0` equals `r^m` for primitive `r > 1` and integer `m`, returns `Some(m)`.
pub(in crate::lower) fn exact_log_int(q: &Q, r: &Q, b: &mut Budget) -> Result<Option<i64>> {
    if !q.sign().is_gt() {
        return Ok(None);
    }
    if q.is_one() {
        return Ok(Some(0));
    }
    let Some((p, k)) = primitive_base(q, b)? else {
        return Ok(None);
    };
    Ok((p == *r).then_some(k))
}

/// Computes `q^exp` enforcing `MAX_EXP_BITS` before returning.
pub(in crate::lower) fn rat_pow_checked(q: &Q, exp: i64, b: &mut Budget) -> Result<Option<Q>> {
    if exp == 0 || q.is_one() {
        return Ok(Some(Q::one()));
    }
    if q.abs().is_one() {
        return Ok(Some(if exp % 2 == 0 { Q::one() } else { q.clone() }));
    }
    if q.is_zero() {
        return Ok((exp > 0).then(Q::zero));
    }
    let est = q.bits().saturating_mul(exp.unsigned_abs() as usize);
    if est > MAX_EXP_BITS.saturating_mul(2) {
        return Ok(None);
    }
    let v = q.pow(exp, b)?;
    Ok((v.bits() <= MAX_EXP_BITS).then_some(v))
}

/// Strips factors of `t` from `p`, returning `(power_of_t, reduced_poly)`.
pub(super) fn strip_zero_roots(p: &Poly) -> (usize, Poly) {
    let cs = p.coefficients();
    let shift = cs.iter().take_while(|c| c.is_zero()).count();
    if shift == 0 {
        (0, p.clone())
    } else {
        (shift, Poly::from_coefficients(cs[shift..].to_vec()))
    }
}

pub(super) fn unit_monomial(deg: usize) -> Poly {
    let mut cs = vec![Q::zero(); deg + 1];
    cs[deg] = Q::one();
    Poly::from_coefficients(cs)
}

pub(in crate::lower) fn cauchy_bound(p: &Poly, b: &mut Budget) -> Result<Q> {
    let lead = p.leading().ok_or(Error::Invariant("zero poly"))?.abs();
    let cs = p.coefficients();
    let mut max_r = Q::zero();
    for c in &cs[..cs.len() - 1] {
        let ratio = c.abs().div(&lead, b)?;
        if ratio > max_r {
            max_r = ratio;
        }
    }
    max_r.add(&Q::one(), b)
}

pub(in crate::lower) fn inv_cauchy_bound(p: &Poly, b: &mut Budget) -> Result<Q> {
    let c0 = p.coefficient(0).abs();
    let cs = p.coefficients();
    let mut max_r = Q::zero();
    for c in &cs[1..] {
        let ratio = c.abs().div(&c0, b)?;
        if ratio > max_r {
            max_r = ratio;
        }
    }
    Q::one().div(&max_r.add(&Q::one(), b)?, b)
}

pub(in crate::lower) fn divide_root(
    mut p: Poly,
    root: &Q,
    b: &mut Budget,
) -> Result<(Poly, usize)> {
    let lin = Poly::from_coefficients(vec![root.neg(), Q::one()]);
    let mut mult = 0usize;
    while !p.is_constant() && p.eval(root, b)?.is_zero() {
        p = p.exact_div(&lin, b)?;
        mult += 1;
    }
    Ok((p, mult))
}

// The left and right limits of the sign may differ at an exact power.
// Divide at that point only. In particular a double root still needs a cut.
fn sides(
    p: &Poly,
    z: &Q,
    b: &mut Budget,
) -> Result<(bool, std::cmp::Ordering, std::cmp::Ordering)> {
    let v = p.eval(z, b)?;
    if !v.is_zero() {
        return Ok((false, v.sign(), v.sign()));
    }
    let (rest, order) = divide_root(p.clone(), z, b)?;
    let right = rest.eval(z, b)?.sign();
    let left = if order.is_multiple_of(2) {
        right
    } else {
        right.reverse()
    };
    Ok((true, left, right))
}

fn power_levels(p: &Poly, r: &Q, b: &mut Budget) -> Result<Vec<(i64, i64)>> {
    if p.is_zero() || *r <= Q::one() {
        return Err(Error::Unsupported("invalid exponential polynomial"));
    }
    let (_, p) = strip_zero_roots(p);
    let count = match p.degree() {
        Some(0) => 0,
        Some(1) => usize::from(p.coefficient(0).sign() != p.coefficient(1).sign()),
        _ => positive_root_count(&p.square_free(b)?, b)?,
    };
    let mut cuts = Vec::new();
    if count == 0 {
        return Ok(cuts);
    }
    let (root, left, right) = sides(&p, &Q::one(), b)?;
    if root {
        cuts.push((0, 0));
    }
    for dir in [1, -1] {
        if cuts.len() == count {
            break;
        }
        let (step, bound, mut prev) = if dir > 0 {
            (r.clone(), cauchy_bound(&p, b)?, right)
        } else {
            (Q::one().div(r, b)?, inv_cauchy_bound(&p, b)?, left)
        };
        let mut z = Q::one();
        for i in 1..=MAX_POWER_ROOT_STEPS {
            z = z.mul(&step, b)?;
            if z.bits() > MAX_EXP_BITS {
                break;
            }
            let k = i * dir;
            let (exact, l, h) = sides(&p, &z, b)?;
            let (near, far) = if dir > 0 { (l, h) } else { (h, l) };
            if prev != near {
                cuts.push((k - dir, k));
            }
            if exact {
                cuts.push((k, k));
            }
            if cuts.len() == count || (dir > 0 && z >= bound) || (dir < 0 && z <= bound) {
                break;
            }
            prev = far;
        }
    }
    if cuts.len() != count {
        return Err(Error::Unsupported("unresolved exponential roots"));
    }
    Ok(cuts)
}

pub(in crate::lower) fn power_cuts(
    cover: &mut Cover,
    p: &Poly,
    r: &Q,
    f: &Item,
    b: &mut Budget,
) -> Result<()> {
    for (lo, hi) in power_levels(p, r, b)? {
        // Equal endpoints denote an exact level. A half integer labels
        // an open gap whose entire interior replay must exclude.
        cover.level(Q::ratio(lo + hi, 2)?, b)?;
        cover.compare(f, &super::alg::const_alg(Q::from(lo)), b)?;
        if lo != hi {
            cover.compare(f, &super::alg::const_alg(Q::from(hi)), b)?;
        }
    }
    Ok(())
}

/// Evaluates `P(c * t^u)` as `t^shift * Q(t)` with `Q(t)` a polynomial of degree <= `MAX_EXP_DEG`.
pub(super) fn subst_monomial(
    p: &Poly,
    c: &Q,
    u: i32,
    b: &mut Budget,
) -> Result<Option<(Poly, i32)>> {
    if p.is_zero() {
        return Ok(Some((Poly::zero(), 0)));
    }
    let d = p.degree().unwrap_or(0);
    let step = usize::try_from(u.unsigned_abs()).unwrap_or(usize::MAX);
    let out_deg = d.saturating_mul(step);
    if out_deg > MAX_EXP_DEG {
        return Ok(None);
    }
    b.work(out_deg as u64 + 1)?;
    b.reserve((out_deg + 1).saturating_mul(size_of::<Q>()))?;
    let mut cs = vec![Q::zero(); out_deg + 1];
    let mut c_pow = Q::one();
    for (i, coeff) in p.coefficients().iter().enumerate() {
        if !coeff.is_zero() {
            let val = coeff.mul(&c_pow, b)?;
            if val.bits() > MAX_EXP_BITS {
                return Ok(None);
            }
            let idx = if u >= 0 { i * step } else { (d - i) * step };
            cs[idx] = val;
        }
        if i < d {
            c_pow = c_pow.mul(c, b)?;
            if c_pow.bits() > MAX_EXP_BITS {
                return Ok(None);
            }
        }
    }
    let shift = if u >= 0 { 0 } else { -(out_deg as i32) };
    Ok(Some((Poly::from_coefficients(cs), shift)))
}

/// Compresses `P(t^d), Q(t^d), guards(t^d)` by the maximal `d >= 1` dividing all exponents.
pub(super) fn gcd_compress(
    num: &Poly,
    den: &Poly,
    guards: &[Poly],
    b: &mut Budget,
) -> Result<(u32, Poly, Poly, Vec<Poly>)> {
    let mut g = 0usize;
    for poly in [num, den].into_iter().chain(guards.iter()) {
        for (i, c) in poly.coefficients().iter().enumerate() {
            if i > 0 && !c.is_zero() {
                g = if g == 0 { i } else { g.gcd(i) };
                if g == 1 {
                    return Ok((1, num.clone(), den.clone(), guards.to_vec()));
                }
            }
        }
    }
    if g <= 1 {
        return Ok((1, num.clone(), den.clone(), guards.to_vec()));
    }
    let shrink = |p: &Poly, b: &mut Budget| -> Result<Poly> {
        let len = p.degree().unwrap_or(0) / g + 1;
        b.work(len as u64)?;
        let mut cs = vec![Q::zero(); len];
        for (i, c) in p.coefficients().iter().enumerate() {
            if !c.is_zero() {
                cs[i / g] = c.clone();
            }
        }
        Ok(Poly::from_coefficients(cs))
    };
    let n = shrink(num, b)?;
    let d = shrink(den, b)?;
    let mut gs = Vec::with_capacity(guards.len());
    for gp in guards {
        gs.push(shrink(gp, b)?);
    }
    Ok((g as u32, n, d, gs))
}

pub(super) fn push_guard(guards: &mut Vec<Poly>, p: &Poly, b: &mut Budget) -> Result<bool> {
    if p.is_zero() {
        return Ok(false);
    }
    let (_, s) = strip_zero_roots(p);
    if s.is_constant() {
        return Ok(true);
    }
    let sf = s.square_free(b)?.monic(b)?;
    if !guards.contains(&sf) {
        guards.push(sf);
    }
    Ok(true)
}

pub(super) fn poly_bits_ok(p: &Poly) -> bool {
    p.degree().unwrap_or(0) <= MAX_EXP_DEG
        && p.coefficients().iter().all(|c| c.bits() <= MAX_EXP_BITS)
}

/// Raises rational polynomial `(num / den)` with `guards` to nonzero integer power `k`.
/// Returns `Ok(false)` when division by zero invalidates the expression.
pub(super) fn rat_poly_int_power(
    num: &mut Poly,
    den: &mut Poly,
    guards: &mut Vec<Poly>,
    k: i64,
    b: &mut Budget,
) -> Result<bool> {
    if k < 0 {
        if num.is_zero() || !push_guard(guards, den, b)? {
            return Ok(false);
        }
        std::mem::swap(num, den);
    }
    let mag = k.unsigned_abs();
    if num.degree().unwrap_or(0).saturating_mul(mag as usize) > MAX_EXP_DEG
        || den.degree().unwrap_or(0).saturating_mul(mag as usize) > MAX_EXP_DEG
    {
        return Err(Error::Unsupported("exponential power degree limit"));
    }
    *num = num.pow(mag, b)?;
    *den = den.pow(mag, b)?;
    Ok(true)
}
