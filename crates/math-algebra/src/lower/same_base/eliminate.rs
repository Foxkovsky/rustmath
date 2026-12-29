//! Exact elimination and positive-root counting for same-base fractional powers.
use super::super::{Budget, Cover, Error, Poly, Q, Result};
use super::SameBase;
use malachite::base::num::arithmetic::traits::Gcd;

/// Remove factors of `u` (roots at `u = 0`). Returns a polynomial with `p(0) != 0`
/// (or zero if `p` was zero).
pub(super) fn strip_zero_roots(p: &Poly) -> Poly {
    let cs = p.coefficients();
    let shift = cs.iter().take_while(|c| c.is_zero()).count();
    if shift == 0 {
        return p.clone();
    }
    Poly::from_coefficients(cs[shift..].to_vec())
}

/// Exact number of real roots of a square-free polynomial `p` with `p(0) != 0`
/// on the open ray `(0, +infinity)` via Sturm sign variations `V(0) - V(+inf)`.
pub(in crate::lower) fn positive_root_count(p: &Poly, b: &mut Budget) -> Result<usize> {
    if p.is_constant() {
        return Ok(0);
    }
    let mut a = p.clone();
    let mut d = p.derivative(b)?;
    let mut v0 = 0isize;
    let mut vinf = 0isize;
    let mut prev0 = 0i8;
    let mut previnf = 0i8;
    loop {
        b.work(1)?;
        let s0 = sign_i8(&a.coefficient(0));
        let sinf = a.leading().map_or(0, sign_i8);
        if s0 != 0 {
            if prev0 * s0 < 0 {
                v0 += 1;
            }
            prev0 = s0;
        }
        if sinf != 0 {
            if previnf * sinf < 0 {
                vinf += 1;
            }
            previnf = sinf;
        }
        if d.is_zero() {
            break;
        }
        let (_, r) = a.div_rem(&d, b)?;
        a = d;
        d = if let Some(lead) = r.leading() {
            let scale = Q::one().neg().div(&lead.abs(), b)?;
            r.scale(&scale, b)?
        } else {
            Poly::zero()
        };
    }
    usize::try_from(v0 - vinf).map_err(|_| Error::Invariant("negative Sturm count"))
}

/// Exact number of real roots of a square-free polynomial `p` on `(-infinity, +infinity)`
/// via Sturm sign variations `V(-inf) - V(+inf)`.
pub(in crate::lower) fn real_root_count(p: &Poly, b: &mut Budget) -> Result<usize> {
    if p.is_constant() {
        return Ok(0);
    }
    let mut a = p.clone();
    let mut d = p.derivative(b)?;
    let (mut vneg, mut vinf) = (0isize, 0isize);
    let (mut prevneg, mut previnf) = (0i8, 0i8);
    loop {
        b.work(1)?;
        let sinf = a.leading().map_or(0, sign_i8);
        let sneg = if a.degree().unwrap_or(0) % 2 == 1 {
            -sinf
        } else {
            sinf
        };
        if sneg != 0 {
            if prevneg * sneg < 0 {
                vneg += 1;
            }
            prevneg = sneg;
        }
        if sinf != 0 {
            if previnf * sinf < 0 {
                vinf += 1;
            }
            previnf = sinf;
        }
        if d.is_zero() {
            break;
        }
        let (_, r) = a.div_rem(&d, b)?;
        a = d;
        d = if let Some(lead) = r.leading() {
            let scale = Q::one().neg().div(&lead.abs(), b)?;
            r.scale(&scale, b)?
        } else {
            Poly::zero()
        };
    }
    usize::try_from(vneg - vinf).map_err(|_| Error::Invariant("negative Sturm count"))
}

fn sign_i8(q: &Q) -> i8 {
    match q.sign() {
        std::cmp::Ordering::Less => -1,
        std::cmp::Ordering::Equal => 0,
        std::cmp::Ordering::Greater => 1,
    }
}

fn split_stride(p: &Poly, stride: usize) -> Vec<Poly> {
    let cs = p.coefficients();
    let mut buckets = vec![Vec::new(); stride];
    for (i, c) in cs.iter().enumerate() {
        buckets[i % stride].push(c.clone());
    }
    buckets.into_iter().map(Poly::from_coefficients).collect()
}

fn shift_poly(p: &Poly, shift: usize) -> Poly {
    if p.is_zero() || shift == 0 {
        return p.clone();
    }
    let mut cs = vec![Q::zero(); shift];
    cs.extend_from_slice(p.coefficients());
    Poly::from_coefficients(cs)
}

fn eliminate_two(p: &Poly, b: &mut Budget) -> Result<Poly> {
    let parts = split_stride(p, 2);
    let a0 = parts[0].mul(&parts[0], b)?;
    let a1 = shift_poly(&parts[1].mul(&parts[1], b)?, 1);
    a0.sub(&a1, b)
}

fn eliminate_three(p: &Poly, b: &mut Budget) -> Result<Poly> {
    let parts = split_stride(p, 3);
    let t0 = parts[0].pow(3, b)?;
    let t1 = shift_poly(&parts[1].pow(3, b)?, 1);
    let t2 = shift_poly(&parts[2].pow(3, b)?, 2);
    let cross = parts[0]
        .mul(&parts[1], b)?
        .mul(&parts[2], b)?
        .scale(&Q::from(3), b)?;
    let cross = shift_poly(&cross, 1);
    t0.add(&t1, b)?.add(&t2, b)?.sub(&cross, b)
}

fn eliminate_prime_fl(p: &Poly, prime: u32, b: &mut Budget) -> Result<Poly> {
    let d = p.degree().unwrap_or(0);
    if d == 0 {
        return Ok(Poly::one());
    }
    b.reserve(d.saturating_mul(d).saturating_mul(2 * size_of::<Q>()))?;
    let u = Poly::variable();
    let mut r = pow_mod(&u, prime, p, b)?;
    let mut mat = vec![vec![Q::zero(); d]; d];
    for col in 0..d {
        for (row, slot) in mat.iter_mut().enumerate() {
            slot[col] = r.coefficient(row);
        }
        if col + 1 < d {
            let next = shift_poly(&r, 1);
            r = next.div_rem(p, b)?.1;
        }
    }
    let mut coeffs = vec![Q::zero(); d + 1];
    coeffs[d] = Q::one();
    let mut cur = identity(d);
    for step in 1..=d {
        let prod = mat_mul(&mat, &cur, b)?;
        let mut tr = Q::zero();
        for (i, row) in prod.iter().enumerate() {
            tr = tr.add(&row[i], b)?;
        }
        let c = tr.neg().div(&Q::from(step as i64), b)?;
        coeffs[d - step] = c.clone();
        if step < d {
            cur = prod;
            for (i, row) in cur.iter_mut().enumerate() {
                row[i] = row[i].add(&c, b)?;
            }
        }
    }
    Ok(Poly::from_coefficients(coeffs))
}

fn pow_mod(base: &Poly, mut exp: u32, modulus: &Poly, b: &mut Budget) -> Result<Poly> {
    let mut acc = Poly::one();
    let mut cur = base.div_rem(modulus, b)?.1;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = acc.mul(&cur, b)?.div_rem(modulus, b)?.1;
        }
        exp >>= 1;
        if exp > 0 {
            cur = cur.mul(&cur, b)?.div_rem(modulus, b)?.1;
        }
    }
    Ok(acc)
}

fn identity(d: usize) -> Vec<Vec<Q>> {
    let mut m = vec![vec![Q::zero(); d]; d];
    for (i, row) in m.iter_mut().enumerate() {
        row[i] = Q::one();
    }
    m
}

fn mat_mul(a: &[Vec<Q>], rhs: &[Vec<Q>], b: &mut Budget) -> Result<Vec<Vec<Q>>> {
    let d = a.len();
    b.reserve(d.saturating_mul(d).saturating_mul(size_of::<Q>()))?;
    let mut out = vec![vec![Q::zero(); d]; d];
    for i in 0..d {
        for j in 0..d {
            b.work(d as u64)?;
            let mut sum = Q::zero();
            for k in 0..d {
                if !a[i][k].is_zero() && !rhs[k][j].is_zero() {
                    let prod = a[i][k].mul(&rhs[k][j], b)?;
                    sum = sum.add(&prod, b)?;
                }
            }
            out[i][j] = sum;
        }
    }
    Ok(out)
}

/// Compress `p(u) = q(u^g)` for `g = gcd(k, gcd{i : c_i != 0})` before elimination.
fn compress_gcd(p: &Poly, k: u32) -> (Poly, u32) {
    let mut g = k;
    for (i, c) in p.coefficients().iter().enumerate() {
        if !c.is_zero() && i > 0 {
            g = g.gcd(i as u32);
            if g == 1 {
                return (p.clone(), k);
            }
        }
    }
    if g <= 1 {
        return (p.clone(), k);
    }
    let step = g as usize;
    let cs = p
        .coefficients()
        .iter()
        .step_by(step)
        .cloned()
        .collect::<Vec<_>>();
    (Poly::from_coefficients(cs), k / g)
}

fn prime_factors_desc(mut k: u32) -> Vec<u32> {
    let mut factors = Vec::new();
    let mut f = 2u32;
    while f * f <= k {
        while k.is_multiple_of(f) {
            factors.push(f);
            k /= f;
        }
        f = if f == 2 { 3 } else { f + 2 };
    }
    if k > 1 {
        factors.push(k);
    }
    factors.reverse();
    factors
}

/// Compute monic square-free eliminant `Res_u(p(u), u^k - y)` via prime-factor tower
/// (with structural GCD compression and descending primes so FL runs on minimal bits).
pub(super) fn eliminate_power(p: &Poly, k: u32, b: &mut Budget) -> Result<Poly> {
    let (compressed, rem_k) = compress_gcd(p, k);
    let mut cur = compressed.square_free(b)?;
    for prime in prime_factors_desc(rem_k) {
        cur = match prime {
            2 => eliminate_two(&cur, b)?,
            3 => eliminate_three(&cur, b)?,
            other => eliminate_prime_fl(&cur, other, b)?,
        };
        cur = cur.square_free(b)?;
    }
    Ok(cur)
}

pub(super) fn homogeneous_sub(m_y: &Poly, num: &Poly, den: &Poly, b: &mut Budget) -> Result<Poly> {
    let Some((lead, rest)) = m_y.coefficients().split_last() else {
        return Ok(Poly::zero());
    };
    let mut acc = Poly::constant(lead.clone());
    let mut den_pow = Poly::one();
    for c in rest.iter().rev() {
        den_pow = den_pow.mul(den, b)?;
        acc = acc.mul(num, b)?;
        if !c.is_zero() {
            acc = acc.add(&den_pow.scale(c, b)?, b)?;
        }
    }
    Ok(acc)
}

/// Emit real-line cut polynomials for `sb` into `cover`. When `include_num` is false,
/// emits only domain cuts (`base`, `den`, `guards`) without numerator zeros.
/// Choose rational t values with t^k strictly between successive positive
/// image roots. Isolating once on the Y axis also separates spurious images
/// (e.g. those of negative roots for even k).
fn separators(image: &Poly, k: u32, b: &mut Budget) -> Result<Vec<Q>> {
    let count = positive_root_count(image, b)?;
    if count <= 1 {
        return Ok(Vec::new());
    }
    let partition = crate::Partition::isolate([image], b)?;
    let start = partition
        .roots
        .len()
        .checked_sub(count)
        .ok_or(Error::Invariant("inconsistent image root count"))?;
    b.reserve((count - 1) * size_of::<Q>())?;
    partition.roots[start..]
        .windows(2)
        .map(|pair| {
            let (a, z) = (pair[0].upper(), pair[1].lower());
            if a <= &Q::zero() || z <= a {
                return Err(Error::Invariant("overlapping positive image roots"));
            }
            let mut lo = Q::zero();
            let mut hi = Q::one();
            while hi.pow(i64::from(k), b)? <= *a {
                lo = hi;
                hi = lo.add(&lo, b)?;
            }
            if hi.pow(i64::from(k), b)? < *z {
                return Ok(hi);
            }
            loop {
                let t = lo.midpoint(&hi, b)?;
                let y = t.pow(i64::from(k), b)?;
                if y <= *a {
                    lo = t;
                } else if y >= *z {
                    hi = t;
                } else {
                    return Ok(t);
                }
            }
        })
        .collect()
}

pub(super) fn cuts(
    sb: &SameBase,
    include_num: bool,
    cover: &mut Cover,
    b: &mut Budget,
) -> Result<()> {
    cover.domain(&sb.base, b)?;
    cover.add(sb.base.numerator(), b)?;
    if sb.base.numerator().is_constant() && sb.base.denominator().is_constant() {
        return Ok(());
    }
    let den = sb.base.denominator();
    for (sigma, branch_opt) in [(1i8, &sb.pos), (-1i8, &sb.neg)] {
        let Some(br) = branch_opt else {
            continue;
        };
        let signed_num = if sigma < 0 {
            sb.base.numerator().neg(b)?
        } else {
            sb.base.numerator().clone()
        };
        let head = if include_num {
            [Some(&br.num), Some(&br.den)]
        } else {
            [None, Some(&br.den)]
        };
        for poly in head.into_iter().flatten().chain(br.guards.iter()) {
            let s = strip_zero_roots(poly);
            if s.is_constant() {
                continue;
            }
            let sf = s.square_free(b)?;
            if positive_root_count(&sf, b)? == 0 {
                continue;
            }
            use std::collections::btree_map::Entry;
            let evidence = match cover.power_images.entry((sb.index, sf)) {
                Entry::Occupied(slot) => slot.into_mut(),
                Entry::Vacant(slot) => {
                    let source = slot.key().1.clone();
                    let image = eliminate_power(&source, sb.index, b)?;
                    let separators = separators(&image, sb.index, b)?;
                    b.reserve(2 * size_of::<crate::PowerImage>())?;
                    slot.insert(crate::PowerImage {
                        index: sb.index,
                        source,
                        image,
                        separators,
                    })
                }
            };
            let m_y = &evidence.image;
            let m_x = homogeneous_sub(m_y, &signed_num, den, b)?;
            cover.add(&m_x, b)?;
        }
    }
    Ok(())
}
