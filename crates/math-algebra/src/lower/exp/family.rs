//! Align a finite family of rational exponentials before choosing a sign rule.
use super::super::{Budget, Cover, Item, Poly, Q, Result};
use super::Exp;
use super::alg::{affine_relation, alg_add_const, alg_constant_value, alg_scale, copy_alg};
use super::lin_combo::LinCombo;
use super::lin_lift::unit_exp_one;
use super::poly::{
    MAX_ALIGN_SCALE, MAX_EXP_BITS, MAX_EXP_DEG, MAX_SHIFT, primitive_base, rat_pow_checked,
};
use malachite::base::num::arithmetic::traits::Gcd;

pub(super) struct Family {
    pub(super) t: Item,
    pub(super) terms: Vec<(Q, Q)>,
}

struct Power {
    base: Q,
    n: i64,
    d: u32,
    offset: i64,
    coefficient: Q,
}

impl Power {
    fn new(base: Q, slope: Q, shift: Q, coefficient: Q) -> Option<Self> {
        let (n, d) = slope.exponent()?;
        let (p, q) = shift.exponent()?;
        if d % q != 0 || p.unsigned_abs() > MAX_SHIFT as u64 * u64::from(q) {
            return None;
        }
        Some(Self {
            base,
            n,
            d,
            offset: p * i64::from(d / q),
            coefficient,
        })
    }

    fn shift(&self, h: i64) -> Option<i64> {
        let z = self.offset - self.n * h;
        let d = i64::from(self.d);
        (z % d == 0 && (z / d).unsigned_abs() <= MAX_SHIFT as u64).then_some(z / d)
    }
}

impl Family {
    // For f_i = a_i f + b_i choose an integer h so b_i - a_i h
    // is integral for every row. Then t=(f+h)/D and every term
    // has a rational coefficient and a positive rational base.
    pub(super) fn align(
        cover: &mut Cover,
        input: &[(Q, Option<&Exp>)],
        b: &mut Budget,
    ) -> Result<Option<Self>> {
        let Some((first, f)) = input
            .iter()
            .enumerate()
            .find_map(|(i, (_, e))| e.map(|e| (i, &*e.scale_exp)))
        else {
            return Ok(None);
        };
        b.reserve(input.len() * (size_of::<Power>() + size_of::<(Q, Q)>()))?;
        let mut rows = Vec::with_capacity(input.len());
        let mut d = 1u32;
        for (i, (c, e)) in input.iter().enumerate() {
            let (base, a, k) = match e {
                None => (Q::one(), Q::zero(), Q::zero()),
                Some(e) if i == first => (e.scale_base.clone(), Q::one(), Q::zero()),
                Some(e) => {
                    let Some((a, k)) = affine_relation(cover, f, &e.scale_exp, b)? else {
                        return Ok(None);
                    };
                    (e.scale_base.clone(), a, k)
                }
            };
            let Some(row) = Power::new(base, a, k, c.clone()) else {
                return Ok(None);
            };
            d = d / d.gcd(row.d) * row.d;
            if d > MAX_ALIGN_SCALE {
                return Ok(None);
            }
            rows.push(row);
        }
        let d = i64::from(d);
        b.work(d as u64 * rows.len() as u64)?;
        let Some(h) = (0..d)
            .map(|h| if h > d / 2 { h - d } else { h })
            .find(|&h| rows.iter().all(|r| r.shift(h).is_some()))
        else {
            return Ok(None);
        };
        let mut terms = Vec::with_capacity(rows.len());
        for r in rows {
            let Some(shift) = r.shift(h) else {
                return Ok(None);
            };
            let Some(k) = rat_pow_checked(&r.base, shift, b)? else {
                return Ok(None);
            };
            let Some(base) = rat_pow_checked(&r.base, r.n * (d / i64::from(r.d)), b)? else {
                return Ok(None);
            };
            terms.push((base, r.coefficient.mul(&k, b)?));
        }
        let f = alg_add_const(cover, f, &Q::from(h), b)?;
        let t = alg_scale(cover, &f, &Q::ratio(1, d)?, b)?;
        Ok(Some(Self { terms, t }))
    }

    // Extract the least base. The remaining ratios must have the same
    // primitive generator; their integer exponents determine the stride.
    pub(super) fn polynomial(
        &self,
        cover: &mut Cover,
        invalid: bool,
        b: &mut Budget,
    ) -> Result<Option<Exp>> {
        let Some(min) = self.terms.iter().map(|(r, _)| r).min() else {
            return Ok(None);
        };
        let mut generator = Q::one();
        let mut indices = Vec::new();
        let mut stride = 0u64;
        b.reserve(self.terms.len() * size_of::<usize>())?;
        for (r, _) in &self.terms {
            if r == min {
                indices.push(0);
                continue;
            }
            let Some((p, k)) = primitive_base(&r.div(min, b)?, b)? else {
                return Ok(None);
            };
            if k <= 0 || (!generator.is_one() && generator != p) {
                return Ok(None);
            }
            generator = p;
            stride = stride.gcd(k.unsigned_abs());
            indices.push(k.unsigned_abs());
        }
        let step = stride.max(1);
        let degree = indices.iter().copied().max().unwrap_or(0) / step;
        if degree > MAX_EXP_DEG as u64 {
            return Ok(None);
        }
        b.reserve((degree as usize + 1) * size_of::<Q>())?;
        let mut p = vec![Q::zero(); degree as usize + 1];
        for (k, (_, c)) in indices.into_iter().zip(&self.terms) {
            let slot = &mut p[(k / step) as usize];
            *slot = slot.add(c, b)?;
        }
        let mut e = unit_exp_one();
        e.scale_base = min.clone();
        *e.scale_exp = copy_alg(&self.t, b)?;
        e.ratio_base = generator;
        if stride != 0 {
            *e.ratio_exp = alg_scale(cover, &self.t, &Q::from(stride as i64), b)?;
        }
        e.num = Poly::from_coefficients(p);
        e.invalid = invalid;
        if !e.normalize_scale(cover, b)? {
            return Ok(None);
        }
        Ok(Some(e.normalize(cover, b)?))
    }
}

// All prefix sums include the total. The suffix sums are the
// total minus those same sums, including the empty prefix.
fn bounds(terms: &[(Q, Q)], k: i64, b: &mut Budget) -> Result<Option<(bool, bool)>> {
    let (mut lo, mut hi, mut total) = (Q::zero(), Q::zero(), Q::zero());
    for (r, c) in terms {
        let Some(w) = rat_pow_checked(r, k, b)? else {
            return Ok(None);
        };
        total = total.add(&c.mul(&w, b)?, b)?;
        if total < lo {
            lo = total.clone();
        }
        if total > hi {
            hi = total.clone();
        }
    }
    let left = if terms[0].1.sign().is_gt() {
        lo.is_zero()
    } else {
        hi.is_zero()
    };
    let right = if terms[terms.len() - 1].1.sign().is_gt() {
        hi == total
    } else {
        lo == total
    };
    Ok(Some((left, right)))
}

fn translated_level(mut terms: Vec<(Q, Q)>, b: &mut Budget) -> Result<Option<Q>> {
    terms.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    b.reserve(terms.len() * size_of::<(Q, Q)>())?;
    let mut groups = Vec::with_capacity(terms.len());
    for group in terms.chunk_by(|a, b| a.0 == b.0) {
        let c = group.iter().try_fold(Q::zero(), |s, (_, w)| s.add(w, b))?;
        if !c.is_zero() {
            groups.push((group[0].0.clone(), c));
        }
    }
    let Some((base, _)) = groups.first() else {
        return Ok(None);
    };
    let dir = match bounds(&groups, 0, b)? {
        Some((true, false)) => 1,
        Some((false, true)) => -1,
        _ => return Ok(None),
    };
    let base = base.clone();
    // If all ratios to the least base are D-th powers with maximal D,
    // a rational level giving rational weights lies on the grid k/D.
    let mut d = 0u64;
    for (r, _) in &mut groups {
        *r = r.div(&base, b)?;
        if !r.is_one() && d != 1 {
            let Some((_, power)) = primitive_base(r, b)? else {
                return Ok(None);
            };
            d = d.gcd(power.unsigned_abs());
        }
    }
    if d > 1 {
        for (r, _) in &mut groups {
            let Some(root) = r.exact_root(d, b)? else {
                return Ok(None);
            };
            *r = root;
        }
    }
    search_grid(&groups, dir, d, b)
}

// Summation by parts applied to every prefix makes left feasibility
// downward closed. Suffix feasibility is upward closed. Search their
// intersection on the grid of admissible rational translations.
fn search_grid(terms: &[(Q, Q)], dir: i64, d: u64, b: &mut Budget) -> Result<Option<Q>> {
    let (mut lo, mut hi) = (1, MAX_EXP_BITS as i64 - 1);
    while lo <= hi {
        let mid = (2 * lo - 1).min((lo + hi) / 2);
        let mut k = mid;
        while k <= hi && d > 16 && d / d.gcd(k as u64) > 16 {
            b.work(1)?;
            k += 1;
        }
        if k > hi {
            hi = mid - 1;
            continue;
        }
        match bounds(terms, dir * k, b)? {
            Some((true, true)) => return Ok(Some(Q::ratio(dir * k, d as i64)?)),
            Some((l, r)) if (dir > 0 && l) || (dir < 0 && r) => lo = k + 1,
            _ => hi = k - 1,
        }
    }
    Ok(None)
}

pub(super) fn sum_cuts(lc: &LinCombo, cover: &mut Cover, b: &mut Budget) -> Result<bool> {
    b.reserve(lc.terms.len() * size_of::<(Q, Option<&Exp>)>())?;
    let mut input = Vec::with_capacity(lc.terms.len());
    for term in &lc.terms {
        let Some(mut c) = alg_constant_value(&term.alg, b)? else {
            return Ok(false);
        };
        let atom = match &term.trans {
            None => None,
            Some(Item::Exp(e)) if e.is_monomial() && !e.den.is_zero() => {
                c = c
                    .mul(&e.num.coefficient(0), b)?
                    .div(&e.den.coefficient(0), b)?;
                Some(e.as_ref())
            }
            _ => return Ok(false),
        };
        input.push((c, atom));
    }
    let Some(group) = Family::align(cover, &input, b)? else {
        return Ok(false);
    };
    if let Some(e) = group.polynomial(cover, false, b)? {
        e.cuts(cover, b)?;
    } else {
        let h = translated_level(group.terms, b)?.unwrap_or_else(Q::zero);
        let shifted = alg_add_const(cover, &group.t, &h.neg(), b)?;
        cover.level(h, b)?;
        super::factored::factor_cuts(cover, &shifted, b)?;
    }
    Ok(true)
}
