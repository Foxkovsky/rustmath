//! Check positive power images by divisibility and sign changes. All root
//! isolation and resultant construction belong to the untrusted producer.
use std::collections::BTreeMap;

use super::super::super::{
    PowerImage,
    arithmetic::{P, polynomial, rational, tarski},
};
use super::super::{CertError, Meter, Q, Result, SignDomain};
use super::eliminate::{homogeneous_sub, strip_zero_roots};
use super::{MAX_DEGREE, MAX_INDEX, branch::stretch_poly, monic, unit_monomial};

pub(in crate::real::expression) fn cauchy_bound(p: &[Q], m: &mut Meter<'_>) -> Result<Q> {
    let lead = p
        .last()
        .filter(|c| !c.is_zero())
        .ok_or(CertError::NonCanonicalWitness)?
        .abs();
    let bits = m.bits();
    let mut max_ratio = Q::zero();
    for c in &p[..p.len() - 1] {
        let ratio = c.abs().checked_div(&lead, bits)?;
        if ratio > max_ratio {
            max_ratio = ratio;
        }
    }
    max_ratio.checked_add(&Q::one(), bits)
}

fn positive_count(sf: &[Q], m: &mut Meter<'_>) -> Result<usize> {
    let hi = cauchy_bound(sf, m)?;
    usize::try_from(tarski(sf, None, Some((&Q::zero(), &hi)), m)?)
        .map_err(|_| CertError::CompletenessUnproved)
}

pub(in crate::real::expression) fn has_positive_roots(p: &[Q], m: &mut Meter<'_>) -> Result<bool> {
    let s = strip_zero_roots(p);
    Ok(s.len() > 1 && positive_count(&m.square_free(&s)?, m)? != 0)
}

#[derive(Debug)]
pub(in crate::real) struct Images(BTreeMap<(u32, P), Projection>);

#[derive(Debug)]
struct Projection {
    image: P,
    cuts: Vec<(Q, Q)>,
}

impl Images {
    pub(in crate::real) fn check(items: &[PowerImage], m: &mut Meter<'_>) -> Result<Self> {
        let mut table = BTreeMap::new();
        for item in items {
            let k = item.index;
            if !(1..=MAX_INDEX).contains(&k)
                || item.source.len() > 2 * MAX_DEGREE + 1
                || item.image.len() > item.source.len()
                || item.image.len() < 2
                || item.separators.len() >= item.image.len() - 1
            {
                return Err(CertError::NonCanonicalWitness);
            }
            m.pay(1, size_of::<Projection>() + size_of::<P>())?;
            let source = polynomial(&item.source, m)?;
            let image = polynomial(&item.image, m)?;
            let lifted = stretch_poly(&image, k as usize, m)?;
            m.divides(&lifted, &source)?;

            // One crossing per interval, including the tail. Equality with the
            // global count proves there are no other positive image roots.
            let mut last = image[0].sign_i8();
            m.pay(
                item.separators.len(),
                item.separators.len() * size_of::<(Q, Q)>(),
            )?;
            let mut cuts = Vec::with_capacity(item.separators.len());
            for text in &item.separators {
                m.pay(k as usize, 0)?;
                let t = rational(text, m)?;
                let y = t.checked_pow(k, m.bits())?;
                if t.sign_i8() <= 0
                    || cuts.last().is_some_and(|(prev, _)| &t <= prev)
                    || last * m.eval(&image, &y)? != -1
                {
                    return Err(CertError::CompletenessUnproved);
                }
                last = -last;
                cuts.push((t, y));
            }
            let sf = m.square_free(&image)?;
            if last != -1 || sf.len() != image.len() || positive_count(&sf, m)? != cuts.len() + 1 {
                return Err(CertError::CompletenessUnproved);
            }
            if table
                .insert((k, source), Projection { image, cuts })
                .is_some()
            {
                return Err(CertError::NonCanonicalWitness);
            }
        }
        Ok(Self(table))
    }
}

fn constant_sign(p: &[Q], k: u32, y: Q, m: &mut Meter<'_>) -> Result<i8> {
    // The unique positive root of t^k-y lies in (0,y+1).
    if !(1..=MAX_INDEX).contains(&k) || y.sign_i8() <= 0 {
        return Err(CertError::CompletenessUnproved);
    }
    m.coefficients(k as usize + 1)?;
    let mut f = unit_monomial(k as usize);
    f[0] = y.neg();
    let hi = y.checked_add(&Q::one(), m.bits())?;
    match tarski(&f, Some(p), Some((&Q::zero(), &hi)), m)? {
        s @ -1..=1 => Ok(s as i8),
        _ => Err(CertError::CompletenessUnproved),
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn eval_poly_signs(
    p: &[Q],
    k: u32,
    signed_num: &[Q],
    base_den: &[Q],
    active: &[bool],
    d_signs: &[i8],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Vec<i8>> {
    m.pay(active.len(), active.len())?;
    let fill = |sign| active.iter().map(|&ok| if ok { sign } else { 0 }).collect();
    let p = strip_zero_roots(p);
    if p.len() <= 1 || !active.iter().any(|&v| v) {
        return Ok(fill(p.first().map_or(0, Q::sign_i8)));
    }
    if let ([n], [d]) = (signed_num, base_den) {
        return Ok(fill(constant_sign(&p, k, n.checked_div(d, m.bits())?, m)?));
    }
    let sf = monic(&m.square_free(&p)?, m)?;
    if positive_count(&sf, m)? == 0 {
        return Ok(fill(p[0].sign_i8()));
    }
    let key = (k, sf);
    let Projection { image, cuts } = line
        .power_images()
        .and_then(|images| images.0.get(&key))
        .ok_or(CertError::CompletenessUnproved)?;
    let s = &key.1;
    let projected = homogeneous_sub(image, signed_num, base_den, m)?;
    let signs = line.signs(&projected, m)?;
    // t -> t^k is strictly increasing on this branch. S divides M(t^k),
    // so each slab has at most one S root. At an M zero only a crossing
    // of S proves a real preimage. Use P itself on either side to keep
    // even multiplicities and its leading sign.
    let mut endpoints = vec![(p[0].sign_i8(), s[0].sign_i8(), image[0].sign_i8())];
    for (t, y) in cuts {
        endpoints.push((m.eval(&p, t)?, m.eval(s, t)?, m.eval(image, y)?));
    }
    endpoints.push((p[p.len() - 1].sign_i8(), 1, 1));
    let mut out = vec![0; line.len()];
    for (i, &ok) in active.iter().enumerate() {
        if !ok {
            continue;
        }
        let (mut j, mut end) = (0, cuts.len());
        while j < end {
            let mid = (j + end) / 2;
            if line.compare_rational_at(i, signed_num, base_den, d_signs[i], &cuts[mid].1, m)? > 0 {
                j = mid + 1;
            } else {
                end = mid;
            }
        }
        let (left, sl, ml) = endpoints[j];
        let (right, sr, _) = endpoints[j + 1];
        // The homogeneous substitution includes D^deg(M).
        let sign = if image.len().is_multiple_of(2) {
            signs[i] * d_signs[i]
        } else {
            signs[i]
        };
        out[i] = if sign == 0 && sl != sr {
            0
        } else if sign == -ml {
            right
        } else {
            left
        };
    }
    Ok(out)
}
