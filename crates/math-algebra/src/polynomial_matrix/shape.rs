//! A separating linear form for finite affine plane schemes.
//! Only the reduced set of points is parametrized. Both equation
//! identities keep multiplicity information when the ideal needs it.
use super::{Budget, Error, Matrix, Poly, Q, Result, polynomial_fibers, projection, reduction};
use math_kernel::Resource;

/// At every common complex zero, t = x + shear*y is a root of
/// eliminant and y = ordinate(t). Each root produces exactly one point.
/// For the sheared input rows H, eliminate.H = R(t) != 0, and
/// recover.H = (y-ordinate)^power modulo the square-free part of R.
/// Multipliers follow input order with ascending powers of y.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PlaneShape {
    pub shear: i64,
    pub eliminant: Poly,
    pub ordinate: Poly,
    pub power: usize,
    pub eliminate: Vec<Vec<Poly>>,
    pub recover: Vec<Vec<Poly>>,
}

enum Attempt {
    Infinite,
    Collision,
    Done(PlaneShape),
}

/// Rows are polynomials in y whose coefficients are polynomials in x.
/// Return None for a positive-dimensional common zero set. The zero
/// rows are allowed, and a unit eliminant describes the empty set.
pub fn separate_plane(input: &[Vec<Poly>], b: &mut Budget) -> Result<Option<PlaneShape>> {
    b.work(input.len() as u64)?;
    b.reserve(input.len().saturating_mul(size_of::<(usize, usize)>()))?;
    let mut order = Vec::with_capacity(input.len());
    for (i, p) in input.iter().enumerate() {
        b.work(p.len() as u64)?;
        let degree = p
            .iter()
            .enumerate()
            .filter_map(|(j, c)| c.degree().map(|d| d.saturating_add(j)))
            .max();
        match degree {
            Some(0) => {
                reduction::storage(input.len(), 1, b)?;
                let mut a = vec![vec![]; input.len()];
                a[i].push(Poly::one());
                return Ok(Some(empty(0, a, b)?));
            }
            Some(d) => order.push((i, d)),
            None => {}
        }
    }
    if order.len() < 2 {
        return Ok(None);
    }
    let main = order
        .iter()
        .enumerate()
        .max_by_key(|(_, (_, d))| *d)
        .map_or(0, |(i, _)| i);
    order.swap(0, main);
    // Each distinct pair rules out at most one shear. A nonzero
    // homogeneous leading form also rules out finitely many.
    let mut s = 0i64;
    loop {
        b.work(1)?;
        match attempt(input, &order, s, b)? {
            Attempt::Done(a) => return Ok(Some(a)),
            Attempt::Infinite => return Ok(None),
            Attempt::Collision => {
                s = if s > 0 {
                    -s
                } else {
                    1i64.checked_sub(s).ok_or(Resource::Operations)?
                }
            }
        }
    }
}

fn empty(shear: i64, eliminate: Matrix, b: &mut Budget) -> Result<PlaneShape> {
    reduction::storage(eliminate.len(), 0, b)?;
    Ok(PlaneShape {
        shear,
        eliminant: Poly::one(),
        ordinate: Poly::zero(),
        power: 1,
        recover: vec![vec![]; eliminate.len()],
        eliminate,
    })
}

// Expand c(t-s*y) by successive scaled derivatives. The coefficient
// of the top y power must be a nonzero constant after the shear.
fn transform(row: &[Poly], degree: usize, s: i64, b: &mut Budget) -> Result<Vec<Poly>> {
    let n = degree.checked_add(1).ok_or(Resource::Memory)?;
    reduction::storage(1, n, b)?;
    b.work(row.len() as u64)?;
    let mut out = vec![Poly::zero(); n];
    for (j, p) in row.iter().enumerate().filter(|(_, p)| !p.is_zero()) {
        let mut term = p.clone();
        out[j] = out[j].add(p, b)?;
        for (k, c) in out[j + 1..].iter_mut().enumerate() {
            if term.is_constant() || s == 0 {
                break;
            }
            let step = Q::ratio(-s, i64::try_from(k + 1).map_err(|_| Resource::Operations)?)?;
            term = term.derivative(b)?.scale(&step, b)?;
            *c = c.add(&term, b)?;
        }
    }
    Ok(out)
}

struct Layout<'a> {
    order: &'a [(usize, usize)],
    height: usize,
    d: usize,
    p: usize,
}

impl Layout<'_> {
    fn shifts(&self, i: usize) -> usize {
        if i == 0 { self.p } else { self.d }
    }
    fn unpack(&self, weights: &[Poly], extra: usize, b: &mut Budget) -> Result<Matrix> {
        reduction::storage(self.height, self.d.saturating_add(extra), b)?;
        let mut out = vec![vec![]; self.height];
        let mut at = 0;
        for (i, &(j, _)) in self.order.iter().enumerate() {
            let n = self.shifts(i);
            out[j] = weights[at..at + n].to_vec();
            out[j].resize(n + extra, Poly::zero());
            at += n;
        }
        Ok(out)
    }
}

fn attempt(
    input: &[Vec<Poly>],
    order: &[(usize, usize)],
    s: i64,
    b: &mut Budget,
) -> Result<Attempt> {
    b.reserve(
        order
            .len()
            .saturating_mul(size_of::<Vec<Poly>>() + size_of::<&[Poly]>()),
    )?;
    let mut system = Vec::with_capacity(order.len());
    for &(i, d) in order {
        let h = transform(&input[i], d, s, b)?;
        if h[d].is_zero() {
            return Ok(Attempt::Collision);
        }
        system.push(h);
    }
    let layout = Layout {
        order,
        height: input.len(),
        d: order[0].1,
        p: order[1..].iter().map(|(_, d)| *d).max().unwrap_or(1),
    };
    let refs = system.iter().map(Vec::as_slice).collect::<Vec<_>>();
    let mut m = projection::shifted(&refs, layout.d, layout.p, b)?;
    let width = layout.d + layout.p;
    let height = m.len();
    // Carry the row combinations through the same elimination as
    // project_y. At full rank one nonzero constant row suffices.
    reduction::storage(height, width.saturating_add(height), b)?;
    for (i, row) in m.iter_mut().enumerate() {
        row.resize(width + height, Poly::zero());
        row[width + i] = Poly::one();
    }
    reduction::storage(height, width + height, b)?;
    let n = width - 1;
    let r = reduction::forward(m.clone(), n, b)?;
    if r.pivots.len() != n {
        return Ok(Attempt::Infinite);
    }
    b.work(height as u64)?;
    let Some(z) = r.rows[n..]
        .iter()
        .filter(|v| !v[n].is_zero())
        .min_by_key(|v| v[n].degree())
    else {
        return Ok(Attempt::Infinite);
    };
    let a = layout.unpack(&z[width..], 0, b)?;
    if z[n].is_constant() {
        return Ok(Attempt::Done(empty(s, a, b)?));
    }
    let locus = z[n].square_free(b)?;
    let Some(parts) = fibers(&m, &r.rows[n - 1], width, &locus, b)? else {
        return Ok(Attempt::Collision);
    };
    let (u, power, recover) = combine(parts, &layout, &locus, b)?;
    let eliminant = filter(&system, &u, locus, b)?;
    Ok(Attempt::Done(PlaneShape {
        shear: s,
        eliminant,
        ordinate: u,
        power,
        eliminate: a,
        recover,
    }))
}

struct Part {
    modulus: Poly,
    center: Poly,
    power: usize,
    weights: Vec<Poly>,
}

fn product(a: &Poly, d: &Poly, q: &Poly, b: &mut Budget) -> Result<Poly> {
    Ok(a.mul(d, b)?.div_rem(q, b)?.1)
}

// On the regular components the last pivot gives a*y+c. At
// exceptional parameters use the smallest-degree polynomial in the
// specialized row space. It has just one distinct root iff it is a
// power of a linear form. A unit excludes the entire component.
fn fibers(
    m: &Matrix,
    row: &[Poly],
    width: usize,
    locus: &Poly,
    b: &mut Budget,
) -> Result<Option<Vec<Part>>> {
    let a = &row[width - 2];
    let singular = locus.gcd(a, b)?;
    let regular = locus.exact_div(&singular, b)?;
    let bad = polynomial_fibers(m, width, &singular, b)?;
    b.reserve((bad.len() + 1).saturating_mul(size_of::<Part>()))?;
    let mut out = Vec::with_capacity(bad.len() + 1);
    if !regular.is_one() {
        let inv = a.inverse_mod(&regular, b)?;
        let center = product(&row[width - 1], &inv, &regular, b)?.neg(b)?;
        b.reserve(m.len().saturating_mul(size_of::<Poly>()))?;
        let weights = row[width..]
            .iter()
            .map(|c| product(c, &inv, &regular, b))
            .collect::<Result<_>>()?;
        out.push(Part {
            modulus: regular,
            center,
            power: 1,
            weights,
        });
    }
    for mut item in bad {
        let Some(&j) = item.pivots.last() else {
            return Ok(None);
        };
        let power = width - 1 - j;
        let mut v = item.rows.swap_remove(item.pivots.len() - 1);
        let q = item.modulus;
        let center = if power == 0 {
            Poly::zero()
        } else {
            v[j + 1].scale(
                &Q::ratio(-1, i64::try_from(power).map_err(|_| Resource::Operations)?)?,
                b,
            )?
        };
        let pow = linear_power(&center, power, &q, b)?;
        if !v[j..width].iter().rev().eq(&pow) {
            return Ok(None);
        }
        v.drain(..width);
        out.push(Part {
            modulus: q,
            center,
            power,
            weights: v,
        });
    }
    Ok(Some(out))
}

fn linear_power(center: &Poly, n: usize, q: &Poly, b: &mut Budget) -> Result<Vec<Poly>> {
    reduction::storage(1, n + 1, b)?;
    let mut out = vec![Poly::zero(); n + 1];
    out[n] = Poly::one();
    for k in (1..=n).rev() {
        let numerator = i64::try_from(k).map_err(|_| Resource::Operations)?;
        let denominator = i64::try_from(n - k + 1).map_err(|_| Resource::Operations)?;
        out[k - 1] =
            product(&out[k], center, q, b)?.scale(&Q::ratio(-numerator, denominator)?, b)?;
    }
    Ok(out)
}

// Join by CRT. On each component raise the proved relation to
// the common exponent by multiplying its cofactors, never dividing
// by a polynomial that may vanish on the component.
fn combine(
    parts: Vec<Part>,
    layout: &Layout<'_>,
    locus: &Poly,
    b: &mut Budget,
) -> Result<(Poly, usize, Matrix)> {
    b.work(parts.len() as u64)?;
    let power = parts.iter().map(|p| p.power).max().unwrap_or(0).max(1);
    let len = parts
        .first()
        .ok_or(Error::Invariant("no component on a nonconstant locus"))?
        .weights
        .len();
    reduction::storage(1, len, b)?;
    let mut recover = layout.unpack(&vec![Poly::zero(); len], power, b)?;
    let mut u = Poly::zero();
    for part in parts {
        let q = &part.modulus;
        let outside = locus.exact_div(q, b)?;
        let selector = outside.mul(&outside.inverse_mod(q, b)?, b)?;
        u = u.add(&product(&selector, &part.center, locus, b)?, b)?;
        let powers = linear_power(&part.center, power - part.power, q, b)?;
        let mut at = 0;
        for (i, &(j, _)) in layout.order.iter().enumerate() {
            let n = layout.shifts(i);
            b.work(n.saturating_mul(powers.len()) as u64)?;
            for (shift, w) in part.weights[at..at + n].iter().enumerate() {
                if w.is_zero() {
                    continue;
                }
                let c = product(w, &selector, locus, b)?;
                for (k, v) in powers.iter().enumerate().filter(|(_, v)| !v.is_zero()) {
                    let slot = &mut recover[j][shift + k];
                    *slot = slot.add(&product(&c, v, locus, b)?, b)?;
                }
            }
            at += n;
        }
    }
    for p in &mut recover {
        while p.last().is_some_and(Poly::is_zero) {
            p.pop();
        }
    }
    Ok((u, power, recover))
}

// The chosen constant combination may also vanish where additional
// rows exclude a point. Intersect every original row on the graph.
fn filter(rows: &Matrix, u: &Poly, mut g: Poly, b: &mut Budget) -> Result<Poly> {
    for row in rows {
        if g.is_one() {
            break;
        }
        let mut value = Poly::zero();
        b.work(row.len() as u64)?;
        for c in row.iter().rev() {
            value = product(&value, u, &g, b)?.add(c, b)?;
        }
        g = g.gcd(&value, b)?;
    }
    Ok(g)
}
