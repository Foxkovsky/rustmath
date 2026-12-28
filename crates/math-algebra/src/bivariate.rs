//! Rational graph factors in Q(x)[y]. Lift the coefficients of each
//! root at a rational point where the leading coefficient is nonzero.
//! The last check is exact division in Q[x][y], including the content.
use crate::{Budget, Error, Poly, Q, Result};
use math_kernel::Resource;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LinearFactors {
    /// F(x,y) = content(x) times the product of the powered factors.
    /// This includes the original scalar and every vertical component.
    pub content: Poly,
    pub factors: Vec<LinearFactor>,
}

/// All primitive rational graph factors of a nonzero polynomial.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PartialLinearFactors {
    /// Coefficients in ascending powers of y, including the vertical content.
    /// The zero polynomial has an empty residual and no factors.
    pub residual: Vec<Poly>,
    pub factors: Vec<LinearFactor>,
}

/// A primitive factor denominator(x) y - numerator(x), with a monic
/// denominator. A pole excludes a point of this particular graph.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LinearFactor {
    pub numerator: Poly,
    pub denominator: Poly,
    pub multiplicity: usize,
}

impl LinearFactor {
    fn new(u: &Poly, v: &Poly, multiplicity: usize, b: &mut Budget) -> Result<Self> {
        let g = u.gcd(v, b)?;
        let d = v.exact_div(&g, b)?;
        let scale = Q::one().div(d.leading().ok_or(Error::DivisionByZero)?, b)?;
        Ok(Self {
            numerator: u.exact_div(&g, b)?.scale(&scale, b)?,
            denominator: d.scale(&scale, b)?,
            multiplicity,
        })
    }

    /// A finite Taylor prefix can suggest a spurious root. Commit each
    /// quotient only after the constant remainder has vanished as well.
    fn divide(&self, f: &[Poly], b: &mut Budget) -> Result<Option<Vec<Poly>>> {
        let (leading, rest) = f.split_last().ok_or(Error::Invariant("zero dividend"))?;
        if rest.is_empty() {
            return Ok(None);
        }
        b.reserve(rest.len().saturating_mul(size_of::<Poly>()))?;
        let mut quotient = Vec::with_capacity(rest.len());
        let mut carry = leading.clone();
        for p in rest.iter().rev() {
            b.work(1)?;
            let (q, r) = carry.div_rem(&self.denominator, b)?;
            if !r.is_zero() {
                return Ok(None);
            }
            carry = p.add(&q.mul(&self.numerator, b)?, b)?;
            quotient.push(q);
        }
        if !carry.is_zero() {
            return Ok(None);
        }
        quotient.reverse();
        Ok(Some(quotient))
    }
}

/// Recover every distinct primitive linear factor over Q(x), including
/// its multiplicity. Multiply the remaining polynomial by these factors
/// to recover the input exactly, with no assumptions about its zero set.
pub fn extract_linear_in_y(f: &[Poly], b: &mut Budget) -> Result<PartialLinearFactors> {
    extract(f, Search::AllLinear, b)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Search {
    AllLinear,
    RequireSplit,
}

fn extract(mut f: &[Poly], search: Search, b: &mut Budget) -> Result<PartialLinearFactors> {
    b.work(f.len() as u64)?;
    while f.last().is_some_and(Poly::is_zero) {
        f = &f[..f.len() - 1];
    }
    let Some(a) = f.last() else {
        return Ok(PartialLinearFactors {
            residual: vec![],
            factors: vec![],
        });
    };
    b.reserve(
        f.len()
            .saturating_mul(size_of::<LinearFactor>() + size_of::<Poly>()),
    )?;
    let mut residual = f.to_vec();
    let primitive = primitive(f, a, b)?;
    let mut factors = candidates(primitive.as_ref().map_or(f, |(_, g)| g), search, b)?;
    for factor in &mut factors {
        let upper = factor.multiplicity;
        factor.multiplicity = 0;
        for _ in 0..upper {
            let Some(q) = factor.divide(&residual, b)? else {
                break;
            };
            residual = q;
            factor.multiplicity += 1;
        }
    }
    factors.retain(|r| r.multiplicity != 0);
    Ok(PartialLinearFactors { residual, factors })
}

/// Input is in increasing powers of y. A missing split does not establish
/// the absence of real solutions. Even a single nonlinear residual factor
/// prevents returning a list of graphs.
pub fn split_linear_in_y(f: &[Poly], b: &mut Budget) -> Result<Option<LinearFactors>> {
    let PartialLinearFactors {
        mut residual,
        factors,
    } = extract(f, Search::RequireSplit, b)?;
    if residual.len() > 1 {
        return Ok(None);
    }
    Ok(Some(LinearFactors {
        content: residual.pop().unwrap_or_else(Poly::zero),
        factors,
    }))
}

/// Remove vertical content before determining a Taylor order. The
/// division check still uses the original coefficients and returns the
/// full residual including the scalar and multiplicities.
fn primitive(f: &[Poly], a: &Poly, b: &mut Budget) -> Result<Option<(Poly, Vec<Poly>)>> {
    if f.len() <= 2 || a.is_constant() {
        return Ok(None);
    }
    let mut common = a.clone();
    for p in f.iter().rev().skip(1) {
        b.work(1)?;
        common = common.gcd(p, b)?;
        if common.is_constant() {
            return Ok(None);
        }
    }
    b.reserve(f.len().saturating_mul(size_of::<Poly>()))?;
    f.iter()
        .map(|p| p.exact_div(&common, b))
        .collect::<Result<Vec<_>>>()
        .map(|g| Some((common, g)))
}

fn candidates(f: &[Poly], search: Search, b: &mut Budget) -> Result<Vec<LinearFactor>> {
    let a = f.last().ok_or(Error::Invariant("no leading coefficient"))?;
    Ok(match f {
        [_] => vec![],
        [p, _] => vec![LinearFactor::new(&p.neg(b)?, a, 1, b)?],
        [p, q, _] => {
            let disc = q.mul(q, b)?.sub(&a.mul(p, b)?.scale(&Q::from(4), b)?, b)?;
            let Some(root) = disc.exact_sqrt(b)? else {
                return Ok(vec![]);
            };
            let v = a.scale(&Q::from(2), b)?;
            if root.is_zero() {
                vec![LinearFactor::new(&q.neg(b)?, &v, 2, b)?]
            } else {
                vec![
                    LinearFactor::new(&q.add(&root, b)?.neg(b)?, &v, 1, b)?,
                    LinearFactor::new(&root.sub(q, b)?, &v, 1, b)?,
                ]
            }
        }
        _ => return lift(f, a, search, b),
    })
}

fn copied(values: &[Q], b: &mut Budget) -> Result<()> {
    for q in values {
        b.bits(q.bits())?;
        b.reserve(q.bits().div_ceil(8).saturating_mul(2))?;
        b.work(1)?;
    }
    Ok(())
}

fn translate(p: &Poly, s: &Q, b: &mut Budget) -> Result<Poly> {
    if s.is_zero() || p.is_constant() {
        return Ok(p.clone());
    }
    b.reserve(p.coefficients().len().saturating_mul(2 * size_of::<Q>()))?;
    copied(p.coefficients(), b)?;
    let mut a = p.coefficients().to_vec();
    for k in (0..a.len() - 1).rev() {
        for j in k..a.len() - 1 {
            a[j] = a[j].add(&a[j + 1].mul(s, b)?, b)?;
        }
    }
    Ok(Poly::from_coefficients(a))
}

/// Substitute y=r+u z into a local equation in u=x−s. If r has
/// multiplicity m at u=0, the coefficient of z^m has order m. Lower
/// powers can have smaller order when some branches fail to lift.
fn descend(f: &[Poly], r: &Q, m: usize, b: &mut Budget) -> Result<Vec<Poly>> {
    b.reserve(f.len().saturating_mul(size_of::<Poly>()))?;
    let mut a = f.to_vec();
    if !r.is_zero() {
        for k in (0..a.len() - 1).rev() {
            for j in k..a.len() - 1 {
                b.work(1)?;
                a[j] = a[j].add(&a[j + 1].scale(r, b)?, b)?;
            }
        }
    }
    // Remove exactly the common power of u so the specialization is
    // nonzero. Its degree and total surviving multiplicity are at most m.
    let mut order = m;
    for (i, p) in a.iter().take(m).enumerate() {
        if i >= order {
            break;
        }
        if p.is_zero() {
            continue;
        }
        for (k, c) in p.coefficients().iter().take(order - i).enumerate() {
            b.work(1)?;
            if !c.is_zero() {
                order = i + k;
                break;
            }
        }
    }
    if order == 0 {
        return Err(Error::Invariant("nonroot in Taylor lift"));
    }
    for (i, p) in a.iter_mut().enumerate() {
        b.work(1)?;
        if p.is_zero() || i == order {
            continue;
        }
        let c = p.coefficients();
        let remove = order.saturating_sub(i);
        let pad = i.saturating_sub(order);
        if c.len() <= remove {
            return Err(Error::Invariant("invalid Taylor valuation"));
        }
        let len = (c.len() - remove)
            .checked_add(pad)
            .ok_or(Resource::Memory)?;
        b.work(len as u64)?;
        b.reserve(len.saturating_mul(2 * size_of::<Q>()))?;
        let mut coeff = Vec::with_capacity(len);
        coeff.resize(pad, Q::zero());
        copied(&c[remove..], b)?;
        coeff.extend_from_slice(&c[remove..]);
        *p = Poly::from_coefficients(coeff);
    }
    Ok(a)
}

struct Node {
    equation: Vec<Poly>,
    prefix: Vec<Q>,
    count: usize,
}

impl Node {
    fn specialized(&self, b: &mut Budget) -> Result<Poly> {
        b.work(self.equation.len() as u64)?;
        b.reserve(self.equation.len().saturating_mul(2 * size_of::<Q>()))?;
        let mut values = Vec::with_capacity(self.equation.len());
        for p in &self.equation {
            if let Some(q) = p.coefficients().first() {
                copied(std::slice::from_ref(q), b)?;
                values.push(q.clone());
            } else {
                values.push(Q::zero());
            }
        }
        Ok(Poly::from_coefficients(values))
    }
}

fn center(p: &Poly, b: &mut Budget) -> Result<Q> {
    for k in 0..p.coefficients().len() {
        let q = Q::from(i64::try_from(k).map_err(|_| Resource::Operations)?);
        if !p.eval(&q, b)?.is_zero() {
            return Ok(q);
        }
    }
    Err(Error::Invariant("zero leading coefficient"))
}

/// If v y - u divides F, v divides the leading coefficient a. Thus a y
/// is polynomial on this branch, of degree at most deg_x(F) by additivity
/// of x-degrees. That many Taylor coefficients plus the constant suffice.
fn lift(f: &[Poly], a: &Poly, search: Search, b: &mut Budget) -> Result<Vec<LinearFactor>> {
    let n = f.len();
    let d = f.iter().filter_map(Poly::degree).max().unwrap_or(0);
    let s = center(a, b)?;
    b.reserve(n.saturating_mul(2 * size_of::<Node>() + size_of::<Poly>()))?;
    let equation = f
        .iter()
        .map(|p| translate(p, &s, b))
        .collect::<Result<Vec<_>>>()?;
    let leading = equation[n - 1].clone();
    let mut pending = Vec::with_capacity(n);
    pending.push(Node {
        equation,
        prefix: vec![],
        count: n - 1,
    });
    let mut roots = Vec::with_capacity(n - 1);
    while let Some(node) = pending.pop() {
        let g = node.specialized(b)?;
        if g.is_zero() || g.degree() > Some(node.count) {
            return Err(Error::Invariant("invalid root multiplicity"));
        }
        let split = g.split_rational(b)?;
        // In a complete split every pole is away from the center, so
        // all m root occurrences have a rational next coefficient.
        if search == Search::RequireSplit
            && (g.degree() != Some(node.count) || !split.cofactor.is_constant())
        {
            return Ok(vec![]);
        }
        for (r, m) in split.roots {
            let k = node.prefix.len();
            b.work((k + 1) as u64)?;
            b.reserve((k + 1).saturating_mul(2 * size_of::<Q>()))?;
            copied(&node.prefix, b)?;
            let mut prefix = Vec::with_capacity(k + 1);
            prefix.extend_from_slice(&node.prefix);
            if k < d {
                let equation = descend(&node.equation, &r, m, b)?;
                prefix.push(r);
                pending.push(Node {
                    equation,
                    prefix,
                    count: m,
                });
            } else {
                prefix.push(r);
                let series = leading.mul(&Poly::from_coefficients(prefix), b)?;
                let co = series.coefficients();
                b.reserve((d + 1).saturating_mul(2 * size_of::<Q>()))?;
                let local = &co[..co.len().min(d + 1)];
                copied(local, b)?;
                let local = Poly::from_coefficients(local.to_vec());
                roots.push(LinearFactor::new(
                    &translate(&local, &s.neg(), b)?,
                    a,
                    m,
                    b,
                )?);
            }
        }
    }
    Ok(roots)
}

/// Return one product across both orientations. Keep the vertical
/// content in x before swapping the variables of the residual. Factors
/// linear in both coordinates always belong to the first pass.
pub fn split_graphs(f: &[Poly], b: &mut Budget) -> Result<Option<crate::GraphProduct<Poly>>> {
    let PartialLinearFactors {
        mut residual,
        factors,
    } = extract_linear_in_y(f, b)?;
    let (coefficient, reverse) = if residual.len() <= 1 {
        (residual.pop().unwrap_or_else(Poly::zero), vec![])
    } else {
        let a = residual.last().ok_or(Error::Invariant("no residual"))?;
        let (c, r) = primitive(&residual, a, b)?.unwrap_or_else(|| (Poly::one(), residual));
        let Some(inverse) = split_linear_in_y(&transpose(&r, b)?, b)? else {
            return Ok(None);
        };
        // Any remaining content in y would describe extra horizontal
        // components. Only a nonzero scalar can be folded back into C(x).
        let [scale] = inverse.content.coefficients() else {
            return Ok(None);
        };
        (c.scale(scale, b)?, inverse.factors)
    };
    Ok(Some(crate::GraphProduct {
        coefficient,
        factors,
        reverse,
    }))
}

fn transpose(f: &[Poly], b: &mut Budget) -> Result<Vec<Poly>> {
    let n = f
        .iter()
        .map(|p| p.coefficients().len())
        .max()
        .unwrap_or_default();
    let cells = n.checked_mul(f.len()).ok_or(Resource::Memory)?;
    b.work(u64::try_from(cells).map_err(|_| Resource::Operations)?)?;
    b.reserve(n.saturating_mul(size_of::<Poly>()))?;
    b.reserve(cells.saturating_mul(2 * size_of::<Q>()))?;
    for p in f {
        copied(p.coefficients(), b)?;
    }
    let mut columns = Vec::with_capacity(n);
    for i in 0..n {
        b.check()?;
        columns.push(Poly::from_coefficients(
            f.iter().map(|p| p.coefficient(i)).collect(),
        ));
    }
    Ok(columns)
}
