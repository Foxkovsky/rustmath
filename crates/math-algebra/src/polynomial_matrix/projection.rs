//! Exact finite projection onto t for polynomials in Q[t][y].
//! A generalized Sylvester matrix gives a short list of candidate
//! parameters. Recover the actual gcd after specialization, including
//! where the formal leading coefficients vanish.
use super::{Budget, Matrix, Poly, PolynomialFiber, Result, polynomial_fibers, reduction::storage};

/// The monic square-free eliminant vanishes at exactly the finite
/// t-coordinates of common complex zeros. One means the empty set.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FiberProjection {
    pub eliminant: Poly,
    pub fibers: Vec<VerticalFiber>,
}

/// The moduli are pairwise coprime and multiply to the eliminant.
/// At every root of this modulus the specialized monic gcd is
/// `equation` in ascending powers of y. An empty equation means
/// all y are possible. Multiplicities are those of the specialized gcd.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VerticalFiber {
    pub modulus: Poly,
    pub equation: Vec<Poly>,
}

/// Each row gives one equation in ascending powers of y. Return `None`
/// for an infinite projection, including the unconstrained plane.
pub fn project_y(input: &[Vec<Poly>], b: &mut Budget) -> Result<Option<FiberProjection>> {
    b.work(input.len() as u64)?;
    b.reserve(input.len().saturating_mul(size_of::<&[Poly]>()))?;
    let mut rows = Vec::with_capacity(input.len());
    for row in input {
        b.work(row.len() as u64)?;
        if let Some(i) = row.iter().rposition(|c| !c.is_zero()) {
            rows.push(&row[..=i]);
        }
    }
    let Some((index, f)) = rows.iter().enumerate().max_by_key(|(_, r)| r.len()) else {
        return Ok(None);
    };
    let d = f.len() - 1;
    if d == 0 {
        return scalar_rows(&rows, b).map(Some);
    }
    if rows.len() == 1 {
        return Ok(None);
    }
    rows.swap(0, index);
    let p = rows[1..]
        .iter()
        .map(|g| g.len() - 1)
        .max()
        .unwrap_or(1)
        .max(1);
    let matrix = shifted(&rows, d, p, b)?;
    project(&matrix, d + p - 1, b)
}

// Stop before the constant column. Let a be the leading minor of the
// chosen rows. All remaining constants are signed maximal minors that
// extend it. Every common zero annihilates each such minor, even at a=0.
fn project(matrix: &[Vec<Poly>], n: usize, b: &mut Budget) -> Result<Option<FiberProjection>> {
    storage(matrix.len(), n + 1, b)?;
    let r = super::reduction::forward(matrix.to_vec(), n, b)?;
    if r.pivots.len() != n {
        return Ok(None);
    }
    let mut locus = Poly::zero();
    b.work((r.rows.len() - n) as u64)?;
    for rest in &r.rows[n..] {
        let c = &rest[n];
        if !c.is_zero() {
            locus = if locus.is_zero() {
                c.clone()
            } else {
                locus.gcd(c, b)?
            };
        }
        if locus.is_constant() && !locus.is_zero() {
            break;
        }
    }
    if locus.is_zero() {
        return Ok(None);
    }
    let locus = locus.square_free(b)?;
    let singular = locus.gcd(&r.scale, b)?;
    let regular = locus.exact_div(&singular, b)?;
    let parts = polynomial_fibers(matrix, n + 1, &singular, b)?;
    let mut out = FiberProjection {
        eliminant: regular.clone(),
        fibers: Vec::new(),
    };
    b.reserve((1 + parts.len()).saturating_mul(size_of::<VerticalFiber>()))?;
    out.fibers.reserve_exact(1 + parts.len());
    if !regular.is_one() {
        // At nonzero a, exactly the first n columns are independent.
        // The last pivot row is a y + c, hence the gcd has degree one.
        let inverse = r.scale.inverse_mod(&regular, b)?;
        let c = r.rows[n - 1][n].mul(&inverse, b)?.div_rem(&regular, b)?.1;
        b.reserve(2 * size_of::<Poly>())?;
        out.fibers.push(VerticalFiber {
            modulus: regular,
            equation: vec![c, Poly::one()],
        });
    }
    for part in parts {
        let fiber = gcd(part, b)?;
        if fiber.equation.len() != 1 {
            out.eliminant = out.eliminant.mul(&fiber.modulus, b)?;
            out.fibers.push(fiber);
        }
    }
    Ok(Some(out))
}

fn scalar_rows(rows: &[&[Poly]], b: &mut Budget) -> Result<FiberProjection> {
    let mut g = rows[0][0].clone();
    for row in &rows[1..] {
        g = g.gcd(&row[0], b)?;
        if g.is_one() {
            break;
        }
    }
    let eliminant = g.square_free(b)?;
    let fibers = if eliminant.is_one() {
        vec![]
    } else {
        b.reserve(size_of::<VerticalFiber>())?;
        vec![VerticalFiber {
            modulus: eliminant.clone(),
            equation: vec![],
        }]
    };
    Ok(FiberProjection { eliminant, fibers })
}

// With descending powers the last pivot gives the monic polynomial
// of least degree in the row space. It may be 1 even at a rank drop.
fn gcd(mut part: PolynomialFiber, b: &mut Budget) -> Result<VerticalFiber> {
    let mut equation = Vec::new();
    if let Some(&j) = part.pivots.last() {
        equation = part.rows.swap_remove(part.pivots.len() - 1);
        b.work(equation.len() as u64)?;
        equation.reverse();
        equation.truncate(equation.len() - j);
    }
    Ok(VerticalFiber {
        modulus: part.modulus,
        equation,
    })
}

// For F of degree d and remaining rows of degree at most p, take p
// shifts of F and d of every other row. At any specialization with
// F nonzero, reduce the other Bezout multipliers modulo F. Their
// degrees are below deg(F), leaving a multiplier of degree < p for F.
// If F vanishes, use any surviving row instead. All remaining degrees
// are bounded by p <= d. Thus the gcd belongs to the row space even
// at a simultaneous leading coefficient drop.
pub(super) fn shifted(rows: &[&[Poly]], d: usize, p: usize, b: &mut Budget) -> Result<Matrix> {
    let n = (rows.len() - 1).saturating_mul(d).saturating_add(p);
    let width = d.saturating_add(p);
    storage(n, width, b)?;
    let mut out = Vec::with_capacity(n);
    for (i, f) in rows.iter().enumerate() {
        for shift in 0..if i == 0 { p } else { d } {
            let mut r = vec![Poly::zero(); width];
            let end = width - shift;
            for (dest, c) in r[..end].iter_mut().rev().zip(*f) {
                *dest = c.clone();
            }
            out.push(r);
        }
    }
    Ok(out)
}
