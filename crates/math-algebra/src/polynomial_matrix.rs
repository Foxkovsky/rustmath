//! Fraction-free left inversion of rectangular matrices over Q(t).
//! The returned identity supplies polynomial consequences of all rows.
//! Only the original matrix determines where a specialization is legal.
use crate::{Budget, Error, Fraction, Poly, Q, Result, rational::clear_denominators};

/// For the input A, rows * A = scale * I as a rational function identity.
/// The common scale is monic. Consult the input domain before using it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ScaledLeft {
    pub rows: Vec<Vec<Poly>>,
    pub scale: Poly,
}

type Matrix = Vec<Vec<Poly>>;
mod basis;
mod fibers;
pub use fibers::{PolynomialFiber, polynomial_fibers};
mod projection;
mod shape;
pub use projection::{FiberProjection, VerticalFiber, project_y};
pub use shape::{PlaneShape, separate_plane};
mod reduction;
pub use reduction::{PolynomialRank, PolynomialReduction, polynomial_rank, polynomial_reduce};

/// Construct a polynomial left multiplier, or return None for deficient
/// column rank over the rational function field. Individual real zeros
/// of the scale still require specialization of the original equations.
pub fn polynomial_left_inverse(a: &[Vec<Fraction>], b: &mut Budget) -> Result<Option<ScaledLeft>> {
    b.work(a.len() as u64)?;
    let m = a.len();
    let n = a.first().map_or(0, Vec::len);
    if n == 0 || a.iter().any(|r| r.len() != n) {
        return Err(Error::Unsupported("expected a nonempty rectangular matrix"));
    }
    if n > m {
        return Ok(None);
    }
    b.reserve(m.saturating_mul(size_of::<Vec<Poly>>() + size_of::<Poly>()))?;
    let mut p = Vec::with_capacity(m);
    let mut denominators = Vec::with_capacity(m);
    for row in a {
        let (values, d) = clear_denominators(row, b)?;
        p.push(values);
        denominators.push(d);
    }
    let Some((columns, multiple)) = primitive_columns(&mut p, n, b)? else {
        return Ok(None);
    };
    let (mut matrix, basis) = if m > n {
        let mut basis = basis::compress(p, n, true, b)?;
        if basis.rows.len() < n {
            return Ok(None);
        }
        (std::mem::take(&mut basis.rows), Some(basis))
    } else {
        (p, None)
    };
    b.reserve(n.saturating_mul(n).saturating_mul(2 * size_of::<Poly>()))?;
    for (i, row) in matrix.iter_mut().enumerate() {
        b.work(n as u64)?;
        row.resize(n.saturating_mul(2), Poly::zero());
        row[n + i] = Poly::one();
    }
    let PolynomialReduction {
        mut rows,
        scale,
        pivots,
        ..
    } = reduction::reduce(matrix, n, b)?;
    if pivots.len() < n {
        return Ok(None);
    }
    for row in &mut rows {
        row.drain(..n);
    }
    if let Some(basis) = basis {
        basis.lift(&mut rows, b)?;
    }
    restore(rows, scale, multiple, columns, denominators, b).map(Some)
}

fn restore(
    mut matrix: Matrix,
    scale: Poly,
    multiple: Poly,
    columns: Vec<Poly>,
    denominators: Vec<Poly>,
    b: &mut Budget,
) -> Result<ScaledLeft> {
    // P = R diag(columns). If U R = d I, then scaling row i
    // of U by multiple / columns[i] restores d * multiple * I.
    let scale = if multiple.is_one() {
        scale
    } else {
        scale.mul(&multiple, b)?
    };
    let mut common = scale.clone();
    for (row, column) in matrix.iter_mut().zip(&columns) {
        let factor = multiple.exact_div(column, b)?;
        for (x, d) in row.iter_mut().zip(&denominators) {
            if x.is_zero() {
                continue;
            }
            if !factor.is_one() {
                *x = x.mul(&factor, b)?;
            }
            if !d.is_one() {
                *x = x.mul(d, b)?;
            }
            if !common.is_constant() {
                common = common.gcd(x, b)?;
            }
        }
    }
    // Remove content of the whole multiplier, never just a coincidence
    // of zeros for one particular right-hand side.
    normalize(matrix, scale, &common, b)
}

// Removing the content before elimination keeps shared factors
// from recurring in every minor involving the column.
fn primitive_columns(
    p: &mut Matrix,
    n: usize,
    b: &mut Budget,
) -> Result<Option<(Vec<Poly>, Poly)>> {
    b.reserve(n.saturating_mul(size_of::<Poly>()))?;
    let mut columns = Vec::with_capacity(n);
    let mut multiple = Poly::one();
    for i in 0..n {
        b.work(p.len() as u64)?;
        // A unit anywhere in this column certifies primitive content.
        // Look for it before taking a gcd of two high-degree entries.
        let Some(shortest) = (0..p.len())
            .filter(|&j| !p[j][i].is_zero())
            .min_by_key(|&j| p[j][i].degree())
        else {
            return Ok(None);
        };
        if p[shortest][i].is_constant() {
            columns.push(Poly::one());
            continue;
        }
        let mut content = p[shortest][i].monic(b)?;
        b.work(p.len() as u64)?;
        for (j, row) in p.iter().enumerate() {
            if row[i].is_zero() || j == shortest {
                continue;
            }
            content = content.gcd(&row[i], b)?;
            if content.is_one() {
                break;
            }
        }
        if !content.is_one() {
            for row in p.iter_mut() {
                if !row[i].is_zero() {
                    row[i] = row[i].exact_div(&content, b)?;
                }
            }
            if multiple != content {
                let gcd = multiple.gcd(&content, b)?;
                multiple = multiple.mul(&content.exact_div(&gcd, b)?, b)?;
            }
        }
        columns.push(content);
    }
    Ok(Some((columns, multiple)))
}

fn normalize(mut rows: Matrix, scale: Poly, common: &Poly, b: &mut Budget) -> Result<ScaledLeft> {
    let divide = |p: &Poly, b: &mut Budget| {
        if common.is_constant() {
            Ok(p.clone())
        } else {
            p.exact_div(common, b)
        }
    };
    let d = divide(&scale, b)?;
    let k = Q::one().div(d.leading().ok_or(Error::Invariant("zero final pivot"))?, b)?;
    for x in rows.iter_mut().flatten() {
        b.work(1)?;
        if !x.is_zero() {
            *x = divide(x, b)?.scale(&k, b)?;
        }
    }
    Ok(ScaledLeft {
        rows,
        scale: d.scale(&k, b)?,
    })
}
