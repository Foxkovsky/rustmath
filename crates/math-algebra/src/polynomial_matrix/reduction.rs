//! Fraction-free reduction over Q[t]. Pivots may skip columns, and
//! right-hand sides never participate in the choice of a pivot.
use super::{Budget, Error, Matrix, Poly, Result, basis};

/// The first r rows are RREF over Q(t) times `scale`. Rows below
/// them contain the residuals of the remaining original equations.
/// `order` names the original rows in elimination order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PolynomialReduction {
    pub rows: Vec<Vec<Poly>>,
    pub order: Vec<usize>,
    pub pivots: Vec<usize>,
    /// Determinant of the selected original rows and pivot columns
    /// in pivot order, including the empty determinant 1.
    pub scale: Poly,
}

/// Information about all maximal minors, with no row or column chosen.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PolynomialRank {
    pub generic: usize,
    /// Monic gcd of the minors of generic size. Its zeros are exactly
    /// the specializations where rank decreases.
    pub divisor: Poly,
}

pub(super) fn shape(a: &[Vec<Poly>], b: &mut Budget) -> Result<usize> {
    b.work(a.len() as u64)?;
    let width = a.first().map_or(0, Vec::len);
    if a.iter().any(|r| r.len() != width) {
        return Err(Error::Unsupported("expected rectangular polynomial rows"));
    }
    Ok(width)
}

pub(super) fn storage(rows: usize, width: usize, b: &mut Budget) -> Result<()> {
    b.work(rows.saturating_mul(width) as u64)?;
    b.reserve(rows.saturating_mul(
        size_of::<Vec<Poly>>().saturating_add(width.saturating_mul(size_of::<Poly>())),
    ))?;
    Ok(())
}

/// Combine arbitrary polynomial equations with any number of extra
/// columns. Specialize the original system separately at zeros of the
/// final pivot. Intermediate pivot zeros require no extra cases.
pub fn polynomial_reduce(
    a: &[Vec<Poly>],
    coefficients: usize,
    b: &mut Budget,
) -> Result<PolynomialReduction> {
    let width = shape(a, b)?;
    if coefficients > width {
        return Err(Error::Unsupported("too many coefficient columns"));
    }
    storage(a.len(), width, b)?;
    reduce(a.to_vec(), coefficients, b)
}

pub(super) fn reduce(a: Matrix, n: usize, b: &mut Budget) -> Result<PolynomialReduction> {
    let mut result = forward(a, n, b)?;
    back_substitute(&mut result, b)?;
    Ok(result)
}

// Fraction-free Bareiss elimination, including every extra column.
// The pivot and divisor are successive signed minors. Row exchanges move
// the whole augmented row. Every division must be exact over Q[t].
pub(super) fn forward(mut rows: Matrix, n: usize, b: &mut Budget) -> Result<PolynomialReduction> {
    let height = rows.len();
    b.reserve(
        height
            .saturating_add(n.min(height))
            .saturating_mul(size_of::<usize>()),
    )?;
    let mut order: Vec<usize> = (0..height).collect();
    let mut pivots = Vec::with_capacity(n.min(height));
    let mut scale = Poly::one();
    for col in 0..n {
        let r = pivots.len();
        if r == height {
            break;
        }
        b.work((height - r) as u64)?;
        let Some(i) = (r..height)
            .filter(|&i| !rows[i][col].is_zero())
            .min_by_key(|&i| rows[i][col].degree())
        else {
            continue;
        };
        rows.swap(r, i);
        order.swap(r, i);
        let (top, tail) = rows.split_at_mut(r + 1);
        let pivot = &top[r];
        for row in tail {
            eliminate(row, pivot, col, &scale, b)?;
        }
        pivots.push(col);
        scale = pivot[col].clone();
    }
    Ok(PolynomialReduction {
        rows,
        order,
        pivots,
        scale,
    })
}

fn eliminate(
    row: &mut [Poly],
    pivot: &[Poly],
    k: usize,
    prev: &Poly,
    b: &mut Budget,
) -> Result<()> {
    b.work(row.len() as u64)?;
    let factor = std::mem::replace(&mut row[k], Poly::zero());
    for (j, x) in row.iter_mut().enumerate().skip(k + 1) {
        if x.is_zero() && (factor.is_zero() || pivot[j].is_zero()) {
            continue;
        }
        let mut v = pivot[k].mul(x, b)?;
        if !factor.is_zero() && !pivot[j].is_zero() {
            v = v.sub(&factor.mul(&pivot[j], b)?, b)?;
        }
        *x = v.exact_div(prev, b)?;
    }
    Ok(())
}

// The adjugate identity makes D times the solution polynomial for each
// nonpivot column, including free variables to the left of later pivots.
fn back_substitute(r: &mut PolynomialReduction, b: &mut Budget) -> Result<()> {
    let n = r.pivots.len();
    if n < 2 {
        return Ok(());
    }
    let width = r.rows[0].len();
    b.reserve(width)?;
    let mut pivot = vec![false; width];
    for &j in &r.pivots {
        pivot[j] = true;
    }
    for i in (0..n - 1).rev() {
        let (upper, solved) = r.rows[..n].split_at_mut(i + 1);
        let row = &mut upper[i];
        let k = r.pivots[i];
        b.work(width as u64)?;
        for j in k + 1..width {
            if pivot[j] {
                continue;
            }
            let mut v = r.scale.mul(&row[j], b)?;
            b.work(solved.len() as u64)?;
            for (&p, s) in r.pivots[i + 1..].iter().zip(solved.iter()) {
                if !row[p].is_zero() && !s[j].is_zero() {
                    v = v.sub(&row[p].mul(&s[j], b)?, b)?;
                }
            }
            row[j] = v.exact_div(&row[k], b)?;
        }
        row[k] = r.scale.clone();
        for &p in &r.pivots[i + 1..] {
            row[p] = Poly::zero();
        }
    }
    Ok(())
}

/// Unimodular row and column reduction preserves the ideal generated
/// by the maximal minors. Removing zero rows or columns then reduces the
/// computation to a single determinant of a generically regular matrix.
pub fn polynomial_rank(a: &[Vec<Poly>], b: &mut Budget) -> Result<PolynomialRank> {
    let width = shape(a, b)?;
    storage(a.len(), width, b)?;
    let mut rows = basis::compress(a.to_vec(), width, false, b)?.rows;
    let generic = rows.len();
    if width > generic && generic > 0 {
        storage(width, generic, b)?;
        let columns = (0..width)
            .map(|i| rows.iter().map(|r| r[i].clone()).collect())
            .collect();
        rows = basis::compress(columns, generic, false, b)?.rows;
    }
    let reduced = forward(rows, generic, b)?;
    if reduced.pivots.len() != generic {
        return Err(Error::Invariant("dependent polynomial basis"));
    }
    Ok(PolynomialRank {
        generic,
        divisor: reduced.scale.monic(b)?,
    })
}
