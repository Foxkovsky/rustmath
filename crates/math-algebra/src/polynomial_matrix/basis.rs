//! Unimodular row compression over Q[t] by weak Popov reduction.
//! Distinct rightmost leading positions certify independence. Every
//! shear is invertible at every specialization, including at zero.
use super::{Budget, Error, Matrix, Poly, Q, Result};

struct Shear {
    dest: usize,
    src: usize,
    k: usize,
    c: Q,
}

pub(super) struct Basis {
    pub rows: Matrix,
    origins: Vec<usize>,
    size: usize,
    operations: Vec<Shear>,
}

fn position(row: &[Poly], b: &mut Budget) -> Result<Option<(usize, usize)>> {
    b.work(row.len() as u64)?;
    Ok(row
        .iter()
        .enumerate()
        .filter_map(|(i, v)| Some((v.degree()?, i)))
        .max())
}

fn shear(
    a: &mut Matrix,
    dest: usize,
    src: usize,
    col: usize,
    k: usize,
    b: &mut Budget,
) -> Result<Shear> {
    let get = |i: usize| {
        a[i][col]
            .leading()
            .ok_or(Error::Invariant("zero leading term"))
    };
    let c = get(dest)?.div(get(src)?, b)?;
    for j in 0..a[dest].len() {
        a[dest][j] = a[dest][j].sub_multiple(&a[src][j], &c, k, b)?;
    }
    Ok(Shear { dest, src, k, c })
}

// Starting with short rows keeps large redundant multiples out of the
// basis. Distinct leaders of degree zero give an invertible constant
// basis, so that every remaining polynomial row is already in its span.
fn shortest_first(a: &Matrix, b: &mut Budget) -> Result<Vec<(usize, usize)>> {
    b.reserve(a.len().saturating_mul(size_of::<(usize, usize)>()))?;
    let mut order = Vec::with_capacity(a.len());
    for (i, row) in a.iter().enumerate() {
        if let Some((degree, _)) = position(row, b)? {
            order.push((degree, i));
        }
    }
    b.work(
        order
            .len()
            .saturating_mul(order.len().max(1).ilog2() as usize + 1) as u64,
    )?;
    order.sort_unstable();
    Ok(order)
}

pub(super) fn compress(mut a: Matrix, width: usize, record: bool, b: &mut Budget) -> Result<Basis> {
    let size = a.len();
    let mut operations = Vec::new();
    b.reserve(width.saturating_mul(
        size_of::<Option<(usize, usize)>>() + size_of::<usize>() + size_of::<Vec<Poly>>(),
    ))?;
    let mut leaders = vec![None; width];
    let mut constants = 0;
    for (_, mut i) in shortest_first(&a, b)? {
        while let Some((degree, j)) = position(&a[i], b)? {
            let Some((r, d)) = leaders[j] else {
                leaders[j] = Some((i, degree));
                constants += usize::from(degree == 0);
                break;
            };
            // Reduce the longer row. Its (degree, position) strictly decreases.
            if record {
                b.reserve(2 * size_of::<Shear>())?;
            }
            let step = if degree < d {
                leaders[j] = Some((i, degree));
                constants += usize::from(degree == 0);
                let step = shear(&mut a, r, i, j, d - degree, b)?;
                i = r;
                step
            } else {
                shear(&mut a, i, r, j, degree - d, b)?
            };
            if record {
                operations.push(step);
            }
        }
        if constants == width {
            break;
        }
    }
    let mut rows = Vec::with_capacity(width);
    let mut origins = Vec::with_capacity(width);
    for (i, _) in leaders.into_iter().flatten() {
        rows.push(std::mem::take(&mut a[i]));
        origins.push(i);
    }
    Ok(Basis {
        rows,
        origins,
        size,
        operations,
    })
}

impl Basis {
    // If B = S A and U B = d I, we need U S. Apply the row operations
    // backwards as column operations, avoiding a dense size × size matrix.
    pub fn lift(self, multiplier: &mut Matrix, b: &mut Budget) -> Result<()> {
        for row in multiplier {
            b.reserve(self.size.saturating_mul(size_of::<Poly>()))?;
            b.work(self.size as u64)?;
            let mut original = vec![Poly::zero(); self.size];
            for (p, &i) in row.drain(..).zip(&self.origins) {
                original[i] = p;
            }
            b.work(self.operations.len() as u64)?;
            for op in self.operations.iter().rev() {
                original[op.src] =
                    original[op.src].sub_multiple(&original[op.dest], &op.c, op.k, b)?;
            }
            *row = original;
        }
        Ok(())
    }
}
