//! Streaming, fraction-free elimination over Q. Column order is retained
//! so the first linear relation in a sequence can be recovered immediately.
//! The transformed columns also contain the factors of a full-rank minor.

use crate::{Budget, Error, Q, Result};

#[derive(Debug)]
pub struct ColumnBasis {
    // At step k only rows with owner > k are still active.
    owner: Vec<usize>,
    pivots: Vec<Pivot>,
}

#[derive(Debug)]
struct Column {
    values: Vec<Q>,
    scale: Q,
}

#[derive(Debug)]
struct Pivot {
    row: usize,
    column: Column,
}

impl Pivot {
    fn diagonal(&self) -> &Q {
        &self.column.values[self.row]
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Reduction {
    Independent {
        row: usize,
    },
    /// The new column is this combination of the accepted columns.
    Dependent {
        coefficients: Vec<Q>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SpanTest {
    InSpan {
        coefficients: Vec<Q>,
    },
    /// A row functional annihilating the basis with value one on the input.
    Separated {
        witness: Vec<Q>,
    },
}

pub(super) fn charge(n: usize, b: &mut Budget) -> Result<()> {
    b.work(n as u64)?;
    b.reserve(n.saturating_mul(size_of::<Q>()))?;
    Ok(())
}

fn exact(x: Q, d: &Q, b: &mut Budget) -> Result<Q> {
    let y = if d.is_one() { x } else { x.div(d, b)? };
    if !y.is_integer() {
        return Err(Error::Invariant("nonintegral fraction-free quotient"));
    }
    Ok(y)
}

impl ColumnBasis {
    pub fn new(height: usize, b: &mut Budget) -> Result<Self> {
        if height == 0 {
            return Err(Error::Unsupported("columns need at least one entry"));
        }
        let memory = Error::Resource(math_kernel::Resource::Memory);
        let layout = std::alloc::Layout::array::<usize>(height).map_err(|_| memory.clone())?;
        b.work(height as u64)?;
        b.reserve(layout.size())?;
        let mut owner = Vec::new();
        owner.try_reserve_exact(height).map_err(|_| memory)?;
        owner.resize(height, usize::MAX);
        Ok(Self {
            owner,
            pivots: Vec::new(),
        })
    }

    pub fn rank(&self) -> usize {
        self.pivots.len()
    }

    pub fn pivot_rows(&self) -> impl Iterator<Item = usize> + '_ {
        self.pivots.iter().map(|p| p.row)
    }

    /// A failure or a dependent column leaves the basis unchanged.
    pub fn push(&mut self, values: &[Q], b: &mut Budget) -> Result<Reduction> {
        let column = self.reduce(values, b)?;
        if let Some(row) = self.select(&column, b)? {
            b.reserve(size_of::<Pivot>())?;
            self.owner[row] = self.rank();
            self.pivots.push(Pivot { row, column });
            Ok(Reduction::Independent { row })
        } else {
            Ok(Reduction::Dependent {
                coefficients: self.back_substitute(&column, b)?,
            })
        }
    }

    pub fn express(&self, values: &[Q], b: &mut Budget) -> Result<SpanTest> {
        let column = self.reduce(values, b)?;
        if let Some(row) = self.select(&column, b)? {
            Ok(SpanTest::Separated {
                witness: self.separate(row, &column, b)?,
            })
        } else {
            Ok(SpanTest::InSpan {
                coefficients: self.back_substitute(&column, b)?,
            })
        }
    }

    fn select(&self, column: &Column, b: &mut Budget) -> Result<Option<usize>> {
        b.work(self.owner.len() as u64)?;
        Ok(column
            .values
            .iter()
            .enumerate()
            .filter(|(row, x)| self.owner[*row] == usize::MAX && !x.is_zero())
            .min_by_key(|(_, x)| x.bits())
            .map(|(row, _)| row))
    }

    fn reduce(&self, values: &[Q], b: &mut Budget) -> Result<Column> {
        if values.len() != self.owner.len() {
            return Err(Error::Unsupported("inconsistent column height"));
        }
        charge(values.len(), b)?;
        let scale = Q::common_denominator(values, b)?;
        let mut v = values
            .iter()
            .map(|x| x.mul(&scale, b))
            .collect::<Result<Vec<_>>>()?;
        let one = Q::one();
        let mut previous = &one;
        for (k, pivot) in self.pivots.iter().enumerate() {
            let d = pivot.diagonal();
            let top = v[pivot.row].clone();
            b.work(self.owner.len() as u64)?;
            for (j, a) in v.iter_mut().enumerate() {
                if self.owner[j] <= k {
                    continue;
                }
                let l = &pivot.column.values[j];
                if (top.is_zero() || l.is_zero()) && (a.is_zero() || d == previous) {
                    continue;
                }
                // Even when top is zero the remaining component must
                // still be scaled by the ratio of successive minors.
                let next = d.mul(a, b)?.sub(&l.mul(&top, b)?, b)?;
                *a = exact(next, previous, b)?;
            }
            previous = d;
        }
        Ok(Column { values: v, scale })
    }

    fn back_substitute(&self, v: &Column, b: &mut Budget) -> Result<Vec<Q>> {
        charge(self.rank(), b)?;
        let mut result = vec![Q::zero(); self.rank()];
        for (i, pivot) in self.pivots.iter().enumerate().rev() {
            let mut r = v.values[pivot.row].clone();
            b.work((self.rank() - i) as u64)?;
            for (x, p) in result.iter().zip(&self.pivots).skip(i + 1) {
                if !x.is_zero() {
                    r = r.sub(&p.column.values[pivot.row].mul(x, b)?, b)?;
                }
            }
            result[i] = r.div(pivot.diagonal(), b)?;
        }
        // The triangular solve used independently cleared columns.
        for (x, p) in result.iter_mut().zip(&self.pivots) {
            *x = x.mul(&p.column.scale, b)?.div(&v.scale, b)?;
        }
        Ok(result)
    }

    /// Undo elimination on just one nonzero residual row. For the last
    /// pivot d, compute d times the coefficients of that row in the
    /// original pivot rows. The products are integral minors.
    fn separate(&self, u: usize, rhs: &Column, b: &mut Budget) -> Result<Vec<Q>> {
        charge(self.owner.len(), b)?;
        let mut y = vec![Q::zero(); self.owner.len()];
        let one = Q::one();
        let d = self.pivots.last().map_or(&one, Pivot::diagonal);
        y[u] = d.clone();
        for (i, pivot) in self.pivots.iter().enumerate().rev() {
            let l = &pivot.column.values;
            let mut z = d.mul(&l[u], b)?;
            for p in &self.pivots[i + 1..] {
                z = z.add(&l[p.row].mul(&y[p.row], b)?, b)?;
            }
            y[pivot.row] = exact(z, pivot.diagonal(), b)?.neg();
        }
        let norm = rhs.scale.div(&rhs.values[u], b)?;
        for v in &mut y {
            *v = v.mul(&norm, b)?
        }
        Ok(y)
    }

    /// Packed unit-lower and upper factors of the original pivot minor,
    /// in acceptance order. Entries on the diagonal belong to the upper
    /// factor. The unit diagonal of the lower factor is implicit.
    pub fn minor_lu(&self, b: &mut Budget) -> Result<Vec<Vec<Q>>> {
        let r = self.rank();
        charge(r.saturating_mul(r), b)?;
        let mut result = Vec::with_capacity(r);
        let one = Q::one();
        let mut previous = &one;
        for (i, row) in self.pivot_rows().enumerate() {
            let mut out = Vec::with_capacity(r);
            for (j, p) in self.pivots.iter().enumerate() {
                let v = &p.column.values[row];
                out.push(if j < i {
                    v.div(p.diagonal(), b)?
                } else {
                    v.div(&previous.mul(&p.column.scale, b)?, b)?
                });
            }
            result.push(out);
            previous = self.pivots[i].diagonal();
        }
        Ok(result)
    }

    /// The last fraction-free pivot is the determinant in pivot row order
    /// after clearing each column's denominators. Each cycle of length k
    /// contributes k - 1 transpositions to the row permutation.
    pub(super) fn square_determinant(&self, b: &mut Budget) -> Result<Q> {
        b.work(self.owner.len() as u64)?;
        if self.rank() != self.owner.len() {
            return Ok(Q::zero());
        }
        let Some(last) = self.pivots.last() else {
            return Ok(Q::one());
        };
        b.reserve(self.rank())?;
        let mut visited = vec![false; self.rank()];
        let mut odd = false;
        for i in 0..self.rank() {
            if visited[i] {
                continue;
            }
            visited[i] = true;
            let mut j = self.owner[i];
            while !visited[j] {
                visited[j] = true;
                odd = !odd;
                j = self.owner[j];
            }
        }
        let mut det = if odd {
            last.diagonal().neg()
        } else {
            last.diagonal().clone()
        };
        for p in &self.pivots {
            if !p.column.scale.is_one() {
                det = det.div(&p.column.scale, b)?;
            }
        }
        Ok(det)
    }
}
