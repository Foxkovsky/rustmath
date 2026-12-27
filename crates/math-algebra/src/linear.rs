//! Exact affine solution spaces over Q. The same data describe real
//! solutions when the free coordinates range over the reals.

use crate::{Budget, ColumnBasis, Error, Q, Reduction, Result, SpanTest, columns::charge};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Minor {
    pub rows: Vec<usize>,
    pub columns: Vec<usize>,
    /// Unit-lower L below the diagonal, upper U elsewhere. The selected
    /// square submatrix in the stated row and column order equals L U.
    pub lu: Vec<Vec<Q>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LinearSolution {
    /// Every point is origin plus a linear combination of the directions.
    /// On the nonpivot coordinates the origin vanishes and the directions
    /// form the identity, with one column per free variable in input order.
    Affine {
        origin: Vec<Q>,
        directions: Vec<Vec<Q>>,
        minor: Minor,
    },
    /// The row functional y satisfies y A = 0 and y b = 1.
    Empty { contradiction: Vec<Q> },
}

/// Solve any nonempty rectangular system A x = b with rational entries.
/// Dimensions are subject to caller resources. Evidence needs separate
/// replay before being trusted.
pub fn solve_linear(matrix: &[Vec<Q>], rhs: &[Q], b: &mut Budget) -> Result<LinearSolution> {
    b.work(matrix.len() as u64)?;
    let n = matrix.first().map_or(0, Vec::len);
    if n == 0 || rhs.len() != matrix.len() || matrix.iter().any(|r| r.len() != n) {
        return Err(Error::Unsupported(
            "expected a nonempty rectangular system and matching right-hand side",
        ));
    }
    let mut basis = ColumnBasis::new(matrix.len(), b)?;
    charge(n, b)?;
    let mut pivots = Vec::new();
    let mut free = Vec::new();
    for j in 0..n {
        charge(matrix.len(), b)?;
        let col = matrix.iter().map(|row| row[j].clone()).collect::<Vec<_>>();
        match basis.push(&col, b)? {
            Reduction::Independent { .. } => pivots.push(j),
            Reduction::Dependent { coefficients } => free.push((j, coefficients)),
        }
    }
    let coefficients = match basis.express(rhs, b)? {
        SpanTest::Separated { witness } => {
            return Ok(LinearSolution::Empty {
                contradiction: witness,
            });
        }
        SpanTest::InSpan { coefficients } => coefficients,
    };
    charge(n, b)?;
    let mut origin = vec![Q::zero(); n];
    for (&i, x) in pivots.iter().zip(coefficients) {
        origin[i] = x;
    }
    charge(n.saturating_mul(free.len()), b)?;
    let mut directions = Vec::with_capacity(free.len());
    for (j, relation) in free {
        b.check()?;
        let mut vector = vec![Q::zero(); n];
        vector[j] = Q::one();
        for (&i, x) in pivots.iter().zip(relation) {
            vector[i] = x.neg();
        }
        directions.push(vector);
    }
    let minor = Minor {
        rows: basis.pivot_rows().collect(),
        columns: pivots,
        lu: basis.minor_lu(b)?,
    };
    Ok(LinearSolution::Affine {
        origin,
        directions,
        minor,
    })
}
