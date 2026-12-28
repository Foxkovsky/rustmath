//! Dynamic evaluation of linear systems on finite algebraic loci.
//! A square-free polynomial can be reducible. Split components only
//! when a rank or consistency decision needs a zero-divisor test.
use super::{
    Budget, Error, Matrix, Poly, Result,
    reduction::{shape, storage},
};

/// On every root of `modulus` the indicated pivots and consistency
/// flags are valid. The rows contain the coefficient RREF and matching
/// transformed right-hand sides, all reduced modulo `modulus`. Read
/// a solution column only when its corresponding flag is true.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PolynomialFiber {
    pub modulus: Poly,
    pub rows: Vec<Vec<Poly>>,
    pub pivots: Vec<usize>,
    pub consistent: Vec<bool>,
}

struct Work {
    modulus: Poly,
    rows: Matrix,
    pivots: Vec<usize>,
    column: usize,
}

enum Pivot {
    Empty,
    Unit(usize),
    Split(Poly),
}

/// Partition the distinct roots of a nonzero polynomial into disjoint
/// components with constant pivot positions and right-hand-side
/// consistency. The polynomial need not be irreducible or square-free.
/// This also covers nonreal roots. Consumers choose the ambient field.
pub fn polynomial_fibers(
    a: &[Vec<Poly>],
    coefficients: usize,
    modulus: &Poly,
    b: &mut Budget,
) -> Result<Vec<PolynomialFiber>> {
    let width = shape(a, b)?;
    if coefficients > width || modulus.is_zero() {
        return Err(Error::Unsupported(
            "expected a finite polynomial locus and valid coefficient width",
        ));
    }
    if modulus.is_constant() {
        return Ok(vec![]);
    }
    let mut pending = Vec::new();
    let mut out = Vec::new();
    let initial = Work::on(modulus.square_free(b)?, a, &[], 0, b)?;
    pending.push(initial);
    while let Some(mut item) = pending.pop() {
        b.work(1)?;
        if let Some(g) = item.advance(coefficients, b)? {
            let h = item.modulus.exact_div(&g, b)?;
            for p in [g, h] {
                pending.push(Work::on(p, &item.rows, &item.pivots, item.column, b)?);
            }
            continue;
        }
        let rest = &item.rows[item.pivots.len()..];
        b.reserve(width - coefficients)?;
        b.work((width - coefficients).saturating_mul(1 + rest.len()) as u64)?;
        let consistent = (coefficients..width)
            .map(|j| rest.iter().all(|r| r[j].is_zero()))
            .collect();
        b.reserve(2 * size_of::<PolynomialFiber>())?;
        out.push(PolynomialFiber {
            modulus: item.modulus,
            rows: item.rows,
            pivots: item.pivots,
            consistent,
        });
    }
    Ok(out)
}

impl Work {
    fn on(
        modulus: Poly,
        a: &[Vec<Poly>],
        chosen: &[usize],
        column: usize,
        b: &mut Budget,
    ) -> Result<Self> {
        let width = a.first().map_or(0, Vec::len);
        storage(a.len(), width, b)?;
        b.reserve(2 * size_of::<Self>() + a.len().min(width) * size_of::<usize>())?;
        let rows = a
            .iter()
            .map(|r| {
                r.iter()
                    .map(|p| Ok(p.div_rem(&modulus, b)?.1))
                    .collect::<Result<_>>()
            })
            .collect::<Result<_>>()?;
        let mut pivots = Vec::with_capacity(a.len().min(width));
        pivots.extend_from_slice(chosen);
        Ok(Self {
            modulus,
            rows,
            pivots,
            column,
        })
    }

    fn pivot(&self, b: &mut Budget) -> Result<Pivot> {
        let mut choice = Pivot::Empty;
        for i in self.pivots.len()..self.rows.len() {
            b.work(1)?;
            let p = &self.rows[i][self.column];
            if p.is_zero() {
                continue;
            }
            if p.is_constant() {
                return Ok(Pivot::Unit(i));
            }
            let gcd = self.modulus.gcd(p, b)?;
            if gcd.is_one() {
                return Ok(Pivot::Unit(i));
            }
            // A nonzero reduced entry has degree below that of the
            // modulus, so this split is always proper.
            choice = Pivot::Split(gcd);
        }
        Ok(choice)
    }

    fn advance(&mut self, n: usize, b: &mut Budget) -> Result<Option<Poly>> {
        while self.column < n && self.pivots.len() < self.rows.len() {
            match self.pivot(b)? {
                Pivot::Empty => {}
                Pivot::Unit(i) => self.use_row(i, b)?,
                Pivot::Split(g) => return Ok(Some(g)),
            }
            self.column += 1;
        }
        // Each extra column is consistent exactly where all its
        // residuals vanish together. Do not split on one residual alone.
        let width = self.rows.first().map_or(0, Vec::len);
        self.column = self.column.max(n);
        while self.column < width {
            b.work(1)?;
            let mut g = self.modulus.clone();
            for row in &self.rows[self.pivots.len()..] {
                b.work(1)?;
                let v = &row[self.column];
                if !v.is_zero() {
                    g = g.gcd(v, b)?;
                }
                if g.is_one() {
                    break;
                }
            }
            if !g.is_one() && g.degree() != self.modulus.degree() {
                return Ok(Some(g));
            }
            self.column += 1;
        }
        Ok(None)
    }

    fn use_row(&mut self, i: usize, b: &mut Budget) -> Result<()> {
        let col = self.column;
        let rank = self.pivots.len();
        self.rows.swap(i, rank);
        let (before, tail) = self.rows.split_at_mut(rank);
        let (pivot, after) = tail
            .split_first_mut()
            .ok_or(Error::Invariant("missing polynomial pivot"))?;
        let inverse = pivot[col].inverse_mod(&self.modulus, b)?;
        b.work((pivot.len() - col) as u64)?;
        for p in &mut pivot[col + 1..] {
            if !p.is_zero() {
                *p = p.mul(&inverse, b)?.div_rem(&self.modulus, b)?.1;
            }
        }
        pivot[col] = Poly::one();
        for row in before.iter_mut().chain(after) {
            b.work(1)?;
            if row[col].is_zero() {
                continue;
            }
            let c = std::mem::replace(&mut row[col], Poly::zero());
            b.work((row.len() - col) as u64)?;
            for (p, s) in row[col + 1..].iter_mut().zip(&pivot[col + 1..]) {
                if !s.is_zero() {
                    *p = p.sub(&s.mul(&c, b)?, b)?.div_rem(&self.modulus, b)?.1;
                }
            }
        }
        self.pivots.push(col);
        Ok(())
    }
}
