//! Solve a final group of variables together over one rational parameter.
//! Search uses samples at zero and the coordinate unit vectors. Replay
//! reconstructs every coefficient independently from the original syntax.
use super::{
    build::{BuilderState, Trail},
    graph::{self, EQUALITIES},
    pivot,
};
use crate::{Budget, Rational, Result, bind::coefficients};
use math_algebra::{Binary, Fraction, Poly, ScaledLeft, polynomial_left_inverse, reduce, rref};
use math_cert::real::section::{Block, Side};
use math_kernel::{Id, op};

pub(super) struct Reduction {
    pub evidence: Block,
    pub binding: usize,
    columns: Vec<usize>,
    matrix: Vec<Vec<Fraction>>,
    rhs: Vec<Fraction>,
    scale: Poly,
}

impl Reduction {
    /// At a common zero of the scale and the transformed right sides,
    /// choose a coordinate whose removal leaves independent columns.
    /// The child must prove that choice and check all original rows.
    pub fn free(&self, q: &Rational, b: &mut Budget) -> Result<Option<usize>> {
        if !self.scale.eval(q, b)?.is_zero() {
            return Ok(None);
        }
        for value in &self.rhs {
            if !value.value(q, b)?.is_some_and(|v| v.is_zero()) {
                return Ok(None);
            }
        }
        let n = self.columns.len();
        b.reserve(
            self.matrix.len().saturating_mul(
                size_of::<Vec<Rational>>() + n.saturating_mul(size_of::<Rational>()),
            ),
        )?;
        let mut a = Vec::with_capacity(self.matrix.len());
        for row in &self.matrix {
            let mut r = Vec::with_capacity(n);
            for f in row {
                let Some(v) = f.value(q, b)? else {
                    return Ok(None);
                };
                r.push(v);
            }
            a.push(r);
        }
        let rank = rref(&a, b)?;
        if rank.pivots.len() + 1 < n {
            return Err(graph::NO_GRAPH);
        }
        let j = rank
            .pivots
            .iter()
            .enumerate()
            .find(|(k, v)| *k != **v)
            .map_or(rank.pivots.len().min(n - 1), |(k, _)| k);
        Ok(Some(self.columns[j]))
    }
}

fn transform(left: &ScaledLeft, rhs: &[Fraction], b: &mut Budget) -> Result<Vec<Fraction>> {
    b.reserve(left.rows.len().saturating_mul(size_of::<Fraction>()))?;
    left.rows
        .iter()
        .map(|row| {
            let mut v = Fraction::polynomial(Poly::zero());
            for (p, f) in row.iter().zip(rhs) {
                b.work(1)?;
                let w = Fraction::polynomial(p.clone());
                let term = w.combine(Binary::Multiply, f, b)?;
                v = v.combine(Binary::Add, &term, b)?;
            }
            Ok(v)
        })
        .collect()
}

fn encode(rows: Vec<usize>, left: &ScaledLeft, b: &mut Budget) -> Result<Block> {
    b.reserve(left.rows.len().saturating_mul(
        size_of::<Vec<Vec<String>>>() + rows.len().saturating_mul(size_of::<Vec<String>>()),
    ))?;
    let left = left
        .rows
        .iter()
        .map(|r| {
            r.iter()
                .map(|p| coefficients(p.coefficients(), b))
                .collect::<Result<_>>()
        })
        .collect::<Result<_>>()?;
    Ok(Block {
        rows,
        left,
        free: Vec::new(),
    })
}

struct Samples {
    matrix: Vec<Vec<Fraction>>,
    rhs: Vec<Fraction>,
}

impl BuilderState<'_, '_> {
    fn sample(&mut self, l: Id, r: Id, b: &mut Budget) -> Result<Id> {
        let x = self.arena.import_with(&self.expr.at(l)?, self.symbols, b)?;
        let y = self.arena.import_with(&self.expr.at(r)?, self.symbols, b)?;
        Ok(self.arena.call(op::SUB, &[x, y], b)?)
    }

    fn samples(&mut self, rows: &[usize], columns: &[usize], b: &mut Budget) -> Result<Samples> {
        let names = &self.request.variables;
        let zero = self.arena.number("0", b)?;
        let one = self.arena.number("1", b)?;
        let size = rows.len().saturating_mul(columns.len() + 1);
        b.reserve(
            rows.len()
                .saturating_mul(size_of::<Vec<Fraction>>())
                .saturating_add(size.saturating_mul(size_of::<Id>() + size_of::<Fraction>())),
        )?;
        let mut ids = Vec::with_capacity(size);
        for &j in columns {
            self.symbols.insert(&names[j], zero);
        }
        for &row in rows {
            let (l, r) = graph::equation(self.expr, row, Side::Left)?;
            ids.push(self.sample(l, r, b)?);
            for &j in columns {
                self.symbols.insert(&names[j], one);
                ids.push(self.sample(l, r, b)?);
                self.symbols.insert(&names[j], zero);
            }
        }
        // All ids are from one builder. One snapshot through the newest
        // sampled node includes every earlier sample and shared subtree.
        let graph = self
            .arena
            .snapshot(*ids.iter().max().ok_or(EQUALITIES)?, b)?;
        let mut matrix = Vec::with_capacity(rows.len());
        let mut rhs = Vec::with_capacity(rows.len());
        let parameter = &names[self.parameter];
        for row in ids.chunks_exact(columns.len() + 1) {
            let base = reduce(&graph.at(row[0])?, parameter, b)?;
            let mut coefficients = Vec::with_capacity(columns.len());
            for &id in &row[1..] {
                let f = reduce(&graph.at(id)?, parameter, b)?;
                coefficients.push(f.combine(Binary::Subtract, &base, b)?);
            }
            rhs.push(base.neg(b)?);
            matrix.push(coefficients);
        }
        Ok(Samples { matrix, rhs })
    }

    pub(super) fn block(
        &mut self,
        binding: usize,
        trail: &mut Trail,
        b: &mut Budget,
    ) -> Result<()> {
        let names = &self.request.variables;
        let known = |s: &str| self.symbols.contains_key(s);
        let rows = pivot::affine_rows(self.request, known, b)?;
        b.reserve(names.len().saturating_mul(size_of::<usize>()))?;
        let columns = names
            .iter()
            .enumerate()
            .filter_map(|(j, x)| (!known(x)).then_some(j))
            .collect::<Vec<_>>();
        let data = self.samples(&rows, &columns, b)?;
        let inverse = polynomial_left_inverse(&data.matrix, b)?.ok_or(graph::NO_GRAPH)?;
        let evidence = encode(rows, &inverse, b)?;
        let rhs = transform(&inverse, &data.rhs, b)?;
        let parameter = &names[self.parameter];
        let scale = self
            .arena
            .import(&inverse.scale.to_expr(parameter, b)?, b)?;
        self.guard(&[scale], trail, b)?;
        for (&j, v) in columns.iter().zip(&rhs) {
            let value = self.arena.import(&v.value_expr(parameter, b)?, b)?;
            let id = self.arena.call(op::DIV, &[value, scale], b)?;
            self.symbols.insert(&names[j], id);
            trail.columns.push((j, id));
        }
        trail.block = Some(Reduction {
            columns,
            binding,
            evidence,
            matrix: data.matrix,
            scale: inverse.scale,
            rhs,
        });
        Ok(())
    }
}
