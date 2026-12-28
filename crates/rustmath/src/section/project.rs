//! Search on a projected graph and lift exact parameters to original points.

use crate::{
    Budget, CheckedSection, Error, ExactReal, Expr, Goal, Rational, Result, Session, State, Status,
    present::coefficient,
};
use math_algebra::{Binary, Fraction, Poly};
use math_cert::{
    linear::{Report, Request, Witness},
    real::{
        Decision, Location,
        section::{Coordinate, Outcome, Projection, Task},
    },
};
use math_kernel::{Builder, Id, op};
use std::collections::BTreeMap;
use std::sync::Arc;

fn axis(request: &Request, space: &Report, rank: &Witness) -> Result<usize> {
    match (space, rank) {
        (Report::Empty, Witness::Contradiction { .. }) => Ok(0),
        (Report::Affine { directions, .. }, Witness::PivotMinor { columns, .. }) => {
            match directions.len() {
                0 => Ok(0),
                1 => (0..request.variables.len())
                    .find(|i| columns.binary_search(i).is_err())
                    .ok_or(Error::Invariant("no free column for affine line")),
                _ => Err(Error::Unsupported(
                    "the affine space has more than one free coordinate",
                )),
            }
        }
        _ => Err(Error::Invariant("incorrect affine evidence")),
    }
}

fn coordinate(space: &Report, i: usize, b: &mut Budget) -> Result<Poly> {
    b.work(1)?;
    let Report::Affine { origin, directions } = space else {
        return Ok(Poly::zero());
    };
    let c = coefficient(&origin[i], b)?;
    let slope = match directions.first() {
        Some(dir) => coefficient(&dir[i], b)?,
        None => Rational::zero(),
    };
    Ok(Poly::from_coefficients(vec![c, slope]))
}

pub(super) fn substitute<'a>(
    s: &Session,
    request: &'a Request,
    equation: &'a Expr,
    projection: &Projection,
    inputs: &[Expr],
    b: &mut Budget,
) -> Result<(Session, Vec<Expr>)> {
    let j = match projection {
        Projection::Affine { space, rank } => axis(request, space, rank)?,
        Projection::Graph { coordinate, .. } => *coordinate,
    };
    let name = &request.variables[j];
    let mut arena = Builder::new()?;
    let t = arena.user(name, b)?;
    let mut symbols = BTreeMap::new();
    b.reserve(request.variables.len().saturating_mul(96))?;
    let restriction = match projection {
        Projection::Graph { bindings, .. } => {
            symbols.insert(name.as_str(), t);
            Some(super::graph::instantiate(
                equation,
                &request.variables,
                bindings,
                &mut arena,
                &mut symbols,
                b,
            )?)
        }
        Projection::Affine { space, .. } => {
            for (i, key) in request.variables.iter().enumerate() {
                let p = coordinate(space, i, b)?.to_expr(name, b)?;
                symbols.insert(key.as_str(), arena.import(&p, b)?);
            }
            // Never substitute into the equation selecting a singleton.
            match space {
                Report::Empty => Some(arena.call(op::NE, &[t, t], b)?),
                Report::Affine { directions, .. } if directions.is_empty() => {
                    Some(arena.call(op::EQ, &[t, symbols[name.as_str()]], b)?)
                }
                _ => None,
            }
        }
    };
    let mut projected = Session::new(s.context.mode(), s.context.profile());
    projected.variable = Some(Arc::from(name.as_str()));
    let premises = s.context.assumptions();
    b.reserve((inputs.len() + premises.len()).saturating_mul(size_of::<Id>() + size_of::<Expr>()))?;
    let roots = inputs
        .iter()
        .chain(premises)
        .map(|x| arena.import_with(x, &symbols, b))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let graph = arena.freeze(t)?;
    let (main, conditions) = roots.split_at(inputs.len());
    for id in conditions.iter().copied().chain(restriction) {
        projected = projected.assuming_expr(graph.at(id)?, b)?;
    }
    let expressions = main
        .iter()
        .map(|id| graph.at(*id))
        .collect::<std::result::Result<_, _>>()?;
    Ok((projected, expressions))
}

pub(super) fn graph_value(c: &Coordinate, b: &mut Budget) -> Result<Fraction> {
    fn poly(xs: &[String], b: &mut Budget) -> Result<Poly> {
        b.reserve(xs.len().saturating_mul(size_of::<Rational>()))?;
        Ok(Poly::from_coefficients(
            xs.iter()
                .map(|x| coefficient(x, b))
                .collect::<Result<_>>()?,
        ))
    }
    let p = Fraction::polynomial(poly(&c.numerator, b)?);
    let q = Fraction::polynomial(poly(&c.denominator, b)?);
    Ok(p.combine(Binary::Divide, &q, b)?)
}

impl CheckedSection {
    /// Recover a point of the original system, including all its equations
    /// and denominators, before the caller's extra premises or objective.
    pub fn lift(&self, t: &ExactReal, b: &mut Budget) -> Result<Option<Vec<ExactReal>>> {
        let c = self.certificate();
        let report = &self.conclusion().checked;
        let i = crate::values::cell_index(&c.witness.points, t, b)?;
        if !*report
            .domain
            .get(i)
            .ok_or(Error::Invariant("missing section cell"))?
        {
            return Ok(None);
        }
        let count = c.request.system.variables.len();
        b.reserve(count.saturating_mul(size_of::<ExactReal>()))?;
        let mut vector = Vec::with_capacity(count);
        for j in 0..count {
            let f = match (&c.projection, &report.graph) {
                (Projection::Affine { space, .. }, None) => {
                    Fraction::polynomial(coordinate(space, j, b)?)
                }
                (Projection::Graph { .. }, Some(values)) => graph_value(&values[j], b)?,
                _ => return Err(Error::Invariant("missing section coefficients")),
            };
            let y = f
                .value_at(&t.0, b)?
                .ok_or(Error::Invariant("undefined coordinate on checked locus"))?;
            vector.push(ExactReal(y));
        }
        Ok(Some(vector))
    }

    /// The original-coordinate counterexample, including irrational coordinates.
    pub fn counterexample_point(&self, b: &mut Budget) -> Result<Option<Vec<ExactReal>>> {
        b.check()?;
        let Outcome::Real(r) = &self.conclusion().checked.outcome else {
            return Ok(None);
        };
        let Decision::Counterexample { cell } = r.decision else {
            return Ok(None);
        };
        let t = match &r.cells[cell].location {
            Location::Interior { sample } => coefficient(sample, b)?.into(),
            Location::Boundary { index } => self.parameter(*index, b)?,
        };
        Ok(Some(self.vector(&t, b)?))
    }

    /// All original-coordinate solutions in increasing projected order.
    /// An interval of solutions returns `None`. An empty set returns `Some([])`.
    pub fn finite_solutions(&self, b: &mut Budget) -> Result<Option<Vec<Vec<ExactReal>>>> {
        let c = self.conclusion();
        if let (Task::Real { goal: Goal::Solve }, Outcome::Real(r), Status::Certified) =
            (self.statement().goal, &c.checked.outcome, c.status())
        {
            b.work(r.cells.len() as u64)?;
            let hits =
                r.cells.iter().enumerate().filter_map(|(i, cell)| {
                    (cell.admitted && cell.left == State::True).then_some(i)
                });
            return self.finite(hits, b);
        }
        Err(Error::Invalid("requires a certified solve result"))
    }

    pub fn finite_minimizers(&self, b: &mut Budget) -> Result<Option<Vec<Vec<ExactReal>>>> {
        self.winners(true, b)
    }
    pub fn finite_maximizers(&self, b: &mut Budget) -> Result<Option<Vec<Vec<ExactReal>>>> {
        self.winners(false, b)
    }

    fn winners(&self, minimum: bool, b: &mut Budget) -> Result<Option<Vec<Vec<ExactReal>>>> {
        let c = self.conclusion();
        if let (Outcome::Bounds(r), Status::Certified) = (&c.checked.outcome, c.status()) {
            let hits = if minimum { &r.minima } else { &r.maxima };
            return self.finite(hits.iter().copied(), b);
        }
        Err(Error::Invalid("requires certified bounds"))
    }

    fn parameter(&self, index: usize, b: &mut Budget) -> Result<ExactReal> {
        let point = self
            .certificate()
            .witness
            .points
            .get(index)
            .ok_or(Error::Invariant("missing coordinate witness"))?;
        ExactReal::from_point(point, b)
    }

    fn vector(&self, t: &ExactReal, b: &mut Budget) -> Result<Vec<ExactReal>> {
        self.lift(t, b)?
            .ok_or(Error::Invariant("no lift for a checked point"))
    }

    fn finite(
        &self,
        cells: impl Iterator<Item = usize> + Clone,
        b: &mut Budget,
    ) -> Result<Option<Vec<Vec<ExactReal>>>> {
        b.check()?;
        if cells.clone().any(|i| i % 2 == 0) {
            return Ok(None);
        }
        let mut result = Vec::new();
        for i in cells {
            b.reserve(size_of::<Vec<ExactReal>>())?;
            let t = self.parameter(i / 2, b)?;
            result.push(self.vector(&t, b)?);
        }
        Ok(Some(result))
    }
}
