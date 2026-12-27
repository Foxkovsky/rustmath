//! Search on a projected graph and lift exact parameters to original points.

use crate::{
    Budget, CheckedSection, Error, ExactReal, Expr, Goal, Rational, Result, Session, State, Status,
    present::coefficient,
};
use math_algebra::{Fraction, Poly};
use math_cert::{
    linear::{Report, Request, Witness},
    real::{
        Decision, Location,
        section::{Outcome, Task},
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

pub(super) fn substitute(
    s: &Session,
    request: &Request,
    space: &Report,
    rank: &Witness,
    inputs: &[Expr],
    b: &mut Budget,
) -> Result<(Session, Vec<Expr>)> {
    let j = axis(request, space, rank)?;
    let name = &request.variables[j];
    let mut arena = Builder::new()?;
    let t = arena.user(name, b)?;
    let mut symbols = BTreeMap::new();
    b.reserve(request.variables.len().saturating_mul(96))?;
    for (i, key) in request.variables.iter().enumerate() {
        let p = coordinate(space, i, b)?.to_expr(name, b)?;
        symbols.insert(key.as_str(), arena.import(&p, b)?);
    }
    let mut projected = Session::new(s.context.mode(), s.context.profile());
    projected.variable = Some(Arc::from(name.as_str()));
    let premises = s.context.assumptions();
    b.reserve((inputs.len() + premises.len()).saturating_mul(size_of::<Id>() + size_of::<Expr>()))?;
    let roots = inputs
        .iter()
        .chain(premises)
        .map(|x| arena.import_with(x, &symbols, b))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    // The projected coordinate is a fresh occurrence. Never substitute
    // into the equation selecting the sole point of a rank-full space.
    let restriction = match space {
        Report::Empty => Some(arena.call(op::NE, &[t, t], b)?),
        Report::Affine { directions, .. } if directions.is_empty() => {
            let c = symbols[name.as_str()];
            Some(arena.call(op::EQ, &[t, c], b)?)
        }
        _ => None,
    };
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

impl CheckedSection {
    /// Recover the full affine point for an original projected coordinate,
    /// before the extra assumptions and constraints. A point or empty space
    /// has no lift for parameters outside its own projection.
    pub fn lift(&self, t: &ExactReal, b: &mut Budget) -> Result<Option<Vec<ExactReal>>> {
        b.check()?;
        let space = &self.certificate().space;
        let Report::Affine { origin, directions } = space else {
            return Ok(None);
        };
        let j = self.conclusion().checked.coordinate;
        if directions.is_empty() && !t.try_cmp(&coefficient(&origin[j], b)?.into(), b)?.is_eq() {
            return Ok(None);
        }
        b.reserve(origin.len().saturating_mul(size_of::<ExactReal>()))?;
        let mut vector = Vec::with_capacity(origin.len());
        for i in 0..origin.len() {
            let p = coordinate(space, i, b)?;
            let y = Fraction::polynomial(p)
                .value_at(&t.0, b)?
                .ok_or(Error::Invariant("undefined affine coordinate"))?;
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
